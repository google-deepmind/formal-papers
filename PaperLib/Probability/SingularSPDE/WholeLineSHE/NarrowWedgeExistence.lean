module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs
public import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshIntegral

import PaperLib.Probability.SingularSPDE.WholeLineSHE.HeatEstimates
import PaperLib.Probability.SingularSPDE.WholeLineSHE.MildUniqueness
import PaperLib.Probability.SingularSPDE.WholeLineSHE.MomentVolterra
import PaperLib.Probability.SingularSPDE.WholeLineSHE.NarrowWedgeBounds
import PaperLib.Probability.SingularSPDE.WholeLineSHE.VolterraGronwall
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshCalculus
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshMartingale
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshShift

/-!
# Picard Existence for the Narrow-Wedge Mild Stochastic Heat Equation

Under standard Lean axioms, existence of `ProbabilityTheory.IsNarrowWedgeMildSheSolution` on any
probability space
carrying an adapted Walsh stochastic integral `IsLineWalshIntegralFor μ ℱ T W J` (and hence in
every universe `Type u`) with uniform $L^{14}$ Gaussian-envelope control
$\mathbb{E}[Z(t, x)^{14}] \le B G_\alpha(t, x)^{14}$.
-/

@[expose] public section

open MeasureTheory Set Filter Real
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

section NarrowWedgePicardExistence

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

private noncomputable def nwBasePath {α T : ℝ} (hα : 0 < α) : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) :=
  ContinuousMap.curry ⟨fun p : Ioc (0 : ℝ) T × ℝ ↦
    (2 * Real.pi * α * p.1.val) ^ (-(1 / 2 : ℝ)) * Real.exp (-(p.2 ^ 2) / (2 * α * p.1.val)), by
    refine Continuous.mul (Continuous.rpow_const (by fun_prop) fun p ↦ Or.inl ?_)
      (Real.continuous_exp.comp (Continuous.div (by fun_prop) (by fun_prop) fun p ↦ ?_)) <;>
      (have := p.1.property.1; positivity)⟩

private lemma nwBasePath_apply {α T : ℝ} (hα : 0 < α) (t : Ioc (0 : ℝ) T) (x : ℝ) :
    nwBasePath hα t x = lineHeatKernel α t.val x := by
  dsimp only [nwBasePath]
  rw [ContinuousMap.curry_apply, lineHeatKernel_of_pos hα t.property.1 x]; rfl

private lemma adapted_walsh_lineNarrowWedgeMildIntegrand {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T α lam : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} {t : Ioc (0 : ℝ) T} {x : ℝ}
    (hpred : IsLinePredictableWalshIntegrand μ ℱ T (lineNarrowWedgeMildIntegrand α lam Z t x)) :
    ∃ Y : Ω → ℝ, Measurable[ℱ t.val] Y ∧ J (lineNarrowWedgeMildIntegrand α lam Z t x) =ᵐ[μ] Y := by
  have heq : (fun z om ↦ if z.1 ≤ t.val then lineNarrowWedgeMildIntegrand α lam Z t x z om else 0) =
      lineNarrowWedgeMildIntegrand α lam Z t x := by
    ext z om
    by_cases h : z.1 ≤ t.val
    · exact ite_eq_left h
    · rw [ite_eq_right h, lineNarrowWedgeMildIntegrand_def, dite_eq_right fun h' ↦ h h'.2.le]
  simpa only [heq] using hJ.adapted_restrict t.property.1.le hpred

private lemma l2_of_nw_l14 {μ : Measure Ω} [IsProbabilityMeasure μ] {B g : ℝ} (hB : 0 ≤ B)
    (hg : 0 ≤ g) {f : Ω → ℝ} (hf : MemLp f ((2 * 7 : ℕ) : ℝ≥0∞) μ)
    (h14 : ∫ om, (f om) ^ (2 * 7) ∂μ ≤ B * g ^ (2 * 7)) :
    ∫ om, (f om) ^ 2 ∂μ ≤ 2 * B ^ ((1 : ℝ) / 7) * g ^ 2 := by
  have h2 := integral_sq_le_two_mul_rpow_pow_even (m := 7) (by norm_num) hf
  have hg_pow : (g ^ 14) ^ ((1 : ℝ) / 7) = g ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hg]
    have h1 : ((14 : ℕ) : ℝ) * ((1 : ℝ) / 7) = 2 := by norm_num
    rw [h1, Real.rpow_two]
  have hpow : (∫ om, (f om) ^ 14 ∂μ) ^ ((1 : ℝ) / 7) ≤ B ^ ((1 : ℝ) / 7) * g ^ 2 := by
    calc (∫ om, (f om) ^ 14 ∂μ) ^ ((1 : ℝ) / 7)
        ≤ (B * g ^ 14) ^ ((1 : ℝ) / 7) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ (even_two_mul 7).pow_nonneg _) h14
            (by norm_num)
      _ = B ^ ((1 : ℝ) / 7) * (g ^ 14) ^ ((1 : ℝ) / 7) :=
          Real.mul_rpow hB (pow_nonneg hg 14)
      _ = B ^ ((1 : ℝ) / 7) * g ^ 2 := by rw [hg_pow]
  calc ∫ om, (f om) ^ 2 ∂μ
      ≤ 2 * (B ^ ((1 : ℝ) / 7) * g ^ 2) :=
        h2.trans (mul_le_mul_of_nonneg_left hpow zero_le_two)
    _ = 2 * B ^ ((1 : ℝ) / 7) * g ^ 2 := by ring

/-- **Narrow-wedge mild SHE existence on any given Walsh probability space**: for any
`hJ : IsLineWalshIntegralFor μ ℱ T W J`, $\alpha > 0$, $T > 0$, and $\lambda \in \mathbb{R}$, there
exists a mild solution `Z` satisfying `IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z` together with
a uniform $L^{14}$ Gaussian-envelope bound $\mathbb{E}[Z(t, x)^{14}] \le B G_\alpha(t, x)^{14}$. -/
theorem exists_narrowWedgeMildShe_on {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ}
    (hα : 0 < α) (hT : 0 < T)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) :
    ∃ Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)),
      IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z ∧
      ∃ B ≥ (0 : ℝ), ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
        MemLp (fun om ↦ Z om t x) ((2 * 7 : ℕ) : ℝ≥0∞) μ ∧
          ∫ om, (Z om t x) ^ (2 * 7) ∂μ ≤ B * lineHeatKernel α t.val x ^ (2 * 7) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let G₀ : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) := nwBasePath hα
  have hG₀_eq : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ), G₀ t x = lineHeatKernel α t.val x :=
    nwBasePath_apply hα
  let K₇ : ℝ := walshBdgConst 7 * (lam ^ 2 * Real.pi * √T / (2 * √(Real.pi * α))) ^ 6 *
    (lam ^ 2 / (2 * √(Real.pi * α)))
  let K₂ : ℝ := lam ^ 2 / (2 * √(Real.pi * α))
  have hK₇_nn : 0 ≤ K₇ := by
    dsimp only [K₇]; have := (walshBdgConst_pos 7).le; positivity
  have hK₂_nn : 0 ≤ K₂ := by positivity
  let c_target : ℝ := min ((2 * ((2 : ℝ) ^ 14 * K₇ + 1))⁻¹) ((2 * (K₂ + 1))⁻¹)
  have hc_pos : 0 < c_target := lt_min (by positivity) (by positivity)
  obtain ⟨γ, hγ, hγ_bd⟩ := exists_exp_weight_inv_sqrt_mul_sqrt_le hT hc_pos
  have hγ_14 : ∀ t ∈ Ioc (0 : ℝ) T,
      (2 : ℝ) ^ 14 * K₇ *
        (√t * ∫ s in Ioo (0 : ℝ) t, Real.exp (-(γ * (t - s))) * (√((t - s) * s))⁻¹) ≤ 1 / 2 :=
    fun t ht ↦ by
      have h1 := (hγ_bd t ht).trans (min_le_left _ _)
      calc (2 : ℝ) ^ 14 * K₇ *
            (√t * ∫ s in Ioo (0 : ℝ) t, Real.exp (-(γ * (t - s))) * (√((t - s) * s))⁻¹)
          ≤ (2 : ℝ) ^ 14 * K₇ * (2 * ((2 : ℝ) ^ 14 * K₇ + 1))⁻¹ :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ ((2 : ℝ) ^ 14 * K₇ + 1) * (2 * ((2 : ℝ) ^ 14 * K₇ + 1))⁻¹ := by
            gcongr; linarith
        _ = 1 / 2 := by
            have hne : (2 : ℝ) ^ 14 * K₇ + 1 ≠ 0 := by positivity
            field_simp [hne]
  have hγ_2 : ∀ t ∈ Ioc (0 : ℝ) T,
      K₂ * (√t * ∫ s in Ioo (0 : ℝ) t, Real.exp (-(γ * (t - s))) * (√((t - s) * s))⁻¹) ≤ 1 / 2 :=
    fun t ht ↦ by
      have h1 := (hγ_bd t ht).trans (min_le_right _ _)
      calc K₂ * (√t * ∫ s in Ioo (0 : ℝ) t, Real.exp (-(γ * (t - s))) * (√((t - s) * s))⁻¹)
          ≤ K₂ * (2 * (K₂ + 1))⁻¹ := mul_le_mul_of_nonneg_left h1 hK₂_nn
        _ ≤ (K₂ + 1) * (2 * (K₂ + 1))⁻¹ := by gcongr; linarith
        _ = 1 / 2 := by
            have hne : K₂ + 1 ≠ 0 := by positivity
            field_simp [hne]
  let M₀ : ℝ := (2 : ℝ) ^ 14 + 1
  let B : ℝ := 2 * M₀
  have hB : 0 ≤ B := by positivity
  let B₁ : ℝ := B * Real.exp (γ * T)
  have hB₁ : 0 ≤ B₁ := by positivity
  obtain ⟨A_inc, hA_nn, hA_inc⟩ := walsh_narrowWedgeMild_increment_exists (lam := lam) hα hT hB₁ hJ
  -- Picard state bundle carrying measurable, adapted, L¹⁴-Gaussian-enveloped continuous paths
  let Good (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) : Prop :=
    Measurable Z ∧
    (∀ (t : Ioc (0 : ℝ) T) (x : ℝ), ∃ Y, Measurable[ℱ t.val] Y ∧ (fun om ↦ Z om t x) =ᵐ[μ] Y) ∧
    (∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
      MemLp (fun om ↦ Z om t x) ((2 * 7 : ℕ) : ℝ≥0∞) μ ∧
        ∫ om, (Z om t x) ^ (2 * 7) ∂μ ≤
            B * Real.exp (γ * t.val) * lineHeatKernel α t.val x ^ (2 * 7))
  have hstep : ∀ Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)), Good Z →
      ∃ Z' : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)), Good Z' ∧
        ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
          IsLinePredictableWalshIntegrand μ ℱ T (lineNarrowWedgeMildIntegrand α lam Z t x) ∧
          (fun om ↦ Z' om t x) =ᵐ[μ]
            fun om ↦ G₀ t x + J (lineNarrowWedgeMildIntegrand α lam Z t x) om := by
    intro Z ⟨hZm, hZad, hZ14⟩
    have hZ14_unif : ∀ (s : Ioc (0 : ℝ) T) (y : ℝ),
        MemLp (fun om ↦ Z om s y) ((2 * 7 : ℕ) : ℝ≥0∞) μ ∧
          ∫ om, (Z om s y) ^ (2 * 7) ∂μ ≤ B₁ * lineHeatKernel α s.val y ^ (2 * 7) := fun s y ↦ by
      refine ⟨(hZ14 s y).1, (hZ14 s y).2.trans ?_⟩
      have hex : Real.exp (γ * s.val) ≤ Real.exp (γ * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left s.property.2 hγ)
      have hGnn : 0 ≤ lineHeatKernel α s.val y ^ (2 * 7) := (even_two_mul 7).pow_nonneg _
      dsimp only [B₁]; gcongr
    have hmom : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
        IsLinePredictableWalshIntegrand μ ℱ T (lineNarrowWedgeMildIntegrand α lam Z t x) ∧
        MemLp (J (lineNarrowWedgeMildIntegrand α lam Z t x)) ((2 * 7 : ℕ) : ℝ≥0∞) μ ∧
        ∫ om, (J (lineNarrowWedgeMildIntegrand α lam Z t x) om) ^ (2 * 7) ∂μ ≤
          K₇ * B * Real.exp (γ * t.val) * lineHeatKernel α t.val x ^ (2 * 7) *
            (√t.val * ∫ s in Ioo (0 : ℝ) t.val,
              Real.exp (-(γ * (t.val - s))) * (√((t.val - s) * s))⁻¹) := fun t x ↦
      walsh_narrowWedgeMild_moment_le hα hT hJ (m := 7) (by norm_num) hZm hZad hB hγ hZ14 t x
    let X : Ioc (0 : ℝ) T → ℝ → Ω → ℝ := fun t x ↦
      (hmom t x).2.1.aestronglyMeasurable.mk (J (lineNarrowWedgeMildIntegrand α lam Z t x))
    have hX_meas : ∀ t x, Measurable (X t x) := fun t x ↦
      ((hmom t x).2.1.aestronglyMeasurable.stronglyMeasurable_mk).measurable
    have hX_ae : ∀ t x, X t x =ᵐ[μ] J (lineNarrowWedgeMildIntegrand α lam Z t x) := fun t x ↦
      (hmom t x).2.1.aestronglyMeasurable.ae_eq_mk.symm
    have hX_lp : ∀ t x, MemLp (X t x) ((2 * 7 : ℕ) : ℝ≥0∞) μ := fun t x ↦
      (hmom t x).2.1.ae_eq (hX_ae t x).symm
    have hX_inc : ∀ (j : ℕ) (k : ℤ) (t₁ t₂ : Ioc (0 : ℝ) T) (x₁ x₂ : ℝ),
        t₁.val ∈ Icc (T / (j + 2 : ℝ)) (T / (j + 1 : ℝ)) →
        t₂.val ∈ Icc (T / (j + 2 : ℝ)) (T / (j + 1 : ℝ)) →
        x₁ ∈ Icc (k : ℝ) ((k : ℝ) + 1) → x₂ ∈ Icc (k : ℝ) ((k : ℝ) + 1) →
        ∫ om, (X t₁ x₁ om - X t₂ x₂ om) ^ (2 * 7) ∂μ ≤
          A_inc j * (|t₁.val - t₂.val| + |x₁ - x₂|) ^ (3 : ℝ) :=
      fun j k t₁ t₂ x₁ x₂ ht₁ ht₂ hx₁ hx₂ ↦ by
        have hcongr : ∫ om, (X t₁ x₁ om - X t₂ x₂ om) ^ (2 * 7) ∂μ =
            ∫ om, (J (lineNarrowWedgeMildIntegrand α lam Z t₁ x₁) om -
              J (lineNarrowWedgeMildIntegrand α lam Z t₂ x₂) om) ^ (2 * 7) ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [hX_ae t₁ x₁, hX_ae t₂ x₂] with om h1 h2; rw [h1, h2]
        rw [hcongr]
        exact hA_inc hZm hZad hZ14_unif j k t₁ t₂ x₁ x₂ ht₁ ht₂ hx₁ hx₂
    obtain ⟨I_cont, hI_m, hI_mod⟩ := exists_continuous_modification_Ioc_real (μ := μ) hT
      (m := 7) (by norm_num) (q := 3) (by norm_num) (fun j _ ↦ A_inc j) (fun j _ ↦ hA_nn j)
      hX_meas hX_lp hX_inc
    let Z' : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) := fun om ↦ G₀ + I_cont om
    have hZ'_ae : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
        (fun om ↦ Z' om t x) =ᵐ[μ]
          fun om ↦ G₀ t x + J (lineNarrowWedgeMildIntegrand α lam Z t x) om := fun t x ↦ by
      filter_upwards [hI_mod t x, hX_ae t x] with om h1 h2
      change G₀ t x + I_cont om t x = G₀ t x + J (lineNarrowWedgeMildIntegrand α lam Z t x) om
      rw [h1, h2]
    refine ⟨Z', ⟨(continuous_const.add continuous_id).measurable.comp hI_m, ?_, ?_⟩,
      fun t x ↦ ⟨(hmom t x).1, hZ'_ae t x⟩⟩
    · intro t x
      obtain ⟨Y, hYm, hYae⟩ := adapted_walsh_lineNarrowWedgeMildIntegrand hJ (hmom t x).1
      refine ⟨fun om ↦ G₀ t x + Y om, measurable_const.add hYm, ?_⟩
      filter_upwards [hZ'_ae t x, hYae] with om h1 h2; rw [h1, h2]
    · intro t x
      have hmem : MemLp (fun om ↦ Z' om t x) ((2 * 7 : ℕ) : ℝ≥0∞) μ :=
        ((memLp_const (G₀ t x)).add (hmom t x).2.1).ae_eq (hZ'_ae t x).symm
      refine ⟨hmem, ?_⟩
      have hcongr : ∫ om, (Z' om t x) ^ (2 * 7) ∂μ =
          ∫ om, (G₀ t x + J (lineNarrowWedgeMildIntegrand α lam Z t x) om) ^ (2 * 7) ∂μ :=
        integral_congr_ae ((hZ'_ae t x).mono fun om hom ↦ by dsimp only at hom ⊢; rw [hom])
      rw [hcongr]
      have hi1 := integrable_pow_even_of_memLp (m := 7) (by norm_num)
        ((memLp_const (G₀ t x)).add (hmom t x).2.1)
      have hi2 := integrable_pow_even_of_memLp (m := 7) (by norm_num) (hmom t x).2.1
      have htri := integral_mono hi1
        (((integrable_const ((G₀ t x) ^ 14)).add hi2).const_mul ((2 : ℝ) ^ 14))
        (fun om ↦ pow_even_add_le 7 (G₀ t x) (J (lineNarrowWedgeMildIntegrand α lam Z t x) om))
      dsimp only [Pi.add_apply] at htri
      rw [MeasureTheory.integral_const_mul, integral_add (integrable_const _) hi2, integral_const,
        probReal_univ, smul_eq_mul, one_mul] at htri
      have hGnn : 0 ≤ lineHeatKernel α t.val x ^ 14 := (even_two_mul 7).pow_nonneg _
      have hex1 : 1 ≤ Real.exp (γ * t.val) := Real.one_le_exp (mul_nonneg hγ t.property.1.le)
      have hterm1 : (2 : ℝ) ^ 14 * (G₀ t x) ^ 14 ≤
          M₀ * Real.exp (γ * t.val) * lineHeatKernel α t.val x ^ 14 := by
        rw [hG₀_eq t x]
        have h1 : (2 : ℝ) ^ 14 ≤ M₀ := by dsimp only [M₀]; linarith
        calc (2 : ℝ) ^ 14 * lineHeatKernel α t.val x ^ 14
            ≤ M₀ * lineHeatKernel α t.val x ^ 14 := mul_le_mul_of_nonneg_right h1 hGnn
          _ ≤ M₀ * Real.exp (γ * t.val) * lineHeatKernel α t.val x ^ 14 := by
              have hnn : 0 ≤ M₀ * lineHeatKernel α t.val x ^ 14 := by positivity
              nlinarith
      have hterm2 : (2 : ℝ) ^ 14 *
            ∫ om, (J (lineNarrowWedgeMildIntegrand α lam Z t x) om) ^ 14 ∂μ ≤
          (1 / 2 : ℝ) * B * Real.exp (γ * t.val) * lineHeatKernel α t.val x ^ 14 := by
        calc (2 : ℝ) ^ 14 * ∫ om, (J (lineNarrowWedgeMildIntegrand α lam Z t x) om) ^ 14 ∂μ
            ≤ (2 : ℝ) ^ 14 * (K₇ * B * Real.exp (γ * t.val) * lineHeatKernel α t.val x ^ 14 *
                (√t.val * ∫ s in Ioo (0 : ℝ) t.val,
                  Real.exp (-(γ * (t.val - s))) * (√((t.val - s) * s))⁻¹)) :=
              mul_le_mul_of_nonneg_left (hmom t x).2.2 (by positivity)
          _ = ((2 : ℝ) ^ 14 * K₇ *
                (√t.val * ∫ s in Ioo (0 : ℝ) t.val,
                  Real.exp (-(γ * (t.val - s))) * (√((t.val - s) * s))⁻¹)) *
                (B * Real.exp (γ * t.val) * lineHeatKernel α t.val x ^ 14) := by ring
          _ ≤ (1 / 2 : ℝ) * (B * Real.exp (γ * t.val) * lineHeatKernel α t.val x ^ 14) :=
              mul_le_mul_of_nonneg_right (hγ_14 t.val t.property) (by positivity)
          _ = (1 / 2 : ℝ) * B * Real.exp (γ * t.val) * lineHeatKernel α t.val x ^ 14 := by ring
      calc ∫ om, (G₀ t x + J (lineNarrowWedgeMildIntegrand α lam Z t x) om) ^ (2 * 7) ∂μ
          ≤ (2 : ℝ) ^ 14 * (G₀ t x) ^ 14 +
              (2 : ℝ) ^ 14 * ∫ om, (J (lineNarrowWedgeMildIntegrand α lam Z t x) om) ^ 14 ∂μ := by
            simpa only [mul_add] using htri
        _ ≤ M₀ * Real.exp (γ * t.val) * lineHeatKernel α t.val x ^ 14 +
              (1 / 2 : ℝ) * B * Real.exp (γ * t.val) * lineHeatKernel α t.val x ^ 14 :=
            add_le_add hterm1 hterm2
        _ = B * Real.exp (γ * t.val) * lineHeatKernel α t.val x ^ (2 * 7) := by dsimp only [B]; ring
  -- Construct Picard iterate sequence by recursion using Classical.choose
  have hZ0_good : Good (fun _ : Ω ↦ G₀) := by
    refine ⟨measurable_const, fun t x ↦ ⟨fun _ ↦ G₀ t x, measurable_const, EventuallyEq.rfl⟩,
      fun t x ↦ ⟨memLp_const _, ?_⟩⟩
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul, hG₀_eq t x]
    have hex1 : 1 ≤ Real.exp (γ * t.val) := Real.one_le_exp (mul_nonneg hγ t.property.1.le)
    have h1B : (1 : ℝ) ≤ B := by dsimp only [B, M₀]; norm_num
    have hGnn : 0 ≤ lineHeatKernel α t.val x ^ (2 * 7) := (even_two_mul 7).pow_nonneg _
    calc lineHeatKernel α t.val x ^ (2 * 7)
        = 1 * lineHeatKernel α t.val x ^ (2 * 7) := (one_mul _).symm
      _ ≤ B * lineHeatKernel α t.val x ^ (2 * 7) := mul_le_mul_of_nonneg_right h1B hGnn
      _ ≤ B * Real.exp (γ * t.val) * lineHeatKernel α t.val x ^ (2 * 7) := by
          have hnn : 0 ≤ B * lineHeatKernel α t.val x ^ (2 * 7) := by positivity
          nlinarith
  let picardPair : ℕ → {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) // Good Z} :=
    Nat.rec ⟨fun _ ↦ G₀, hZ0_good⟩ fun _ prev ↦
      ⟨Classical.choose (hstep prev.val prev.property), (Classical.choose_spec
          (hstep prev.val prev.property)).1⟩
  let Zn : ℕ → Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) := fun n ↦ (picardPair n).val
  have hZn_good : ∀ n, Good (Zn n) := fun n ↦ (picardPair n).property
  have hZn_step : ∀ (n : ℕ) (t : Ioc (0 : ℝ) T) (x : ℝ),
      IsLinePredictableWalshIntegrand μ ℱ T (lineNarrowWedgeMildIntegrand α lam (Zn n) t x) ∧
      (fun om ↦ Zn (n + 1) om t x) =ᵐ[μ]
        fun om ↦ G₀ t x + J (lineNarrowWedgeMildIntegrand α lam (Zn n) t x) om := fun n t x ↦
    (Classical.choose_spec (hstep (picardPair n).val (picardPair n).property)).2 t x
  -- Geometric L² contraction between consecutive Picard iterates
  let D₀ : ℝ := 8 * B₁ ^ ((1 : ℝ) / 7)
  have hD₀ : 0 ≤ D₀ := by positivity
  have hZn_2 : ∀ (n : ℕ) (t : Ioc (0 : ℝ) T) (x : ℝ),
      MemLp (fun om ↦ Zn n om t x) 2 μ := fun n t x ↦
    memLp_two_of_memLp_even (m := 7) (by norm_num) ((hZn_good n).2.2 t x).1
  have hdiff_ge : ∀ (n : ℕ) (t : Ioc (0 : ℝ) T) (x : ℝ),
      ∫ om, (Zn (n + 1) om t x - Zn n om t x) ^ 2 ∂μ ≤
        (1 / 2 : ℝ) ^ n * D₀ * Real.exp (γ * t.val) * lineHeatKernel α t.val x ^ 2 := by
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
          2 * B₁ ^ ((1 : ℝ) / 7) * lineHeatKernel α t.val x ^ 2 := fun k ↦ by
        have h14 := (hZn_good k).2.2 t x
        have hex : Real.exp (γ * t.val) ≤ Real.exp (γ * T) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.property.2 hγ)
        have hGnn : 0 ≤ lineHeatKernel α t.val x ^ (2 * 7) := (even_two_mul 7).pow_nonneg _
        exact l2_of_nw_l14 hB₁ (lineHeatKernel_pos hα t.property.1 x).le h14.1
          (h14.2.trans (by dsimp only [B₁]; gcongr))
      have hex1 : 1 ≤ Real.exp (γ * t.val) := Real.one_le_exp (mul_nonneg hγ t.property.1.le)
      have h1 := hsq_k 1
      have h0 := hsq_k 0
      rw [pow_zero, one_mul]
      calc ∫ om, (Zn 1 om t x - Zn 0 om t x) ^ 2 ∂μ
          ≤ 2 * (2 * B₁ ^ ((1 : ℝ) / 7) * lineHeatKernel α t.val x ^ 2) +
              2 * (2 * B₁ ^ ((1 : ℝ) / 7) * lineHeatKernel α t.val x ^ 2) := by linarith
        _ = D₀ * lineHeatKernel α t.val x ^ 2 := by dsimp only [D₀]; ring
        _ ≤ D₀ * Real.exp (γ * t.val) * lineHeatKernel α t.val x ^ 2 := by
            have hnn : 0 ≤ D₀ * lineHeatKernel α t.val x ^ 2 := by positivity
            nlinarith
    | succ n ih =>
      intro t x
      have hcongr : ∫ om, (Zn (n + 2) om t x - Zn (n + 1) om t x) ^ 2 ∂μ =
          ∫ om, (J (lineNarrowWedgeMildIntegrand α lam (Zn (n + 1)) t x) om -
            J (lineNarrowWedgeMildIntegrand α lam (Zn n) t x) om) ^ 2 ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [(hZn_step (n + 1) t x).2, (hZn_step n t x).2] with om h1 h2
        rw [h1, h2]; ring
      rw [hcongr]
      have hbd := walsh_narrowWedgeMild_diff_L2_le hα hT hJ (hZn_good (n + 1)).1 (hZn_good n).1
        (fun s y ↦ (hZn_step (n + 1) s y).1) (fun s y ↦ (hZn_step n s y).1)
        (by positivity : 0 ≤ (1 / 2 : ℝ) ^ n * D₀) hγ
        (fun s y ↦ ⟨(hZn_2 (n + 1) s y).sub (hZn_2 n s y), ih s y⟩) t x
      calc ∫ om, (J (lineNarrowWedgeMildIntegrand α lam (Zn (n + 1)) t x) om -
            J (lineNarrowWedgeMildIntegrand α lam (Zn n) t x) om) ^ 2 ∂μ
          ≤ (K₂ * (√t.val * ∫ s in Ioo (0 : ℝ) t.val,
              Real.exp (-(γ * (t.val - s))) * (√((t.val - s) * s))⁻¹)) *
              ((1 / 2 : ℝ) ^ n * D₀ * Real.exp (γ * t.val) * lineHeatKernel α t.val x ^ 2) := by
            refine hbd.trans (le_of_eq ?_); dsimp only [K₂]; ring
        _ ≤ (1 / 2 : ℝ) *
              ((1 / 2 : ℝ) ^ n * D₀ * Real.exp (γ * t.val) * lineHeatKernel α t.val x ^ 2) :=
            mul_le_mul_of_nonneg_right (hγ_2 t.val t.property) (by positivity)
        _ = (1 / 2 : ℝ) ^ (n + 1) * D₀ * Real.exp (γ * t.val) * lineHeatKernel α t.val x ^ 2 := by
            rw [pow_succ]; ring
  -- Pointwise L² Cauchy limit uLim t x : Lp ℝ 2 μ
  let uSeq : Ioc (0 : ℝ) T → ℝ → ℕ → Lp ℝ 2 μ := fun t x n ↦
    (hZn_2 n t x).toLp (fun om ↦ Zn n om t x)
  have hu_step : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ) (n : ℕ),
      dist (uSeq t x n) (uSeq t x (n + 1)) ≤
        √(D₀ * Real.exp (γ * T)) * lineHeatKernel α t.val x * (1 / √2) ^ n := fun t x n ↦ by
    rw [dist_comm, dist_eq_norm]
    have hnsq : ‖uSeq t x (n + 1) - uSeq t x n‖ ^ 2 =
        ∫ om, (Zn (n + 1) om t x - Zn n om t x) ^ 2 ∂μ := by
      rw [lp_norm_sq_eq_integral_sq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (uSeq t x (n + 1)) (uSeq t x n),
        (hZn_2 (n + 1) t x).coeFn_toLp, (hZn_2 n t x).coeFn_toLp] with om hs h1 h2
      rw [hs, Pi.sub_apply, h1, h2]
    have hrhs_sq : (√(D₀ * Real.exp (γ * T)) * lineHeatKernel α t.val x * (1 / √2) ^ n) ^ 2 =
        (1 / 2 : ℝ) ^ n * D₀ * Real.exp (γ * T) * lineHeatKernel α t.val x ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm n 2, pow_mul, div_pow,
        one_pow, Real.sq_sqrt (by norm_num)]; ring
    have hex : Real.exp (γ * t.val) ≤ Real.exp (γ * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.property.2 hγ)
    have hle : ‖uSeq t x (n + 1) - uSeq t x n‖ ^ 2 ≤
        (√(D₀ * Real.exp (γ * T)) * lineHeatKernel α t.val x * (1 / √2) ^ n) ^ 2 := by
      rw [hnsq, hrhs_sq]
      exact (hdiff_ge n t x).trans (by gcongr)
    exact le_of_sq_le_sq hle (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (lineHeatKernel_pos hα t.property.1 x).le) (by positivity))
  have h1sqrt2 : (1 : ℝ) / √2 < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
    exact (Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (1 : ℝ) < 2)).trans_eq' Real.sqrt_one
  have hu_cauchy : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ), CauchySeq (uSeq t x) := fun t x ↦
    cauchySeq_of_le_geometric (1 / √2) (√(D₀ * Real.exp (γ * T)) * lineHeatKernel α t.val x)
      h1sqrt2 (hu_step t x)
  have hu_lim_ex : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ), ∃ u : Lp ℝ 2 μ,
      Tendsto (uSeq t x) atTop (𝓝 u) := fun t x ↦ cauchySeq_tendsto_of_complete (hu_cauchy t x)
  choose uLim huLim_tend using hu_lim_ex
  -- Tail L² error bound ‖uSeq t x n - uLim t x‖ ≤ C_tail * G_α(t, x) * (1 / √2)^n
  let C_tail : ℝ := √(D₀ * Real.exp (γ * T)) / (1 - 1 / √2)
  have hC_tail : 0 ≤ C_tail := div_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr h1sqrt2.le)
  have hu_tail : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ) (n : ℕ),
      dist (uSeq t x n) (uLim t x) ≤ C_tail * lineHeatKernel α t.val x * (1 / √2) ^ n :=
    fun t x n ↦ by
      have hge := dist_le_of_le_geometric_of_tendsto (1 / √2)
        (√(D₀ * Real.exp (γ * T)) * lineHeatKernel α t.val x) h1sqrt2 (hu_step t x)
            (huLim_tend t x) n
      refine hge.trans (le_of_eq ?_)
      dsimp only [C_tail]; ring
  -- Measurable pointwise limit representative I_raw = uLim - G₀
  let X_raw : Ioc (0 : ℝ) T → ℝ → Ω → ℝ := fun t x ↦
    (Lp.aestronglyMeasurable (uLim t x)).mk (uLim t x)
  let I_raw : Ioc (0 : ℝ) T → ℝ → Ω → ℝ := fun t x om ↦ X_raw t x om - G₀ t x
  have hX_raw_ae : ∀ t x, X_raw t x =ᵐ[μ] (uLim t x : Ω → ℝ) := fun t x ↦
    (Lp.aestronglyMeasurable (uLim t x)).ae_eq_mk.symm
  have hX_raw_lp2 : ∀ t x, MemLp (X_raw t x) 2 μ := fun t x ↦
    (Lp.memLp (uLim t x)).ae_eq (hX_raw_ae t x).symm
  have hI_raw_meas : ∀ t x, Measurable (I_raw t x) := fun t x ↦
    ((Lp.aestronglyMeasurable (uLim t x)).stronglyMeasurable_mk).measurable.sub measurable_const
  have hI_raw_lp2 : ∀ t x, MemLp (I_raw t x) 2 μ := fun t x ↦
    (hX_raw_lp2 t x).sub (memLp_const _)
  -- Lift uniform L¹⁴ bound and 2D increment bound to X_raw and I_raw via Fatou
  have hX_raw_14 : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
      MemLp (X_raw t x) ((2 * 7 : ℕ) : ℝ≥0∞) μ ∧
        ∫ om, (X_raw t x om) ^ (2 * 7) ∂μ ≤ B₁ * lineHeatKernel α t.val x ^ (2 * 7) := fun t x ↦ by
    have hto : (hX_raw_lp2 t x).toLp (X_raw t x) = uLim t x :=
      Lp.ext ((hX_raw_lp2 t x).coeFn_toLp.trans (hX_raw_ae t x))
    have hGnn : 0 ≤ lineHeatKernel α t.val x ^ (2 * 7) := (even_two_mul 7).pow_nonneg _
    refine memLp_pow_even_of_tendsto_L2 (m := 7) (by norm_num) (mul_nonneg hB₁ hGnn)
      (fun n ↦ hZn_2 n t x) (hX_raw_lp2 t x) (hto ▸ huLim_tend t x) (fun n ↦ ?_)
    have h14 := (hZn_good n).2.2 t x
    refine ⟨h14.1, h14.2.trans ?_⟩
    have hex : Real.exp (γ * t.val) ≤ Real.exp (γ * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.property.2 hγ)
    dsimp only [B₁]; gcongr
  have hI_raw_14 : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ), MemLp (I_raw t x) ((2 * 7 : ℕ) : ℝ≥0∞) μ :=
    fun t x ↦ (hX_raw_14 t x).1.sub (memLp_const _)
  have hI_raw_inc : ∀ (j : ℕ) (k : ℤ) (t₁ t₂ : Ioc (0 : ℝ) T) (x₁ x₂ : ℝ),
      t₁.val ∈ Icc (T / (j + 2 : ℝ)) (T / (j + 1 : ℝ)) →
      t₂.val ∈ Icc (T / (j + 2 : ℝ)) (T / (j + 1 : ℝ)) →
      x₁ ∈ Icc (k : ℝ) ((k : ℝ) + 1) → x₂ ∈ Icc (k : ℝ) ((k : ℝ) + 1) →
      ∫ om, (I_raw t₁ x₁ om - I_raw t₂ x₂ om) ^ (2 * 7) ∂μ ≤
        A_inc j * (|t₁.val - t₂.val| + |x₁ - x₂|) ^ (3 : ℝ) :=
    fun j k t₁ t₂ x₁ x₂ ht₁ ht₂ hx₁ hx₂ ↦ by
      let fSeq : ℕ → Ω → ℝ := fun n om ↦
        (Zn (n + 1) om t₁ x₁ - G₀ t₁ x₁) - (Zn (n + 1) om t₂ x₂ - G₀ t₂ x₂)
      let fLim : Ω → ℝ := fun om ↦ I_raw t₁ x₁ om - I_raw t₂ x₂ om
      have hfSeq_lp : ∀ n, MemLp (fSeq n) 2 μ := fun n ↦
        ((hZn_2 (n + 1) t₁ x₁).sub (memLp_const _)).sub
          ((hZn_2 (n + 1) t₂ x₂).sub (memLp_const _))
      have hfLim_lp : MemLp fLim 2 μ := (hI_raw_lp2 t₁ x₁).sub (hI_raw_lp2 t₂ x₂)
      have hto_seq : ∀ n, (hfSeq_lp n).toLp (fSeq n) =
          (uSeq t₁ x₁ (n + 1) - (memLp_const (G₀ t₁ x₁)).toLp _) -
            (uSeq t₂ x₂ (n + 1) - (memLp_const (G₀ t₂ x₂)).toLp _) := fun n ↦ by
        refine Lp.ext ?_
        filter_upwards [(hfSeq_lp n).coeFn_toLp,
          Lp.coeFn_sub (uSeq t₁ x₁ (n + 1) - (memLp_const (G₀ t₁ x₁)).toLp _)
            (uSeq t₂ x₂ (n + 1) - (memLp_const (G₀ t₂ x₂)).toLp _),
          Lp.coeFn_sub (uSeq t₁ x₁ (n + 1)) ((memLp_const (G₀ t₁ x₁)).toLp _),
          Lp.coeFn_sub (uSeq t₂ x₂ (n + 1)) ((memLp_const (G₀ t₂ x₂)).toLp _),
          (hZn_2 (n + 1) t₁ x₁).coeFn_toLp, (hZn_2 (n + 1) t₂ x₂).coeFn_toLp,
          (memLp_const (G₀ t₁ x₁) (μ := μ) (p := 2)).coeFn_toLp,
          (memLp_const (G₀ t₂ x₂) (μ := μ) (p := 2)).coeFn_toLp]
          with om h0 hsub hs1 hs2 h1 h2 hc1 hc2
        rw [h0, hsub, Pi.sub_apply, hs1, hs2, Pi.sub_apply, Pi.sub_apply, h1, h2, hc1, hc2]
      have hto_lim : hfLim_lp.toLp fLim =
          (uLim t₁ x₁ - (memLp_const (G₀ t₁ x₁)).toLp _) -
            (uLim t₂ x₂ - (memLp_const (G₀ t₂ x₂)).toLp _) := by
        refine Lp.ext ?_
        filter_upwards [hfLim_lp.coeFn_toLp,
          Lp.coeFn_sub (uLim t₁ x₁ - (memLp_const (G₀ t₁ x₁)).toLp _)
            (uLim t₂ x₂ - (memLp_const (G₀ t₂ x₂)).toLp _),
          Lp.coeFn_sub (uLim t₁ x₁) ((memLp_const (G₀ t₁ x₁)).toLp _),
          Lp.coeFn_sub (uLim t₂ x₂) ((memLp_const (G₀ t₂ x₂)).toLp _),
          hX_raw_ae t₁ x₁, hX_raw_ae t₂ x₂,
          (memLp_const (G₀ t₁ x₁) (μ := μ) (p := 2)).coeFn_toLp,
          (memLp_const (G₀ t₂ x₂) (μ := μ) (p := 2)).coeFn_toLp]
          with om h0 hsub hs1 hs2 h1 h2 hc1 hc2
        rw [h0, hsub, Pi.sub_apply, hs1, hs2, Pi.sub_apply, Pi.sub_apply, hc1, hc2]
        dsimp only [fLim, I_raw]; rw [h1, h2]
      have htend_f : Tendsto (fun n ↦ (hfSeq_lp n).toLp (fSeq n)) atTop
          (𝓝 (hfLim_lp.toLp fLim)) := by
        simp_rw [hto_seq, hto_lim]
        exact (((huLim_tend t₁ x₁).comp (tendsto_add_atTop_nat 1)).sub tendsto_const_nhds).sub
          (((huLim_tend t₂ x₂).comp (tendsto_add_atTop_nat 1)).sub tendsto_const_nhds)
      refine (memLp_pow_even_of_tendsto_L2 (m := 7) (by norm_num)
        (mul_nonneg (hA_nn j) (Real.rpow_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) _))
        hfSeq_lp hfLim_lp htend_f fun n ↦ ?_).2
      have h14_n : MemLp (fSeq n) ((2 * 7 : ℕ) : ℝ≥0∞) μ :=
        (((hZn_good (n + 1)).2.2 t₁ x₁).1.sub (memLp_const _)).sub
          (((hZn_good (n + 1)).2.2 t₂ x₂).1.sub (memLp_const _))
      refine ⟨h14_n, ?_⟩
      have hcongr : ∫ om, (fSeq n om) ^ (2 * 7) ∂μ =
          ∫ om, (J (lineNarrowWedgeMildIntegrand α lam (Zn n) t₁ x₁) om -
            J (lineNarrowWedgeMildIntegrand α lam (Zn n) t₂ x₂) om) ^ (2 * 7) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [(hZn_step n t₁ x₁).2, (hZn_step n t₂ x₂).2] with om h1 h2
        dsimp only [fSeq]; rw [h1, h2]; ring
      rw [hcongr]
      have hZn_unif : ∀ (s : Ioc (0 : ℝ) T) (y : ℝ),
          MemLp (fun om ↦ Zn n om s y) ((2 * 7 : ℕ) : ℝ≥0∞) μ ∧
            ∫ om, (Zn n om s y) ^ (2 * 7) ∂μ ≤ B₁ * lineHeatKernel α s.val y ^ (2 * 7) :=
        fun s y ↦ by
          refine ⟨((hZn_good n).2.2 s y).1, ((hZn_good n).2.2 s y).2.trans ?_⟩
          have hex : Real.exp (γ * s.val) ≤ Real.exp (γ * T) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left s.property.2 hγ)
          have hGnn : 0 ≤ lineHeatKernel α s.val y ^ (2 * 7) := (even_two_mul 7).pow_nonneg _
          dsimp only [B₁]; gcongr
      exact hA_inc (hZn_good n).1 (hZn_good n).2.1 hZn_unif j k t₁ t₂ x₁ x₂ ht₁ ht₂ hx₁ hx₂
  -- Obtain continuous modification of I_raw on (0, T] × ℝ and set Z = G₀ + I_mod
  obtain ⟨I_mod, hI_mod_m, hI_mod_ae⟩ := exists_continuous_modification_Ioc_real (μ := μ) hT
    (m := 7) (by norm_num) (q := 3) (by norm_num) (fun j _ ↦ A_inc j) (fun j _ ↦ hA_nn j)
    hI_raw_meas hI_raw_14 hI_raw_inc
  let Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) := fun om ↦ G₀ + I_mod om
  have hZ_meas : Measurable Z := (continuous_const.add continuous_id).measurable.comp hI_mod_m
  have hZ_ae_X : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ), (fun om ↦ Z om t x) =ᵐ[μ] X_raw t x := fun t x ↦ by
    filter_upwards [hI_mod_ae t x] with om h1
    change G₀ t x + I_mod om t x = X_raw t x om
    rw [h1]; dsimp only [I_raw]; ring
  have hZ_ae_u : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ), (fun om ↦ Z om t x) =ᵐ[μ] (uLim t x : Ω → ℝ) :=
    fun t x ↦ (hZ_ae_X t x).trans (hX_raw_ae t x)
  have hZ_14 : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
      MemLp (fun om ↦ Z om t x) ((2 * 7 : ℕ) : ℝ≥0∞) μ ∧
        ∫ om, (Z om t x) ^ (2 * 7) ∂μ ≤ B₁ * lineHeatKernel α t.val x ^ (2 * 7) := fun t x ↦ by
    refine ⟨(hX_raw_14 t x).1.ae_eq (hZ_ae_X t x).symm, ?_⟩
    have heq : ∫ om, (Z om t x) ^ (2 * 7) ∂μ = ∫ om, (X_raw t x om) ^ (2 * 7) ∂μ :=
      integral_congr_ae ((hZ_ae_X t x).mono fun om hom ↦ by dsimp only at hom ⊢; rw [hom])
    rw [heq]; exact (hX_raw_14 t x).2
  have hZ_2 : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ), MemLp (fun om ↦ Z om t x) 2 μ := fun t x ↦
    memLp_two_of_memLp_even (m := 7) (by norm_num) (hZ_14 t x).1
  have hZ_ad : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
      ∃ Y, Measurable[ℱ t.val] Y ∧ (fun om ↦ Z om t x) =ᵐ[μ] Y := fun t x ↦ by
    have hcl : IsClosed {v : Lp ℝ 2 μ | ∃ Y, Measurable[ℱ t.val] Y ∧ (v : Ω → ℝ) =ᵐ[μ] Y} :=
      isClosed_aeMeasurable_Lp (m := ℱ t.val) (p := 2)
    have hmem_n : ∀ n, uSeq t x n ∈
        {v : Lp ℝ 2 μ | ∃ Y, Measurable[ℱ t.val] Y ∧ (v : Ω → ℝ) =ᵐ[μ] Y} := fun n ↦ by
      obtain ⟨Y, hYm, hYae⟩ := (hZn_good n).2.1 t x
      exact ⟨Y, hYm, (hZn_2 n t x).coeFn_toLp.trans hYae⟩
    obtain ⟨Y, hYm, hYae⟩ := hcl.mem_of_tendsto (huLim_tend t x) (Eventually.of_forall hmem_n)
    exact ⟨Y, hYm, (hZ_ae_u t x).trans hYae⟩
  have hZ_growth : ∃ M ≥ (0 : ℝ), ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
      MemLp (fun om ↦ Z om t x) 2 μ ∧ ∫ om, (Z om t x) ^ 2 ∂μ ≤ M * lineHeatKernel α t.val x ^ 2 :=
    ⟨2 * B₁ ^ ((1 : ℝ) / 7), by positivity, fun t x ↦
      ⟨hZ_2 t x, l2_of_nw_l14 hB₁ (lineHeatKernel_pos hα t.property.1 x).le (hZ_14 t x).1
          (hZ_14 t x).2⟩⟩
  -- Mild equation via L² limit of Walsh integrals J(H_n) → J(H)
  have hZ_pred_all : ∀ (s : Ioc (0 : ℝ) T) (y : ℝ),
      IsLinePredictableWalshIntegrand μ ℱ T (lineNarrowWedgeMildIntegrand α lam Z s y) := fun s y ↦
    (walsh_narrowWedgeMild_moment_le (lam := lam) hα hT hJ (m := 7) (by norm_num) hZ_meas hZ_ad hB₁
      le_rfl (fun r w ↦ by simpa only [zero_mul, Real.exp_zero, mul_one] using hZ_14 r w) s y).1
  have hZ_mild : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
      IsLinePredictableWalshIntegrand μ ℱ T (lineNarrowWedgeMildIntegrand α lam Z t x) ∧
        (fun om ↦ Z om t x) =ᵐ[μ]
          fun om ↦ lineHeatKernel α t.val x + J (lineNarrowWedgeMildIntegrand α lam Z t x) om := by
    intro t x
    have hH_pred := hZ_pred_all t x
    refine ⟨hH_pred, ?_⟩
    have hZn_tail_sq : ∀ (n : ℕ) (s : Ioc (0 : ℝ) T) (y : ℝ),
        ∫ om, (Zn n om s y - Z om s y) ^ 2 ∂μ ≤
          (C_tail ^ 2 * (1 / 2 : ℝ) ^ n) * Real.exp (0 * s.val) * lineHeatKernel α s.val y ^ 2 :=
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
        rw [mul_pow, mul_pow, hpow_half]; ring
    have hJ_err : ∀ n : ℕ, ∫ om, (J (lineNarrowWedgeMildIntegrand α lam (Zn n) t x) om -
          J (lineNarrowWedgeMildIntegrand α lam Z t x) om) ^ 2 ∂μ ≤
        (K₂ * C_tail ^ 2 * lineHeatKernel α t.val x ^ 2 * (√t.val * Real.pi)) * (1 / 2 : ℝ) ^ n :=
      fun n ↦ by
        have hbd := walsh_narrowWedgeMild_diff_L2_le hα hT hJ (hZn_good n).1 hZ_meas
          (fun s y ↦ (hZn_step n s y).1) hZ_pred_all
          (by positivity : 0 ≤ C_tail ^ 2 * (1 / 2 : ℝ) ^ n) le_rfl
          (fun s y ↦ ⟨(hZn_2 n s y).sub (hZ_2 s y), hZn_tail_sq n s y⟩) t x
        refine hbd.trans (le_of_eq ?_)
        simp only [zero_mul, neg_zero, Real.exp_zero, one_mul, mul_one]
        have hpi : ∫ s in Ioo (0 : ℝ) t.val, (√((t.val - s) * s))⁻¹ = Real.pi := by
          simpa only [sub_zero] using integral_Ioo_inv_sqrt_mul_sqrt t.property.1
        rw [hpi]; dsimp only [K₂]; ring
    have hJ_lp_n : ∀ n, MemLp (J (lineNarrowWedgeMildIntegrand α lam (Zn n) t x)) 2 μ := fun n ↦
      (hJ.isometry _ (hZn_step n t x).1).1
    have hJ_lp : MemLp (J (lineNarrowWedgeMildIntegrand α lam Z t x)) 2 μ :=
      (hJ.isometry _ hH_pred).1
    have hJ_tend : Tendsto
        (fun n ↦ (hJ_lp_n n).toLp (J (lineNarrowWedgeMildIntegrand α lam (Zn n) t x)))
        atTop (𝓝 (hJ_lp.toLp (J (lineNarrowWedgeMildIntegrand α lam Z t x)))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let M : ℝ := K₂ * C_tail ^ 2 * lineHeatKernel α t.val x ^ 2 * (√t.val * Real.pi)
      have hM : 0 ≤ M := by positivity
      have hpow0 : Tendsto (fun n : ℕ ↦ M * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow0) (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have hnsq : ‖(hJ_lp_n n).toLp _ - hJ_lp.toLp _‖ ^ 2 =
          ∫ om, (J (lineNarrowWedgeMildIntegrand α lam (Zn n) t x) om -
            J (lineNarrowWedgeMildIntegrand α lam Z t x) om) ^ 2 ∂μ := by
        rw [lp_norm_sq_eq_integral_sq]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub ((hJ_lp_n n).toLp _) (hJ_lp.toLp _),
          (hJ_lp_n n).coeFn_toLp, hJ_lp.coeFn_toLp] with om hsub h1 h2
        rw [hsub, Pi.sub_apply, h1, h2]
      have hlt : ‖(hJ_lp_n n).toLp _ - hJ_lp.toLp _‖ ^ 2 < ε ^ 2 := by
        have h1 := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
        exact (hnsq.le.trans (hJ_err n)).trans_lt h1
      nlinarith [norm_nonneg ((hJ_lp_n n).toLp (J (lineNarrowWedgeMildIntegrand α lam (Zn n) t x)) -
        hJ_lp.toLp (J (lineNarrowWedgeMildIntegrand α lam Z t x)))]
    have hu_eq : ∀ n, uSeq t x (n + 1) =
        (memLp_const (G₀ t x)).toLp _ +
          (hJ_lp_n n).toLp (J (lineNarrowWedgeMildIntegrand α lam (Zn n) t x)) := fun n ↦ by
      refine Lp.ext ?_
      filter_upwards [(hZn_2 (n + 1) t x).coeFn_toLp,
        Lp.coeFn_add ((memLp_const (G₀ t x)).toLp _) ((hJ_lp_n n).toLp _),
        (memLp_const (G₀ t x) (μ := μ) (p := 2)).coeFn_toLp,
        (hJ_lp_n n).coeFn_toLp, (hZn_step n t x).2] with om h1 hadd hc h2 hst
      rw [h1, hadd, Pi.add_apply, hc, h2, hst]
    have hlim_eq : uLim t x =
        (memLp_const (G₀ t x)).toLp _ +
          hJ_lp.toLp (J (lineNarrowWedgeMildIntegrand α lam Z t x)) :=
      tendsto_nhds_unique ((huLim_tend t x).comp (tendsto_add_atTop_nat 1))
        (((tendsto_const_nhds (x := (memLp_const (G₀ t x) (μ := μ) (p := 2)).toLp _)).add
          hJ_tend).congr fun n ↦ (hu_eq n).symm)
    filter_upwards [hZ_ae_u t x,
      Lp.coeFn_add ((memLp_const (G₀ t x)).toLp _) (hJ_lp.toLp _),
      (memLp_const (G₀ t x) (μ := μ) (p := 2)).coeFn_toLp,
      hJ_lp.coeFn_toLp] with om h1 hadd hc h2
    rw [h1, hlim_eq, hadd, Pi.add_apply, hc, h2, hG₀_eq t x]
  exact ⟨Z, ⟨hZ_meas, hZ_ad, hZ_growth, hZ_mild⟩, B₁, hB₁, hZ_14⟩

/-- **Existence of a narrow-wedge mild SHE solution in universe `Type u`**: combines
`exists_isLineWalshIntegralFor.{u}` and `exists_narrowWedgeMildShe_on`. -/
theorem exists_narrowWedgeMildShe.{u} {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T) :
    ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℝ mΩ) (W : (ℝ × ℝ → ℝ) → Ω → ℝ) (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ)
      (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))),
      IsLineWalshIntegralFor μ ℱ T W J ∧ IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z := by
  obtain ⟨Ω, mΩ, μ, hprob, ℱ, W, J, hJ⟩ := exists_isLineWalshIntegralFor.{u} T
  obtain ⟨Z, hZ, -⟩ := exists_narrowWedgeMildShe_on hα hT hJ
  exact ⟨Ω, mΩ, μ, hprob, ℱ, W, J, Z, hJ, hZ⟩

end NarrowWedgePicardExistence

end ProbabilityTheory

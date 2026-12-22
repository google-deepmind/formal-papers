module

public import PaperLib.Probability.Concentration.HansonWright.Decoupling
public import PaperLib.Probability.Moments.OrliczPsiNorm

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Exponential Orlicz $\psi_2$-Norm Bridges and the Lamperski Hanson–Wright Inequality

Bridges from the canonical exponential Orlicz $\psi_2$-norm `ProbabilityTheory.eOrliczPsiNorm 2`
(and `ProbabilityTheory.psiOrliczNorm 2` / `ProbabilityTheory.MemOrliczPsi 2`) to:

1. Lamperski's probability-space exponential-integral characterization
   `∫⁻ ω, ENNReal.ofReal (Real.exp (Y ω ^ 2 / b ^ 2)) ∂P ≤ 2` and distributional invariance;
2. `HasSubgaussianMGF` (for centered variables) and direct centered-square `HasTwoSidedSubGammaMGF`
   (without passing through sub-Gaussianity);
3. Lamperski's (2023) Orlicz Hanson–Wright inequality with explicit universal constant
   `c_HW = 2048`;
4. Gaussian, Laplace, uncentered, and product Rademacher witnesses.

## Main declarations

* `HasLaw.eOrliczPsiNorm_eq`, `eOrliczPsiNorm_le_ofReal_iff_memOrliczPsi`,
  `eOrliczPsiNorm_two_eq_iInf_lintegral_exp`, `eOrliczPsiNorm_two_le_ofReal_iff`,
  `lintegral_exp_sq_div_le_two_of_eOrliczPsiNorm_le`.
* `exp_le_add_exp_sq`, `hasSubgaussianMGF_of_eOrliczPsiNorm_le`,
  `hasTwoSidedSubGammaMGF_sq_sub_integral_of_eOrliczPsiNorm_le`.
* `iIndepFun.hasTwoSidedSubGammaMGF_quadForm_sub_integral_of_eOrliczPsiNorm`,
  `iIndepFun.measureReal_abs_quadForm_sub_integral_ge_le_of_eOrliczPsiNorm`,
  `iIndepFun.measureReal_quadForm_sub_integral_gt_le_lamperski`,
  `iIndepFun.measureReal_quadForm_sub_integral_gt_le_of_psiOrliczNorm`.
* `eOrliczPsiNorm_two_id_gaussianReal_le`, `eOrliczPsiNorm_two_id_laplaceMeasure`,
  `exists_nontrivial_eOrliczPsiNorm_le_and_not_hasSubgaussianMGF`,
  `exists_nontrivial_lamperski_hansonWright_witness`.

## References

* Haichen Hu, David Simchi-Levi, *Simultaneous Pointwise Majorization for Mixed Tail Processes
  with Applications in Gaussian Chaos and Ergodic Diffusions*, arXiv:2609.01576 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator Topology

namespace ProbabilityTheory

variable {Ω n : Type*}

private lemma ofReal_integral_exp [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ}
    (hf : Integrable (fun ω ↦ Real.exp (f ω)) P) :
    ENNReal.ofReal (∫ ω, Real.exp (f ω) ∂P) = ∫⁻ ω, ENNReal.ofReal (Real.exp (f ω)) ∂P :=
  ofReal_integral_eq_lintegral_ofReal hf (.of_forall fun _ ↦ (Real.exp_pos _).le)

private lemma integrable_and_integral_exp_of_lintegral_le [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {C : ℝ} (hC : 0 ≤ C) (hm : AEMeasurable (fun ω ↦ Real.exp (f ω)) P)
    (hle : ∫⁻ ω, ENNReal.ofReal (Real.exp (f ω)) ∂P ≤ ENNReal.ofReal C) :
    Integrable (fun ω ↦ Real.exp (f ω)) P ∧ ∫ ω, Real.exp (f ω) ∂P ≤ C :=
  have hint : Integrable (fun ω ↦ Real.exp (f ω)) P := ⟨hm.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact hle.trans_lt ENNReal.ofReal_lt_top⟩
  ⟨hint, (ENNReal.ofReal_le_ofReal_iff hC).mp (ofReal_integral_exp hint ▸ hle)⟩

private lemma lintegral_psiOrlicz_two_add_one [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (Y : Ω → ℝ) (c : ℝ) :
    (∫⁻ ω, ENNReal.ofReal (psiOrlicz 2 (|Y ω| / c)) ∂P) + 1 =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (Y ω ^ 2 / c ^ 2)) ∂P := by
  have hpt (ω : Ω) : ENNReal.ofReal (psiOrlicz 2 (|Y ω| / c)) + 1 =
      ENNReal.ofReal (Real.exp (Y ω ^ 2 / c ^ 2)) := by
    have hpow : (|Y ω| / c) ^ (2 : ℝ) = Y ω ^ 2 / c ^ 2 := by
      rw [Real.rpow_two, div_pow, sq_abs]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by
      rw [psiOrlicz_def, hpow]; exact sub_nonneg.mpr (Real.one_le_exp (by positivity)))
      zero_le_one, psiOrlicz_def, hpow, sub_add_cancel]
  rw [← lintegral_congr hpt, lintegral_add_right _ measurable_const, lintegral_const,
    measure_univ, mul_one]

/-! ### 1. Probability-space exponential-integral characterization for `eOrliczPsiNorm 2` -/

section OrliczCharacterization

variable [MeasurableSpace Ω]

/-- Distributional invariance of `eOrliczPsiNorm` under `HasLaw`. -/
theorem HasLaw.eOrliczPsiNorm_eq {P : Measure Ω} {μ : Measure ℝ} {Y : Ω → ℝ}
    (hY : HasLaw Y μ P) (α : ℝ) : eOrliczPsiNorm α Y P = eOrliczPsiNorm α id μ := by
  simp only [eOrliczPsiNorm_def]
  simp_rw [show ∀ c : ℝ≥0,
      ∫⁻ ω, ENNReal.ofReal (psiOrlicz α (|Y ω| / (c : ℝ))) ∂P =
        ∫⁻ x, ENNReal.ofReal (psiOrlicz α (|id x| / (c : ℝ))) ∂μ from fun c ↦ by
    have hm : Measurable fun x : ℝ ↦ ENNReal.ofReal (psiOrlicz α (|id x| / (c : ℝ))) := by
      simp only [psiOrlicz_def, id_eq]
      exact (((continuous_abs.measurable.div_const (c : ℝ)).pow_const α).exp.sub_const
        1).ennreal_ofReal
    rw [← hY.map_eq, lintegral_map' hm.aemeasurable hY.aemeasurable]; rfl]

/-- Equivalence between `eOrliczPsiNorm α Y P ≤ ENNReal.ofReal b` (`0 ≤ b`) and
`MemOrliczPsi α Y P ∧ psiOrliczNorm α Y P ≤ b`. -/
theorem eOrliczPsiNorm_le_ofReal_iff_memOrliczPsi {P : Measure Ω} {α b : ℝ} (hb : 0 ≤ b)
    {Y : Ω → ℝ} : eOrliczPsiNorm α Y P ≤ ENNReal.ofReal b ↔
      MemOrliczPsi α Y P ∧ psiOrliczNorm α Y P ≤ b := by
  rw [memOrliczPsi_iff, psiOrliczNorm_def]
  refine ⟨fun h ↦ ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top h,
    ENNReal.toReal_le_of_le_ofReal hb h⟩, fun ⟨hne, hle⟩ ↦ ?_⟩
  simpa only [ENNReal.ofReal_toReal hne] using ENNReal.ofReal_le_ofReal hle

/-- On a probability space, `eOrliczPsiNorm 2 Y P` agrees identically with the exponential
Orlicz infimum `⨅ r > 0, (∫⁻ ω, ENNReal.ofReal (exp (Y ω ^ 2 / r ^ 2)) ∂P ≤ 2), r`. -/
theorem eOrliczPsiNorm_two_eq_iInf_lintegral_exp {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : Ω → ℝ) : eOrliczPsiNorm 2 Y P = ⨅ (r : ℝ≥0) (_ : 0 < r)
      (_ : ∫⁻ ω, ENNReal.ofReal (Real.exp (Y ω ^ 2 / (r : ℝ) ^ 2)) ∂P ≤ 2), (r : ℝ≥0∞) := by
  simp only [eOrliczPsiNorm_def]
  congr 1; ext r; congr 1; ext _
  rw [← ENNReal.add_le_add_iff_right (c := (1 : ℝ≥0∞)) ENNReal.one_ne_top,
    lintegral_psiOrlicz_two_add_one, one_add_one_eq_two]

/-- Characterization of `eOrliczPsiNorm 2 Y P ≤ ENNReal.ofReal b` for `0 < b` on a probability
space via `∫⁻ ω, ENNReal.ofReal (Real.exp (Y ω ^ 2 / b ^ 2)) ∂P ≤ 2`. -/
theorem eOrliczPsiNorm_two_le_ofReal_iff {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY : AEMeasurable Y P) {b : ℝ} (hb : 0 < b) :
    eOrliczPsiNorm 2 Y P ≤ ENNReal.ofReal b ↔
      ∫⁻ ω, ENNReal.ofReal (Real.exp (Y ω ^ 2 / b ^ 2)) ∂P ≤ 2 := by
  let bNN : ℝ≥0 := ⟨b, hb.le⟩
  rw [show ENNReal.ofReal b = (bNN : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal (p := bNN),
    eOrliczPsiNorm_le_coe_iff zero_lt_two hY.aestronglyMeasurable (c := bNN) (NNReal.coe_pos.mp hb),
    ← ENNReal.add_le_add_iff_right (c := (1 : ℝ≥0∞)) ENNReal.one_ne_top,
    lintegral_psiOrlicz_two_add_one, one_add_one_eq_two]
  rfl

/-- For `0 < b` and `eOrliczPsiNorm 2 Y P ≤ ENNReal.ofReal b` on a probability space,
`exp (Y^2 / b^2)` is `P`-integrable with integral at most `2`. -/
theorem lintegral_exp_sq_div_le_two_of_eOrliczPsiNorm_le {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : AEMeasurable Y P) {b : ℝ} (hb : 0 < b)
    (hnorm : eOrliczPsiNorm 2 Y P ≤ ENNReal.ofReal b) :
    Integrable (fun ω ↦ Real.exp (Y ω ^ 2 / b ^ 2)) P ∧ ∫ ω, Real.exp (Y ω ^ 2 / b ^ 2) ∂P ≤ 2 :=
  integrable_and_integral_exp_of_lintegral_le (C := 2) zero_le_two
    ((hY.pow_const 2).div_const _).exp
    (((eOrliczPsiNorm_two_le_ofReal_iff hY hb).mp hnorm).trans_eq (by norm_num))

end OrliczCharacterization

/-! ### 2. Analytic inequality and sub-Gaussian MGF bridge -/

section SubGaussianBridge

/-- Elementary exponential-quadratic inequality `exp u ≤ u + exp (u ^ 2)` for every `u : ℝ`. -/
theorem exp_le_add_exp_sq (u : ℝ) : Real.exp u ≤ u + Real.exp (u ^ 2) := by
  rcases le_or_gt u 0 with hu0 | hu0
  · let g : ℝ → ℝ := fun t ↦ Real.exp (t ^ 2) - t - Real.exp (-t)
    have hg_deriv (t : ℝ) : HasDerivAt g (2 * t * Real.exp (t ^ 2) - 1 + Real.exp (-t)) t :=
      ((((hasDerivAt_pow 2 t).exp).sub (hasDerivAt_id' t)).sub
        ((hasDerivAt_id' t).neg.exp)).congr_deriv (by dsimp; ring)
    have hg0 := (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (fun _ _ ↦ by fun_prop)
      (fun t _ ↦ (hg_deriv t).hasDerivWithinAt) fun t ht ↦ by
        have ht0 : 0 ≤ t := interior_subset ht
        nlinarith [Real.one_le_exp (sq_nonneg t), Real.add_one_le_exp (-t)])
      le_rfl (neg_nonneg.mpr hu0) (neg_nonneg.mpr hu0)
    simp only [g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.exp_zero, sub_zero,
      neg_zero, sub_self, neg_sq, neg_neg] at hg0; linarith
  · rcases le_or_gt 1 u with hu1 | hu1
    · linarith [Real.exp_le_exp.mpr (show u ≤ u ^ 2 by nlinarith)]
    · let f : ℝ → ℝ := fun t ↦ t + Real.exp (t ^ 2) - Real.exp t
      let f' : ℝ → ℝ := fun t ↦ 1 + 2 * t * Real.exp (t ^ 2) - Real.exp t
      have hf'_deriv (t : ℝ) : HasDerivAt f' ((2 + 4 * t ^ 2) * Real.exp (t ^ 2) - Real.exp t) t :=
        (((hasDerivAt_const t (1 : ℝ)).add (((hasDerivAt_id' t).const_mul 2).mul
          ((hasDerivAt_pow 2 t).exp))).sub (Real.hasDerivAt_exp t)).congr_deriv (by ring)
      have hf'_mono : MonotoneOn f' (Icc 0 1) := monotoneOn_of_hasDerivWithinAt_nonneg
        (convex_Icc 0 1) (fun _ _ ↦ by fun_prop) (fun t _ ↦ (hf'_deriv t).hasDerivWithinAt)
        fun t ht ↦ by
          have htI : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
          have hconv : Real.exp t ≤ (1 - t) * Real.exp 0 + t * Real.exp 1 := by
            simpa [smul_eq_mul] using convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
              (sub_nonneg.mpr htI.2) htI.1 (by ring)
          have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
          have hexp_u : Real.exp t ≤ 1 + 2 * t := by
            simp only [Real.exp_zero, mul_one] at hconv; nlinarith [htI.1]
          have hpoly : 1 + 2 * t ≤ (2 + 4 * t ^ 2) * (1 + t ^ 2) := by
            nlinarith [sq_nonneg (1 - t), sq_nonneg t]
          linarith [Real.add_one_le_exp (t ^ 2), mul_le_mul_of_nonneg_left
            (by linarith [Real.add_one_le_exp (t ^ 2)] : 1 + t ^ 2 ≤ Real.exp (t ^ 2))
            (by positivity : 0 ≤ 2 + 4 * t ^ 2)]
      have hf_deriv (t : ℝ) : HasDerivAt f (f' t) t := (((hasDerivAt_id' t).add
        ((hasDerivAt_pow 2 t).exp)).sub (Real.hasDerivAt_exp t)).congr_deriv (by dsimp [f']; ring)
      have hf0 := (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) (fun _ _ ↦ by fun_prop)
        (fun t _ ↦ (hf_deriv t).hasDerivWithinAt) fun t ht ↦ by
          have h0 := hf'_mono ⟨le_rfl, zero_le_one⟩ (interior_subset ht) (interior_subset ht).1
          simpa [f'] using h0) ⟨le_rfl, zero_le_one⟩ ⟨hu0.le, hu1.le⟩ hu0.le
      simp only [f, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.exp_zero,
        zero_add, sub_self] at hf0; linarith

/-- **Orlicz-to-MGF bridge**: centered `Y` with `eOrliczPsiNorm 2 Y P ≤ ENNReal.ofReal b`
(`0 ≤ b`) satisfies `HasSubgaussianMGF Y (2 * Real.toNNReal (b ^ 2)) P`. -/
theorem hasSubgaussianMGF_of_eOrliczPsiNorm_le [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P) (hmean : ∫ ω, Y ω ∂P = 0)
    {b : ℝ} (hb : 0 ≤ b) (hnorm : eOrliczPsiNorm 2 Y P ≤ ENNReal.ofReal b) :
    HasSubgaussianMGF Y (2 * Real.toNNReal (b ^ 2)) P := by
  rcases hb.eq_or_lt with rfl | hb_pos
  · have h0 : eOrliczPsiNorm 2 Y P = 0 := le_antisymm (by simpa using hnorm) zero_le
    simpa using HasSubgaussianMGF.fun_zero.congr
      ((eOrliczPsiNorm_eq_zero_iff zero_lt_two hY.aestronglyMeasurable).mp h0).symm
  obtain ⟨hint_exp, hI_le⟩ :=
    lintegral_exp_sq_div_le_two_of_eOrliczPsiNorm_le hY hb_pos hnorm
  have hquad (t : ℝ) (ω : Ω) : t * Y ω ≤ t ^ 2 * b ^ 2 / 2 + Y ω ^ 2 / (2 * b ^ 2) := by
    have h1 : t * Y ω = (t * b) * (Y ω / b) := by field_simp
    have h2 : Y ω ^ 2 / (2 * b ^ 2) = (Y ω / b) ^ 2 / 2 := by ring
    nlinarith [sq_nonneg (t * b - Y ω / b)]
  have hint_Y : Integrable Y P := Integrable.mono' (hint_exp.const_mul b) hY.aestronglyMeasurable
    (.of_forall fun ω ↦ by
      have hsq : (|Y ω| / b) ^ 2 = Y ω ^ 2 / b ^ 2 := by rw [div_pow, sq_abs]
      have h1 : |Y ω| / b ≤ 1 + Y ω ^ 2 / b ^ 2 := by nlinarith [sq_nonneg (|Y ω| / b - 1)]
      rw [Real.norm_eq_abs]; exact (show |Y ω| = b * (|Y ω| / b) by field_simp) ▸
        mul_le_mul_of_nonneg_left (h1.trans (by linarith [Real.add_one_le_exp (Y ω ^ 2 / b ^ 2)]))
          hb_pos.le)
  have hint_mul (t : ℝ) : Integrable (fun ω ↦ Real.exp (t * Y ω)) P := Integrable.mono'
    (hint_exp.const_mul (Real.exp (t ^ 2 * b ^ 2 / 2))) ((hY.const_mul t).exp.aestronglyMeasurable)
    (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
      exact Real.exp_le_exp.mpr ((hquad t ω).trans (add_le_add_right (div_le_div_of_nonneg_left
        (sq_nonneg _) (sq_pos_of_pos hb_pos) (by nlinarith [sq_pos_of_pos hb_pos])) _)))
  refine ⟨hint_mul, fun t ↦ ?_⟩
  rw [show ((2 * Real.toNNReal (b ^ 2) : ℝ≥0) : ℝ) * t ^ 2 / 2 = t ^ 2 * b ^ 2 by
    push_cast; rw [Real.coe_toNNReal _ (sq_nonneg b)]; ring]
  by_cases htb : |t| * b ≤ 1
  · set α : ℝ := t ^ 2 * b ^ 2; have hα0 : 0 ≤ α := by positivity
    have hα1 : α ≤ 1 := by simpa [α, mul_pow, sq_abs] using pow_le_pow_left₀ (by positivity) htb 2
    have h12 : Integrable (fun ω ↦ t * Y ω + (1 - α)) P :=
      (hint_Y.const_mul t).add (integrable_const (1 - α))
    have hI := integral_mono (hint_mul t) (h12.add (hint_exp.const_mul α)) fun ω ↦ by
      have h1 := exp_le_add_exp_sq (t * Y ω)
      have hc := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (Y ω ^ 2 / b ^ 2))
        (sub_nonneg.mpr hα1) hα0 (by ring)
      have harg : (1 - α) * 0 + α * (Y ω ^ 2 / b ^ 2) = (t * Y ω) ^ 2 := by
        dsimp [α]; field_simp; ring
      simp only [smul_eq_mul, Real.exp_zero, mul_one] at hc; rw [harg] at hc; dsimp; linarith
    simp only [Pi.add_apply] at hI; rw [integral_add h12 (hint_exp.const_mul α), integral_add
      (hint_Y.const_mul t) (integrable_const (1 - α)), integral_const_mul, hmean, mul_zero,
      zero_add, integral_const, probReal_univ, one_smul, integral_const_mul] at hI
    rw [mgf]; nlinarith [mul_le_mul_of_nonneg_left hI_le hα0, Real.add_one_le_exp α]
  · push Not at htb; have htb2 : 1 < t ^ 2 * b ^ 2 := by
      simpa [mul_pow, sq_abs] using pow_lt_pow_left₀ htb zero_le_one two_ne_zero
    have hhalf (ω : Ω) :
        Real.exp (Y ω ^ 2 / (2 * b ^ 2)) ≤ (1 + Real.exp (Y ω ^ 2 / b ^ 2)) / 2 := by
      have hsq : Real.exp (Y ω ^ 2 / (2 * b ^ 2)) ^ 2 = Real.exp (Y ω ^ 2 / b ^ 2) := by
        rw [← Real.exp_natCast_mul]; congr 1; ring
      nlinarith [sq_nonneg (Real.exp (Y ω ^ 2 / (2 * b ^ 2)) - 1)]
    have hint_half : Integrable (fun ω ↦ Real.exp (Y ω ^ 2 / (2 * b ^ 2))) P := Integrable.mono'
      (((integrable_const (1 : ℝ)).add hint_exp).div_const 2)
      (((hY.pow_const 2).div_const _).exp.aestronglyMeasurable) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hhalf ω)
    have hI_half : ∫ ω, Real.exp (Y ω ^ 2 / (2 * b ^ 2)) ∂P ≤ 3 / 2 := by
      have hmono := integral_mono hint_half (((integrable_const (1 : ℝ)).add hint_exp).div_const 2)
        hhalf; simp only [Pi.add_apply] at hmono
      change ∫ ω, Real.exp (Y ω ^ 2 / (2 * b ^ 2)) ∂P ≤
        ∫ ω, (1 + Real.exp (Y ω ^ 2 / b ^ 2)) / 2 ∂P at hmono
      rw [integral_div, integral_add (integrable_const (1 : ℝ)) hint_exp, integral_const,
        probReal_univ, one_smul] at hmono; linarith
    have hexp_half : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
      have h1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
        have hs := Real.sum_le_exp_of_nonneg zero_le_one 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hs; linarith
      have hsq : (3 / 2 : ℝ) ^ 2 ≤ Real.exp (1 / 2) ^ 2 := by
        rw [← Real.exp_natCast_mul]; norm_num; linarith
      nlinarith [Real.exp_nonneg (1 / 2 : ℝ)]
    have hmgf1 : mgf Y P t ≤ (3 / 2 : ℝ) * Real.exp (t ^ 2 * b ^ 2 / 2) := by
      rw [mgf]; refine (integral_mono (hint_mul t) (hint_half.const_mul _) fun ω ↦ by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (hquad t ω)).trans ?_
      rw [integral_const_mul]
      linarith [mul_le_mul_of_nonneg_left hI_half (Real.exp_nonneg (t ^ 2 * b ^ 2 / 2))]
    calc mgf Y P t ≤ (3 / 2 : ℝ) * Real.exp (t ^ 2 * b ^ 2 / 2) := hmgf1
      _ ≤ Real.exp (t ^ 2 * b ^ 2 / 2) * Real.exp (t ^ 2 * b ^ 2 / 2) := mul_le_mul_of_nonneg_right
          (hexp_half.trans (Real.exp_le_exp.mpr (by linarith))) (Real.exp_nonneg _)
      _ = Real.exp (t ^ 2 * b ^ 2) := by rw [← Real.exp_add]; ring_nf

end SubGaussianBridge

/-! ### 3. Direct centered-square sub-gamma MGF bound from the Orlicz norm -/

section OrliczSquare

private lemma exp_le_one_add_add_sq_div_two_mul_exp_abs (u : ℝ) :
    Real.exp u ≤ 1 + u + u ^ 2 / 2 * Real.exp |u| := by
  have hs (x : ℝ) : HasSum (fun k : ℕ ↦ x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x
  have ht : HasSum (fun k : ℕ ↦ u ^ (k + 2) / ((k + 2).factorial : ℝ)) (Real.exp u - (1 + u)) := by
    simpa [Finset.sum_range_succ, Nat.factorial, add_comm] using (hasSum_nat_add_iff' 2).mpr (hs u)
  suffices Real.exp u - (1 + u) ≤ u ^ 2 / 2 * Real.exp |u| by linarith
  rw [← ht.tsum_eq, ← ((hs |u|).mul_left (u ^ 2 / 2)).tsum_eq]
  refine ht.summable.tsum_le_tsum (fun k ↦ (le_abs_self _).trans ?_) ((hs |u|).mul_left _).summable
  have hfac : (2 : ℝ) * (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by exact_mod_cast
    (by simpa [Nat.factorial_succ, mul_assoc] using
      Nat.mul_le_mul_right k.factorial (show 2 ≤ (k + 2) * (k + 1) by nlinarith))
  rw [abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (k + 2).factorial), pow_add, sq_abs,
    mul_comm, show u ^ 2 / 2 * (|u| ^ k / (k.factorial : ℝ)) =
      u ^ 2 * |u| ^ k / (2 * (k.factorial : ℝ)) by ring]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac

private lemma sq_mul_exp_quarter_le {x : ℝ} (hx0 : 0 ≤ x) :
    x ^ 2 * Real.exp (x / 4) ≤ 4 * Real.exp x := by
  set y : ℝ := 3 / 4 * x; have hy0 : 0 ≤ y := by positivity
  have hy2 : y ^ 2 / 2 ≤ Real.exp y := by
    have h := Real.sum_le_exp_of_nonneg hy0 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      zero_add] at h; linarith
  have hx2 : x ^ 2 ≤ 4 * Real.exp (3 / 4 * x) := by
    have hxy : x ^ 2 = 16 / 9 * y ^ 2 := by dsimp [y]; ring
    dsimp [y] at hy2; linarith [Real.exp_nonneg (3 / 4 * x)]
  calc x ^ 2 * Real.exp (x / 4) ≤ 4 * Real.exp (3 / 4 * x) * Real.exp (x / 4) :=
        mul_le_mul_of_nonneg_right hx2 (Real.exp_nonneg _)
    _ = 4 * Real.exp x := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- **Direct centered-square sub-gamma MGF bound**: `Y ^ 2 - ∫ Y ^ 2` satisfies
`HasTwoSidedSubGammaMGF` with `(16 * Real.toNNReal (b ^ 4), 4 * Real.toNNReal (b ^ 2))`. -/
theorem hasTwoSidedSubGammaMGF_sq_sub_integral_of_eOrliczPsiNorm_le [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P) {b : ℝ}
    (hb : 0 ≤ b) (hnorm : eOrliczPsiNorm 2 Y P ≤ ENNReal.ofReal b) :
    HasTwoSidedSubGammaMGF (fun ω ↦ Y ω ^ 2 - ∫ ω', Y ω' ^ 2 ∂P)
      (16 * Real.toNNReal (b ^ 4)) (4 * Real.toNNReal (b ^ 2)) P := by
  rcases hb.eq_or_lt with rfl | hb_pos
  · have h0 : eOrliczPsiNorm 2 Y P = 0 := le_antisymm (by simpa using hnorm) zero_le
    have hsq0 : (fun ω ↦ Y ω ^ 2) =ᵐ[P] fun _ ↦ (0 : ℝ) :=
      ((eOrliczPsiNorm_eq_zero_iff zero_lt_two hY.aestronglyMeasurable).mp h0).mono
        fun _ hω ↦ by simp [hω]
    simpa [integral_congr_ae hsq0] using HasTwoSidedSubGammaMGF.fun_zero.congr
      (hsq0.symm.mono fun _ hω ↦ by dsimp at hω ⊢; linarith)
  obtain ⟨hint_exp, hI_le⟩ :=
    lintegral_exp_sq_div_le_two_of_eOrliczPsiNorm_le hY hb_pos hnorm
  have hsq_int : Integrable (fun ω ↦ Y ω ^ 2) P := Integrable.mono' (hint_exp.const_mul (b ^ 2))
    (hY.pow_const 2).aestronglyMeasurable (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      calc Y ω ^ 2 = b ^ 2 * (Y ω ^ 2 / b ^ 2) := by field_simp
        _ ≤ b ^ 2 * Real.exp (Y ω ^ 2 / b ^ 2) := mul_le_mul_of_nonneg_left
            (by linarith [Real.add_one_le_exp (Y ω ^ 2 / b ^ 2)]) (sq_nonneg b))
  set μ₂ : ℝ := ∫ ω', Y ω' ^ 2 ∂P; rw [hasTwoSidedSubGammaMGF_iff_abs]
  have hc_eq : ((4 * Real.toNNReal (b ^ 2) : ℝ≥0) : ℝ) = 4 * b ^ 2 := by
    push_cast; rw [Real.coe_toNNReal _ (sq_nonneg b)]
  have hv_eq : ((16 * Real.toNNReal (b ^ 4) : ℝ≥0) : ℝ) = 16 * b ^ 4 := by
    push_cast; rw [Real.coe_toNNReal _ (by positivity)]
  have hint_t {t : ℝ} (hct : ((4 * Real.toNNReal (b ^ 2) : ℝ≥0) : ℝ) * |t| < 1) :
      Integrable (fun ω ↦ Real.exp (t * Y ω ^ 2)) P := by
    rw [hc_eq] at hct; refine Integrable.mono' hint_exp
      ((hY.pow_const 2).const_mul t).exp.aestronglyMeasurable (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_abs_self t) (sq_nonneg _)).trans
          ((le_div_iff₀ (sq_pos_of_pos hb_pos)).mpr (by nlinarith [sq_nonneg (Y ω)]))))
  refine ⟨fun t hct ↦ by simpa only [mul_sub, Real.exp_sub, div_eq_inv_mul, ← Real.exp_neg] using
      (hint_t hct).const_mul (Real.exp (-(t * μ₂))), fun t hct ↦ ?_⟩
  have h4bt : 4 * b ^ 2 * |t| < 1 := by rwa [hc_eq] at hct
  have hpt (ω : Ω) : Real.exp (t * Y ω ^ 2) ≤
      1 + t * Y ω ^ 2 + 2 * b ^ 4 * t ^ 2 * Real.exp (Y ω ^ 2 / b ^ 2) := by
    set x : ℝ := Y ω ^ 2 / b ^ 2; have hx0 : 0 ≤ x := by positivity
    have h1 := exp_le_one_add_add_sq_div_two_mul_exp_abs (t * Y ω ^ 2)
    rw [abs_mul, abs_of_nonneg (sq_nonneg (Y ω))] at h1
    have hexp_q : Real.exp (|t| * Y ω ^ 2) ≤ Real.exp (x / 4) := Real.exp_le_exp.mpr (by
      rw [show |t| * Y ω ^ 2 = (|t| * b ^ 2) * x by dsimp [x]; field_simp]
      exact (mul_le_mul_of_nonneg_right (by linarith : |t| * b ^ 2 ≤ 1 / 4) hx0).trans_eq (by ring))
    have htail : (t * Y ω ^ 2) ^ 2 / 2 * Real.exp (|t| * Y ω ^ 2) ≤
        2 * b ^ 4 * t ^ 2 * Real.exp x := by
      rw [show (t * Y ω ^ 2) ^ 2 / 2 = (b ^ 4 * t ^ 2 / 2) * x ^ 2 by dsimp [x]; field_simp]
      calc b ^ 4 * t ^ 2 / 2 * x ^ 2 * Real.exp (|t| * Y ω ^ 2)
          ≤ b ^ 4 * t ^ 2 / 2 * (x ^ 2 * Real.exp (x / 4)) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexp_q (sq_nonneg x)) (by positivity)
        _ ≤ b ^ 4 * t ^ 2 / 2 * (4 * Real.exp x) :=
            mul_le_mul_of_nonneg_left (sq_mul_exp_quarter_le hx0) (by positivity)
        _ = 2 * b ^ 4 * t ^ 2 * Real.exp x := by ring
    linarith
  have h12 : Integrable (fun ω ↦ 1 + t * Y ω ^ 2) P :=
    (integrable_const (1 : ℝ)).add (hsq_int.const_mul t)
  have hmono := integral_mono (hint_t hct) (h12.add (hint_exp.const_mul _)) hpt
  simp only [Pi.add_apply] at hmono; rw [integral_add h12 (hint_exp.const_mul _), integral_add
    (integrable_const (1 : ℝ)) (hsq_int.const_mul t), integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_const_mul] at hmono
  have hI : ∫ ω, Real.exp (t * Y ω ^ 2) ∂P ≤ Real.exp (t * μ₂ + 4 * b ^ 4 * t ^ 2) :=
    (hmono.trans (by nlinarith [show 0 ≤ 2 * b ^ 4 * t ^ 2 by positivity])).trans
      (Real.add_one_le_exp _)
  rw [show mgf (fun ω ↦ Y ω ^ 2 - μ₂) P t = Real.exp (-(t * μ₂)) * ∫ ω, Real.exp (t * Y ω ^ 2) ∂P
    by rw [mgf, ← integral_const_mul]; exact integral_congr_ae (.of_forall fun ω ↦ by
      dsimp; rw [← Real.exp_add]; congr 1; ring)]
  refine (mul_le_mul_of_nonneg_left hI (Real.exp_nonneg _)).trans (Real.exp_add _ _ ▸
    Real.exp_le_exp.mpr ?_)
  rw [hc_eq, hv_eq, show -(t * μ₂) + (t * μ₂ + 4 * b ^ 4 * t ^ 2) = 4 * b ^ 4 * t ^ 2 by ring,
    show 16 * b ^ 4 * t ^ 2 / (2 * (1 - 4 * b ^ 2 * |t|)) =
      8 * b ^ 4 * t ^ 2 / (1 - 4 * b ^ 2 * |t|) by field_simp [sub_ne_zero.mpr h4bt.ne']; ring]
  have h4 : 0 ≤ 4 * b ^ 4 * t ^ 2 := by positivity
  have hv : 0 ≤ 4 * b ^ 2 * |t| := by positivity
  exact (le_div_iff₀ (by linarith)).mpr (by nlinarith)

end OrliczSquare

/-! ### 4. Orlicz Hanson–Wright and Lamperski (2023) inequality -/

section LamperskiHansonWright

private lemma sum_sq_nonneg [Fintype n] (A : Matrix n n ℝ) : 0 ≤ ∑ i : n, ∑ j : n, A i j ^ 2 :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma sum_sq_pos_of_ne_zero [Fintype n] {A : Matrix n n ℝ} (hA : A ≠ 0) :
    0 < ∑ i : n, ∑ j : n, A i j ^ 2 := by
  by_contra hle; push Not at hle; apply hA; ext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    sq_nonneg _).mp (le_antisymm hle (sum_sq_nonneg A)) i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h1 j
    (Finset.mem_univ j))

private lemma hasTwoSidedSubGammaMGF_add_dependent [MeasurableSpace Ω] {P : Measure Ω}
    {Y Z : Ω → ℝ} {v₁ v₂ c : ℝ≥0} (hY : HasTwoSidedSubGammaMGF Y v₁ c P)
    (hZ : HasTwoSidedSubGammaMGF Z v₂ c P) :
    HasTwoSidedSubGammaMGF (fun ω ↦ Y ω + Z ω) (2 * (v₁ + v₂)) (2 * c) P := by
  rw [hasTwoSidedSubGammaMGF_iff_abs]
  have h2t {t : ℝ} (ht : ((2 * c : ℝ≥0) : ℝ) * |t| < 1) : (c : ℝ) * |2 * t| < 1 := by
    rw [abs_mul, abs_of_pos two_pos]; push_cast at ht; linarith
  have hmem (W : Ω → ℝ) (v : ℝ≥0) (hW : HasTwoSidedSubGammaMGF W v c P) {t : ℝ}
      (hct : ((2 * c : ℝ≥0) : ℝ) * |t| < 1) : MemLp (fun ω ↦ Real.exp (t * W ω)) 2 P := by
    rw [memLp_two_iff_integrable_sq ((hW.right.aemeasurable.const_mul t).exp.aestronglyMeasurable)]
    simpa [← Real.exp_natCast_mul, mul_assoc] using hW.integrable_exp_mul (h2t hct)
  refine ⟨fun t hct ↦ by
      have hmul : Integrable (fun ω ↦ Real.exp (t * Y ω) * Real.exp (t * Z ω)) P :=
        (hmem Y v₁ hY hct).integrable_mul (hmem Z v₂ hZ hct)
      simpa only [mul_add, Real.exp_add] using hmul, fun t hct ↦ ?_⟩
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2) Real.HolderConjugate.two_two
    (.of_forall fun _ ↦ (Real.exp_pos _).le) (.of_forall fun _ ↦ (Real.exp_pos _).le)
    (by simpa using hmem Y v₁ hY hct) (by simpa using hmem Z v₂ hZ hct)
  simp_rw [show ∀ (W : Ω → ℝ) (ω : Ω), Real.exp (t * W ω) ^ (2 : ℝ) = Real.exp (2 * t * W ω)
    from fun W ω ↦ by rw [← Real.exp_mul]; congr 1; ring] at hcs
  have hden : (0 : ℝ) < 1 - ((2 * c : ℝ≥0) : ℝ) * |t| := sub_pos.mpr hct
  refine (show mgf (fun ω ↦ Y ω + Z ω) P t ≤ mgf Y P (2 * t) ^ (1 / 2 : ℝ) *
      mgf Z P (2 * t) ^ (1 / 2 : ℝ) by simpa only [mgf, mul_add, Real.exp_add] using hcs).trans
    ((mul_le_mul (Real.rpow_le_rpow mgf_nonneg (hY.mgf_le (h2t hct)) (by positivity))
      (Real.rpow_le_rpow mgf_nonneg (hZ.mgf_le (h2t hct)) (by positivity))
      (Real.rpow_nonneg mgf_nonneg _) (Real.rpow_nonneg (Real.exp_nonneg _) _)).trans_eq ?_)
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, show (c : ℝ) * |2 * t| =
    ((2 * c : ℝ≥0) : ℝ) * |t| by rw [abs_mul, abs_of_pos two_pos]; push_cast; ring]
  congr 1; push_cast at hden ⊢; field_simp [hden.ne']

private lemma exp_neg_bernstein_le_exp_neg_min {a b v c t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : b ≤ a) (hv : 0 < v) (hc : 0 < c) (ht : 0 ≤ t) :
    Real.exp (-t ^ 2 / (2 * (a * v + b * c * t))) ≤
      Real.exp (-(1 / (4 * a) : ℝ) * min (t ^ 2 / v) (t / c)) := by
  refine Real.exp_le_exp.mpr ?_; rw [neg_div, neg_mul, neg_le_neg_iff]
  rcases le_total (b * c * t) (a * v) with hcv | hvc
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans
      ((le_of_eq (show (1 / (4 * a) : ℝ) * (t ^ 2 / v) = t ^ 2 / (4 * (a * v)) by ring)).trans
        (div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith)))
  · have ht_pos : 0 < t := by
      by_contra hle; push Not at hle; nlinarith [mul_pos ha hv, mul_pos hb hc]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans
      ((le_of_eq (show (1 / (4 * a) : ℝ) * (t / c) = t ^ 2 / (4 * (a * c * t)) by
        have := mul_pos hc ht_pos; field_simp)).trans (div_le_div_of_nonneg_left (sq_nonneg t)
          (by positivity) (by nlinarith [mul_pos hc ht_pos])))

/-- **Orlicz Hanson–Wright sub-gamma MGF bound**: parameters
`(128 * Real.toNNReal (b ^ 4) * Real.toNNReal (∑ i, ∑ j, A i j ^ 2),
  16 * Real.toNNReal (b ^ 2) * ‖A‖₊)`. -/
theorem iIndepFun.hasTwoSidedSubGammaMGF_quadForm_sub_integral_of_eOrliczPsiNorm
    [Fintype n] [DecidableEq n] [MeasurableSpace Ω] {P : Measure Ω} {ζ : n → Ω → ℝ}
    (hindep : iIndepFun ζ P) (hζm : ∀ i, AEMeasurable (ζ i) P)
    (hζ0 : ∀ i, ∫ ω, ζ i ω ∂P = 0) {b : ℝ} (hb : 0 ≤ b)
    (hζ : ∀ i, eOrliczPsiNorm 2 (ζ i) P ≤ ENNReal.ofReal b) (A : Matrix n n ℝ) :
    HasTwoSidedSubGammaMGF (fun ω ↦ quadForm A ζ ω - ∫ ω', quadForm A ζ ω' ∂P)
      (128 * Real.toNNReal (b ^ 4) * Real.toNNReal (∑ i : n, ∑ j : n, A i j ^ 2))
      (16 * Real.toNNReal (b ^ 2) * ‖A‖₊) P := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  set K : ℝ≥0 := 2 * Real.toNNReal (b ^ 2)
  have hX : ∀ i, HasSubgaussianMGF (ζ i) K P :=
    fun i ↦ hasSubgaussianMGF_of_eOrliczPsiNorm_le (hζm i) (hζ0 i) hb (hζ i)
  have hK2 : K ^ 2 = 4 * Real.toNNReal (b ^ 4) := by
    apply NNReal.coe_injective; simp only [K, NNReal.coe_pow, NNReal.coe_mul, NNReal.coe_ofNat,
      Real.coe_toNNReal _ (sq_nonneg b), Real.coe_toNNReal _ (by positivity : 0 ≤ b ^ 4)]; ring
  rw [integral_quadForm_eq_sum_diag A hindep (fun i ↦ (hX i).integrable)
    (fun i ↦ ((hX i).memLp 2).integrable_sq) hζ0,
    show (fun ω ↦ quadForm A ζ ω - ∑ i : n, A i i * ∫ ω', ζ i ω' ^ 2 ∂P) = fun ω ↦
      (∑ i : n, A i i * (ζ i ω ^ 2 - ∫ ω', ζ i ω' ^ 2 ∂P)) + quadForm A.offDiagPart ζ ω from
    funext fun ω ↦ by rw [quadForm_eq_diag_add_offDiag, ← sub_add_eq_add_sub,
      ← Finset.sum_sub_distrib]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  have hdiag_sum := HasTwoSidedSubGammaMGF.sum_of_iIndepFun
    (hindep.comp (fun i x ↦ A i i * (x ^ 2 - ∫ ω', ζ i ω' ^ 2 ∂P)) fun _ ↦ by fun_prop)
    (s := Finset.univ)
    (fun i _ ↦ (hasTwoSidedSubGammaMGF_sq_sub_integral_of_eOrliczPsiNorm_le
      (hζm i) hb (hζ i)).const_mul (A i i))
  simp only [Function.comp_def] at hdiag_sum
  have hdiag_mono := hdiag_sum.mono le_rfl (Finset.sup_le fun i _ ↦ by
    have hi : ‖A i i‖₊ ≤ ‖A‖₊ := by exact_mod_cast Matrix.abs_diag_le_l2_opNorm A i
    calc ‖A i i‖₊ * (4 * Real.toNNReal (b ^ 2))
        ≤ ‖A‖₊ * (4 * Real.toNNReal (b ^ 2)) := mul_le_mul_of_nonneg_right hi zero_le
      _ ≤ 4 * K * ‖A‖₊ := by
          change ((‖A‖₊ * (4 * Real.toNNReal (b ^ 2)) : ℝ≥0) : ℝ) ≤ ((4 * K * ‖A‖₊ : ℝ≥0) : ℝ)
          push_cast [K]; rw [Real.coe_toNNReal _ (sq_nonneg b)]
          nlinarith [norm_nonneg A, sq_nonneg b])
  refine (hasTwoSidedSubGammaMGF_add_dependent hdiag_mono
    (hindep.hasTwoSidedSubGammaMGF_quadForm_offDiagPart hX A)).mono ?_ ?_
  · change ((2 * ((∑ i : n, ‖A i i‖₊ ^ 2 * (16 * Real.toNNReal (b ^ 4))) +
        16 * K ^ 2 * Real.toNNReal (∑ i : n, ∑ j : n, A.offDiagPart i j ^ 2)) : ℝ≥0) : ℝ) ≤
      ((128 * Real.toNNReal (b ^ 4) * Real.toNNReal (∑ i : n, ∑ j : n, A i j ^ 2) : ℝ≥0) : ℝ)
    rw [hK2]; push_cast; rw [Real.coe_toNNReal _ (by positivity : 0 ≤ b ^ 4),
      Real.coe_toNNReal _ (sum_sq_nonneg A.offDiagPart), Real.coe_toNNReal _ (sum_sq_nonneg A)]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [← Finset.sum_mul, ← Matrix.sum_diag_sq_add_sum_offDiagPart_sq A]
    nlinarith [show 0 ≤ ∑ i : n, A i i ^ 2 from Finset.sum_nonneg fun _ _ ↦ sq_nonneg _,
      sum_sq_nonneg A.offDiagPart, show (0 : ℝ) ≤ b ^ 4 by positivity]
  · exact le_of_eq (by
      apply NNReal.coe_injective; push_cast [K]; rw [Real.coe_toNNReal _ (sq_nonneg b)]; ring)

/-- **Two-sided Orlicz Hanson–Wright inequality**: for `0 < b`, `A ≠ 0`, `ε ≥ 0`,
`P.real {ω | ε ≤ |quadForm A ζ ω - ∫ quadForm A ζ|}` meets the `c_HW = 2048` `min`-tail bound. -/
theorem iIndepFun.measureReal_abs_quadForm_sub_integral_ge_le_of_eOrliczPsiNorm
    [Fintype n] [DecidableEq n] [MeasurableSpace Ω] {P : Measure Ω} {ζ : n → Ω → ℝ}
    (hindep : iIndepFun ζ P) (hζm : ∀ i, AEMeasurable (ζ i) P)
    (hζ0 : ∀ i, ∫ ω, ζ i ω ∂P = 0) {b : ℝ} (hb : 0 < b)
    (hζ : ∀ i, eOrliczPsiNorm 2 (ζ i) P ≤ ENNReal.ofReal b)
    {A : Matrix n n ℝ} (hA : A ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |quadForm A ζ ω - ∫ ω', quadForm A ζ ω' ∂P|} ≤
      2 * Real.exp (-(1 / 2048 : ℝ) *
        min (ε ^ 2 / (b ^ 4 * ∑ i : n, ∑ j : n, A i j ^ 2)) (ε / (b ^ 2 * ‖A‖))) := by
  have := norm_pos_iff.mpr hA; have := sum_sq_pos_of_ne_zero hA
  have hsg := (hindep.hasTwoSidedSubGammaMGF_quadForm_sub_integral_of_eOrliczPsiNorm hζm hζ0
    hb.le hζ A).measureReal_abs_ge_le hε
  push_cast at hsg; rw [Real.coe_toNNReal _ (by positivity : 0 ≤ b ^ 4),
    Real.coe_toNNReal _ (sum_sq_nonneg A), Real.coe_toNNReal _ (sq_nonneg b)] at hsg
  have h512 := exp_neg_bernstein_le_exp_neg_min (a := 128) (b := 16)
    (v := b ^ 4 * ∑ i : n, ∑ j : n, A i j ^ 2) (c := b ^ 2 * ‖A‖)
    (by norm_num) (by norm_num) (by norm_num) (by positivity) (by positivity) hε
  have h2048 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num :
    -(1 / (4 * 128) : ℝ) ≤ -(1 / 2048 : ℝ)) (le_min (by positivity) (by positivity) :
      0 ≤ min (ε ^ 2 / (b ^ 4 * ∑ i : n, ∑ j : n, A i j ^ 2)) (ε / (b ^ 2 * ‖A‖))))
  refine hsg.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  calc Real.exp (-ε ^ 2 / (2 * (128 * b ^ 4 * ∑ i : n, ∑ j : n, A i j ^ 2 +
          16 * b ^ 2 * ‖A‖ * ε)))
      = Real.exp (-ε ^ 2 / (2 * (128 * (b ^ 4 * ∑ i : n, ∑ j : n, A i j ^ 2) +
          16 * (b ^ 2 * ‖A‖) * ε))) := by ring_nf
    _ ≤ _ := h512.trans h2048

/-- **Lamperski (2023) Hanson–Wright inequality**: one-sided tail
`P.real {ω | ε < quadForm A ζ ω - ∫ ω', quadForm A ζ ω' ∂P}` with universal constant `2048`. -/
theorem iIndepFun.measureReal_quadForm_sub_integral_gt_le_lamperski
    [Fintype n] [DecidableEq n] [MeasurableSpace Ω] {P : Measure Ω} {ζ : n → Ω → ℝ}
    (hindep : iIndepFun ζ P) (hζm : ∀ i, AEMeasurable (ζ i) P)
    (hζ0 : ∀ i, ∫ ω, ζ i ω ∂P = 0) {b : ℝ} (hb : 0 < b)
    (hζ : ∀ i, eOrliczPsiNorm 2 (ζ i) P ≤ ENNReal.ofReal b)
    {A : Matrix n n ℝ} (hA : A ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε < quadForm A ζ ω - ∫ ω', quadForm A ζ ω' ∂P} ≤
      2 * Real.exp (-(1 / 2048 : ℝ) *
        min (ε ^ 2 / (b ^ 4 * ∑ i : n, ∑ j : n, A i j ^ 2)) (ε / (b ^ 2 * ‖A‖))) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  exact (measureReal_mono (ofPred_subset_ofPred.mpr
      fun _ hω ↦ hω.le.trans (le_abs_self _))).trans
    (hindep.measureReal_abs_quadForm_sub_integral_ge_le_of_eOrliczPsiNorm
      hζm hζ0 hb hζ hA hε)

/-- Real-norm variant of `iIndepFun.measureReal_quadForm_sub_integral_gt_le_lamperski` in terms of
`MemOrliczPsi 2` and `psiOrliczNorm 2`. -/
theorem iIndepFun.measureReal_quadForm_sub_integral_gt_le_of_psiOrliczNorm
    [Fintype n] [DecidableEq n] [MeasurableSpace Ω] {P : Measure Ω} {ζ : n → Ω → ℝ}
    (hindep : iIndepFun ζ P) (hζm : ∀ i, AEMeasurable (ζ i) P)
    (hζ0 : ∀ i, ∫ ω, ζ i ω ∂P = 0) {b : ℝ} (hb : 0 < b)
    (hζ_mem : ∀ i, MemOrliczPsi 2 (ζ i) P) (hζ : ∀ i, psiOrliczNorm 2 (ζ i) P ≤ b)
    {A : Matrix n n ℝ} (hA : A ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε < quadForm A ζ ω - ∫ ω', quadForm A ζ ω' ∂P} ≤
      2 * Real.exp (-(1 / 2048 : ℝ) *
        min (ε ^ 2 / (b ^ 4 * ∑ i : n, ∑ j : n, A i j ^ 2)) (ε / (b ^ 2 * ‖A‖))) :=
  hindep.measureReal_quadForm_sub_integral_gt_le_lamperski hζm hζ0 hb
    (fun i ↦ (eOrliczPsiNorm_le_ofReal_iff_memOrliczPsi hb.le).mpr ⟨hζ_mem i, hζ i⟩) hA hε

end LamperskiHansonWright

/-! ### 5. Concrete Orlicz witnesses and sharpness counterexamples -/

section Witnesses

private lemma exp_one_fourth_le_two : Real.exp (1 / 4 : ℝ) ≤ 2 := by
  have h4 : Real.exp (1 / 4 : ℝ) ^ 4 = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
  have h1 : Real.exp 1 < 2 ^ 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  by_contra hlt; push Not at hlt; linarith [pow_lt_pow_left₀ hlt zero_le_two (by norm_num : 4 ≠ 0)]

/-- Upper $\psi_2$-norm bound for the standard Gaussian law: `≤ ENNReal.ofReal 2`. -/
theorem eOrliczPsiNorm_two_id_gaussianReal_le :
    eOrliczPsiNorm 2 id (gaussianReal 0 1) ≤ ENNReal.ofReal 2 := by
  rw [eOrliczPsiNorm_two_le_ofReal_iff aemeasurable_id zero_lt_two]
  have hlt : 2 * (1 : ℝ) * (2 ^ 2)⁻¹ < 1 := by norm_num
  have hint : Integrable (fun x : ℝ ↦ Real.exp (x ^ 2 / 2 ^ 2)) (gaussianReal 0 1) := by
    simpa [integrableExpSet, one_mul, div_eq_inv_mul] using
      (TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff (2 ^ 2 : ℝ)⁻¹ 1).mpr hlt
  have hmgf := TauCeti.Probability.mgf_mul_sq_gaussianReal (w := (2 ^ 2 : ℝ)⁻¹) (t := 1) hlt
  simp only [mgf, one_mul, mul_one, ← div_eq_inv_mul] at hmgf
  simp only [id_eq]; rw [← ofReal_integral_exp hint, hmgf]
  refine (ENNReal.ofReal_le_ofReal ?_).trans_eq (by norm_num : ENNReal.ofReal 2 = 2)
  rw [show (1 - 2 * ((2 : ℝ) ^ 2)⁻¹ : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow zero_le_two,
    ← Real.rpow_neg zero_le_two, show -(-1 / 2 : ℝ) = (1 / 2 : ℝ) by norm_num]
  exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq (Real.rpow_one 2)

/-- Non-sub-Gaussian witness: `laplaceMeasure 0 1` has infinite $\psi_2$-norm (`⊤`). -/
theorem eOrliczPsiNorm_two_id_laplaceMeasure :
    eOrliczPsiNorm 2 id (TauCeti.Probability.laplaceMeasure 0 1) = ⊤ := by
  have : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one 0
  rw [eOrliczPsiNorm_two_eq_iInf_lintegral_exp, iInf_eq_top]; intro r
  rw [iInf_eq_top]; intro hr; rw [iInf_eq_top]; intro hle
  obtain ⟨hint, _⟩ := integrable_and_integral_exp_of_lintegral_le (C := 2) zero_le_two
    (by fun_prop) (hle.trans_eq (by norm_num))
  have hint_2x : Integrable (fun x : ℝ ↦ Real.exp (2 * x))
      (TauCeti.Probability.laplaceMeasure 0 1) :=
    Integrable.mono' (hint.const_mul (Real.exp ((r : ℝ) ^ 2))) (by fun_prop) (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hcross : 2 * x = 2 * (x / (r : ℝ)) * (r : ℝ) := by field_simp
      have hdiv : (x / (r : ℝ)) ^ 2 = x ^ 2 / (r : ℝ) ^ 2 := div_pow _ _ _
      change 2 * x ≤ (r : ℝ) ^ 2 + x ^ 2 / (r : ℝ) ^ 2
      nlinarith [sq_nonneg (x / (r : ℝ) - (r : ℝ))])
  have hmem := (TauCeti.Probability.integrable_exp_mul_laplaceMeasure_iff (b := 1)
    zero_lt_one 0 2).mp hint_2x
  norm_num at hmem

/-- Uncentered sharpness witness: `Measure.dirac 1` has finite $\psi_2$-norm yet fails
`HasSubgaussianMGF` for every `K : ℝ≥0`. -/
theorem exists_nontrivial_eOrliczPsiNorm_le_and_not_hasSubgaussianMGF :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω) (Y : Ω → ℝ),
      IsProbabilityMeasure P ∧ AEMeasurable Y P ∧ eOrliczPsiNorm 2 Y P ≤ ENNReal.ofReal 2 ∧
        ∫ ω, Y ω ∂P ≠ 0 ∧ ∀ K : ℝ≥0, ¬ HasSubgaussianMGF Y K P := by
  refine ⟨ℝ, inferInstance, inferInstance, Measure.dirac (1 : ℝ), id, inferInstance,
    aemeasurable_id, ?_, by simp, fun K hK ↦ by have := hK.integral_eq_zero; simp at this⟩
  rw [eOrliczPsiNorm_two_le_ofReal_iff aemeasurable_id zero_lt_two,
    lintegral_dirac' _ (Measurable.ennreal_ofReal (by fun_prop))]
  simp only [id_eq, one_pow]
  exact (ENNReal.ofReal_le_ofReal (by norm_num; exact exp_one_fourth_le_two)).trans_eq (by norm_num)

/-- Concrete nontrivial `Fin 2` witness confirming non-vacuity of
`iIndepFun.measureReal_quadForm_sub_integral_gt_le_lamperski` on `Measure.pi` of Rademacher laws. -/
theorem exists_nontrivial_lamperski_hansonWright_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (A : Matrix (Fin 2) (Fin 2) ℝ) (ζ : Fin 2 → Ω → ℝ),
      IsProbabilityMeasure P ∧ A ≠ 0 ∧ iIndepFun ζ P ∧
        (∀ i, AEMeasurable (ζ i) P) ∧ (∀ i, ∫ ω, ζ i ω ∂P = 0) ∧
        (∀ i, eOrliczPsiNorm 2 (ζ i) P ≤ ENNReal.ofReal 2) ∧
        P.real {ω | 1 < quadForm A ζ ω - ∫ ω', quadForm A ζ ω' ∂P} ≤
          2 * Real.exp (-(1 / 2048 : ℝ) *
            min (1 ^ 2 / (2 ^ 4 * ∑ i : Fin 2, ∑ j : Fin 2, A i j ^ 2))
              (1 / (2 ^ 2 * ‖A‖))) := by
  let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let ζ : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
  have hind : iIndepFun ζ P := iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hlaw (i : Fin 2) : HasLaw (ζ i) TauCeti.Probability.rademacherMeasure P :=
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  have hrad := memOrliczPsi_id_rademacherMeasure zero_lt_two
  have hnorm (i : Fin 2) : eOrliczPsiNorm 2 (ζ i) P ≤ ENNReal.ofReal 2 := by
    rw [(hlaw i).eOrliczPsiNorm_eq 2, ← ENNReal.ofReal_toReal hrad.1, ← psiOrliczNorm_def, hrad.2]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlog : 1 / 4 ≤ Real.log 2 := by
      simpa using Real.log_le_log (Real.exp_pos (1 / 4 : ℝ)) exp_one_fourth_le_two
    have hsq : (1 / (Real.log 2) ^ (1 / (2 : ℝ))) ^ 2 ≤ 2 ^ 2 := by
      rw [div_pow, one_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by linarith)]
      exact (div_le_iff₀ (by linarith)).mpr (by linarith)
    exact le_of_sq_le_sq hsq zero_le_two
  exact ⟨Fin 2 → ℝ, inferInstance, inferInstance, P, A, ζ, inferInstance, one_ne_zero, hind,
    fun i ↦ (hlaw i).aemeasurable,
    fun i ↦ by rw [(hlaw i).integral_eq, TauCeti.Probability.integral_id_rademacherMeasure],
    hnorm, hind.measureReal_quadForm_sub_integral_gt_le_lamperski
      (fun i ↦ (hlaw i).aemeasurable)
      (fun i ↦ by rw [(hlaw i).integral_eq, TauCeti.Probability.integral_id_rademacherMeasure])
      zero_lt_two hnorm one_ne_zero zero_le_one⟩

end Witnesses

end ProbabilityTheory

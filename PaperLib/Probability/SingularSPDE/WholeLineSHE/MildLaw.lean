module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs

import PaperLib.Analysis.MeanInequalities.RealClamp
import PaperLib.Probability.CharacteristicFunction.ContinuousMap
import PaperLib.Probability.SingularSPDE.WholeLineSHE.HeatEstimates
import PaperLib.Probability.SingularSPDE.WholeLineSHE.MildExistence
import PaperLib.Probability.SingularSPDE.WholeLineSHE.MildUniqueness
import PaperLib.Probability.SingularSPDE.WholeLineSHE.MomentVolterra
import PaperLib.Probability.SingularSPDE.WholeLineSHE.PathLaw
import PaperLib.Probability.SingularSPDE.WholeLineSHE.PicardBounds
import PaperLib.Probability.SingularSPDE.WholeLineSHE.VolterraGronwall
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshMoments
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshShift
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Path-Law Uniqueness for Whole-Line Mild SHE Solutions

Establishes (under standard Lean axioms) law uniqueness `wholeLineMildShe_law_unique` for mild
Itô–Walsh solutions of
the multiplicative stochastic heat equation on the whole line with sub-exponential continuous
initial datum $z_0 \in C(\mathbb{R})$.

The proof runs the explicit finite-grid clamped time-stepping scheme from `PathLaw.lean`
simultaneously on both Walsh spaces and bounds the weighted $L^2$ discretization error directly by
a finite-grid maximum contraction (`M ≤ E + M / 2 ⟹ M ≤ 2 E`).
-/

@[expose] public section

open MeasureTheory Set Filter Real PaperLib.Real PaperLib.ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Elementary Quantitative Helpers -/

section LawHelpers

/-- Cauchy–Schwarz $L^2$ bound for a finite linear combination of square-integrable functions. -/
lemma integral_sq_finset_sum_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : ℕ} {f : Fin r → Ω → ℝ} (hf : ∀ q, MemLp (f q) 2 μ) (ξ : Fin r → ℝ) :
    ∫ om, (∑ q : Fin r, ξ q * f q om) ^ 2 ∂μ ≤
      (r : ℝ) * ∑ q : Fin r, ξ q ^ 2 * ∫ om, (f q om) ^ 2 ∂μ := by
  have hsum_lp : MemLp (fun om ↦ ∑ q : Fin r, ξ q * f q om) 2 μ :=
    memLp_finset_sum_fun Finset.univ fun q _ ↦ (hf q).const_mul (ξ q)
  have hfin : ∀ s : Finset (Fin r),
      Integrable (fun om ↦ ∑ q ∈ s, ξ q ^ 2 * (f q om) ^ 2) μ ∧
        ∫ om, (∑ q ∈ s, ξ q ^ 2 * (f q om) ^ 2) ∂μ =
          ∑ q ∈ s, ξ q ^ 2 * ∫ om, (f q om) ^ 2 ∂μ := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hterm : Integrable (fun om ↦ ξ a ^ 2 * (f a om) ^ 2) μ :=
        (hf a).integrable_sq.const_mul (ξ a ^ 2)
      have heq : (fun om ↦ ∑ q ∈ insert a s, ξ q ^ 2 * (f q om) ^ 2) =
          fun om ↦ ξ a ^ 2 * (f a om) ^ 2 + ∑ q ∈ s, ξ q ^ 2 * (f q om) ^ 2 :=
        funext fun om ↦ Finset.sum_insert ha
      rw [heq]
      refine ⟨hterm.add ih.1, ?_⟩
      rw [integral_add hterm ih.1, integral_const_mul, ih.2, Finset.sum_insert ha]
  have hrhs_int : Integrable (fun om ↦ (r : ℝ) * ∑ q : Fin r, ξ q ^ 2 * (f q om) ^ 2) μ :=
    (hfin Finset.univ).1.const_mul (r : ℝ)
  have hpt : ∀ om, (∑ q : Fin r, ξ q * f q om) ^ 2 ≤
      (r : ℝ) * ∑ q : Fin r, ξ q ^ 2 * (f q om) ^ 2 := fun om ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin r)))
      (f := fun _ ↦ (1 : ℝ)) (g := fun q ↦ ξ q * f q om)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, mul_pow] at hcs
    exact hcs
  have hmono := integral_mono hsum_lp.integrable_sq hrhs_int hpt
  rw [integral_const_mul, (hfin Finset.univ).2] at hmono
  exact hmono

/-- Quantitative characteristic-function approximation bound for a finite linear combination of
$L^2$ random variables. -/
lemma norm_integral_cexp_lincomb_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {r : ℕ} {f g : Fin r → Ω → ℝ}
    (hf : ∀ q, MemLp (f q) 2 μ) (hg : ∀ q, MemLp (g q) 2 μ) (ξ w : Fin r → ℝ)
    {c δ : ℝ} (hδ : 0 ≤ δ)
    (hfg : ∀ q, ∫ om, (f q om - g q om) ^ 2 ∂μ ≤ c * w q)
    (hsum : c * ((r : ℝ) * ∑ q : Fin r, ξ q ^ 2 * w q) ≤ δ ^ 2) :
    ‖∫ om, Complex.exp (↑(∑ q : Fin r, ξ q * f q om) * Complex.I) ∂μ -
      ∫ om, Complex.exp (↑(∑ q : Fin r, ξ q * g q om) * Complex.I) ∂μ‖ ≤ δ := by
  have hf_lp : MemLp (fun om ↦ ∑ q : Fin r, ξ q * f q om) 2 μ :=
    memLp_finset_sum_fun Finset.univ fun q _ ↦ (hf q).const_mul (ξ q)
  have hg_lp : MemLp (fun om ↦ ∑ q : Fin r, ξ q * g q om) 2 μ :=
    memLp_finset_sum_fun Finset.univ fun q _ ↦ (hg q).const_mul (ξ q)
  refine (norm_integral_cexp_sub_le hf_lp hg_lp).trans ?_
  have hsub_eq : (fun om ↦ (∑ q : Fin r, ξ q * f q om - ∑ q : Fin r, ξ q * g q om) ^ 2) =
      fun om ↦ (∑ q : Fin r, ξ q * (f q om - g q om)) ^ 2 := by
    ext om; rw [← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hsub_eq]
  have hcs := integral_sq_finset_sum_le (fun q ↦ (hf q).sub (hg q)) ξ
  have hsq : ∫ om, (∑ q : Fin r, ξ q * (f q om - g q om)) ^ 2 ∂μ ≤ δ ^ 2 := by
    refine hcs.trans ?_
    have h1 : ∑ q : Fin r, ξ q ^ 2 * ∫ om, (f q om - g q om) ^ 2 ∂μ ≤
        ∑ q : Fin r, ξ q ^ 2 * (c * w q) :=
      Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left (hfg q) (sq_nonneg _)
    calc (r : ℝ) * ∑ q : Fin r, ξ q ^ 2 * ∫ om, (f q om - g q om) ^ 2 ∂μ
        ≤ (r : ℝ) * ∑ q : Fin r, ξ q ^ 2 * (c * w q) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg r)
      _ = c * ((r : ℝ) * ∑ q : Fin r, ξ q ^ 2 * w q) := by
          have : ∑ q : Fin r, ξ q ^ 2 * (c * w q) = c * ∑ q : Fin r, ξ q ^ 2 * w q := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [this]; ring
      _ ≤ δ ^ 2 := hsum
  calc √(∫ om, (∑ q : Fin r, ξ q * (f q om - g q om)) ^ 2 ∂μ)
      ≤ √(δ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = δ := Real.sqrt_sq hδ

/-- Existence of a positive integer $L \ge 1$ making $C e^{-L} \le \eta$. -/
lemma exists_nat_exp_neg_le (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ L : ℕ, 1 ≤ L ∧ C * Real.exp (-(L : ℝ)) ≤ η := by
  let L : ℕ := max 1 (⌈max 0 (Real.log (max C 1 / η))⌉₊ + 1)
  refine ⟨L, le_max_left _ _, ?_⟩
  have hL_ge : Real.log (max C 1 / η) ≤ (L : ℝ) := by
    have h1 : max 0 (Real.log (max C 1 / η)) ≤ (⌈max 0 (Real.log (max C 1 / η))⌉₊ : ℝ) :=
      Nat.le_ceil _
    have h2 : (⌈max 0 (Real.log (max C 1 / η))⌉₊ : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast (Nat.le_succ _).trans (le_max_right 1 _)
    exact (le_max_right 0 _).trans (h1.trans h2)
  have hpos : 0 < max C 1 / η := div_pos (lt_of_lt_of_le zero_lt_one (le_max_right C 1)) hη
  have hexp : Real.exp (-(L : ℝ)) ≤ η / max C 1 := by
    rw [Real.exp_neg]
    calc (Real.exp (L : ℝ))⁻¹
        ≤ (Real.exp (Real.log (max C 1 / η)))⁻¹ :=
          inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr hL_ge)
      _ = (max C 1 / η)⁻¹ := by rw [Real.exp_log hpos]
      _ = η / max C 1 := inv_div _ _
  have hC1_pos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  calc C * Real.exp (-(L : ℝ))
      ≤ max C 1 * Real.exp (-(L : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.exp_pos _).le
    _ ≤ max C 1 * (η / max C 1) := mul_le_mul_of_nonneg_left hexp hC1_pos.le
    _ = η := mul_div_cancel₀ η hC1_pos.ne'

/-- Existence of $R > 0$ making $C / R^{12} \le \eta$. -/
lemma exists_pos_div_pow12_le (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, 0 < R ∧ C / R ^ 12 ≤ η := by
  let R : ℝ := max 1 (max C 0 / η + 1)
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
  have hR_pow : R ≤ R ^ 12 := by
    calc R = R ^ 1 := (pow_one R).symm
      _ ≤ R ^ 12 := pow_le_pow_right₀ hR_ge1 (by norm_num)
  have hC_le : C ≤ max C 0 := le_max_left _ _
  have hR_geC : max C 0 / η ≤ R := (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
  refine ⟨R, hR_pos, ?_⟩
  calc C / R ^ 12
      ≤ max C 0 / R ^ 12 := div_le_div_of_nonneg_right hC_le (by positivity)
    _ ≤ max C 0 / R := div_le_div_of_nonneg_left (le_max_right C 0) hR_pos hR_pow
    _ ≤ η := (div_le_iff₀ hR_pos).mpr (by linarith [(div_le_iff₀ hη).mp hR_geC])

private lemma sq_sub_clampR_three_le {R : ℝ} (hR : 0 < R) (u v w : ℝ) :
    (u - clampR R w) ^ 2 ≤ 3 * (u - v) ^ 2 + 3 * (v ^ 14 / R ^ 12) + 3 * (v - w) ^ 2 := by
  let a : ℝ := u - v
  let b : ℝ := v - clampR R v
  let c : ℝ := clampR R v - clampR R w
  have heq : u - clampR R w = a + b + c := by dsimp only [a, b, c]; ring
  have h3 : (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have hb : b ^ 2 ≤ v ^ 14 / R ^ 12 :=
    sq_sub_clampR_le_pow_div_of_even hR (by decide : Even 12) v
  have hc : c ^ 2 ≤ (v - w) ^ 2 := by
    dsimp only [c]
    rw [← sq_abs (clampR R v - clampR R w), ← sq_abs (v - w)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_clampR_sub_le R v w) 2
  rw [heq]; linarith

/-- Existence of a positive integer $N \ge 1$ making $a / N \le b$ for $b > 0$. -/
lemma exists_nat_ge_div {a b : ℝ} (hb : 0 < b) : ∃ N : ℕ, 1 ≤ N ∧ a / (N : ℝ) ≤ b := by
  let N : ℕ := max 1 (⌈max a 0 / b⌉₊ + 1)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (le_max_left 1 _)
  have hN_ge : max a 0 / b ≤ (N : ℝ) := by
    have h1 : max a 0 / b ≤ (⌈max a 0 / b⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈max a 0 / b⌉₊ : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Nat.le_succ _).trans (le_max_right 1 _)
    exact h1.trans h2
  refine ⟨N, le_max_left _ _, ?_⟩
  calc a / (N : ℝ) ≤ max a 0 / (N : ℝ) := div_le_div_of_nonneg_right (le_max_left a 0) hN_pos.le
    _ ≤ b := (div_le_iff₀ hN_pos).mpr (by linarith [(div_le_iff₀ hb).mp hN_ge])

end LawHelpers

/-! ### 2. Whole-Line Mild SHE Path-Law Uniqueness -/

section WholeLineMildLaw

private lemma wholeLineMildShe_mild_eq_all {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ} (hα : 0 < α) (hT : 0 < T)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {z₀ : C(ℝ, ℝ)} (hz₀ : HasSubexpGrowth z₀)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z)
    (t : Icc (0 : ℝ) T) (x : ℝ) :
    IsLinePredictableWalshIntegrand μ ℱ T (lineSheMildIntegrand α lam Z t x) ∧
      (fun om ↦ Z om t x) =ᵐ[μ]
        fun om ↦ lineHeatPropagatorPath α T z₀ t x + J (lineSheMildIntegrand α lam Z t x) om := by
  by_cases ht0 : t.val = 0
  · have ht_eq : t = ⟨0, ⟨le_rfl, hT.le⟩⟩ := Subtype.ext ht0
    subst ht_eq
    have hzero_int : lineSheMildIntegrand α lam Z ⟨0, ⟨le_rfl, hT.le⟩⟩ x = 0 := by
      ext z om
      rw [lineSheMildIntegrand_def, dite_eq_right fun h ↦ not_lt_of_ge h.2 h.1]
      rfl
    rw [hzero_int]
    refine ⟨isLinePredictableWalshIntegrand_zero μ ℱ T, ?_⟩
    filter_upwards [hJ.map_zero_ae_eq] with om hom
    rw [hZ.init ⟨le_rfl, hT.le⟩ om x, lineHeatPropagatorPath_zero hα hz₀ ⟨le_rfl, hT.le⟩ x, hom]
    simp
  · have ht_pos : 0 < t.val := lt_of_le_of_ne t.property.1 (Ne.symm ht0)
    obtain ⟨hpred, heq⟩ := hZ.mild_eq t ht_pos x
    refine ⟨hpred, ?_⟩
    rw [lineHeatPropagatorPath_of_pos hα hz₀ ht_pos x]
    exact heq

private lemma wholeLineMildShe_memLp_pow14 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ} (hα : 0 < α) (hT : 0 < T)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {z₀ : C(ℝ, ℝ)} (hz₀ : HasSubexpGrowth z₀)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z) :
    ∃ B ≥ (0 : ℝ), ∃ a ≥ (0 : ℝ), ∀ (t : Icc (0 : ℝ) T) (x : ℝ),
      MemLp (fun om ↦ Z om t x) ((2 * 7 : ℕ) : ℝ≥0∞) μ ∧
        ∫ om, (Z om t x) ^ (2 * 7) ∂μ ≤ B * Real.exp (a * |x|) := by
  obtain ⟨Z', hZ', B, hB, a, ha, hmom⟩ := exists_wholeLineMildShe_on (lam := lam) hα hT hJ hz₀
  have hae : Z =ᵐ[μ] Z' := wholeLineMildShe_pathwise_unique hα hT hJ hZ hZ'
  refine ⟨B, hB, a, ha, fun t x ↦ ?_⟩
  have hpt : (fun om ↦ Z om t x) =ᵐ[μ] fun om ↦ Z' om t x :=
    hae.mono fun om hom ↦ by dsimp only; rw [hom]
  refine ⟨(hmom t x).1.ae_eq hpt.symm, ?_⟩
  have hcongr : ∫ om, (Z om t x) ^ (2 * 7) ∂μ = ∫ om, (Z' om t x) ^ (2 * 7) ∂μ :=
    integral_congr_ae (hpt.mono fun om hom ↦ by dsimp only at hom ⊢; rw [hom])
  rw [hcongr]
  exact (hmom t x).2

private lemma wholeLine_sq_le_of_pow14 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {B a x : ℝ} (hB : 0 ≤ B) (ha : 0 ≤ a)
    (h14 : MemLp f ((2 * 7 : ℕ) : ℝ≥0∞) μ ∧ ∫ om, f om ^ (2 * 7) ∂μ ≤ B * Real.exp (a * |x|)) :
    MemLp f 2 μ ∧ ∫ om, f om ^ 2 ∂μ ≤ (2 * B ^ ((1 : ℝ) / 7)) * Real.exp (a * |x|) := by
  refine ⟨memLp_two_of_memLp_even (by norm_num) h14.1, ?_⟩
  have h2 := integral_sq_le_two_mul_rpow_pow_even (by norm_num) h14.1
  have hpow : (∫ om, f om ^ (2 * 7) ∂μ) ^ ((1 : ℝ) / 7) ≤
      B ^ ((1 : ℝ) / 7) * Real.exp (a * |x|) := by
    have hnn : 0 ≤ ∫ om, f om ^ (2 * 7) ∂μ :=
      integral_nonneg fun _ ↦ (even_two_mul 7).pow_nonneg _
    have hexp_rpow : (Real.exp (a * |x|)) ^ ((1 : ℝ) / 7) ≤ Real.exp (a * |x|) := by
      rw [← Real.exp_mul]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg ha (abs_nonneg x)])
    calc (∫ om, f om ^ (2 * 7) ∂μ) ^ ((1 : ℝ) / 7)
        ≤ (B * Real.exp (a * |x|)) ^ ((1 : ℝ) / 7) :=
          Real.rpow_le_rpow hnn h14.2 (by norm_num)
      _ = B ^ ((1 : ℝ) / 7) * (Real.exp (a * |x|)) ^ ((1 : ℝ) / 7) :=
          Real.mul_rpow hB (Real.exp_pos _).le
      _ ≤ B ^ ((1 : ℝ) / 7) * Real.exp (a * |x|) :=
          mul_le_mul_of_nonneg_left hexp_rpow (Real.rpow_nonneg hB _)
  calc ∫ om, f om ^ 2 ∂μ
      ≤ 2 * (B ^ ((1 : ℝ) / 7) * Real.exp (a * |x|)) :=
        h2.trans (mul_le_mul_of_nonneg_left hpow zero_le_two)
    _ = 2 * B ^ ((1 : ℝ) / 7) * Real.exp (a * |x|) := by ring

private lemma wholeLine_cell_inc_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ} (hα : 0 < α) (hT : 0 < T)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {z₀ : C(ℝ, ℝ)} (hz₀ : HasSubexpGrowth z₀)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z)
    {B a : ℝ} (hB : 0 ≤ B) (ha : 0 ≤ a)
    (hZ14 : ∀ (t : Icc (0 : ℝ) T) (x : ℝ),
      MemLp (fun om ↦ Z om t x) ((2 * 7 : ℕ) : ℝ≥0∞) μ ∧
        ∫ om, (Z om t x) ^ (2 * 7) ∂μ ≤ B * Real.exp (a * |x|))
    (g : ClampGrid) {ε_P : ℝ}
    (hP_inc : ∀ (t₁ t₂ : Icc (0 : ℝ) T) (x₁ x₂ : ℝ),
      |x₁| ≤ (g.lNat : ℝ) → |x₂| ≤ (g.lNat : ℝ) →
      |t₁.val - t₂.val| ≤ g.dt → |x₁ - x₂| ≤ g.dx →
      |lineHeatPropagatorPath α T z₀ t₁ x₁ - lineHeatPropagatorPath α T z₀ t₂ x₂| ≤ ε_P)
    (m : Fin g.K) (l : Fin g.nX) {s y : ℝ} (hz : (s, y) ∈ g.cell m l)
    (hs : s ∈ Icc (0 : ℝ) T) (htm : g.tGrid m.val ∈ Icc (0 : ℝ) T) :
    ∫ om, (Z om ⟨s, hs⟩ y - Z om ⟨g.tGrid m.val, htm⟩ (g.yGrid l.val)) ^ 2 ∂μ ≤
      2 * ε_P ^ 2 +
        4 * (wholeLineIncBoxConst α lam T B a (g.lNat : ℤ) * (g.dt + g.dx) ^ (3 : ℝ)) ^
          ((1 : ℝ) / 7) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let t₁ : Icc (0 : ℝ) T := ⟨s, hs⟩
  let t₂ : Icc (0 : ℝ) T := ⟨g.tGrid m.val, htm⟩
  let P := lineHeatPropagatorPath α T z₀
  obtain ⟨hp1, heq1⟩ := wholeLineMildShe_mild_eq_all hα hT hJ hz₀ hZ t₁ y
  obtain ⟨hp2, heq2⟩ := wholeLineMildShe_mild_eq_all hα hT hJ hz₀ hZ t₂ (g.yGrid l.val)
  have hdiff_ae : (fun om ↦ Z om t₁ y - Z om t₂ (g.yGrid l.val)) =ᵐ[μ]
      fun om ↦ (P t₁ y - P t₂ (g.yGrid l.val)) +
        (J (lineSheMildIntegrand α lam Z t₁ y) om -
          J (lineSheMildIntegrand α lam Z t₂ (g.yGrid l.val)) om) := by
    filter_upwards [heq1, heq2] with om h1 h2
    rw [h1, h2]; ring
  have hJ1_lp : MemLp (J (lineSheMildIntegrand α lam Z t₁ y)) 2 μ := (hJ.isometry _ hp1).1
  have hJ2_lp : MemLp (J (lineSheMildIntegrand α lam Z t₂ (g.yGrid l.val))) 2 μ :=
    (hJ.isometry _ hp2).1
  have hJdiff_lp : MemLp (fun om ↦ J (lineSheMildIntegrand α lam Z t₁ y) om -
      J (lineSheMildIntegrand α lam Z t₂ (g.yGrid l.val)) om) 2 μ := hJ1_lp.sub hJ2_lp
  have hZdiff_lp : MemLp (fun om ↦ Z om t₁ y - Z om t₂ (g.yGrid l.val)) 2 μ :=
    (memLp_two_of_memLp_even (by norm_num) (hZ14 t₁ y).1).sub
      (memLp_two_of_memLp_even (by norm_num) (hZ14 t₂ (g.yGrid l.val)).1)
  have hcongr : ∫ om, (Z om t₁ y - Z om t₂ (g.yGrid l.val)) ^ 2 ∂μ =
      ∫ om, ((P t₁ y - P t₂ (g.yGrid l.val)) +
        (J (lineSheMildIntegrand α lam Z t₁ y) om -
          J (lineSheMildIntegrand α lam Z t₂ (g.yGrid l.val)) om)) ^ 2 ∂μ :=
    integral_congr_ae (hdiff_ae.mono fun om hom ↦ by dsimp only at hom ⊢; rw [hom])
  rw [hcongr]
  have hsplit : ∫ om, ((P t₁ y - P t₂ (g.yGrid l.val)) +
        (J (lineSheMildIntegrand α lam Z t₁ y) om -
          J (lineSheMildIntegrand α lam Z t₂ (g.yGrid l.val)) om)) ^ 2 ∂μ ≤
      2 * (P t₁ y - P t₂ (g.yGrid l.val)) ^ 2 +
        2 * ∫ om, (J (lineSheMildIntegrand α lam Z t₁ y) om -
          J (lineSheMildIntegrand α lam Z t₂ (g.yGrid l.val)) om) ^ 2 ∂μ := by
    have hpt : ∀ om, ((P t₁ y - P t₂ (g.yGrid l.val)) +
          (J (lineSheMildIntegrand α lam Z t₁ y) om -
            J (lineSheMildIntegrand α lam Z t₂ (g.yGrid l.val)) om)) ^ 2 ≤
        2 * (P t₁ y - P t₂ (g.yGrid l.val)) ^ 2 +
          2 * (J (lineSheMildIntegrand α lam Z t₁ y) om -
            J (lineSheMildIntegrand α lam Z t₂ (g.yGrid l.val)) om) ^ 2 := fun om ↦ by
      nlinarith [sq_nonneg ((P t₁ y - P t₂ (g.yGrid l.val)) -
        (J (lineSheMildIntegrand α lam Z t₁ y) om -
          J (lineSheMildIntegrand α lam Z t₂ (g.yGrid l.val)) om))]
    have hintL : Integrable (fun om ↦ ((P t₁ y - P t₂ (g.yGrid l.val)) +
          (J (lineSheMildIntegrand α lam Z t₁ y) om -
            J (lineSheMildIntegrand α lam Z t₂ (g.yGrid l.val)) om)) ^ 2) μ :=
      hZdiff_lp.integrable_sq.congr (hdiff_ae.mono fun om hom ↦ by dsimp only at hom ⊢; rw [hom])
    have hintR : Integrable (fun om ↦ 2 * (P t₁ y - P t₂ (g.yGrid l.val)) ^ 2 +
          2 * (J (lineSheMildIntegrand α lam Z t₁ y) om -
            J (lineSheMildIntegrand α lam Z t₂ (g.yGrid l.val)) om) ^ 2) μ :=
      (integrable_const _).add (hJdiff_lp.integrable_sq.const_mul 2)
    have hmono := integral_mono hintL hintR hpt
    rw [integral_add (integrable_const _) (hJdiff_lp.integrable_sq.const_mul 2),
      integral_const, probReal_univ, one_smul, integral_const_mul] at hmono
    exact hmono
  have hdt_abs : |t₁.val - t₂.val| ≤ g.dt := by
    dsimp only [t₁, t₂]
    rw [abs_of_nonneg (sub_nonneg.mpr hz.1.1.le)]
    linarith [hz.1.2, g.tGrid_succ_sub m.val]
  have hdx_abs : |y - g.yGrid l.val| ≤ g.dx := by
    rw [abs_of_nonneg (sub_nonneg.mpr hz.2.1.le)]
    linarith [hz.2.2, g.yGrid_succ_sub l.val]
  have hy_box : |y| ≤ (g.lNat : ℝ) := by
    have hmem := ((g.exists_cell_mem_iff (s, y)).mp ⟨m, l, hz⟩).2
    exact abs_le.mpr ⟨hmem.1.le, hmem.2⟩
  have hyl_box : |g.yGrid l.val| ≤ (g.lNat : ℝ) := by
    have h0 : -(g.lNat : ℝ) ≤ g.yGrid l.val := by
      rw [← g.yGrid_zero]; exact g.yGrid_strictMono.monotone (Nat.zero_le _)
    have hN : g.yGrid l.val ≤ (g.lNat : ℝ) := by
      rw [← g.yGrid_nX]; exact g.yGrid_strictMono.monotone l.isLt.le
    exact abs_le.mpr ⟨h0, hN⟩
  have hP_sq : (P t₁ y - P t₂ (g.yGrid l.val)) ^ 2 ≤ ε_P ^ 2 := by
    rw [← sq_abs (P t₁ y - P t₂ (g.yGrid l.val))]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (hP_inc t₁ t₂ y (g.yGrid l.val) hy_box hyl_box hdt_abs hdx_abs) 2
  obtain ⟨k_int, hk_abs, hyl_k, hyl1_k⟩ := g.cell_y_mem_intBox l
  have hy_k : y ∈ Icc (k_int : ℝ) ((k_int : ℝ) + 1) :=
    ⟨hyl_k.1.trans hz.2.1.le, hz.2.2.trans hyl1_k.2⟩
  have hinc14 := walsh_lineSheMild_increment_le (lam := lam) hα hT hJ hZ.measurable hZ.adapted hB
    ha hZ14 k_int t₁ t₂ y (g.yGrid l.val) hy_k hyl_k
  have hJdiff_14 : MemLp (fun om ↦ J (lineSheMildIntegrand α lam Z t₁ y) om -
      J (lineSheMildIntegrand α lam Z t₂ (g.yGrid l.val)) om) ((2 * 7 : ℕ) : ℝ≥0∞) μ := by
    have hZ_mom0 : ∀ (u : Icc (0 : ℝ) T) (w : ℝ),
        MemLp (fun om ↦ Z om u w) ((2 * 7 : ℕ) : ℝ≥0∞) μ ∧
          ∫ om, (Z om u w) ^ (2 * 7) ∂μ ≤ B * Real.exp (0 * u.val) * Real.exp (a * |w|) :=
      fun u w ↦ by simpa only [zero_mul, Real.exp_zero, mul_one] using hZ14 u w
    have hm1 := (walsh_lineSheMild_moment_le (lam := lam) hα hT hJ (m := 7) (by norm_num)
      hZ.measurable hZ.adapted hB le_rfl ha hZ_mom0 t₁ y).2.1
    have hm2 := (walsh_lineSheMild_moment_le (lam := lam) hα hT hJ (m := 7) (by norm_num)
      hZ.measurable hZ.adapted hB le_rfl ha hZ_mom0 t₂ (g.yGrid l.val)).2.1
    exact hm1.sub hm2
  have hJ2 := integral_sq_le_two_mul_rpow_pow_even (by norm_num) hJdiff_14
  have hbox_le : wholeLineIncBoxConst α lam T B a k_int ≤
      wholeLineIncBoxConst α lam T B a (g.lNat : ℤ) := by
    refine wholeLineIncBoxConst_mono hα hT hB ha ?_
    simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) g.lNat)] using hk_abs
  have hd_le : (|t₁.val - t₂.val| + |y - g.yGrid l.val|) ^ (3 : ℝ) ≤ (g.dt + g.dx) ^ (3 : ℝ) :=
    Real.rpow_le_rpow (add_nonneg (abs_nonneg _) (abs_nonneg _)) (add_le_add hdt_abs hdx_abs)
      (by norm_num)
  have hinc14' : ∫ om, (J (lineSheMildIntegrand α lam Z t₁ y) om -
        J (lineSheMildIntegrand α lam Z t₂ (g.yGrid l.val)) om) ^ (2 * 7) ∂μ ≤
      wholeLineIncBoxConst α lam T B a (g.lNat : ℤ) * (g.dt + g.dx) ^ (3 : ℝ) :=
    hinc14.trans (mul_le_mul hbox_le hd_le
      (Real.rpow_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) _)
      (wholeLineIncBoxConst_nonneg hα hT hB _))
  have hJ_bd : ∫ om, (J (lineSheMildIntegrand α lam Z t₁ y) om -
        J (lineSheMildIntegrand α lam Z t₂ (g.yGrid l.val)) om) ^ 2 ∂μ ≤
      2 * (wholeLineIncBoxConst α lam T B a (g.lNat : ℤ) * (g.dt + g.dx) ^ (3 : ℝ)) ^
        ((1 : ℝ) / 7) := by
    refine hJ2.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    exact Real.rpow_le_rpow (integral_nonneg fun _ ↦ (even_two_mul 7).pow_nonneg _) hinc14'
      (by norm_num)
  linarith

private lemma wholeLine_clampGrid_query_error {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ} (hα : 0 < α) (hT : 0 < T)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {z₀ : C(ℝ, ℝ)} (hz₀ : HasSubexpGrowth z₀)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z)
    {B a γ : ℝ} (hB : 0 ≤ B) (ha : 0 ≤ a) (hγ : 0 ≤ γ)
    (hZ14 : ∀ (t : Icc (0 : ℝ) T) (x : ℝ),
      MemLp (fun om ↦ Z om t x) ((2 * 7 : ℕ) : ℝ≥0∞) μ ∧
        ∫ om, (Z om t x) ^ (2 * 7) ∂μ ≤ B * Real.exp (a * |x|))
    (hγ_contr : ∀ t ∈ Icc (0 : ℝ) T,
      (3 * lam ^ 2 * (Real.exp ((a + 1) ^ 2 * α * T / 4) / √(Real.pi * α)) * Real.exp (a + 1)) *
        ∫ s in Ioo (0 : ℝ) t, Real.exp (-(γ * (t - s))) * (√(t - s))⁻¹ ≤ 1 / 2)
    (g : ClampGrid) (hgα : g.α = α) (hglam : g.lam = lam) (hgT : g.T = T) (hga₀ : g.a₀ = 0)
    {V_grid : Fin g.K → Fin g.nX → Ω → ℝ} {V_query : Fin g.r → Ω → ℝ}
    (hReal : ClampGrid.IsClampGridRealization μ ℱ J g
      (fun t x ↦ if ht : t ∈ Icc (0 : ℝ) T then lineHeatPropagatorPath α T z₀ ⟨t, ht⟩ x else 0)
      V_grid V_query)
    {η_cell : ℝ} (hη_cell : 0 ≤ η_cell)
    (hcell : ∀ (m : Fin g.K) (l : Fin g.nX) (s y : ℝ) (hs : s ∈ Icc (0 : ℝ) T)
      (htm : g.tGrid m.val ∈ Icc (0 : ℝ) T), (s, y) ∈ g.cell m l →
      ∫ om, (Z om ⟨s, hs⟩ y - Z om ⟨g.tGrid m.val, htm⟩ (g.yGrid l.val)) ^ 2 ∂μ ≤ η_cell) :
    let a' : ℝ := a + 1
    let B₂ : ℝ := 2 * B ^ ((1 : ℝ) / 7)
    let C_exp : ℝ := lam ^ 2 * (Real.exp (a' ^ 2 * α * T / 4) / √(Real.pi * α)) * (2 * √T)
    let E_err : ℝ := C_exp * B₂ * Real.exp (-(g.lNat : ℝ)) +
      3 * C_exp * B * Real.exp a' / g.R ^ 12 + 3 * lam ^ 2 * (√T / √(Real.pi * α)) * η_cell
    ∀ q : Fin g.r,
      ∫ om, (Z om ⟨g.tq q, hgT ▸ g.htq q⟩ (g.xq q) - V_query q om) ^ 2 ∂μ ≤
        2 * E_err * Real.exp (γ * g.tq q) * Real.exp (a' * |g.xq q|) := by
  intro a' B₂ C_exp E_err
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  have ha' : 0 ≤ a' := by dsimp only [a']; linarith
  have hB₂_nn : 0 ≤ B₂ := by dsimp only [B₂]; positivity
  have hCexp_nn : 0 ≤ C_exp := by dsimp only [C_exp]; positivity
  have hE_nn : 0 ≤ E_err := by
    dsimp only [E_err]; have := g.hR; positivity
  let P_ext : ℝ → ℝ → ℝ :=
    fun t x ↦ if ht : t ∈ Icc (0 : ℝ) T then lineHeatPropagatorPath α T z₀ ⟨t, ht⟩ x else 0
  have hne_grid : (Finset.univ : Finset (Fin g.K × Fin g.nX)).Nonempty :=
    ⟨(⟨0, g.hK⟩, ⟨0, g.nX_pos⟩), Finset.mem_univ _⟩
  have htGrid_mem : ∀ m : Fin g.K, g.tGrid m.val ∈ Icc (0 : ℝ) T := fun m ↦
    ⟨g.tGrid_nonneg m.val, hgT ▸ g.tGrid_le_T m.isLt.le⟩
  let wGrid : Fin g.K × Fin g.nX → ℝ := fun p ↦
    Real.exp (-(γ * g.tGrid p.1.val)) * Real.exp (-(a' * |g.yGrid p.2.val|)) *
      ∫ om, (Z om ⟨g.tGrid p.1.val, htGrid_mem p.1⟩ (g.yGrid p.2.val) - V_grid p.1 p.2 om) ^ 2 ∂μ
  let M : ℝ := Finset.univ.sup' hne_grid wGrid
  have hM_nn : 0 ≤ M := by
    have h0 := Finset.le_sup' wGrid (Finset.mem_univ (⟨0, g.hK⟩, ⟨0, g.nX_pos⟩))
    have hw0 : 0 ≤ wGrid (⟨0, g.hK⟩, ⟨0, g.nX_pos⟩) :=
      mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
    exact hw0.trans h0
  have hM_bound : ∀ (m : Fin g.K) (l : Fin g.nX),
      ∫ om, (Z om ⟨g.tGrid m.val, htGrid_mem m⟩ (g.yGrid l.val) - V_grid m l om) ^ 2 ∂μ ≤
        M * Real.exp (γ * g.tGrid m.val) * Real.exp (a' * |g.yGrid l.val|) := fun m l ↦ by
    have hle := Finset.le_sup' wGrid (Finset.mem_univ (m, l))
    dsimp only [wGrid] at hle
    have hmul := mul_le_mul_of_nonneg_right hle
      (mul_nonneg (Real.exp_pos (γ * g.tGrid m.val)).le (Real.exp_pos (a' * |g.yGrid l.val|)).le)
    have hcancel : Real.exp (-(γ * g.tGrid m.val)) * Real.exp (-(a' * |g.yGrid l.val|)) *
          (∫ om, (Z om ⟨g.tGrid m.val, htGrid_mem m⟩ (g.yGrid l.val) - V_grid m l om) ^ 2 ∂μ) *
          (Real.exp (γ * g.tGrid m.val) * Real.exp (a' * |g.yGrid l.val|)) =
        ∫ om, (Z om ⟨g.tGrid m.val, htGrid_mem m⟩ (g.yGrid l.val) - V_grid m l om) ^ 2 ∂μ := by
      have h1 : Real.exp (-(γ * g.tGrid m.val)) * Real.exp (γ * g.tGrid m.val) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h2 : Real.exp (-(a' * |g.yGrid l.val|)) * Real.exp (a' * |g.yGrid l.val|) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      linear_combination (∫ om, (Z om ⟨g.tGrid m.val, htGrid_mem m⟩ (g.yGrid l.val) -
        V_grid m l om) ^ 2 ∂μ) *
        (Real.exp (-(a' * |g.yGrid l.val|)) * Real.exp (a' * |g.yGrid l.val|) * h1 + h2)
    rw [hcancel] at hmul
    linarith
  -- Master pointwise error step valid for ANY (t, x) ∈ [0, T] × ℝ
  have hstep : ∀ (t : Icc (0 : ℝ) T) (x : ℝ) (V_pt : Ω → ℝ),
      V_pt =ᵐ[μ] (fun om ↦ P_ext t.val x + J (g.schemeIntegrand V_grid t.val x) om) →
      ∫ om, (Z om t x - V_pt om) ^ 2 ∂μ ≤
        (E_err + (1 / 2) * M) * Real.exp (γ * t.val) * Real.exp (a' * |x|) := by
    intro t x V_pt hV_pt
    obtain ⟨hpZ, hZ_eq⟩ := wholeLineMildShe_mild_eq_all hα hT hJ hz₀ hZ t x
    have hpS : IsLinePredictableWalshIntegrand μ ℱ T (g.schemeIntegrand V_grid t.val x) :=
      hgT ▸ hReal.scheme_pred t.val x
    have hdiff_ae : (fun om ↦ Z om t x - V_pt om) =ᵐ[μ]
        J (lineSheMildIntegrand α lam Z t x - g.schemeIntegrand V_grid t.val x) := by
      filter_upwards [hZ_eq, hV_pt, hJ.map_sub hpZ hpS] with om h1 h2 hsub
      dsimp only [P_ext] at h2
      rw [dite_eq_left t.property] at h2
      rw [h1, h2, hsub, Pi.sub_apply]; ring
    have hcongr : ∫ om, (Z om t x - V_pt om) ^ 2 ∂μ =
        ∫ om, (J (lineSheMildIntegrand α lam Z t x - g.schemeIntegrand V_grid t.val x) om) ^ 2 ∂μ :=
      integral_congr_ae (hdiff_ae.mono fun om hom ↦ by dsimp only at hom ⊢; rw [hom])
    rw [hcongr]
    have hiso := (hJ.isometry _ (hpZ.sub hpS)).2.2
    rw [hiso]
    let D_fun : ℝ × ℝ → Ω → ℝ := fun z om ↦
      lineSheMildIntegrand α lam Z t x z om - g.schemeIntegrand V_grid t.val x z om
    have hD_int : Integrable (fun p : (ℝ × ℝ) × Ω ↦ (D_fun p.1 p.2) ^ 2)
        (posHalfLineSpaceTimeMeasure.prod μ) := (hpZ.sub hpS).1.integrable_sq
    rw [show (fun zom : (ℝ × ℝ) × Ω ↦
          ((lineSheMildIntegrand α lam Z t x - g.schemeIntegrand V_grid t.val x) zom.1 zom.2) ^ 2) =
        fun p ↦ (D_fun p.1 p.2) ^ 2 from rfl]
    rw [integral_prod _ hD_int]
    -- Pointwise bound on inner ω-integral for every z = (s, y)
    let C₁ : ℝ := B₂ * Real.exp (-(g.lNat : ℝ)) + 3 * B * Real.exp a' / g.R ^ 12
    have hC₁_nn : 0 ≤ C₁ := by dsimp only [C₁]; have := g.hR; positivity
    let Dom : ℝ × ℝ → ℝ := fun z ↦
      if 0 < z.1 ∧ z.1 < t.val then
        lam ^ 2 * lineHeatKernel α (t.val - z.1) (x - z.2) ^ 2 *
          ((C₁ + 3 * M * Real.exp a' * Real.exp (γ * z.1)) * Real.exp (a' * |z.2|) + 3 * η_cell)
      else 0
    have hDom_meas : Measurable Dom := by
      have hm : MeasurableSet {z : ℝ × ℝ | 0 < z.1 ∧ z.1 < t.val} :=
        (measurableSet_lt measurable_const measurable_fst).inter
          (measurableSet_lt measurable_fst measurable_const)
      refine ((((measurable_const.mul (((measurable_lineHeatKernel α).comp
        ((measurable_const.sub measurable_fst).prodMk
          (measurable_const.sub measurable_snd))).pow_const 2)).mul
            (((measurable_const.add (measurable_const.mul
              (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst)))).mul
                (Real.continuous_exp.measurable.comp (measurable_const.mul
                  (continuous_abs.measurable.comp measurable_snd)))).add
                    measurable_const))).ite hm measurable_const)
    have hinner_le : ∀ z : ℝ × ℝ, ∫ om, (D_fun z om) ^ 2 ∂μ ≤ Dom z := fun z ↦ by
      by_cases hzt : 0 < z.1 ∧ z.1 < t.val
      · dsimp only [Dom]; rw [ite_eq_left hzt]
        have hs_mem : z.1 ∈ Icc (0 : ℝ) T := ⟨hzt.1.le, hzt.2.le.trans t.property.2⟩
        have hHZ : ∀ om, lineSheMildIntegrand α lam Z t x z om =
            lam * lineHeatKernel α (t.val - z.1) (x - z.2) * Z om ⟨z.1, hs_mem⟩ z.2 := fun om ↦ by
          rw [lineSheMildIntegrand_def, dite_eq_left ⟨hzt.1, hzt.2.le⟩]
        by_cases hbox : z.1 ∈ Ioc g.a₀ g.T ∧ z.2 ∈ Ioc (-(g.lNat : ℝ)) (g.lNat : ℝ)
        · obtain ⟨m, l, hz_cell⟩ := (g.exists_cell_mem_iff z).mpr hbox
          have hHS : ∀ om, g.schemeIntegrand V_grid t.val x z om =
              lam * lineHeatKernel α (t.val - z.1) (x - z.2) * clampR g.R (V_grid m l om) :=
            fun om ↦ by
              rw [g.schemeIntegrand_of_mem_cell V_grid t.val x hz_cell hzt om, hgα, hglam]
          have hfact : ∀ om, (D_fun z om) ^ 2 =
              lam ^ 2 * lineHeatKernel α (t.val - z.1) (x - z.2) ^ 2 *
                (Z om ⟨z.1, hs_mem⟩ z.2 - clampR g.R (V_grid m l om)) ^ 2 := fun om ↦ by
            dsimp only [D_fun]; rw [hHZ om, hHS om]; ring
          simp_rw [hfact, integral_const_mul]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          let u : Ω → ℝ := fun om ↦ Z om ⟨z.1, hs_mem⟩ z.2
          let v : Ω → ℝ := fun om ↦ Z om ⟨g.tGrid m.val, htGrid_mem m⟩ (g.yGrid l.val)
          let w : Ω → ℝ := V_grid m l
          have hu2 : MemLp u 2 μ := memLp_two_of_memLp_even (by norm_num) (hZ14 ⟨z.1, hs_mem⟩ z.2).1
          have hv14 : MemLp v ((2 * 7 : ℕ) : ℝ≥0∞) μ := (hZ14 ⟨g.tGrid m.val, htGrid_mem m⟩ _).1
          have hv2 : MemLp v 2 μ := memLp_two_of_memLp_even (by norm_num) hv14
          have hw2 : MemLp w 2 μ := hReal.grid_memLp m l
          have hcw_lp : MemLp (fun om ↦ clampR g.R (w om)) 2 μ :=
            (memLp_top_of_bound ((measurable_clampR g.R).comp
              ((hReal.grid_meas m l).mono (ℱ.le _) le_rfl)).aestronglyMeasurable g.R
              (.of_forall fun om ↦ by
                rw [Real.norm_eq_abs]; exact abs_clampR_le g.hR.le _)).mono_exponent le_top
          have h1_int : Integrable (fun om ↦ 3 * (u om - v om) ^ 2) μ :=
            (hu2.sub hv2).integrable_sq.const_mul 3
          have h2_int : Integrable (fun om ↦ 3 * (v om ^ 14 / g.R ^ 12)) μ :=
            ((integrable_pow_even_of_memLp (by norm_num) hv14).div_const _).const_mul 3
          have h3_int : Integrable (fun om ↦ 3 * (v om - w om) ^ 2) μ :=
            (hv2.sub hw2).integrable_sq.const_mul 3
          have h12_int : Integrable (fun om ↦ 3 * (u om - v om) ^ 2 +
              3 * (v om ^ 14 / g.R ^ 12)) μ := h1_int.add h2_int
          have hmono := integral_mono (hu2.sub hcw_lp).integrable_sq
            (h12_int.add h3_int)
            (fun om ↦ sq_sub_clampR_three_le g.hR (u om) (v om) (w om))
          dsimp only [Pi.add_apply] at hmono
          rw [integral_add h12_int h3_int, integral_add h1_int h2_int,
            integral_const_mul, integral_const_mul, integral_const_mul, integral_div] at hmono
          have hyl_le : |g.yGrid l.val| ≤ |z.2| + 1 := by
            have hsub : |z.2 - g.yGrid l.val| ≤ 1 := by
              rw [abs_of_nonneg (sub_nonneg.mpr hz_cell.2.1.le)]
              linarith [hz_cell.2.2, g.yGrid_succ_sub l.val, g.dx_le_one]
            linarith [abs_sub_abs_le_abs_sub (g.yGrid l.val) z.2, abs_sub_comm z.2 (g.yGrid l.val)]
          have hexp_y : Real.exp (a' * |g.yGrid l.val|) ≤ Real.exp a' * Real.exp (a' * |z.2|) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
          have hexp_ay : Real.exp (a * |g.yGrid l.val|) ≤ Real.exp a' * Real.exp (a' * |z.2|) :=
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by dsimp only [a']; linarith)
              (abs_nonneg _))).trans hexp_y
          have hexp_t : Real.exp (γ * g.tGrid m.val) ≤ Real.exp (γ * z.1) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz_cell.1.1.le hγ)
          have hb1 : ∫ om, (u om - v om) ^ 2 ∂μ ≤ η_cell :=
            hcell m l z.1 z.2 hs_mem (htGrid_mem m) hz_cell
          have hb2 : (∫ om, v om ^ 14 ∂μ) / g.R ^ 12 ≤
              B * Real.exp a' / g.R ^ 12 * Real.exp (a' * |z.2|) := by
            have h14 := (hZ14 ⟨g.tGrid m.val, htGrid_mem m⟩ (g.yGrid l.val)).2
            calc (∫ om, v om ^ 14 ∂μ) / g.R ^ 12
                ≤ (B * Real.exp (a * |g.yGrid l.val|)) / g.R ^ 12 :=
                  div_le_div_of_nonneg_right h14 (by positivity)
              _ ≤ (B * (Real.exp a' * Real.exp (a' * |z.2|))) / g.R ^ 12 :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_ay hB) (by positivity)
              _ = B * Real.exp a' / g.R ^ 12 * Real.exp (a' * |z.2|) := by ring
          have hb3 : ∫ om, (v om - w om) ^ 2 ∂μ ≤
              M * Real.exp a' * Real.exp (γ * z.1) * Real.exp (a' * |z.2|) := by
            calc ∫ om, (v om - w om) ^ 2 ∂μ
                ≤ M * Real.exp (γ * g.tGrid m.val) * Real.exp (a' * |g.yGrid l.val|) := hM_bound m l
              _ ≤ M * Real.exp (γ * z.1) * (Real.exp a' * Real.exp (a' * |z.2|)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hexp_t hM_nn) hexp_y
                    (Real.exp_pos _).le (by positivity)
              _ = M * Real.exp a' * Real.exp (γ * z.1) * Real.exp (a' * |z.2|) := by ring
          have htail_nn :
              0 ≤ B₂ * Real.exp (-(g.lNat : ℝ)) * Real.exp (a' * |z.2|) := by positivity
          dsimp only [Pi.sub_apply] at hmono
          change ∫ om, (u om - clampR g.R (w om)) ^ 2 ∂μ ≤ _
          calc ∫ om, (u om - clampR g.R (w om)) ^ 2 ∂μ
              ≤ 3 * ∫ om, (u om - v om) ^ 2 ∂μ +
                  3 * ((∫ om, v om ^ 14 ∂μ) / g.R ^ 12) +
                  3 * ∫ om, (v om - w om) ^ 2 ∂μ := hmono
            _ ≤ 3 * η_cell + 3 * (B * Real.exp a' / g.R ^ 12 * Real.exp (a' * |z.2|)) +
                  3 * (M * Real.exp a' * Real.exp (γ * z.1) * Real.exp (a' * |z.2|)) := by
                linarith [hb1, hb2, hb3]
            _ ≤ (C₁ + 3 * M * Real.exp a' * Real.exp (γ * z.1)) * Real.exp (a' * |z.2|) +
                  3 * η_cell := by
                dsimp only [C₁]
                have hring : 3 * η_cell +
                    3 * (B * Real.exp a' / g.R ^ 12 * Real.exp (a' * |z.2|)) +
                    3 * (M * Real.exp a' * Real.exp (γ * z.1) * Real.exp (a' * |z.2|)) +
                    B₂ * Real.exp (-(g.lNat : ℝ)) * Real.exp (a' * |z.2|) =
                    (B₂ * Real.exp (-(g.lNat : ℝ)) + 3 * B * Real.exp a' / g.R ^ 12 +
                      3 * M * Real.exp a' * Real.exp (γ * z.1)) * Real.exp (a' * |z.2|) +
                    3 * η_cell := by ring
                linarith
        · -- Spatial tail: z.1 ∈ Ioc 0 T = Ioc g.a₀ g.T, so z.2 ∉ Ioc (-L) L, hence L ≤ |z.2|
          have hz1_in : z.1 ∈ Ioc g.a₀ g.T := by
            rw [hga₀, hgT]; exact ⟨hzt.1, hzt.2.le.trans t.property.2⟩
          have hz2_out : z.2 ∉ Ioc (-(g.lNat : ℝ)) (g.lNat : ℝ) := fun h ↦ hbox ⟨hz1_in, h⟩
          have hL_le : (g.lNat : ℝ) ≤ |z.2| := by
            by_contra hlt
            have habs := abs_lt.mp (lt_of_not_ge hlt)
            exact hz2_out ⟨habs.1, habs.2.le⟩
          have hHS : ∀ om, g.schemeIntegrand V_grid t.val x z om = 0 := fun om ↦
            g.schemeIntegrand_of_not_mem V_grid t.val x om (Or.inl hbox)
          have hfact : ∀ om, (D_fun z om) ^ 2 =
              lam ^ 2 * lineHeatKernel α (t.val - z.1) (x - z.2) ^ 2 *
                (Z om ⟨z.1, hs_mem⟩ z.2) ^ 2 := fun om ↦ by
            dsimp only [D_fun]; rw [hHZ om, hHS om, sub_zero]; ring
          simp_rw [hfact, integral_const_mul]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h2 := (wholeLine_sq_le_of_pow14 hB ha (hZ14 ⟨z.1, hs_mem⟩ z.2)).2
          have hexp_tail : Real.exp (a * |z.2|) ≤
              Real.exp (-(g.lNat : ℝ)) * Real.exp (a' * |z.2|) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by dsimp only [a']; linarith)
          have hnn1 : 0 ≤ (3 * B * Real.exp a' / g.R ^ 12 +
              3 * M * Real.exp a' * Real.exp (γ * z.1)) * Real.exp (a' * |z.2|) := by
            have := g.hR; positivity
          have hnn2 : 0 ≤ 3 * η_cell := by linarith
          have htail : ∫ om, (Z om ⟨z.1, hs_mem⟩ z.2) ^ 2 ∂μ ≤
              B₂ * Real.exp (-(g.lNat : ℝ)) * Real.exp (a' * |z.2|) := by
            calc ∫ om, (Z om ⟨z.1, hs_mem⟩ z.2) ^ 2 ∂μ
                ≤ B₂ * Real.exp (a * |z.2|) := h2
              _ ≤ B₂ * (Real.exp (-(g.lNat : ℝ)) * Real.exp (a' * |z.2|)) :=
                  mul_le_mul_of_nonneg_left hexp_tail hB₂_nn
              _ = B₂ * Real.exp (-(g.lNat : ℝ)) * Real.exp (a' * |z.2|) := by ring
          dsimp only [C₁]
          linarith
      · dsimp only [Dom]; rw [ite_eq_right hzt]
        have hzero : ∀ om, D_fun z om = 0 := fun om ↦ by
          dsimp only [D_fun]
          rw [g.schemeIntegrand_of_not_mem V_grid t.val x om (Or.inr hzt), sub_zero,
            lineSheMildIntegrand_def]
          by_cases hle : 0 < z.1 ∧ z.1 ≤ t.val
          · rw [dite_eq_left hle, lineHeatKernel_of_time_nonpos
              (by linarith [hle.2, not_lt.mp fun hlt ↦ hzt ⟨hle.1, hlt⟩]), mul_zero, zero_mul]
          · exact dite_eq_right hle
        simp [hzero]
    -- Show Dom is integrable on ν and bound its integral
    have hinner_Dom : ∀ s : ℝ, ∫⁻ y : ℝ, ENNReal.ofReal (Dom (s, y)) ≤
        (Ioo 0 t.val).indicator (fun s ↦ ENNReal.ofReal
          (lam ^ 2 * (Real.exp (a' ^ 2 * α * T / 4) / √(Real.pi * α)) * (√(t.val - s))⁻¹ *
            (C₁ + 3 * M * Real.exp a' * Real.exp (γ * s)) * Real.exp (a' * |x|) +
           3 * lam ^ 2 * η_cell * (2 * √(Real.pi * α))⁻¹ * (√(t.val - s))⁻¹)) s := fun s ↦ by
      by_cases hs : 0 < s ∧ s < t.val
      · rw [indicator_of_mem hs]
        have hr : 0 < t.val - s := sub_pos.mpr hs.2
        have hDom_eq : (fun y : ℝ ↦ Dom (s, y)) = fun y ↦
            (lam ^ 2 * (C₁ + 3 * M * Real.exp a' * Real.exp (γ * s))) *
              (lineHeatKernel α (t.val - s) (x - y) ^ 2 * Real.exp (a' * |y|)) +
            (3 * lam ^ 2 * η_cell) * lineHeatKernel α (t.val - s) (x - y) ^ 2 := by
          ext y; dsimp only [Dom]; rw [ite_eq_left hs]; ring
        have hint1 := (integrable_lineHeatKernel_sq_mul_exp_abs hα hr a' x).const_mul
          (lam ^ 2 * (C₁ + 3 * M * Real.exp a' * Real.exp (γ * s)))
        have hint2 := (integrable_lineHeatKernel_sq hα hr x).const_mul (3 * lam ^ 2 * η_cell)
        have hint_y : Integrable (fun y : ℝ ↦ Dom (s, y)) := by rw [hDom_eq]; exact hint1.add hint2
        rw [← ofReal_integral_eq_lintegral_ofReal hint_y (.of_forall fun y ↦ by
          dsimp only [Dom]; rw [ite_eq_left hs]; positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hDom_eq, integral_add hint1 hint2, integral_const_mul, integral_const_mul,
          integral_lineHeatKernel_sq hα hr x]
        have hb_exp := integral_lineHeatKernel_sq_mul_exp_abs_le hα hr ha' x
        have hrt_le : Real.exp (a' ^ 2 * α * (t.val - s) / 4) ≤ Real.exp (a' ^ 2 * α * T / 4) :=
          Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith [hs.1, t.property.2]) (by positivity))
                (by norm_num))
        have hsqrt_split : √(Real.pi * α * (t.val - s)) = √(Real.pi * α) * √(t.val - s) :=
          Real.sqrt_mul (by positivity) _
        have h1 : lam ^ 2 * (C₁ + 3 * M * Real.exp a' * Real.exp (γ * s)) *
              ∫ y : ℝ, lineHeatKernel α (t.val - s) (x - y) ^ 2 * Real.exp (a' * |y|) ≤
            lam ^ 2 * (Real.exp (a' ^ 2 * α * T / 4) / √(Real.pi * α)) * (√(t.val - s))⁻¹ *
              (C₁ + 3 * M * Real.exp a' * Real.exp (γ * s)) * Real.exp (a' * |x|) := by
          have hcoef_nn : 0 ≤ lam ^ 2 * (C₁ + 3 * M * Real.exp a' * Real.exp (γ * s)) := by
            positivity
          refine (mul_le_mul_of_nonneg_left hb_exp hcoef_nn).trans ?_
          rw [hsqrt_split]
          have hne1 : √(Real.pi * α) ≠ 0 := by positivity
          have hne2 : √(t.val - s) ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
          have heq_r : Real.exp (a' ^ 2 * α * (t.val - s) / 4) / (√(Real.pi * α) * √(t.val - s)) =
              (Real.exp (a' ^ 2 * α * (t.val - s) / 4) / √(Real.pi * α)) * (√(t.val - s))⁻¹ := by
            field_simp [hne1, hne2]
          rw [heq_r]
          calc lam ^ 2 * (C₁ + 3 * M * Real.exp a' * Real.exp (γ * s)) *
                (Real.exp (a' ^ 2 * α * (t.val - s) / 4) / √(Real.pi * α) * (√(t.val - s))⁻¹ *
                  Real.exp (a' * |x|))
              ≤ lam ^ 2 * (C₁ + 3 * M * Real.exp a' * Real.exp (γ * s)) *
                  (Real.exp (a' ^ 2 * α * T / 4) / √(Real.pi * α) * (√(t.val - s))⁻¹ *
                    Real.exp (a' * |x|)) := by gcongr
            _ = _ := by ring
        have h2 : 3 * lam ^ 2 * η_cell * (2 * √(Real.pi * α * (t.val - s)))⁻¹ =
            3 * lam ^ 2 * η_cell * (2 * √(Real.pi * α))⁻¹ * (√(t.val - s))⁻¹ := by
          rw [hsqrt_split, mul_assoc, mul_inv]
          ring
        linarith
      · rw [indicator_of_notMem hs]
        have h0 : ∀ y : ℝ, Dom (s, y) = 0 := fun y ↦ by dsimp only [Dom]; exact ite_eq_right hs
        simp [h0]
    let g_s : ℝ → ℝ := fun s ↦
      lam ^ 2 * (Real.exp (a' ^ 2 * α * T / 4) / √(Real.pi * α)) * (√(t.val - s))⁻¹ *
        (C₁ + 3 * M * Real.exp a' * Real.exp (γ * s)) * Real.exp (a' * |x|) +
      3 * lam ^ 2 * η_cell * (2 * √(Real.pi * α))⁻¹ * (√(t.val - s))⁻¹
    have hgs_int : IntegrableOn g_s (Ioo 0 t.val) := by
      have hinv := integrableOn_inv_sqrt_sub t.property.1
      have h1 : IntegrableOn (fun s ↦
          lam ^ 2 * (Real.exp (a' ^ 2 * α * T / 4) / √(Real.pi * α)) * C₁ * Real.exp (a' * |x|) *
            (√(t.val - s))⁻¹) (Ioo 0 t.val) := hinv.const_mul _
      have h2 : IntegrableOn (fun s ↦
          3 * lam ^ 2 * (Real.exp (a' ^ 2 * α * T / 4) / √(Real.pi * α)) * M * Real.exp a' *
            Real.exp (a' * |x|) * (Real.exp (γ * s) * (√(t.val - s))⁻¹)) (Ioo 0 t.val) := by
        have hbd : IntegrableOn (fun s ↦ Real.exp (γ * s) * (√(t.val - s))⁻¹) (Ioo 0 t.val) := by
          refine (hinv.const_mul (Real.exp (γ * t.val))).mono'
            ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
              (((measurable_const.sub measurable_id).sqrt).inv)).aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          rw [Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2.le hγ)) (by positivity)
        exact hbd.const_mul _
      have h3 : IntegrableOn (fun s ↦
          3 * lam ^ 2 * η_cell * (2 * √(Real.pi * α))⁻¹ * (√(t.val - s))⁻¹) (Ioo 0 t.val) :=
        hinv.const_mul _
      refine ((h1.add h2).add h3).congr_fun
        (fun s _ ↦ by dsimp only [Pi.add_apply, g_s]; ring) measurableSet_Ioo
    have hDom_int : Integrable Dom posHalfLineSpaceTimeMeasure := by
      refine ⟨hDom_meas.aestronglyMeasurable, ?_⟩
      change ∫⁻ z, ‖Dom z‖ₑ ∂posHalfLineSpaceTimeMeasure < ⊤
      have hnn : ∀ z, ‖Dom z‖ₑ = ENNReal.ofReal (Dom z) := fun z ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by dsimp only [Dom]; split_ifs <;> positivity)]
      simp_rw [hnn]
      rw [posHalfLineSpaceTimeMeasure_def, lintegral_prod _ hDom_meas.ennreal_ofReal.aemeasurable]
      calc ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y : ℝ, ENNReal.ofReal (Dom (s, y))
          ≤ ∫⁻ s in Ioi (0 : ℝ), (Ioo 0 t.val).indicator (fun s ↦ ENNReal.ofReal (g_s s)) s :=
            lintegral_mono hinner_Dom
        _ = ∫⁻ s in Ioo 0 t.val, ENNReal.ofReal (g_s s) := by
            rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
              inter_eq_self_of_subset_left Ioo_subset_Ioi_self]
        _ = ENNReal.ofReal (∫ s in Ioo 0 t.val, g_s s) :=
            (ofReal_integral_eq_lintegral_ofReal hgs_int (.of_forall fun _ ↦ by
              dsimp only [g_s]; positivity)).symm
        _ < ⊤ := ENNReal.ofReal_lt_top
    have hDom_le : ∫ z, Dom z ∂posHalfLineSpaceTimeMeasure ≤ ∫ s in Ioo 0 t.val, g_s s := by
      have hnn_dom : ∀ z, 0 ≤ Dom z := fun z ↦ by dsimp only [Dom]; split_ifs <;> positivity
      have hlint : ∫⁻ z, ENNReal.ofReal (Dom z) ∂posHalfLineSpaceTimeMeasure ≤
          ENNReal.ofReal (∫ s in Ioo 0 t.val, g_s s) := by
        rw [posHalfLineSpaceTimeMeasure_def, lintegral_prod _ hDom_meas.ennreal_ofReal.aemeasurable]
        calc ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y : ℝ, ENNReal.ofReal (Dom (s, y))
            ≤ ∫⁻ s in Ioi (0 : ℝ), (Ioo 0 t.val).indicator (fun s ↦ ENNReal.ofReal (g_s s)) s :=
              lintegral_mono hinner_Dom
          _ = ∫⁻ s in Ioo 0 t.val, ENNReal.ofReal (g_s s) := by
              rw [lintegral_indicator measurableSet_Ioo,
                Measure.restrict_restrict measurableSet_Ioo,
                inter_eq_self_of_subset_left Ioo_subset_Ioi_self]
          _ = ENNReal.ofReal (∫ s in Ioo 0 t.val, g_s s) :=
              (ofReal_integral_eq_lintegral_ofReal hgs_int (.of_forall fun _ ↦ by
                dsimp only [g_s]; positivity)).symm
      rw [← ofReal_integral_eq_lintegral_ofReal hDom_int (.of_forall hnn_dom)] at hlint
      exact (ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by
        dsimp only [g_s]; positivity)).mp hlint
    -- Evaluate ∫_{0}^{t} g_s s ds
    have hgs_le : ∫ s in Ioo 0 t.val, g_s s ≤
        (E_err + (1 / 2) * M) * Real.exp (γ * t.val) * Real.exp (a' * |x|) := by
      have hinv := integrableOn_inv_sqrt_sub t.property.1
      let A₁ : ℝ := lam ^ 2 * (Real.exp (a' ^ 2 * α * T / 4) / √(Real.pi * α)) * C₁ *
        Real.exp (a' * |x|)
      let A₂ : ℝ := 3 * lam ^ 2 * (Real.exp (a' ^ 2 * α * T / 4) / √(Real.pi * α)) *
        Real.exp a' * M * Real.exp (γ * t.val) * Real.exp (a' * |x|)
      let A₃ : ℝ := 3 * lam ^ 2 * η_cell * (2 * √(Real.pi * α))⁻¹
      have hdec : ∀ s : ℝ, g_s s =
          A₁ * (√(t.val - s))⁻¹ +
            A₂ * (Real.exp (-(γ * (t.val - s))) * (√(t.val - s))⁻¹) +
            A₃ * (√(t.val - s))⁻¹ := fun s ↦ by
        have hexp_id : Real.exp (γ * t.val) * Real.exp (-(γ * (t.val - s))) = Real.exp (γ * s) := by
          rw [← Real.exp_add]; congr 1; ring
        dsimp only [g_s, A₁, A₂, A₃]
        linear_combination (3 * lam ^ 2 * (Real.exp (a' ^ 2 * α * T / 4) / √(Real.pi * α)) *
          M * Real.exp a' * Real.exp (a' * |x|) * (√(t.val - s))⁻¹) * hexp_id.symm
      have hi1 : IntegrableOn (fun s ↦ A₁ * (√(t.val - s))⁻¹) (Ioo 0 t.val) := hinv.const_mul A₁
      have hi_exp : IntegrableOn (fun s ↦ Real.exp (-(γ * (t.val - s))) * (√(t.val - s))⁻¹)
          (Ioo 0 t.val) := by
        refine hinv.mono'
          ((Real.continuous_exp.measurable.comp
            (measurable_const.mul (measurable_const.sub measurable_id)).neg).mul
            ((measurable_const.sub measurable_id).sqrt.inv)).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_left (by positivity)
          (Real.exp_le_one_iff.mpr (by nlinarith [hs.2]))
      have hi2 : IntegrableOn (fun s ↦ A₂ * (Real.exp (-(γ * (t.val - s))) * (√(t.val - s))⁻¹))
          (Ioo 0 t.val) := hi_exp.const_mul A₂
      have hi3 : IntegrableOn (fun s ↦ A₃ * (√(t.val - s))⁻¹) (Ioo 0 t.val) := hinv.const_mul A₃
      have hi12 : IntegrableOn (fun s ↦ A₁ * (√(t.val - s))⁻¹ +
          A₂ * (Real.exp (-(γ * (t.val - s))) * (√(t.val - s))⁻¹)) (Ioo 0 t.val) := hi1.add hi2
      rw [show (fun s ↦ g_s s) = fun s ↦ A₁ * (√(t.val - s))⁻¹ +
            A₂ * (Real.exp (-(γ * (t.val - s))) * (√(t.val - s))⁻¹) + A₃ * (√(t.val - s))⁻¹ from
          funext hdec,
        integral_add hi12 hi3, integral_add hi1 hi2,
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_Ioo_inv_sqrt_sub t.property.1]
      have hsqt : √t.val ≤ √T := Real.sqrt_le_sqrt t.property.2
      have hexp_t_ge1 : 1 ≤ Real.exp (γ * t.val) := Real.one_le_exp (mul_nonneg hγ t.property.1)
      have hexp_x_ge1 : 1 ≤ Real.exp (a' * |x|) := Real.one_le_exp (mul_nonneg ha' (abs_nonneg x))
      have hb1 : A₁ * (2 * √t.val) ≤
          (C_exp * B₂ * Real.exp (-(g.lNat : ℝ)) + 3 * C_exp * B * Real.exp a' / g.R ^ 12) *
            Real.exp (γ * t.val) * Real.exp (a' * |x|) := by
        have h1 : A₁ * (2 * √t.val) ≤
            (C_exp * B₂ * Real.exp (-(g.lNat : ℝ)) + 3 * C_exp * B * Real.exp a' / g.R ^ 12) *
              Real.exp (a' * |x|) := by
          have heq : (C_exp * B₂ * Real.exp (-(g.lNat : ℝ)) +
                3 * C_exp * B * Real.exp a' / g.R ^ 12) * Real.exp (a' * |x|) =
              lam ^ 2 * (Real.exp (a' ^ 2 * α * T / 4) / √(Real.pi * α)) * C₁ *
                Real.exp (a' * |x|) * (2 * √T) := by
            dsimp only [C_exp, C₁]; ring
          rw [heq]; dsimp only [A₁]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        calc A₁ * (2 * √t.val)
            ≤ (C_exp * B₂ * Real.exp (-(g.lNat : ℝ)) + 3 * C_exp * B * Real.exp a' / g.R ^ 12) *
                Real.exp (a' * |x|) := h1
          _ ≤ (C_exp * B₂ * Real.exp (-(g.lNat : ℝ)) + 3 * C_exp * B * Real.exp a' / g.R ^ 12) *
                Real.exp (γ * t.val) * Real.exp (a' * |x|) :=
              mul_le_mul_of_nonneg_right
                (le_mul_of_one_le_right (by have := g.hR; positivity) hexp_t_ge1)
                (Real.exp_pos _).le
      have hb2 : A₂ * ∫ s in Ioo 0 t.val, Real.exp (-(γ * (t.val - s))) * (√(t.val - s))⁻¹ ≤
          (1 / 2) * M * Real.exp (γ * t.val) * Real.exp (a' * |x|) := by
        have hc := hγ_contr t.val t.property
        have heq : A₂ * ∫ s in Ioo 0 t.val, Real.exp (-(γ * (t.val - s))) * (√(t.val - s))⁻¹ =
            M * Real.exp (γ * t.val) * Real.exp (a' * |x|) *
              ((3 * lam ^ 2 * (Real.exp (a' ^ 2 * α * T / 4) / √(Real.pi * α)) * Real.exp a') *
                ∫ s in Ioo 0 t.val, Real.exp (-(γ * (t.val - s))) * (√(t.val - s))⁻¹) := by
          dsimp only [A₂]; ring
        rw [heq]
        have hmul := mul_le_mul_of_nonneg_left hc (by positivity :
          0 ≤ M * Real.exp (γ * t.val) * Real.exp (a' * |x|))
        linarith
      have hb3 : A₃ * (2 * √t.val) ≤ 3 * lam ^ 2 * (√T / √(Real.pi * α)) * η_cell *
          Real.exp (γ * t.val) * Real.exp (a' * |x|) := by
        have hne : √(Real.pi * α) ≠ 0 := by positivity
        have heq : A₃ * (2 * √t.val) = 3 * lam ^ 2 * (√t.val / √(Real.pi * α)) * η_cell := by
          dsimp only [A₃]; field_simp [hne]
        rw [heq]
        have h1 : 3 * lam ^ 2 * (√t.val / √(Real.pi * α)) * η_cell ≤
            3 * lam ^ 2 * (√T / √(Real.pi * α)) * η_cell := by gcongr
        have hnn : 0 ≤ 3 * lam ^ 2 * (√T / √(Real.pi * α)) * η_cell := by positivity
        exact h1.trans ((le_mul_of_one_le_right hnn hexp_t_ge1).trans
          (le_mul_of_one_le_right (mul_nonneg hnn (Real.exp_pos _).le) hexp_x_ge1))
      dsimp only [E_err]
      linarith
    have hD_prod_int : Integrable (fun z ↦ ∫ om, (D_fun z om) ^ 2 ∂μ)
        posHalfLineSpaceTimeMeasure := hD_int.integral_prod_left
    exact (integral_mono hD_prod_int hDom_int hinner_le).trans (hDom_le.trans hgs_le)
  -- Contract finite grid maximum: M ≤ E_err + (1/2) M ⟹ M ≤ 2 E_err
  have hM_le : M ≤ E_err + (1 / 2) * M := by
    refine Finset.sup'_le hne_grid _ fun p _ ↦ ?_
    rcases p with ⟨m, l⟩
    have h1 := hstep ⟨g.tGrid m.val, htGrid_mem m⟩ (g.yGrid l.val) (V_grid m l) (hReal.grid_eq m l)
    dsimp only [wGrid]
    have hmul := mul_le_mul_of_nonneg_left h1
      (mul_nonneg (Real.exp_pos (-(γ * g.tGrid m.val))).le (Real.exp_pos
          (-(a' * |g.yGrid l.val|))).le)
    have hcancel : Real.exp (-(γ * g.tGrid m.val)) * Real.exp (-(a' * |g.yGrid l.val|)) *
          ((E_err + (1 / 2) * M) * Real.exp (γ * g.tGrid m.val) * Real.exp (a' * |g.yGrid l.val|)) =
        E_err + (1 / 2) * M := by
      have h1e : Real.exp (-(γ * g.tGrid m.val)) * Real.exp (γ * g.tGrid m.val) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h2e : Real.exp (-(a' * |g.yGrid l.val|)) * Real.exp (a' * |g.yGrid l.val|) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      linear_combination (E_err + (1 / 2) * M) *
        (Real.exp (-(a' * |g.yGrid l.val|)) * Real.exp (a' * |g.yGrid l.val|) * h1e + h2e)
    linarith
  have hM_2E : M ≤ 2 * E_err := by linarith
  intro q
  have hq := hstep ⟨g.tq q, hgT ▸ g.htq q⟩ (g.xq q) (V_query q) (hReal.query_eq q)
  calc ∫ om, (Z om ⟨g.tq q, hgT ▸ g.htq q⟩ (g.xq q) - V_query q om) ^ 2 ∂μ
      ≤ (E_err + (1 / 2) * M) * Real.exp (γ * g.tq q) * Real.exp (a' * |g.xq q|) := hq
    _ ≤ (2 * E_err) * Real.exp (γ * g.tq q) * Real.exp (a' * |g.xq q|) := by
        have : E_err + (1 / 2) * M ≤ 2 * E_err := by linarith
        gcongr

/-- **Path-law uniqueness for whole-line mild SHE solutions** on $[0, T]$: any two mild
Itô–Walsh solutions for the same sub-exponential continuous initial datum $z_0$ have the exact
same law on $C([0, T], C(\mathbb{R}))$. -/
theorem wholeLineMildShe_law_unique {Ω₁ Ω₂ : Type*}
    [mΩ₁ : MeasurableSpace Ω₁] [mΩ₂ : MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {ℱ₁ : Filtration ℝ mΩ₁}
    {W₁ : (ℝ × ℝ → ℝ) → Ω₁ → ℝ} {J₁ : (ℝ × ℝ → Ω₁ → ℝ) → Ω₁ → ℝ}
    {μ₂ : Measure Ω₂} {ℱ₂ : Filtration ℝ mΩ₂}
    {W₂ : (ℝ × ℝ → ℝ) → Ω₂ → ℝ} {J₂ : (ℝ × ℝ → Ω₂ → ℝ) → Ω₂ → ℝ}
    {T α lam : ℝ} (hα : 0 < α) (hT : 0 < T)
    (hJ₁ : IsLineWalshIntegralFor μ₁ ℱ₁ T W₁ J₁)
    (hJ₂ : IsLineWalshIntegralFor μ₂ ℱ₂ T W₂ J₂)
    {z₀ : C(ℝ, ℝ)} (hz₀ : HasSubexpGrowth z₀)
    {Z₁ : Ω₁ → C(Icc (0 : ℝ) T, C(ℝ, ℝ))} {Z₂ : Ω₂ → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ₁ : IsWholeLineMildSheSolution μ₁ ℱ₁ T J₁ α lam z₀ Z₁)
    (hZ₂ : IsWholeLineMildSheSolution μ₂ ℱ₂ T J₂ α lam z₀ Z₂) :
    μ₁.map Z₁ = μ₂.map Z₂ := by
  have : IsProbabilityMeasure μ₁ := hJ₁.whiteNoise.isProbabilityMeasure
  have : IsProbabilityMeasure μ₂ := hJ₂.whiteNoise.isProbabilityMeasure
  obtain ⟨B₁, hB₁, a₁, ha₁, hZ14₁⟩ := wholeLineMildShe_memLp_pow14 hα hT hJ₁ hz₀ hZ₁
  obtain ⟨B₂', hB₂', a₂, ha₂, hZ14₂⟩ := wholeLineMildShe_memLp_pow14 hα hT hJ₂ hz₀ hZ₂
  let B : ℝ := max B₁ B₂'
  let a : ℝ := max a₁ a₂
  have hB : 0 ≤ B := le_trans hB₁ (le_max_left _ _)
  have ha : 0 ≤ a := le_trans ha₁ (le_max_left _ _)
  have hZ14_1 : ∀ (t : Icc (0 : ℝ) T) (x : ℝ),
      MemLp (fun om ↦ Z₁ om t x) ((2 * 7 : ℕ) : ℝ≥0∞) μ₁ ∧
        ∫ om, (Z₁ om t x) ^ (2 * 7) ∂μ₁ ≤ B * Real.exp (a * |x|) := fun t x ↦
    ⟨(hZ14₁ t x).1, (hZ14₁ t x).2.trans (mul_le_mul (le_max_left _ _)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))
      (Real.exp_pos _).le hB)⟩
  have hZ14_2 : ∀ (t : Icc (0 : ℝ) T) (x : ℝ),
      MemLp (fun om ↦ Z₂ om t x) ((2 * 7 : ℕ) : ℝ≥0∞) μ₂ ∧
        ∫ om, (Z₂ om t x) ^ (2 * 7) ∂μ₂ ≤ B * Real.exp (a * |x|) := fun t x ↦
    ⟨(hZ14₂ t x).1, (hZ14₂ t x).2.trans (mul_le_mul (le_max_right _ _)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)))
      (Real.exp_pos _).le hB)⟩
  refine measure_eq_of_charFun_eval_curry fun r tq xq ξ ↦ ?_
  have hcont_ev : Continuous (fun F : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) ↦
      Complex.exp (↑(∑ q : Fin r, ξ q * F (tq q) (xq q)) * Complex.I)) := by
    refine Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ?_).mul continuous_const)
    have hsum : ∀ s : Finset (Fin r),
        Continuous (fun F : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) ↦ ∑ q ∈ s, ξ q * F (tq q) (xq q)) :=
      fun s ↦ by
        classical
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a s ha ih =>
          have heq : (fun F : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) ↦
                ∑ q ∈ insert a s, ξ q * F (tq q) (xq q)) =
              fun F ↦ ξ a * F (tq a) (xq a) + ∑ q ∈ s, ξ q * F (tq q) (xq q) :=
            funext fun F ↦ Finset.sum_insert ha
          rw [heq]
          exact (continuous_const.mul ((continuous_eval_const (xq a)).comp
            (continuous_eval_const (tq a)))).add ih
    exact hsum Finset.univ
  rw [integral_map hZ₁.measurable.aemeasurable hcont_ev.aestronglyMeasurable,
    integral_map hZ₂.measurable.aemeasurable hcont_ev.aestronglyMeasurable]
  by_cases hr : r = 0
  · subst hr; simp
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  rw [Complex.dist_eq]
  let a' : ℝ := a + 1
  let B₂ : ℝ := 2 * B ^ ((1 : ℝ) / 7)
  let C_exp : ℝ := lam ^ 2 * (Real.exp (a' ^ 2 * α * T / 4) / √(Real.pi * α)) * (2 * √T)
  let K_diff : ℝ := 3 * lam ^ 2 * (Real.exp (a' ^ 2 * α * T / 4) / √(Real.pi * α)) * Real.exp a'
  have hc_pos : 0 < (2 * (K_diff + 1))⁻¹ := by positivity
  obtain ⟨γ, hγ, hγ_bd⟩ := exists_exp_weight_inv_sqrt_le hT hc_pos
  have hγ_contr : ∀ t ∈ Icc (0 : ℝ) T,
      K_diff * ∫ s in Ioo (0 : ℝ) t, Real.exp (-(γ * (t - s))) * (√(t - s))⁻¹ ≤ 1 / 2 :=
    fun t ht ↦ by
      calc K_diff * ∫ s in Ioo (0 : ℝ) t, Real.exp (-(γ * (t - s))) * (√(t - s))⁻¹
          ≤ K_diff * (2 * (K_diff + 1))⁻¹ :=
            mul_le_mul_of_nonneg_left (hγ_bd t ht) (by positivity)
        _ ≤ (K_diff + 1) * (2 * (K_diff + 1))⁻¹ := by gcongr; linarith
        _ = 1 / 2 := by
            have hne : K_diff + 1 ≠ 0 := by positivity
            field_simp [hne]
  let W_q : ℝ := (r : ℝ) * ∑ q : Fin r, ξ q ^ 2 * (Real.exp (γ * (tq q).val) * Real.exp
      (a' * |xq q|))
  have hWq_nn : 0 ≤ W_q :=
    mul_nonneg (Nat.cast_nonneg r) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  let η : ℝ := (ε / 2) ^ 2 / (2 * (W_q + 1))
  have hη_pos : 0 < η := by positivity
  obtain ⟨lNat, hL, hL_bd⟩ := exists_nat_exp_neg_le (C_exp * B₂) (show 0 < η / 3 by positivity)
  obtain ⟨R, hR, hR_bd⟩ := exists_pos_div_pow12_le (3 * C_exp * B * Real.exp a')
    (show 0 < η / 3 by positivity)
  let C_disc : ℝ := 3 * lam ^ 2 * (√T / √(Real.pi * α))
  let η_cell : ℝ := (η / 3) / (C_disc + 1)
  have hη_cell_pos : 0 < η_cell := by positivity
  -- Uniform continuity of P = lineHeatPropagatorPath on [0, T] × [-L, L]
  let ε_P : ℝ := √(η_cell / 4)
  have hεP_pos : 0 < ε_P := Real.sqrt_pos.mpr (by positivity)
  let P_box : Icc (0 : ℝ) T × Icc (-(lNat : ℝ)) (lNat : ℝ) → ℝ :=
    fun p ↦ lineHeatPropagatorPath α T z₀ p.1 p.2.val
  have hP_cont : Continuous P_box := by
    have h1 : Continuous (fun p : Icc (0 : ℝ) T × ℝ ↦ lineHeatPropagatorPath α T z₀ p.1 p.2) :=
      (Homeomorph.curry.symm (lineHeatPropagatorPath α T z₀)).continuous
    exact h1.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  have hP_uc : UniformContinuous P_box := CompactSpace.uniformContinuous_of_continuous hP_cont
  obtain ⟨δ_P, hδP_pos, hδP⟩ := Metric.uniformContinuous_iff.mp hP_uc ε_P hεP_pos
  -- Choose mesh size δ_mesh so both P increment and Walsh BDG increment are small
  let C_box : ℝ := wholeLineIncBoxConst α lam T B a (lNat : ℤ)
  have hCbox_nn : 0 ≤ C_box := wholeLineIncBoxConst_nonneg hα hT hB _
  let δ_J : ℝ := min 1 (((η_cell / 8) ^ 7) / (C_box + 1)) / 2
  have hδJ_pos : 0 < δ_J := by positivity
  let δ_mesh : ℝ := min (δ_P / 2) δ_J
  have hδm_pos : 0 < δ_mesh := lt_min (half_pos hδP_pos) hδJ_pos
  obtain ⟨K, hK, hK_dt⟩ := exists_nat_ge_div (a := T) hδm_pos
  obtain ⟨mX, hMx, hMx_dx⟩ := exists_nat_ge_div (a := 1) hδm_pos
  let g : ClampGrid :=
    { α := α, lam := lam, T := T, a₀ := 0, K := K, lNat := lNat, mX := mX, R := R,
      r := r, tq := fun q ↦ (tq q).val, xq := xq,
      hα := hα, ha₀ := le_rfl, ha₀T := hT, hK := hK, hL := hL, hMx := hMx, hR := hR,
      htq := fun q ↦ (tq q).property }
  have hg_dt_le : g.dt ≤ δ_mesh := by
    change (T - 0) / (K : ℝ) ≤ δ_mesh; rw [sub_zero]; exact hK_dt
  have hg_dx_le : g.dx ≤ δ_mesh := hMx_dx
  have hP_inc : ∀ (t₁ t₂ : Icc (0 : ℝ) T) (x₁ x₂ : ℝ),
      |x₁| ≤ (g.lNat : ℝ) → |x₂| ≤ (g.lNat : ℝ) →
      |t₁.val - t₂.val| ≤ g.dt → |x₁ - x₂| ≤ g.dx →
      |lineHeatPropagatorPath α T z₀ t₁ x₁ - lineHeatPropagatorPath α T z₀ t₂ x₂| ≤ ε_P := by
    intro t₁ t₂ x₁ x₂ hx₁ hx₂ hdt hdx
    have hx₁m : x₁ ∈ Icc (-(lNat : ℝ)) (lNat : ℝ) := abs_le.mp hx₁
    have hx₂m : x₂ ∈ Icc (-(lNat : ℝ)) (lNat : ℝ) := abs_le.mp hx₂
    have hdist : dist (t₁, (⟨x₁, hx₁m⟩ : Icc (-(lNat : ℝ)) (lNat : ℝ)))
        (t₂, ⟨x₂, hx₂m⟩) < δ_P := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · change |t₁.val - t₂.val| < δ_P
        linarith [hg_dt_le.trans (min_le_left _ _)]
      · change |x₁ - x₂| < δ_P
        linarith [hg_dx_le.trans (min_le_left _ _)]
    have hres := hδP hdist
    rw [Real.dist_eq] at hres
    exact hres.le
  have hinc_total : 2 * ε_P ^ 2 +
      4 * (C_box * (g.dt + g.dx) ^ (3 : ℝ)) ^ ((1 : ℝ) / 7) ≤ η_cell := by
    have h1 : 2 * ε_P ^ 2 = η_cell / 2 := by
      dsimp only [ε_P]; rw [Real.sq_sqrt (by positivity)]; ring
    have hsum_le1 : g.dt + g.dx ≤ 1 := by
      have h1' := hg_dt_le.trans (min_le_right _ _)
      have h2' := hg_dx_le.trans (min_le_right _ _)
      have h3' : δ_J ≤ 1 / 2 := by
        dsimp only [δ_J]; linarith [min_le_left (1 : ℝ) (((η_cell / 8) ^ 7) / (C_box + 1))]
      linarith
    have hsum_le : g.dt + g.dx ≤ ((η_cell / 8) ^ 7) / (C_box + 1) := by
      have h1' := hg_dt_le.trans (min_le_right _ _)
      have h2' := hg_dx_le.trans (min_le_right _ _)
      have h3' : δ_J ≤ (((η_cell / 8) ^ 7) / (C_box + 1)) / 2 := by
        dsimp only [δ_J]
        exact div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
      linarith
    have hpow3 : (g.dt + g.dx) ^ (3 : ℝ) ≤ g.dt + g.dx := by
      have hnn : 0 ≤ g.dt + g.dx := add_nonneg g.dt_pos.le g.dx_pos.le
      calc (g.dt + g.dx) ^ (3 : ℝ) = (g.dt + g.dx) ^ (3 : ℕ) := by norm_cast
        _ = (g.dt + g.dx) * (g.dt + g.dx) ^ 2 := by ring
        _ ≤ (g.dt + g.dx) * 1 := by
            have : (g.dt + g.dx) ^ 2 ≤ 1 := by nlinarith
            exact mul_le_mul_of_nonneg_left this hnn
        _ = g.dt + g.dx := mul_one _
    have hCmul : C_box * (g.dt + g.dx) ^ (3 : ℝ) ≤ (η_cell / 8) ^ 7 := by
      calc C_box * (g.dt + g.dx) ^ (3 : ℝ)
          ≤ C_box * (g.dt + g.dx) := mul_le_mul_of_nonneg_left hpow3 hCbox_nn
        _ ≤ (C_box + 1) * (((η_cell / 8) ^ 7) / (C_box + 1)) :=
            mul_le_mul (by linarith) hsum_le (add_nonneg g.dt_pos.le g.dx_pos.le) (by positivity)
        _ = (η_cell / 8) ^ 7 := mul_div_cancel₀ _ (by positivity)
    have h2 : 4 * (C_box * (g.dt + g.dx) ^ (3 : ℝ)) ^ ((1 : ℝ) / 7) ≤ η_cell / 2 := by
      have hroot : (C_box * (g.dt + g.dx) ^ (3 : ℝ)) ^ ((1 : ℝ) / 7) ≤ η_cell / 8 := by
        calc (C_box * (g.dt + g.dx) ^ (3 : ℝ)) ^ ((1 : ℝ) / 7)
            ≤ ((η_cell / 8) ^ 7) ^ ((1 : ℝ) / 7) :=
              Real.rpow_le_rpow (mul_nonneg hCbox_nn (Real.rpow_nonneg
                (add_nonneg g.dt_pos.le g.dx_pos.le) _)) hCmul (by norm_num)
          _ = η_cell / 8 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
              norm_num
      linarith
    linarith
  let P_ext : ℝ → ℝ → ℝ :=
    fun t x ↦ if ht : t ∈ Icc (0 : ℝ) T then lineHeatPropagatorPath α T z₀ ⟨t, ht⟩ x else 0
  obtain ⟨V₁_g, V₁_q, V₂_g, V₂_q, hR₁, hR₂, hV_cf⟩ :=
    ClampGrid.exists_clampGrid_pair g hJ₁ hJ₂ P_ext
  have hE_le : C_exp * B₂ * Real.exp (-(g.lNat : ℝ)) +
      3 * C_exp * B * Real.exp a' / g.R ^ 12 + C_disc * η_cell ≤ η := by
    have h3 : C_disc * η_cell ≤ η / 3 := by
      dsimp only [η_cell]
      calc C_disc * ((η / 3) / (C_disc + 1))
          ≤ (C_disc + 1) * ((η / 3) / (C_disc + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = η / 3 := mul_div_cancel₀ _ (by positivity)
    linarith
  have hW_eta : (2 * η) * W_q ≤ (ε / 2) ^ 2 := by
    calc (2 * η) * W_q ≤ (2 * η) * (W_q + 1) := by gcongr; linarith
      _ = (ε / 2) ^ 2 := by dsimp only [η]; field_simp [show (W_q + 1) ≠ 0 by positivity]
  have hq₁ := wholeLine_clampGrid_query_error hα hT hJ₁ hz₀ hZ₁ hB ha hγ hZ14_1 hγ_contr
    g rfl rfl rfl rfl hR₁ hη_cell_pos.le (fun m l s y hs htm hzc ↦
      (wholeLine_cell_inc_le hα hT hJ₁ hz₀ hZ₁ hB ha hZ14_1 g hP_inc m l hzc hs htm).trans
        hinc_total)
  have hq₂ := wholeLine_clampGrid_query_error hα hT hJ₂ hz₀ hZ₂ hB ha hγ hZ14_2 hγ_contr
    g rfl rfl rfl rfl hR₂ hη_cell_pos.le (fun m l s y hs htm hzc ↦
      (wholeLine_cell_inc_le hα hT hJ₂ hz₀ hZ₂ hB ha hZ14_2 g hP_inc m l hzc hs htm).trans
        hinc_total)
  have hbound₁ : ‖∫ om, Complex.exp (↑(∑ q : Fin r, ξ q * Z₁ om (tq q) (xq q)) * Complex.I) ∂μ₁ -
      ∫ om, Complex.exp (↑(∑ q : Fin r, ξ q * V₁_q q om) * Complex.I) ∂μ₁‖ ≤ ε / 2 :=
    norm_integral_cexp_lincomb_sub_le
      (fun q ↦ memLp_two_of_memLp_even (by norm_num) (hZ14_1 (tq q) (xq q)).1)
      hR₁.query_memLp ξ (fun q ↦ Real.exp (γ * (tq q).val) * Real.exp (a' * |xq q|))
      (by positivity)
      (fun q ↦ (hq₁ q).trans (by
        have h1 : 2 * (C_exp * B₂ * Real.exp (-(g.lNat : ℝ)) +
            3 * C_exp * B * Real.exp a' / g.R ^ 12 + C_disc * η_cell) *
            Real.exp (γ * (tq q).val) * Real.exp (a' * |xq q|) ≤
            2 * η * Real.exp (γ * (tq q).val) * Real.exp (a' * |xq q|) := by gcongr
        linarith))
      hW_eta
  have hbound₂ : ‖∫ om, Complex.exp (↑(∑ q : Fin r, ξ q * Z₂ om (tq q) (xq q)) * Complex.I) ∂μ₂ -
      ∫ om, Complex.exp (↑(∑ q : Fin r, ξ q * V₂_q q om) * Complex.I) ∂μ₂‖ ≤ ε / 2 :=
    norm_integral_cexp_lincomb_sub_le
      (fun q ↦ memLp_two_of_memLp_even (by norm_num) (hZ14_2 (tq q) (xq q)).1)
      hR₂.query_memLp ξ (fun q ↦ Real.exp (γ * (tq q).val) * Real.exp (a' * |xq q|))
      (by positivity)
      (fun q ↦ (hq₂ q).trans (by
        have h1 : 2 * (C_exp * B₂ * Real.exp (-(g.lNat : ℝ)) +
            3 * C_exp * B * Real.exp a' / g.R ^ 12 + C_disc * η_cell) *
            Real.exp (γ * (tq q).val) * Real.exp (a' * |xq q|) ≤
            2 * η * Real.exp (γ * (tq q).val) * Real.exp (a' * |xq q|) := by gcongr
        linarith))
      hW_eta
  have htri : ‖(∫ om, Complex.exp (↑(∑ q : Fin r, ξ q * Z₁ om (tq q) (xq q)) * Complex.I) ∂μ₁) -
        (∫ om, Complex.exp (↑(∑ q : Fin r, ξ q * Z₂ om (tq q) (xq q)) * Complex.I) ∂μ₂)‖ ≤
      ‖(∫ om, Complex.exp (↑(∑ q : Fin r, ξ q * Z₁ om (tq q) (xq q)) * Complex.I) ∂μ₁) -
        (∫ om, Complex.exp (↑(∑ q : Fin r, ξ q * V₁_q q om) * Complex.I) ∂μ₁)‖ +
      ‖(∫ om, Complex.exp (↑(∑ q : Fin r, ξ q * Z₂ om (tq q) (xq q)) * Complex.I) ∂μ₂) -
        (∫ om, Complex.exp (↑(∑ q : Fin r, ξ q * V₂_q q om) * Complex.I) ∂μ₂)‖ := by
    have hsplit : (∫ om, Complex.exp (↑(∑ q : Fin r, ξ q * Z₁ om (tq q) (xq q)) * Complex.I) ∂μ₁) -
          (∫ om, Complex.exp (↑(∑ q : Fin r, ξ q * Z₂ om (tq q) (xq q)) * Complex.I) ∂μ₂) =
        ((∫ om, Complex.exp (↑(∑ q : Fin r, ξ q * Z₁ om (tq q) (xq q)) * Complex.I) ∂μ₁) -
          (∫ om, Complex.exp (↑(∑ q : Fin r, ξ q * V₁_q q om) * Complex.I) ∂μ₁)) -
        ((∫ om, Complex.exp (↑(∑ q : Fin r, ξ q * Z₂ om (tq q) (xq q)) * Complex.I) ∂μ₂) -
          (∫ om, Complex.exp (↑(∑ q : Fin r, ξ q * V₂_q q om) * Complex.I) ∂μ₂)) := by
      rw [hV_cf ξ]; ring
    rw [hsplit]; exact norm_sub_le _ _
  linarith

end WholeLineMildLaw

end ProbabilityTheory

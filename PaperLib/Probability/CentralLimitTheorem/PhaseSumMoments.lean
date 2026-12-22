module

public import PaperLib.Probability.CentralLimitTheorem.PhaseSumLimit
public import Mathlib.Probability.ProductMeasure

import PaperLib.Probability.CentralLimitTheorem.MomentConvergence
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Moments and $L^4$ Uniform Integrability for Unit-Circle Uniform-Phase Sums

This module establishes exact second and fourth moments for unnormalized sums
`∑ k ∈ Finset.range n, Complex.exp ((φ k ω : ℂ) * Complex.I)` of i.i.d. unit-modulus random
variables with uniform phases `φ k ∼ Uniform[0, 2π]`, the resulting uniform $L^4$ bound `≤ 2`
after `(Real.sqrt n)⁻¹` normalization, Billingsley-style first-moment convergence
`∫ ‖W n‖ → √(π / 4)` and shifted quadratic asymptotics `∫ (‖S n‖ + n)^2 / (n^2 + √(π n) n + n) → 1`,
and a concrete infinite-product Lebesgue probability space witness `unitPhaseProductMeasure` on
`ℕ → ℝ`.

## Main declarations

* `ProbabilityTheory.integral_norm_sum_cexp_sq`,
  `ProbabilityTheory.integral_norm_sum_cexp_pow_four`: exact second moment `n` and fourth moment
  `2 * n ^ 2 - n` for unnormalized unit-circle uniform-phase sums.
* `ProbabilityTheory.integral_norm_inv_sqrt_mul_sum_cexp_rpow_four_le`: integrability and uniform
  $L^4$ moment bound `≤ 2` for the `(Real.sqrt n)⁻¹`-normalized sums.
* `ProbabilityTheory.tendsto_integral_norm_unitCirclePhase_clt`,
  `ProbabilityTheory.tendsto_integral_norm_add_sq_div_unitCirclePhase`: convergence of the
  normalized modulus expectation to `Real.sqrt (Real.pi / 4)` and asymptotic shifted quadratic
  moment ratio `→ 1`.
* `ProbabilityTheory.unitPhaseProductMeasure`, `ProbabilityTheory.unitPhaseProductMeasure_def`,
  `ProbabilityTheory.isProbabilityMeasure_unitPhaseProductMeasure`,
  `ProbabilityTheory.iIndepFun_coord_unitPhaseProductMeasure`,
  `ProbabilityTheory.isUniform_coord_unitPhaseProductMeasure`,
  `ProbabilityTheory.unitPhaseProductMeasure_witness`: canonical infinite-product Lebesgue measure
  on `ℕ → ℝ` with i.i.d. `Uniform[0, 2π]` coordinates and concrete CLT/moment witness.

## References

* Matteo Nerini, Gabriele Gradoni, Bruno Clerckx, *Physics-Compliant Modeling and Scaling Laws
  of Multi-RIS Aided Systems*, arXiv:2410.13089 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Exact Second and Fourth Moments and Uniform $L^4$ Bound -/

section UniformPhaseHigherMoments

private lemma cexp_mul_star_cexp (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) * star (Complex.exp ((θ : ℂ) * Complex.I)) = 1 := by
  change Complex.exp ((θ : ℂ) * Complex.I) * starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) = 1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
  norm_num

private lemma integral_cexp_four_eq_zero_of_notMem
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : ℕ → Ω → ℝ} (hindep : iIndepFun φ P)
    (hφ : ∀ k, pdf.IsUniform (φ k) (Set.Icc 0 (2 * Real.pi)) P)
    {i j k l : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (f₀ f₁ f₂ f₃ : ℝ → ℂ) (hf₀ : Continuous f₀) (hf₁ : Continuous f₁)
    (hf₂ : Continuous f₂) (hf₃ : Continuous f₃)
    (h0 : ∫ ω, f₀ (φ i ω) ∂P = 0) :
    ∫ ω, f₀ (φ i ω) * (f₁ (φ j ω) * f₂ (φ k ω) * f₃ (φ l ω)) ∂P = 0 := by
  have := isProbabilityMeasure_of_isUniform_two_pi (hφ i)
  let s : Finset ℕ := {j, k, l}
  have hi : i ∉ s := by simp [s, hij, hik, hil]
  have hind_set := hindep.indepFun_finset₀ {i} s (Finset.disjoint_singleton_left.mpr hi)
    (fun m ↦ (hφ m).aemeasurable)
  let F : (({i} : Finset ℕ) → ℝ) → ℂ := fun x ↦ f₀ (x ⟨i, Finset.mem_singleton_self i⟩)
  let G : (s → ℝ) → ℂ := fun y ↦
    f₁ (y ⟨j, by simp [s]⟩) * f₂ (y ⟨k, by simp [s]⟩) * f₃ (y ⟨l, by simp [s]⟩)
  have hF_meas : Measurable F := hf₀.measurable.comp (measurable_pi_apply _)
  have hG_meas : Measurable G :=
    ((hf₁.measurable.comp (measurable_pi_apply _)).mul
      (hf₂.measurable.comp (measurable_pi_apply _))).mul
      (hf₃.measurable.comp (measurable_pi_apply _))
  have hX_aem : AEMeasurable (fun ω (m : ({i} : Finset ℕ)) ↦ φ m.val ω) P :=
    aemeasurable_pi_iff.mpr fun m ↦ (hφ m.val).aemeasurable
  have hY_aem : AEMeasurable (fun ω (m : s) ↦ φ m.val ω) P :=
    aemeasurable_pi_iff.mpr fun m ↦ (hφ m.val).aemeasurable
  rw [hind_set.integral_fun_comp_mul_comp hX_aem hY_aem
    hF_meas.aestronglyMeasurable hG_meas.aestronglyMeasurable]
  change (∫ ω, f₀ (φ i ω) ∂P) * (∫ ω, f₁ (φ j ω) * f₂ (φ k ω) * f₃ (φ l ω) ∂P) = 0
  rw [h0, zero_mul]

private lemma integral_cexp_four_tuple
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℕ → Ω → ℝ} (hindep : iIndepFun φ P)
    (hφ : ∀ k, pdf.IsUniform (φ k) (Set.Icc 0 (2 * Real.pi)) P)
    (a b c d : ℕ) :
    ∫ ω, Complex.exp ((φ a ω : ℂ) * Complex.I) *
        star (Complex.exp ((φ b ω : ℂ) * Complex.I)) *
        Complex.exp ((φ c ω : ℂ) * Complex.I) *
        star (Complex.exp ((φ d ω : ℂ) * Complex.I)) ∂P =
      (if a = b ∧ c = d then 1 else 0) +
        (if a = d ∧ b = c ∧ a ≠ b then 1 else 0) := by
  let f : ℝ → ℂ := fun θ ↦ Complex.exp ((θ : ℂ) * Complex.I)
  let g : ℝ → ℂ := fun θ ↦ star (Complex.exp ((θ : ℂ) * Complex.I))
  have hf_cont : Continuous f := by fun_prop
  have hg_cont : Continuous g := by fun_prop
  have hf_int (m : ℕ) : ∫ ω, f (φ m ω) ∂P = 0 := by
    simpa [f] using integral_cexp_nat_mul_of_isUniform_two_pi (hφ m) one_ne_zero
  have hg_int (m : ℕ) : ∫ ω, g (φ m ω) ∂P = 0 := by
    change ∫ ω, starRingEnd ℂ (f (φ m ω)) ∂P = 0
    rw [integral_conj, hf_int m, map_zero]
  by_cases hab : a = b
  · subst hab
    by_cases hcd : c = d
    · subst hcd
      have h1 : (fun ω ↦ f (φ a ω) * g (φ a ω) * f (φ c ω) * g (φ c ω)) = fun _ ↦ (1 : ℂ) := by
        ext ω
        rw [mul_assoc (f (φ a ω) * g (φ a ω)), cexp_mul_star_cexp, cexp_mul_star_cexp, mul_one]
      change ∫ ω, f (φ a ω) * g (φ a ω) * f (φ c ω) * g (φ c ω) ∂P = _
      rw [h1, integral_const, probReal_univ, one_smul]
      simp
    · by_cases hca : c = a
      · subst c
        have hda : d ≠ a := fun hd ↦ hcd hd.symm
        have hrew : (fun ω ↦ f (φ a ω) * g (φ a ω) * f (φ a ω) * g (φ d ω)) =
            fun ω ↦ g (φ d ω) * (f (φ a ω) * g (φ a ω) * f (φ a ω)) := by
          ext ω; ring
        change ∫ ω, f (φ a ω) * g (φ a ω) * f (φ a ω) * g (φ d ω) ∂P = _
        rw [hrew, integral_cexp_four_eq_zero_of_notMem hindep hφ hda hda hda
          g f g f hg_cont hf_cont hg_cont hf_cont (hg_int d)]
        simp [hcd]
      · have hrew : (fun ω ↦ f (φ a ω) * g (φ a ω) * f (φ c ω) * g (φ d ω)) =
            fun ω ↦ f (φ c ω) * (f (φ a ω) * g (φ a ω) * g (φ d ω)) := by
          ext ω; ring
        change ∫ ω, f (φ a ω) * g (φ a ω) * f (φ c ω) * g (φ d ω) ∂P = _
        rw [hrew, integral_cexp_four_eq_zero_of_notMem hindep hφ hca hca hcd
          f f g g hf_cont hf_cont hg_cont hg_cont (hf_int c)]
        simp [hcd]
  · by_cases had : a = d
    · subst had
      by_cases hbc : b = c
      · subst hbc
        have h1 : (fun ω ↦ f (φ a ω) * g (φ b ω) * f (φ b ω) * g (φ a ω)) = fun _ ↦ (1 : ℂ) := by
          ext ω
          rw [show f (φ a ω) * g (φ b ω) * f (φ b ω) * g (φ a ω) =
            (f (φ a ω) * g (φ a ω)) * (f (φ b ω) * g (φ b ω)) by ring,
            cexp_mul_star_cexp, cexp_mul_star_cexp, mul_one]
        change ∫ ω, f (φ a ω) * g (φ b ω) * f (φ b ω) * g (φ a ω) ∂P = _
        rw [h1, integral_const, probReal_univ, one_smul]
        simp [hab]
      · have hba : b ≠ a := fun h ↦ hab h.symm
        have hrew : (fun ω ↦ f (φ a ω) * g (φ b ω) * f (φ c ω) * g (φ a ω)) =
            fun ω ↦ g (φ b ω) * (f (φ a ω) * f (φ c ω) * g (φ a ω)) := by
          ext ω; ring
        change ∫ ω, f (φ a ω) * g (φ b ω) * f (φ c ω) * g (φ a ω) ∂P = _
        rw [hrew, integral_cexp_four_eq_zero_of_notMem hindep hφ hba hbc hba
          g f f g hg_cont hf_cont hf_cont hg_cont (hg_int b)]
        simp [hab, hbc]
    · by_cases hac : a = c
      · subst hac
        by_cases hbd : b = d
        · subst hbd
          have hrew : (fun ω ↦ f (φ a ω) * g (φ b ω) * f (φ a ω) * g (φ b ω)) =
              fun ω ↦ Complex.exp ((2 : ℂ) * (φ a ω : ℂ) * Complex.I) *
                (g (φ b ω) * g (φ b ω)) := by
            ext ω
            have hexp2 : f (φ a ω) * f (φ a ω) =
                Complex.exp ((2 : ℂ) * (φ a ω : ℂ) * Complex.I) := by
              simp only [f, ← Complex.exp_add]
              congr 1; ring
            rw [show f (φ a ω) * g (φ b ω) * f (φ a ω) * g (φ b ω) =
              (f (φ a ω) * f (φ a ω)) * (g (φ b ω) * g (φ b ω)) by ring, hexp2]
          change ∫ ω, f (φ a ω) * g (φ b ω) * f (φ a ω) * g (φ b ω) ∂P = _
          rw [hrew]
          have hA : AEStronglyMeasurable
              (fun θ : ℝ ↦ Complex.exp ((2 : ℂ) * (θ : ℂ) * Complex.I)) (P.map (φ a)) :=
            (by fun_prop : Continuous fun θ : ℝ ↦
              Complex.exp ((2 : ℂ) * (θ : ℂ) * Complex.I)).aestronglyMeasurable
          have hB : AEStronglyMeasurable (fun θ : ℝ ↦ g θ * g θ) (P.map (φ b)) :=
            (by fun_prop : Continuous fun θ : ℝ ↦ g θ * g θ).aestronglyMeasurable
          have ha2 : ∫ ω, Complex.exp ((2 : ℂ) * (φ a ω : ℂ) * Complex.I) ∂P = 0 := by
            simpa using integral_cexp_nat_mul_of_isUniform_two_pi (hφ a) two_ne_zero
          rw [(hindep.indepFun hab).integral_fun_comp_mul_comp
            (hφ a).aemeasurable (hφ b).aemeasurable hA hB, ha2, zero_mul]
          simp [hab]
        · have hdb : d ≠ b := fun h ↦ hbd h.symm
          have hda : d ≠ a := fun h ↦ had h.symm
          have hrew : (fun ω ↦ f (φ a ω) * g (φ b ω) * f (φ a ω) * g (φ d ω)) =
              fun ω ↦ g (φ d ω) * (f (φ a ω) * g (φ b ω) * f (φ a ω)) := by
            ext ω; ring
          change ∫ ω, f (φ a ω) * g (φ b ω) * f (φ a ω) * g (φ d ω) ∂P = _
          rw [hrew, integral_cexp_four_eq_zero_of_notMem hindep hφ hda hdb hda
            g f g f hg_cont hf_cont hg_cont hf_cont (hg_int d)]
          simp [hab, had]
      · have hrew : (fun ω ↦ f (φ a ω) * g (φ b ω) * f (φ c ω) * g (φ d ω)) =
            fun ω ↦ f (φ a ω) * (g (φ b ω) * f (φ c ω) * g (φ d ω)) := by
          ext ω; ring
        change ∫ ω, f (φ a ω) * g (φ b ω) * f (φ c ω) * g (φ d ω) ∂P = _
        rw [hrew, integral_cexp_four_eq_zero_of_notMem hindep hφ hab hac had
          f g f g hf_cont hg_cont hf_cont hg_cont (hf_int a)]
        simp [hab, had]

/-- Exact second moment of unnormalized unit-circle phase sums:
`∫ ω, ‖∑ k ∈ Finset.range n, Complex.exp ((φ k ω : ℂ) * Complex.I)‖ ^ 2 ∂P = n`. -/
theorem integral_norm_sum_cexp_sq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℕ → Ω → ℝ} (hindep : iIndepFun φ P)
    (hφ : ∀ k, pdf.IsUniform (φ k) (Set.Icc 0 (2 * Real.pi)) P) (n : ℕ) :
    ∫ ω, ‖∑ k ∈ Finset.range n, Complex.exp ((φ k ω : ℂ) * Complex.I)‖ ^ 2 ∂P = (n : ℝ) := by
  let U : ℕ → Ω → ℂ := fun k ω ↦ Complex.exp ((φ k ω : ℂ) * Complex.I)
  let S : Ω → ℂ := fun ω ↦ ∑ k ∈ Finset.range n, U k ω
  have hU_meas (k : ℕ) : AEMeasurable (U k) P :=
    (by fun_prop : Continuous fun θ : ℝ ↦
      Complex.exp ((θ : ℂ) * Complex.I)).measurable.comp_aemeasurable (hφ k).aemeasurable
  have hS_sq_int : Integrable (fun ω ↦ ‖S ω‖ ^ 2) P := by
    have hS_aem : AEMeasurable S P :=
      Finset.aemeasurable_fun_sum (Finset.range n) fun k _ ↦ hU_meas k
    refine Integrable.of_bound (hS_aem.norm.pow_const 2).aestronglyMeasurable ((n : ℝ) ^ 2)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 2)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    calc
      ‖S ω‖ ≤ ∑ k ∈ Finset.range n, ‖U k ω‖ := norm_sum_le _ _
      _ = (n : ℝ) := by simp [U]
  have hpt (ω : Ω) :
      ((‖S ω‖ ^ 2 : ℝ) : ℂ) =
        ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, U a ω * star (U b ω) := by
    change ((‖S ω‖ ^ 2 : ℝ) : ℂ) =
      ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, U a ω * starRingEnd ℂ (U b ω)
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [S, map_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  have hterm_int (a b : ℕ) : Integrable (fun ω ↦ U a ω * star (U b ω)) P := by
    refine Integrable.of_bound
      ((hU_meas a).mul (continuous_star.measurable.comp_aemeasurable
        (hU_meas b))).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    simp [U]
  have hint_c :
      ((∫ ω, ‖S ω‖ ^ 2 ∂P : ℝ) : ℂ) =
        ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, ∫ ω, U a ω * star (U b ω) ∂P := by
    rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hS_sq_int]
    simp_rw [Complex.ofRealCLM_apply, hpt]
    rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hterm_int a b]
    exact Finset.sum_congr rfl fun a _ ↦ integral_finsetSum _ fun b _ ↦ hterm_int a b
  have hterm_val (a b : ℕ) :
      ∫ ω, U a ω * star (U b ω) ∂P = if a = b then 1 else 0 := by
    by_cases hab : a = b
    · subst hab
      have h1 : (fun ω ↦ U a ω * star (U a ω)) = fun _ ↦ (1 : ℂ) := by
        ext ω; exact cexp_mul_star_cexp (φ a ω)
      rw [h1, integral_const, probReal_univ, one_smul, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    · have hA : AEStronglyMeasurable
          (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I)) (P.map (φ a)) :=
        (by fun_prop : Continuous fun θ : ℝ ↦
          Complex.exp ((θ : ℂ) * Complex.I)).aestronglyMeasurable
      have hB : AEStronglyMeasurable
          (fun θ : ℝ ↦ star (Complex.exp ((θ : ℂ) * Complex.I))) (P.map (φ b)) :=
        (by fun_prop : Continuous fun θ : ℝ ↦
          star (Complex.exp ((θ : ℂ) * Complex.I))).aestronglyMeasurable
      rw [(hindep.indepFun hab).integral_fun_comp_mul_comp
        (hφ a).aemeasurable (hφ b).aemeasurable hA hB]
      have ha0 : ∫ ω, U a ω ∂P = 0 := by
        simpa [U] using integral_cexp_nat_mul_of_isUniform_two_pi (hφ a) one_ne_zero
      rw [ha0, zero_mul, ite_eq_right_iff.mpr fun h ↦ (hab h).elim]
  simp_rw [hterm_val] at hint_c
  have hdiag (a : ℕ) (ha : a ∈ Finset.range n) :
      (∑ b ∈ Finset.range n, (if a = b then (1 : ℂ) else 0)) = 1 := by
    rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ (h ha).elim]
  rw [Finset.sum_congr rfl hdiag, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    at hint_c
  have hre := congrArg Complex.re hint_c
  simpa using hre

/-- Exact fourth moment of unnormalized unit-circle phase sums:
`∫ ω, ‖∑ k ∈ Finset.range n, Complex.exp ((φ k ω : ℂ) * Complex.I)‖ ^ 4 ∂P = 2 * n ^ 2 - n`. -/
theorem integral_norm_sum_cexp_pow_four
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℕ → Ω → ℝ} (hindep : iIndepFun φ P)
    (hφ : ∀ k, pdf.IsUniform (φ k) (Set.Icc 0 (2 * Real.pi)) P) (n : ℕ) :
    ∫ ω, ‖∑ k ∈ Finset.range n, Complex.exp ((φ k ω : ℂ) * Complex.I)‖ ^ 4 ∂P =
      2 * (n : ℝ) ^ 2 - (n : ℝ) := by
  let U : ℕ → Ω → ℂ := fun k ω ↦ Complex.exp ((φ k ω : ℂ) * Complex.I)
  let S : Ω → ℂ := fun ω ↦ ∑ k ∈ Finset.range n, U k ω
  have hU_meas (k : ℕ) : AEMeasurable (U k) P :=
    (by fun_prop : Continuous fun θ : ℝ ↦
      Complex.exp ((θ : ℂ) * Complex.I)).measurable.comp_aemeasurable (hφ k).aemeasurable
  have hS_int : Integrable (fun ω ↦ ‖S ω‖ ^ 4) P := by
    have hS_aem : AEMeasurable S P :=
      Finset.aemeasurable_fun_sum (Finset.range n) fun k _ ↦ hU_meas k
    refine Integrable.of_bound (hS_aem.norm.pow_const 4).aestronglyMeasurable ((n : ℝ) ^ 4)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 4
    calc
      ‖S ω‖ ≤ ∑ k ∈ Finset.range n, ‖U k ω‖ := norm_sum_le _ _
      _ = (n : ℝ) := by simp [U]
  have hpt (ω : Ω) :
      ((‖S ω‖ ^ 4 : ℝ) : ℂ) =
        ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, ∑ c ∈ Finset.range n, ∑ d ∈ Finset.range n,
          U a ω * star (U b ω) * U c ω * star (U d ω) := by
    have h2 : ((‖S ω‖ ^ 2 : ℝ) : ℂ) = S ω * star (S ω) := by
      change ((‖S ω‖ ^ 2 : ℝ) : ℂ) = S ω * starRingEnd ℂ (S ω)
      rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
    have hSS :
        S ω * star (S ω) =
          ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, U a ω * star (U b ω) := by
      simp only [S, star_sum, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    calc
      ((‖S ω‖ ^ 4 : ℝ) : ℂ) = ((‖S ω‖ ^ 2 : ℝ) : ℂ) * ((‖S ω‖ ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      _ = (S ω * star (S ω)) * (S ω * star (S ω)) := by rw [h2]
      _ = (∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, U a ω * star (U b ω)) *
            (∑ c ∈ Finset.range n, ∑ d ∈ Finset.range n, U c ω * star (U d ω)) := by
          rw [hSS]
      _ = ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, ∑ c ∈ Finset.range n, ∑ d ∈ Finset.range n,
            U a ω * star (U b ω) * U c ω * star (U d ω) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  have hterm_int (a b c d : ℕ) :
      Integrable (fun ω ↦ U a ω * star (U b ω) * U c ω * star (U d ω)) P := by
    refine Integrable.of_bound
      ((((hU_meas a).mul (continuous_star.measurable.comp_aemeasurable (hU_meas b))).mul
        (hU_meas c)).mul
        (continuous_star.measurable.comp_aemeasurable (hU_meas d))).aestronglyMeasurable
      1 (ae_of_all _ fun ω ↦ ?_)
    simp [U]
  have hint_c :
      ((∫ ω, ‖S ω‖ ^ 4 ∂P : ℝ) : ℂ) =
        ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, ∑ c ∈ Finset.range n, ∑ d ∈ Finset.range n,
          ∫ ω, U a ω * star (U b ω) * U c ω * star (U d ω) ∂P := by
    rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hS_int]
    simp_rw [Complex.ofRealCLM_apply, hpt]
    rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
      integrable_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun d _ ↦ hterm_int a b c d]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum _ fun b _ ↦
      integrable_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun d _ ↦ hterm_int a b c d]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun d _ ↦ hterm_int a b c d]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    exact integral_finsetSum _ fun d _ ↦ hterm_int a b c d
  simp_rw [U, integral_cexp_four_tuple hindep hφ] at hint_c
  have hsum1 :
      (∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, ∑ c ∈ Finset.range n, ∑ d ∈ Finset.range n,
        (if a = b ∧ c = d then (1 : ℂ) else 0)) = (n : ℂ) ^ 2 := by
    have hsplit (a b c d : ℕ) :
        (if a = b ∧ c = d then (1 : ℂ) else 0) =
          (if a = b then (1 : ℂ) else 0) * (if c = d then (1 : ℂ) else 0) := by
      by_cases hab : a = b <;> by_cases hcd : c = d <;> simp [hab, hcd]
    simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul]
    have hid :
        (∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, (if a = b then (1 : ℂ) else 0)) = n := by
      have hrow (a : ℕ) (ha : a ∈ Finset.range n) :
          (∑ b ∈ Finset.range n, (if a = b then (1 : ℂ) else 0)) = 1 := by
        rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ (h ha).elim]
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hid, sq]
  have hsum2 :
      (∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, ∑ c ∈ Finset.range n, ∑ d ∈ Finset.range n,
        (if a = d ∧ b = c ∧ a ≠ b then (1 : ℂ) else 0)) = (n : ℂ) * ((n : ℂ) - 1) := by
    have hcd (a b : ℕ) (ha : a ∈ Finset.range n) (hb : b ∈ Finset.range n) :
        (∑ c ∈ Finset.range n, ∑ d ∈ Finset.range n,
          (if a = d ∧ b = c ∧ a ≠ b then (1 : ℂ) else 0)) =
          1 - (if b = a then (1 : ℂ) else 0) := by
      by_cases hba : b = a
      · subst hba
        simp
      · have hab : a ≠ b := fun h ↦ hba h.symm
        have hsplit (c d : ℕ) :
            (if a = d ∧ b = c ∧ a ≠ b then (1 : ℂ) else 0) =
              (if b = c then (1 : ℂ) else 0) * (if a = d then (1 : ℂ) else 0) := by
          simp only [eq_true hab, and_true]
          by_cases had : a = d <;> by_cases hbc : b = c <;> simp [had, hbc]
        have hinner (c : ℕ) :
            (∑ d ∈ Finset.range n,
              (if b = c then (1 : ℂ) else 0) * (if a = d then (1 : ℂ) else 0)) =
              if b = c then (1 : ℂ) else 0 := by
          rw [← Finset.mul_sum, Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ (h ha).elim,
            mul_one]
        simp_rw [hsplit, hinner]
        rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ (h hb).elim,
          ite_eq_right_iff.mpr fun h ↦ (hba h).elim]
        norm_num
    have hb_sum (a : ℕ) (ha : a ∈ Finset.range n) :
        (∑ b ∈ Finset.range n, ∑ c ∈ Finset.range n, ∑ d ∈ Finset.range n,
          (if a = d ∧ b = c ∧ a ≠ b then (1 : ℂ) else 0)) = (n : ℂ) - 1 := by
      rw [Finset.sum_congr rfl (fun b hb ↦ hcd a b ha hb), Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr fun h ↦ (h ha).elim]
    rw [Finset.sum_congr rfl hb_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp_rw [Finset.sum_add_distrib] at hint_c
  rw [hsum1, hsum2, ← Nat.cast_pow] at hint_c
  have hre := congrArg Complex.re hint_c
  simp only [Complex.ofReal_re, Complex.add_re, Complex.natCast_re,
    Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.natCast_im, mul_zero, sub_zero,
    Complex.sub_im, Complex.one_im] at hre
  push_cast at hre
  linarith

/-- Uniform $L^4$ bound on the `(Real.sqrt n)⁻¹`-normalized unit-circle phase sums: for every
`n : ℕ`, the $4$-th absolute moment is integrable and at most `2`. -/
theorem integral_norm_inv_sqrt_mul_sum_cexp_rpow_four_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℕ → Ω → ℝ} (hindep : iIndepFun φ P)
    (hφ : ∀ k, pdf.IsUniform (φ k) (Set.Icc 0 (2 * Real.pi)) P) (n : ℕ) :
    Integrable (fun ω ↦ ‖((Real.sqrt (n : ℝ))⁻¹ : ℂ) *
        ∑ k ∈ Finset.range n, Complex.exp ((φ k ω : ℂ) * Complex.I)‖ ^ (4 : ℝ)) P ∧
      ∫ ω, ‖((Real.sqrt (n : ℝ))⁻¹ : ℂ) *
        ∑ k ∈ Finset.range n, Complex.exp ((φ k ω : ℂ) * Complex.I)‖ ^ (4 : ℝ) ∂P ≤ 2 := by
  let W : Ω → ℂ := fun ω ↦ ((Real.sqrt (n : ℝ))⁻¹ : ℂ) *
    ∑ k ∈ Finset.range n, Complex.exp ((φ k ω : ℂ) * Complex.I)
  have hW_meas : AEMeasurable W P :=
    (Finset.aemeasurable_fun_sum (Finset.range n) fun k _ ↦
      (by fun_prop : Continuous fun θ : ℝ ↦
        Complex.exp ((θ : ℂ) * Complex.I)).measurable.comp_aemeasurable
        (hφ k).aemeasurable).const_mul _
  have hW_int : Integrable (fun ω ↦ ‖W ω‖ ^ (4 : ℝ)) P := by
    refine Integrable.of_bound (hW_meas.norm.pow_const 4).aestronglyMeasurable ((n : ℝ) ^ 4)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [W]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt n := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn))
      have hW_le : ‖W ω‖ ≤ n := by
        dsimp only [W]
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        calc
          (Real.sqrt n)⁻¹ * ‖∑ k ∈ Finset.range n, Complex.exp ((φ k ω : ℂ) * Complex.I)‖
              ≤ 1 * ∑ k ∈ Finset.range n, ‖Complex.exp ((φ k ω : ℂ) * Complex.I)‖ := by
                gcongr
                · exact inv_le_one_of_one_le₀ hsqrt_ge
                · exact norm_sum_le _ _
          _ = n := by simp
      calc
        ‖W ω‖ ^ (4 : ℝ) = ‖W ω‖ ^ (4 : ℕ) := by norm_cast
        _ ≤ (n : ℝ) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hW_le 4
  refine ⟨hW_int, ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hpt (ω : Ω) :
        ‖W ω‖ ^ (4 : ℝ) =
          (n : ℝ)⁻¹ ^ 2 * ‖∑ k ∈ Finset.range n, Complex.exp ((φ k ω : ℂ) * Complex.I)‖ ^ 4 := by
      have hpow : (Real.sqrt n)⁻¹ ^ 4 = (n : ℝ)⁻¹ ^ 2 := by
        calc
          (Real.sqrt n)⁻¹ ^ 4 = ((Real.sqrt n) ^ 2)⁻¹ ^ 2 := by ring
          _ = (n : ℝ)⁻¹ ^ 2 := by rw [Real.sq_sqrt hn_pos.le]
      have hW_norm : ‖W ω‖ = (Real.sqrt n)⁻¹ *
          ‖∑ k ∈ Finset.range n, Complex.exp ((φ k ω : ℂ) * Complex.I)‖ := by
        dsimp only [W]
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le]
      calc
        ‖W ω‖ ^ (4 : ℝ) = ‖W ω‖ ^ (4 : ℕ) := by norm_cast
        _ = ((Real.sqrt n)⁻¹ *
              ‖∑ k ∈ Finset.range n, Complex.exp ((φ k ω : ℂ) * Complex.I)‖) ^ 4 := by
            rw [hW_norm]
        _ = (n : ℝ)⁻¹ ^ 2 *
              ‖∑ k ∈ Finset.range n, Complex.exp ((φ k ω : ℂ) * Complex.I)‖ ^ 4 := by
            rw [mul_pow, hpow]
    dsimp only [W] at hpt
    simp_rw [hpt]
    rw [integral_const_mul, integral_norm_sum_cexp_pow_four hindep hφ n]
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hcalc : (n : ℝ)⁻¹ ^ 2 * (2 * (n : ℝ) ^ 2 - (n : ℝ)) = 2 - (n : ℝ)⁻¹ := by
      field_simp
    rw [hcalc]
    exact sub_le_self 2 (inv_nonneg.mpr hn_pos.le)

end UniformPhaseHigherMoments

/-! ### 2. CLT First-Moment Convergence and Shifted Quadratic Asymptotics -/

section UniformPhaseMomentConvergence

/-- **First-moment convergence under the 2D uniform-phase CLT**:
`∫ ω, ‖((Real.sqrt n)⁻¹ : ℂ) * ∑ k ∈ Finset.range n, Complex.exp ((φ k ω : ℂ) * Complex.I)‖ ∂P`
converges to `Real.sqrt (Real.pi / 4)` as `n → ∞`. -/
theorem tendsto_integral_norm_unitCirclePhase_clt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℕ → Ω → ℝ} (hindep : iIndepFun φ P)
    (hφ : ∀ k, pdf.IsUniform (φ k) (Set.Icc 0 (2 * Real.pi)) P) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, ‖((Real.sqrt (n : ℝ))⁻¹ : ℂ) *
        ∑ k ∈ Finset.range n, Complex.exp ((φ k ω : ℂ) * Complex.I)‖ ∂P)
      atTop (𝓝 (Real.sqrt (Real.pi / 4))) := by
  have hnorm_clt :=
    (tendstoInDistribution_unitCirclePhase_clt hindep hφ).continuous_comp continuous_norm
  have hLq : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      Integrable (fun ω ↦ |‖((Real.sqrt (n : ℝ))⁻¹ : ℂ) *
        ∑ k ∈ Finset.range n, Complex.exp ((φ k ω : ℂ) * Complex.I)‖| ^ (4 : ℝ)) P ∧
      ∫ ω, |‖((Real.sqrt (n : ℝ))⁻¹ : ℂ) *
        ∑ k ∈ Finset.range n, Complex.exp ((φ k ω : ℂ) * Complex.I)‖| ^ (4 : ℝ) ∂P ≤ C := by
    refine ⟨2, Eventually.of_forall fun n ↦ ?_⟩
    simpa [abs_of_nonneg (norm_nonneg _)] using
      integral_norm_inv_sqrt_mul_sum_cexp_rpow_four_le hindep hφ n
  have hmom := (tendsto_integral_abs_rpow_of_tendstoInDistribution
    (p := 1) (q := 4) one_pos (by norm_num) hnorm_clt hLq).2
  dsimp only [Function.comp_def, id_eq] at hmom
  have hlim :
      ∫ z : ℂ, |‖z‖| ^ (1 : ℝ) ∂circularComplexGaussianMeasure 1 = Real.sqrt (Real.pi / 4) := by
    simpa [abs_of_nonneg (norm_nonneg _)] using integral_norm_circularComplexGaussian zero_le_one
  rw [hlim] at hmom
  simpa [abs_of_nonneg (norm_nonneg _)] using hmom

/-- **Asymptotic shifted quadratic modulus ratio**:
`∫ ω, (‖∑ k ∈ Finset.range n, Complex.exp ((φ k ω : ℂ) * Complex.I)‖ + n) ^ 2 ∂P` divided by
`n ^ 2 + Real.sqrt (Real.pi * n) * n + n` converges to `1` as `n → ∞`. -/
theorem tendsto_integral_norm_add_sq_div_unitCirclePhase
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℕ → Ω → ℝ} (hindep : iIndepFun φ P)
    (hφ : ∀ k, pdf.IsUniform (φ k) (Set.Icc 0 (2 * Real.pi)) P) :
    Tendsto (fun n : ℕ ↦
      (∫ ω, (‖∑ k ∈ Finset.range n, Complex.exp ((φ k ω : ℂ) * Complex.I)‖ + (n : ℝ)) ^ 2 ∂P) /
        ((n : ℝ) ^ 2 + Real.sqrt (Real.pi * (n : ℝ)) * (n : ℝ) + (n : ℝ)))
      atTop (𝓝 1) := by
  let S : ℕ → Ω → ℂ := fun n ω ↦ ∑ k ∈ Finset.range n, Complex.exp ((φ k ω : ℂ) * Complex.I)
  let I : ℕ → ℝ := fun n ↦
    ∫ ω, ‖((Real.sqrt (n : ℝ))⁻¹ : ℂ) * S n ω‖ ∂P
  have hI_lim : Tendsto I atTop (𝓝 (Real.sqrt (Real.pi / 4))) :=
    tendsto_integral_norm_unitCirclePhase_clt hindep hφ
  have hsqrt_lim : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hinv_lim : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hnum_lim :
      Tendsto (fun n : ℕ ↦ (1 : ℝ) + 2 * (Real.sqrt (n : ℝ))⁻¹ * I n + (n : ℝ)⁻¹)
        atTop (𝓝 1) := by
    have h0 :
        Tendsto (fun n : ℕ ↦ (1 : ℝ) + 2 * (Real.sqrt (n : ℝ))⁻¹ * I n + (n : ℝ)⁻¹)
          atTop (𝓝 (1 + 2 * 0 * Real.sqrt (Real.pi / 4) + 0)) :=
      ((tendsto_const_nhds.add ((tendsto_const_nhds.mul hsqrt_lim).mul hI_lim)).add hinv_lim)
    simpa using h0
  have hden_lim :
      Tendsto (fun n : ℕ ↦ (1 : ℝ) + Real.sqrt Real.pi * (Real.sqrt (n : ℝ))⁻¹ + (n : ℝ)⁻¹)
        atTop (𝓝 1) := by
    have h0 :
        Tendsto (fun n : ℕ ↦ (1 : ℝ) + Real.sqrt Real.pi * (Real.sqrt (n : ℝ))⁻¹ + (n : ℝ)⁻¹)
          atTop (𝓝 (1 + Real.sqrt Real.pi * 0 + 0)) :=
      ((tendsto_const_nhds.add (tendsto_const_nhds.mul hsqrt_lim)).add hinv_lim)
    simpa using h0
  have hratio_lim :
      Tendsto (fun n : ℕ ↦
        ((1 : ℝ) + 2 * (Real.sqrt (n : ℝ))⁻¹ * I n + (n : ℝ)⁻¹) /
          ((1 : ℝ) + Real.sqrt Real.pi * (Real.sqrt (n : ℝ))⁻¹ + (n : ℝ)⁻¹))
        atTop (𝓝 1) := by
    have hdiv :
        Tendsto (fun n : ℕ ↦
          ((1 : ℝ) + 2 * (Real.sqrt (n : ℝ))⁻¹ * I n + (n : ℝ)⁻¹) /
            ((1 : ℝ) + Real.sqrt Real.pi * (Real.sqrt (n : ℝ))⁻¹ + (n : ℝ)⁻¹))
          atTop (𝓝 (1 / 1)) := hnum_lim.div hden_lim one_ne_zero
    rwa [div_one] at hdiv
  refine hratio_lim.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hS_aem : AEMeasurable (S n) P :=
    Finset.aemeasurable_fun_sum (Finset.range n) fun k _ ↦
      (by fun_prop : Continuous fun θ : ℝ ↦
        Complex.exp ((θ : ℂ) * Complex.I)).measurable.comp_aemeasurable (hφ k).aemeasurable
  have hS_norm_int : Integrable (fun ω ↦ ‖S n ω‖) P := by
    refine Integrable.of_bound hS_aem.norm.aestronglyMeasurable n (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    calc
      ‖S n ω‖ ≤ ∑ k ∈ Finset.range n, ‖Complex.exp ((φ k ω : ℂ) * Complex.I)‖ :=
        norm_sum_le _ _
      _ = n := by simp
  have hS_sq_int : Integrable (fun ω ↦ ‖S n ω‖ ^ 2) P := by
    refine Integrable.of_bound (hS_aem.norm.pow_const 2).aestronglyMeasurable ((n : ℝ) ^ 2)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 2)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    calc
      ‖S n ω‖ ≤ ∑ k ∈ Finset.range n, ‖Complex.exp ((φ k ω : ℂ) * Complex.I)‖ :=
        norm_sum_le _ _
      _ = n := by simp
  have hS_eq_I : ∫ ω, ‖S n ω‖ ∂P = Real.sqrt n * I n := by
    have hpt (ω : Ω) : ‖S n ω‖ = Real.sqrt n * ‖((Real.sqrt (n : ℝ))⁻¹ : ℂ) * S n ω‖ := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le,
        ← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul]
    simp_rw [hpt, integral_const_mul]
    rfl
  have hexp :
      (fun ω ↦ (‖S n ω‖ + (n : ℝ)) ^ 2) =
        fun ω ↦ ‖S n ω‖ ^ 2 + (2 * (n : ℝ)) * ‖S n ω‖ + (n : ℝ) ^ 2 := by
    ext ω; ring
  have hsq_n : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn_pos.le
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hsqrt_div : Real.sqrt n / (n : ℝ) = (Real.sqrt n)⁻¹ := by
    nth_rw 2 [← hsq_n]
    rw [div_mul_cancel_left₀ hsqrt_pos.ne']
  have hnum_eq :
      (∫ ω, (‖S n ω‖ + (n : ℝ)) ^ 2 ∂P) / (n : ℝ) ^ 2 =
        (1 : ℝ) + 2 * (Real.sqrt (n : ℝ))⁻¹ * I n + (n : ℝ)⁻¹ := by
    rw [hexp,
      integral_add (f := fun ω ↦ ‖S n ω‖ ^ 2 + (2 * (n : ℝ)) * ‖S n ω‖)
        (g := fun _ ↦ (n : ℝ) ^ 2) (hS_sq_int.add (hS_norm_int.const_mul (2 * (n : ℝ))))
        (integrable_const _),
      integral_add (f := fun ω ↦ ‖S n ω‖ ^ 2) (g := fun ω ↦ (2 * (n : ℝ)) * ‖S n ω‖)
        hS_sq_int (hS_norm_int.const_mul (2 * (n : ℝ))),
      integral_const_mul, integral_norm_sum_cexp_sq hindep hφ n, hS_eq_I,
      integral_const, probReal_univ, one_smul]
    calc
      ((n : ℝ) + 2 * (n : ℝ) * (Real.sqrt n * I n) + (n : ℝ) ^ 2) / (n : ℝ) ^ 2
          = 1 + 2 * (Real.sqrt n / (n : ℝ)) * I n + (n : ℝ)⁻¹ := by
            field_simp; ring
      _ = 1 + 2 * (Real.sqrt n)⁻¹ * I n + (n : ℝ)⁻¹ := by
            rw [hsqrt_div]
  have hden_eq :
      ((n : ℝ) ^ 2 + Real.sqrt (Real.pi * (n : ℝ)) * (n : ℝ) + (n : ℝ)) / (n : ℝ) ^ 2 =
        (1 : ℝ) + Real.sqrt Real.pi * (Real.sqrt (n : ℝ))⁻¹ + (n : ℝ)⁻¹ := by
    rw [Real.sqrt_mul Real.pi_pos.le]
    calc
      ((n : ℝ) ^ 2 + Real.sqrt Real.pi * Real.sqrt n * (n : ℝ) + (n : ℝ)) / (n : ℝ) ^ 2
          = 1 + Real.sqrt Real.pi * (Real.sqrt n / (n : ℝ)) + (n : ℝ)⁻¹ := by
            field_simp
      _ = 1 + Real.sqrt Real.pi * (Real.sqrt n)⁻¹ + (n : ℝ)⁻¹ := by
            rw [hsqrt_div]
  have hn_sq_ne : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hn_pos.ne'
  rw [← hnum_eq, ← hden_eq, div_div_div_cancel_right₀ hn_sq_ne]

end UniformPhaseMomentConvergence

/-! ### 3. Concrete Infinite-Product Lebesgue Witness on `ℕ → ℝ` -/

section ConcreteWitness

/-- Infinite product probability measure
`Measure.infinitePi (fun _ : ℕ ↦ volume[|Set.Icc 0 (2 * π)])` on `ℕ → ℝ` modeling an i.i.d.
sequence of uniform phases on `Set.Icc (0 : ℝ) (2 * Real.pi)`. -/
def unitPhaseProductMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ volume[|Set.Icc (0 : ℝ) (2 * Real.pi)])

/-- Definitional unfolding of `unitPhaseProductMeasure`. -/
theorem unitPhaseProductMeasure_def :
    unitPhaseProductMeasure =
      Measure.infinitePi (fun _ : ℕ ↦ volume[|Set.Icc (0 : ℝ) (2 * Real.pi)]) := by
  rfl

private lemma isProbabilityMeasure_cond_two_pi :
    IsProbabilityMeasure (volume[|Set.Icc (0 : ℝ) (2 * Real.pi)]) :=
  cond_isProbabilityMeasure_of_finite
    (by rw [Real.volume_Icc, sub_zero]; exact (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne')
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)

instance isProbabilityMeasure_unitPhaseProductMeasure :
    IsProbabilityMeasure unitPhaseProductMeasure := by
  have := isProbabilityMeasure_cond_two_pi
  rw [unitPhaseProductMeasure_def]
  infer_instance

/-- The coordinate projections on `ℕ → ℝ` are mutually independent under
`unitPhaseProductMeasure`. -/
theorem iIndepFun_coord_unitPhaseProductMeasure :
    iIndepFun (fun (k : ℕ) (ω : ℕ → ℝ) ↦ ω k) unitPhaseProductMeasure := by
  have := isProbabilityMeasure_cond_two_pi
  rw [unitPhaseProductMeasure_def]
  exact iIndepFun_infinitePi (X := fun _ : ℕ ↦ (id : ℝ → ℝ)) (by fun_prop)

/-- Each coordinate projection on `ℕ → ℝ` has the uniform distribution
`pdf.IsUniform _ (Set.Icc 0 (2 * Real.pi)) unitPhaseProductMeasure`. -/
theorem isUniform_coord_unitPhaseProductMeasure (k : ℕ) :
    pdf.IsUniform (fun ω : ℕ → ℝ ↦ ω k) (Set.Icc 0 (2 * Real.pi)) unitPhaseProductMeasure := by
  have := isProbabilityMeasure_cond_two_pi
  refine ⟨(measurable_pi_apply k).aemeasurable, ?_⟩
  rw [unitPhaseProductMeasure_def]
  exact Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ volume[|Set.Icc (0 : ℝ) (2 * Real.pi)]) k

/-- Concrete non-vacuity witness on `(ℕ → ℝ, unitPhaseProductMeasure)` verifying nontriviality,
probability structure, coordinate independence, uniform marginals on `[0, 2π]`, the 2D uniform-phase
CLT, first modulus moment convergence, and shifted quadratic asymptotics. -/
theorem unitPhaseProductMeasure_witness :
    Nontrivial (ℕ → ℝ) ∧
      IsProbabilityMeasure unitPhaseProductMeasure ∧
      iIndepFun (fun (k : ℕ) (ω : ℕ → ℝ) ↦ ω k) unitPhaseProductMeasure ∧
      (∀ k : ℕ, pdf.IsUniform (fun ω : ℕ → ℝ ↦ ω k)
        (Set.Icc 0 (2 * Real.pi)) unitPhaseProductMeasure) ∧
      TendstoInDistribution
        (fun (n : ℕ) (ω : ℕ → ℝ) ↦ ((Real.sqrt (n : ℝ))⁻¹ : ℂ) *
          ∑ k ∈ Finset.range n, Complex.exp ((ω k : ℂ) * Complex.I))
        atTop (id : ℂ → ℂ) (fun _ ↦ unitPhaseProductMeasure)
        (circularComplexGaussianMeasure 1) ∧
      Tendsto (fun n : ℕ ↦
        ∫ ω : ℕ → ℝ, ‖((Real.sqrt (n : ℝ))⁻¹ : ℂ) *
          ∑ k ∈ Finset.range n, Complex.exp ((ω k : ℂ) * Complex.I)‖
          ∂unitPhaseProductMeasure)
        atTop (𝓝 (Real.sqrt (Real.pi / 4))) ∧
      Tendsto (fun n : ℕ ↦
        (∫ ω : ℕ → ℝ, (‖∑ k ∈ Finset.range n, Complex.exp ((ω k : ℂ) * Complex.I)‖ +
            (n : ℝ)) ^ 2 ∂unitPhaseProductMeasure) /
          ((n : ℝ) ^ 2 + Real.sqrt (Real.pi * (n : ℝ)) * (n : ℝ) + (n : ℝ)))
        atTop (𝓝 1) :=
  ⟨inferInstance, inferInstance,
    iIndepFun_coord_unitPhaseProductMeasure, isUniform_coord_unitPhaseProductMeasure,
    tendstoInDistribution_unitCirclePhase_clt
      iIndepFun_coord_unitPhaseProductMeasure isUniform_coord_unitPhaseProductMeasure,
    tendsto_integral_norm_unitCirclePhase_clt
      iIndepFun_coord_unitPhaseProductMeasure isUniform_coord_unitPhaseProductMeasure,
    tendsto_integral_norm_add_sq_div_unitCirclePhase
      iIndepFun_coord_unitPhaseProductMeasure isUniform_coord_unitPhaseProductMeasure⟩

end ConcreteWitness

end ProbabilityTheory

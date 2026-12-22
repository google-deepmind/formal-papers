module

public import PaperLib.Probability.Concentration.StratifiedPairwisePAC

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Sharpness and Unrestricted-Class Failure Witnesses for Stratified Pairwise Risk

Continuous `Unif[0, 1]` sharpness witnesses and unrestricted-class counterexamples complementing the
McDiarmid/covering-number PAC bounds in `StratifiedPairwisePAC`:

1. **Exact `Unif[0, 1]` sample-average witness**: `unitUniformStratifiedMeasure`,
   `unitPairwiseScore`, `unitPairwiseLoss`, and `unitMeasurablePairwiseClass`.
2. **Sharp `Ω(m⁻¹/²)` fluctuation**: exact variance `1 / (24 * m)`, fourth central moment
   `≤ 1 / (192 * m ^ 2)`, and Paley–Zygmund lower bound `≥ 1 / 10` (`> 1 / 12`) at deviation scale
   `1 / √(48 * m)` for every `m ≥ 2`.
3. **Necessity of finite metric capacity**: without covering-number bounds, the supremum empirical
   discrepancy over all Borel measurable `[0, 1]`-valued kernels is `≥ 1` with probability `1`.

## Main declarations

* `ProbabilityTheory.unitUniformStratifiedMeasure`, `ProbabilityTheory.unitPairwiseScore`,
  `ProbabilityTheory.unitPairwiseLoss`, `ProbabilityTheory.unitMeasurablePairwiseClass`,
  `ProbabilityTheory.unitPairwiseScore_mem_unitMeasurablePairwiseClass`,
  `ProbabilityTheory.unitPairwiseLoss_mem_Icc_and_lipschitz`
* `ProbabilityTheory.pairwiseClassifierRisk_unitPairwiseScore`,
  `ProbabilityTheory.integral_sq_empiricalPairwiseClassifierRisk_unitPairwiseScore`,
  `ProbabilityTheory.integral_pow_four_empiricalPairwiseClassifierRisk_unitPairwiseScore_le`,
  `ProbabilityTheory.measureReal_unitPairwiseScore_abs_sub_ge_ge`,
  `ProbabilityTheory.measureReal_unitPairwiseScore_abs_sub_ge_ge_one_twelfth`,
  `ProbabilityTheory.measureReal_sSup_unitMeasurablePairwiseClass_ge_one_eq_one`

## References

* Jesse Friedbaum, Sudarshan Adiga, Ravi Tandon, *Fine-Grained Uncertainty Quantification via
  Collisions*, arXiv:2411.12127 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

section SharpnessWitness

private lemma abs_sum_le_card_mul {ι : Type*} (s : Finset ι) {f : ι → ℝ} {C : ℝ}
    (h : ∀ i ∈ s, |f i| ≤ C) : |∑ i ∈ s, f i| ≤ (s.card : ℝ) * C :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h).trans_eq
    (by simp [Finset.sum_const, nsmul_eq_mul]))

/-- Two-stratum (`Fin 2`) family assigning `Unif[0, 1]` to both strata. -/
def unitUniformStratifiedMeasure : Fin 2 → Measure ℝ :=
  fun _ ↦ ProbabilityTheory.cond volume (Icc (0 : ℝ) 1)

theorem unitUniformStratifiedMeasure_def :
    unitUniformStratifiedMeasure = fun _ : Fin 2 ↦ ProbabilityTheory.cond volume (Icc (0 : ℝ) 1) :=
  by rfl

private abbrev ν₀ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

@[simp, grind =]
theorem unitUniformStratifiedMeasure_apply (k : Fin 2) :
    unitUniformStratifiedMeasure k = volume.restrict (Icc (0 : ℝ) 1) := by
  rw [unitUniformStratifiedMeasure_def, ProbabilityTheory.cond]
  have hvol : volume (Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_Icc]
  simp [hvol]

/-- Probability measure instance for each stratum of `unitUniformStratifiedMeasure`. -/
instance instIsProbabilityMeasureUnitUniformStratifiedMeasure (k : Fin 2) :
    IsProbabilityMeasure (unitUniformStratifiedMeasure k) := by
  rw [unitUniformStratifiedMeasure_apply]; refine ⟨?_⟩; simp [Real.volume_Icc]

/-- The `1/2`-Lipschitz `[0, 1]`-valued symmetric pairwise scoring kernel on `ℝ × ℝ`. -/
def unitPairwiseScore (p : ℝ × ℝ) : ℝ := (max 0 (min 1 p.1) + max 0 (min 1 p.2)) / 2

theorem unitPairwiseScore_def (p : ℝ × ℝ) :
    unitPairwiseScore p = (max 0 (min 1 p.1) + max 0 (min 1 p.2)) / 2 := by rfl

/-- The `1`-Lipschitz `[0, 1]`-valued binary pairwise loss `ℓ(b, y) = if b then 0 else clamp(y)`. -/
def unitPairwiseLoss (b : Bool) (y : ℝ) : ℝ := if b then 0 else max 0 (min 1 y)

theorem unitPairwiseLoss_def (b : Bool) (y : ℝ) :
    unitPairwiseLoss b y = if b then 0 else max 0 (min 1 y) := by rfl

/-- The unrestricted Borel-measurable `[0, 1]`-valued pairwise kernel class on `ℝ × ℝ`. -/
def unitMeasurablePairwiseClass : Set (ℝ × ℝ → ℝ) := {V | Measurable V ∧ ∀ p, V p ∈ Icc 0 1}

theorem unitMeasurablePairwiseClass_def :
    unitMeasurablePairwiseClass = {V : ℝ × ℝ → ℝ | Measurable V ∧ ∀ p, V p ∈ Icc 0 1} := by rfl

theorem mem_unitMeasurablePairwiseClass_iff {V : ℝ × ℝ → ℝ} :
    V ∈ unitMeasurablePairwiseClass ↔ Measurable V ∧ ∀ p, V p ∈ Icc 0 1 := by
  rw [unitMeasurablePairwiseClass_def]; rfl

private def clampUnit (u : ℝ) : ℝ := max 0 (min 1 u)

private lemma measurable_clampUnit : Measurable clampUnit :=
  measurable_const.max (measurable_const.min measurable_id)

private lemma clampUnit_mem_Icc (u : ℝ) : clampUnit u ∈ Icc 0 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 u)⟩

private lemma clampUnit_of_mem_Icc {u : ℝ} (hu : u ∈ Icc 0 1) : clampUnit u = u := by
  simp [clampUnit, min_eq_right hu.2, max_eq_right hu.1]

/-- `unitPairwiseScore` is measurable and `[0, 1]`-valued. -/
theorem unitPairwiseScore_mem_unitMeasurablePairwiseClass :
    unitPairwiseScore ∈ unitMeasurablePairwiseClass := by
  rw [mem_unitMeasurablePairwiseClass_iff]; refine ⟨?_, fun p ↦ ?_⟩
  · rw [show unitPairwiseScore = fun p : ℝ × ℝ ↦ (clampUnit p.1 + clampUnit p.2) / 2 from
      funext unitPairwiseScore_def]
    exact ((measurable_clampUnit.comp measurable_fst).add
      (measurable_clampUnit.comp measurable_snd)).div_const 2
  · rw [unitPairwiseScore_def]; change (clampUnit p.1 + clampUnit p.2) / 2 ∈ Icc 0 1
    exact ⟨by linarith [(clampUnit_mem_Icc p.1).1, (clampUnit_mem_Icc p.2).1],
      by linarith [(clampUnit_mem_Icc p.1).2, (clampUnit_mem_Icc p.2).2]⟩

/-- `unitPairwiseLoss` takes values in `[0, 1]` and is `1`-Lipschitz in its second argument. -/
theorem unitPairwiseLoss_mem_Icc_and_lipschitz :
    (∀ b y, unitPairwiseLoss b y ∈ Icc 0 1) ∧
      ∀ b y₁ y₂, |unitPairwiseLoss b y₁ - unitPairwiseLoss b y₂| ≤ 1 * |y₁ - y₂| := by
  refine ⟨fun b y ↦ ?_, fun b y₁ y₂ ↦ ?_⟩
  · cases b <;> simp only [unitPairwiseLoss_def, Bool.false_eq_true, ↓reduceIte]
    · exact clampUnit_mem_Icc y
    · exact ⟨le_rfl, zero_le_one⟩
  · cases b <;> simp only [unitPairwiseLoss_def, Bool.false_eq_true, ↓reduceIte, one_mul]
    · exact (abs_max_sub_max_le_max 0 (min 1 y₁) 0 (min 1 y₂)).trans
        (by simpa using abs_min_sub_min_le_max 1 y₁ 1 y₂)
    · simp

private lemma isProb_ν₀ : IsProbabilityMeasure ν₀ := by
  change IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1))
  rw [← unitUniformStratifiedMeasure_apply 0]; infer_instance

private lemma integral_clamp_pow (d : ℕ) :
    ∫ u, (clampUnit u - 1 / 2) ^ d ∂ν₀ =
      ((1 / 2 : ℝ) ^ (d + 1) - (-1 / 2 : ℝ) ^ (d + 1)) / ((d : ℝ) + 1) := by
  have hae : (fun u ↦ (clampUnit u - 1 / 2) ^ d) =ᵐ[ν₀] fun u : ℝ ↦ (u - 1 / 2) ^ d :=
    (ae_restrict_mem measurableSet_Icc).mono fun u hu ↦ by dsimp; rw [clampUnit_of_mem_Icc hu]
  rw [integral_congr_ae hae, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ d) (1 / 2), integral_pow d]; norm_num

/-- Population pairwise classifier risk of `unitPairwiseScore` under `Unif[0, 1]` equals `1 / 2`. -/
@[simp, grind =]
theorem pairwiseClassifierRisk_unitPairwiseScore :
    pairwiseClassifierRisk unitUniformStratifiedMeasure unitPairwiseLoss unitPairwiseScore =
      1 / 2 := by
  have := isProb_ν₀
  have hcI : Integrable clampUnit ν₀ :=
    Integrable.of_bound measurable_clampUnit.aestronglyMeasurable 1 (ae_of_all _ fun u ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (clampUnit_mem_Icc u).1]; exact (clampUnit_mem_Icc u).2)
  have h1 : ∫ u, clampUnit u ∂ν₀ = 1 / 2 := by
    have h0 := integral_clamp_pow 1; simp only [pow_one] at h0; norm_num at h0
    rw [integral_sub hcI (integrable_const _), integral_const, probReal_univ, smul_eq_mul] at h0
    linarith
  have hprod : ∫ p, unitPairwiseLoss false (unitPairwiseScore p) ∂ν₀.prod ν₀ = 1 / 2 := by
    have hsp : (fun p : ℝ × ℝ ↦ unitPairwiseLoss false (unitPairwiseScore p)) =
        fun p ↦ (1 / 2 : ℝ) * ((fun x ↦ clampUnit x) p.1 * (fun _ : ℝ ↦ (1 : ℝ)) p.2 +
          (fun _ : ℝ ↦ (1 : ℝ)) p.1 * (fun y ↦ clampUnit y) p.2) := funext fun p ↦ by
      rw [unitPairwiseLoss_def]; simp only [Bool.false_eq_true, ↓reduceIte]
      change clampUnit (unitPairwiseScore p) = _
      rw [clampUnit_of_mem_Icc (unitPairwiseScore_mem_unitMeasurablePairwiseClass.2 p),
        unitPairwiseScore_def]; dsimp [clampUnit]; ring
    rw [hsp, integral_const_mul,
      integral_add (hcI.mul_prod (integrable_const 1)) ((integrable_const 1).mul_prod hcI),
      integral_prod_mul clampUnit (fun _ : ℝ ↦ (1 : ℝ)),
      integral_prod_mul (fun _ : ℝ ↦ (1 : ℝ)) clampUnit, h1, integral_const, probReal_univ]
    norm_num
  rw [pairwiseClassifierRisk_def, stratifiedPairwiseMean_def, crossStratumPairwiseMean_def,
    withinStratumPairwiseMean_def]
  simp_rw [show ∀ p, unitPairwiseLoss true (unitPairwiseScore p) = 0 from fun _ ↦ rfl,
    integral_zero, Finset.sum_const_zero, mul_zero, add_zero, unitUniformStratifiedMeasure_apply,
    show ∫ p, unitPairwiseLoss false (unitPairwiseScore p) ∂ν₀.prod ν₀ = 1 / 2 from hprod]
  have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  rw [Fin.sum_univ_two, he0, he1, Finset.sum_singleton, Finset.sum_singleton, Fintype.card_fin]
  norm_num

private lemma unit_emp_sub_half {m : ℕ} (hm : 1 ≤ m) (X : Fin 2 × Fin m → ℝ) :
    empiricalPairwiseClassifierRisk m unitPairwiseLoss unitPairwiseScore X - 1 / 2 =
      ((2 * m : ℕ) : ℝ)⁻¹ * ∑ p : Fin 2 × Fin m, (clampUnit (X p) - 1 / 2) := by
  have hlf : ∀ p : ℝ × ℝ, unitPairwiseLoss false (unitPairwiseScore p) =
      (clampUnit p.1 + clampUnit p.2) / 2 := fun p ↦ by
    rw [unitPairwiseLoss_def]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact clampUnit_of_mem_Icc (unitPairwiseScore_mem_unitMeasurablePairwiseClass.2 p)
  rw [empiricalPairwiseClassifierRisk_def, empiricalStratifiedPairwise_def,
    empiricalCrossStratumPairwise_def, empiricalWithinStratumPairwise_def]
  simp_rw [hlf, show ∀ p, unitPairwiseLoss true (unitPairwiseScore p) = 0 from fun _ ↦ rfl,
    Finset.sum_const_zero, mul_zero, add_zero]
  have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  rw [Fin.sum_univ_two, he0, he1, Finset.sum_singleton, Finset.sum_singleton]
  have hquad : ∀ a b : Fin 2,
      (∑ r : Fin m, ∑ s : Fin m, (clampUnit (X (a, r)) + clampUnit (X (b, s))) / 2) =
        ((m : ℝ) / 2) * (∑ r : Fin m, clampUnit (X (a, r)) +
          ∑ s : Fin m, clampUnit (X (b, s))) := fun a b ↦ by
    have hin : ∀ r : Fin m, (∑ s : Fin m, (clampUnit (X (a, r)) + clampUnit (X (b, s))) / 2) =
        ((m : ℝ) / 2) * clampUnit (X (a, r)) +
          (1 / 2 : ℝ) * ∑ s : Fin m, clampUnit (X (b, s)) := fun r ↦ by
      simp_rw [show ∀ s : Fin m, (clampUnit (X (a, r)) + clampUnit (X (b, s))) / 2 =
        (1 / 2 : ℝ) * clampUnit (X (a, r)) + (1 / 2 : ℝ) * clampUnit (X (b, s)) from
        fun _ ↦ by ring, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; ring
    simp_rw [hin, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; ring
  rw [hquad 0 1, hquad 1 0, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast; field_simp [hm_ne]; ring

private lemma int_add3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f₁ f₂ f₃ : Ω → ℝ}
    (h₁ : Integrable f₁ P) (h₂ : Integrable f₂ P) (h₃ : Integrable f₃ P) :
    ∫ x, (f₁ x + f₂ x + f₃ x) ∂P = ∫ x, f₁ x ∂P + ∫ x, f₂ x ∂P + ∫ x, f₃ x ∂P := by
  have h₁₂ : Integrable (fun x ↦ f₁ x + f₂ x) P := h₁.add h₂
  rw [integral_add h₁₂ h₃, integral_add h₁ h₂]

private lemma int_add4 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f₁ f₂ f₃ f₄ : Ω → ℝ}
    (h₁ : Integrable f₁ P) (h₂ : Integrable f₂ P) (h₃ : Integrable f₃ P) (h₄ : Integrable f₄ P) :
    ∫ x, (f₁ x + f₂ x + f₃ x + f₄ x) ∂P =
      ∫ x, f₁ x ∂P + ∫ x, f₂ x ∂P + ∫ x, f₃ x ∂P + ∫ x, f₄ x ∂P := by
  have h₁₂₃ : Integrable (fun x ↦ f₁ x + f₂ x + f₃ x) P := (h₁.add h₂).add h₃
  rw [integral_add h₁₂₃ h₄, int_add3 h₁ h₂ h₃]

private lemma moments_iid_fin {β : Type*} [MeasurableSpace β] (ν : Measure β)
    [IsProbabilityMeasure ν] {g : β → ℝ} (hg_meas : Measurable g) (hg_bdd : ∀ u, |g u| ≤ 1)
    (hg1 : ∫ u, g u ∂ν = 0) (hg2 : ∫ u, g u ^ 2 ∂ν = 1 / 12) (hg4 : ∫ u, g u ^ 4 ∂ν ≤ 1 / 48) :
    ∀ n : ℕ,
      (∫ x : Fin n → β, ∑ i : Fin n, g (x i) ∂Measure.pi (fun _ ↦ ν) = 0) ∧
      (∫ x : Fin n → β, (∑ i : Fin n, g (x i)) ^ 2 ∂Measure.pi (fun _ ↦ ν) = (n : ℝ) / 12) ∧
      (∫ x : Fin n → β, (∑ i : Fin n, g (x i)) ^ 4 ∂Measure.pi (fun _ ↦ ν) ≤ (n : ℝ) ^ 2 / 48)
  | 0 => by simp
  | n + 1 => by
      obtain ⟨ih1, ih2, ih4⟩ := moments_iid_fin ν hg_meas hg_bdd hg1 hg2 hg4 n
      let S_n : (Fin n → β) → ℝ := fun w ↦ ∑ j : Fin n, g (w j)
      let P_n : Measure (Fin n → β) := Measure.pi fun _ ↦ ν
      let S_succ : (Fin (n + 1) → β) → ℝ := fun x ↦ ∑ i : Fin (n + 1), g (x i)
      have hS_meas : ∀ {k : ℕ}, Measurable (fun x : Fin k → β ↦ ∑ i : Fin k, g (x i)) :=
        fun {k} ↦ Finset.measurable_sum _ fun i _ ↦ hg_meas.comp (measurable_pi_apply i)
      have hS_bdd : ∀ {k : ℕ} (x : Fin k → β), |∑ i : Fin k, g (x i)| ≤ k := fun {k} x ↦
        (abs_sum_le_card_mul _ fun i _ ↦ hg_bdd (x i)).trans_eq (by simp)
      have hg_int : ∀ d : ℕ, Integrable (fun a : β ↦ g a ^ d) ν := fun d ↦
        Integrable.of_bound (hg_meas.pow_const d).aestronglyMeasurable 1 (ae_of_all ν fun a ↦ by
          rw [Real.norm_eq_abs, abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hg_bdd a))
      have hSn_int : ∀ d : ℕ, Integrable (fun w : Fin n → β ↦ S_n w ^ d) P_n := fun d ↦
        Integrable.of_bound (hS_meas.pow_const d).aestronglyMeasurable ((n : ℝ) ^ d)
          (ae_of_all P_n fun w ↦ by
            rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hS_bdd w) d)
      have hS_succ_int : ∀ d : ℕ,
          Integrable (fun x : Fin (n + 1) → β ↦ S_succ x ^ d) (Measure.pi fun _ ↦ ν) := fun d ↦
        Integrable.of_bound (hS_meas.pow_const d).aestronglyMeasurable (((n + 1 : ℕ) : ℝ) ^ d)
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hS_bdd x) d)
      have hpeel : ∀ d : ℕ, ∫ x, S_succ x ^ d ∂Measure.pi (fun _ : Fin (n + 1) ↦ ν) =
          ∫ w, ∫ a, (g a + S_n w) ^ d ∂ν ∂P_n := fun d ↦ by
        rw [TauCeti.integral_pi_fin_succ_eq_integral_integral_finCons
          (fun _ : Fin (n + 1) ↦ ν) (hS_succ_int d)]
        simp_rw [show ∀ (a : β) (w : Fin n → β), S_succ (Fin.cons a w) = g a + S_n w from
          fun a w ↦ by simp [S_succ, S_n, Fin.sum_univ_succ]]; rfl
      have hg1_int : Integrable g ν := by simpa using hg_int 1
      have hSn1_int : Integrable S_n P_n := by simpa using hSn_int 1
      refine ⟨?_, ?_, ?_⟩
      · have hp1 := hpeel 1; simp only [pow_one] at hp1; rw [hp1]
        simp_rw [show ∀ w : Fin n → β, ∫ a, (g a + S_n w) ∂ν = S_n w from fun w ↦ by
          rw [integral_add hg1_int (integrable_const _), hg1, zero_add, integral_const,
            probReal_univ, smul_eq_mul, one_mul]]
        exact ih1
      · rw [hpeel 2]
        simp_rw [show ∀ w : Fin n → β, ∫ a, (g a + S_n w) ^ 2 ∂ν = 1 / 12 + S_n w ^ 2 from
          fun w ↦ by
            rw [show (fun a : β ↦ (g a + S_n w) ^ 2) = fun a ↦ g a ^ 2 + 2 * S_n w * g a +
              S_n w ^ 2 by funext a; ring,
              int_add3 (hg_int 2) (hg1_int.const_mul _) (integrable_const _),
              integral_const_mul, hg2, hg1, integral_const, probReal_univ, smul_eq_mul]; ring]
        rw [integral_add (integrable_const _) (hSn_int 2), integral_const, probReal_univ,
          smul_eq_mul, one_mul, ih2]; push_cast; ring
      · rw [hpeel 4]
        simp_rw [show ∀ w : Fin n → β, ∫ a, (g a + S_n w) ^ 4 ∂ν =
            (∫ a, g a ^ 4 ∂ν) + 4 * (∫ a, g a ^ 3 ∂ν) * S_n w + (1 / 2 : ℝ) * S_n w ^ 2 +
              S_n w ^ 4 from fun w ↦ by
          have h13 : Integrable (fun a ↦ g a ^ 4 + 4 * S_n w * g a ^ 3) ν :=
            (hg_int 4).add ((hg_int 3).const_mul _)
          rw [show (fun a : β ↦ (g a + S_n w) ^ 4) = fun a ↦ (g a ^ 4 + 4 * S_n w * g a ^ 3) +
              6 * S_n w ^ 2 * g a ^ 2 + 4 * S_n w ^ 3 * g a + S_n w ^ 4 by funext a; ring,
            int_add4 h13 ((hg_int 2).const_mul _) (hg1_int.const_mul _) (integrable_const _),
            integral_add (hg_int 4) ((hg_int 3).const_mul _),
            integral_const_mul, integral_const_mul, integral_const_mul, hg2, hg1,
            integral_const, probReal_univ, smul_eq_mul]; ring]
        rw [int_add4 (integrable_const _) (hSn1_int.const_mul _) ((hSn_int 2).const_mul _)
          (hSn_int 4), integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
          integral_const_mul, ih1, ih2]
        have h4_le : ∫ w, S_n w ^ 4 ∂P_n ≤ (n : ℝ) ^ 2 / 48 := ih4
        push_cast; linarith

private lemma moments_unit_sum (m : ℕ) :
    (∫ X : Fin 2 × Fin m → ℝ, (∑ p : Fin 2 × Fin m, (clampUnit (X p) - 1 / 2)) ^ 2
      ∂stratifiedSampleMeasure unitUniformStratifiedMeasure m = (2 * (m : ℝ)) / 12) ∧
    (∫ X : Fin 2 × Fin m → ℝ, (∑ p : Fin 2 × Fin m, (clampUnit (X p) - 1 / 2)) ^ 4
      ∂stratifiedSampleMeasure unitUniformStratifiedMeasure m ≤ (2 * (m : ℝ)) ^ 2 / 48) := by
  have := isProb_ν₀
  let e : Fin (Fintype.card (Fin 2 × Fin m)) ≃ Fin 2 × Fin m :=
    (Fintype.equivFin (Fin 2 × Fin m)).symm
  have htr : ∀ d : ℕ, ∫ X : Fin 2 × Fin m → ℝ, (∑ p : Fin 2 × Fin m, (clampUnit (X p) - 1 / 2)) ^ d
      ∂stratifiedSampleMeasure unitUniformStratifiedMeasure m =
    ∫ w : Fin (Fintype.card (Fin 2 × Fin m)) → ℝ,
      (∑ k : Fin (Fintype.card (Fin 2 × Fin m)), (clampUnit (w k) - 1 / 2)) ^ d
      ∂Measure.pi (fun _ ↦ ν₀) := fun d ↦ by
    rw [stratifiedSampleMeasure_def,
      show (fun p : Fin 2 × Fin m ↦ unitUniformStratifiedMeasure p.1) = fun _ ↦ ν₀ from
        funext fun p ↦ unitUniformStratifiedMeasure_apply p.1,
      ← (measurePreserving_piCongrLeft (fun _ : Fin 2 × Fin m ↦ ν₀) e).integral_comp'
        (fun X : Fin 2 × Fin m → ℝ ↦ (∑ p : Fin 2 × Fin m, (clampUnit (X p) - 1 / 2)) ^ d)]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_); dsimp only [Function.comp_apply]; congr 1
    rw [← e.sum_comp (fun p ↦ clampUnit (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e w p) - 1 / 2)]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [MeasurableEquiv.piCongrLeft_apply_apply]
  have hmoms := moments_iid_fin ν₀ (g := fun u ↦ clampUnit u - 1 / 2)
    (measurable_clampUnit.sub measurable_const)
    (fun u ↦ abs_le.mpr ⟨by linarith [(clampUnit_mem_Icc u).1],
      by linarith [(clampUnit_mem_Icc u).2]⟩)
    (by simpa using (integral_clamp_pow 1).trans (by norm_num))
    ((integral_clamp_pow 2).trans (by norm_num)) ((integral_clamp_pow 4).trans_le (by norm_num))
    (Fintype.card (Fin 2 × Fin m))
  rw [htr 2, htr 4, hmoms.2.1]; refine ⟨by simp [Fintype.card_prod], hmoms.2.2.trans_eq ?_⟩
  simp [Fintype.card_prod]

/-- **Exact `1 / (24 * m)` variance identity for `unitPairwiseScore` under `Unif[0, 1]`.** -/
theorem integral_sq_empiricalPairwiseClassifierRisk_unitPairwiseScore {m : ℕ} (hm : 2 ≤ m) :
    ∫ X, (empiricalPairwiseClassifierRisk m unitPairwiseLoss unitPairwiseScore X -
        pairwiseClassifierRisk unitUniformStratifiedMeasure unitPairwiseLoss
          unitPairwiseScore) ^ 2 ∂stratifiedSampleMeasure unitUniformStratifiedMeasure m =
      1 / (24 * (m : ℝ)) := by
  rw [pairwiseClassifierRisk_unitPairwiseScore]
  simp_rw [unit_emp_sub_half (by omega : 1 ≤ m), mul_pow]
  rw [integral_const_mul, (moments_unit_sum m).1]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast; field_simp [hm_ne]; ring

/-- **Fourth central moment bound `≤ 1 / (192 * m ^ 2)` for `unitPairwiseScore`.** -/
theorem integral_pow_four_empiricalPairwiseClassifierRisk_unitPairwiseScore_le {m : ℕ}
    (hm : 2 ≤ m) :
    ∫ X, ((empiricalPairwiseClassifierRisk m unitPairwiseLoss unitPairwiseScore X -
        pairwiseClassifierRisk unitUniformStratifiedMeasure unitPairwiseLoss
          unitPairwiseScore) ^ 2) ^ 2
      ∂stratifiedSampleMeasure unitUniformStratifiedMeasure m ≤ 1 / (192 * (m : ℝ) ^ 2) := by
  rw [pairwiseClassifierRisk_unitPairwiseScore]
  simp_rw [show ∀ X : Fin 2 × Fin m → ℝ,
      ((empiricalPairwiseClassifierRisk m unitPairwiseLoss unitPairwiseScore X - 1 / 2) ^ 2) ^ 2 =
        (((2 * m : ℕ) : ℝ)⁻¹) ^ 4 * (∑ p : Fin 2 × Fin m, (clampUnit (X p) - 1 / 2)) ^ 4 from
    fun X ↦ by rw [unit_emp_sub_half (by omega)]; ring]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (moments_unit_sum m).2 (by positivity)).trans_eq ?_
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast; field_simp [hm_ne]; ring

private lemma quad_ind_le {w c b : ℝ} (hb : 0 < b) :
    w ≤ c + w ^ 2 / (2 * b) + (b / 2 - c) * (if c ≤ w then 1 else 0) := by
  split_ifs with hcw
  · have hsq : 0 ≤ (w - b) ^ 2 / (2 * b) := div_nonneg (sq_nonneg _) (by positivity)
    have hid : c + w ^ 2 / (2 * b) + (b / 2 - c) * 1 - w = (w - b) ^ 2 / (2 * b) := by
      field_simp [hb.ne']; ring
    linarith
  · linarith [not_le.mp hcw, div_nonneg (sq_nonneg w) (by positivity : 0 ≤ 2 * b)]

/-- **Continuous `Unif[0, 1]` sharpness lower bound (`≥ 1 / 10`).** For every `m ≥ 2`, the
deviation of `unitPairwiseScore` exceeds `1 / √(48 * m)` with probability at least `1 / 10`. -/
theorem measureReal_unitPairwiseScore_abs_sub_ge_ge {m : ℕ} (hm : 2 ≤ m) :
    (1 / 10 : ℝ) ≤ (stratifiedSampleMeasure unitUniformStratifiedMeasure m).real
      {X | 1 / √(48 * (m : ℝ)) ≤
        |empiricalPairwiseClassifierRisk m unitPairwiseLoss unitPairwiseScore X -
          pairwiseClassifierRisk unitUniformStratifiedMeasure unitPairwiseLoss
            unitPairwiseScore|} := by
  let P := stratifiedSampleMeasure unitUniformStratifiedMeasure m
  let R := pairwiseClassifierRisk unitUniformStratifiedMeasure unitPairwiseLoss unitPairwiseScore
  let W : (Fin 2 × Fin m → ℝ) → ℝ :=
    fun X ↦ (empiricalPairwiseClassifierRisk m unitPairwiseLoss unitPairwiseScore X - R) ^ 2
  set c : ℝ := 1 / (48 * (m : ℝ)); set b : ℝ := 1 / (4 * (m : ℝ))
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_pos : 0 < b := by dsimp [b]; positivity
  have hW_meas : Measurable W :=
    ((measurable_empiricalPairwiseClassifierRisk m
      (fun bl ↦ by
        cases bl
        · change Measurable clampUnit; exact measurable_clampUnit
        · exact measurable_const)
      unitPairwiseScore_mem_unitMeasurablePairwiseClass.1).sub measurable_const).pow_const 2
  have hW_bdd : ∀ X, |W X| ≤ 16 := fun X ↦ by
    have hd := abs_empiricalPairwiseClassifierRisk_sub_le unitUniformStratifiedMeasure m zero_le_one
      unitPairwiseLoss_mem_Icc_and_lipschitz.1 unitPairwiseScore X
    dsimp [W, R]; rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hd 2).trans (by norm_num)
  have hW_int : Integrable W P := Integrable.of_bound hW_meas.aestronglyMeasurable 16
    (ae_of_all P fun X ↦ (Real.norm_eq_abs _).trans_le (hW_bdd X))
  have hW2_int : Integrable (fun X ↦ W X ^ 2) P :=
    Integrable.of_bound (hW_meas.pow_const 2).aestronglyMeasurable 256 (ae_of_all P fun X ↦ by
      rw [Real.norm_eq_abs, abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) (hW_bdd X) 2).trans (by norm_num))
  let E : Set (Fin 2 × Fin m → ℝ) := {X | c ≤ W X}
  have hE_meas : MeasurableSet E := measurableSet_le measurable_const hW_meas
  have hind_int : Integrable (E.indicator fun _ ↦ (1 : ℝ)) P :=
    (integrable_const 1).indicator hE_meas
  have hint_le : ∫ X, W X ∂P ≤ c + (∫ X, W X ^ 2 ∂P) / (2 * b) + (b / 2 - c) * P.real E := by
    have hR_int : Integrable (fun X ↦ c + W X ^ 2 / (2 * b) +
        (b / 2 - c) * E.indicator (fun _ ↦ (1 : ℝ)) X) P :=
      ((integrable_const c).add (hW2_int.div_const (2 * b))).add (hind_int.const_mul (b / 2 - c))
    refine (integral_mono hW_int hR_int fun X ↦ ?_).trans_eq ?_
    · classical simpa only [E, indicator_apply, mem_ofPred_eq] using quad_ind_le hb_pos
    · rw [int_add3 (integrable_const c) (hW2_int.div_const (2 * b)) (hind_int.const_mul _),
        integral_const, probReal_univ, smul_eq_mul, one_mul, integral_div, integral_const_mul,
        integral_indicator_const _ hE_meas, smul_eq_mul, mul_one]
  have hEW : ∫ X, W X ∂P = 1 / (24 * (m : ℝ)) :=
    integral_sq_empiricalPairwiseClassifierRisk_unitPairwiseScore hm
  have hdiv_le : (∫ X, W X ^ 2 ∂P) / (2 * b) ≤ 1 / (96 * (m : ℝ)) :=
    (div_le_div_of_nonneg_right
      (integral_pow_four_empiricalPairwiseClassifierRisk_unitPairwiseScore_le hm)
      (by positivity)).trans_eq (by dsimp [b]; field_simp [hm_pos.ne']; ring)
  have hp_bound : 1 / 10 ≤ P.real E := by
    have hbc : b / 2 - c = 5 / (48 * (m : ℝ)) := by dsimp [b, c]; field_simp [hm_pos.ne']; ring
    have hlin : 1 / (24 * (m : ℝ)) ≤
        1 / (48 * (m : ℝ)) + 1 / (96 * (m : ℝ)) + (5 / (48 * (m : ℝ))) * P.real E := by
      rw [hEW, hbc] at hint_le; dsimp [c] at hint_le; linarith
    have hmul := mul_le_mul_of_nonneg_left hlin (by positivity : 0 ≤ 96 * (m : ℝ))
    have hs1 : (96 * (m : ℝ)) * (1 / (24 * (m : ℝ))) = 4 := by field_simp [hm_pos.ne']; ring
    have hs2 : (96 * (m : ℝ)) * (1 / (48 * (m : ℝ)) + 1 / (96 * (m : ℝ)) +
        (5 / (48 * (m : ℝ))) * P.real E) = 3 + 10 * P.real E := by field_simp [hm_pos.ne']; ring
    linarith
  have hset_eq : E = {X | 1 / √(48 * (m : ℝ)) ≤
      |empiricalPairwiseClassifierRisk m unitPairwiseLoss unitPairwiseScore X - R|} := by
    ext X; simp only [E, W, c, mem_ofPred_eq]; rw [← sq_abs]
    have hsq_eq : (1 / √(48 * (m : ℝ))) ^ 2 = 1 / (48 * (m : ℝ)) := by
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    refine ⟨?_, ?_⟩
    · intro h
      nlinarith [abs_nonneg
        (empiricalPairwiseClassifierRisk m unitPairwiseLoss unitPairwiseScore X - R)]
    · intro h; exact hsq_eq ▸ pow_le_pow_left₀ (by positivity) h 2
  rw [← hset_eq]; exact hp_bound

/-- Corollary recording the `≥ 1 / 12` form of the `Unif[0, 1]` sharpness witness for `m ≥ 2`. -/
theorem measureReal_unitPairwiseScore_abs_sub_ge_ge_one_twelfth {m : ℕ} (hm : 2 ≤ m) :
    (1 / 12 : ℝ) ≤ (stratifiedSampleMeasure unitUniformStratifiedMeasure m).real
      {X | 1 / √(48 * (m : ℝ)) ≤
        |empiricalPairwiseClassifierRisk m unitPairwiseLoss unitPairwiseScore X -
          pairwiseClassifierRisk unitUniformStratifiedMeasure unitPairwiseLoss
            unitPairwiseScore|} :=
  (by norm_num : (1 / 12 : ℝ) ≤ 1 / 10).trans (measureReal_unitPairwiseScore_abs_sub_ge_ge hm)

/-- **Unrestricted-class uniform generalization failure on `Unif[0, 1]`.** Without finite metric
capacity bounds, the supremum discrepancy over `unitMeasurablePairwiseClass` is at least `1` with
probability `1` for every `m ≥ 2`. -/
theorem measureReal_sSup_unitMeasurablePairwiseClass_ge_one_eq_one {m : ℕ} (hm : 2 ≤ m) :
    (stratifiedSampleMeasure unitUniformStratifiedMeasure m).real
      {X | 1 ≤ sSup ((fun V ↦
        |empiricalPairwiseClassifierRisk m unitPairwiseLoss V X -
          pairwiseClassifierRisk unitUniformStratifiedMeasure unitPairwiseLoss V|) ''
        unitMeasurablePairwiseClass)} = 1 := by
  have huniv : {X : Fin 2 × Fin m → ℝ | 1 ≤ sSup ((fun V ↦
      |empiricalPairwiseClassifierRisk m unitPairwiseLoss V X -
        pairwiseClassifierRisk unitUniformStratifiedMeasure unitPairwiseLoss V|) ''
      unitMeasurablePairwiseClass)} = univ := by
    ext X; simp only [mem_ofPred_eq, mem_univ, iff_true]; classical
    let S : Set ℝ := range X
    let V_X : ℝ × ℝ → ℝ := (S ×ˢ S).indicator fun _ ↦ (1 : ℝ)
    have hV_mem : V_X ∈ unitMeasurablePairwiseClass := by
      rw [mem_unitMeasurablePairwiseClass_iff]
      refine ⟨measurable_const.indicator ((finite_range X).measurableSet.prod
        (finite_range X).measurableSet), fun p ↦ ?_⟩
      by_cases hp : p ∈ S ×ˢ S <;> simp [V_X, hp]
    have hS_null : ν₀ S = 0 := by
      have hsub : S ⊆ ⋃ p : Fin 2 × Fin m, {X p} := by
        rintro _ ⟨p, rfl⟩; exact mem_iUnion.mpr ⟨p, mem_singleton _⟩
      exact le_antisymm ((measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans
        ((Finset.sum_le_sum fun p _ ↦ Measure.restrict_apply_le _ _).trans_eq (by simp)))) zero_le
    have hpop_zero :
        pairwiseClassifierRisk unitUniformStratifiedMeasure unitPairwiseLoss V_X = 0 := by
      have hae0 : (fun p : ℝ × ℝ ↦ unitPairwiseLoss false (V_X p)) =ᵐ[ν₀.prod ν₀]
          fun _ ↦ (0 : ℝ) := by
        rw [Filter.EventuallyEq, ae_iff]
        refine measure_mono_null (fun p hp ↦ ?_) (by rw [Measure.prod_prod, hS_null, zero_mul])
        by_contra hnot; apply hp; simp [V_X, hnot, unitPairwiseLoss_def]
      rw [pairwiseClassifierRisk_def, stratifiedPairwiseMean_def, crossStratumPairwiseMean_def,
        withinStratumPairwiseMean_def]
      simp_rw [show ∀ p, unitPairwiseLoss true (V_X p) = 0 from fun _ ↦ rfl, integral_zero,
        Finset.sum_const_zero, mul_zero, add_zero, unitUniformStratifiedMeasure_apply]
      have hint0 : ∫ p, unitPairwiseLoss false (V_X p) ∂(volume.restrict (Icc (0 : ℝ) 1)).prod
          (volume.restrict (Icc (0 : ℝ) 1)) = 0 := by
        rw [integral_congr_ae hae0, integral_zero]
      simp_rw [hint0, Finset.sum_const_zero, mul_zero]
    have hemp_one : empiricalPairwiseClassifierRisk m unitPairwiseLoss V_X X = 1 := by
      rw [empiricalPairwiseClassifierRisk_def, empiricalStratifiedPairwise_def,
        empiricalWithinStratumPairwise_def]
      simp_rw [show ∀ p, unitPairwiseLoss true (V_X p) = 0 from fun _ ↦ rfl,
        Finset.sum_const_zero, mul_zero, add_zero, empiricalCrossStratumPairwise_def,
        show ∀ i j : Fin 2, ∀ r s : Fin m,
          unitPairwiseLoss false (V_X (X (i, r), X (j, s))) = 1 from fun i j r s ↦ by
            have hm1 : (X (i, r), X (j, s)) ∈ S ×ˢ S := ⟨⟨(i, r), rfl⟩, ⟨(j, s), rfl⟩⟩
            simp [V_X, hm1, unitPairwiseLoss_def]]
      have hconst := empiricalCrossStratumPairwise_const (κ := Fin 2) (by omega : 1 ≤ m)
        (by decide : 2 ≤ Fintype.card (Fin 2)) 1 X
      rwa [empiricalCrossStratumPairwise_def] at hconst
    have hbdd : BddAbove ((fun V ↦ |empiricalPairwiseClassifierRisk m unitPairwiseLoss V X -
        pairwiseClassifierRisk unitUniformStratifiedMeasure unitPairwiseLoss V|) ''
        unitMeasurablePairwiseClass) := ⟨4 * 1, by
      rintro _ ⟨V, _, rfl⟩; dsimp only
      exact abs_empiricalPairwiseClassifierRisk_sub_le unitUniformStratifiedMeasure m zero_le_one
        unitPairwiseLoss_mem_Icc_and_lipschitz.1 V X⟩
    have hval : 1 ≤ |empiricalPairwiseClassifierRisk m unitPairwiseLoss V_X X -
        pairwiseClassifierRisk unitUniformStratifiedMeasure unitPairwiseLoss V_X| := by
      rw [hemp_one, hpop_zero]; norm_num
    exact hval.trans (le_csSup hbdd (mem_image_of_mem _ hV_mem))
  rw [huniv, probReal_univ]

end SharpnessWitness

end ProbabilityTheory

end

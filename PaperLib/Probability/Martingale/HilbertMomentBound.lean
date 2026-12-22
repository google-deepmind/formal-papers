/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Independence.Basic
public import PaperLib.Probability.StochasticApproximation.MartingaleDifference

import Mathlib.Probability.Independence.Integration
import PaperLib.Probability.Martingale.HilbertVonBahr

/-!
# Hilbert-Space Von Bahr–Esseen $L^p$ Inequality ($1 < p \le 2$)

Extends the von Bahr–Esseen $L^p$ inequality ($1 < p \le 2$, constant $2^{2 - p}$) under standard
Lean axioms to real inner product and Hilbert spaces by specializing the full $1 \le p \le 2$
development in `PaperLib.Probability.Martingale.HilbertVonBahr`.

## Main results

* `InnerProductSpace.norm_add_rpow_le_of_one_lt_le_two`: elementary inner-product
  von Bahr–Esseen inequality for $1 < p \le 2$.
* `MeasureTheory.IsMartingaleDifference.condExp_norm_martingaleSum_rpow_le_hilbert`,
  `MeasureTheory.IsMartingaleDifference.integral_norm_martingaleSum_rpow_le_hilbert`:
  conditional and unconditional $L^p$ bounds for Hilbert-space martingale-difference sums.
* `MeasureTheory.IsMartingaleDifference.condExp_norm_weightedNoiseSum_rpow_le`,
  `MeasureTheory.IsMartingaleDifference.integral_norm_weightedNoiseSum_rpow_le_hilbert`,
  `MeasureTheory.IsMartingaleDifference.integral_norm_deterministic_weightedNoiseSum_rpow_le`:
  conditional, adapted-weight, and deterministic-weight bounds for `weightedNoiseSum`.
* `ProbabilityTheory.iIndepFun.integral_norm_sum_rpow_le_hilbert`: finite-sum specialization for
  mutually independent centered random vectors in a separable Hilbert space.
* `InnerProductSpace.exists_euclideanSpace_norm_add_rpow_fails_of_two_lt`,
  `MeasureTheory.exists_nontrivial_hilbert_vonBahrEsseen_bool`,
  `MeasureTheory.exists_not_isMartingaleDifference_hilbert_vonBahrEsseen_fails_bool`,
  `MeasureTheory.exists_orthogonal_collinear_hilbert_vonBahrEsseen_bool`:
  non-vacuity and sharpness witnesses on `Bool` and `Fin 2 → Bool` into
  `EuclideanSpace ℝ (Fin 2)`.

## References

* Bengt von Bahr and Carl-Gustav Esseen, "Inequalities for the $r$th absolute moment of a sum of
  random variables, $1 \le r \le 2$", *Annals of Mathematical Statistics* **36** (1965), no. 1,
  299–303, DOI: `10.1214/aoms/1177700291`.
* Tao Sun, Xinwang Liu, Kun Yuan, *Revisiting Gradient Normalization and Clipping for Nonconvex
  SGD under Heavy-Tailed Noise: Necessity, Sufficiency, and Acceleration*, arXiv:2410.16561
  (2024) (source licensed under CC0 1.0).
-/

public section
noncomputable section
open Filter Finset MeasureTheory Set
open scoped ENNReal InnerProductSpace MeasureTheory NNReal ProbabilityTheory

namespace InnerProductSpace

/-- Elementary inner-product von Bahr–Esseen inequality for exponents `1 < p ≤ 2`:
`‖x + y‖ ^ p ≤ ‖x‖ ^ p + p * ‖x‖ ^ (p - 2) * ⟪x, y⟫_ℝ + 2 ^ (2 - p) * ‖y‖ ^ p`. -/
theorem norm_add_rpow_le_of_one_lt_le_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : E) {p : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2) :
    ‖x + y‖ ^ p ≤
      ‖x‖ ^ p + p * ‖x‖ ^ (p - 2) * ⟪x, y⟫_ℝ + (2 : ℝ) ^ (2 - p) * ‖y‖ ^ p :=
  Real.norm_add_rpow_le_of_one_lt_le_two x y hp₁ hp₂

end InnerProductSpace

namespace MeasureTheory

/-- Conditional von Bahr–Esseen $L^p$ inequality ($1 < p \le 2$) for Hilbert-space
martingale-difference sequences given $m_0 \le \mathcal{F}_0$. -/
theorem IsMartingaleDifference.condExp_norm_martingaleSum_rpow_le_hilbert
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {X : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} (hX : IsMartingaleDifference X ℱ μ)
    {p : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2) {T : ℕ}
    (hint : ∀ k < T, Integrable (fun ω ↦ ‖X k ω‖ ^ p) μ)
    {m₀ : MeasurableSpace Ω} (hm₀ : m₀ ≤ ℱ 0) :
    μ[fun ω ↦ ‖martingaleSum X T ω‖ ^ p | m₀] ≤ᵐ[μ]
      fun ω ↦ (2 : ℝ) ^ (2 - p) * ∑ k ∈ Finset.range T, μ[fun ω' ↦ ‖X k ω'‖ ^ p | m₀] ω :=
  hX.condExp_norm_martingaleSum_rpow_le hp₁.le hp₂ hint hm₀

/-- Unconditional von Bahr–Esseen $L^p$ inequality ($1 < p \le 2$) for Hilbert-space
martingale-difference sequences. -/
theorem IsMartingaleDifference.integral_norm_martingaleSum_rpow_le_hilbert
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {X : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} [SigmaFiniteFiltration μ ℱ]
    (hX : IsMartingaleDifference X ℱ μ) {p : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2) {T : ℕ}
    (hint : ∀ k < T, Integrable (fun ω ↦ ‖X k ω‖ ^ p) μ) :
    ∫ ω, ‖martingaleSum X T ω‖ ^ p ∂μ ≤
      (2 : ℝ) ^ (2 - p) * ∑ k ∈ Finset.range T, ∫ ω, ‖X k ω‖ ^ p ∂μ :=
  hX.integral_norm_martingaleSum_rpow_le hp₁.le hp₂ hint

/-- Conditional von Bahr–Esseen $L^p$ inequality ($1 < p \le 2$) for `weightedNoiseSum w X T`
with strongly adapted weights `w`. -/
theorem IsMartingaleDifference.condExp_norm_weightedNoiseSum_rpow_le
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {X : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} (hX : IsMartingaleDifference X ℱ μ)
    {p : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2) {T : ℕ}
    {w : ℕ → Ω → ℝ} (hw : StronglyAdapted ℱ w)
    (hint : ∀ k < T, Integrable (fun ω ↦ ‖w k ω • X k ω‖ ^ p) μ)
    {m₀ : MeasurableSpace Ω} (hm₀ : m₀ ≤ ℱ 0) :
    μ[fun ω ↦ ‖weightedNoiseSum w X T ω‖ ^ p | m₀] ≤ᵐ[μ]
      fun ω ↦ (2 : ℝ) ^ (2 - p) *
        ∑ k ∈ Finset.range T, μ[fun ω' ↦ ‖w k ω' • X k ω'‖ ^ p | m₀] ω :=
  hX.condExp_norm_weightedNoiseSum_adapted_rpow_le hw hp₁.le hp₂ hint hm₀

/-- Unconditional von Bahr–Esseen $L^p$ inequality ($1 < p \le 2$) for `weightedNoiseSum w X T`
with strongly adapted weights `w`. -/
theorem IsMartingaleDifference.integral_norm_weightedNoiseSum_rpow_le_hilbert
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {X : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} [SigmaFiniteFiltration μ ℱ]
    (hX : IsMartingaleDifference X ℱ μ) {p : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2) {T : ℕ}
    {w : ℕ → Ω → ℝ} (hw : StronglyAdapted ℱ w)
    (hint : ∀ k < T, Integrable (fun ω ↦ ‖w k ω • X k ω‖ ^ p) μ)
    (hint1 : ∀ k < T, Integrable (fun ω ↦ w k ω • X k ω) μ) :
    ∫ ω, ‖weightedNoiseSum w X T ω‖ ^ p ∂μ ≤
      (2 : ℝ) ^ (2 - p) * ∑ k ∈ Finset.range T, ∫ ω, ‖w k ω • X k ω‖ ^ p ∂μ := by
  have hint' : ∀ k < T, Integrable (fun ω ↦ |w k ω| ^ p * ‖X k ω‖ ^ p) μ := fun k hk ↦ by
    simpa only [norm_smul, Real.norm_eq_abs,
      Real.mul_rpow (abs_nonneg _) (norm_nonneg _)] using hint k hk
  have hle := hX.integral_norm_weightedNoiseSum_adapted_rpow_le hw hp₁.le hp₂ hint1 hint'
  refine hle.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]

/-- Unconditional von Bahr–Esseen $L^p$ inequality ($1 < p \le 2$) for `weightedNoiseSum` with
deterministic weights `w : ℕ → ℝ`. -/
theorem IsMartingaleDifference.integral_norm_deterministic_weightedNoiseSum_rpow_le
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {X : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} [SigmaFiniteFiltration μ ℱ]
    (hX : IsMartingaleDifference X ℱ μ) {p : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2) {T : ℕ}
    (w : ℕ → ℝ) (hint : ∀ k < T, Integrable (fun ω ↦ ‖X k ω‖ ^ p) μ) :
    ∫ ω, ‖weightedNoiseSum (fun k _ ↦ w k) X T ω‖ ^ p ∂μ ≤
      (2 : ℝ) ^ (2 - p) * ∑ k ∈ Finset.range T, |w k| ^ p * ∫ ω, ‖X k ω‖ ^ p ∂μ :=
  hX.integral_norm_weightedNoiseSum_rpow_le w hp₁.le hp₂ hint

end MeasureTheory

namespace ProbabilityTheory

/-- Von Bahr–Esseen $L^p$ inequality ($1 < p \le 2$) for finite sums of mutually independent
centered random vectors in a separable Hilbert space. -/
theorem iIndepFun.integral_norm_sum_rpow_le_hilbert {Ω E ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {X : ι → Ω → E} (h_indep : iIndepFun X μ) {s : Finset ι} {p : ℝ}
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (h_meas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h_int : ∀ i ∈ s, Integrable (fun ω ↦ ‖X i ω‖ ^ p) μ)
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0) :
    ∫ ω, ‖∑ i ∈ s, X i ω‖ ^ p ∂μ ≤ (2 : ℝ) ^ (2 - p) * ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ p ∂μ :=
  h_indep.integral_norm_sum_rpow_le hp₁.le hp₂
    (fun i hi ↦ (h_meas i hi).aestronglyMeasurable) h_int h_mean

end ProbabilityTheory

/-! ### Nontrivial non-vacuity and sharpness witnesses -/

private lemma sq_rpow_half {a p : ℝ} (ha : 0 ≤ a) : (a ^ 2) ^ (p / 2) = a ^ p := by
  rw [← Real.rpow_two, ← Real.rpow_mul ha, mul_div_cancel₀ _ two_ne_zero]

private def eVec (i : Fin 2) : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single i 1

private lemma norm_eVec (i : Fin 2) : ‖eVec i‖ = 1 := by simp [eVec]

private lemma inner_eVec : ⟪eVec 0, eVec 1⟫_ℝ = 0 := by simp [eVec, PiLp.inner_apply]

private def sgn (b : Bool) : ℝ := if b then 1 else -1

private def coinMeas : Measure Bool := (2⁻¹ : ℝ≥0∞) • .dirac true + (2⁻¹ : ℝ≥0∞) • .dirac false

private lemma coinProb : IsProbabilityMeasure coinMeas :=
  ⟨by simp [coinMeas, Measure.dirac_apply', ENNReal.inv_two_add_inv_two]⟩

private def coinFil : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
  ⟨fun k ↦ match k with
    | 0 => ⊥
    | _ + 1 => ⊤,
    fun i j _ ↦ by cases i <;> [exact bot_le; cases j <;> [omega; rfl]], fun _ _ _ ↦ trivial⟩

private def twoFil : Filtration ℕ (inferInstance : MeasurableSpace (Fin 2 → Bool)) :=
  ⟨fun k ↦ match k with
    | 0 => ⊥
    | 1 => .comap (fun ω : Fin 2 → Bool ↦ ω 0) inferInstance
    | _ + 2 => inferInstance,
    fun i j h ↦ match i, j, h with
    | 0, _, _ => bot_le
    | 1, 1, _ => le_rfl
    | 1, _ + 2, _ => Measurable.of_discrete.comap_le
    | _ + 2, _ + 2, _ => le_rfl
    | _ + 1, 0, h | _ + 2, 1, h => absurd h (by omega),
    fun k ↦ match k with
    | 0 => bot_le
    | 1 => Measurable.of_discrete.comap_le
    | _ + 2 => le_rfl⟩

private def prodMeas : Measure (Fin 2 → Bool) := Measure.pi (fun _ : Fin 2 ↦ coinMeas)

private lemma prodProb : IsProbabilityMeasure prodMeas :=
  @Measure.pi.instIsProbabilityMeasure _ _ _ _ _ fun _ ↦ coinProb

private lemma intProd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : (Fin 2 → Bool) → E) : ∫ ω, f ω ∂prodMeas = (1 / 4 : ℝ) •
      (f ![true, true] + f ![true, false] + f ![false, true] + f ![false, false]) := by
  let : IsProbabilityMeasure coinMeas := coinProb
  let : IsProbabilityMeasure prodMeas := prodProb
  have hm (ω : Fin 2 → Bool) : prodMeas.real {ω} = 1 / 4 := by
    simp only [Measure.real_def, prodMeas, Measure.pi_singleton, Fin.prod_univ_two]
    cases ω 0 <;> cases ω 1 <;> norm_num [coinMeas, Measure.dirac_apply', ENNReal.toReal_inv]
  have hu : (Finset.univ : Finset (Fin 2 → Bool)) =
      {![true, true], ![true, false], ![false, true], ![false, false]} := by decide
  rw [integral_fintype .of_finite, hu]
  simp [hm, ← smul_sum, add_assoc]

private lemma ceFstZero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (v : E) : prodMeas[fun ω : Fin 2 → Bool ↦ sgn (ω 1) • v | twoFil 1] =ᵐ[prodMeas] 0 := by
  let : IsProbabilityMeasure prodMeas := prodProb
  refine (ae_eq_condExp_of_forall_setIntegral_eq (twoFil.le 1) .of_finite
    (fun _ _ _ ↦ Integrable.of_finite.integrableOn) (fun s ⟨A, _, hA⟩ _ ↦ ?_)
    stronglyMeasurable_zero.aestronglyMeasurable).symm
  simp only [Pi.zero_apply, integral_zero]
  symm
  rw [← hA, ← integral_indicator (twoFil.le 1 _ ⟨A, trivial, rfl⟩), intProd]
  by_cases ht : true ∈ A <;> by_cases hf : false ∈ A <;> simp [Set.indicator, ht, hf, sgn]

private def twoProc (v₀ v₁ : EuclideanSpace ℝ (Fin 2)) :
    ℕ → (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2)
  | 0, ω => sgn (ω 0) • v₀
  | 1, ω => sgn (ω 1) • v₁
  | _ + 2, _ => 0

private lemma twoMD (v₀ v₁ : EuclideanSpace ℝ (Fin 2)) :
    IsMartingaleDifference (twoProc v₀ v₁) twoFil prodMeas := by
  let : IsProbabilityMeasure prodMeas := prodProb
  refine isMartingaleDifference_iff.mpr ⟨(fun k ↦ match k with
    | 0 => ((Measurable.of_discrete (α := Bool) (β := ℝ) (f := sgn)).comp
        (comap_measurable (fun ω : Fin 2 → Bool ↦ ω 0))).stronglyMeasurable.smul_const v₀
    | k + 1 => (.of_discrete : StronglyMeasurable (twoProc v₀ v₁ (k + 1)))),
    fun _ ↦ .of_finite, (fun k ↦ match k with
      | 0 => by
        rw [show twoFil 0 = ⊥ from rfl, condExp_bot]
        exact ae_of_all _ fun _ ↦ by rw [intProd]; simp [twoProc, sgn]
      | 1 => ceFstZero v₁
      | m + 2 => by rw [show twoProc v₀ v₁ (m + 2) = 0 by ext; rfl, condExp_zero])⟩

private lemma orthInt (p : ℝ) : ∫ ω, ‖sgn (ω 0) • eVec 0 + sgn (ω 1) • eVec 1‖ ^ p ∂prodMeas =
    (2 : ℝ) ^ (p / 2) := by
  let : IsProbabilityMeasure prodMeas := prodProb
  have hsq (ω : Fin 2 → Bool) : ‖sgn (ω 0) • eVec 0 + sgn (ω 1) • eVec 1‖ ^ 2 = 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, norm_eVec, norm_eVec, real_inner_smul_left,
      real_inner_smul_right, inner_eVec]
    cases ω 0 <;> cases ω 1 <;> norm_num [sgn]
  simp_rw [← sq_rpow_half (norm_nonneg _), hsq]
  simp [probReal_univ]

private lemma collInt {p : ℝ} (hp : 0 < p) : ∫ ω, ‖sgn (ω 0) • eVec 0 + sgn (ω 1) • eVec 0‖ ^ p
    ∂prodMeas = (2 : ℝ) ^ (p - 1) := by
  let : IsProbabilityMeasure prodMeas := prodProb
  simp_rw [show ∀ ω : Fin 2 → Bool, ‖sgn (ω 0) • eVec 0 + sgn (ω 1) • eVec 0‖ ^ p =
    |sgn (ω 0) + sgn (ω 1)| ^ p from fun ω ↦ by
    rw [← add_smul, norm_smul, norm_eVec, mul_one, Real.norm_eq_abs], intProd, smul_eq_mul]
  norm_num [sgn, hp.ne']
  rw [show (1 / 4 : ℝ) * ((2 : ℝ) ^ p + (2 : ℝ) ^ p) = (2 : ℝ) ^ p *
    (2 : ℝ) ^ (-1 : ℝ) by norm_num [Real.rpow_neg_one]; ring, ← Real.rpow_add two_pos]
  ring_nf

private lemma ocSummary {S_orth S_coll T_orth T_coll : ℝ → ℝ}
    (hSo : ∀ p, S_orth p = (2 : ℝ) ^ (p / 2)) (hSc : ∀ p, 0 < p → S_coll p = (2 : ℝ) ^ (p - 1))
    (hTo : ∀ p, T_orth p = 2) (hTc : ∀ p, T_coll p = 2)
    (hlo : ∀ p, 1 < p → p ≤ 2 → S_orth p ≤ (2 : ℝ) ^ (2 - p) * T_orth p)
    (hlc : ∀ p, 1 < p → p ≤ 2 → S_coll p ≤ (2 : ℝ) ^ (2 - p) * T_coll p) :
    (∀ p : ℝ, 1 < p → p ≤ 2 → S_orth p = (2 : ℝ) ^ (p / 2) ∧ S_coll p = (2 : ℝ) ^ (p - 1) ∧
      S_orth p ≤ (2 : ℝ) ^ (2 - p) * T_orth p ∧ S_coll p ≤ (2 : ℝ) ^ (2 - p) * T_coll p) ∧
    (S_orth 2 = (2 : ℝ) ^ ((2 : ℝ) - 2) * T_orth 2) ∧
    (S_coll 2 = (2 : ℝ) ^ ((2 : ℝ) - 2) * T_coll 2) ∧ ∀ p : ℝ, 2 < p →
      (2 : ℝ) ^ (2 - p) * T_orth p < S_orth p ∧ (2 : ℝ) ^ (2 - p) * T_coll p < S_coll p := by
  have hlt {a p : ℝ} (ha : 2 - p + 1 < a) : (2 : ℝ) ^ (2 - p) * 2 < (2 : ℝ) ^ a := by
    rw [← Real.rpow_add_one two_pos.ne']
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two ha
  exact ⟨fun p h₁ h₂ ↦ ⟨hSo p, hSc p (by linarith), hlo p h₁ h₂, hlc p h₁ h₂⟩,
    by rw [hSo 2, hTo 2]; norm_num, by rw [hSc 2 zero_lt_two, hTc 2]; norm_num,
    fun p hp ↦ ⟨by rw [hSo, hTo]; exact hlt (by linarith),
      by rw [hSc _ (by linarith), hTc]; exact hlt (by linarith)⟩⟩

private lemma sumStep (f : Fin 2 → EuclideanSpace ℝ (Fin 2)) (hf : ∀ i, ‖f i‖ = 1) (p : ℝ) :
    ∑ i : Fin 2, ∫ ω : Fin 2 → Bool, ‖sgn (ω i) • f i‖ ^ p ∂prodMeas = 2 := by
  let : IsProbabilityMeasure prodMeas := prodProb
  simp [show ∀ i (ω : Fin 2 → Bool), ‖sgn (ω i) • f i‖ ^ p = 1 from fun i ω ↦ by
    cases ω i <;> simp [sgn, hf i], probReal_univ]

namespace InnerProductSpace

/-- Sharpness witness for `p ≤ 2` in `InnerProductSpace.norm_add_rpow_le_of_one_lt_le_two` in
`EuclideanSpace ℝ (Fin 2)` for every `p > 2`. -/
theorem exists_euclideanSpace_norm_add_rpow_fails_of_two_lt {p : ℝ} (hp : 2 < p) :
    ∃ x y : EuclideanSpace ℝ (Fin 2),
      ‖x‖ ^ p + p * ‖x‖ ^ (p - 2) * ⟪x, y⟫_ℝ + (2 : ℝ) ^ (2 - p) * ‖y‖ ^ p < ‖x + y‖ ^ p :=
  Real.exists_norm_add_rpow_fails_of_two_lt hp

end InnerProductSpace

namespace MeasureTheory

/-- Non-vacuity witness on `Bool` into `EuclideanSpace ℝ (Fin 2)` attaining equality at
`p = 2`. -/
theorem exists_nontrivial_hilbert_vonBahrEsseen_bool :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (X : ℕ → Bool → EuclideanSpace ℝ (Fin 2)),
      Nontrivial Bool ∧ IsProbabilityMeasure μ ∧ IsMartingaleDifference X ℱ μ ∧ X ≠ 0 ∧
      (∀ T ≥ 1, ∀ p : ℝ, 1 < p → p ≤ 2 →
        ∫ ω, ‖martingaleSum X T ω‖ ^ p ∂μ = 1 ∧
        ∫ ω, ‖martingaleSum X T ω‖ ^ p ∂μ ≤
          (2 : ℝ) ^ (2 - p) * ∑ k ∈ Finset.range T, ∫ ω, ‖X k ω‖ ^ p ∂μ) ∧
      ∀ T ≥ 1,
        ∫ ω, ‖martingaleSum X T ω‖ ^ (2 : ℝ) ∂μ =
          (2 : ℝ) ^ ((2 : ℝ) - 2) * ∑ k ∈ Finset.range T, ∫ ω, ‖X k ω‖ ^ (2 : ℝ) ∂μ := by
  let : IsProbabilityMeasure coinMeas := coinProb
  let X : ℕ → Bool → EuclideanSpace ℝ (Fin 2) := fun k b ↦ match k with
    | 0 => sgn b • eVec 0
    | _ + 1 => 0
  have hmd : IsMartingaleDifference X coinFil coinMeas := isMartingaleDifference_iff.mpr
    ⟨fun _ ↦ (@Measurable.of_discrete Bool _ ⊤ _ _ _).stronglyMeasurable, fun _ ↦ .of_finite,
      (fun k ↦ match k with
        | 0 => by
          rw [show coinFil 0 = ⊥ from rfl, condExp_bot]
          exact ae_of_all _ fun _ ↦ by
            rw [integral_fintype .of_finite]
            simp [X, Measure.real_def, coinMeas, Measure.dirac_apply', ENNReal.toReal_inv, sgn]
        | m + 1 => by rw [show X (m + 1) = 0 by ext; rfl, condExp_zero])⟩
  have hn0 (b : Bool) : ‖sgn b • eVec 0‖ = 1 := by cases b <;> simp [sgn, norm_eVec]
  have hs : ∀ T ≥ 1, ∀ p : ℝ, ∫ ω, ‖martingaleSum X T ω‖ ^ p ∂coinMeas = 1 := fun T hT p ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
    simp_rw [martingaleSum_def, sum_range_succ']
    simp [X, hn0, probReal_univ, -Bool.univ_eq]
  exact ⟨coinMeas, coinFil, X, inferInstance, coinProb, hmd,
    (fun h0 ↦ by simpa [X, sgn, norm_eVec] using congrArg (fun f ↦ ‖f 0 true‖) h0),
    (fun T hT p hp₁ hp₂ ↦ ⟨hs T hT p, hmd.integral_norm_martingaleSum_rpow_le_hilbert hp₁ hp₂
      fun _ _ ↦ .of_finite⟩), fun T hT ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
    rw [hs _ hT 2, sum_range_succ']
    simp [X, hn0, probReal_univ, -Bool.univ_eq]⟩

/-- Sharpness witness on `Bool` into `EuclideanSpace ℝ (Fin 2)` for `IsMartingaleDifference`. -/
theorem exists_not_isMartingaleDifference_hilbert_vonBahrEsseen_fails_bool :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (X : ℕ → Bool → EuclideanSpace ℝ (Fin 2)),
      Nontrivial Bool ∧ IsProbabilityMeasure μ ∧ StronglyAdapted ℱ X ∧
      (∀ (k : ℕ) (p : ℝ), Integrable (fun ω ↦ ‖X k ω‖ ^ p) μ) ∧
      ¬ IsMartingaleDifference X ℱ μ ∧
      ∀ p : ℝ, 1 < p → p ≤ 2 →
        ∃ T : ℕ, (2 : ℝ) ^ (2 - p) * ∑ k ∈ Finset.range T, ∫ ω, ‖X k ω‖ ^ p ∂μ <
          ∫ ω, ‖martingaleSum X T ω‖ ^ p ∂μ :=
  let ⟨μ, ℱ, X, _, hprob, had, hint, hnot, hfail⟩ :=
    MeasureTheory.exists_not_isMartingaleDifference_hilbertVonBahrEsseen_fails
  ⟨μ, ℱ, X, inferInstance, hprob, had, hint, hnot, hfail⟩

/-- Non-vacuity and sharpness witness with orthogonal and collinear martingale-difference
steps. -/
theorem exists_orthogonal_collinear_hilbert_vonBahrEsseen_bool :
    ∃ (μ : Measure (Fin 2 → Bool))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Fin 2 → Bool)))
      (X_orth X_coll : ℕ → (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure μ ∧
      IsMartingaleDifference X_orth ℱ μ ∧ IsMartingaleDifference X_coll ℱ μ ∧
      (∀ ω, ⟪X_orth 0 ω, X_orth 1 ω⟫_ℝ = 0) ∧
      (∀ p : ℝ, 1 < p → p ≤ 2 →
        ∫ ω, ‖martingaleSum X_orth 2 ω‖ ^ p ∂μ = (2 : ℝ) ^ (p / 2) ∧
        ∫ ω, ‖martingaleSum X_coll 2 ω‖ ^ p ∂μ = (2 : ℝ) ^ (p - 1) ∧
        ∫ ω, ‖martingaleSum X_orth 2 ω‖ ^ p ∂μ ≤
          (2 : ℝ) ^ (2 - p) * ∑ k ∈ Finset.range 2, ∫ ω, ‖X_orth k ω‖ ^ p ∂μ ∧
        ∫ ω, ‖martingaleSum X_coll 2 ω‖ ^ p ∂μ ≤
          (2 : ℝ) ^ (2 - p) * ∑ k ∈ Finset.range 2, ∫ ω, ‖X_coll k ω‖ ^ p ∂μ) ∧
      (∫ ω, ‖martingaleSum X_orth 2 ω‖ ^ (2 : ℝ) ∂μ =
        (2 : ℝ) ^ ((2 : ℝ) - 2) * ∑ k ∈ Finset.range 2, ∫ ω, ‖X_orth k ω‖ ^ (2 : ℝ) ∂μ) ∧
      (∫ ω, ‖martingaleSum X_coll 2 ω‖ ^ (2 : ℝ) ∂μ =
        (2 : ℝ) ^ ((2 : ℝ) - 2) * ∑ k ∈ Finset.range 2, ∫ ω, ‖X_coll k ω‖ ^ (2 : ℝ) ∂μ) ∧
      ∀ p : ℝ, 2 < p →
        (2 : ℝ) ^ (2 - p) * ∑ k ∈ Finset.range 2, ∫ ω, ‖X_orth k ω‖ ^ p ∂μ <
          ∫ ω, ‖martingaleSum X_orth 2 ω‖ ^ p ∂μ ∧
        (2 : ℝ) ^ (2 - p) * ∑ k ∈ Finset.range 2, ∫ ω, ‖X_coll k ω‖ ^ p ∂μ <
          ∫ ω, ‖martingaleSum X_coll 2 ω‖ ^ p ∂μ := by
  let : IsProbabilityMeasure prodMeas := prodProb
  let X_orth := twoProc (eVec 0) (eVec 1); let X_coll := twoProc (eVec 0) (eVec 0)
  have hmo := twoMD (eVec 0) (eVec 1); have hmc := twoMD (eVec 0) (eVec 0)
  exact ⟨prodMeas, twoFil, X_orth, X_coll, prodProb, hmo, hmc,
    (fun _ ↦ by simp [X_orth, twoProc, real_inner_smul_left, real_inner_smul_right, inner_eVec]),
    ocSummary (fun p ↦ by simpa [martingaleSum_succ, X_orth, twoProc] using orthInt p)
      (fun p hp ↦ by simpa [martingaleSum_succ, X_coll, twoProc] using collInt hp)
      (fun p ↦ by simpa [sum_range_succ, X_orth, twoProc, Fin.sum_univ_two]
                    using sumStep eVec norm_eVec p)
      (fun p ↦ by simpa [sum_range_succ, X_coll, twoProc, Fin.sum_univ_two]
                    using sumStep (fun _ ↦ eVec 0) (fun _ ↦ norm_eVec 0) p)
      (fun _ h₁ h₂ ↦
        hmo.integral_norm_martingaleSum_rpow_le_hilbert h₁ h₂ fun _ _ ↦ .of_finite)
      (fun _ h₁ h₂ ↦
        hmc.integral_norm_martingaleSum_rpow_le_hilbert h₁ h₂ fun _ _ ↦ .of_finite)⟩

end MeasureTheory

namespace ProbabilityTheory

/- Non-vacuity and sharpness witness on `Fin 2 → Bool` for
`iIndepFun.integral_norm_sum_rpow_le_hilbert`. -/
private theorem exists_iIndepFun_hilbert_vonBahrEsseen_witness_and_counterexample :
    ∃ (μ : Measure (Fin 2 → Bool))
      (X_orth X_coll : Fin 2 → (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure μ ∧ iIndepFun X_orth μ ∧ iIndepFun X_coll μ ∧
      (∀ i, Measurable (X_orth i)) ∧ (∀ i, Measurable (X_coll i)) ∧
      (∀ i, ∫ ω, X_orth i ω ∂μ = 0) ∧ (∀ i, ∫ ω, X_coll i ω ∂μ = 0) ∧
      (∀ ω, ⟪X_orth 0 ω, X_orth 1 ω⟫_ℝ = 0) ∧
      (∀ p : ℝ, 1 < p → p ≤ 2 →
        ∫ ω, ‖∑ i : Fin 2, X_orth i ω‖ ^ p ∂μ = (2 : ℝ) ^ (p / 2) ∧
        ∫ ω, ‖∑ i : Fin 2, X_coll i ω‖ ^ p ∂μ = (2 : ℝ) ^ (p - 1) ∧
        ∫ ω, ‖∑ i : Fin 2, X_orth i ω‖ ^ p ∂μ ≤
          (2 : ℝ) ^ (2 - p) * ∑ i : Fin 2, ∫ ω, ‖X_orth i ω‖ ^ p ∂μ ∧
        ∫ ω, ‖∑ i : Fin 2, X_coll i ω‖ ^ p ∂μ ≤
          (2 : ℝ) ^ (2 - p) * ∑ i : Fin 2, ∫ ω, ‖X_coll i ω‖ ^ p ∂μ) ∧
      (∫ ω, ‖∑ i : Fin 2, X_orth i ω‖ ^ (2 : ℝ) ∂μ =
        (2 : ℝ) ^ ((2 : ℝ) - 2) * ∑ i : Fin 2, ∫ ω, ‖X_orth i ω‖ ^ (2 : ℝ) ∂μ) ∧
      (∫ ω, ‖∑ i : Fin 2, X_coll i ω‖ ^ (2 : ℝ) ∂μ =
        (2 : ℝ) ^ ((2 : ℝ) - 2) * ∑ i : Fin 2, ∫ ω, ‖X_coll i ω‖ ^ (2 : ℝ) ∂μ) ∧
      ∀ p : ℝ, 2 < p →
        (2 : ℝ) ^ (2 - p) * ∑ i : Fin 2, ∫ ω, ‖X_orth i ω‖ ^ p ∂μ <
          ∫ ω, ‖∑ i : Fin 2, X_orth i ω‖ ^ p ∂μ ∧
        (2 : ℝ) ^ (2 - p) * ∑ i : Fin 2, ∫ ω, ‖X_coll i ω‖ ^ p ∂μ <
          ∫ ω, ‖∑ i : Fin 2, X_coll i ω‖ ^ p ∂μ := by
  let : IsProbabilityMeasure coinMeas := coinProb; let : IsProbabilityMeasure prodMeas := prodProb
  let X_orth : Fin 2 → (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2) := fun i ω ↦ sgn (ω i) • eVec i
  let X_coll : Fin 2 → (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2) := fun i ω ↦ sgn (ω i) • eVec 0
  have hco := iIndepFun_pi (μ := fun _ : Fin 2 ↦ coinMeas) fun _ ↦ aemeasurable_id
  have hmean (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : ∫ ω, sgn (ω i) • v ∂prodMeas = 0 := by
    rw [intProd]; fin_cases i <;> simp [sgn]
  have hind_o := hco.comp (fun i b ↦ sgn b • eVec i) fun _ ↦ .of_discrete
  have hind_c := hco.comp (fun _ b ↦ sgn b • eVec 0) fun _ ↦ .of_discrete
  have hm (f : Fin 2 → (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2)) i (_ : i ∈ Finset.univ) :
      AEMeasurable (f i) prodMeas := Measurable.of_discrete.aemeasurable
  exact ⟨prodMeas, X_orth, X_coll, prodProb, hind_o, hind_c, (fun _ ↦ .of_discrete),
    (fun _ ↦ .of_discrete), (fun i ↦ hmean (eVec i) i), (fun i ↦ hmean (eVec 0) i),
    (fun _ ↦ by simp [X_orth, real_inner_smul_left, real_inner_smul_right, inner_eVec]),
    ocSummary (fun p ↦ by simpa [X_orth, Fin.sum_univ_two] using orthInt p)
      (fun p hp ↦ by simpa [X_coll, Fin.sum_univ_two] using collInt hp)
      (sumStep eVec norm_eVec) (sumStep (fun _ ↦ eVec 0) (fun _ ↦ norm_eVec 0))
      (fun _ h₁ h₂ ↦ hind_o.integral_norm_sum_rpow_le_hilbert h₁ h₂ (hm _)
        (fun _ _ ↦ .of_finite) fun i _ ↦ hmean _ i)
      (fun _ h₁ h₂ ↦ hind_c.integral_norm_sum_rpow_le_hilbert h₁ h₂ (hm _)
        (fun _ _ ↦ .of_finite) fun i _ ↦ hmean _ i)⟩

end ProbabilityTheory

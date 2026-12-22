/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.TimeSeries.QuadraticFormBilinear

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Quadratic-Form Laws of Large Numbers for Stationary Time Series (Yaskov 2018)

This module proves, under standard Lean axioms, the $L^1$ and in-probability laws of large numbers
for normalized centered quadratic forms
`n⁻¹ * (realQuadForm (A n) X₀ⁿ⁻¹ - ∫ ω', realQuadForm (A n) X₀ⁿ⁻¹ ω' ∂P)` associated with
bounded-operator-norm matrices `‖A n‖ ≤ 1` and zero-mean strictly stationary finite-variance
sequences whose first and second conditional moments given the remote past are constant a.s.,
establishing Corollary 1 of Yaskov (2018).

## Main results

- `ProbabilityTheory.tendsto_l1_quadraticForm_sub_expectation`: $L^1$ convergence to `0` of
  `(n : ℝ)⁻¹ * (realQuadForm (A n) X₀ⁿ⁻¹ - ∫ ω', realQuadForm (A n) X₀ⁿ⁻¹ ω' ∂P)` for every
  sequence `A n : Matrix (Fin n) (Fin n) ℝ` with `‖A n‖ ≤ 1`.
- `ProbabilityTheory.tendstoInMeasure_quadraticForm_sub_expectation`: convergence in
  `P`-probability to `0` of normalized centered quadratic forms (Yaskov 2018, Corollary 1).

## References

* P. Yaskov, *LLN for Quadratic Forms of Long Memory Time Series and Its Applications in Random
  Matrix Theory*, Journal of Theoretical Probability 31 (2018), doi:10.1007/s10959-017-0767-z.
* J. Davidson, *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University
  Press, 1994, doi:10.1093/0198774036.001.0001.
* Yifu Tang, Claudia Kirch, Jeong Eun Lee, Renate Meyer, *Posterior consistency for the spectral
  density of non-Gaussian stationary time series*, arXiv:2103.01357 (2021) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory
open scoped ENNReal Matrix NNReal ProbabilityTheory RealInnerProductSpace Topology
open scoped Matrix.Norms.L2Operator

namespace ProbabilityTheory

private noncomputable def truncAt (R : ℕ) (x : ℝ) : ℝ :=
  if |x| ≤ (R : ℝ) then x else 0

private lemma measurable_truncAt (R : ℕ) : Measurable (truncAt R) :=
  measurable_id.ite (measurableSet_le continuous_abs.measurable measurable_const) measurable_const

private lemma abs_truncAt_le (R : ℕ) (x : ℝ) : |truncAt R x| ≤ (R : ℝ) := by
  dsimp [truncAt]
  split_ifs with h <;> simp [h]

private lemma abs_truncAt_le_abs (R : ℕ) (x : ℝ) : |truncAt R x| ≤ |x| := by
  dsimp only [truncAt]
  split_ifs <;> simp

private lemma eLpNorm_two_eq_ofReal_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : Ω → ℝ} (hg : MemLp g 2 P) :
    eLpNorm g 2 P = ENNReal.ofReal (Real.sqrt (∫ ω, g ω ^ 2 ∂P)) := by
  have hsq : ∫ ω, ‖g ω‖ ^ 2 ∂P = ∫ ω, g ω ^ 2 ∂P :=
    integral_congr_ae (ae_of_all _ fun ω ↦ by simp [Real.norm_eq_abs, sq_abs])
  rw [← ENNReal.ofReal_toReal hg.eLpNorm_ne_top, ← Lp.norm_toLp g hg,
    ← Real.sqrt_sq (norm_nonneg _), hg.norm_toLp_sq, hsq]

private lemma toReal_eLpNorm_two_eq_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : Ω → ℝ} (hg : MemLp g 2 P) :
    (eLpNorm g 2 P).toReal = Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
  rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq hg, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

private lemma integral_mul_shift_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℤ → Ω → ℝ} (hX : IsTwoSidedStationary X P) (i j : ℤ) :
    ∫ ω', X i ω' * X j ω' ∂P = ∫ ω', X 0 ω' * X (j - i) ω' ∂P := by
  let π₁ : Ω → (ℤ → ℝ) := fun ω s ↦ X s ω
  let π₂ : Ω → (ℤ → ℝ) := fun ω s ↦ X (s + i) ω
  have hπ₁ : Measurable π₁ := hX.measurable_path
  have hπ₂ : Measurable π₂ := Measurable.of_eval fun s ↦ hX.1 (s + i)
  let Φ : (ℤ → ℝ) → ℝ := fun x ↦ x 0 * x (j - i)
  have hΦ_meas : Measurable Φ :=
    (measurable_pi_apply 0).mul (measurable_pi_apply (j - i))
  have hcomp₁ : (fun ω' ↦ X 0 ω' * X (j - i) ω') = fun ω' ↦ Φ (π₁ ω') := by
    funext ω'; simp [Φ, π₁]
  have hcomp₂ : (fun ω' ↦ X i ω' * X j ω') = fun ω' ↦ Φ (π₂ ω') := by
    funext ω'
    simp only [Φ, π₂, zero_add]
    rw [show j - i + i = j by omega]
  rw [hcomp₂, hcomp₁,
    ← integral_map hπ₂.aemeasurable hΦ_meas.aestronglyMeasurable,
    ← integral_map hπ₁.aemeasurable hΦ_meas.aestronglyMeasurable, hX.2 i]

private lemma tendsto_l2_truncAt_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X₀ : Ω → ℝ} (hX₀_meas : Measurable X₀) (hX₀_L2 : MemLp X₀ 2 P) :
    Tendsto (fun R : ℕ ↦ Real.sqrt (∫ ω, (X₀ ω - truncAt R (X₀ ω)) ^ 2 ∂P)) atTop (𝓝 0) := by
  have hint0 : Tendsto
      (fun R : ℕ ↦ ∫ ω, (X₀ ω - truncAt R (X₀ ω)) ^ 2 ∂P) atTop (𝓝 0) := by
    have hdom : Integrable (fun ω ↦ (2 : ℝ) * X₀ ω ^ 2) P := hX₀_L2.integrable_sq.const_mul 2
    have hbound : ∀ R : ℕ, ∀ ω : Ω, ‖(X₀ ω - truncAt R (X₀ ω)) ^ 2‖ ≤ 2 * X₀ ω ^ 2 := by
      intro R ω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      dsimp only [truncAt]
      split_ifs
      · simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        positivity
      · nlinarith [sq_nonneg (X₀ ω)]
    have hmeas : ∀ R : ℕ,
        AEStronglyMeasurable (fun ω ↦ (X₀ ω - truncAt R (X₀ ω)) ^ 2) P := fun R ↦
      ((hX₀_meas.sub ((measurable_truncAt R).comp hX₀_meas)).pow_const 2).aestronglyMeasurable
    have hpt : ∀ ω : Ω,
        Tendsto (fun R : ℕ ↦ (X₀ ω - truncAt R (X₀ ω)) ^ 2) atTop (𝓝 0) := by
      intro ω
      obtain ⟨N, hN⟩ := exists_nat_ge |X₀ ω|
      exact tendsto_atTop_of_eventually_const (i₀ := N) fun R hR ↦ by
        have hle : |X₀ ω| ≤ (R : ℝ) := hN.trans (Nat.cast_le.mpr hR)
        simp [truncAt, hle]
    simpa using tendsto_integral_of_dominated_convergence _ hmeas hdom
      (fun R ↦ ae_of_all _ (hbound R)) (ae_of_all _ hpt)
  have hcomp : Tendsto
      ((fun x : ℝ ↦ Real.sqrt x) ∘ fun R : ℕ ↦ ∫ ω, (X₀ ω - truncAt R (X₀ ω)) ^ 2 ∂P)
      atTop (𝓝 (Real.sqrt 0)) :=
    (Continuous.tendsto Real.continuous_sqrt 0).comp hint0
  rwa [Real.sqrt_zero] at hcomp

private lemma exists_pastSigmaInt_condExp_l2_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ}
    (hX : IsTwoSidedStationary X P) (hX_L2 : MemLp (X 0) 2 P)
    (hX_mean : P[X 0 | pastTailSigma X] =ᵐ[P] 0)
    (R : ℕ) {η : ℝ} (hη : 0 < η)
    (hR_err : Real.sqrt (∫ ω, (X 0 ω - truncAt R (X 0 ω)) ^ 2 ∂P) ≤ η) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧
      Real.sqrt (∫ ω, (P[fun ω' ↦ truncAt R (X 0 ω') | pastSigmaInt X (- (m₀ : ℤ))] ω) ^ 2 ∂P) ≤
        2 * η := by
  let Y₀ : Ω → ℝ := fun ω ↦ truncAt R (X 0 ω)
  have hY₀_meas : Measurable Y₀ := (measurable_truncAt R).comp (hX.1 0)
  have hY₀_memLp : MemLp Y₀ 2 P :=
    MemLp.of_bound hY₀_meas.aestronglyMeasurable R (ae_of_all _ fun ω ↦ abs_truncAt_le R (X 0 ω))
  have hU0_tail_eq : P[Y₀ | pastTailSigma X] =ᵐ[P] P[Y₀ - X 0 | pastTailSigma X] := by
    have hsub := condExp_sub (MemLp.integrable (by norm_num) hY₀_memLp)
      (MemLp.integrable (by norm_num) hX_L2) (pastTailSigma X)
    filter_upwards [hsub, hX_mean] with ω h1 h2
    simp only [Pi.sub_apply, Pi.zero_apply] at h1 h2 ⊢
    linarith
  have hU0_tail_l2 : ∫ ω, (P[Y₀ | pastTailSigma X] ω) ^ 2 ∂P ≤ η ^ 2 := by
    have hdiff_L2 : MemLp (fun ω ↦ Y₀ ω - X 0 ω) 2 P := hY₀_memLp.sub hX_L2
    have hcond_le := integral_sq_condExp_le_integral_sq (pastTailSigma_le mΩ X hX.1) hdiff_L2
    have heq : (∫ ω, (P[Y₀ | pastTailSigma X] ω) ^ 2 ∂P) =
        ∫ ω, (P[fun ω' ↦ Y₀ ω' - X 0 ω' | pastTailSigma X] ω) ^ 2 ∂P :=
      integral_congr_ae (hU0_tail_eq.mono fun ω h ↦ by dsimp only; rw [h]; rfl)
    rw [heq]
    calc ∫ ω, (P[fun ω' ↦ Y₀ ω' - X 0 ω' | pastTailSigma X] ω) ^ 2 ∂P
        ≤ ∫ ω, (Y₀ ω - X 0 ω) ^ 2 ∂P := hcond_le
      _ = ∫ ω, (X 0 ω - Y₀ ω) ^ 2 ∂P := integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
      _ ≤ η ^ 2 := by
          rw [← Real.sqrt_le_left (by positivity)]
          exact hR_err
  have hcond_conv : Tendsto (fun m : ℕ ↦
      ∫ ω, (P[Y₀ | pastSigmaInt X (- (m : ℤ))] ω - P[Y₀ | pastTailSigma X] ω) ^ 2 ∂P)
      atTop (𝓝 0) := by
    let G : ℕ → MeasurableSpace Ω := fun m ↦ pastSigmaInt X (- (m : ℤ))
    have hG_le : ∀ m, G m ≤ mΩ := fun m ↦ pastSigmaInt_le mΩ X hX.1 _
    have hG_anti : Antitone G := fun a b hab ↦ pastSigmaInt_mono X (by omega)
    have hG_inf : (⨅ k, G k) = pastTailSigma X := by
      refine le_antisymm (le_iInf fun j ↦ ?_) (le_iInf fun m ↦ pastTailSigma_le_pastSigmaInt X _)
      obtain ⟨m, hm⟩ := exists_nat_ge (-j)
      exact (iInf_le G m).trans (pastSigmaInt_mono X (by omega))
    simpa [G, hG_inf] using tendsto_integral_sq_condExp_iInf G hG_le hG_anti Y₀ hY₀_memLp
  obtain ⟨m₁, hm₁⟩ := Metric.tendsto_atTop.mp hcond_conv (η ^ 2) (by positivity)
  refine ⟨max 1 m₁, le_max_left _ _, ?_⟩
  set m := max 1 m₁
  have hm1 : ∫ ω, (P[Y₀ | pastSigmaInt X (- (m : ℤ))] ω - P[Y₀ | pastTailSigma X] ω) ^ 2 ∂P <
      η ^ 2 := by
    have hdist := hm₁ m (le_max_right _ _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hdist
  have hsqrt1 : Real.sqrt (∫ ω,
      (P[Y₀ | pastSigmaInt X (- (m : ℤ))] ω - P[Y₀ | pastTailSigma X] ω) ^ 2 ∂P) ≤ η :=
    (Real.sqrt_le_sqrt hm1.le).trans_eq (Real.sqrt_sq hη.le)
  have htri : Real.sqrt (∫ ω, (P[Y₀ | pastSigmaInt X (- (m : ℤ))] ω) ^ 2 ∂P) ≤
      Real.sqrt (∫ ω,
        (P[Y₀ | pastSigmaInt X (- (m : ℤ))] ω - P[Y₀ | pastTailSigma X] ω) ^ 2 ∂P) +
      Real.sqrt (∫ ω, (P[Y₀ | pastTailSigma X] ω) ^ 2 ∂P) := by
    have h1 : MemLp (fun ω ↦ P[Y₀ | pastSigmaInt X (- (m : ℤ))] ω -
        P[Y₀ | pastTailSigma X] ω) 2 P :=
      (hY₀_memLp.condExp one_le_two).sub (hY₀_memLp.condExp one_le_two)
    have h2 : MemLp (P[Y₀ | pastTailSigma X]) 2 P := hY₀_memLp.condExp one_le_two
    have h3 : MemLp (P[Y₀ | pastSigmaInt X (- (m : ℤ))]) 2 P := hY₀_memLp.condExp one_le_two
    have hLp := eLpNorm_add_le (μ := P)
      (f := fun ω ↦ P[Y₀ | pastSigmaInt X (- (m : ℤ))] ω - P[Y₀ | pastTailSigma X] ω)
      (g := P[Y₀ | pastTailSigma X]) one_le_two
    have h12 : ((fun ω ↦ P[Y₀ | pastSigmaInt X (- (m : ℤ))] ω - P[Y₀ | pastTailSigma X] ω) +
        P[Y₀ | pastTailSigma X]) = P[Y₀ | pastSigmaInt X (- (m : ℤ))] := by
      funext ω; simp
    rw [h12, eLpNorm_two_eq_ofReal_sqrt_integral_sq h1, eLpNorm_two_eq_ofReal_sqrt_integral_sq h2,
      eLpNorm_two_eq_ofReal_sqrt_integral_sq h3,
      ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)] at hLp
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hLp
  have hsqrt2 : Real.sqrt (∫ ω, (P[Y₀ | pastTailSigma X] ω) ^ 2 ∂P) ≤ η :=
    (Real.sqrt_le_sqrt hU0_tail_l2).trans_eq (Real.sqrt_sq hη.le)
  linarith

private lemma ae_clampedMartingaleDiff_eq {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ}
    (hX : IsTwoSidedStationary X P) {R : ℕ} (s : ℕ) (i : ℤ) :
    (fun ω ↦ min (2 * (R : ℝ)) (max (- (2 * (R : ℝ)))
      (P[fun ω' ↦ truncAt R (X i ω') | pastSigmaInt X (i - (s : ℤ))] ω -
        P[fun ω' ↦ truncAt R (X i ω') | pastSigmaInt X (i - (s : ℤ) - 1)] ω))) =ᵐ[P]
    fun ω ↦ P[fun ω' ↦ truncAt R (X i ω') | pastSigmaInt X (i - (s : ℤ))] ω -
      P[fun ω' ↦ truncAt R (X i ω') | pastSigmaInt X (i - (s : ℤ) - 1)] ω := by
  have hY_meas : AEStronglyMeasurable (fun ω' ↦ truncAt R (X i ω')) P :=
    ((measurable_truncAt R).comp (hX.1 i)).aestronglyMeasurable
  have hY_bd : ∀ ω', |truncAt R (X i ω')| ≤ (R : ℝ) := fun ω' ↦ abs_truncAt_le R (X i ω')
  have hb1 := ae_abs_condExp_le_const (P := P) (pastSigmaInt_le mΩ X hX.1 (i - (s : ℤ)))
    hY_meas hY_bd
  have hb2 := ae_abs_condExp_le_const (P := P) (pastSigmaInt_le mΩ X hX.1 (i - (s : ℤ) - 1))
    hY_meas hY_bd
  filter_upwards [hb1, hb2] with ω h1 h2
  exact min_max_eq_of_abs_le ((abs_sub _ _).trans (by linarith))

private lemma bandedQuadForm_l1_eventually_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ}
    (hX : IsTwoSidedStationary X P) (hX_L2 : MemLp (X 0) 2 P)
    (hX_cov : ∀ k : ℤ, P[fun ω ↦ X 0 ω * X k ω | pastTailSigma X] =ᵐ[P]
      fun _ ↦ ∫ ω, X 0 ω * X k ω ∂P)
    {Bmat : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} (hB_norm : ∀ n : ℕ, ‖Bmat n‖ ≤ 1)
    {q : ℕ} (hq_pos : 0 < q)
    (hB_off : ∀ n (i j : Fin n), q ≤ Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) → Bmat n i j = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * ∫ ω, |realQuadForm (Bmat n) (fun i : Fin n ↦ X (i.val : ℤ) ω) -
        ∫ ω', realQuadForm (Bmat n) (fun i : Fin n ↦ X (i.val : ℤ) ω') ∂P| ∂P ≤ δ := by
  let offsets : Finset ℤ := Finset.Icc (-(q : ℤ) + 1) ((q : ℤ) - 1)
  have hX_memLp : ∀ k : ℤ, MemLp (X k) 2 P := fun k ↦
    (identDistrib_of_isTwoSidedStationary hX k).symm.memLp_snd hX_L2
  have hpt_k : ∀ k ∈ offsets, ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * ∫ ω, |∑ i : Fin n, ∑ j : Fin n,
        (if (j.val : ℤ) - (i.val : ℤ) = k then Bmat n i j else 0) *
          (X (i.val : ℤ) ω * X (j.val : ℤ) ω - ∫ ω', X 0 ω' * X k ω' ∂P)| ∂P ≤
        δ / (offsets.card + 1 : ℕ) := by
    intro k _
    have hlln := tendsto_l1_diag_offset_lln hX hX_L2 hX_cov zero_le_one Bmat
      (fun n i j ↦ (abs_apply_le_l2OpNorm (Bmat n) i j).trans (hB_norm n)) k
    exact ((tendsto_order.1 hlln).2 _ (by positivity)).mono fun _ hn ↦ hn.le
  have hall_k : ∀ᶠ n : ℕ in atTop, ∀ k ∈ offsets,
      (n : ℝ)⁻¹ * ∫ ω, |∑ i : Fin n, ∑ j : Fin n,
        (if (j.val : ℤ) - (i.val : ℤ) = k then Bmat n i j else 0) *
          (X (i.val : ℤ) ω * X (j.val : ℤ) ω - ∫ ω', X 0 ω' * X k ω' ∂P)| ∂P ≤
        δ / (offsets.card + 1 : ℕ) :=
    (eventually_all_finset offsets).mpr hpt_k
  filter_upwards [hall_k] with n hnB
  have hdiag_int : ∀ (k : ℤ) (i j : Fin n),
      Integrable (fun ω ↦
        (if (j.val : ℤ) - (i.val : ℤ) = k then Bmat n i j else 0) *
          (X (i.val : ℤ) ω * X (j.val : ℤ) ω)) P := fun k i j ↦
    (((hX_memLp (i.val : ℤ)).integrable_mul (hX_memLp (j.val : ℤ))).const_mul
      (if (j.val : ℤ) - (i.val : ℤ) = k then Bmat n i j else 0))
  have hB_eq_sum : ∀ ω : Ω,
      realQuadForm (Bmat n) (fun i : Fin n ↦ X (i.val : ℤ) ω) =
        ∑ k ∈ offsets, ∑ i : Fin n, ∑ j : Fin n,
          (if (j.val : ℤ) - (i.val : ℤ) = k then Bmat n i j else 0) *
            (X (i.val : ℤ) ω * X (j.val : ℤ) ω) := by
    intro ω
    rw [realQuadForm_apply]
    have hswap : (∑ k ∈ offsets, ∑ i : Fin n, ∑ j : Fin n,
        (if (j.val : ℤ) - (i.val : ℤ) = k then Bmat n i j else 0) *
          (X (i.val : ℤ) ω * X (j.val : ℤ) ω)) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k ∈ offsets,
          (if (j.val : ℤ) - (i.val : ℤ) = k then Bmat n i j else 0) *
            (X (i.val : ℤ) ω * X (j.val : ℤ) ω) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : (j.val : ℤ) - (i.val : ℤ) ∈ offsets
    · rw [Finset.sum_eq_single ((j.val : ℤ) - (i.val : ℤ))
        (fun k _ hne ↦ by simp [Ne.symm hne]) (fun hmem ↦ absurd hij hmem)]
      simp [mul_assoc]
    · have hge : q ≤ Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) := by
        simp only [offsets, Finset.mem_Icc, not_and, not_le] at hij
        omega
      simp [hB_off n i j hge]
  have hdiff_rew : ∀ ω : Ω,
      realQuadForm (Bmat n) (fun i : Fin n ↦ X (i.val : ℤ) ω) -
        ∫ ω', realQuadForm (Bmat n) (fun i : Fin n ↦ X (i.val : ℤ) ω') ∂P =
      ∑ k ∈ offsets, ∑ i : Fin n, ∑ j : Fin n,
        (if (j.val : ℤ) - (i.val : ℤ) = k then Bmat n i j else 0) *
          (X (i.val : ℤ) ω * X (j.val : ℤ) ω - ∫ ω', X 0 ω' * X k ω' ∂P) := by
    intro ω
    simp_rw [hB_eq_sum]
    rw [integral_finsetSum offsets fun k _ ↦
      integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hdiag_int k i j,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hdiag_int k i j,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ hdiag_int k i j, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul]
    by_cases hjk : (j.val : ℤ) - (i.val : ℤ) = k
    · simp [hjk, integral_mul_shift_eq hX (i.val : ℤ) (j.val : ℤ), mul_sub]
    · simp [hjk]
  simp_rw [hdiff_rew]
  have hsum_abs_int : ∀ k ∈ offsets, Integrable (fun ω ↦
      |∑ i : Fin n, ∑ j : Fin n,
        (if (j.val : ℤ) - (i.val : ℤ) = k then Bmat n i j else 0) *
          (X (i.val : ℤ) ω * X (j.val : ℤ) ω - ∫ ω', X 0 ω' * X k ω' ∂P)|) P := fun k _ ↦
    (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        (((hX_memLp (i.val : ℤ)).integrable_mul (hX_memLp (j.val : ℤ))).sub
          (integrable_const _)).const_mul _).abs
  calc (n : ℝ)⁻¹ * ∫ ω, |∑ k ∈ offsets, ∑ i : Fin n, ∑ j : Fin n,
          (if (j.val : ℤ) - (i.val : ℤ) = k then Bmat n i j else 0) *
            (X (i.val : ℤ) ω * X (j.val : ℤ) ω - ∫ ω', X 0 ω' * X k ω' ∂P)| ∂P
      ≤ (n : ℝ)⁻¹ * ∫ ω, ∑ k ∈ offsets, |∑ i : Fin n, ∑ j : Fin n,
          (if (j.val : ℤ) - (i.val : ℤ) = k then Bmat n i j else 0) *
            (X (i.val : ℤ) ω * X (j.val : ℤ) ω - ∫ ω', X 0 ω' * X k ω' ∂P)| ∂P := by
        refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
          (ae_of_all _ fun _ ↦ abs_nonneg _)
          (integrable_finsetSum offsets hsum_abs_int)
          (ae_of_all _ fun ω ↦ Finset.abs_sum_le_sum_abs _ _)) (by positivity)
    _ = ∑ k ∈ offsets, (n : ℝ)⁻¹ * ∫ ω, |∑ i : Fin n, ∑ j : Fin n,
          (if (j.val : ℤ) - (i.val : ℤ) = k then Bmat n i j else 0) *
            (X (i.val : ℤ) ω * X (j.val : ℤ) ω - ∫ ω', X 0 ω' * X k ω' ∂P)| ∂P := by
        rw [integral_finsetSum offsets hsum_abs_int, Finset.mul_sum]
    _ ≤ ∑ _k ∈ offsets, (δ / (offsets.card + 1 : ℕ)) :=
        Finset.sum_le_sum fun k hk ↦ hnB k hk
    _ ≤ δ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc']
        refine (div_le_iff₀ (by positivity)).mpr ?_
        have hcard_le : (offsets.card : ℝ) ≤ ((offsets.card + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_succ offsets.card
        nlinarith [hδ]

private lemma strictSubDiag_martingaleDiff_l1_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {F : ℤ → MeasurableSpace Ω} (hF_le : ∀ k, F k ≤ mΩ) (hF_mono : Monotone F)
    {n m₀ : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : ‖M‖ ≤ 2)
    {d_fin : Fin m₀ → Fin n → Ω → ℝ} {C_md : ℝ} (hC_md : 0 ≤ C_md)
    (hd_sm : ∀ s : Fin m₀, ∀ i : Fin n, StronglyMeasurable[F ((i.val : ℤ) - s.val)] (d_fin s i))
    (hd_bd : ∀ s : Fin m₀, ∀ i ω, |d_fin s i ω| ≤ C_md)
    (hd_cond : ∀ s : Fin m₀, ∀ i : Fin n, P[d_fin s i | F ((i.val : ℤ) - s.val - 1)] =ᵐ[P] 0) :
    ∫ ω, |realQuadForm (M ⊙ strictSubDiagMask n (m₀ : ℤ))
        (fun i : Fin n ↦ ∑ s : Fin m₀, d_fin s i ω)| ∂P ≤
      (m₀ : ℝ) ^ 2 * Real.sqrt (n : ℝ) * C_md ^ 2 *
        ((Nat.log 2 (2 * n + 2 * m₀ + 1) + 1 : ℕ) : ℝ) * 2 := by
  have h1 := eLpNorm_realQuadForm_strictSubDiag_le hF_le hF_mono M hC_md hd_sm hd_bd hd_cond
  have h2 : (m₀ : ℝ) ^ 2 * Real.sqrt (n : ℝ) * C_md ^ 2 *
      ((Nat.log 2 (2 * n + 2 * m₀ + 1) + 1 : ℕ) : ℝ) * ‖M‖ ≤
      (m₀ : ℝ) ^ 2 * Real.sqrt (n : ℝ) * C_md ^ 2 *
        ((Nat.log 2 (2 * n + 2 * m₀ + 1) + 1 : ℕ) : ℝ) * 2 :=
    mul_le_mul_of_nonneg_left hM (by positivity)
  simpa [realQuadForm_apply] using h1.trans h2

/-- **Yaskov's (2018) $L^1$ Law of Large Numbers for Quadratic Forms.**
If `X : ℤ → Ω → ℝ` is strictly stationary with finite second moment, `E[X₀ | U_{-∞}] = 0` a.s.,
and `E[X₀ X_k | U_{-∞}] = E[X₀ X_k]` a.s. for all `k : ℤ`, then for every sequence of matrices
`A n : Matrix (Fin n) (Fin n) ℝ` with `‖A n‖ ≤ 1`,
`(n : ℝ)⁻¹ * E |realQuadForm (A n) X₀ⁿ⁻¹ - E[realQuadForm (A n) X₀ⁿ⁻¹]| → 0` as `n → ∞`. -/
theorem tendsto_l1_quadraticForm_sub_expectation {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℤ → Ω → ℝ} (hX : IsTwoSidedStationary X P)
    (hX_L2 : MemLp (X 0) 2 P)
    (hX_mean : P[X 0 | pastTailSigma X] =ᵐ[P] 0)
    (hX_cov : ∀ k : ℤ, P[fun ω ↦ X 0 ω * X k ω | pastTailSigma X] =ᵐ[P]
      fun _ ↦ ∫ ω, X 0 ω * X k ω ∂P)
    (A : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ) (hA : ∀ n : ℕ, ‖A n‖ ≤ 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∫ ω,
        |realQuadForm (A n) (fun i : Fin n ↦ X (i.val : ℤ) ω) -
          ∫ ω', realQuadForm (A n) (fun i : Fin n ↦ X (i.val : ℤ) ω') ∂P| ∂P)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ε₀ : ℝ := min ε 1
  have hε₀_pos : 0 < ε₀ := lt_min hε zero_lt_one
  have hε₀_le_ε : ε₀ ≤ ε := min_le_left _ _
  have hε₀_le_one : ε₀ ≤ 1 := min_le_right _ _
  let σ : ℝ := Real.sqrt (∫ ω, X 0 ω ^ 2 ∂P)
  have hσ_nonneg : 0 ≤ σ := Real.sqrt_nonneg _
  have hX_memLp : ∀ k : ℤ, MemLp (X k) 2 P := fun k ↦
    (identDistrib_of_isTwoSidedStationary hX k).symm.memLp_snd hX_L2
  have hX_sq_eq : ∀ k : ℤ, ∫ ω, X k ω ^ 2 ∂P = σ ^ 2 := fun k ↦ by
    have heq :=
      ((identDistrib_of_isTwoSidedStationary hX k).comp (measurable_id.pow_const 2)).integral_eq
    simp only [Function.comp_apply, id_eq] at heq
    rw [heq, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  -- Step 1: Truncate `X` symmetrically at `R ≥ 1` so the `L²` truncation error is ≤ ε₀/(128(σ+1)).
  obtain ⟨R, hR1, hR_err⟩ : ∃ R : ℕ, 1 ≤ R ∧
      Real.sqrt (∫ ω, (X 0 ω - truncAt R (X 0 ω)) ^ 2 ∂P) ≤ ε₀ / (128 * (σ + 1)) := by
    obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp (tendsto_l2_truncAt_sub (hX.1 0) hX_L2)
      (ε₀ / (128 * (σ + 1))) (by positivity)
    refine ⟨max 1 R₀, le_max_left _ _, ?_⟩
    have h1 := hR₀ (max 1 R₀) (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at h1
    exact h1.le
  let Y : ℤ → Ω → ℝ := fun k ω ↦ truncAt R (X k ω)
  have hY_bd : ∀ k ω, |Y k ω| ≤ (R : ℝ) := fun k ω ↦ abs_truncAt_le R (X k ω)
  have hY_meas : ∀ k : ℤ, Measurable (Y k) := fun k ↦ (measurable_truncAt R).comp (hX.1 k)
  have hY_memLp : ∀ k : ℤ, MemLp (Y k) 2 P := fun k ↦
    MemLp.of_bound (hY_meas k).aestronglyMeasurable R (ae_of_all _ (hY_bd k))
  have hY_sq_le : ∀ k : ℤ, ∫ ω, Y k ω ^ 2 ∂P ≤ σ ^ 2 := fun k ↦ by
    calc ∫ ω, Y k ω ^ 2 ∂P
        ≤ ∫ ω, X k ω ^ 2 ∂P :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
            (hX_memLp k).integrable_sq
            (ae_of_all _ fun ω ↦ sq_le_sq.mpr (abs_truncAt_le_abs R (X k ω)))
      _ = σ ^ 2 := hX_sq_eq k
  have hXY_sq_eq : ∀ k : ℤ, ∫ ω, (X k ω - Y k ω) ^ 2 ∂P = ∫ ω, (X 0 ω - Y 0 ω) ^ 2 ∂P :=
    fun k ↦ ((identDistrib_of_isTwoSidedStationary hX k).comp
      ((measurable_id.sub (measurable_truncAt R)).pow_const 2)).integral_eq
  let δ_XY : ℝ := Real.sqrt (∫ ω, (X 0 ω - Y 0 ω) ^ 2 ∂P)
  have hδ_XY_nonneg : 0 ≤ δ_XY := Real.sqrt_nonneg _
  have hδ_XY_le : δ_XY ≤ ε₀ / (128 * (σ + 1)) := hR_err
  -- Step 2: Choose `m₀ ≥ 1` via backward martingale convergence and decompose `Y`.
  obtain ⟨m₀, hm₀1, hm₀_l2_raw⟩ := exists_pastSigmaInt_condExp_l2_le hX hX_L2 hX_mean R
    (by positivity : 0 < ε₀ / (128 * (σ + 1))) hR_err
  have hm₀_l2 : Real.sqrt (∫ ω, (P[Y 0 | pastSigmaInt X (- (m₀ : ℤ))] ω) ^ 2 ∂P) ≤
      ε₀ / (64 * (σ + 1)) :=
    hm₀_l2_raw.trans_eq (by
      have hne1 : (128 + σ * 128 : ℝ) ≠ 0 := by linarith
      have hne2 : (64 + σ * 64 : ℝ) ≠ 0 := by linarith
      field_simp [hne1, hne2]; ring)
  let C_md : ℝ := 2 * (R : ℝ)
  have hC_md : 0 ≤ C_md := by positivity
  let U : ℤ → Ω → ℝ := fun k ω ↦ P[Y k | pastSigmaInt X (k - (m₀ : ℤ))] ω
  have hU_memLp : ∀ k : ℤ, MemLp (U k) 2 P := fun k ↦ (hY_memLp k).condExp one_le_two
  have hU_sq_le : ∀ k : ℤ, ∫ ω, U k ω ^ 2 ∂P ≤ (ε₀ / (64 * (σ + 1))) ^ 2 := fun k ↦ by
    have heq : ∫ ω, U k ω ^ 2 ∂P = ∫ ω, U 0 ω ^ 2 ∂P := by
      simpa [U] using integral_sq_condExp_shift_eq hX (measurable_truncAt R) (abs_truncAt_le R)
        k (m₀ : ℤ)
    rw [heq, ← Real.sqrt_le_left (by positivity)]
    simpa [U, zero_sub] using hm₀_l2
  let d_md : ℕ → ℤ → Ω → ℝ := fun s i ω ↦
    min C_md (max (-C_md)
      (P[Y i | pastSigmaInt X (i - (s : ℤ))] ω - P[Y i | pastSigmaInt X (i - (s : ℤ) - 1)] ω))
  have hd_sm : ∀ s : ℕ, ∀ i : ℤ, StronglyMeasurable[pastSigmaInt X (i - (s : ℤ))] (d_md s i) :=
    fun s i ↦ by
      have hm1 : pastSigmaInt X (i - (s : ℤ) - 1) ≤ pastSigmaInt X (i - (s : ℤ)) :=
        pastSigmaInt_mono X (by omega)
      have hsub : StronglyMeasurable[pastSigmaInt X (i - (s : ℤ))] (fun ω ↦
          P[Y i | pastSigmaInt X (i - (s : ℤ))] ω -
            P[Y i | pastSigmaInt X (i - (s : ℤ) - 1)] ω) :=
        stronglyMeasurable_condExp.sub (stronglyMeasurable_condExp.mono hm1)
      exact ((measurable_const (a := C_md)).min
        ((measurable_const (a := -C_md)).max hsub.measurable)).stronglyMeasurable
  have hd_bd : ∀ s : ℕ, ∀ i : ℤ, ∀ ω, |d_md s i ω| ≤ C_md :=
    fun s i ω ↦ abs_min_max_le hC_md _
  have hd_ae : ∀ s : ℕ, ∀ i : ℤ, d_md s i =ᵐ[P] fun ω ↦
      P[Y i | pastSigmaInt X (i - (s : ℤ))] ω -
        P[Y i | pastSigmaInt X (i - (s : ℤ) - 1)] ω :=
    fun s i ↦ ae_clampedMartingaleDiff_eq hX s i
  have hd_cond : ∀ s : ℕ, ∀ i : ℤ, P[d_md s i | pastSigmaInt X (i - (s : ℤ) - 1)] =ᵐ[P] 0 :=
    fun s i ↦ by
      have htower : P[P[Y i | pastSigmaInt X (i - (s : ℤ))] -
          P[Y i | pastSigmaInt X (i - (s : ℤ) - 1)] | pastSigmaInt X (i - (s : ℤ) - 1)] =ᵐ[P] 0 :=
        by
          have hsub := condExp_sub
            (integrable_condExp : Integrable P[Y i | pastSigmaInt X (i - (s : ℤ))] P)
            (integrable_condExp : Integrable P[Y i | pastSigmaInt X (i - (s : ℤ) - 1)] P)
            (pastSigmaInt X (i - (s : ℤ) - 1))
          have hle : pastSigmaInt X (i - (s : ℤ) - 1) ≤ pastSigmaInt X (i - (s : ℤ)) :=
            pastSigmaInt_mono X (by omega)
          have h1 := condExp_condExp_of_le (μ := P) hle (pastSigmaInt_le mΩ X hX.1 _) (f := Y i)
          have h2 := condExp_of_stronglyMeasurable (pastSigmaInt_le mΩ X hX.1 _)
            (stronglyMeasurable_condExp (m := pastSigmaInt X (i - (s : ℤ) - 1)) (f := Y i))
            (integrable_condExp : Integrable P[Y i | pastSigmaInt X (i - (s : ℤ) - 1)] P)
          filter_upwards [hsub, h1] with ω ha hb
          simp only [Pi.sub_apply, Pi.zero_apply] at ha hb ⊢
          rw [ha, hb, congr_fun h2 ω, sub_self]
      exact (condExp_congr_ae (hd_ae s i)).trans htower
  have hY_tele : ∀ i : ℤ, Y i =ᵐ[P] fun ω ↦ U i ω + ∑ s : Fin m₀, d_md s.val i ω := fun i ↦ by
    have hall : ∀ᵐ ω ∂P, ∀ s : Fin m₀,
        d_md s.val i ω = P[Y i | pastSigmaInt X (i - (s.val : ℤ))] ω -
          P[Y i | pastSigmaInt X (i - (s.val : ℤ) - 1)] ω :=
      ae_all_iff.mpr fun s ↦ hd_ae s.val i
    have hY_sm : StronglyMeasurable[pastSigmaInt X i] (Y i) :=
      ((measurable_truncAt R).comp (measurable_pastSigmaInt_of_le X le_rfl)).stronglyMeasurable
    have hself := condExp_of_stronglyMeasurable (pastSigmaInt_le mΩ X hX.1 i) hY_sm
      (MemLp.integrable (by norm_num) (hY_memLp i))
    filter_upwards [hall] with ω hω_s
    have hsum : ∑ s : Fin m₀, (P[Y i | pastSigmaInt X (i - (s.val : ℤ))] ω -
        P[Y i | pastSigmaInt X (i - (s.val : ℤ) - 1)] ω) =
        P[Y i | pastSigmaInt X i] ω - P[Y i | pastSigmaInt X (i - (m₀ : ℤ))] ω := by
      rw [Fin.sum_univ_eq_sum_range (fun s : ℕ ↦ P[Y i | pastSigmaInt X (i - (s : ℤ))] ω -
        P[Y i | pastSigmaInt X (i - (s : ℤ) - 1)] ω)]
      simpa [sub_sub] using
        Finset.sum_range_sub' (fun s : ℕ ↦ P[Y i | pastSigmaInt X (i - (s : ℤ))] ω) m₀
    rw [Finset.sum_congr rfl fun s _ ↦ hω_s s, hsum, congr_fun hself ω]
    simp [U]
  -- Step 3: Choose Fejér bandwidth `q ≥ m₀` and split `A n = Bmat n + Emat n`.
  let q : ℕ := max m₀ (Nat.ceil (128 * ((2 * (m₀ : ℝ) + 1) * (m₀ : ℝ) ^ 3 * C_md ^ 2) / ε₀) + 1)
  have hqm₀ : m₀ ≤ q := le_max_left _ _
  have hq_pos : 0 < q := lt_of_lt_of_le hm₀1 hqm₀
  have hq_bound : (2 * (m₀ : ℝ) + 1) * (m₀ : ℝ) * ((m₀ : ℝ) * C_md) ^ 2 / (q : ℝ) ≤ ε₀ / 128 := by
    have hq_real : 128 * ((2 * (m₀ : ℝ) + 1) * (m₀ : ℝ) ^ 3 * C_md ^ 2) / ε₀ ≤ (q : ℝ) := by
      have h1 : 128 * ((2 * (m₀ : ℝ) + 1) * (m₀ : ℝ) ^ 3 * C_md ^ 2) / ε₀ ≤
          (Nat.ceil (128 * ((2 * (m₀ : ℝ) + 1) * (m₀ : ℝ) ^ 3 * C_md ^ 2) / ε₀) : ℝ) :=
        Nat.le_ceil _
      have h2 : (Nat.ceil (128 * ((2 * (m₀ : ℝ) + 1) * (m₀ : ℝ) ^ 3 * C_md ^ 2) / ε₀) : ℝ) ≤
          (q : ℝ) :=
        Nat.cast_le.mpr (Nat.le_trans (Nat.le_succ _) (le_max_right m₀ _))
      linarith
    rw [show (2 * (m₀ : ℝ) + 1) * (m₀ : ℝ) * ((m₀ : ℝ) * C_md) ^ 2 =
        (2 * (m₀ : ℝ) + 1) * (m₀ : ℝ) ^ 3 * C_md ^ 2 by ring,
      div_le_iff₀ (Nat.cast_pos.mpr hq_pos)]
    rw [div_le_iff₀ hε₀_pos] at hq_real
    linarith
  let Bmat : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ := fun n ↦ A n ⊙ blockAvgMask q n
  let Emat : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ := fun n ↦ A n - Bmat n
  have hB_norm : ∀ n : ℕ, ‖Bmat n‖ ≤ 1 := fun n ↦
    (l2OpNorm_hadamard_blockAvgMask_le q n (A n)).trans (hA n)
  have hE_norm : ∀ n : ℕ, ‖Emat n‖ ≤ 2 := fun n ↦
    (norm_sub_le (A n) (Bmat n)).trans (by linarith [hA n, hB_norm n])
  have hB_ev := bandedQuadForm_l1_eventually_le hX hX_L2 hX_cov hB_norm hq_pos
    (fun n i j hge ↦ by
      simp only [Bmat, Matrix.hadamard_apply]
      rw [blockAvgMask_eq_zero_of_le hq_pos hge, mul_zero])
    (by positivity : 0 < ε₀ / 8)
  obtain ⟨N_B, hN_B⟩ := hB_ev.exists_forall_of_atTop
  have hlog_ev : ∀ᶠ n : ℕ in atTop,
      (m₀ : ℝ) ^ 2 * C_md ^ 2 * 2 *
        Real.sqrt (((Nat.log 2 (2 * n + 2 * m₀ + 1) + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ)) ≤ ε₀ / 64 := by
    have hsqrt := (Continuous.tendsto Real.continuous_sqrt 0).comp (tendsto_nat_log_sq_div_atTop m₀)
    have hmul : Tendsto (fun n : ℕ ↦
        (m₀ : ℝ) ^ 2 * C_md ^ 2 * 2 *
          Real.sqrt (((Nat.log 2 (2 * n + 2 * m₀ + 1) + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ)))
        atTop (𝓝 0) := by
      simpa [Function.comp_apply, Real.sqrt_zero, mul_zero] using hsqrt.const_mul
        ((m₀ : ℝ) ^ 2 * C_md ^ 2 * 2)
    exact ((tendsto_order.1 hmul).2 (ε₀ / 64) (by positivity)).mono fun _ hn ↦ hn.le
  obtain ⟨N_L, hN_L⟩ := hlog_ev.exists_forall_of_atTop
  -- Step 4: For `n ≥ max 1 (max N_B N_L)`, bound the `Bmat n` and `Emat n` contributions.
  refine ⟨max 1 (max N_B N_L), fun (n : ℕ) hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnB : N_B ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hnL : N_L ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hB_err := hN_B n hnB
  let V : Fin n → Ω → ℝ := fun i ω ↦ ∑ s : Fin m₀, d_md s.val (i.val : ℤ) ω
  have hV_bd_pw : ∀ i ω, |V i ω| ≤ (m₀ : ℝ) * C_md := fun i ω ↦ by
    calc |∑ s : Fin m₀, d_md s.val (i.val : ℤ) ω|
        ≤ ∑ _s : Fin m₀, C_md := (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun s _ ↦ hd_bd s.val (i.val : ℤ) ω)
      _ = (m₀ : ℝ) * C_md := by simp [Finset.sum_const]
  have hV_memLp : ∀ i : Fin n, MemLp (V i) 2 P := fun i ↦ by
    have hV_sm : StronglyMeasurable (V i) := by
      have hsum := Finset.stronglyMeasurable_sum Finset.univ fun (s : Fin m₀) _ ↦
        (hd_sm s.val (i.val : ℤ)).mono (pastSigmaInt_le mΩ X hX.1 _)
      convert hsum using 1
      ext ω
      simp [V]
    exact MemLp.of_bound hV_sm.aestronglyMeasurable (m₀ * C_md) (ae_of_all _ (hV_bd_pw i))
  have hV_sq_le : ∀ i : Fin n, ∫ ω, V i ω ^ 2 ∂P ≤ (2 * σ + 1) ^ 2 := fun i ↦ by
    have hae_sub : V i =ᵐ[P] fun ω ↦ Y (i.val : ℤ) ω - U (i.val : ℤ) ω := by
      filter_upwards [hY_tele (i.val : ℤ)] with ω hω
      simp only [V] at hω ⊢
      linarith
    have hL2 := eLpNorm_sub_le (μ := P) (f := Y (i.val : ℤ)) (g := U (i.val : ℤ)) one_le_two
    have hY_norm : (eLpNorm (Y (i.val : ℤ)) 2 P).toReal ≤ σ := by
      rw [toReal_eLpNorm_two_eq_sqrt_integral_sq (hY_memLp (i.val : ℤ))]
      exact (Real.sqrt_le_sqrt (hY_sq_le (i.val : ℤ))).trans_eq (Real.sqrt_sq hσ_nonneg)
    have hU_norm : (eLpNorm (U (i.val : ℤ)) 2 P).toReal ≤ ε₀ / (64 * (σ + 1)) := by
      rw [toReal_eLpNorm_two_eq_sqrt_integral_sq (hU_memLp (i.val : ℤ))]
      exact (Real.sqrt_le_sqrt (hU_sq_le (i.val : ℤ))).trans_eq (Real.sqrt_sq (by positivity))
    have hε₀_small : ε₀ / (64 * (σ + 1)) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith [hε₀_le_one, hσ_nonneg])
    have hr : (eLpNorm (V i) 2 P).toReal ≤
        (eLpNorm (Y (i.val : ℤ)) 2 P).toReal + (eLpNorm (U (i.val : ℤ)) 2 P).toReal := by
      rw [eLpNorm_congr_ae hae_sub, ← ENNReal.toReal_add (hY_memLp (i.val : ℤ)).eLpNorm_ne_top
        (hU_memLp (i.val : ℤ)).eLpNorm_ne_top]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨(hY_memLp (i.val : ℤ)).eLpNorm_ne_top, (hU_memLp (i.val : ℤ)).eLpNorm_ne_top⟩) hL2
    rw [toReal_eLpNorm_two_eq_sqrt_integral_sq (hV_memLp i)] at hr
    rw [← Real.sqrt_le_left (by positivity)]
    linarith [hr, hY_norm, hU_norm, hσ_nonneg, hε₀_small]
  have hE_XY_int : ∫ ω, |realQuadForm (Emat n) (fun i : Fin n ↦ X (i.val : ℤ) ω) -
      realQuadForm (Emat n) (fun i : Fin n ↦ Y (i.val : ℤ) ω)| ∂P ≤ (n : ℝ) * (ε₀ / 16) := by
    have h1 := l1_realQuadForm_sub_le (Emat n) (fun i : Fin n ↦ X (i.val : ℤ))
      (fun i : Fin n ↦ Y (i.val : ℤ)) σ σ δ_XY hσ_nonneg hσ_nonneg hδ_XY_nonneg
      (fun i ↦ hX_memLp _) (fun i ↦ hY_memLp _) (fun i ↦ (hX_sq_eq _).le)
      (fun i ↦ hY_sq_le _)
      (fun i ↦ by rw [hXY_sq_eq, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)])
    calc ∫ ω, |realQuadForm (Emat n) (fun i : Fin n ↦ X (i.val : ℤ) ω) -
          realQuadForm (Emat n) (fun i : Fin n ↦ Y (i.val : ℤ) ω)| ∂P
        ≤ (n : ℝ) * ‖Emat n‖ * δ_XY * (σ + σ) := h1
      _ ≤ (n : ℝ) * 2 * (ε₀ / (128 * (σ + 1))) * (2 * (σ + 1)) := by
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hE_norm n)
            (Nat.cast_nonneg n)) hδ_XY_le hδ_XY_nonneg (by positivity))
            (by linarith) (by positivity) (by positivity)
      _ = (n : ℝ) * (ε₀ / 32) := by
          have hne : σ + 1 ≠ 0 := by linarith
          field_simp [hne]; ring
      _ ≤ (n : ℝ) * (ε₀ / 16) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)
  have hE_YV_int : ∫ ω, |realQuadForm (Emat n) (fun i : Fin n ↦ Y (i.val : ℤ) ω) -
      realQuadForm (Emat n) (fun i : Fin n ↦ V i ω)| ∂P ≤ (n : ℝ) * (3 * ε₀ / 16) := by
    let D_YV : Fin n → Ω → ℝ := fun i ω ↦ Y (i.val : ℤ) ω - V i ω
    have hD_YV_eq : ∀ i : Fin n, D_YV i =ᵐ[P] U (i.val : ℤ) := fun i ↦ by
      filter_upwards [hY_tele (i.val : ℤ)] with ω hω
      simp only [D_YV, V] at hω ⊢
      linarith
    have hD_YV_sq : ∀ i : Fin n, ∫ ω, D_YV i ω ^ 2 ∂P ≤ (ε₀ / (64 * (σ + 1))) ^ 2 := fun i ↦ by
      rw [integral_congr_ae ((hD_YV_eq i).mono fun ω hω ↦ by rw [hω])]
      exact hU_sq_le _
    have h1 := l1_realQuadForm_sub_le (Emat n) (fun i : Fin n ↦ Y (i.val : ℤ)) V
      σ (2 * σ + 1) (ε₀ / (64 * (σ + 1))) hσ_nonneg (by positivity) (by positivity)
      (fun i ↦ hY_memLp _) hV_memLp (fun i ↦ hY_sq_le _) hV_sq_le hD_YV_sq
    calc ∫ ω, |realQuadForm (Emat n) (fun i : Fin n ↦ Y (i.val : ℤ) ω) -
          realQuadForm (Emat n) (fun i : Fin n ↦ V i ω)| ∂P
        ≤ (n : ℝ) * ‖Emat n‖ * (ε₀ / (64 * (σ + 1))) * (σ + (2 * σ + 1)) := h1
      _ ≤ (n : ℝ) * 2 * (ε₀ / (64 * (σ + 1))) * (3 * (σ + 1)) := by
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hE_norm n)
            (Nat.cast_nonneg n)) le_rfl (by positivity) (by positivity))
            (by linarith) (by positivity) (by positivity)
      _ = (n : ℝ) * (3 * ε₀ / 32) := by
          have hne : σ + 1 ≠ 0 := by linarith
          field_simp [hne]; ring
      _ ≤ (n : ℝ) * (3 * ε₀ / 16) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)
  let F_x : ℤ → MeasurableSpace Ω := pastSigmaInt X
  have hF_le : ∀ k, F_x k ≤ mΩ := fun k ↦ pastSigmaInt_le mΩ X hX.1 k
  have hF_mono : Monotone F_x := pastSigmaInt_mono X
  let d_fin : Fin m₀ → Fin n → Ω → ℝ := fun s i ω ↦ d_md s.val (i.val : ℤ) ω
  have hd_fin_sm : ∀ s : Fin m₀, ∀ i : Fin n,
      StronglyMeasurable[F_x ((i.val : ℤ) - s.val)] (d_fin s i) :=
    fun s i ↦ hd_sm s.val (i.val : ℤ)
  have hd_fin_bd : ∀ s : Fin m₀, ∀ i ω, |d_fin s i ω| ≤ C_md :=
    fun s i ω ↦ hd_bd s.val (i.val : ℤ) ω
  have hd_fin_cond : ∀ s : Fin m₀, ∀ i : Fin n,
      P[d_fin s i | F_x ((i.val : ℤ) - s.val - 1)] =ᵐ[P] 0 :=
    fun s i ↦ hd_cond s.val (i.val : ℤ)
  let B_band : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j : Fin n ↦
    if Int.natAbs ((j.val : ℤ) - (i.val : ℤ)) ≤ m₀ then Emat n i j else 0
  let L_sub : Matrix (Fin n) (Fin n) ℝ := Emat n ⊙ strictSubDiagMask n (m₀ : ℤ)
  let U_sup : Matrix (Fin n) (Fin n) ℝ := (Emat n)ᵀ ⊙ strictSubDiagMask n (m₀ : ℤ)
  have hE_decomp : Emat n = B_band + L_sub + U_supᵀ := by
    ext i j
    simp only [B_band, L_sub, U_sup, Matrix.add_apply, Matrix.transpose_apply,
      Matrix.hadamard_apply, Matrix.of_apply, strictSubDiagMask_apply]
    by_cases hij : Int.natAbs ((j.val : ℤ) - (i.val : ℤ)) ≤ m₀
    · have h1 : ¬ ((j.val : ℤ) + (m₀ : ℤ) < (i.val : ℤ)) := by omega
      have h2 : ¬ ((i.val : ℤ) + (m₀ : ℤ) < (j.val : ℤ)) := by omega
      simp [hij, h1, h2]
    · rcases le_or_gt (i.val : ℤ) (j.val : ℤ) with hle | hlt
      · have h1 : ¬ ((j.val : ℤ) + (m₀ : ℤ) < (i.val : ℤ)) := by omega
        have h2 : (i.val : ℤ) + (m₀ : ℤ) < (j.val : ℤ) := by omega
        simp [hij, h1, h2]
      · have h1 : (j.val : ℤ) + (m₀ : ℤ) < (i.val : ℤ) := by omega
        have h2 : ¬ ((i.val : ℤ) + (m₀ : ℤ) < (j.val : ℤ)) := by omega
        simp [hij, h1, h2]
  have hB_band_int : ∫ ω, |realQuadForm B_band (fun i ↦ V i ω)| ∂P ≤ (n : ℝ) * (ε₀ / 128) := by
    have hpw : ∀ ω : Ω, |realQuadForm B_band (fun i ↦ V i ω)| ≤ (n : ℝ) * (ε₀ / 128) := fun ω ↦ by
      calc |realQuadForm B_band (fun i ↦ V i ω)|
          ≤ (n : ℝ) * (2 * (m₀ : ℝ) + 1) * ((m₀ : ℝ) / q) * ((m₀ : ℝ) * C_md) ^ 2 :=
            nearDiag_Emat_realQuadForm_abs_le hq_pos hqm₀ (A n) (hA n)
              (by positivity : 0 ≤ (m₀ : ℝ) * C_md) (fun i ↦ hV_bd_pw i ω)
        _ = (n : ℝ) * ((2 * (m₀ : ℝ) + 1) * (m₀ : ℝ) * ((m₀ : ℝ) * C_md) ^ 2 / (q : ℝ)) := by ring
        _ ≤ (n : ℝ) * (ε₀ / 128) := mul_le_mul_of_nonneg_left hq_bound (Nat.cast_nonneg n)
    calc ∫ ω, |realQuadForm B_band (fun i ↦ V i ω)| ∂P
        ≤ ∫ _ω, ((n : ℝ) * (ε₀ / 128)) ∂P :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
            (ae_of_all _ hpw)
      _ = (n : ℝ) * (ε₀ / 128) := by simp
  have hsqrt_div : (m₀ : ℝ) ^ 2 * Real.sqrt (n : ℝ) * C_md ^ 2 *
      ((Nat.log 2 (2 * n + 2 * m₀ + 1) + 1 : ℕ) : ℝ) * 2 ≤ (n : ℝ) * (ε₀ / 64) := by
    have hsq_eq : Real.sqrt (n : ℝ) * ((Nat.log 2 (2 * n + 2 * m₀ + 1) + 1 : ℕ) : ℝ) =
        (n : ℝ) * Real.sqrt (((Nat.log 2 (2 * n + 2 * m₀ + 1) + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ)) := by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _), div_eq_mul_inv,
        ← mul_assoc]
      have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      field_simp [hsqrt_ne]
      exact Real.sq_sqrt (Nat.cast_nonneg n)
    calc (m₀ : ℝ) ^ 2 * Real.sqrt (n : ℝ) * C_md ^ 2 *
          ((Nat.log 2 (2 * n + 2 * m₀ + 1) + 1 : ℕ) : ℝ) * 2
        = (n : ℝ) * ((m₀ : ℝ) ^ 2 * C_md ^ 2 * 2 *
            Real.sqrt (((Nat.log 2 (2 * n + 2 * m₀ + 1) + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ))) := by
          rw [show (m₀ : ℝ) ^ 2 * Real.sqrt (n : ℝ) * C_md ^ 2 *
              ((Nat.log 2 (2 * n + 2 * m₀ + 1) + 1 : ℕ) : ℝ) * 2 =
            (m₀ : ℝ) ^ 2 * C_md ^ 2 * 2 *
              (Real.sqrt (n : ℝ) * ((Nat.log 2 (2 * n + 2 * m₀ + 1) + 1 : ℕ) : ℝ)) by ring, hsq_eq]
          ring
      _ ≤ (n : ℝ) * (ε₀ / 64) := mul_le_mul_of_nonneg_left (hN_L n hnL) (Nat.cast_nonneg n)
  have hL_sub_int : ∫ ω, |realQuadForm L_sub (fun i ↦ V i ω)| ∂P ≤ (n : ℝ) * (ε₀ / 64) :=
    (strictSubDiag_martingaleDiff_l1_le hF_le hF_mono (Emat n) (hE_norm n) hC_md hd_fin_sm
      hd_fin_bd hd_fin_cond).trans hsqrt_div
  have hU_sup_int : ∫ ω, |realQuadForm U_supᵀ (fun i ↦ V i ω)| ∂P ≤ (n : ℝ) * (ε₀ / 64) := by
    have hsym : ∀ ω : Ω,
        realQuadForm U_supᵀ (fun i ↦ V i ω) = realQuadForm U_sup (fun i ↦ V i ω) := fun ω ↦ by
      simp only [realQuadForm_apply, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hsym]
    have hnorm_tr : ‖(Emat n)ᵀ‖ ≤ 2 := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (norm_star (Emat n)).trans_le (hE_norm n)
    exact (strictSubDiag_martingaleDiff_l1_le hF_le hF_mono (Emat n)ᵀ hnorm_tr hC_md hd_fin_sm
      hd_fin_bd hd_fin_cond).trans hsqrt_div
  have hEV_int : ∫ ω, |realQuadForm (Emat n) (fun i ↦ V i ω)| ∂P ≤ (n : ℝ) * (5 * ε₀ / 128) := by
    have hsplit_q : ∀ ω : Ω, realQuadForm (Emat n) (fun i ↦ V i ω) =
        realQuadForm B_band (fun i ↦ V i ω) + realQuadForm L_sub (fun i ↦ V i ω) +
          realQuadForm U_supᵀ (fun i ↦ V i ω) := fun ω ↦ by
      rw [hE_decomp]
      simp only [realQuadForm_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
    simp_rw [hsplit_q]
    have hi1 : Integrable (fun ω ↦ |realQuadForm B_band (fun i ↦ V i ω)|) P :=
      (integrable_realQuadForm_of_memLp B_band hV_memLp).abs
    have hi2 : Integrable (fun ω ↦ |realQuadForm L_sub (fun i ↦ V i ω)|) P :=
      (integrable_realQuadForm_of_memLp L_sub hV_memLp).abs
    have hi3 : Integrable (fun ω ↦ |realQuadForm U_supᵀ (fun i ↦ V i ω)|) P :=
      (integrable_realQuadForm_of_memLp U_supᵀ hV_memLp).abs
    calc ∫ ω, |realQuadForm B_band (fun i ↦ V i ω) + realQuadForm L_sub (fun i ↦ V i ω) +
          realQuadForm U_supᵀ (fun i ↦ V i ω)| ∂P
        ≤ ∫ ω, (|realQuadForm B_band (fun i ↦ V i ω)| + |realQuadForm L_sub (fun i ↦ V i ω)| +
            |realQuadForm U_supᵀ (fun i ↦ V i ω)|) ∂P :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) ((hi1.add hi2).add hi3)
            (ae_of_all _ fun ω ↦ (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl))
      _ = (∫ ω, |realQuadForm B_band (fun i ↦ V i ω)| ∂P) +
            (∫ ω, |realQuadForm L_sub (fun i ↦ V i ω)| ∂P) +
            (∫ ω, |realQuadForm U_supᵀ (fun i ↦ V i ω)| ∂P) :=
          (integral_add (hi1.add hi2) hi3).trans (congrArg (· + _) (integral_add hi1 hi2))
      _ ≤ (n : ℝ) * (ε₀ / 128) + (n : ℝ) * (ε₀ / 64) + (n : ℝ) * (ε₀ / 64) :=
          add_le_add (add_le_add hB_band_int hL_sub_int) hU_sup_int
      _ = (n : ℝ) * (5 * ε₀ / 128) := by ring
  have hEX_int : ∫ ω, |realQuadForm (Emat n) (fun i : Fin n ↦ X (i.val : ℤ) ω)| ∂P ≤
      (n : ℝ) * (37 * ε₀ / 128) := by
    have hi1 : Integrable (fun ω ↦ |realQuadForm (Emat n) (fun i : Fin n ↦ X (i.val : ℤ) ω) -
        realQuadForm (Emat n) (fun i : Fin n ↦ Y (i.val : ℤ) ω)|) P :=
      ((integrable_realQuadForm_of_memLp (Emat n) fun i ↦ hX_memLp _).sub
        (integrable_realQuadForm_of_memLp (Emat n) fun i ↦ hY_memLp _)).abs
    have hi2 : Integrable (fun ω ↦ |realQuadForm (Emat n) (fun i : Fin n ↦ Y (i.val : ℤ) ω) -
        realQuadForm (Emat n) (fun i : Fin n ↦ V i ω)|) P :=
      ((integrable_realQuadForm_of_memLp (Emat n) fun i ↦ hY_memLp _).sub
        (integrable_realQuadForm_of_memLp (Emat n) hV_memLp)).abs
    have hi3 : Integrable (fun ω ↦ |realQuadForm (Emat n) (fun i : Fin n ↦ V i ω)|) P :=
      (integrable_realQuadForm_of_memLp (Emat n) hV_memLp).abs
    calc ∫ ω, |realQuadForm (Emat n) (fun i : Fin n ↦ X (i.val : ℤ) ω)| ∂P
        ≤ ∫ ω, (|realQuadForm (Emat n) (fun i : Fin n ↦ X (i.val : ℤ) ω) -
            realQuadForm (Emat n) (fun i : Fin n ↦ Y (i.val : ℤ) ω)| +
          |realQuadForm (Emat n) (fun i : Fin n ↦ Y (i.val : ℤ) ω) -
            realQuadForm (Emat n) (fun i : Fin n ↦ V i ω)| +
          |realQuadForm (Emat n) (fun i : Fin n ↦ V i ω)|) ∂P := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
            ((hi1.add hi2).add hi3) (ae_of_all _ fun ω ↦ ?_)
          dsimp only
          have htri : |realQuadForm (Emat n) (fun i : Fin n ↦ X (i.val : ℤ) ω)| =
              |(realQuadForm (Emat n) (fun i : Fin n ↦ X (i.val : ℤ) ω) -
                realQuadForm (Emat n) (fun i : Fin n ↦ Y (i.val : ℤ) ω)) +
               (realQuadForm (Emat n) (fun i : Fin n ↦ Y (i.val : ℤ) ω) -
                realQuadForm (Emat n) (fun i : Fin n ↦ V i ω)) +
               realQuadForm (Emat n) (fun i : Fin n ↦ V i ω)| := by congr 1; ring
          rw [htri]
          exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = (∫ ω, |realQuadForm (Emat n) (fun i : Fin n ↦ X (i.val : ℤ) ω) -
            realQuadForm (Emat n) (fun i : Fin n ↦ Y (i.val : ℤ) ω)| ∂P) +
          (∫ ω, |realQuadForm (Emat n) (fun i : Fin n ↦ Y (i.val : ℤ) ω) -
            realQuadForm (Emat n) (fun i : Fin n ↦ V i ω)| ∂P) +
          (∫ ω, |realQuadForm (Emat n) (fun i : Fin n ↦ V i ω)| ∂P) :=
          (integral_add (hi1.add hi2) hi3).trans (congrArg (· + _) (integral_add hi1 hi2))
      _ ≤ (n : ℝ) * (ε₀ / 16) + (n : ℝ) * (3 * ε₀ / 16) + (n : ℝ) * (5 * ε₀ / 128) :=
          add_le_add (add_le_add hE_XY_int hE_YV_int) hEV_int
      _ = (n : ℝ) * (37 * ε₀ / 128) := by ring
  have hE_err : (n : ℝ)⁻¹ * ∫ ω, |realQuadForm (Emat n) (fun i : Fin n ↦ X (i.val : ℤ) ω) -
      ∫ ω', realQuadForm (Emat n) (fun i : Fin n ↦ X (i.val : ℤ) ω') ∂P| ∂P ≤ 37 * ε₀ / 64 := by
    have hZ_int : Integrable (fun ω ↦ realQuadForm (Emat n) (fun i : Fin n ↦ X (i.val : ℤ) ω)) P :=
      integrable_realQuadForm_of_memLp (Emat n) fun i ↦ hX_memLp _
    have h1 : ∫ ω, |realQuadForm (Emat n) (fun i : Fin n ↦ X (i.val : ℤ) ω) -
        ∫ ω', realQuadForm (Emat n) (fun i : Fin n ↦ X (i.val : ℤ) ω') ∂P| ∂P ≤
        (∫ ω, |realQuadForm (Emat n) (fun i : Fin n ↦ X (i.val : ℤ) ω)| ∂P) +
          |∫ ω', realQuadForm (Emat n) (fun i : Fin n ↦ X (i.val : ℤ) ω') ∂P| :=
      calc ∫ ω, |realQuadForm (Emat n) (fun i : Fin n ↦ X (i.val : ℤ) ω) -
              ∫ ω', realQuadForm (Emat n) (fun i : Fin n ↦ X (i.val : ℤ) ω') ∂P| ∂P
          ≤ ∫ ω, (|realQuadForm (Emat n) (fun i : Fin n ↦ X (i.val : ℤ) ω)| +
              |∫ ω', realQuadForm (Emat n) (fun i : Fin n ↦ X (i.val : ℤ) ω') ∂P|) ∂P :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
              (hZ_int.abs.add (integrable_const _)) (ae_of_all _ fun ω ↦ abs_sub _ _)
        _ = (∫ ω, |realQuadForm (Emat n) (fun i : Fin n ↦ X (i.val : ℤ) ω)| ∂P) +
              |∫ ω', realQuadForm (Emat n) (fun i : Fin n ↦ X (i.val : ℤ) ω') ∂P| := by
            rw [integral_add hZ_int.abs (integrable_const _)]; simp
    have h2 : |∫ ω', realQuadForm (Emat n) (fun i : Fin n ↦ X (i.val : ℤ) ω') ∂P| ≤
        ∫ ω, |realQuadForm (Emat n) (fun i : Fin n ↦ X (i.val : ℤ) ω)| ∂P := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun ω ↦ realQuadForm (Emat n) (fun i : Fin n ↦ X (i.val : ℤ) ω))
    calc (n : ℝ)⁻¹ * ∫ ω, |realQuadForm (Emat n) (fun i : Fin n ↦ X (i.val : ℤ) ω) -
            ∫ ω', realQuadForm (Emat n) (fun i : Fin n ↦ X (i.val : ℤ) ω') ∂P| ∂P
        ≤ (n : ℝ)⁻¹ * (2 * ((n : ℝ) * (37 * ε₀ / 128))) :=
          mul_le_mul_of_nonneg_left (by linarith [h1, h2, hEX_int]) (by positivity)
      _ = 37 * ε₀ / 64 := by field_simp [hn_pos.ne']; ring
  -- Step 5: Combine the `Bmat n` and `Emat n` bounds by linearity of `realQuadForm`.
  have hA_eq : ∀ ω : Ω,
      realQuadForm (A n) (fun i : Fin n ↦ X (i.val : ℤ) ω) -
        ∫ ω', realQuadForm (A n) (fun i : Fin n ↦ X (i.val : ℤ) ω') ∂P =
      (realQuadForm (Bmat n) (fun i : Fin n ↦ X (i.val : ℤ) ω) -
        ∫ ω', realQuadForm (Bmat n) (fun i : Fin n ↦ X (i.val : ℤ) ω') ∂P) +
      (realQuadForm (Emat n) (fun i : Fin n ↦ X (i.val : ℤ) ω) -
        ∫ ω', realQuadForm (Emat n) (fun i : Fin n ↦ X (i.val : ℤ) ω') ∂P) := by
    intro ω
    have hq_add : ∀ ω' : Ω,
        realQuadForm (A n) (fun i : Fin n ↦ X (i.val : ℤ) ω') =
          realQuadForm (Bmat n) (fun i : Fin n ↦ X (i.val : ℤ) ω') +
            realQuadForm (Emat n) (fun i : Fin n ↦ X (i.val : ℤ) ω') := by
      intro ω'
      rw [show A n = Bmat n + Emat n by simp [Emat]]
      simp only [realQuadForm_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
    simp_rw [hq_add]
    rw [integral_add
      (integrable_realQuadForm_of_memLp (Bmat n) fun i ↦ hX_memLp _)
      (integrable_realQuadForm_of_memLp (Emat n) fun i ↦ hX_memLp _)]
    ring
  have hA_le : (n : ℝ)⁻¹ * ∫ ω,
      |realQuadForm (A n) (fun i : Fin n ↦ X (i.val : ℤ) ω) -
        ∫ ω', realQuadForm (A n) (fun i : Fin n ↦ X (i.val : ℤ) ω') ∂P| ∂P ≤
      ε₀ / 8 + 37 * ε₀ / 64 := by
    simp_rw [hA_eq]
    have hiB : Integrable (fun ω ↦ |realQuadForm (Bmat n) (fun i : Fin n ↦ X (i.val : ℤ) ω) -
        ∫ ω', realQuadForm (Bmat n) (fun i : Fin n ↦ X (i.val : ℤ) ω') ∂P|) P :=
      ((integrable_realQuadForm_of_memLp (Bmat n) fun i ↦ hX_memLp _).sub
        (integrable_const _)).abs
    have hiE : Integrable (fun ω ↦ |realQuadForm (Emat n) (fun i : Fin n ↦ X (i.val : ℤ) ω) -
        ∫ ω', realQuadForm (Emat n) (fun i : Fin n ↦ X (i.val : ℤ) ω') ∂P|) P :=
      ((integrable_realQuadForm_of_memLp (Emat n) fun i ↦ hX_memLp _).sub
        (integrable_const _)).abs
    calc (n : ℝ)⁻¹ * ∫ ω,
          |(realQuadForm (Bmat n) (fun i : Fin n ↦ X (i.val : ℤ) ω) -
            ∫ ω', realQuadForm (Bmat n) (fun i : Fin n ↦ X (i.val : ℤ) ω') ∂P) +
           (realQuadForm (Emat n) (fun i : Fin n ↦ X (i.val : ℤ) ω) -
            ∫ ω', realQuadForm (Emat n) (fun i : Fin n ↦ X (i.val : ℤ) ω') ∂P)| ∂P
        ≤ (n : ℝ)⁻¹ * ∫ ω,
            (|realQuadForm (Bmat n) (fun i : Fin n ↦ X (i.val : ℤ) ω) -
              ∫ ω', realQuadForm (Bmat n) (fun i : Fin n ↦ X (i.val : ℤ) ω') ∂P| +
             |realQuadForm (Emat n) (fun i : Fin n ↦ X (i.val : ℤ) ω) -
              ∫ ω', realQuadForm (Emat n) (fun i : Fin n ↦ X (i.val : ℤ) ω') ∂P|) ∂P :=
          mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
            (ae_of_all _ fun _ ↦ abs_nonneg _) (hiB.add hiE)
            (ae_of_all _ fun ω ↦ abs_add_le _ _)) (by positivity)
      _ = ((n : ℝ)⁻¹ * ∫ ω, |realQuadForm (Bmat n) (fun i : Fin n ↦ X (i.val : ℤ) ω) -
            ∫ ω', realQuadForm (Bmat n) (fun i : Fin n ↦ X (i.val : ℤ) ω') ∂P| ∂P) +
          ((n : ℝ)⁻¹ * ∫ ω, |realQuadForm (Emat n) (fun i : Fin n ↦ X (i.val : ℤ) ω) -
            ∫ ω', realQuadForm (Emat n) (fun i : Fin n ↦ X (i.val : ℤ) ω') ∂P| ∂P) := by
          rw [integral_add hiB hiE, mul_add]
      _ ≤ ε₀ / 8 + 37 * ε₀ / 64 := add_le_add hB_err hE_err
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
    (integral_nonneg fun _ ↦ abs_nonneg _))]
  linarith [hA_le, hε₀_pos, hε₀_le_ε]

/-- **Yaskov's (2018) In-Probability Law of Large Numbers for Quadratic Forms.**
Under the hypotheses of `tendsto_l1_quadraticForm_sub_expectation`, the normalized centered
quadratic forms converge to `0` in `P`-probability as `n → ∞`. -/
theorem tendstoInMeasure_quadraticForm_sub_expectation {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℤ → Ω → ℝ} (hX : IsTwoSidedStationary X P)
    (hX_L2 : MemLp (X 0) 2 P)
    (hX_mean : P[X 0 | pastTailSigma X] =ᵐ[P] 0)
    (hX_cov : ∀ k : ℤ, P[fun ω ↦ X 0 ω * X k ω | pastTailSigma X] =ᵐ[P]
      fun _ ↦ ∫ ω, X 0 ω * X k ω ∂P)
    (A : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ) (hA : ∀ n : ℕ, ‖A n‖ ≤ 1) :
    TendstoInMeasure P
      (fun (n : ℕ) (ω : Ω) ↦ (n : ℝ)⁻¹ * (realQuadForm (A n) (fun i : Fin n ↦ X (i.val : ℤ) ω) -
        ∫ ω', realQuadForm (A n) (fun i : Fin n ↦ X (i.val : ℤ) ω') ∂P))
      atTop (0 : Ω → ℝ) := by
  let Z : ℕ → Ω → ℝ := fun n ω ↦ (n : ℝ)⁻¹ *
    (realQuadForm (A n) (fun i : Fin n ↦ X (i.val : ℤ) ω) -
      ∫ ω', realQuadForm (A n) (fun i : Fin n ↦ X (i.val : ℤ) ω') ∂P)
  have hX_memLp : ∀ k : ℤ, MemLp (X k) 2 P := fun k ↦
    (identDistrib_of_isTwoSidedStationary hX k).symm.memLp_snd hX_L2
  have hZ_int : ∀ n : ℕ, Integrable (Z n) P := fun n ↦
    ((integrable_realQuadForm_of_memLp (A n) fun i ↦ hX_memLp _).sub
      (integrable_const _)).const_mul (n : ℝ)⁻¹
  have hl1 : Tendsto (fun n : ℕ ↦ ∫ ω, ‖Z n ω‖ ∂P) atTop (𝓝 0) := by
    have hbase := tendsto_l1_quadraticForm_sub_expectation hX hX_L2 hX_mean hX_cov A hA
    refine hbase.congr fun n ↦ ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [Z, Real.norm_eq_abs, abs_mul, abs_inv, Nat.abs_cast]
  have heLp : Tendsto (fun n : ℕ ↦ eLpNorm (Z n - 0) 1 P) atTop (𝓝 0) := by
    have hofReal : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (∫ ω, ‖Z n ω‖ ∂P)) atTop (𝓝 0) := by
      simpa [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hl1
    refine hofReal.congr fun n ↦ ?_
    rw [sub_zero, eLpNorm_one_eq_lintegral_eNorm (hZ_int n).aestronglyMeasurable,
      ofReal_integral_norm_eq_lintegral_eNorm (hZ_int n)]
  exact tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero heLp

end ProbabilityTheory

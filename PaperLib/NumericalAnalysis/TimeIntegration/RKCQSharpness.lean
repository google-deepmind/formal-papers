module

public import PaperLib.NumericalAnalysis.TimeIntegration.RKCQConvergence

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Sharpness Counterexamples for RKCQ Convergence Hypotheses

Proves unmarked standard-Lean-axioms sharpness counterexamples showing that key hypotheses of
`NumericalAnalysis.banjaiLubichMelenk_rkcq_convergence` cannot be omitted:

* `NumericalAnalysis.not_rkcq_convergence_without_initial_vanishing`: dropping vanishing initial
  derivatives `f^{(j)}(0) = 0` fails even for Backward Euler (`p = 1, q = 1, R(∞) = 0`),
  `K(s) = s`, and constant `f ≡ 1`.
* `NumericalAnalysis.not_rkcq_convergence_without_strict_infinity_stability`: dropping strict
  stability at infinity `|R(∞)| < 1` fails even for an `A`-stable, order-`1`, stage-order-`1`
  tableau with `|R(iy)| < 1` on `y ≠ 0` and `R(∞) = 1`.

## References

* Khaled Hariz, Sina Ober-Blöbaum, Fernando Jimenez, *On Runge-Kutta convolution quadrature
  based fractional variational integrators*, arXiv:2510.11082 (2025) (source licensed under CC
  BY 4.0).
-/

open Complex MeasureTheory Metric Set Filter Topology
open scoped Real Matrix.Norms.Operator

public section

namespace NumericalAnalysis

/-- **Sharpness of Initial-Value Vanishing (Standard Lean Axioms)**:
Dropping `∀ j < r, iteratedDerivWithin j f [0, T_end] 0 = 0` from
`banjaiLubichMelenk_rkcq_convergence` invalidates the conclusion: for 1-stage Backward Euler
(`p = 1`, `q = 1`, `R(∞) = 0`), `K(s) = s`, `μ = 1`, `σ₀ = 1 < σ = 2`, `R = 1 / 2`, `r = 4`,
`m = 3`, `T_end = 1`, and constant `f ≡ 1`, all remaining hypotheses hold while
`continuousOpConv id 2 3 (fun _ ↦ 1) h = 0` and `(𝒦_h (fun _ ↦ 1))_0^0 = h⁻¹`. -/
theorem not_rkcq_convergence_without_initial_vanishing :
    let T := backwardEulerTableau
    let U : TopologicalSpace.Opens ℂ :=
      ⟨{w : ℂ | (1 : ℝ) < w.re}, isOpen_lt continuous_const Complex.continuous_re⟩
    1 ≤ (1 : ℕ) ∧ 1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 1 ∧ T.IsOrder 1 ∧ T.HasStageOrder 1 ∧
      IsUnit T.matrix.det ∧ T.IsAStable ∧ ‖T.stabilityAtInfinity‖ < 1 ∧
      (∀ y : ℝ, y ≠ 0 → ‖T.stabilityFunction (Complex.I * y)‖ < 1) ∧
      (∀ j : Fin 1, T.nodes j ∈ Set.Icc (0 : ℝ) 1) ∧
      (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧
      DifferentiableOn ℂ (id : ℂ → ℂ) (U : Set ℂ) ∧
      (∀ w : ℂ, (1 : ℝ) < w.re → (id (star w) : ℂ) = star (id w)) ∧
      (0 : ℝ) ≤ 1 ∧ (∀ w : ℂ, (1 : ℝ) < w.re → ‖(id w : ℂ)‖ ≤ 1 * ‖w‖ ^ (1 : ℝ)) ∧
      max ((1 : ℝ) + 1 + 1) (max (1 : ℝ) ((1 : ℝ) + 1)) < (4 : ℝ) ∧
      (1 : ℝ) + 2 ≤ (3 : ℝ) ∧ 3 ≤ 4 ∧
      ¬ (∃ hbar : ℝ, 0 < hbar ∧ ∃ C : ℝ, 0 < C ∧
        ∀ {f : ℝ → ℝ}, ContDiffOn ℝ (4 + 1) f (Set.Icc 0 1) →
          ∀ h ∈ Set.Ioc 0 hbar, ∀ k : ℕ, ((k : ℝ) + 1) * h < 1 →
            |continuousOpConv id 2 3 f (((k : ℝ) + 1) * h) -
                rkcqStepEndpoint T id U differentiableOn_id (1 / 2) h f k| ≤
              C * h ^ min (1 : ℝ) ((1 : ℝ) + 1 - 1) *
                (|iteratedDerivWithin 4 f (Set.Icc 0 1) 0| +
                  ∫ τ in (0 : ℝ)..(((k : ℝ) + 1) * h),
                    |iteratedDerivWithin (4 + 1) f (Set.Icc 0 1) τ|)) := by
  intro T U
  have hord : T.IsOrder 1 :=
    (ButcherTableau.isOrder_one_iff_isOrderOne T).mpr backwardEulerTableau_isOrderOne
  have hstage : T.HasStageOrder 1 := ButcherTableau.hasStageOrder_iff.mpr fun i k hk1 hk2 ↦ by
    fin_cases i; have : k = 1 := by omega
    subst this; simp [T]
  have hA : IsUnit T.matrix.det := by rw [isUnit_iff_ne_zero, Matrix.det_unique]; simp [T]
  have hast : T.IsAStable := backwardEulerTableau_isAStable
  have hinv_T : T.matrix⁻¹ = !![(1 : ℝ)] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j
    rw [Matrix.mul_apply, Fin.sum_univ_one]; simp [T]
  have hinf_eq : T.stabilityAtInfinity = 0 := by
    rw [ButcherTableau.stabilityAtInfinity_def, hinv_T]; simp [T, dotProduct, Matrix.mulVec]
  have hinf : ‖T.stabilityAtInfinity‖ < 1 := by rw [hinf_eq]; simp
  have himag : ∀ y : ℝ, y ≠ 0 → ‖T.stabilityFunction (Complex.I * y)‖ < 1 := by
    intro y hy
    have hne : Complex.I * (y : ℂ) ≠ 1 := fun h0 ↦ by
      have hr := congrArg Complex.re h0; simp at hr
    rw [backwardEulerTableau_stabilityFunction hne, norm_inv]
    refine inv_lt_one_of_one_lt₀ ?_
    rw [← sq_lt_sq₀ zero_le_one (norm_nonneg _), one_pow, Complex.sq_norm, Complex.normSq_apply]
    have hre : (1 - Complex.I * (y : ℂ)).re = 1 := by simp
    have him' : (1 - Complex.I * (y : ℂ)).im = -y := by simp
    rw [hre, him']; nlinarith [mul_self_pos.mpr hy]
  refine ⟨le_rfl, le_rfl, le_rfl, hord, hstage, hA, hast, hinf, himag, fun _ ↦ by simp [T],
    one_pos, one_lt_two, by norm_num, by norm_num, one_pos, differentiableOn_id, fun _ _ ↦ rfl,
    zero_le_one, fun _ _ ↦ by simp, by norm_num, by norm_num, by omega, ?_⟩
  rintro ⟨hbar, hbar_pos, C, _, hconv⟩
  let h : ℝ := min hbar (1 / 8)
  have hh_pos : 0 < h := lt_min hbar_pos (by norm_num)
  have hh_le : h ≤ 1 / 8 := min_le_right _ _
  have hb := hconv (f := fun _ : ℝ ↦ (1 : ℝ)) contDiffOn_const h ⟨hh_pos, min_le_left _ _⟩ 0
    (by simp; linarith)
  have ht_eq : (((0 : ℕ) : ℝ) + 1) * h = h := by simp
  have hsa : T.matrix 0 = T.weights := by ext j; fin_cases j; simp [T]
  rw [rkcqStepEndpoint_eq_rkcqDiscreteConv_of_stifflyAccurate hA hsa] at hb
  have hid4 : iteratedDerivWithin 4 (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 1) 0 = 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) contDiffAt_const
      (left_mem_Icc.mpr zero_le_one), iteratedDeriv_const]; simp
  have hid5 :
      ∫ τ in (0 : ℝ)..h, |iteratedDerivWithin (4 + 1) (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 1) τ| = 0 := by
    have hcongr : EqOn
        (fun τ : ℝ ↦ |iteratedDerivWithin (4 + 1) (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 1) τ|)
        (fun _ ↦ (0 : ℝ)) (uIoc 0 h) := fun τ hτ ↦ by
      rw [uIoc_of_le hh_pos.le] at hτ
      dsimp only
      have h0 : iteratedDerivWithin (4 + 1) (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 1) τ = 0 := by
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
          (contDiffAt_const : ContDiffAt ℝ (4 + 1) (fun _ : ℝ ↦ (1 : ℝ)) τ)
          ⟨hτ.1.le, hτ.2.trans (by linarith)⟩, iteratedDeriv_const]
        simp
      rw [h0, abs_zero]
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ hcongr), intervalIntegral.integral_zero]
  have hcont_op : continuousOpConv id 2 3 (fun _ ↦ 1) h = 0 := by
    have hker : ∀ u : ℝ, 0 < u →
        bromwichHalfPlaneReal 2 (fun s : ℂ ↦ id s / s ^ 3) u = u := by
      intro u hu
      have hc : bromwichHalfPlaneReal 2 (fun s : ℂ ↦ id s / s ^ 3) u =
          bromwichHalfPlaneReal 2 (fun s : ℂ ↦ s ^ (-(2 : ℝ) : ℂ)) u := by
        simp only [bromwichHalfPlaneReal_def]; congr 1
        refine bromwichHalfPlane_congr u fun y ↦ ?_
        set z : ℂ := ((2 : ℝ) : ℂ) + (y : ℂ) * Complex.I
        have hz_ne : z ≠ 0 := fun h0 ↦ by
          have : (0 : ℝ) < z.re := by simp [z]
          simp [h0] at this
        change z / z ^ 3 = z ^ (-(2 : ℝ) : ℂ)
        rw [div_eq_mul_inv, show z ^ 3 = z ^ 2 * z by ring, mul_inv_rev, ← mul_assoc,
          mul_inv_cancel₀ hz_ne, one_mul, ← Complex.cpow_natCast z 2,
          show ((2 : ℕ) : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.cpow_neg z (2 : ℝ)]
      have hG2 : Real.Gamma (2 : ℝ) = 1 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
          mul_one]
      rw [hc, bromwichHalfPlaneReal_cpow_neg one_pos one_lt_two le_rfl hu, hG2, div_one,
        show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    have hev : (fun y : ℝ ↦ ∫ τ in (0 : ℝ)..y,
          bromwichHalfPlaneReal 2 (fun s : ℂ ↦ id s / s ^ 3) (y - τ) * 1) =ᶠ[𝓝 h]
        fun y : ℝ ↦ y ^ 2 / 2 := by
      filter_upwards [Ioo_mem_nhds hh_pos (by linarith : h < 1)] with y hy
      have hne : ∀ᵐ τ ∂volume, τ ≠ y := ae_iff.mpr (by simp)
      have hint_eq : ∀ᵐ τ ∂volume, τ ∈ uIoc 0 y →
          bromwichHalfPlaneReal 2 (fun s : ℂ ↦ id s / s ^ 3) (y - τ) * 1 = y - τ := by
        filter_upwards [hne] with τ hτ_ne hτ
        rw [uIoc_of_le hy.1.le] at hτ
        rw [mul_one, hker (y - τ) (sub_pos.mpr (hτ.2.lt_of_ne hτ_ne))]
      rw [intervalIntegral.integral_congr_ae hint_eq]
      have hd : ∀ τ ∈ uIcc (0 : ℝ) y, HasDerivAt (fun t : ℝ ↦ -(y - t) ^ 2 / 2) (y - τ) τ :=
        fun τ _ ↦ by
          simpa using ((((hasDerivAt_id' τ).const_sub y).pow 2).neg.div_const 2).congr_deriv
            (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.sub continuous_id).intervalIntegrable 0 y)]
      ring
    have hd1 : deriv (fun y : ℝ ↦ y ^ 2 / 2) = id := funext fun y ↦ by
      simp
    rw [continuousOpConv_def, hev.iteratedDeriv_eq 3, iteratedDeriv_succ', hd1,
      iteratedDeriv_succ', (by ext y; simp : deriv (id : ℝ → ℝ) = fun _ ↦ 1), iteratedDeriv_const]
    simp
  have hspec : ∀ z ∈ Metric.ball (0 : ℂ) (3 / 4),
      spectrum ℂ ((h⁻¹ : ℂ) • T.rkcqSymbol z) ⊆ (U : Set ℂ) := by
    intro z hz
    have hz_lt : ‖z‖ < 3 / 4 := by simpa using hz
    have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr fun h0 ↦ by rw [← h0] at hz_lt; norm_num at hz_lt
    have hsym : T.rkcqSymbol z = !![1 - z] := by
      rw [ButcherTableau.rkcqSymbol_def]
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i; fin_cases j
      simp [T, ButcherTableau.rkcqPencil_def, ButcherTableau.complexMatrix_apply,
        Matrix.mul_apply, Matrix.vecMulVec_apply, ButcherTableau.complexWeights_apply]
      field_simp [hz1]; ring
    rw [hsym]
    intro w hw
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det] at hw
    have hdet0 : (algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ) w - (h⁻¹ : ℂ) • !![1 - z]).det = 0 :=
      not_not.mp (mt isUnit_iff_ne_zero.mpr hw)
    rw [Algebra.algebraMap_eq_smul_one, Matrix.det_unique] at hdet0
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Matrix.of_apply, Matrix.cons_val_fin_one] at hdet0
    have hw_eq : w = ((h⁻¹ : ℝ) : ℂ) * (1 - z) := by
      have hsub := sub_eq_zero.mp hdet0
      push_cast; exact hsub
    change (1 : ℝ) < w.re
    rw [hw_eq]
    have hz_re : z.re < 3 / 4 := lt_of_le_of_lt (Complex.re_le_norm z) hz_lt
    have hh_inv : (8 : ℝ) ≤ h⁻¹ := by
      rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 8) hh_pos]
      simpa only [one_div] using hh_le
    rw [Complex.re_ofReal_mul, Complex.sub_re, Complex.one_re]
    nlinarith
  have hw0 : rkcqWeightReal T id U differentiableOn_id (1 / 2) h 0 = (h⁻¹ : ℝ) • T.matrix⁻¹ := by
    simpa using rkcqWeightReal_id hA hinf differentiableOn_id (by norm_num) (by norm_num)
      (by norm_num) hspec 0
  have hdisc : rkcqDiscreteConv T id U differentiableOn_id (1 / 2) h (fun _ ↦ 1) 0 0 = h⁻¹ := by
    rw [rkcqDiscreteConv_def, Finset.range_one, Finset.sum_singleton, Fin.sum_univ_one]
    rw [hw0, hinv_T]
    simp
  rw [ht_eq, hid4, hid5, abs_zero, add_zero, mul_zero, hcont_op, hdisc, zero_sub, abs_neg,
    abs_of_pos (inv_pos.mpr hh_pos)] at hb
  linarith [inv_pos.mpr hh_pos]

private noncomputable def tInfTableau : ButcherTableau 2 where
  nodes := ![0, 1]
  matrix := !![1 / 2, -1 / 2; 1 / 2, 1 / 2]
  weights := ![0, 1]

private lemma tInfTableau_rkcqSymbol {z : ℂ} (hz : z ≠ 1) :
    tInfTableau.rkcqSymbol z = !![(1 + z) / (1 - z), (1 - 3 * z) / (1 - z); -1, 1] := by
  have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  rw [ButcherTableau.rkcqSymbol_def]
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ButcherTableau.rkcqPencil_def, tInfTableau, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.vecMulVec_apply, ButcherTableau.complexWeights_apply] <;>
    field_simp [hz1] <;> ring

private lemma tInfTableau_spectrum_subset {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 100)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (1 / 2)) :
    spectrum ℂ ((h⁻¹ : ℂ) • tInfTableau.rkcqSymbol z) ⊆ {w : ℂ | (1 : ℝ) < w.re} := by
  have hz_lt : ‖z‖ < 1 / 2 := by simpa using hz
  have hz_ne1 : z ≠ 1 := fun h0 ↦ by rw [h0] at hz_lt; norm_num at hz_lt
  have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr hz_ne1.symm
  have hh_c : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh0.ne'
  intro w hw
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det] at hw
  have hdet0 : (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) w -
      (h⁻¹ : ℂ) • tInfTableau.rkcqSymbol z).det = 0 := not_not.mp (mt isUnit_iff_ne_zero.mpr hw)
  rw [Algebra.algebraMap_eq_smul_one, tInfTableau_rkcqSymbol hz_ne1, Matrix.det_fin_two] at hdet0
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
    Fin.isValue, zero_ne_one, one_ne_zero,
    smul_eq_mul, mul_one, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hdet0
  let μ : ℂ := (h : ℂ) * w
  have hquad : μ ^ 2 + 2 = (2 / (1 - z)) * μ := by
    dsimp only [μ]
    have hmul : (h : ℂ) ^ 2 * (1 - z) *
        ((w - (h : ℂ)⁻¹ * ((1 + z) / (1 - z))) * (w - (h : ℂ)⁻¹) -
          (w * 0 - (h : ℂ)⁻¹ * ((1 - 3 * z) / (1 - z))) *
            (w * 0 - (h : ℂ)⁻¹ * -1)) = 0 := by
      rw [hdet0, mul_zero]
    field_simp [hz1, hh_c] at hmul ⊢
    linear_combination hmul
  have h1z_lo : 1 / 2 < ‖1 - z‖ := by
    have htri : ‖(1 : ℂ)‖ ≤ ‖1 - z‖ + ‖z‖ := by
      simpa only [sub_add_cancel] using norm_add_le (1 - z) z
    have hnorm1 : ‖(1 : ℂ)‖ = 1 := norm_one
    linarith
  have h1z_hi : ‖1 - z‖ < 3 / 2 := by
    calc ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
      _ < 1 + 1 / 2 := by rw [norm_one]; linarith
      _ = 3 / 2 := by norm_num
  have hμ_gt : 1 / 3 < ‖μ‖ := by
    by_contra hle
    push Not at hle
    have htr : (2 : ℝ) ≤ ‖μ ^ 2 + 2‖ + ‖μ‖ ^ 2 := by
      calc (2 : ℝ) = ‖(2 : ℂ)‖ := by norm_num
        _ = ‖(μ ^ 2 + 2) - μ ^ 2‖ := by ring_nf
        _ ≤ ‖μ ^ 2 + 2‖ + ‖μ ^ 2‖ := norm_sub_le _ _
        _ = ‖μ ^ 2 + 2‖ + ‖μ‖ ^ 2 := by rw [norm_pow]
    have h2l : (17 / 9 : ℝ) ≤ ‖μ ^ 2 + 2‖ := by nlinarith [norm_nonneg μ]
    have h2r : ‖(2 / (1 - z)) * μ‖ ≤ 4 / 3 := by
      rw [norm_mul, norm_div, norm_ofNat]
      have hdiv : 2 / ‖1 - z‖ ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
      exact mul_le_mul hdiv (by simpa only [one_div] using hle) (norm_nonneg _) (by positivity)
    rw [hquad] at h2l
    linarith
  have hμ_ne : μ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hinv_eq : μ + 2 * μ⁻¹ = ((2 : ℝ) : ℂ) * (1 - z)⁻¹ := by
    rw [← mul_right_inj' hμ_ne]
    calc μ * (μ + 2 * μ⁻¹) = μ ^ 2 + 2 := by field_simp [hμ_ne]
      _ = μ * (((2 : ℝ) : ℂ) * (1 - z)⁻¹) := by rw [hquad, div_eq_mul_inv]; norm_num; ring
  have hre_eq := congrArg Complex.re hinv_eq
  rw [Complex.add_re, show (2 : ℂ) * μ⁻¹ = ((2 : ℝ) : ℂ) * μ⁻¹ from rfl,
    Complex.re_ofReal_mul (2 : ℝ) μ⁻¹, Complex.re_ofReal_mul (2 : ℝ) (1 - z)⁻¹,
    Complex.inv_re, Complex.inv_re] at hre_eq
  simp only [Complex.normSq_eq_norm_sq] at hre_eq
  have h1z_re : 1 / 2 < (1 - z).re := by
    have : z.re ≤ ‖z‖ := Complex.re_le_norm z
    simp only [Complex.sub_re, Complex.one_re]; linarith
  have hdiv_gt : 4 / 9 < 2 * (1 - z).re / ‖1 - z‖ ^ 2 := by
    have hnsq : ‖1 - z‖ ^ 2 < 9 / 4 := by nlinarith [norm_nonneg (1 - z)]
    rw [lt_div_iff₀ (sq_pos_of_pos (by linarith))]
    nlinarith
  have hfac_lt : 1 + 2 / ‖μ‖ ^ 2 < 19 := by
    have hmsq : 1 / 9 < ‖μ‖ ^ 2 := by nlinarith
    have h2div : 2 / ‖μ‖ ^ 2 < 18 := by rw [div_lt_iff₀ (by linarith)]; linarith
    linarith
  have hre_prod : μ.re * (1 + 2 / ‖μ‖ ^ 2) = 2 * (1 - z).re / ‖1 - z‖ ^ 2 := by
    calc μ.re * (1 + 2 / ‖μ‖ ^ 2) = μ.re + 2 * (μ.re / ‖μ‖ ^ 2) := by ring
      _ = 2 * ((1 - z).re / ‖1 - z‖ ^ 2) := hre_eq
      _ = 2 * (1 - z).re / ‖1 - z‖ ^ 2 := by ring
  have hμ_re : 1 / 50 < μ.re := by nlinarith [show 0 < 1 + 2 / ‖μ‖ ^ 2 by positivity]
  change (1 : ℝ) < w.re
  have hw_eq : w = ((h⁻¹ : ℝ) : ℂ) * μ := by
    dsimp only [μ]; push_cast; field_simp [hh_c]
  rw [hw_eq, Complex.re_ofReal_mul]
  have hh_inv : (100 : ℝ) ≤ h⁻¹ :=
    (le_inv_comm₀ hh0 (by norm_num : (0 : ℝ) < 100)).mp (by simpa only [one_div] using hh1)
  nlinarith

private lemma iteratedDeriv_one_sub_inv_loc :
    ∀ k : ℕ, iteratedDeriv k (fun z : ℂ ↦ (1 - z)⁻¹) 0 = (k.factorial : ℂ)
  | 0 => by simp
  | m + 1 => by
    have h1z : ContinuousAt (fun z : ℂ ↦ 1 - z) (0 : ℂ) := by fun_prop
    have hne0 : (fun z : ℂ ↦ 1 - z) 0 ≠ 0 := by norm_num
    have h_id : (fun z : ℂ ↦ (1 - z) * (1 - z)⁻¹) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℂ) := by
      filter_upwards [h1z.eventually_ne hne0] with z hz using mul_inv_cancel₀ hz
    have hcd2 : ContDiffAt ℂ (m + 1) (fun z : ℂ ↦ (1 - z)⁻¹) 0 :=
      (contDiffAt_const.sub contDiffAt_id).inv (by norm_num)
    have hmul := iteratedDeriv_mul (n := m + 1)
      (by fun_prop : ContDiffAt ℂ (m + 1) (fun z : ℂ ↦ 1 - z) 0) hcd2
    have h1 : iteratedDeriv (m + 1) (fun z : ℂ ↦ (1 - z) * (1 - z)⁻¹) 0 = 0 := by
      rw [h_id.iteratedDeriv_eq (m + 1), iteratedDeriv_const]; simp
    rw [show ((fun z : ℂ ↦ 1 - z) * fun z ↦ (1 - z)⁻¹) =
        fun z ↦ (1 - z) * (1 - z)⁻¹ from rfl, h1] at hmul
    have h0_v : iteratedDeriv 0 (fun z : ℂ ↦ 1 - z) 0 = 1 := by simp
    have h1_v : iteratedDeriv 1 (fun z : ℂ ↦ 1 - z) 0 = -1 := by
      have hd : HasDerivAt (fun z : ℂ ↦ 1 - z) (-1) 0 := (hasDerivAt_id (0 : ℂ)).const_sub 1
      simp [iteratedDeriv_one, hd.deriv]
    have hge2 : ∀ j ≥ 2, iteratedDeriv j (fun z : ℂ ↦ 1 - z) 0 = 0 := by
      intro j hj
      rcases j with _ | _ | j
      · omega
      · omega
      · have hder : deriv (fun z : ℂ ↦ 1 - z) = fun _ ↦ (-1 : ℂ) :=
          funext fun z ↦ ((hasDerivAt_id z).const_sub (1 : ℂ)).deriv
        rw [iteratedDeriv_succ', hder, iteratedDeriv_const]; simp
    rw [Finset.sum_range_succ', h0_v, Nat.choose_zero_right, Nat.cast_one,
      one_mul, one_mul, Nat.sub_zero, Finset.sum_range_succ',
      show m + 1 - (0 + 1) = m by omega, h1_v] at hmul
    have hrest : (∑ x ∈ Finset.range m,
        ((m + 1).choose (x + 1 + 1) : ℂ) * iteratedDeriv (x + 1 + 1) (fun z : ℂ ↦ 1 - z) 0 *
          iteratedDeriv (m + 1 - (x + 1 + 1)) (fun z ↦ (1 - z)⁻¹) 0) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by rw [hge2 (x + 1 + 1) (by omega), mul_zero, zero_mul]
    rw [hrest, zero_add, Nat.choose_one_right] at hmul
    have heq : iteratedDeriv (m + 1) (fun z : ℂ ↦ (1 - z)⁻¹) 0 =
        ((m + 1 : ℕ) : ℂ) * iteratedDeriv m (fun z : ℂ ↦ (1 - z)⁻¹) 0 := by
      linear_combination -hmul
    rw [heq, iteratedDeriv_one_sub_inv_loc m, Nat.factorial_succ]; push_cast; ring

private lemma iteratedDeriv_one_sub_sq_inv (n : ℕ) :
    iteratedDeriv n (fun z : ℂ ↦ ((1 - z) ^ 2)⁻¹) 0 = ((n + 1).factorial : ℂ) := by
  have hev : (fun z : ℂ ↦ ((1 - z) ^ 2)⁻¹) =ᶠ[𝓝 (0 : ℂ)] deriv (fun z : ℂ ↦ (1 - z)⁻¹) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
    have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr fun h0 ↦ by
      have : ‖z‖ < 1 / 2 := by simpa using hz
      rw [← h0] at this; norm_num at this
    have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := (hasDerivAt_id z).const_sub 1
    have hd : HasDerivAt (fun w : ℂ ↦ (1 - w)⁻¹) (((1 - z) ^ 2)⁻¹) z := by
      have hinv := hsub.inv hz1
      refine hinv.congr_deriv ?_
      field_simp [hz1]
    exact hd.deriv.symm
  rw [hev.iteratedDeriv_eq n, ← iteratedDeriv_succ', iteratedDeriv_one_sub_inv_loc]

/-- **Sharpness of Strict Stability at Infinity `|R(∞)| < 1` (Standard Lean Axioms)**:
Dropping `‖T.stabilityAtInfinity‖ < 1` from `banjaiLubichMelenk_rkcq_convergence` invalidates
the conclusion: for `T = (c = ![0, 1], A = !![1/2, -1/2; 1/2, 1/2], b = ![0, 1])`
(`p = 1`, `q = 1`, `A`-stable, `|R(iy)| < 1` on `y ≠ 0`, `R(∞) = 1`), kernel `K(s) = s^2`,
`μ = 2`, `σ₀ = 1 < σ = 2`, `R = 1 / 4`, `r = 5`, `m = 4`, `T_end = 2`, and `f(t) = t^5`,
all remaining hypotheses hold while the step-endpoint approximation `rkcqStepEndpoint ... k`
equals `-(2/h^2) f((k+1)h) = -1/(16 h^2)` at `(k+1)h = 1/2`, violating the `O(h^0) = O(1)` bound. -/
theorem not_rkcq_convergence_without_strict_infinity_stability :
    let T : ButcherTableau 2 :=
      { matrix := !![1 / 2, -1 / 2; 1 / 2, 1 / 2], weights := ![0, 1], nodes := ![0, 1] }
    let U : TopologicalSpace.Opens ℂ :=
      ⟨{w : ℂ | (1 : ℝ) < w.re}, isOpen_lt continuous_const Complex.continuous_re⟩
    let K : ℂ → ℂ := fun w ↦ w ^ 2
    have hK : DifferentiableOn ℂ K (U : Set ℂ) := differentiableOn_pow 2
    1 ≤ (1 : ℕ) ∧ 1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 1 ∧ T.IsOrder 1 ∧ T.HasStageOrder 1 ∧
      IsUnit T.matrix.det ∧ T.IsAStable ∧
      (∀ y : ℝ, y ≠ 0 → ‖T.stabilityFunction (Complex.I * y)‖ < 1) ∧
      (∀ j : Fin 2, T.nodes j ∈ Set.Icc (0 : ℝ) 1) ∧
      (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧ (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧
      (∀ w : ℂ, (1 : ℝ) < w.re → K (star w) = star (K w)) ∧
      (0 : ℝ) ≤ 1 ∧ (∀ w : ℂ, (1 : ℝ) < w.re → ‖K w‖ ≤ 1 * ‖w‖ ^ (2 : ℝ)) ∧
      max ((1 : ℝ) + 2 + 1) (max (1 : ℝ) ((1 : ℝ) + 1)) < (5 : ℝ) ∧
      (2 : ℝ) + 2 ≤ (4 : ℝ) ∧ 4 ≤ 5 ∧
      ¬ (∃ hbar : ℝ, 0 < hbar ∧ ∃ C : ℝ, 0 < C ∧
        ∀ {f : ℝ → ℝ}, ContDiffOn ℝ (5 + 1) f (Set.Icc 0 2) →
          (∀ j < 5, iteratedDerivWithin j f (Set.Icc 0 2) 0 = 0) →
          ∀ h ∈ Set.Ioc 0 hbar, ∀ k : ℕ, ((k : ℝ) + 1) * h < 2 →
            |continuousOpConv K 2 4 f (((k : ℝ) + 1) * h) -
                rkcqStepEndpoint T K U hK (1 / 4) h f k| ≤
              C * h ^ min (1 : ℝ) ((1 : ℝ) + 1 - 2) *
                (|iteratedDerivWithin 5 f (Set.Icc 0 2) 0| +
                  ∫ τ in (0 : ℝ)..(((k : ℝ) + 1) * h),
                    |iteratedDerivWithin (5 + 1) f (Set.Icc 0 2) τ|)) := by
  intro T U K hK
  have hT_eq : T = tInfTableau := rfl
  have hord : T.IsOrder 1 :=
    (ButcherTableau.isOrder_one_iff_isOrderOne T).mpr (by simp [ButcherTableau.isOrderOne_iff, T])
  have hstage : T.HasStageOrder 1 := ButcherTableau.hasStageOrder_iff.mpr fun i k hk1 hk2 ↦ by
    have hk : k = 1 := by omega
    subst hk
    fin_cases i <;> simp [T, Fin.sum_univ_two] <;> norm_num
  have hA : IsUnit T.matrix.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_fin_two]; simp [T]; norm_num
  have hstab_fn : ∀ {z : ℂ}, 1 - z + z ^ 2 / 2 ≠ 0 →
      T.stabilityFunction z = (1 + z ^ 2 / 2) / (1 - z + z ^ 2 / 2) := by
    intro z hz
    have hdet : (T.stabilityPencil z).det = 1 - z + z ^ 2 / 2 := by
      rw [Matrix.det_fin_two]; simp [T, ButcherTableau.stabilityPencil_apply]; ring
    have hadj : T.stabilityPencil z * !![1 - z / 2, -z / 2; z / 2, 1 - z / 2] =
        (1 - z + z ^ 2 / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [T, ButcherTableau.stabilityPencil_apply, Matrix.mul_apply, Fin.sum_univ_two] <;>
        ring
    have hinv : (T.stabilityPencil z)⁻¹ =
        (1 - z + z ^ 2 / 2)⁻¹ • !![1 - z / 2, -z / 2; z / 2, 1 - z / 2] := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.mul_smul, hadj, smul_smul, inv_mul_cancel₀ hz, one_smul]
    rw [ButcherTableau.stabilityFunction_of_det_ne_zero _ (hdet ▸ hz), hinv]
    have hdot : dotProduct T.complexWeights
        (Matrix.mulVec ((1 - z + z ^ 2 / 2)⁻¹ • !![1 - z / 2, -z / 2; z / 2, 1 - z / 2])
          (1 : Fin 2 → ℂ)) =
        (1 - z + z ^ 2 / 2)⁻¹ := by
      simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
        ButcherTableau.complexWeights_apply]
      have hw : T.weights 0 = 0 ∧ T.weights 1 = 1 := ⟨rfl, rfl⟩
      simp [hw]; ring
    rw [hdot, div_eq_mul_inv]
    calc 1 + z * (1 - z + z ^ 2 / 2)⁻¹
        = (1 - z + z ^ 2 / 2) * (1 - z + z ^ 2 / 2)⁻¹ + z * (1 - z + z ^ 2 / 2)⁻¹ := by
          rw [mul_inv_cancel₀ hz]
      _ = (1 + z ^ 2 / 2) * (1 - z + z ^ 2 / 2)⁻¹ := by ring
  have hdet_pencil : ∀ {z : ℂ}, z.re ≤ 0 → (T.stabilityPencil z).det ≠ 0 := by
    intro z hz h0
    have hdet : (T.stabilityPencil z).det = 1 - z + z ^ 2 / 2 := by
      rw [Matrix.det_fin_two]; simp [T, ButcherTableau.stabilityPencil_apply]; ring
    rw [hdet] at h0
    have him := congrArg Complex.im h0
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_im, Complex.add_im, Complex.one_im, Complex.div_ofNat_im,
      sq, Complex.mul_im, Complex.zero_im, Complex.sub_re, Complex.add_re, Complex.one_re,
      Complex.div_ofNat_re, Complex.mul_re, Complex.zero_re] at him hre
    have hy0 : z.im = 0 := by
      rcases mul_eq_zero.mp (by linarith : z.im * (z.re - 1) = 0) with hy | hx
      · exact hy
      · linarith
    rw [hy0] at hre
    nlinarith [sq_nonneg z.re]
  have hast : T.IsAStable := by
    rw [ButcherTableau.isAStable_iff]
    intro z hz
    have hdet_ne : (T.stabilityPencil z).det ≠ 0 := hdet_pencil hz
    have hne : 1 - z + z ^ 2 / 2 ≠ 0 := by
      have hdet : (T.stabilityPencil z).det = 1 - z + z ^ 2 / 2 := by
        rw [Matrix.det_fin_two]; simp [T, ButcherTableau.stabilityPencil_apply]; ring
      exact hdet ▸ hdet_ne
    refine ⟨hdet_ne, ?_⟩
    rw [hstab_fn hne, norm_div, div_le_one (norm_pos_iff.mpr hne),
      ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.div_ofNat_re, sq,
      Complex.mul_re, Complex.add_im, Complex.sub_im, Complex.one_im, Complex.div_ofNat_im,
      Complex.mul_im, zero_add]
    nlinarith [mul_nonneg (by linarith : 0 ≤ -z.re) (by positivity : 0 ≤ 2 + z.re ^ 2 + z.im ^ 2)]
  have himag : ∀ y : ℝ, y ≠ 0 → ‖T.stabilityFunction (Complex.I * y)‖ < 1 := by
    intro y hy
    have hdet_ne : (T.stabilityPencil (Complex.I * y)).det ≠ 0 := hdet_pencil (by simp)
    have hne : 1 - Complex.I * y + (Complex.I * y) ^ 2 / 2 ≠ 0 := by
      have hdet : (T.stabilityPencil (Complex.I * y)).det =
          1 - Complex.I * y + (Complex.I * y) ^ 2 / 2 := by
        rw [Matrix.det_fin_two]; simp [T, ButcherTableau.stabilityPencil_apply]; ring
      exact hdet ▸ hdet_ne
    rw [hstab_fn hne, norm_div, div_lt_one (norm_pos_iff.mpr hne),
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    have hy2 : 0 < y ^ 2 := sq_pos_iff.mpr hy
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.div_ofNat_re, sq,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.sub_im, Complex.one_im, Complex.div_ofNat_im, Complex.mul_im]
    nlinarith
  refine ⟨le_rfl, le_rfl, le_rfl, hord, hstage, hA, hast, himag,
    fun j ↦ by fin_cases j <;> simp [T], one_pos, one_lt_two, by norm_num, by norm_num, two_pos,
    fun w _ ↦ by simp [K], zero_le_one, fun w _ ↦ by simp [K],
    by norm_num, by norm_num, by omega, ?_⟩
  rintro ⟨hbar, hbar_pos, C, _, hconv⟩
  let g : ℕ → ℝ := fun n ↦ if n = 0 then 2 else 4 * (n : ℝ) + 2
  have hw_all : ∀ {h : ℝ}, 0 < h → h ≤ 1 / 100 →
      (rkcqWeightReal T K U hK (1 / 4) h 0 0 0 = 0 ∧
        rkcqWeightReal T K U hK (1 / 4) h 0 0 1 = 2 / h ^ 2 ∧
        rkcqWeightReal T K U hK (1 / 4) h 0 1 0 = -(2 / h ^ 2) ∧
        rkcqWeightReal T K U hK (1 / 4) h 0 1 1 = 0) ∧
      ∀ m : ℕ, rkcqWeightReal T K U hK (1 / 4) h (m + 1) 0 0 = g (m + 1) / h ^ 2 ∧
        rkcqWeightReal T K U hK (1 / 4) h (m + 1) 0 1 = -(g m / h ^ 2) ∧
        rkcqWeightReal T K U hK (1 / 4) h (m + 1) 1 0 = -(2 / h ^ 2) ∧
        rkcqWeightReal T K U hK (1 / 4) h (m + 1) 1 1 = 2 / h ^ 2 := by
    intro h hh0 hh1
    let M₀ : Matrix (Fin 2) (Fin 2) ℂ := !![-2, 0; 0, -2]
    let M₁ : Matrix (Fin 2) (Fin 2) ℂ := !![-2, 6; -2, 2]
    let M₂ : Matrix (Fin 2) (Fin 2) ℂ := !![4, -4; 0, 0]
    let F : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun z ↦
      (h⁻¹ : ℂ) ^ 2 • (M₀ + (1 - z)⁻¹ • M₁ + ((1 - z) ^ 2)⁻¹ • M₂)
    have hF_eq : ∀ z ∈ Metric.ball (0 : ℂ) (1 / 2),
        rkcqKernelSymbol T K U hK h z = F z := by
      intro z hz
      have hz_lt : ‖z‖ < 1 / 2 := by simpa using hz
      have hz_ne1 : z ≠ 1 := fun h0 ↦ by rw [h0] at hz_lt; norm_num at hz_lt
      have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr hz_ne1.symm
      have hsp := hT_eq ▸ tInfTableau_spectrum_subset hh0 hh1 hz
      have hK_eq : TauCeti.HolomorphicFunctions.of U K hK =
          (TauCeti.HolomorphicFunctions.of U id differentiableOn_id) ^ 2 := by
        ext w; simp [K]
      rw [rkcqKernelSymbol_eq_of_subset hsp, hK_eq, map_pow, TauCeti.holomorphicCalculusOn_id,
        hT_eq, tInfTableau_rkcqSymbol hz_ne1, smul_pow]
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M₀, M₁, M₂, sq, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hz1] <;> ring
    have hF_diff : DifferentiableOn ℂ F (Metric.closedBall (0 : ℂ) (1 / 4)) := by
      have hne1 : ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / 4), 1 - z ≠ 0 := fun z hz h0 ↦ by
        have : ‖z‖ ≤ 1 / 4 := by simpa using hz
        have hz1 : (1 : ℂ) = z := sub_eq_zero.mp h0
        rw [← hz1] at this; norm_num at this
      have hd1 : DifferentiableOn ℂ (fun z : ℂ ↦ (1 - z)⁻¹) (Metric.closedBall 0 (1 / 4)) :=
        (differentiableOn_const 1 |>.sub differentiableOn_id).inv hne1
      have hd2 : DifferentiableOn ℂ (fun z : ℂ ↦ ((1 - z) ^ 2)⁻¹) (Metric.closedBall 0 (1 / 4)) :=
        ((differentiableOn_const 1 |>.sub differentiableOn_id).pow 2).inv fun z hz ↦
          pow_ne_zero 2 (hne1 z hz)
      exact (((differentiableOn_const M₀).add (hd1.smul_const M₁)).add
        (hd2.smul_const M₂)).const_smul ((h⁻¹ : ℂ) ^ 2)
    have hw_id : ∀ n : ℕ, rkcqWeight T K U hK (1 / 4) h n =
        ((n.factorial : ℂ)⁻¹) • iteratedDeriv n F 0 := by
      intro n
      have hcongr : (∮ z in C(0, 1 / 4), (1 / (z - 0) ^ (n + 1)) • rkcqKernelSymbol T K U hK h z) =
          ∮ z in C(0, 1 / 4), (1 / (z - 0) ^ (n + 1)) • F z := by
        refine circleIntegral.integral_congr (by norm_num) fun z hz ↦ ?_
        have hz_b : z ∈ Metric.ball (0 : ℂ) (1 / 2) :=
          Metric.sphere_subset_closedBall.trans
            (Metric.closedBall_subset_ball (by norm_num)) hz
        rw [hF_eq z hz_b]
      rw [rkcqWeight_def, hcongr,
        hF_diff.circleIntegral_one_div_sub_center_pow_smul (by norm_num) n, smul_smul]
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      congr 1; field_simp [h2pi]
    have hcd0 : ContDiffAt ℂ ⊤ (fun _ : ℂ ↦ M₀) 0 := contDiffAt_const
    have hinv1_cd : ContDiffAt ℂ ⊤ (fun z : ℂ ↦ (1 - z)⁻¹) 0 :=
      (contDiffAt_const.sub contDiffAt_id).inv (by norm_num)
    have hinv2_cd : ContDiffAt ℂ ⊤ (fun z : ℂ ↦ ((1 - z) ^ 2)⁻¹) 0 :=
      ((contDiffAt_const.sub contDiffAt_id).pow 2).inv (by norm_num)
    have hF_eval : ∀ n : ℕ, rkcqWeight T K U hK (1 / 4) h n =
        ((n.factorial : ℂ)⁻¹ * (h⁻¹ : ℂ) ^ 2) •
          (iteratedDeriv n (fun _ : ℂ ↦ M₀) 0 +
            iteratedDeriv n (fun z : ℂ ↦ (1 - z)⁻¹) 0 • M₁ +
            iteratedDeriv n (fun z : ℂ ↦ ((1 - z) ^ 2)⁻¹) 0 • M₂) := by
      intro n
      have hcd1 : ContDiffAt ℂ n (fun z : ℂ ↦ (1 - z)⁻¹ • M₁) 0 :=
        (hinv1_cd.of_le le_top).smul_const M₁
      have hcd2 : ContDiffAt ℂ n (fun z : ℂ ↦ ((1 - z) ^ 2)⁻¹ • M₂) 0 :=
        (hinv2_cd.of_le le_top).smul_const M₂
      have hadd1 : iteratedDeriv n
          ((fun z : ℂ ↦ M₀ + (1 - z)⁻¹ • M₁) + fun z : ℂ ↦ ((1 - z) ^ 2)⁻¹ • M₂) 0 =
          iteratedDeriv n (fun z : ℂ ↦ M₀ + (1 - z)⁻¹ • M₁) 0 +
            iteratedDeriv n (fun z : ℂ ↦ ((1 - z) ^ 2)⁻¹ • M₂) 0 :=
        iteratedDeriv_add ((hcd0.of_le le_top).add hcd1) hcd2
      have hadd2 : iteratedDeriv n
          ((fun _ : ℂ ↦ M₀) + fun z : ℂ ↦ (1 - z)⁻¹ • M₁) 0 =
          iteratedDeriv n (fun _ : ℂ ↦ M₀) 0 +
            iteratedDeriv n (fun z : ℂ ↦ (1 - z)⁻¹ • M₁) 0 :=
        iteratedDeriv_add (hcd0.of_le le_top) hcd1
      have hsm1 : F = ((h⁻¹ : ℂ) ^ 2) •
          ((fun z : ℂ ↦ M₀ + (1 - z)⁻¹ • M₁) + fun z : ℂ ↦ ((1 - z) ^ 2)⁻¹ • M₂) := rfl
      have hsm2 : (fun z : ℂ ↦ M₀ + (1 - z)⁻¹ • M₁) =
          (fun _ : ℂ ↦ M₀) + fun z : ℂ ↦ (1 - z)⁻¹ • M₁ := rfl
      rw [hw_id n, hsm1, iteratedDeriv_const_smul_field, hadd1, hsm2, hadd2,
        iteratedDeriv_smul_const (hinv1_cd.of_le le_top) M₁,
        iteratedDeriv_smul_const (hinv2_cd.of_le le_top) M₂, smul_smul]
    refine ⟨?_, ?_⟩
    · have h0 := hF_eval 0
      rw [rkcqWeightReal_def]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Matrix.map_apply, h0]
        have hzero : (iteratedDeriv 0 (fun _ : ℂ ↦ M₀) 0 +
            iteratedDeriv 0 (fun z : ℂ ↦ (1 - z)⁻¹) 0 • M₁ +
            iteratedDeriv 0 (fun z : ℂ ↦ ((1 - z) ^ 2)⁻¹) 0 • M₂) 0 0 = 0 := by
          simp [M₀, M₁, M₂]; norm_num
        simp only [Nat.cast_one, Nat.factorial_zero, inv_one, Matrix.smul_apply,
          smul_eq_mul, hzero, mul_zero, Complex.zero_re]
      · rw [Matrix.map_apply, h0]
        have htwo : (iteratedDeriv 0 (fun _ : ℂ ↦ M₀) 0 +
            iteratedDeriv 0 (fun z : ℂ ↦ (1 - z)⁻¹) 0 • M₁ +
            iteratedDeriv 0 (fun z : ℂ ↦ ((1 - z) ^ 2)⁻¹) 0 • M₂) 0 1 = ((2 : ℝ) : ℂ) := by
          simp [M₀, M₁, M₂]; norm_num
        simp only [Nat.cast_one, one_mul, Nat.factorial_zero, inv_one, Matrix.smul_apply,
          smul_eq_mul, htwo]
        rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re,
          inv_pow, div_eq_inv_mul, mul_comm]
      · rw [Matrix.map_apply, h0]
        have hm2 : (iteratedDeriv 0 (fun _ : ℂ ↦ M₀) 0 +
            iteratedDeriv 0 (fun z : ℂ ↦ (1 - z)⁻¹) 0 • M₁ +
            iteratedDeriv 0 (fun z : ℂ ↦ ((1 - z) ^ 2)⁻¹) 0 • M₂) 1 0 = ((-2 : ℝ) : ℂ) := by
          simp [M₀, M₁, M₂]
        simp only [Nat.cast_one, one_mul, Nat.factorial_zero, inv_one, Matrix.smul_apply,
          smul_eq_mul, hm2]
        rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re,
          inv_pow]
        ring
      · rw [Matrix.map_apply, h0]
        have hzero : (iteratedDeriv 0 (fun _ : ℂ ↦ M₀) 0 +
            iteratedDeriv 0 (fun z : ℂ ↦ (1 - z)⁻¹) 0 • M₁ +
            iteratedDeriv 0 (fun z : ℂ ↦ ((1 - z) ^ 2)⁻¹) 0 • M₂) 1 1 = 0 := by
          simp [M₀, M₁, M₂]
        simp only [Nat.cast_one, Nat.factorial_zero, inv_one, Matrix.smul_apply,
          smul_eq_mul, hzero, mul_zero, Complex.zero_re]
    · intro m
      have hm := hF_eval (m + 1)
      have hfn : (((m + 1).factorial : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hrat1 : ((m + 1).factorial : ℂ)⁻¹ * ((m + 1).factorial : ℂ) = 1 :=
        inv_mul_cancel₀ hfn
      have hrat2 : ((m + 1).factorial : ℂ)⁻¹ * ((m + 2).factorial : ℂ) = ((m + 2 : ℕ) : ℂ) := by
        rw [Nat.factorial_succ (m + 1)]; push_cast; field_simp [hfn]; ring
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [rkcqWeightReal_def, Matrix.map_apply, hm, iteratedDeriv_const,
          iteratedDeriv_one_sub_inv_loc, iteratedDeriv_one_sub_sq_inv]
        simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, Matrix.smul_apply, Matrix.add_apply,
          M₁, M₂, Matrix.of_apply, Matrix.cons_val_zero, smul_eq_mul]
        have hc : ((m + 1).factorial : ℂ)⁻¹ * (h⁻¹ : ℂ) ^ 2 *
            ((((m + 1).factorial : ℂ) * -2) + (((m + 2).factorial : ℂ) * 4)) =
            (((4 * ((m + 1 : ℕ) : ℝ) + 2) / h ^ 2 : ℝ) : ℂ) := by
          have hs : ((m + 1).factorial : ℂ)⁻¹ * (((m + 1).factorial : ℂ) * -2 +
              ((m + 2).factorial : ℂ) * 4) = 4 * ((m + 1 : ℕ) : ℂ) + 2 := by
            rw [mul_add, ← mul_assoc, ← mul_assoc, hrat1, hrat2]; push_cast; ring
          calc ((m + 1).factorial : ℂ)⁻¹ * (h⁻¹ : ℂ) ^ 2 *
                ((((m + 1).factorial : ℂ) * -2) + (((m + 2).factorial : ℂ) * 4))
              = (h⁻¹ : ℂ) ^ 2 * (((m + 1).factorial : ℂ)⁻¹ *
                  (((m + 1).factorial : ℂ) * -2 + ((m + 2).factorial : ℂ) * 4)) := by ring
            _ = (h⁻¹ : ℂ) ^ 2 * (4 * ((m + 1 : ℕ) : ℂ) + 2) := by rw [hs]
            _ = (((4 * ((m + 1 : ℕ) : ℝ) + 2) / h ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [hc, Complex.ofReal_re]
        simp [g]
      · rw [rkcqWeightReal_def, Matrix.map_apply, hm, iteratedDeriv_const,
          iteratedDeriv_one_sub_inv_loc, iteratedDeriv_one_sub_sq_inv]
        simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, Matrix.smul_apply, Matrix.add_apply,
          M₁, M₂, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, smul_eq_mul]
        have hc : ((m + 1).factorial : ℂ)⁻¹ * (h⁻¹ : ℂ) ^ 2 *
            ((((m + 1).factorial : ℂ) * 6) + (((m + 2).factorial : ℂ) * -4)) =
            ((-((if m = 0 then (2 : ℝ) else 4 * (m : ℝ) + 2) / h ^ 2) : ℝ) : ℂ) := by
          have hs : ((m + 1).factorial : ℂ)⁻¹ * (((m + 1).factorial : ℂ) * 6 +
              ((m + 2).factorial : ℂ) * -4) = -(4 * (m : ℂ) + 2) := by
            rw [mul_add, ← mul_assoc, ← mul_assoc, hrat1, hrat2]; push_cast; ring
          calc ((m + 1).factorial : ℂ)⁻¹ * (h⁻¹ : ℂ) ^ 2 *
                ((((m + 1).factorial : ℂ) * 6) + (((m + 2).factorial : ℂ) * -4))
              = (h⁻¹ : ℂ) ^ 2 * (((m + 1).factorial : ℂ)⁻¹ *
                  (((m + 1).factorial : ℂ) * 6 + ((m + 2).factorial : ℂ) * -4)) := by ring
            _ = (h⁻¹ : ℂ) ^ 2 * -(4 * (m : ℂ) + 2) := by rw [hs]
            _ = ((-((if m = 0 then (2 : ℝ) else 4 * (m : ℝ) + 2) / h ^ 2) : ℝ) : ℂ) := by
              rcases m with _ | m' <;> simp
              · ring
              · ring
        rw [hc, Complex.ofReal_re]
      · rw [rkcqWeightReal_def, Matrix.map_apply, hm, iteratedDeriv_const,
          iteratedDeriv_one_sub_inv_loc, iteratedDeriv_one_sub_sq_inv]
        simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, Matrix.smul_apply, Matrix.add_apply,
          M₁, M₂, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, smul_eq_mul, mul_zero, add_zero]
        have hc : ((m + 1).factorial : ℂ)⁻¹ * (h⁻¹ : ℂ) ^ 2 * (((m + 1).factorial : ℂ) * -2) =
            ((-(2 / h ^ 2) : ℝ) : ℂ) := by
          calc ((m + 1).factorial : ℂ)⁻¹ * (h⁻¹ : ℂ) ^ 2 * (((m + 1).factorial : ℂ) * -2)
              = (h⁻¹ : ℂ) ^ 2 * (((m + 1).factorial : ℂ)⁻¹ * ((m + 1).factorial : ℂ) * -2) := by
                ring
            _ = (h⁻¹ : ℂ) ^ 2 * -2 := by rw [hrat1, one_mul]
            _ = ((-(2 / h ^ 2) : ℝ) : ℂ) := by push_cast; ring
        rw [hc, Complex.ofReal_re]
      · rw [rkcqWeightReal_def, Matrix.map_apply, hm, iteratedDeriv_const,
          iteratedDeriv_one_sub_inv_loc, iteratedDeriv_one_sub_sq_inv]
        simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, Matrix.smul_apply, Matrix.add_apply,
          M₁, M₂, Matrix.of_apply, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, smul_eq_mul, mul_zero, add_zero]
        have hc : ((m + 1).factorial : ℂ)⁻¹ * (h⁻¹ : ℂ) ^ 2 * (((m + 1).factorial : ℂ) * 2) =
            (((2 / h ^ 2) : ℝ) : ℂ) := by
          calc ((m + 1).factorial : ℂ)⁻¹ * (h⁻¹ : ℂ) ^ 2 * (((m + 1).factorial : ℂ) * 2)
              = (h⁻¹ : ℂ) ^ 2 * (((m + 1).factorial : ℂ)⁻¹ * ((m + 1).factorial : ℂ) * 2) := by
                ring
            _ = (h⁻¹ : ℂ) ^ 2 * 2 := by rw [hrat1, one_mul]
            _ = (((2 / h ^ 2) : ℝ) : ℂ) := by push_cast; ring
        rw [hc, Complex.ofReal_re]
  have hinv_T : T.matrix⁻¹ = !![(1 : ℝ), 1; -1, 1] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [T, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hinf_eq : T.stabilityAtInfinity = 1 := by
    rw [ButcherTableau.stabilityAtInfinity_def, hinv_T]
    simp [T, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hbA : (T.matrix⁻¹.transpose.mulVec T.weights) 0 = -1 ∧
      (T.matrix⁻¹.transpose.mulVec T.weights) 1 = 1 := by
    rw [hinv_T]
    constructor <;> simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  obtain ⟨k, hk⟩ := exists_nat_gt (max 50 (max (100 / hbar) (480 * C + 10)))
  have hk50 : (50 : ℝ) < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
  let h : ℝ := 1 / (2 * ((k : ℝ) + 1))
  have hh_pos : 0 < h := by positivity
  have hh_hbar : h ≤ hbar := by
    have h100 : 100 / hbar < (k : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hk
    have h1 : 1 / hbar < (k : ℝ) + 1 := by
      have : 1 / hbar ≤ 100 / hbar := by gcongr; norm_num
      linarith
    dsimp only [h]; rw [div_le_iff₀ (by positivity)]
    have := (div_lt_iff₀ hbar_pos).mp h1; linarith
  have hh_100 : h ≤ 1 / 100 := by
    dsimp only [h]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have ht_eq : ((k : ℝ) + 1) * h = 1 / 2 := by dsimp only [h]; field_simp
  let f : ℝ → ℝ := fun t ↦ t ^ 5
  have hf_cd : ContDiffOn ℝ (5 + 1) f (Icc 0 2) :=
    (by fun_prop : ContDiffOn ℝ (5 + 1) f (Icc 0 2))
  have hf0 : ∀ j < 5, iteratedDerivWithin j f (Icc 0 2) 0 = 0 := fun j hj ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 2))
      (by fun_prop : ContDiffAt ℝ j f 0) (left_mem_Icc.mpr (by norm_num))]
    dsimp only [f]
    rw [iteratedDeriv_pow, zero_pow (by omega), mul_zero]
  have hb := hconv hf_cd hf0 h ⟨hh_pos, hh_hbar⟩ k (by rw [ht_eq]; norm_num)
  have hid5 : iteratedDerivWithin 5 f (Icc 0 2) 0 = 120 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 2))
      (by fun_prop : ContDiffAt ℝ 5 f 0) (left_mem_Icc.mpr (by norm_num))]
    simp [f, iteratedDeriv_pow]
  have hid6 : ∫ τ in (0 : ℝ)..(1 / 2), |iteratedDerivWithin (5 + 1) f (Icc 0 2) τ| = 0 := by
    have hcongr : EqOn (fun τ : ℝ ↦ |iteratedDerivWithin (5 + 1) f (Icc 0 2) τ|)
        (fun _ ↦ (0 : ℝ)) (uIoc 0 (1 / 2)) := fun τ hτ ↦ by
      rw [uIoc_of_le (by norm_num)] at hτ
      dsimp only
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 2))
        (by fun_prop : ContDiffAt ℝ (5 + 1) f τ) ⟨hτ.1.le, hτ.2.trans (by norm_num)⟩]
      simp [f, iteratedDeriv_pow]
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ hcongr), intervalIntegral.integral_zero]
  have hcont_op : continuousOpConv K 2 4 f (1 / 2) = 5 / 2 := by
    have hker : ∀ u : ℝ, 0 < u → bromwichHalfPlaneReal 2 (fun s : ℂ ↦ K s / s ^ 4) u = u := by
      intro u hu
      have hc : bromwichHalfPlaneReal 2 (fun s : ℂ ↦ K s / s ^ 4) u =
          bromwichHalfPlaneReal 2 (fun s : ℂ ↦ s ^ (-(2 : ℝ) : ℂ)) u := by
        simp only [bromwichHalfPlaneReal_def]; congr 1
        refine bromwichHalfPlane_congr u fun y ↦ ?_
        set z : ℂ := ((2 : ℝ) : ℂ) + (y : ℂ) * Complex.I
        have hz_ne : z ≠ 0 := fun h0 ↦ by
          have : (0 : ℝ) < z.re := by simp [z]
          simp [h0] at this
        simp only [K]
        change z ^ 2 / z ^ 4 = z ^ (-(2 : ℝ) : ℂ)
        rw [div_eq_mul_inv, show z ^ 4 = z ^ 2 * z ^ 2 by ring, mul_inv_rev, ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero 2 hz_ne), one_mul, ← Complex.cpow_natCast z 2,
          show ((2 : ℕ) : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.cpow_neg z (2 : ℝ)]
      have hG2 : Real.Gamma (2 : ℝ) = 1 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
          mul_one]
      rw [hc, bromwichHalfPlaneReal_cpow_neg one_pos one_lt_two le_rfl hu, hG2, div_one,
        show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    have hev : (fun y : ℝ ↦ ∫ τ in (0 : ℝ)..y,
          bromwichHalfPlaneReal 2 (fun s : ℂ ↦ K s / s ^ 4) (y - τ) * f τ) =ᶠ[𝓝 (1 / 2 : ℝ)]
        fun y : ℝ ↦ y ^ 7 / 42 := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)] with y hy
      have hne : ∀ᵐ τ ∂volume, τ ≠ y := ae_iff.mpr (by simp)
      have hint_eq : ∀ᵐ τ ∂volume, τ ∈ uIoc 0 y →
          bromwichHalfPlaneReal 2 (fun s : ℂ ↦ K s / s ^ 4) (y - τ) * f τ =
            (y - τ) * τ ^ 5 := by
        filter_upwards [hne] with τ hτ_ne hτ
        rw [uIoc_of_le hy.1.le] at hτ
        rw [hker (y - τ) (sub_pos.mpr (hτ.2.lt_of_ne hτ_ne))]
      rw [intervalIntegral.integral_congr_ae hint_eq]
      have hd : ∀ τ ∈ uIcc (0 : ℝ) y,
          HasDerivAt (fun t : ℝ ↦ y * t ^ 6 / 6 - t ^ 7 / 7) ((y - τ) * τ ^ 5) τ := fun τ _ ↦ by
        have h1 := ((hasDerivAt_pow 6 τ).const_mul y).div_const 6
        have h2 := (hasDerivAt_pow 7 τ).div_const 7
        exact (h1.sub h2).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (((continuous_const.sub continuous_id).mul (continuous_id.pow 5)).intervalIntegrable 0 y)]
      ring
    rw [continuousOpConv_def, hev.iteratedDeriv_eq 4, iteratedDeriv_div_const, iteratedDeriv_pow]
    norm_num
  obtain ⟨⟨hw00, hw01, hw10, hw11⟩, hwm⟩ := hw_all hh_pos hh_100
  have hnodes_T : T.nodes 0 = 0 ∧ T.nodes 1 = 1 := ⟨rfl, rfl⟩
  have hdisc0 : ∀ j : ℕ, rkcqDiscreteConv T K U hK (1 / 4) h f j 0 =
      (2 / h ^ 2) * (f (((j : ℝ) + 1) * h) - f ((j : ℝ) * h)) := by
    intro j
    rw [rkcqDiscreteConv_def, Finset.sum_range_succ']
    conv_lhs => arg 2; rw [Fin.sum_univ_two, hw00, hw01]
    simp only [Nat.sub_zero, hnodes_T.1, hnodes_T.2, zero_mul, add_zero, one_mul]
    conv_lhs =>
      arg 1; arg 2; ext m
      rw [Fin.sum_univ_two]
    simp only [hnodes_T.1, hnodes_T.2, zero_mul, add_zero, one_mul]
    have htele : (∑ m ∈ Finset.range j,
        (rkcqWeightReal T K U hK (1 / 4) h (m + 1) 0 0 *
            f (((j - (m + 1) : ℕ) : ℝ) * h) +
          rkcqWeightReal T K U hK (1 / 4) h (m + 1) 0 1 *
            f (((j - (m + 1) : ℕ) : ℝ) * h + h))) =
        -(2 / h ^ 2) * f ((j : ℝ) * h) := by
      have hterm : ∀ m ∈ Finset.range j,
          (rkcqWeightReal T K U hK (1 / 4) h (m + 1) 0 0 *
              f (((j - (m + 1) : ℕ) : ℝ) * h) +
            rkcqWeightReal T K U hK (1 / 4) h (m + 1) 0 1 *
              f (((j - (m + 1) : ℕ) : ℝ) * h + h)) =
          (g (m + 1) * f (((j - (m + 1) : ℕ) : ℝ) * h) / h ^ 2) -
            (g m * f (((j - m : ℕ) : ℝ) * h) / h ^ 2) := fun m hm ↦ by
        have hmj : m < j := Finset.mem_range.mp hm
        have hcast : (((j - (m + 1) : ℕ) : ℝ) * h + h) = ((j - m : ℕ) : ℝ) * h := by
          have h1 : j - (m + 1) + 1 = j - m := by omega
          conv_lhs => arg 2; rw [← one_mul h]
          rw [← add_mul]; norm_cast; rw [h1]
        rw [(hwm m).1, (hwm m).2.1, hcast]; ring
      rw [Finset.sum_congr rfl hterm,
        Finset.sum_range_sub (fun m ↦ g m * f (((j - m : ℕ) : ℝ) * h) / h ^ 2) j]
      simp [f, g]; ring
    rw [htele, show ((j : ℝ) + 1) * h = (j : ℝ) * h + h by ring]
    ring
  have hdisc1 : ∀ j : ℕ, rkcqDiscreteConv T K U hK (1 / 4) h f j 1 = 0 := by
    intro j
    rw [rkcqDiscreteConv_def, Finset.sum_range_succ']
    conv_lhs => arg 2; rw [Fin.sum_univ_two, hw10, hw11]
    simp only [Nat.sub_zero, hnodes_T.1, hnodes_T.2, zero_mul, add_zero, one_mul]
    conv_lhs =>
      arg 1; arg 2; ext m
      rw [Fin.sum_univ_two]
    simp only [hnodes_T.1, hnodes_T.2, zero_mul, add_zero, one_mul]
    have htele : (∑ m ∈ Finset.range j,
        (rkcqWeightReal T K U hK (1 / 4) h (m + 1) 1 0 *
            f (((j - (m + 1) : ℕ) : ℝ) * h) +
          rkcqWeightReal T K U hK (1 / 4) h (m + 1) 1 1 *
            f (((j - (m + 1) : ℕ) : ℝ) * h + h))) =
        (2 / h ^ 2) * f ((j : ℝ) * h) := by
      have hterm : ∀ m ∈ Finset.range j,
          (rkcqWeightReal T K U hK (1 / 4) h (m + 1) 1 0 *
              f (((j - (m + 1) : ℕ) : ℝ) * h) +
            rkcqWeightReal T K U hK (1 / 4) h (m + 1) 1 1 *
              f (((j - (m + 1) : ℕ) : ℝ) * h + h)) =
          (-(2 / h ^ 2) * f (((j - (m + 1) : ℕ) : ℝ) * h)) -
            (-(2 / h ^ 2) * f (((j - m : ℕ) : ℝ) * h)) := fun m hm ↦ by
        have hmj : m < j := Finset.mem_range.mp hm
        have hcast : (((j - (m + 1) : ℕ) : ℝ) * h + h) = ((j - m : ℕ) : ℝ) * h := by
          have h1 : j - (m + 1) + 1 = j - m := by omega
          conv_lhs => arg 2; rw [← one_mul h]
          rw [← add_mul]; norm_cast; rw [h1]
        rw [(hwm m).2.2.1, (hwm m).2.2.2, hcast]; ring
      rw [Finset.sum_congr rfl hterm,
        Finset.sum_range_sub (fun m ↦ -(2 / h ^ 2) * f (((j - m : ℕ) : ℝ) * h)) j]
      simp [f]
    rw [htele]; ring
  have hend : rkcqStepEndpoint T K U hK (1 / 4) h f k = -(((k : ℝ) + 1) ^ 2 / 4) := by
    rw [rkcqStepEndpoint_def, hinf_eq]
    have hterm : ∀ j ∈ Finset.range (k + 1),
        (1 : ℝ) ^ (k - j) * ∑ l : Fin 2,
          (T.matrix⁻¹.transpose.mulVec T.weights) l * rkcqDiscreteConv T K U hK (1 / 4) h f j l =
        (-(2 / h ^ 2) * f ((((j + 1 : ℕ) : ℝ)) * h)) -
          (-(2 / h ^ 2) * f ((j : ℝ) * h)) := fun j _ ↦ by
      rw [one_pow, one_mul, Fin.sum_univ_two, hbA.1, hbA.2, hdisc0 j, hdisc1 j]
      push_cast; ring
    rw [Finset.sum_congr rfl hterm,
      Finset.sum_range_sub (fun j ↦ -(2 / h ^ 2) * f ((j : ℝ) * h)) (k + 1)]
    have hf_end : f (((k + 1 : ℕ) : ℝ) * h) = 1 / 32 := by
      push_cast; rw [ht_eq]; dsimp only [f]; norm_num
    rw [hf_end, Nat.cast_zero, zero_mul, show f 0 = 0 by simp [f], mul_zero, sub_zero]
    dsimp only [h]; field_simp; ring
  rw [ht_eq, hid5, hid6, add_zero, show min (1 : ℝ) ((1 : ℝ) + 1 - 2) = 0 by norm_num,
    Real.rpow_zero, mul_one, hcont_op, hend] at hb
  have hpos_val : 0 < 5 / 2 + ((k : ℝ) + 1) ^ 2 / 4 := by positivity
  rw [sub_neg_eq_add, abs_of_pos hpos_val] at hb
  have hk_gt : 480 * C + 10 < (k : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  nlinarith

end NumericalAnalysis

end

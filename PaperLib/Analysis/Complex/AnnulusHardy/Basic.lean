/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.AnnulusHolder.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import TauCeti.Analysis.Complex.ClosedAnnulus
public import TauCeti.Analysis.Complex.Laurent.Expansion

import Mathlib.Analysis.Fourier.AddCircle
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Annular Hardy–Hilbert Space $H^2(A_r)$

This module constructs the annular Hardy–Hilbert space `Complex.AnnulusHardySpace r` on the
symmetric concentric open annulus $A_r = \{z \in \mathbb{C} : r < |z| < r^{-1}\}$
(`Complex.openAnnulus r r⁻¹`), together with its Hilbert-space structure, Laurent-series
identification with weighted $\ell^2(\mathbb{Z}, \mathbb{C})$, explicit orthonormal basis, and
non-degeneracy witnesses.

## Main declarations

* `Complex.radialSqMean`, `Complex.radialInnerProd`, `Complex.annulusWeight`: concentric circle
  $L^2$ mean, circle inner product (conjugate-linear in the first argument, matching Mathlib's
  `InnerProductSpace`), and symmetric Laurent weight $r^{2k} + r^{-2k}$.
* `Complex.AnnulusHardySpace`, `Complex.AnnulusHardySpace.ext`,
  `Complex.AnnulusHardySpace.differentiableOn`, `Complex.AnnulusHardySpace.eq_zero_of_notMem`,
  `Complex.AnnulusHardySpace.mkOfDifferentiableOn`: genuine holomorphic function space on
  `Complex.openAnnulus r r⁻¹` (normalized to `0` outside), collapsing to a `Subsingleton` when
  $r \notin (0, 1)$.
* `Complex.AnnulusHardySpace.laurentCoeff`,
  `Complex.hasSum_radialSqMean_of_differentiableOn`,
  `Complex.summable_annulusWeight_mul_norm_sq_iff`,
  `Complex.AnnulusHardySpace.mkOfLaurentCoeff`: Laurent coefficients via
  `TauCeti.circleLaurentCoeff`, radius independence on $(r, r^{-1})$, circle Parseval via
  `AddCircle.haarAddCircle`, and equivalence with weighted $\ell^2(\mathbb{Z}, \mathbb{C})$.
* `Complex.AnnulusHardySpace.instNormedAddCommGroup`,
  `Complex.AnnulusHardySpace.instInnerProductSpace`,
  `Complex.AnnulusHardySpace.instNormedSpaceReal`,
  `Complex.AnnulusHardySpace.instCompleteSpace`,
  `Complex.AnnulusHardySpace.toWeightedLp`,
  `Complex.AnnulusHardySpace.hasSum_norm_sq`,
  `Complex.AnnulusHardySpace.hasSum_inner`,
  `Complex.AnnulusHardySpace.tendsto_radialSqMean_add_inv`,
  `Complex.AnnulusHardySpace.not_finiteDimensional`: complete Hilbert-space structure for all
  `r : ℝ`, weighted $\ell^2$ isometric equivalence and infinite dimensionality for $r \in (0, 1)$.
* `Complex.AnnulusHardySpace.monomial`, `Complex.AnnulusHardySpace.onb`,
  `Complex.AnnulusHardySpace.hasSum_laurent`,
  `Complex.AnnulusHardySpace.witness_monomial_one`: Laurent monomials, orthonormal Hilbert basis
  $e_k(z) = (r^{2k} + r^{-2k})^{-1/2} z^k$, and non-degeneracy witness.

Point evaluation (`evalCLM`), continuous boundary realization (`mkOfContinuousOn`), the
unit-circle mean functional (`unitCircleMeanCLM`), discrete trapezoidal quadrature, and
non-membership witnesses live in `PaperLib.Analysis.Complex.AnnulusHardy.Functionals`.

## References

* Oscar F. Bandtlow, Wolfram Just, Julia Slipantschuk, *EDMD for expanding circle maps and their
  complex perturbations*, arXiv:2308.01467 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace Real

namespace Complex

/-! ### Section 1: Annulus Bridges, Circle Means, and Weights -/

section CircleMeansAndWeights

/-- The symmetric open annulus `openAnnulus r r⁻¹` coincides with
`Metric.ball 0 r⁻¹ \ Metric.closedBall 0 r`. -/
theorem openAnnulus_symm_eq_ball_diff_closedBall (r : ℝ) :
    openAnnulus r r⁻¹ = ball (0 : ℂ) r⁻¹ \ closedBall 0 r :=
  openAnnulusAt_def 0 r r⁻¹

/-- For `0 < r`, `openAnnulus r r⁻¹` coincides with
`Metric.eball 0 (ENNReal.ofReal r⁻¹) \ Metric.closedBall 0 r`. -/
theorem openAnnulus_symm_eq_eball_diff_closedBall {r : ℝ} (hr : 0 < r) :
    openAnnulus r r⁻¹ = eball (0 : ℂ) (ENNReal.ofReal r⁻¹) \ closedBall 0 r := by
  ext z
  simp only [mem_openAnnulus, Set.mem_sdiff, mem_eball, edist_dist, dist_zero_right,
    mem_closedBall_zero_iff, not_le, ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hr)]
  exact and_comm

/-- For `r ∉ Set.Ioo 0 1`, the symmetric open annulus `openAnnulus r r⁻¹` is empty. -/
theorem openAnnulus_symm_eq_empty {r : ℝ} (hr : ¬ (0 < r ∧ r < 1)) :
    openAnnulus r r⁻¹ = ∅ := by
  ext z
  simp only [mem_openAnnulus, mem_empty_iff_false, iff_false, not_and, not_lt]
  intro hrz
  rcases le_or_gt r 0 with hr0 | hr0
  · exact (inv_nonpos.mpr hr0).trans (norm_nonneg z)
  · have hr1 : 1 ≤ r := not_lt.mp fun h ↦ hr ⟨hr0, h⟩
    exact ((inv_le_one_of_one_le₀ hr1).trans hr1).trans hrz.le

/-- For `ρ ∈ Set.Ioo r r⁻¹`, the circle `Metric.sphere 0 ρ` lies inside `openAnnulus r r⁻¹`. -/
theorem sphere_subset_openAnnulus_symm {r ρ : ℝ} (hρ1 : r < ρ) (hρ2 : ρ < r⁻¹) :
    sphere (0 : ℂ) ρ ⊆ openAnnulus r r⁻¹ :=
  sphere_subset_openAnnulusAt ⟨hρ1, hρ2⟩

/-- For `0 < r < 1` and `ρ ∈ Set.Ioc r 1`, the reciprocal `ρ⁻¹` lies in `Set.Ioo r r⁻¹`. -/
theorem inv_mem_Ioo_of_mem_Ioc {r ρ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hρ : ρ ∈ Set.Ioc r 1) : ρ⁻¹ ∈ Set.Ioo r r⁻¹ := by
  have hρ0 : 0 < ρ := hr0.trans hρ.1
  exact ⟨hr1.trans_le ((one_le_inv₀ hρ0).mpr hρ.2), inv_strictAnti₀ hr0 hρ.1⟩

/-- For `0 < r`, `ρ ∈ Set.Icc r r⁻¹` implies `ρ⁻¹ ∈ Set.Icc r r⁻¹`. -/
theorem inv_mem_Icc_of_mem_Icc {r ρ : ℝ} (hr0 : 0 < r)
    (hρ : ρ ∈ Set.Icc r r⁻¹) : ρ⁻¹ ∈ Set.Icc r r⁻¹ := by
  have hρ0 : 0 < ρ := hr0.trans_le hρ.1
  exact ⟨(inv_inv r) ▸ inv_anti₀ hρ0 hρ.2, inv_anti₀ hr0 hρ.1⟩

/-- `openAnnulus r r⁻¹ ⊆ closedAnnulus r r⁻¹`. -/
theorem openAnnulus_symm_subset_closedAnnulus (r : ℝ) :
    openAnnulus r r⁻¹ ⊆ closedAnnulus r r⁻¹ :=
  closedAnnulusAt_zero r r⁻¹ ▸ openAnnulusAt_subset_closedAnnulusAt 0 r r⁻¹

/-- Concentric circle $L^2$ mean
`(2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f ((ρ : ℂ) * Complex.exp ((θ : ℂ) * I))‖ ^ 2`.
-/
@[expose] def radialSqMean (f : ℂ → ℂ) (ρ : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2

/-- Definitional formula for `Complex.radialSqMean`. -/
theorem radialSqMean_def (f : ℂ → ℂ) (ρ : ℝ) :
    radialSqMean f ρ =
      (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 :=
  rfl

/-- `Complex.radialSqMean f ρ` coincides with `Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 ρ`. -/
theorem radialSqMean_eq_circleAverage (f : ℂ → ℂ) (ρ : ℝ) :
    radialSqMean f ρ = Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 ρ := by
  rw [radialSqMean_def, Real.circleAverage_def, smul_eq_mul]
  simp only [circleMap_zero]

/-- Nonnegativity of `Complex.radialSqMean`. -/
theorem radialSqMean_nonneg (f : ℂ → ℂ) (ρ : ℝ) : 0 ≤ radialSqMean f ρ := by
  rw [radialSqMean_def]
  exact mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
    (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _)

@[simp, grind =]
theorem radialSqMean_zero (ρ : ℝ) : radialSqMean (fun _ : ℂ ↦ (0 : ℂ)) ρ = 0 := by
  simp [radialSqMean_def]

@[simp]
theorem radialSqMean_const (c : ℂ) (ρ : ℝ) : radialSqMean (fun _ : ℂ ↦ c) ρ = ‖c‖ ^ 2 := by
  rw [radialSqMean_eq_circleAverage, Real.circleAverage_const]

/-- Concentric circle $L^2$ inner product, conjugate-linear in the first argument (matching
Mathlib's `InnerProductSpace ℂ` convention). -/
@[expose] def radialInnerProd (f g : ℂ → ℂ) (ρ : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      star (f ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
        g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))

/-- Definitional formula for `Complex.radialInnerProd`. -/
theorem radialInnerProd_def (f g : ℂ → ℂ) (ρ : ℝ) :
    radialInnerProd f g ρ =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          star (f ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
            g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := rfl

/-- `Complex.radialInnerProd f g ρ` coincides with
`Real.circleAverage (fun z ↦ star (f z) * g z) 0 ρ`. -/
theorem radialInnerProd_eq_circleAverage (f g : ℂ → ℂ) (ρ : ℝ) :
    radialInnerProd f g ρ = Real.circleAverage (fun z ↦ star (f z) * g z) 0 ρ := by
  rw [radialInnerProd_def, Real.circleAverage_def, Complex.real_smul]
  simp only [circleMap_zero, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]

/-- Diagonal values of `radialInnerProd` recover `radialSqMean`. -/
@[simp]
theorem radialInnerProd_self (f : ℂ → ℂ) (ρ : ℝ) :
    radialInnerProd f f ρ = (radialSqMean f ρ : ℂ) := by
  rw [radialInnerProd_def, radialSqMean_def]
  have hint :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
          star (f ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
            f ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
        ((∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖f ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  rw [hint]
  push_cast
  ring

/-- The symmetric Laurent weight `r ^ (2 * k) + r⁻¹ ^ (2 * k)` (`k : ℤ`). -/
@[expose] def annulusWeight (r : ℝ) (k : ℤ) : ℝ := r ^ (2 * k) + r⁻¹ ^ (2 * k)

/-- Definitional formula for `Complex.annulusWeight`. -/
theorem annulusWeight_def (r : ℝ) (k : ℤ) :
    annulusWeight r k = r ^ (2 * k) + r⁻¹ ^ (2 * k) := rfl

/-- Equivalence with `r ^ (2 * k) + r ^ (-2 * k)`. -/
theorem annulusWeight_eq_zpow_add_neg (r : ℝ) (k : ℤ) :
    annulusWeight r k = r ^ (2 * k) + r ^ (-2 * k) := by
  rw [annulusWeight_def, inv_zpow', show -(2 * k) = -2 * k by ring]

@[simp, grind =]
theorem annulusWeight_neg (r : ℝ) (k : ℤ) :
    annulusWeight r (-k) = annulusWeight r k := by
  rw [annulusWeight_eq_zpow_add_neg, annulusWeight_eq_zpow_add_neg,
    show 2 * -k = -2 * k by ring, show -2 * -k = 2 * k by ring, add_comm]

@[simp, grind =]
theorem annulusWeight_zero (r : ℝ) : annulusWeight r 0 = 2 := by
  simp only [annulusWeight_def, mul_zero, zpow_zero]; norm_num

/-- Positivity of `annulusWeight r k` for `0 < r`. -/
theorem annulusWeight_pos {r : ℝ} (hr : 0 < r) (k : ℤ) : 0 < annulusWeight r k :=
  add_pos (zpow_pos hr _) (zpow_pos (inv_pos.mpr hr) _)

/-- Positivity of `Real.sqrt (annulusWeight r k)` for `0 < r`. -/
theorem sqrt_annulusWeight_pos {r : ℝ} (hr : 0 < r) (k : ℤ) :
    0 < Real.sqrt (annulusWeight r k) :=
  Real.sqrt_pos.mpr (annulusWeight_pos hr k)

/-- For `0 < r`, `2 ≤ annulusWeight r k` for every `k : ℤ`. -/
theorem two_le_annulusWeight {r : ℝ} (hr : 0 < r) (k : ℤ) : 2 ≤ annulusWeight r k := by
  rw [annulusWeight_eq_zpow_add_neg, show (-2 * k : ℤ) = -(2 * k) by ring, zpow_neg]
  set x : ℝ := r ^ (2 * k)
  have hx : 0 < x := zpow_pos hr _
  rw [← sub_nonneg, show x + x⁻¹ - 2 = (x - 1) ^ 2 / x by field_simp; ring]
  exact div_nonneg (sq_nonneg _) hx.le

/-- For `0 < r` and `k : ℤ`, `r ^ (-2 * |k|) ≤ annulusWeight r k`. -/
theorem zpow_neg_two_abs_le_annulusWeight {r : ℝ} (hr : 0 < r) (k : ℤ) :
    r ^ (-2 * |k|) ≤ annulusWeight r k := by
  rw [annulusWeight_eq_zpow_add_neg]
  rcases le_or_gt 0 k with hk | hk
  · rw [abs_of_nonneg hk]
    exact le_add_of_nonneg_left (zpow_pos hr _).le
  · rw [abs_of_neg hk, show -2 * -k = 2 * k by ring]
    exact le_add_of_nonneg_right (zpow_pos hr _).le

/-- Antitonicity of `ρ ↦ annulusWeight ρ k` on `(0, 1]`. -/
theorem annulusWeight_antitone {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (h₁₂ : ρ₁ ≤ ρ₂)
    (hρ₂ : ρ₂ ≤ 1) (k : ℤ) : annulusWeight ρ₂ k ≤ annulusWeight ρ₁ k := by
  wlog hk : 0 ≤ k generalizing k
  · rw [← annulusWeight_neg ρ₂ k, ← annulusWeight_neg ρ₁ k]
    exact this (-k) (by omega)
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  have hpow1 : 0 < ρ₁ ^ (2 * n) := pow_pos hρ₁ _
  have hpow2 : 0 < ρ₂ ^ (2 * n) := pow_pos (hρ₁.trans_le h₁₂) _
  have hle : ρ₁ ^ (2 * n) ≤ ρ₂ ^ (2 * n) := pow_le_pow_left₀ hρ₁.le h₁₂ _
  have hle1 : ρ₂ ^ (2 * n) ≤ 1 := pow_le_one₀ (hρ₁.trans_le h₁₂).le hρ₂
  set a : ℝ := ρ₁ ^ (2 * n)
  set b : ℝ := ρ₂ ^ (2 * n)
  rw [annulusWeight_eq_zpow_add_neg, annulusWeight_eq_zpow_add_neg,
    show (2 * (n : ℤ) : ℤ) = ((2 * n : ℕ) : ℤ) by push_cast; ring,
    show (-2 * (n : ℤ) : ℤ) = -((2 * n : ℕ) : ℤ) by push_cast; ring,
    zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  change b + b⁻¹ ≤ a + a⁻¹
  rw [← sub_nonneg, show a + a⁻¹ - (b + b⁻¹) = (b - a) * (1 - a * b) / (a * b) by
    field_simp; ring]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (by nlinarith)))
    (mul_pos hpow1 hpow2).le

end CircleMeansAndWeights

/-! ### Section 2: Laurent Expansion and Circle Parseval on $A_r$ -/

section LaurentAndParseval

/-- Any function holomorphic on `openAnnulus r r⁻¹` (`0 < r < 1`) admits a convergent Laurent
series on `openAnnulus r r⁻¹` with coefficients `TauCeti.circleLaurentCoeff f 0 1`. -/
theorem hasLaurentSeriesOnAnnulus_of_differentiableOn {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (openAnnulus r r⁻¹)) :
    TauCeti.HasLaurentSeriesOnAnnulus f (TauCeti.circleLaurentCoeff f 0 1) 0 r
      (ENNReal.ofReal r⁻¹) := by
  have hf' : DifferentiableOn ℂ f (eball (0 : ℂ) (ENNReal.ofReal r⁻¹) \ closedBall 0 r) := by
    rwa [← openAnnulus_symm_eq_eball_diff_closedBall hr0]
  have h1 : (1 : ℝ) < r⁻¹ := (one_lt_inv₀ hr0).mpr hr1
  have hlt : ENNReal.ofReal 1 < ENNReal.ofReal r⁻¹ :=
    (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hr0)).mpr h1
  exact hf'.hasLaurentSeriesOnAnnulus hr0.le hr1 hlt

/-- On `openAnnulus r r⁻¹` (`0 < r < 1`), `TauCeti.circleLaurentCoeff f 0 ρ` is independent of the
interior radius `ρ ∈ (r, r⁻¹)`. -/
theorem circleLaurentCoeff_eq_one_of_differentiableOn {r ρ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (openAnnulus r r⁻¹))
    (hρ1 : r < ρ) (hρ2 : ρ < r⁻¹) (k : ℤ) :
    TauCeti.circleLaurentCoeff f 0 ρ k = TauCeti.circleLaurentCoeff f 0 1 k :=
  (hasLaurentSeriesOnAnnulus_of_differentiableOn hr0 hr1 hf).circleLaurentCoeff_eq hρ1
    ((ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hr0)).mpr hρ2) k

private lemma radialSqMean_eq_haar {f : ℂ → ℂ} (ρ : ℝ) :
    radialSqMean f ρ =
      ∫ t : AddCircle (1 : ℝ), ‖f ((ρ : ℂ) * (AddCircle.toCircle t : ℂ))‖ ^ 2
        ∂AddCircle.haarAddCircle := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [radialSqMean_eq_circleAverage]
  simpa only [add_zero] using
    (AddCircle.integral_haarAddCircle_comp_toCircle (T := (1 : ℝ))
      (fun z ↦ ‖f z‖ ^ 2) 0 ρ).symm

private lemma toCircle_zpow_eq_fourier (t : AddCircle (1 : ℝ)) (k : ℤ) :
    (AddCircle.toCircle t : ℂ) ^ k = AddCircle.fourier (T := (1 : ℝ)) k t := by
  induction t using QuotientAddGroup.induction_on with
  | H x =>
    rw [AddCircle.fourier_coe_apply, AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one,
      ← exp_intCast_mul]
    congr 1; push_cast; ring

/-- **Circle Parseval identity on $A_r$**: for any `f` holomorphic on `openAnnulus r r⁻¹`
(`0 < r < 1`) and any interior radius `ρ ∈ (r, r⁻¹)`,
`HasSum (fun k : ℤ ↦ ‖TauCeti.circleLaurentCoeff f 0 1 k‖ ^ 2 * ρ ^ (2 * k)) (radialSqMean f ρ)`.
-/
theorem hasSum_radialSqMean_of_differentiableOn {r ρ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (openAnnulus r r⁻¹))
    (hρ1 : r < ρ) (hρ2 : ρ < r⁻¹) :
    HasSum (fun k : ℤ ↦ ‖TauCeti.circleLaurentCoeff f 0 1 k‖ ^ 2 * ρ ^ (2 * k))
      (radialSqMean f ρ) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hρ0 : 0 < ρ := hr0.trans hρ1
  set a : ℤ → ℂ := TauCeti.circleLaurentCoeff f 0 1
  have hla := hasLaurentSeriesOnAnnulus_of_differentiableOn hr0 hr1 hf
  let g : AddCircle (1 : ℝ) → ℂ := fun t ↦ f ((ρ : ℂ) * (AddCircle.toCircle t : ℂ))
  have hg_cont : Continuous g := by
    refine hf.continuousOn.comp_continuous
      (continuous_const.mul (continuous_subtypeVal.comp AddCircle.continuous_toCircle)) fun t ↦ ?_
    rw [mem_openAnnulus, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le,
      Circle.norm_coe, mul_one]
    exact ⟨hρ1, hρ2⟩
  have hg_hasSum : ∀ t : AddCircle (1 : ℝ),
      HasSum (fun k : ℤ ↦ AddCircle.fourier (T := (1 : ℝ)) k t • ((ρ : ℂ) ^ k * a k)) (g t) :=
        fun t ↦ by
    have hmem : (ρ : ℂ) * (AddCircle.toCircle t : ℂ) ∈
        eball (0 : ℂ) (ENNReal.ofReal r⁻¹) \ closedBall 0 r := by
      rw [← openAnnulus_symm_eq_eball_diff_closedBall hr0, mem_openAnnulus, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hρ0.le, Circle.norm_coe, mul_one]
      exact ⟨hρ1, hρ2⟩
    refine (hla.hasSum hmem).congr_fun fun k ↦ ?_
    rw [sub_zero, smul_eq_mul, smul_eq_mul, mul_zpow, toCircle_zpow_eq_fourier]
    dsimp only [a]
    ring
  have hg_coeff : AddCircle.fourierCoeff g = fun k : ℤ ↦ (ρ : ℂ) ^ k * a k :=
    AddCircle.fourierCoeff_eq_of_hasSum hg_hasSum
  let gC : C(AddCircle (1 : ℝ), ℂ) := ⟨g, hg_cont⟩
  let gLp : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) :=
    ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ gC
  have hparseval := AddCircle.hasSum_sq_fourierCoeff gLp
  have hcoeff_lp : ∀ k : ℤ, AddCircle.fourierCoeff gLp k = (ρ : ℂ) ^ k * a k := fun k ↦ by
    rw [AddCircle.fourierCoeff_toLp, show (⇑gC : AddCircle (1 : ℝ) → ℂ) = g from rfl, hg_coeff]
  have hrhs : ∫ t : AddCircle (1 : ℝ), ‖gLp t‖ ^ 2 ∂AddCircle.haarAddCircle =
      radialSqMean f ρ := by
    rw [radialSqMean_eq_haar ρ]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle gC]
      with t ht
    rw [ht]; rfl
  rw [hrhs] at hparseval
  refine hparseval.congr_fun fun k ↦ ?_
  rw [hcoeff_lp, norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hρ0.le, mul_pow,
    mul_comm, ← zpow_natCast (ρ ^ k) 2, ← zpow_mul]
  congr 2; push_cast; ring

/-- Symmetric radial $L^2$ Parseval identity on `(r, 1]` for holomorphic functions on
`openAnnulus r r⁻¹`. -/
theorem hasSum_radialSqMean_add_inv_of_differentiableOn {r ρ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (openAnnulus r r⁻¹)) (hρ : ρ ∈ Set.Ioc r 1) :
    HasSum (fun k : ℤ ↦ ‖TauCeti.circleLaurentCoeff f 0 1 k‖ ^ 2 * annulusWeight ρ k)
      (radialSqMean f ρ + radialSqMean f ρ⁻¹) := by
  have hρ_inv := inv_mem_Ioo_of_mem_Ioc hr0 hr1 hρ
  have h1 := hasSum_radialSqMean_of_differentiableOn hr0 hr1 hf hρ.1
    (hρ.2.trans_lt ((one_lt_inv₀ hr0).mpr hr1))
  have h2 := hasSum_radialSqMean_of_differentiableOn hr0 hr1 hf hρ_inv.1 hρ_inv.2
  refine (h1.add h2).congr_fun fun k ↦ ?_
  rw [annulusWeight_def, mul_add]

private lemma tendsto_finset_annulusWeight {r : ℝ} (hr0 : 0 < r) (a : ℤ → ℂ) (s : Finset ℤ) :
    ContinuousAt (fun ρ : ℝ ↦ ∑ k ∈ s, ‖a k‖ ^ 2 * annulusWeight ρ k) r := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuousAt_const
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    have hterm : ContinuousAt (fun ρ : ℝ ↦ ‖a k‖ ^ 2 * annulusWeight ρ k) r :=
      continuousAt_const.mul ((continuousAt_id.zpow₀ _ (Or.inl hr0.ne')).add
        ((continuousAt_id.inv₀ hr0.ne').zpow₀ _ (Or.inl (inv_ne_zero hr0.ne'))))
    exact hterm.add ih

/-- Uniform boundedness of `radialSqMean f ρ + radialSqMean f ρ⁻¹` on `Set.Ioc r 1` is equivalent
to summability of `‖TauCeti.circleLaurentCoeff f 0 1 k‖ ^ 2 * annulusWeight r k` over `ℤ`. -/
theorem summable_annulusWeight_mul_norm_sq_iff {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (openAnnulus r r⁻¹)) :
    (∃ M : ℝ, ∀ ρ ∈ Set.Ioc r 1, radialSqMean f ρ + radialSqMean f ρ⁻¹ ≤ M) ↔
      Summable (fun k : ℤ ↦ ‖TauCeti.circleLaurentCoeff f 0 1 k‖ ^ 2 * annulusWeight r k) := by
  set a : ℤ → ℂ := TauCeti.circleLaurentCoeff f 0 1
  refine ⟨fun ⟨M, hM⟩ ↦ ?_, fun hs ↦ ?_⟩
  · refine summable_of_sum_le (c := M) (fun k ↦
      mul_nonneg (sq_nonneg _) (annulusWeight_pos hr0 k).le) fun s ↦ ?_
    have hlim : Tendsto (fun ρ : ℝ ↦ ∑ k ∈ s, ‖a k‖ ^ 2 * annulusWeight ρ k)
        (𝓝[>] r) (𝓝 (∑ k ∈ s, ‖a k‖ ^ 2 * annulusWeight r k)) :=
      (tendsto_finset_annulusWeight hr0 a s).tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioc_mem_nhdsGT hr1] with ρ hρ
    have hsum := hasSum_radialSqMean_add_inv_of_differentiableOn hr0 hr1 hf hρ
    have hle : ∑ k ∈ s, ‖a k‖ ^ 2 * annulusWeight ρ k ≤ radialSqMean f ρ + radialSqMean f ρ⁻¹ := by
      rw [← hsum.tsum_eq]
      exact hsum.summable.sum_le_tsum s fun k _ ↦
        mul_nonneg (sq_nonneg _) (annulusWeight_pos (hr0.trans hρ.1) k).le
    exact hle.trans (hM ρ hρ)
  · refine ⟨∑' k : ℤ, ‖a k‖ ^ 2 * annulusWeight r k, fun ρ hρ ↦ ?_⟩
    have hsum := hasSum_radialSqMean_add_inv_of_differentiableOn hr0 hr1 hf hρ
    rw [← hsum.tsum_eq]
    exact hsum.summable.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_left
      (annulusWeight_antitone hr0 hρ.1.le hρ.2 k) (sq_nonneg _)) hs

/-- Any radial bound `M` on `Set.Ioc r 1` also bounds
`∑' k : ℤ, ‖TauCeti.circleLaurentCoeff f 0 1 k‖ ^ 2 * annulusWeight r k`. -/
theorem tsum_annulusWeight_mul_norm_sq_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (openAnnulus r r⁻¹))
    {M : ℝ} (hM : ∀ ρ ∈ Set.Ioc r 1, radialSqMean f ρ + radialSqMean f ρ⁻¹ ≤ M) :
    ∑' k : ℤ, ‖TauCeti.circleLaurentCoeff f 0 1 k‖ ^ 2 * annulusWeight r k ≤ M := by
  have hs := (summable_annulusWeight_mul_norm_sq_iff hr0 hr1 hf).mp ⟨M, hM⟩
  refine hs.tsum_le_of_sum_le fun s ↦ ?_
  have hlim : Tendsto
      (fun ρ : ℝ ↦ ∑ k ∈ s, ‖TauCeti.circleLaurentCoeff f 0 1 k‖ ^ 2 * annulusWeight ρ k)
      (𝓝[>] r)
      (𝓝 (∑ k ∈ s, ‖TauCeti.circleLaurentCoeff f 0 1 k‖ ^ 2 * annulusWeight r k)) :=
    (tendsto_finset_annulusWeight hr0 (TauCeti.circleLaurentCoeff f 0 1) s).tendsto.mono_left
      nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioc_mem_nhdsGT hr1] with ρ hρ
  have hsum := hasSum_radialSqMean_add_inv_of_differentiableOn hr0 hr1 hf hρ
  have hle : ∑ k ∈ s, ‖TauCeti.circleLaurentCoeff f 0 1 k‖ ^ 2 * annulusWeight ρ k ≤
      radialSqMean f ρ + radialSqMean f ρ⁻¹ := by
    rw [← hsum.tsum_eq]
    exact hsum.summable.sum_le_tsum s fun k _ ↦
      mul_nonneg (sq_nonneg _) (annulusWeight_pos (hr0.trans hρ.1) k).le
  exact hle.trans (hM ρ hρ)

/-- Elementary domination `r ^ |k| * q ^ k ≤ (max (r * q) (r / q)) ^ |k|` for `0 < r, q`. -/
theorem zpow_abs_mul_zpow_le {r q : ℝ} (hr : 0 < r) (hq1 : r * q ≤ max (r * q) (r / q))
    (hq2 : r / q ≤ max (r * q) (r / q)) (hq_pos : 0 < q) (k : ℤ) :
    r ^ |k| * q ^ k ≤ (max (r * q) (r / q)) ^ |k| := by
  rcases le_or_gt 0 k with hk | hk
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [abs_of_nonneg (Int.natCast_nonneg n), zpow_natCast, zpow_natCast, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hr.le hq_pos.le) hq1 n
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -k)
    have hkn : k = -(n : ℤ) := by omega
    rw [hkn, abs_neg, abs_of_nonneg (Int.natCast_nonneg n), zpow_neg, zpow_natCast, zpow_natCast,
      ← div_eq_mul_inv, ← div_pow]
    exact pow_le_pow_left₀ (div_nonneg hr.le hq_pos.le) hq2 n

/-- Geometric summability of `k ↦ q ^ (2 * |k|)` over `ℤ` for `0 ≤ q < 1`. -/
theorem summable_zpow_two_abs {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun k : ℤ ↦ q ^ (2 * |k|)) := by
  have hq2 : q ^ 2 < 1 := by nlinarith
  have hnat : Summable (fun n : ℕ ↦ (q ^ 2) ^ n) :=
    summable_geometric_of_lt_one (sq_nonneg q) hq2
  refine Summable.of_nat_of_neg_add_one ?_ ?_
  · refine hnat.congr fun n ↦ ?_
    rw [abs_of_nonneg (Int.natCast_nonneg n), show (2 * (n : ℤ) : ℤ) = ((2 * n : ℕ) : ℤ) by
      push_cast; ring, zpow_natCast, pow_mul]
  · refine ((summable_nat_add_iff 1).mpr hnat).congr fun n ↦ ?_
    have hneg : |-((n : ℤ) + 1)| = ((n + 1 : ℕ) : ℤ) := by
      rw [abs_neg, abs_of_nonneg (by positivity)]; push_cast; ring
    rw [hneg, show (2 * ((n + 1 : ℕ) : ℤ) : ℤ) = ((2 * (n + 1) : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, pow_mul]

/-- Any sequence `a : ℤ → ℂ` with `Summable (fun k ↦ ‖a k‖ ^ 2 * annulusWeight r k)` (`0 < r < 1`)
defines a convergent Laurent series on `openAnnulus r r⁻¹`. -/
theorem hasLaurentSeriesOnAnnulus_of_summable_annulusWeight {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {a : ℤ → ℂ} (hs : Summable (fun k : ℤ ↦ ‖a k‖ ^ 2 * annulusWeight r k)) :
    TauCeti.HasLaurentSeriesOnAnnulus (fun z ↦ ∑' k : ℤ, z ^ k * a k) a 0 r
      (ENNReal.ofReal r⁻¹) := by
  refine ⟨hr0.le, (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hr0)).mpr
    (lt_trans hr1 ((one_lt_inv₀ hr0).mpr hr1)), fun {w} hw ↦ ?_⟩
  rw [← openAnnulus_symm_eq_eball_diff_closedBall hr0, mem_openAnnulus] at hw
  have hw0 : 0 < ‖w‖ := hr0.trans hw.1
  set q : ℝ := max (r * ‖w‖) (r / ‖w‖)
  have hq0 : 0 < q := lt_max_of_lt_left (mul_pos hr0 hw0)
  have hrw : r * ‖w‖ < 1 := by
    have hmul : r * ‖w‖ < r * r⁻¹ := mul_lt_mul_of_pos_left hw.2 hr0
    rwa [mul_inv_cancel₀ hr0.ne'] at hmul
  have hq1 : q < 1 := max_lt hrw ((div_lt_one hw0).mpr hw.1)
  have hmaj : Summable (fun k : ℤ ↦ (‖a k‖ ^ 2 * annulusWeight r k + q ^ (2 * |k|)) / 2) :=
    (hs.add (summable_zpow_two_abs hq0.le hq1)).div_const 2
  refine (Summable.of_norm_bounded hmaj fun k ↦ ?_).hasSum.congr_fun fun k ↦ by
    rw [sub_zero, smul_eq_mul]
  rw [norm_mul, norm_zpow]
  have h1 : ‖w‖ ^ k * ‖a k‖ = (‖a k‖ * r ^ (-|k|)) * (r ^ |k| * ‖w‖ ^ k) := by
    rw [zpow_neg]
    field_simp [zpow_ne_zero _ hr0.ne']
  have h2 : ‖a k‖ * r ^ (-|k|) * (r ^ |k| * ‖w‖ ^ k) ≤ (‖a k‖ * r ^ (-|k|)) * q ^ |k| :=
    mul_le_mul_of_nonneg_left (zpow_abs_mul_zpow_le hr0 (le_max_left _ _) (le_max_right _ _)
      hw0 k) (mul_nonneg (norm_nonneg _) (zpow_nonneg hr0.le _))
  have h3 : 2 * ((‖a k‖ * r ^ (-|k|)) * q ^ |k|) ≤
      (‖a k‖ * r ^ (-|k|)) ^ 2 + (q ^ |k|) ^ 2 := by
    rw [← mul_assoc]
    exact two_mul_le_add_sq _ _
  have h4 : (‖a k‖ * r ^ (-|k|)) ^ 2 ≤ ‖a k‖ ^ 2 * annulusWeight r k := by
    rw [mul_pow, ← zpow_natCast (r ^ (-|k|)) 2, ← zpow_mul,
      show -|k| * (2 : ℕ) = -2 * |k| by push_cast; ring]
    exact mul_le_mul_of_nonneg_left (zpow_neg_two_abs_le_annulusWeight hr0 k) (sq_nonneg _)
  have h5 : (q ^ |k|) ^ 2 = q ^ (2 * |k|) := by
    rw [← zpow_natCast (q ^ |k|) 2, ← zpow_mul]
    congr 1; push_cast; ring
  rw [h1]
  linarith

end LaurentAndParseval

/-! ### Section 3: The Annular Hardy–Hilbert Space `AnnulusHardySpace` -/

/-- The annular Hardy–Hilbert space $H^2(A_r)$ of holomorphic functions on
`Complex.openAnnulus r r⁻¹` (normalized to `0` outside `openAnnulus r r⁻¹`) whose concentric
radial $L^2$ circle means remain uniformly bounded on `Set.Ioc r 1`. When $r \notin (0, 1)$,
`openAnnulus r r⁻¹ = ∅` and the space reduces to `{0}`. -/
structure AnnulusHardySpace (r : ℝ) where
  /-- The underlying function `ℂ → ℂ`, vanishing outside `Complex.openAnnulus r r⁻¹`. -/
  toFun : ℂ → ℂ
  /-- Holomorphicity on `Complex.openAnnulus r r⁻¹`. -/
  differentiableOn' : DifferentiableOn ℂ toFun (openAnnulus r r⁻¹)
  /-- Normalization to `0` outside `Complex.openAnnulus r r⁻¹`. -/
  eq_zero_of_notMem' : ∀ z, z ∉ openAnnulus r r⁻¹ → toFun z = 0
  /-- Uniform boundedness of symmetric radial $L^2$ circle means on `Set.Ioc r 1`. -/
  bdd_radialMean' : ∃ M : ℝ, ∀ ρ ∈ Set.Ioc r 1, radialSqMean toFun ρ + radialSqMean toFun ρ⁻¹ ≤ M

namespace AnnulusHardySpace

section BasicAPI

variable {r : ℝ}

/-- `FunLike` instance viewing an element of `AnnulusHardySpace r` as a function `ℂ → ℂ`. -/
instance instFunLike : FunLike (AnnulusHardySpace r) ℂ ℂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

@[simp, grind =]
theorem coe_mk (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (openAnnulus r r⁻¹))
    (h0 : ∀ z, z ∉ openAnnulus r r⁻¹ → f z = 0)
    (hb : ∃ M : ℝ, ∀ ρ ∈ Set.Ioc r 1, radialSqMean f ρ + radialSqMean f ρ⁻¹ ≤ M) (z : ℂ) :
    (⟨f, hf, h0, hb⟩ : AnnulusHardySpace r) z = f z := rfl

/-- Every element of `AnnulusHardySpace r` is holomorphic on `Complex.openAnnulus r r⁻¹`. -/
theorem differentiableOn (f : AnnulusHardySpace r) :
    DifferentiableOn ℂ f (openAnnulus r r⁻¹) := f.differentiableOn'

/-- Every element of `AnnulusHardySpace r` is continuous on `Complex.openAnnulus r r⁻¹`. -/
theorem continuousOn (f : AnnulusHardySpace r) :
    ContinuousOn f (openAnnulus r r⁻¹) := f.differentiableOn.continuousOn

/-- Every element of `AnnulusHardySpace r` is analytic at any point of `openAnnulus r r⁻¹`. -/
theorem analyticAt (f : AnnulusHardySpace r) {z : ℂ} (hz : z ∈ openAnnulus r r⁻¹) :
    AnalyticAt ℂ f z := f.differentiableOn.analyticAt ((isOpen_openAnnulus r r⁻¹).mem_nhds hz)

/-- Every element of `AnnulusHardySpace r` vanishes outside `Complex.openAnnulus r r⁻¹`. -/
@[simp, grind =]
theorem eq_zero_of_notMem (f : AnnulusHardySpace r) {z : ℂ} (hz : z ∉ openAnnulus r r⁻¹) :
    f z = 0 := f.eq_zero_of_notMem' z hz

/-- Every element of `AnnulusHardySpace r` has uniformly bounded radial $L^2$ means on
`Set.Ioc r 1`. -/
theorem bdd_radialMean (f : AnnulusHardySpace r) :
    ∃ M : ℝ, ∀ ρ ∈ Set.Ioc r 1, radialSqMean f ρ + radialSqMean f ρ⁻¹ ≤ M := f.bdd_radialMean'

/-- Two elements of `AnnulusHardySpace r` coincide if and only if they agree on
`Complex.openAnnulus r r⁻¹`. -/
@[ext]
theorem ext {f g : AnnulusHardySpace r} (h : ∀ z ∈ openAnnulus r r⁻¹, f z = g z) : f = g := by
  refine DFunLike.ext f g fun z ↦ ?_
  by_cases hz : z ∈ openAnnulus r r⁻¹
  · exact h z hz
  · rw [f.eq_zero_of_notMem hz, g.eq_zero_of_notMem hz]

/-- When `¬ (0 < r ∧ r < 1)`, `AnnulusHardySpace r` is a `Subsingleton` (`{0}`). -/
theorem subsingleton_of_not_mem_Ioo (hr : ¬ (0 < r ∧ r < 1)) :
    Subsingleton (AnnulusHardySpace r) := ⟨fun f g ↦ by
  ext z hz
  rw [openAnnulus_symm_eq_empty hr] at hz
  exact False.elim (Set.notMem_empty z hz)⟩

private lemma radialSqMean_congr_openAnnulus {f g : ℂ → ℂ} {r ρ : ℝ} (hρ0 : 0 < ρ)
    (hrρ : r < ρ) (hρinv : ρ < r⁻¹) (hfg : Set.EqOn f g (openAnnulus r r⁻¹)) :
    radialSqMean f ρ = radialSqMean g ρ := by
  rw [radialSqMean_eq_circleAverage, radialSqMean_eq_circleAverage]
  refine Real.circleAverage_congr_sphere fun z hz ↦ ?_
  rw [abs_of_pos hρ0] at hz
  rw [hfg (sphere_subset_openAnnulus_symm hrρ hρinv hz)]

/-- Congruence of the symmetric radial $L^2$ mean sum `radialSqMean f ρ + radialSqMean f ρ⁻¹`
for functions agreeing on `openAnnulus r r⁻¹`. -/
theorem radialSqMean_add_inv_congr_openAnnulus {f g : ℂ → ℂ} {r ρ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hρ : ρ ∈ Set.Ioc r 1)
    (hfg : Set.EqOn f g (openAnnulus r r⁻¹)) :
    radialSqMean f ρ + radialSqMean f ρ⁻¹ = radialSqMean g ρ + radialSqMean g ρ⁻¹ := by
  have hρ0 : 0 < ρ := hr0.trans hρ.1
  have hρ_inv := inv_mem_Ioo_of_mem_Ioc hr0 hr1 hρ
  rw [radialSqMean_congr_openAnnulus hρ0 hρ.1 (hρ.2.trans_lt ((one_lt_inv₀ hr0).mpr hr1)) hfg,
    radialSqMean_congr_openAnnulus (inv_pos.mpr hρ0) hρ_inv.1 hρ_inv.2 hfg]

/-- Construct an element of `AnnulusHardySpace r` from any function holomorphic on
`openAnnulus r r⁻¹` with uniformly bounded concentric radial $L^2$ means on `Set.Ioc r 1`. -/
def mkOfDifferentiableOn (r : ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (openAnnulus r r⁻¹))
    (hb : ∃ M : ℝ, ∀ ρ ∈ Set.Ioc r 1, radialSqMean f ρ + radialSqMean f ρ⁻¹ ≤ M) :
    AnnulusHardySpace r where
  toFun := (openAnnulus r r⁻¹).indicator f
  differentiableOn' := hf.congr fun _ hz ↦ indicator_of_mem hz f
  eq_zero_of_notMem' _ hz := indicator_of_notMem hz f
  bdd_radialMean' := by
    obtain ⟨M, hM⟩ := hb
    refine ⟨max M 0, fun ρ hρ ↦ ?_⟩
    rcases le_or_gt r 0 with hr0 | hr0
    · have hemp : openAnnulus r r⁻¹ = ∅ := openAnnulus_symm_eq_empty fun h ↦ hr0.not_gt h.1
      simp only [hemp, Set.indicator_empty]
      change radialSqMean (fun _ ↦ (0 : ℂ)) ρ + radialSqMean (fun _ ↦ (0 : ℂ)) ρ⁻¹ ≤ max M 0
      simp
    · have hr1 : r < 1 := hρ.1.trans_le hρ.2
      rw [radialSqMean_add_inv_congr_openAnnulus hr0 hr1 hρ (fun _ hz ↦ indicator_of_mem hz f)]
      exact (hM ρ hρ).trans (le_max_left M 0)

/-- Definitional formula for `AnnulusHardySpace.mkOfDifferentiableOn`. -/
theorem mkOfDifferentiableOn_def (r : ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (openAnnulus r r⁻¹))
    (hb : ∃ M : ℝ, ∀ ρ ∈ Set.Ioc r 1, radialSqMean f ρ + radialSqMean f ρ⁻¹ ≤ M) (z : ℂ) :
    mkOfDifferentiableOn r f hf hb z = (openAnnulus r r⁻¹).indicator f z := by
  rfl

@[simp, grind =]
theorem mkOfDifferentiableOn_apply_of_mem (r : ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (openAnnulus r r⁻¹))
    (hb : ∃ M : ℝ, ∀ ρ ∈ Set.Ioc r 1, radialSqMean f ρ + radialSqMean f ρ⁻¹ ≤ M)
    {z : ℂ} (hz : z ∈ openAnnulus r r⁻¹) :
    mkOfDifferentiableOn r f hf hb z = f z := by
  exact indicator_of_mem hz f

@[grind =]
theorem mkOfDifferentiableOn_apply_of_notMem (r : ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (openAnnulus r r⁻¹))
    (hb : ∃ M : ℝ, ∀ ρ ∈ Set.Ioc r 1, radialSqMean f ρ + radialSqMean f ρ⁻¹ ≤ M)
    {z : ℂ} (hz : z ∉ openAnnulus r r⁻¹) :
    mkOfDifferentiableOn r f hf hb z = 0 := by
  exact indicator_of_notMem hz f

private lemma circleIntegrable_norm_sq_of_differentiableOn {r ρ : ℝ} (hr0 : 0 < r)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (openAnnulus r r⁻¹))
    (hρ1 : r < ρ) (hρ2 : ρ < r⁻¹) :
    CircleIntegrable (fun z ↦ ‖f z‖ ^ 2) 0 ρ := by
  have hρ0 : 0 < ρ := hr0.trans hρ1
  have hcont : ContinuousOn (fun z ↦ ‖f z‖ ^ 2) (sphere 0 ρ) :=
    (hf.continuousOn.mono (sphere_subset_openAnnulus_symm hρ1 hρ2)).norm.pow 2
  exact hcont.circleIntegrable hρ0.le

private lemma radialSqMean_add_le {f g : ℂ → ℂ} {r ρ : ℝ} (hr0 : 0 < r)
    (hf : DifferentiableOn ℂ f (openAnnulus r r⁻¹))
    (hg : DifferentiableOn ℂ g (openAnnulus r r⁻¹))
    (hρ1 : r < ρ) (hρ2 : ρ < r⁻¹) :
    radialSqMean (f + g) ρ ≤ 2 * (radialSqMean f ρ + radialSqMean g ρ) := by
  rw [radialSqMean_eq_circleAverage, radialSqMean_eq_circleAverage, radialSqMean_eq_circleAverage]
  have hif := circleIntegrable_norm_sq_of_differentiableOn hr0 hf hρ1 hρ2
  have hig := circleIntegrable_norm_sq_of_differentiableOn hr0 hg hρ1 hρ2
  have hifg := circleIntegrable_norm_sq_of_differentiableOn hr0 (hf.add hg) hρ1 hρ2
  have hsum : CircleIntegrable (fun z ↦ 2 * (‖f z‖ ^ 2 + ‖g z‖ ^ 2)) 0 ρ :=
    (hif.add hig).const_mul 2
  have hmono : Real.circleAverage (fun z ↦ ‖f z + g z‖ ^ 2) 0 ρ ≤
      Real.circleAverage (fun z ↦ 2 * (‖f z‖ ^ 2 + ‖g z‖ ^ 2)) 0 ρ := by
    refine Real.circleAverage_mono hifg hsum fun z _ ↦ ?_
    have htri := norm_add_le (f z) (g z)
    nlinarith [sq_nonneg (‖f z‖ - ‖g z‖), norm_nonneg (f z + g z)]
  refine hmono.trans_eq ?_
  rw [Real.circleAverage_def, Real.circleAverage_def, Real.circleAverage_def]
  simp only [smul_eq_mul, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_add hif hig]
  ring

/-- Uniform boundedness of symmetric radial $L^2$ means is preserved under addition in
`AnnulusHardySpace r`. -/
theorem bdd_radialMean_add (f g : AnnulusHardySpace r) :
    ∃ M : ℝ, ∀ ρ ∈ Set.Ioc r 1, radialSqMean (f + g) ρ + radialSqMean (f + g) ρ⁻¹ ≤ M := by
  obtain ⟨Mf, hMf⟩ := f.bdd_radialMean
  obtain ⟨Mg, hMg⟩ := g.bdd_radialMean
  refine ⟨2 * (max Mf 0 + max Mg 0), fun ρ hρ ↦ ?_⟩
  rcases le_or_gt r 0 with hr0 | hr0
  · have hemp : ¬ (0 < r ∧ r < 1) := fun h ↦ hr0.not_gt h.1
    have hf0 : (f : ℂ → ℂ) = 0 := funext fun z ↦
      f.eq_zero_of_notMem ((openAnnulus_symm_eq_empty hemp).symm ▸ Set.notMem_empty z)
    have hg0 : (g : ℂ → ℂ) = 0 := funext fun z ↦
      g.eq_zero_of_notMem ((openAnnulus_symm_eq_empty hemp).symm ▸ Set.notMem_empty z)
    have hzero : (f + g : ℂ → ℂ) = fun _ ↦ 0 := by funext z; simp [hf0, hg0]
    rw [hzero, radialSqMean_zero, radialSqMean_zero, add_zero]
    positivity
  · have hr1 : r < 1 := hρ.1.trans_le hρ.2
    have hρ_inv := inv_mem_Ioo_of_mem_Ioc hr0 hr1 hρ
    have h1 := radialSqMean_add_le hr0 f.differentiableOn g.differentiableOn
      hρ.1 (hρ.2.trans_lt ((one_lt_inv₀ hr0).mpr hr1))
    have h2 := radialSqMean_add_le hr0 f.differentiableOn g.differentiableOn
      hρ_inv.1 hρ_inv.2
    have hle : radialSqMean (f + g) ρ + radialSqMean (f + g) ρ⁻¹ ≤
        2 * ((radialSqMean f ρ + radialSqMean f ρ⁻¹) +
          (radialSqMean g ρ + radialSqMean g ρ⁻¹)) := by linarith
    exact hle.trans (mul_le_mul_of_nonneg_left
      (add_le_add ((hMf ρ hρ).trans (le_max_left _ _))
        ((hMg ρ hρ).trans (le_max_left _ _))) zero_le_two)

/-- Zero element of `AnnulusHardySpace r`. -/
instance instZero : Zero (AnnulusHardySpace r) where
  zero := ⟨0, differentiableOn_const 0, fun _ _ ↦ rfl, ⟨0, fun ρ _ ↦ by
    change radialSqMean (fun _ ↦ (0 : ℂ)) ρ + radialSqMean (fun _ ↦ (0 : ℂ)) ρ⁻¹ ≤ 0
    simp⟩⟩

/-- Pointwise addition on `AnnulusHardySpace r`. -/
instance instAdd : Add (AnnulusHardySpace r) where
  add f g := ⟨f + g, f.differentiableOn.add g.differentiableOn,
    fun z hz ↦ by simp [f.eq_zero_of_notMem hz, g.eq_zero_of_notMem hz],
    bdd_radialMean_add f g⟩

/-- Pointwise negation on `AnnulusHardySpace r`. -/
instance instNeg : Neg (AnnulusHardySpace r) where
  neg f := ⟨-f, f.differentiableOn.neg, fun z hz ↦ by simp [f.eq_zero_of_notMem hz], by
    obtain ⟨M, hM⟩ := f.bdd_radialMean
    exact ⟨M, fun ρ hρ ↦ by simpa only [radialSqMean_def, Pi.neg_apply, norm_neg] using hM ρ hρ⟩⟩

/-- Pointwise subtraction on `AnnulusHardySpace r`. -/
instance instSub : Sub (AnnulusHardySpace r) where
  sub f g := ⟨f - g, f.differentiableOn.sub g.differentiableOn,
    fun z hz ↦ by simp [f.eq_zero_of_notMem hz, g.eq_zero_of_notMem hz], by
      change ∃ M, ∀ ρ ∈ Set.Ioc r 1,
        radialSqMean ((f : ℂ → ℂ) + ↑(-g)) ρ + radialSqMean ((f : ℂ → ℂ) + ↑(-g)) ρ⁻¹ ≤ M
      exact bdd_radialMean_add f (-g)⟩

/-- Complex scalar multiplication on `AnnulusHardySpace r`. -/
instance instSMulComplex : SMul ℂ (AnnulusHardySpace r) where
  smul c f := ⟨c • (f : ℂ → ℂ), f.differentiableOn.const_smul c,
    fun z hz ↦ by simp [f.eq_zero_of_notMem hz], by
      obtain ⟨M, hM⟩ := f.bdd_radialMean
      refine ⟨‖c‖ ^ 2 * max M 0, fun ρ hρ ↦ ?_⟩
      have hscale : ∀ R : ℝ, radialSqMean (c • (f : ℂ → ℂ)) R =
          ‖c‖ ^ 2 * radialSqMean f R := fun R ↦ by
        rw [radialSqMean_def, radialSqMean_def]
        simp_rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, intervalIntegral.integral_const_mul]
        ring
      rw [hscale ρ, hscale ρ⁻¹, ← mul_add]
      exact mul_le_mul_of_nonneg_left ((hM ρ hρ).trans (le_max_left _ _)) (sq_nonneg _)⟩

@[simp, grind =] theorem zero_apply (z : ℂ) : (0 : AnnulusHardySpace r) z = 0 := rfl

@[simp, grind =] theorem add_apply (f g : AnnulusHardySpace r) (z : ℂ) :
    (f + g) z = f z + g z := rfl

@[simp, grind =] theorem neg_apply (f : AnnulusHardySpace r) (z : ℂ) :
    (-f) z = -f z := rfl

@[simp, grind =] theorem sub_apply (f g : AnnulusHardySpace r) (z : ℂ) :
    (f - g) z = f z - g z := rfl

@[simp, grind =] theorem smul_apply (c : ℂ) (f : AnnulusHardySpace r) (z : ℂ) :
    (c • f) z = c * f z := rfl

/-- `AddCommGroup` structure on `AnnulusHardySpace r`. -/
instance instAddCommGroup : AddCommGroup (AnnulusHardySpace r) where
  add_assoc _ _ _ := by ext z _; simp [add_assoc]
  zero_add _ := by ext z _; simp
  add_zero _ := by ext z _; simp
  add_comm _ _ := by ext z _; simp [add_comm]
  neg_add_cancel _ := by ext z _; simp
  sub_eq_add_neg _ _ := by ext z _; simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Complex `Module` structure on `AnnulusHardySpace r`. -/
instance instModuleComplex : Module ℂ (AnnulusHardySpace r) where
  one_smul _ := by ext z _; simp
  mul_smul _ _ _ := by ext z _; simp [mul_assoc]
  smul_zero _ := by ext z _; simp
  smul_add _ _ _ := by ext z _; simp [mul_add]
  add_smul _ _ _ := by ext z _; simp [add_mul]
  zero_smul _ := by ext z _; simp

end BasicAPI

section LaurentCoefficients

variable {r : ℝ}

/-- The `k`-th Laurent coefficient of `f : AnnulusHardySpace r`, defined as
`TauCeti.circleLaurentCoeff f 0 1 k`. -/
@[expose] def laurentCoeff (f : AnnulusHardySpace r) (k : ℤ) : ℂ :=
  TauCeti.circleLaurentCoeff f 0 1 k

/-- Definitional formula for `AnnulusHardySpace.laurentCoeff`. -/
theorem laurentCoeff_def (f : AnnulusHardySpace r) (k : ℤ) :
    f.laurentCoeff k = TauCeti.circleLaurentCoeff f 0 1 k := rfl

@[simp]
theorem laurentCoeff_zero (k : ℤ) : (0 : AnnulusHardySpace r).laurentCoeff k = 0 := by
  rw [laurentCoeff_def, TauCeti.circleLaurentCoeff_congr zero_le_one (fun z _ ↦ zero_apply z) k,
    TauCeti.circleLaurentCoeff_zero]

@[simp]
theorem laurentCoeff_smul (c : ℂ) (f : AnnulusHardySpace r) (k : ℤ) :
    (c • f).laurentCoeff k = c * f.laurentCoeff k := by
  rw [laurentCoeff_def, laurentCoeff_def,
    TauCeti.circleLaurentCoeff_congr zero_le_one (fun z _ ↦ smul_apply c f z) k]
  simpa only [smul_eq_mul] using TauCeti.circleLaurentCoeff_smul c (f : ℂ → ℂ) 0 1 k

@[simp]
theorem laurentCoeff_neg (f : AnnulusHardySpace r) (k : ℤ) :
    (-f).laurentCoeff k = -f.laurentCoeff k := by
  have h : (-f) = (-1 : ℂ) • f := by ext z _; simp
  rw [h, laurentCoeff_smul, neg_one_mul]

private lemma circleIntegrable_on_one (hr0 : 0 < r) (hr1 : r < 1) (f : AnnulusHardySpace r) :
    CircleIntegrable (f : ℂ → ℂ) 0 1 := by
  refine (f.continuousOn.mono ?_).circleIntegrable zero_le_one
  exact sphere_subset_openAnnulus_symm hr1 ((one_lt_inv₀ hr0).mpr hr1)

@[simp]
theorem laurentCoeff_add (f g : AnnulusHardySpace r) (k : ℤ) :
    (f + g).laurentCoeff k = f.laurentCoeff k + g.laurentCoeff k := by
  by_cases hr : 0 < r ∧ r < 1
  · exact TauCeti.circleLaurentCoeff_add (circleIntegrable_on_one hr.1 hr.2 f)
      (circleIntegrable_on_one hr.1 hr.2 g) k
  · have hsub : Subsingleton (AnnulusHardySpace r) := subsingleton_of_not_mem_Ioo hr
    rw [Subsingleton.elim (f + g) 0, Subsingleton.elim f 0, Subsingleton.elim g 0,
      laurentCoeff_zero, add_zero]

@[simp]
theorem laurentCoeff_sub (f g : AnnulusHardySpace r) (k : ℤ) :
    (f - g).laurentCoeff k = f.laurentCoeff k - g.laurentCoeff k := by
  rw [sub_eq_add_neg, laurentCoeff_add, laurentCoeff_neg, sub_eq_add_neg]

/-- Every `f : AnnulusHardySpace r` (`0 < r < 1`) admits a convergent Laurent expansion on
`openAnnulus r r⁻¹` with coefficients `f.laurentCoeff`. -/
theorem hasLaurentSeriesOnAnnulus (hr0 : 0 < r) (hr1 : r < 1) (f : AnnulusHardySpace r) :
    TauCeti.HasLaurentSeriesOnAnnulus f f.laurentCoeff 0 r (ENNReal.ofReal r⁻¹) :=
  hasLaurentSeriesOnAnnulus_of_differentiableOn hr0 hr1 f.differentiableOn

/-- Pointwise Laurent series expansion of `f : AnnulusHardySpace r` (`0 < r < 1`) on
`openAnnulus r r⁻¹`. -/
theorem hasSum_laurent (hr0 : 0 < r) (hr1 : r < 1) (f : AnnulusHardySpace r) {z : ℂ}
    (hz : z ∈ openAnnulus r r⁻¹) :
    HasSum (fun k : ℤ ↦ f.laurentCoeff k * z ^ k) (f z) := by
  rw [openAnnulus_symm_eq_eball_diff_closedBall hr0] at hz
  refine ((f.hasLaurentSeriesOnAnnulus hr0 hr1).hasSum hz).congr_fun fun k ↦ ?_
  rw [sub_zero, smul_eq_mul, mul_comm]

/-- For every interior radius `ρ ∈ (r, r⁻¹)` (`0 < r < 1`), `TauCeti.circleLaurentCoeff f 0 ρ k`
agrees with `f.laurentCoeff k`. -/
theorem laurentCoeff_eq_circleLaurentCoeff (hr0 : 0 < r) (hr1 : r < 1) (f : AnnulusHardySpace r)
    {ρ : ℝ} (hρ1 : r < ρ) (hρ2 : ρ < r⁻¹) (k : ℤ) :
    TauCeti.circleLaurentCoeff f 0 ρ k = f.laurentCoeff k :=
  circleLaurentCoeff_eq_one_of_differentiableOn hr0 hr1 f.differentiableOn hρ1 hρ2 k

/-- Two elements of `AnnulusHardySpace r` (`0 < r < 1`) with identical Laurent coefficients
coincide. -/
theorem ext_of_laurentCoeff_eq (hr0 : 0 < r) (hr1 : r < 1) {f g : AnnulusHardySpace r}
    (h : ∀ k : ℤ, f.laurentCoeff k = g.laurentCoeff k) : f = g := by
  ext z hz
  have hf := f.hasSum_laurent hr0 hr1 hz
  simp_rw [h] at hf
  exact hf.unique (g.hasSum_laurent hr0 hr1 hz)

/-- Square-summability of `k ↦ ‖f.laurentCoeff k‖ ^ 2 * annulusWeight r k` for `0 < r < 1`. -/
theorem summable_norm_sq_mul_annulusWeight (hr0 : 0 < r) (hr1 : r < 1)
    (f : AnnulusHardySpace r) :
    Summable (fun k : ℤ ↦ ‖f.laurentCoeff k‖ ^ 2 * annulusWeight r k) :=
  (summable_annulusWeight_mul_norm_sq_iff hr0 hr1 f.differentiableOn).mp f.bdd_radialMean

/-- Construct an element of `AnnulusHardySpace r` (`0 < r < 1`) from any weighted square-summable
coefficient sequence `a : ℤ → ℂ`. -/
def mkOfLaurentCoeff {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (a : ℤ → ℂ)
    (hs : Summable (fun k : ℤ ↦ ‖a k‖ ^ 2 * annulusWeight r k)) : AnnulusHardySpace r :=
  let f : ℂ → ℂ := fun z ↦ ∑' k : ℤ, z ^ k * a k
  have hla := hasLaurentSeriesOnAnnulus_of_summable_annulusWeight hr0 hr1 hs
  have hdiff : DifferentiableOn ℂ f (openAnnulus r r⁻¹) := by
    rw [openAnnulus_symm_eq_eball_diff_closedBall hr0]; exact hla.differentiableOn
  have hcoeff : TauCeti.circleLaurentCoeff f 0 1 = a := funext fun k ↦
    hla.circleLaurentCoeff_eq hr1 ((ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hr0)).mpr
      ((one_lt_inv₀ hr0).mpr hr1)) k
  have hbd : ∃ M : ℝ, ∀ ρ ∈ Set.Ioc r 1, radialSqMean f ρ + radialSqMean f ρ⁻¹ ≤ M :=
    (summable_annulusWeight_mul_norm_sq_iff hr0 hr1 hdiff).mpr (by rwa [hcoeff])
  mkOfDifferentiableOn r f hdiff hbd

@[simp, grind =]
theorem mkOfLaurentCoeff_apply_of_mem {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (a : ℤ → ℂ)
    (hs : Summable (fun k : ℤ ↦ ‖a k‖ ^ 2 * annulusWeight r k))
    {z : ℂ} (hz : z ∈ openAnnulus r r⁻¹) :
    mkOfLaurentCoeff hr0 hr1 a hs z = ∑' k : ℤ, a k * z ^ k := by
  rw [mkOfLaurentCoeff, mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz]
  congr 1; funext k; exact mul_comm _ _

@[grind =]
theorem mkOfLaurentCoeff_apply_of_notMem {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (a : ℤ → ℂ)
    (hs : Summable (fun k : ℤ ↦ ‖a k‖ ^ 2 * annulusWeight r k))
    {z : ℂ} (hz : z ∉ openAnnulus r r⁻¹) :
    mkOfLaurentCoeff hr0 hr1 a hs z = 0 := by
  rw [mkOfLaurentCoeff, mkOfDifferentiableOn_apply_of_notMem _ _ _ _ hz]

@[simp]
theorem laurentCoeff_mkOfLaurentCoeff {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (a : ℤ → ℂ)
    (hs : Summable (fun k : ℤ ↦ ‖a k‖ ^ 2 * annulusWeight r k)) (k : ℤ) :
    (mkOfLaurentCoeff hr0 hr1 a hs).laurentCoeff k = a k := by
  have hla := hasLaurentSeriesOnAnnulus_of_summable_annulusWeight hr0 hr1 hs
  have hcongr : TauCeti.HasLaurentSeriesOnAnnulus (mkOfLaurentCoeff hr0 hr1 a hs) a 0 r
      (ENNReal.ofReal r⁻¹) :=
    hla.congr fun z hz ↦ by
      rw [← openAnnulus_symm_eq_eball_diff_closedBall hr0] at hz
      rw [mkOfLaurentCoeff_apply_of_mem hr0 hr1 a hs hz]
      dsimp only; congr 1; funext m; exact mul_comm _ _
  exact congrFun ((mkOfLaurentCoeff hr0 hr1 a hs).hasLaurentSeriesOnAnnulus hr0 hr1 |>.coeff_unique
    hcongr) k

end LaurentCoefficients

/-! ### Section 4: Hilbert Space Structure, Weighted `ℓ²` Isometry, and Radial Convergence -/

section HilbertStructure

/-- Membership of weighted Laurent coefficients in `ℓ²(ℤ, ℂ)` for `0 < r < 1`. -/
theorem memℓp_weighted_laurentCoeff {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (f : AnnulusHardySpace r) :
    Memℓp (fun k : ℤ ↦ (Real.sqrt (annulusWeight r k) : ℂ) * f.laurentCoeff k) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  refine (f.summable_norm_sq_mul_annulusWeight hr0 hr1).congr fun k ↦ ?_
  rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (annulusWeight_pos hr0 k).le, mul_comm]

/-- Weighted square-summability of `(annulusWeight r k)⁻¹/² * c k` for `c ∈ ℓ²(ℤ, ℂ)`. -/
theorem summable_of_memℓp_div_sqrt {r : ℝ} (hr0 : 0 < r) (c : lp (fun _ : ℤ ↦ ℂ) 2) :
    Summable (fun k : ℤ ↦
      ‖((Real.sqrt (annulusWeight r k) : ℂ)⁻¹) * c k‖ ^ 2 * annulusWeight r k) := by
  have hc : Summable (fun k : ℤ ↦ ‖c k‖ ^ 2) := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp c).summable (by norm_num)
  refine hc.congr fun k ↦ ?_
  have hpos := annulusWeight_pos hr0 k
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    inv_pow, Real.sq_sqrt hpos.le, mul_assoc, mul_comm (‖c k‖ ^ 2), ← mul_assoc,
    inv_mul_cancel₀ hpos.ne', one_mul]

/-- Canonical `ℂ`-linear embedding of `AnnulusHardySpace r` into `ℓ²(ℤ, ℂ)` (the zero map when
`r ∉ Set.Ioo 0 1`, where `AnnulusHardySpace r` is trivial). -/
def toWeightedLpLinearMap (r : ℝ) :
    AnnulusHardySpace r →ₗ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 where
  toFun f := by
    classical
    exact if hr : 0 < r ∧ r < 1 then
      ⟨fun k ↦ (Real.sqrt (annulusWeight r k) : ℂ) * f.laurentCoeff k,
        memℓp_weighted_laurentCoeff hr.1 hr.2 f⟩
    else 0
  map_add' f g := by
    classical
    by_cases hr : 0 < r ∧ r < 1
    · rw [dite_eq_left_of_eq_true (eq_true hr), dite_eq_left_of_eq_true (eq_true hr),
        dite_eq_left_of_eq_true (eq_true hr)]
      ext k
      change (Real.sqrt (annulusWeight r k) : ℂ) * (f + g).laurentCoeff k =
        (Real.sqrt (annulusWeight r k) : ℂ) * f.laurentCoeff k +
          (Real.sqrt (annulusWeight r k) : ℂ) * g.laurentCoeff k
      rw [laurentCoeff_add, mul_add]
    · rw [dite_eq_right_of_eq_false (eq_false hr), dite_eq_right_of_eq_false (eq_false hr),
        dite_eq_right_of_eq_false (eq_false hr), add_zero]
  map_smul' c f := by
    classical
    by_cases hr : 0 < r ∧ r < 1
    · simp only [RingHom.id_apply]
      rw [dite_eq_left_of_eq_true (eq_true hr), dite_eq_left_of_eq_true (eq_true hr)]
      ext k; simp [mul_left_comm]
    · simp only [RingHom.id_apply]
      rw [dite_eq_right_of_eq_false (eq_false hr), dite_eq_right_of_eq_false (eq_false hr),
        smul_zero]

private lemma toWeightedLpLinearMap_of_mem_Ioo {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (f : AnnulusHardySpace r) (k : ℤ) :
    toWeightedLpLinearMap r f k = (Real.sqrt (annulusWeight r k) : ℂ) * f.laurentCoeff k := by
  classical
  have hr : 0 < r ∧ r < 1 := ⟨hr0, hr1⟩
  dsimp only [toWeightedLpLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [dite_eq_left_of_eq_true (eq_true hr), lp.coe_mk]

/-- `toWeightedLpLinearMap r` is injective for every `r : ℝ`. -/
theorem toWeightedLpLinearMap_injective (r : ℝ) :
    Function.Injective (toWeightedLpLinearMap r) := by
  intro f g hfg
  by_cases hr : 0 < r ∧ r < 1
  · apply ext_of_laurentCoeff_eq hr.1 hr.2
    intro k
    have hk := congrArg (fun x : lp (fun _ : ℤ ↦ ℂ) 2 ↦ x k) hfg
    rw [toWeightedLpLinearMap_of_mem_Ioo hr.1 hr.2 f k,
      toWeightedLpLinearMap_of_mem_Ioo hr.1 hr.2 g k] at hk
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (sqrt_annulusWeight_pos hr.1 k).ne') hk
  · have hsub : Subsingleton (AnnulusHardySpace r) := subsingleton_of_not_mem_Ioo hr
    exact Subsingleton.elim f g

/-- `NormedAddCommGroup` structure on `AnnulusHardySpace r` induced by `toWeightedLpLinearMap r`. -/
instance instNormedAddCommGroup (r : ℝ) : NormedAddCommGroup (AnnulusHardySpace r) :=
  NormedAddCommGroup.induced (AnnulusHardySpace r) (lp (fun _ : ℤ ↦ ℂ) 2)
    (toWeightedLpLinearMap r).toAddMonoidHom (toWeightedLpLinearMap_injective r)

/-- `InnerProductSpace ℂ` structure on `AnnulusHardySpace r` induced by `toWeightedLpLinearMap r`.
-/
instance instInnerProductSpace (r : ℝ) : InnerProductSpace ℂ (AnnulusHardySpace r) :=
  InnerProductSpace.induced (toWeightedLpLinearMap r)

/-- Real `NormedSpace` structure on `AnnulusHardySpace r` by scalar restriction from `ℂ`. -/
instance instNormedSpaceReal (r : ℝ) : NormedSpace ℝ (AnnulusHardySpace r) :=
  NormedSpace.restrictScalars ℝ ℂ (AnnulusHardySpace r)

@[simp]
theorem norm_toWeightedLpLinearMap {r : ℝ} (f : AnnulusHardySpace r) :
    ‖toWeightedLpLinearMap r f‖ = ‖f‖ := rfl

@[simp]
theorem inner_toWeightedLpLinearMap {r : ℝ} (f g : AnnulusHardySpace r) :
    ⟪toWeightedLpLinearMap r f, toWeightedLpLinearMap r g⟫_ℂ = ⟪f, g⟫_ℂ := rfl

/-- When `0 < r < 1`, the canonical linear isometric equivalence
`AnnulusHardySpace r ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2`. -/
def toWeightedLp {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    AnnulusHardySpace r ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 where
  toLinearMap := toWeightedLpLinearMap r
  invFun c := mkOfLaurentCoeff hr0 hr1 (fun k ↦ ((Real.sqrt (annulusWeight r k) : ℂ)⁻¹) * c k)
    (summable_of_memℓp_div_sqrt hr0 c)
  left_inv f := by
    apply ext_of_laurentCoeff_eq hr0 hr1; intro k
    have hsq : (Real.sqrt (annulusWeight r k) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sqrt_annulusWeight_pos hr0 k).ne'
    have hval := toWeightedLpLinearMap_of_mem_Ioo hr0 hr1 f k
    dsimp only [LinearMap.toFun_eq_coe] at hval ⊢
    rw [laurentCoeff_mkOfLaurentCoeff, hval, ← mul_assoc, inv_mul_cancel₀ hsq, one_mul]
  right_inv c := by
    ext k
    have hsq : (Real.sqrt (annulusWeight r k) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sqrt_annulusWeight_pos hr0 k).ne'
    have hval := toWeightedLpLinearMap_of_mem_Ioo hr0 hr1
      (mkOfLaurentCoeff hr0 hr1 (fun m ↦ ((Real.sqrt (annulusWeight r m) : ℂ)⁻¹) * c m)
        (summable_of_memℓp_div_sqrt hr0 c)) k
    dsimp only [LinearMap.toFun_eq_coe] at hval ⊢
    rw [hval, laurentCoeff_mkOfLaurentCoeff, ← mul_assoc, mul_inv_cancel₀ hsq, one_mul]
  norm_map' _ := rfl

@[simp]
theorem toWeightedLp_apply {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (f : AnnulusHardySpace r) (k : ℤ) :
    toWeightedLp hr0 hr1 f k = (Real.sqrt (annulusWeight r k) : ℂ) * f.laurentCoeff k :=
  toWeightedLpLinearMap_of_mem_Ioo hr0 hr1 f k

@[simp]
theorem laurentCoeff_toWeightedLp_symm {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (c : lp (fun _ : ℤ ↦ ℂ) 2) (k : ℤ) :
    ((toWeightedLp hr0 hr1).symm c).laurentCoeff k =
      ((Real.sqrt (annulusWeight r k) : ℂ)⁻¹) * c k :=
  laurentCoeff_mkOfLaurentCoeff hr0 hr1 _ (summable_of_memℓp_div_sqrt hr0 c) k

/-- `AnnulusHardySpace r` is complete (`CompleteSpace`) for every `r : ℝ`. -/
instance instCompleteSpace (r : ℝ) : CompleteSpace (AnnulusHardySpace r) := by
  by_cases hr : 0 < r ∧ r < 1
  · exact (toWeightedLp hr.1 hr.2).toIsometryEquiv.completeSpace_iff.2 inferInstance
  · have hsub : Subsingleton (AnnulusHardySpace r) := subsingleton_of_not_mem_Ioo hr
    exact Metric.complete_of_cauchySeq_tendsto fun u _ ↦
      ⟨0, tendsto_const_nhds.congr fun n ↦ Subsingleton.elim 0 (u n)⟩

section InnerAndNormFormulas

variable {r : ℝ}

/-- Parseval's identity for the squared norm of `f : AnnulusHardySpace r` (`0 < r < 1`):
`HasSum (fun k : ℤ ↦ ‖f.laurentCoeff k‖ ^ 2 * annulusWeight r k) (‖f‖ ^ 2)`. -/
theorem hasSum_norm_sq (hr0 : 0 < r) (hr1 : r < 1) (f : AnnulusHardySpace r) :
    HasSum (fun k : ℤ ↦ ‖f.laurentCoeff k‖ ^ 2 * annulusWeight r k) (‖f‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) (toWeightedLpLinearMap r f)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_toWeightedLpLinearMap] at h
  refine h.congr_fun fun k ↦ ?_
  rw [toWeightedLpLinearMap_of_mem_Ioo hr0 hr1 f k, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (annulusWeight_pos hr0 k).le, mul_comm]

/-- Series formula `‖f‖ ^ 2 = ∑' k : ℤ, ‖f.laurentCoeff k‖ ^ 2 * annulusWeight r k` in
`AnnulusHardySpace r` (`0 < r < 1`). -/
theorem norm_sq_eq_tsum (hr0 : 0 < r) (hr1 : r < 1) (f : AnnulusHardySpace r) :
    ‖f‖ ^ 2 = ∑' k : ℤ, ‖f.laurentCoeff k‖ ^ 2 * annulusWeight r k :=
  (hasSum_norm_sq hr0 hr1 f).tsum_eq.symm

/-- Series identity for the inner product `⟪f, g⟫_ℂ` in `AnnulusHardySpace r` (`0 < r < 1`). -/
theorem hasSum_inner (hr0 : 0 < r) (hr1 : r < 1) (f g : AnnulusHardySpace r) :
    HasSum (fun k : ℤ ↦ star (f.laurentCoeff k) * g.laurentCoeff k * (annulusWeight r k : ℂ))
      ⟪f, g⟫_ℂ := by
  have h := lp.hasSum_inner (𝕜 := ℂ) (toWeightedLpLinearMap r f)
    (toWeightedLpLinearMap r g)
  rw [inner_toWeightedLpLinearMap] at h
  refine h.congr_fun fun k ↦ ?_
  rw [toWeightedLpLinearMap_of_mem_Ioo hr0 hr1 f k, toWeightedLpLinearMap_of_mem_Ioo hr0 hr1 g k]
  simp only [RCLike.inner_apply, Complex.star_def]
  rw [map_mul, Complex.conj_ofReal]
  have hsq : (Real.sqrt (annulusWeight r k) : ℂ) * (Real.sqrt (annulusWeight r k) : ℂ) =
      (annulusWeight r k : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (annulusWeight_pos hr0 k).le]
  calc (starRingEnd ℂ) (f.laurentCoeff k) * g.laurentCoeff k * (annulusWeight r k : ℂ)
      = ((Real.sqrt (annulusWeight r k) : ℂ) * (Real.sqrt (annulusWeight r k) : ℂ)) *
          (g.laurentCoeff k * (starRingEnd ℂ) (f.laurentCoeff k)) := by
        rw [hsq]; ring
    _ = (Real.sqrt (annulusWeight r k) : ℂ) * g.laurentCoeff k *
          ((Real.sqrt (annulusWeight r k) : ℂ) * (starRingEnd ℂ) (f.laurentCoeff k)) := by ring

/-- Series formula
`⟪f, g⟫_ℂ = ∑' k : ℤ, star (f.laurentCoeff k) * g.laurentCoeff k * (annulusWeight r k : ℂ)`
in `AnnulusHardySpace r` (`0 < r < 1`). -/
theorem inner_eq_tsum (hr0 : 0 < r) (hr1 : r < 1) (f g : AnnulusHardySpace r) :
    ⟪f, g⟫_ℂ = ∑' k : ℤ, star (f.laurentCoeff k) * g.laurentCoeff k * (annulusWeight r k : ℂ) :=
  (hasSum_inner hr0 hr1 f g).tsum_eq.symm

/-- Antitonicity of `ρ ↦ radialSqMean f ρ + radialSqMean f ρ⁻¹` on `(r, 1]`. -/
theorem radialSqMean_add_inv_antitone (hr0 : 0 < r) (hr1 : r < 1) (f : AnnulusHardySpace r)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : r < ρ₁) (h₁₂ : ρ₁ ≤ ρ₂) (hρ₂ : ρ₂ ≤ 1) :
    radialSqMean f ρ₂ + radialSqMean f ρ₂⁻¹ ≤ radialSqMean f ρ₁ + radialSqMean f ρ₁⁻¹ := by
  have hs1 := hasSum_radialSqMean_add_inv_of_differentiableOn hr0 hr1 f.differentiableOn
    ⟨hρ₁, h₁₂.trans hρ₂⟩
  have hs2 := hasSum_radialSqMean_add_inv_of_differentiableOn hr0 hr1 f.differentiableOn
    ⟨hρ₁.trans_le h₁₂, hρ₂⟩
  exact hasSum_le (fun k ↦ mul_le_mul_of_nonneg_left
    (annulusWeight_antitone (hr0.trans hρ₁) h₁₂ hρ₂ k) (sq_nonneg _)) hs2 hs1

/-- Every symmetric radial $L^2$ mean on `Set.Ioc r 1` is bounded by `‖f‖ ^ 2`. -/
theorem radialSqMean_add_inv_le_norm_sq (hr0 : 0 < r) (hr1 : r < 1) (f : AnnulusHardySpace r)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioc r 1) :
    radialSqMean f ρ + radialSqMean f ρ⁻¹ ≤ ‖f‖ ^ 2 := by
  have hs := hasSum_radialSqMean_add_inv_of_differentiableOn hr0 hr1 f.differentiableOn hρ
  exact hasSum_le (fun k ↦ mul_le_mul_of_nonneg_left
    (annulusWeight_antitone hr0 hρ.1.le hρ.2 k) (sq_nonneg _)) hs (hasSum_norm_sq hr0 hr1 f)

/-- Supremum formula `‖f‖ ^ 2 = ⨆ ρ : Set.Ioc r 1, radialSqMean f ρ.1 + radialSqMean f ρ.1⁻¹`. -/
theorem norm_sq_eq_iSup (hr0 : 0 < r) (hr1 : r < 1) (f : AnnulusHardySpace r) :
    ‖f‖ ^ 2 = ⨆ ρ : Set.Ioc r 1, radialSqMean f ρ.val + radialSqMean f ρ.val⁻¹ := by
  have : Nonempty (Set.Ioc r 1) := ⟨⟨1, hr1, le_rfl⟩⟩
  refine le_antisymm ?_ (ciSup_le fun ρ ↦ radialSqMean_add_inv_le_norm_sq hr0 hr1 f ρ.property)
  rw [norm_sq_eq_tsum hr0 hr1 f]
  refine tsum_annulusWeight_mul_norm_sq_le hr0 hr1 f.differentiableOn fun ρ hρ ↦ ?_
  exact le_ciSup ⟨‖f‖ ^ 2, Set.forall_mem_range.mpr fun (ρ' : Set.Ioc r 1) ↦
    radialSqMean_add_inv_le_norm_sq hr0 hr1 f ρ'.property⟩ ⟨ρ, hρ⟩

/-- Radial $L^2$ convergence to the norm squared: as `ρ → r⁺`,
`radialSqMean f ρ + radialSqMean f ρ⁻¹ → ‖f‖ ^ 2`. -/
theorem tendsto_radialSqMean_add_inv (hr0 : 0 < r) (hr1 : r < 1) (f : AnnulusHardySpace r) :
    Tendsto (fun ρ ↦ radialSqMean f ρ + radialSqMean f ρ⁻¹) (𝓝[>] r) (𝓝 (‖f‖ ^ 2)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨s₀, hs₀⟩ := Metric.tendsto_atTop.mp (hasSum_norm_sq hr0 hr1 f) (ε / 2) (half_pos hε)
  have hs₀_lo : ‖f‖ ^ 2 - ε / 2 < ∑ k ∈ s₀, ‖f.laurentCoeff k‖ ^ 2 * annulusWeight r k := by
    have hd := hs₀ s₀ Subset.rfl
    rw [Real.dist_eq, abs_lt] at hd
    linarith [hd.1]
  have hcont : ContinuousAt
      (fun ρ : ℝ ↦ ∑ k ∈ s₀, ‖f.laurentCoeff k‖ ^ 2 * annulusWeight ρ k) r :=
    tendsto_finset_annulusWeight hr0 f.laurentCoeff s₀
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr1 (lt_add_of_pos_right r hδ))] with ρ ⟨hρr, hρm⟩
  have hρ1 : ρ ≤ 1 := hρm.le.trans (min_le_left _ _)
  have hρδ : dist ρ r < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hρr)]
    linarith [hρm.trans_le (min_le_right _ _)]
  have hP := hδ_ball hρδ
  rw [Real.dist_eq, abs_lt] at hP
  have hsum := hasSum_radialSqMean_add_inv_of_differentiableOn hr0 hr1 f.differentiableOn
    ⟨hρr, hρ1⟩
  have hP_le : (∑ k ∈ s₀, ‖f.laurentCoeff k‖ ^ 2 * annulusWeight ρ k) ≤
      radialSqMean f ρ + radialSqMean f ρ⁻¹ := by
    rw [← hsum.tsum_eq]
    exact hsum.summable.sum_le_tsum s₀ fun k _ ↦
      mul_nonneg (sq_nonneg _) (annulusWeight_pos (hr0.trans hρr) k).le
  have hle : radialSqMean f ρ + radialSqMean f ρ⁻¹ ≤ ‖f‖ ^ 2 :=
    radialSqMean_add_inv_le_norm_sq hr0 hr1 f ⟨hρr, hρ1⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end InnerAndNormFormulas

end HilbertStructure

/-! ### Section 5: Monomials, Orthonormal Basis, and Non-Degeneracy -/

section BasisAndMonomials

private lemma radialSqMean_zpow_pos {R : ℝ} (hR : 0 < R) (k : ℤ) :
    radialSqMean (fun z : ℂ ↦ z ^ k) R = R ^ (2 * k) := by
  rw [radialSqMean_def]
  have hconst : ∀ θ : ℝ,
      ‖((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k‖ ^ 2 = R ^ (2 * k) := fun θ ↦ by
    rw [norm_zpow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le,
      Complex.norm_exp_ofReal_mul_I, mul_one, ← zpow_natCast, ← zpow_mul]
    congr 1; push_cast; ring
  simp_rw [hconst, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [Real.two_pi_pos.ne']

/-- Complex differentiability of `z ↦ z ^ k` on `openAnnulus r r⁻¹` (`0 < r`). -/
theorem zpow_differentiableOn_openAnnulus {r : ℝ} (hr0 : 0 < r) (k : ℤ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ z ^ k) (openAnnulus r r⁻¹) :=
  fun _ hz ↦ (differentiableAt_zpow.mpr
    (Or.inl (ne_zero_of_mem_openAnnulus hr0.le hz))).differentiableWithinAt

/-- The Laurent monomial `z ↦ z ^ k` in `AnnulusHardySpace r` (vanishing outside
`openAnnulus r r⁻¹`). -/
def monomial (r : ℝ) (k : ℤ) : AnnulusHardySpace r := by
  classical
  exact if hr : 0 < r ∧ r < 1 then
    mkOfDifferentiableOn r (fun z ↦ z ^ k) (zpow_differentiableOn_openAnnulus hr.1 k)
      ⟨annulusWeight r k, fun ρ hρ ↦ by
        have hρ0 : 0 < ρ := hr.1.trans hρ.1
        rw [radialSqMean_zpow_pos hρ0 k, radialSqMean_zpow_pos (inv_pos.mpr hρ0) k]
        exact annulusWeight_antitone hr.1 hρ.1.le hρ.2 k⟩
  else 0

@[simp, grind =]
theorem monomial_apply_of_mem {r : ℝ} (k : ℤ) {z : ℂ} (hz : z ∈ openAnnulus r r⁻¹) :
    monomial r k z = z ^ k := by
  classical
  by_cases hr : 0 < r ∧ r < 1
  · rw [monomial, dite_eq_left_of_eq_true (eq_true hr),
      mkOfDifferentiableOn_apply_of_mem r (fun z ↦ z ^ k) _ _ hz]
  · rw [openAnnulus_symm_eq_empty hr] at hz
    exact False.elim (Set.notMem_empty z hz)

@[grind =]
theorem monomial_apply_of_notMem {r : ℝ} (k : ℤ) {z : ℂ} (hz : z ∉ openAnnulus r r⁻¹) :
    monomial r k z = 0 := by
  classical
  by_cases hr : 0 < r ∧ r < 1
  · rw [monomial, dite_eq_left_of_eq_true (eq_true hr),
      mkOfDifferentiableOn_apply_of_notMem r (fun z ↦ z ^ k) _ _ hz]
  · rw [monomial, dite_eq_right_of_eq_false (eq_false hr), zero_apply]

@[simp]
theorem laurentCoeff_monomial {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (k m : ℤ) :
    (monomial r k).laurentCoeff m = if m = k then 1 else 0 := by
  rw [laurentCoeff_def]
  have hcongr : TauCeti.circleLaurentCoeff (monomial r k : ℂ → ℂ) 0 1 m =
      TauCeti.circleLaurentCoeff (fun z : ℂ ↦ (z - 0) ^ k • (1 : ℂ)) 0 1 m := by
    refine TauCeti.circleLaurentCoeff_congr zero_le_one (fun z hz ↦ ?_) m
    have hz_mem : z ∈ openAnnulus r r⁻¹ :=
      sphere_subset_openAnnulus_symm hr1 ((one_lt_inv₀ hr0).mpr hr1) hz
    rw [monomial_apply_of_mem k hz_mem, sub_zero, smul_eq_mul, mul_one]
  rw [hcongr, TauCeti.circleLaurentCoeff_sub_zpow_smul (1 : ℂ) 0 zero_lt_one k m]

@[simp]
theorem norm_sq_monomial {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (k : ℤ) :
    ‖monomial r k‖ ^ 2 = annulusWeight r k := by
  rw [norm_sq_eq_tsum hr0 hr1, tsum_eq_single k]
  · simp [laurentCoeff_monomial hr0 hr1]
  · intro m hm
    simp [laurentCoeff_monomial hr0 hr1, hm]

/-- Norm of the Laurent monomial `monomial r k` (`0 < r < 1`):
`‖monomial r k‖ = Real.sqrt (annulusWeight r k)`. -/
theorem norm_monomial {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (k : ℤ) :
    ‖monomial r k‖ = Real.sqrt (annulusWeight r k) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_monomial hr0 hr1 k]

@[simp]
theorem inner_monomial_monomial {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (j k : ℤ) :
    ⟪monomial r j, monomial r k⟫_ℂ = if j = k then (annulusWeight r j : ℂ) else 0 := by
  rw [inner_eq_tsum hr0 hr1, tsum_eq_single j]
  · by_cases hjk : j = k
    · subst hjk; simp [laurentCoeff_monomial hr0 hr1]
    · simp [laurentCoeff_monomial hr0 hr1, hjk]
  · intro m hm
    simp [laurentCoeff_monomial hr0 hr1, hm]

/-- For `0 < r < 1`, `monomial r k ≠ 0`. -/
theorem monomial_ne_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (k : ℤ) :
    monomial r k ≠ 0 := by
  intro h
  have h1 : (1 : ℂ) ∈ openAnnulus r r⁻¹ := by
    rw [mem_openAnnulus, norm_one]
    exact ⟨hr1, (one_lt_inv₀ hr0).mpr hr1⟩
  have hev := DFunLike.congr_fun h 1
  rw [monomial_apply_of_mem k h1, one_zpow, zero_apply] at hev
  exact one_ne_zero hev

/-- For `0 < r < 1`, `AnnulusHardySpace r` is `Nontrivial`. -/
theorem nontrivial_of_mem_Ioo {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Nontrivial (AnnulusHardySpace r) :=
  ⟨⟨monomial r 1, 0, monomial_ne_zero hr0 hr1 1⟩⟩

/-- Canonical orthonormal Hilbert basis of `AnnulusHardySpace r` (`0 < r < 1`), given by
`onb hr0 hr1 k z = (Real.sqrt (r ^ (2 * k) + r⁻¹ ^ (2 * k)))⁻¹ * z ^ k` on `openAnnulus r r⁻¹`.
-/
def onb {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : HilbertBasis ℤ ℂ (AnnulusHardySpace r) :=
  HilbertBasis.ofRepr (toWeightedLp hr0 hr1)

@[simp]
theorem onb_repr_apply {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (f : AnnulusHardySpace r) (k : ℤ) :
    (onb hr0 hr1).repr f k = (Real.sqrt (annulusWeight r k) : ℂ) * f.laurentCoeff k := by
  rw [onb]
  exact toWeightedLp_apply hr0 hr1 f k

/-- Inner product with the `k`-th orthonormal basis element:
`⟪onb hr0 hr1 k, f⟫_ℂ = (Real.sqrt (annulusWeight r k) : ℂ) * f.laurentCoeff k`. -/
theorem inner_onb_left {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (k : ℤ) (f : AnnulusHardySpace r) :
    ⟪onb hr0 hr1 k, f⟫_ℂ = (Real.sqrt (annulusWeight r k) : ℂ) * f.laurentCoeff k := by
  rw [← (onb hr0 hr1).repr_apply_apply f k, onb_repr_apply]

@[simp]
theorem laurentCoeff_onb {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (k m : ℤ) :
    (onb hr0 hr1 k).laurentCoeff m =
      if m = k then ((Real.sqrt (annulusWeight r k) : ℂ)⁻¹) else 0 := by
  have hsingle : onb hr0 hr1 k = (toWeightedLp hr0 hr1).symm (lp.single 2 k 1) := by
    rw [onb, HilbertBasis.repr_symm_single]
  rw [hsingle, laurentCoeff_toWeightedLp_symm, lp.single_apply, Pi.single_apply]
  split_ifs with h
  · subst h; simp
  · simp

/-- Relation between `onb hr0 hr1 k` and the Laurent monomial `monomial r k`. -/
theorem onb_eq_inv_sqrt_smul_monomial {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (k : ℤ) :
    onb hr0 hr1 k = ((Real.sqrt (annulusWeight r k) : ℂ)⁻¹) • monomial r k := by
  apply ext_of_laurentCoeff_eq hr0 hr1
  intro m
  rw [laurentCoeff_onb hr0 hr1 k m, laurentCoeff_smul, laurentCoeff_monomial hr0 hr1 k m]
  split_ifs <;> simp

@[simp, grind =]
theorem onb_apply_of_mem {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (k : ℤ)
    {z : ℂ} (hz : z ∈ openAnnulus r r⁻¹) :
    onb hr0 hr1 k z = ((Real.sqrt (annulusWeight r k) : ℂ)⁻¹) * z ^ k := by
  rw [onb_eq_inv_sqrt_smul_monomial hr0 hr1 k, smul_apply, monomial_apply_of_mem k hz]

@[grind =]
theorem onb_apply_of_notMem {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (k : ℤ)
    {z : ℂ} (hz : z ∉ openAnnulus r r⁻¹) :
    onb hr0 hr1 k z = 0 :=
  (onb hr0 hr1 k).eq_zero_of_notMem hz

/-- For `0 < r < 1`, `AnnulusHardySpace r` is infinite-dimensional over `ℂ`
(`¬ FiniteDimensional ℂ (AnnulusHardySpace r)`). -/
theorem not_finiteDimensional {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ¬ FiniteDimensional ℂ (AnnulusHardySpace r) := by
  intro hfd
  set N := Module.finrank ℂ (AnnulusHardySpace r)
  have hli : LinearIndependent ℂ (fun k : Fin (N + 1) ↦ onb hr0 hr1 (k : ℤ)) :=
    ((onb hr0 hr1).orthonormal.linearIndependent.comp _ Int.ofNat_injective).comp _
      Fin.val_injective
  have hle := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hle
  omega

/-- Positive non-degeneracy witness: for `0 < r < 1`, `monomial r 1` is nonzero with
`‖monomial r 1‖ ^ 2 = r ^ 2 + r⁻¹ ^ 2`. -/
theorem witness_monomial_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    monomial r 1 ≠ 0 ∧ ‖monomial r 1‖ ^ 2 = r ^ 2 + r⁻¹ ^ 2 := by
  refine ⟨monomial_ne_zero hr0 hr1 1, ?_⟩
  rw [norm_sq_monomial hr0 hr1 1, annulusWeight_def]
  norm_cast

end BasisAndMonomials

end AnnulusHardySpace

end Complex

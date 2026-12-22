/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting

/-!
# Goemans–Williamson Random Hyperplane Rounding and Sheppard's Gaussian Angle Identity

Random hyperplane rounding for semidefinite relaxations of binary quadratic programs (QUBO) and
maximum cut problems: Sheppard's Gaussian angle identity (1899), the Goemans–Williamson constant
$\alpha_{\mathrm{GW}}$ (1995), and general indefinite QUBO and nonnegative MaxCut bounds.

## Main declarations

- `Optimization.hyperplaneSign`, `Optimization.hyperplaneRound`,
  `Optimization.posSemidef_vecMulVec_hyperplaneRound`, `Optimization.rank_vecMulVec_hyperplaneRound`
- `Optimization.integral_hyperplaneSign_mul_prod_gaussianReal`,
  `Optimization.integral_hyperplaneSign_mul_gaussian`
- `Optimization.goemansWilliamsonAlpha`, `Optimization.two_div_pi_le_goemansWilliamsonAlpha`,
  `Optimization.goemansWilliamsonAlpha_le_eight_ninths`, `Optimization.goemansWilliamson_arccos_ge`,
  `Optimization.goemansWilliamson_signed_arccos_bound`
- `Optimization.expectedHyperplaneQubo`, `Optimization.goemansWilliamson_expected_qubo_ge`,
  `Optimization.goemansWilliamson_expected_maxCut_ge`,
  `Optimization.expectedHyperplaneQubo_offDiag_fin_two`,
  `Optimization.exists_non_unit_columns_qubo_bound_lt_fin_two`

## References

* Sunmook Choi, Yahya Sattar, Yassir Jedra, Maryam Fazel, Sarah Dean, *Explore-then-Commit for
  Nonstationary Linear Bandits with Latent Dynamics*, arXiv:2510.16208 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal Real RealInnerProductSpace Topology

namespace Optimization

/-! ### 1. Hyperplane Sign, Standard Multivariate Gaussian, and Rounded Gram Matrices -/

/-- Binary sign threshold mapping $[0, \infty)$ to $1$ and $(-\infty, 0)$ to $-1$. -/
noncomputable def hyperplaneSign (t : ℝ) : ℝ := if 0 ≤ t then 1 else -1

/-- Definitional unfolding of `Optimization.hyperplaneSign`. -/
lemma hyperplaneSign_def (t : ℝ) : hyperplaneSign t = if 0 ≤ t then 1 else -1 := by rfl

/-- `Optimization.hyperplaneSign` evaluates to `1` on $[0, \infty)$. -/
@[simp, grind =] lemma hyperplaneSign_of_nonneg {t : ℝ} (ht : 0 ≤ t) : hyperplaneSign t = 1 := by
  simp [hyperplaneSign, ht]

/-- `Optimization.hyperplaneSign` evaluates to `-1` on $(-\infty, 0)$. -/
@[simp, grind =] lemma hyperplaneSign_of_neg {t : ℝ} (ht : t < 0) : hyperplaneSign t = -1 := by
  simp [hyperplaneSign, not_le.mpr ht]

/-- Every value of `Optimization.hyperplaneSign` equals `1` or `-1`. -/
lemma hyperplaneSign_mem_pair (t : ℝ) : hyperplaneSign t = 1 ∨ hyperplaneSign t = -1 :=
  if ht : 0 ≤ t then Or.inl (hyperplaneSign_of_nonneg ht)
  else Or.inr (hyperplaneSign_of_neg (lt_of_not_ge ht))

/-- The square of `Optimization.hyperplaneSign` is identically `1`. -/
@[simp, grind =] lemma hyperplaneSign_sq (t : ℝ) : hyperplaneSign t ^ 2 = 1 := by
  rcases hyperplaneSign_mem_pair t with h | h <;> simp [h]

/-- Self-product identity for `Optimization.hyperplaneSign`. -/
@[simp, grind =] lemma hyperplaneSign_mul_self (t : ℝ) :
    hyperplaneSign t * hyperplaneSign t = 1 := by rw [← sq, hyperplaneSign_sq]

/-- Unit absolute value of `Optimization.hyperplaneSign`. -/
@[simp, grind =] lemma abs_hyperplaneSign (t : ℝ) : |hyperplaneSign t| = 1 := by
  rcases hyperplaneSign_mem_pair t with h | h <;> simp [h]

/-- Polar decomposition `|t| * hyperplaneSign t = t` on `ℝ`. -/
@[simp, grind =] lemma abs_mul_hyperplaneSign (t : ℝ) : |t| * hyperplaneSign t = t := by
  by_cases ht : 0 ≤ t
  · simp [abs_of_nonneg ht, hyperplaneSign_of_nonneg ht]
  · simp [abs_of_neg (lt_of_not_ge ht), hyperplaneSign_of_neg (lt_of_not_ge ht)]

/-- Away from `0`, `Optimization.hyperplaneSign` is odd. -/
lemma hyperplaneSign_neg_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    hyperplaneSign (-t) = -hyperplaneSign t := by
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · simp [hyperplaneSign_of_neg hlt, hyperplaneSign_of_nonneg (show 0 ≤ -t by linarith)]
  · simp [hyperplaneSign_of_nonneg hgt.le, hyperplaneSign_of_neg (show -t < 0 by linarith)]

/-- Positive scalar invariance of `Optimization.hyperplaneSign`. -/
lemma hyperplaneSign_mul_pos {c : ℝ} (hc : 0 < c) (t : ℝ) :
    hyperplaneSign (c * t) = hyperplaneSign t := by
  simp only [hyperplaneSign, mul_nonneg_iff_of_pos_left hc]

private lemma measurable_hyperplaneSign : Measurable hyperplaneSign :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

/-- Random hyperplane rounding of the columns of $V \in \mathbb{R}^{\kappa \times \iota}$. -/
noncomputable def hyperplaneRound {ι κ : Type*} [Fintype κ]
    (V : Matrix κ ι ℝ) (r : κ → ℝ) : ι → ℝ :=
  fun i ↦ hyperplaneSign (dotProduct (fun k ↦ V k i) r)

/-- Definitional unfolding of `Optimization.hyperplaneRound`. -/
lemma hyperplaneRound_def {ι κ : Type*} [Fintype κ] (V : Matrix κ ι ℝ) (r : κ → ℝ) :
    hyperplaneRound V r = fun i ↦ hyperplaneSign (dotProduct (fun k ↦ V k i) r) := by rfl

/-- Coordinate evaluation of `Optimization.hyperplaneRound`. -/
@[simp, grind =] lemma hyperplaneRound_apply {ι κ : Type*} [Fintype κ]
    (V : Matrix κ ι ℝ) (r : κ → ℝ) (i : ι) :
    hyperplaneRound V r i = hyperplaneSign (dotProduct (fun k ↦ V k i) r) := by rfl

private lemma measurable_hyperplaneRound_coord {ι κ : Type*} [Fintype κ]
    (V : Matrix κ ι ℝ) (i : ι) :
    Measurable (fun r : EuclideanSpace ℝ κ ↦ hyperplaneRound V r.ofLp i) :=
  measurable_hyperplaneSign.comp
    ((show Continuous fun r : κ → ℝ ↦ dotProduct (fun k ↦ V k i) r by
      simp only [dotProduct]; fun_prop).comp (PiLp.continuous_ofLp 2 _)).measurable

/-- Positive semidefiniteness of `Matrix.vecMulVec (hyperplaneRound V r) (hyperplaneRound V r)`. -/
theorem posSemidef_vecMulVec_hyperplaneRound {ι κ : Type*} [Fintype κ]
    (V : Matrix κ ι ℝ) (r : κ → ℝ) :
    (Matrix.vecMulVec (hyperplaneRound V r) (hyperplaneRound V r)).PosSemidef := by
  simpa using Matrix.posSemidef_vecMulVec_self_star (hyperplaneRound V r)

/-- Diagonal entries of `Matrix.vecMulVec (hyperplaneRound V r) (hyperplaneRound V r)` equal `1`. -/
@[simp, grind =] theorem vecMulVec_hyperplaneRound_diag {ι κ : Type*} [Fintype κ]
    (V : Matrix κ ι ℝ) (r : κ → ℝ) (i : ι) :
    Matrix.vecMulVec (hyperplaneRound V r) (hyperplaneRound V r) i i = 1 := by
  simp [Matrix.vecMulVec_apply]

/-- On any nonempty finite index set `ι`, the rounded outer-product matrix has rank `1`. -/
theorem rank_vecMulVec_hyperplaneRound {ι κ : Type*} [Finite ι] [Nonempty ι] [Fintype κ]
    (V : Matrix κ ι ℝ) (r : κ → ℝ) :
    (Matrix.vecMulVec (hyperplaneRound V r) (hyperplaneRound V r)).rank = 1 := by
  set z := hyperplaneRound V r; set M := Matrix.vecMulVec z z
  have hle : M.rank ≤ 1 := Matrix.rank_vecMulVec_le z z
  have hne : M.rank ≠ 0 := by
    rw [ne_eq, Matrix.rank_eq_zero_iff]
    intro hzero
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hdiag := congrFun (congrFun hzero i₀) i₀
    simp [M, z, Matrix.vecMulVec_apply] at hdiag
  omega

/-! ### 2. Sheppard's Gaussian Angle Identity -/

private lemma integral_radial_gaussian : ∫ r in Ioi (0 : ℝ), r * Real.exp (-r ^ 2 / 2) = 1 := by
  let g : ℝ → ℝ := fun r ↦ -Real.exp (-r ^ 2 / 2)
  have hderiv : ∀ r ∈ Ici (0 : ℝ), HasDerivAt g (r * Real.exp (-r ^ 2 / 2)) r := fun r _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / 2) (-r) r :=
      ((hasDerivAt_pow 2 r).neg.div_const 2).congr_deriv (by ring)
    exact (((Real.hasDerivAt_exp _).comp r h1).neg).congr_deriv (by ring)
  have hsq : Tendsto (fun r : ℝ ↦ -r ^ 2 / 2) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num))).atBot_div_const (by positivity)
  have hlim : Tendsto g atTop (𝓝 0) := by simpa [g] using (Real.tendsto_exp_atBot.comp hsq).neg
  simpa [g] using integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun r hr ↦ mul_nonneg hr.le (Real.exp_nonneg _)) hlim

private lemma angular_sign_prod_integrableOn (θ a b : ℝ) :
    IntervalIntegrable (fun φ ↦ hyperplaneSign (Real.cos φ) * hyperplaneSign (Real.cos (φ - θ)))
      volume a b :=
  intervalIntegrable_iff.mpr <|
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
      ((measurable_hyperplaneSign.comp Real.continuous_cos.measurable).mul
        (measurable_hyperplaneSign.comp (Real.continuous_cos.comp
          (continuous_id.sub continuous_const)).measurable)).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ by simp)

private lemma intervalIntegral_eq_const_of_eqOn_Ioo {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (h : EqOn f (fun _ ↦ c) (Ioo a b)) : ∫ x in a..b, f x = (b - a) * c := by
  rw [intervalIntegral.integral_of_le hab,
    ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioo h, setIntegral_const,
    Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr hab), smul_eq_mul]

private lemma intervalIntegral_angular_half (θ : ℝ) (hθ : θ ∈ Icc 0 Real.pi) :
    ∫ φ in (-Real.pi / 2)..(Real.pi / 2),
      hyperplaneSign (Real.cos φ) * hyperplaneSign (Real.cos (φ - θ)) = Real.pi - 2 * θ := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (angular_sign_prod_integrableOn θ (-Real.pi / 2) (θ - Real.pi / 2))
    (angular_sign_prod_integrableOn θ (θ - Real.pi / 2) (Real.pi / 2))]
  have hleft : ∫ φ in (-Real.pi / 2)..(θ - Real.pi / 2),
      hyperplaneSign (Real.cos φ) * hyperplaneSign (Real.cos (φ - θ)) =
      ((θ - Real.pi / 2) - (-Real.pi / 2)) * (-1) :=
    intervalIntegral_eq_const_of_eqOn_Ioo (by linarith [hθ.1]) fun φ hφ ↦ by
      have hc1 : 0 < Real.cos φ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], by linarith [hφ.2, hθ.2]⟩
      have hc2 : 0 < Real.cos (φ - θ + Real.pi) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, hθ.2], by linarith [hφ.2]⟩
      simp [hyperplaneSign_of_nonneg hc1.le, hyperplaneSign_of_neg
        (show Real.cos (φ - θ) < 0 by linarith [Real.cos_add_pi (φ - θ), hc2])]
  have hright : ∫ φ in (θ - Real.pi / 2)..(Real.pi / 2),
      hyperplaneSign (Real.cos φ) * hyperplaneSign (Real.cos (φ - θ)) =
      (Real.pi / 2 - (θ - Real.pi / 2)) * 1 :=
    intervalIntegral_eq_const_of_eqOn_Ioo (by linarith [hθ.2]) fun φ hφ ↦ by
      have hc1 : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, hθ.1], hφ.2⟩
      have hc2 : 0 < Real.cos (φ - θ) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], by linarith [hφ.2, hθ.1]⟩
      simp [hyperplaneSign_of_nonneg hc1.le, hyperplaneSign_of_nonneg hc2.le]
  rw [hleft, hright]; ring

private lemma ae_angular_shift_pi (θ : ℝ) (hθ : θ ∈ Icc 0 Real.pi) :
    ∀ᵐ u ∂volume, u ∈ Ioo (-Real.pi / 2) (Real.pi / 2) →
      (hyperplaneSign (Real.cos (u - Real.pi)) * hyperplaneSign (Real.cos (u - Real.pi - θ)) =
        hyperplaneSign (Real.cos u) * hyperplaneSign (Real.cos (u - θ))) ∧
      (hyperplaneSign (Real.cos (u + Real.pi)) * hyperplaneSign (Real.cos (u + Real.pi - θ)) =
        hyperplaneSign (Real.cos u) * hyperplaneSign (Real.cos (u - θ))) := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (θ - Real.pi / 2))] with u hne hu
  have hc1 : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1], hu.2⟩
  have hc2 : Real.cos (u - θ) ≠ 0 := by
    rcases lt_or_gt_of_ne (Set.mem_compl_singleton_iff.mp hne) with hlt | hgt
    · have hp : 0 < Real.cos (u - θ + Real.pi) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, hθ.2], by linarith [hlt]⟩
      linarith [Real.cos_add_pi (u - θ)]
    · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hgt], by linarith [hu.2, hθ.1]⟩).ne'
  simp [Real.cos_sub_pi, Real.cos_add_pi, show u - Real.pi - θ = (u - θ) - Real.pi by ring,
    show u + Real.pi - θ = (u - θ) + Real.pi by ring,
    hyperplaneSign_neg_of_ne_zero hc1.ne', hyperplaneSign_neg_of_ne_zero hc2]

private lemma setIntegral_angular_full (θ : ℝ) (hθ : θ ∈ Icc 0 Real.pi) :
    ∫ φ in Ioo (-Real.pi) Real.pi,
      hyperplaneSign (Real.cos φ) * hyperplaneSign (Real.cos (φ - θ)) = 2 * Real.pi - 4 * θ := by
  let f : ℝ → ℝ := fun φ ↦ hyperplaneSign (Real.cos φ) * hyperplaneSign (Real.cos (φ - θ))
  rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    ← intervalIntegral.integral_add_adjacent_intervals
      (angular_sign_prod_integrableOn θ (-Real.pi) (-Real.pi / 2))
      (angular_sign_prod_integrableOn θ (-Real.pi / 2) Real.pi),
    ← intervalIntegral.integral_add_adjacent_intervals
      (angular_sign_prod_integrableOn θ (-Real.pi / 2) (Real.pi / 2))
      (angular_sign_prod_integrableOn θ (Real.pi / 2) Real.pi)]
  have h1 : ∫ φ in (-Real.pi)..(-Real.pi / 2), f φ = ∫ u in (0 : ℝ)..(Real.pi / 2), f u := by
    have hs := intervalIntegral.integral_comp_sub_right f Real.pi (a := 0) (b := Real.pi / 2)
    rw [show (0 : ℝ) - Real.pi = -Real.pi by ring,
      show Real.pi / 2 - Real.pi = -Real.pi / 2 by ring] at hs; rw [← hs]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_angular_shift_pi θ hθ,
      compl_mem_ae_iff.mpr (measure_singleton (Real.pi / 2))] with u hsh hne hm
    rw [uIoc_of_le (by positivity)] at hm
    exact (hsh ⟨by linarith [hm.1, Real.pi_pos], lt_of_le_of_ne hm.2 hne⟩).1
  have h2 : ∫ φ in (Real.pi / 2)..Real.pi, f φ = ∫ u in (-Real.pi / 2)..(0 : ℝ), f u := by
    have ha := intervalIntegral.integral_comp_add_right f Real.pi (a := -Real.pi / 2) (b := 0)
    rw [show -Real.pi / 2 + Real.pi = Real.pi / 2 by ring,
      show (0 : ℝ) + Real.pi = Real.pi by ring] at ha; rw [← ha]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_angular_shift_pi θ hθ,
      compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with u hsh hne hm
    rw [uIoc_of_le (by linarith [Real.pi_pos])] at hm
    exact (hsh ⟨hm.1, by linarith [lt_of_le_of_ne hm.2 hne, Real.pi_pos]⟩).2
  have hcomb := intervalIntegral.integral_add_adjacent_intervals
    (angular_sign_prod_integrableOn θ (-Real.pi / 2) 0)
    (angular_sign_prod_integrableOn θ 0 (Real.pi / 2))
  linarith [intervalIntegral_angular_half θ hθ]

/-- **Planar Sheppard's Gaussian angle formula**: for $\theta \in [0, \pi]$ and independent
$(X, Y) \sim \mathcal{N}(0, 1) \otimes \mathcal{N}(0, 1)$,
$\mathbb{E}[\mathrm{hyperplaneSign}(X)\,\mathrm{hyperplaneSign}(\cos\theta\,X + \sin\theta\,Y)]
= 1 - \frac{2}{\pi}\theta$. -/
theorem integral_hyperplaneSign_mul_prod_gaussianReal {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) :
    ∫ p : ℝ × ℝ, hyperplaneSign p.1 * hyperplaneSign (Real.cos θ * p.1 + Real.sin θ * p.2)
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = 1 - (2 / Real.pi) * θ := by
  let g : ℝ × ℝ → ℝ := fun p ↦
    hyperplaneSign p.1 * hyperplaneSign (Real.cos θ * p.1 + Real.sin θ * p.2)
  have hg_meas : Measurable g := (measurable_hyperplaneSign.comp measurable_fst).mul
    (measurable_hyperplaneSign.comp
      ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)))
  have hg_int : Integrable g ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by simp [g])
  have hp_pdf := (integrable_gaussianPDFReal 0 1).mul_prod (integrable_gaussianPDFReal 0 1)
  have hpdf_int : Integrable (fun p : ℝ × ℝ ↦
      gaussianPDFReal 0 1 p.1 * gaussianPDFReal 0 1 p.2 * g p) (volume.prod volume) :=
    hp_pdf.mono' (hp_pdf.aestronglyMeasurable.mul hg_meas.aestronglyMeasurable)
      (ae_of_all _ fun p ↦ by simp [g, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _)])
  have hdens : ∫ p, g p ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ∫ p : ℝ × ℝ, (2 * Real.pi)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) * g p := by
    rw [MeasureTheory.integral_prod g hg_int]
    simp_rw [integral_gaussianReal_eq_integral_smul one_ne_zero, smul_eq_mul,
      ← MeasureTheory.integral_const_mul]
    have hvol := (MeasureTheory.integral_prod
      (fun p : ℝ × ℝ ↦ gaussianPDFReal 0 1 p.1 * gaussianPDFReal 0 1 p.2 * g p) hpdf_int).symm
    change _ = ∫ p : ℝ × ℝ,
      (2 * Real.pi)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) * g p ∂(volume.prod volume)
    refine (Eq.trans (by congr 1 with x; congr 1 with y; ring) hvol).trans
      (integral_congr_ae (ae_of_all _ fun p ↦ ?_))
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    rw [show (√(2 * Real.pi))⁻¹ * Real.exp (-p.1 ^ 2 / 2) *
        ((√(2 * Real.pi))⁻¹ * Real.exp (-p.2 ^ 2 / 2)) * g p =
        ((√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹) *
        (Real.exp (-p.1 ^ 2 / 2) * Real.exp (-p.2 ^ 2 / 2)) * g p by ring,
      ← mul_inv, Real.mul_self_sqrt (by positivity), ← Real.exp_add,
      show -p.1 ^ 2 / 2 + -p.2 ^ 2 / 2 = -(p.1 ^ 2 + p.2 ^ 2) / 2 by ring]
  rw [hdens, ← integral_comp_polarCoord_symm, polarCoord_target]
  have hpolar : EqOn
      (fun q : ℝ × ℝ ↦ q.1 • ((2 * Real.pi)⁻¹ *
        Real.exp (-((polarCoord.symm q).1 ^ 2 + (polarCoord.symm q).2 ^ 2) / 2) *
          g (polarCoord.symm q)))
      (fun q : ℝ × ℝ ↦ (q.1 * Real.exp (-q.1 ^ 2 / 2)) * ((2 * Real.pi)⁻¹ *
        (hyperplaneSign (Real.cos q.2) * hyperplaneSign (Real.cos (q.2 - θ)))))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
    rintro ⟨r, φ⟩ ⟨hr, _⟩; simp only [polarCoord_symm_apply, smul_eq_mul, g]
    have hrad : (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 := by
      linear_combination r ^ 2 * Real.cos_sq_add_sin_sq φ
    rw [hrad, show Real.cos θ * (r * Real.cos φ) + Real.sin θ * (r * Real.sin φ) =
      r * Real.cos (φ - θ) by rw [Real.cos_sub]; ring,
      hyperplaneSign_mul_pos hr, hyperplaneSign_mul_pos hr]; ring
  rw [MeasureTheory.setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hpolar]
  have hprod_eq := MeasureTheory.setIntegral_prod_mul (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ)) (fun r : ℝ ↦ r * Real.exp (-r ^ 2 / 2))
    (fun φ : ℝ ↦ (2 * Real.pi)⁻¹ *
      (hyperplaneSign (Real.cos φ) * hyperplaneSign (Real.cos (φ - θ))))
    (Ioi (0 : ℝ)) (Ioo (-Real.pi) Real.pi)
  change ∫ z in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, (z.1 * Real.exp (-z.1 ^ 2 / 2)) *
    ((2 * Real.pi)⁻¹ * (hyperplaneSign (Real.cos z.2) * hyperplaneSign (Real.cos (z.2 - θ))))
    ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) = _
  rw [hprod_eq, integral_radial_gaussian, one_mul, MeasureTheory.integral_const_mul,
    setIntegral_angular_full θ hθ]
  field_simp [Real.pi_ne_zero]; ring

private lemma inner_toLp_two {κ : Type*} [Fintype κ] (u v : κ → ℝ) :
    ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫ = dotProduct u v := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma norm_toLp_two_sq {κ : Type*} [Fintype κ] (u : κ → ℝ) :
    ‖WithLp.toLp 2 u‖ ^ 2 = dotProduct u u := by rw [← real_inner_self_eq_norm_sq, inner_toLp_two]

private lemma aemeasurable_dotProduct_ofLp {κ : Type*} [Fintype κ] (u : κ → ℝ)
    (μ : Measure (EuclideanSpace ℝ κ)) :
    AEMeasurable (fun r : EuclideanSpace ℝ κ ↦ dotProduct u r.ofLp) μ :=
  ((show Continuous fun r : κ → ℝ ↦ dotProduct u r by
    simp only [dotProduct]; fun_prop).comp (PiLp.continuous_ofLp 2 _)).measurable.aemeasurable

/-- Pushing `ProbabilityTheory.stdGaussian (EuclideanSpace ℝ κ)` forward along
`r ↦ dotProduct u r.ofLp` for unit `u` yields `gaussianReal 0 1`. -/
theorem stdGaussian_map_dotProduct {κ : Type*} [Fintype κ] {u : κ → ℝ} (hu : dotProduct u u = 1) :
    (stdGaussian (EuclideanSpace ℝ κ)).map (fun r ↦ dotProduct u r.ofLp) = gaussianReal 0 1 := by
  have hnorm : ‖WithLp.toLp 2 u‖ = 1 := by
    nlinarith [norm_toLp_two_sq u, norm_nonneg (WithLp.toLp 2 u)]
  have hfun : (fun r : EuclideanSpace ℝ κ ↦ dotProduct u r.ofLp) =
      fun r ↦ ⟪r, WithLp.toLp 2 u⟫ :=
    funext fun r ↦ by rw [real_inner_comm, ← inner_toLp_two]
  rw [hfun]
  exact TauCeti.Probability.map_inner_stdGaussian_of_norm_eq_one hnorm

/-- Pushing `ProbabilityTheory.stdGaussian (EuclideanSpace ℝ κ)` forward along an orthonormal pair
of linear functionals yields `(gaussianReal 0 1).prod (gaussianReal 0 1)`. -/
theorem stdGaussian_map_dotProduct_pair {κ : Type*} [Fintype κ] {e₁ e₂ : κ → ℝ}
    (he₁ : dotProduct e₁ e₁ = 1) (he₂ : dotProduct e₂ e₂ = 1) (horth : dotProduct e₁ e₂ = 0) :
    (stdGaussian (EuclideanSpace ℝ κ)).map
        (fun r ↦ (dotProduct e₁ r.ofLp, dotProduct e₂ r.ofLp)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  let u₁ : EuclideanSpace ℝ κ := WithLp.toLp 2 e₁
  let u₂ : EuclideanSpace ℝ κ := WithLp.toLp 2 e₂
  have hfun₁ : (fun r : EuclideanSpace ℝ κ ↦ dotProduct e₁ r.ofLp) = fun r ↦ ⟪u₁, r⟫ :=
    funext fun r ↦ (inner_toLp_two e₁ r.ofLp).symm
  have hfun₂ : (fun r : EuclideanSpace ℝ κ ↦ dotProduct e₂ r.ofLp) = fun r ↦ ⟪u₂, r⟫ :=
    funext fun r ↦ (inner_toLp_two e₂ r.ofLp).symm
  have hgauss : HasGaussianLaw
      (fun r : EuclideanSpace ℝ κ ↦ (dotProduct e₁ r.ofLp, dotProduct e₂ r.ofLp))
      (stdGaussian (EuclideanSpace ℝ κ)) := by
    let L : EuclideanSpace ℝ κ →L[ℝ] ℝ × ℝ := (innerSL ℝ u₁).prod (innerSL ℝ u₂)
    have hpair : (fun r : EuclideanSpace ℝ κ ↦ (dotProduct e₁ r.ofLp, dotProduct e₂ r.ofLp)) =
        fun r ↦ L r := funext fun r ↦ Prod.ext (congrFun hfun₁ r) (congrFun hfun₂ r)
    rw [hpair]
    exact ⟨L.continuous.measurable.aemeasurable, isGaussian_map L⟩
  have hcov : cov[fun r : EuclideanSpace ℝ κ ↦ dotProduct e₁ r.ofLp,
      fun r : EuclideanSpace ℝ κ ↦ dotProduct e₂ r.ofLp;
      stdGaussian (EuclideanSpace ℝ κ)] = 0 := by
    rw [hfun₁, hfun₂, TauCeti.Probability.covariance_inner_stdGaussian, inner_toLp_two, horth]
  rw [(indepFun_iff_map_prod_eq_prod_map_map (aemeasurable_dotProduct_ofLp e₁ _)
    (aemeasurable_dotProduct_ofLp e₂ _)).mp (hgauss.indepFun_of_covariance_eq_zero hcov),
    stdGaussian_map_dotProduct he₁, stdGaussian_map_dotProduct he₂]

private lemma dotProduct_mem_Icc_of_unit {κ : Type*} [Fintype κ] {u v : κ → ℝ}
    (hu : ‖WithLp.toLp 2 u‖ = 1) (hv : ‖WithLp.toLp 2 v‖ = 1) :
    dotProduct u v ∈ Icc (-1 : ℝ) 1 := abs_le.mp <| by
  rw [← inner_toLp_two]; exact (abs_real_inner_le_norm _ _).trans_eq (by rw [hu, hv, mul_one])

/-- **Sheppard's Gaussian angle identity (1899)**: for unit Euclidean vectors `u, v : κ → ℝ`,
$\mathbb{E}_{r \sim \mathcal{N}(0, I_\kappa)}[\mathrm{hyperplaneSign}(\langle u, r \rangle)\,
\mathrm{hyperplaneSign}(\langle v, r \rangle)] = 1 - \frac{2}{\pi}\arccos(\langle u, v \rangle)$. -/
theorem integral_hyperplaneSign_mul_gaussian {κ : Type*} [Fintype κ] {u v : κ → ℝ}
    (hu : ‖WithLp.toLp 2 u‖ = 1) (hv : ‖WithLp.toLp 2 v‖ = 1) :
    ∫ r : EuclideanSpace ℝ κ,
        hyperplaneSign (dotProduct u r.ofLp) * hyperplaneSign (dotProduct v r.ofLp)
        ∂(stdGaussian (EuclideanSpace ℝ κ)) =
      1 - (2 / Real.pi) * Real.arccos (dotProduct u v) := by
  have hu_dot : dotProduct u u = 1 := by rw [← norm_toLp_two_sq, hu, one_pow]
  have hmem : dotProduct u v ∈ Icc (-1 : ℝ) 1 := dotProduct_mem_Icc_of_unit hu hv
  rcases eq_or_lt_of_le hmem.2 with h1 | hlt1
  · have hdiff : ‖WithLp.toLp 2 u - WithLp.toLp 2 v‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, inner_toLp_two, hu, hv, h1]; ring
    have huv : u = v :=
      congr_arg WithLp.ofLp (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff)))
    subst huv
    simp [hu_dot, Real.arccos_one]
  · rcases eq_or_lt_of_le hmem.1 with hm1 | hgt_m1
    · have hsum : ‖WithLp.toLp 2 u + WithLp.toLp 2 v‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, inner_toLp_two, hu, hv, ← hm1]; ring
      have hv_eq : v = -u := congr_arg WithLp.ofLp <| eq_neg_iff_add_eq_zero.mpr <| by
        rw [add_comm]; exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsum)
      rw [← hm1, hv_eq, Real.arccos_neg_one]; simp only [neg_dotProduct]
      have hf_meas : Measurable (fun x : ℝ ↦ hyperplaneSign x * hyperplaneSign (-x)) :=
        measurable_hyperplaneSign.mul (measurable_hyperplaneSign.comp measurable_neg)
      have hint := integral_map (aemeasurable_dotProduct_ofLp u _)
        hf_meas.aestronglyMeasurable (μ := stdGaussian (EuclideanSpace ℝ κ))
      rw [stdGaussian_map_dotProduct hu_dot] at hint; rw [← hint]
      have hpi := integral_hyperplaneSign_mul_prod_gaussianReal
        (θ := Real.pi) ⟨Real.pi_pos.le, le_rfl⟩
      simp only [Real.cos_pi, Real.sin_pi, zero_mul, add_zero, neg_one_mul] at hpi
      have hprod := MeasureTheory.integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
        (fun x : ℝ ↦ hyperplaneSign x * hyperplaneSign (-x)) (fun _ : ℝ ↦ (1 : ℝ))
      simp only [mul_one, integral_const, probReal_univ, one_smul] at hprod
      exact hprod.symm.trans hpi
    · set c := dotProduct u v; set θ := Real.arccos c
      have hθ : θ ∈ Icc 0 Real.pi := ⟨Real.arccos_nonneg c, Real.arccos_le_pi c⟩
      have hcos : Real.cos θ = c := Real.cos_arccos hmem.1 hmem.2
      have h1mc2 : 0 < 1 - c ^ 2 := by nlinarith
      have hsin_pos : 0 < Real.sin θ := by rw [Real.sin_arccos]; exact Real.sqrt_pos.mpr h1mc2
      let E₂ : EuclideanSpace ℝ κ := (Real.sin θ)⁻¹ • (WithLp.toLp 2 v - c • WithLp.toLp 2 u)
      let e₂ : κ → ℝ := E₂.ofLp
      have horth : dotProduct u e₂ = 0 := by
        rw [← inner_toLp_two, show WithLp.toLp 2 e₂ = E₂ from rfl]
        simp [E₂, inner_smul_right, inner_sub_right, inner_toLp_two, hu, show u ⬝ᵥ v = c from rfl]
      have he₂_dot : dotProduct e₂ e₂ = 1 := by
        rw [← norm_toLp_two_sq, show WithLp.toLp 2 e₂ = E₂ from rfl, norm_smul, mul_pow,
          Real.norm_eq_abs, sq_abs, norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
          inner_smul_right, real_inner_comm, inner_toLp_two, hu, hv]
        have hsin_sq : Real.sin θ ^ 2 = 1 - c ^ 2 := by rw [Real.sin_arccos, Real.sq_sqrt h1mc2.le]
        rw [show dotProduct u v = c from rfl]; field_simp [hsin_pos.ne']
        linear_combination -hsin_sq
      have hv_decomp : ∀ r : EuclideanSpace ℝ κ,
          dotProduct v r.ofLp =
            Real.cos θ * dotProduct u r.ofLp + Real.sin θ * dotProduct e₂ r.ofLp := fun r ↦ by
        simp only [e₂, E₂, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply,
          smul_eq_mul, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [hcos]; field_simp [hsin_pos.ne']; ring
      simp_rw [hv_decomp]
      let F : ℝ × ℝ → ℝ := fun p ↦
        hyperplaneSign p.1 * hyperplaneSign (Real.cos θ * p.1 + Real.sin θ * p.2)
      have hF_meas : Measurable F := (measurable_hyperplaneSign.comp measurable_fst).mul
        (measurable_hyperplaneSign.comp
          ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)))
      have hint := integral_map
        ((aemeasurable_dotProduct_ofLp u _).prodMk (aemeasurable_dotProduct_ofLp e₂ _))
        hF_meas.aestronglyMeasurable (μ := stdGaussian (EuclideanSpace ℝ κ))
      rw [stdGaussian_map_dotProduct_pair hu_dot he₂_dot horth] at hint
      exact hint.symm.trans (integral_hyperplaneSign_mul_prod_gaussianReal hθ)

/-! ### 3. Goemans–Williamson Constant and General QUBO / MaxCut Rounding Bounds -/

/-- The Goemans–Williamson rounding constant
$\alpha_{\mathrm{GW}} := \inf_{x \in (-1, 1)} \frac{\arccos(x) / \pi}{(1 - x) / 2}$. -/
noncomputable def goemansWilliamsonAlpha : ℝ :=
  sInf ((fun x : ℝ ↦ (Real.arccos x / Real.pi) / ((1 - x) / 2)) '' Ioo (-1) 1)

/-- Definitional unfolding of `Optimization.goemansWilliamsonAlpha`. -/
lemma goemansWilliamsonAlpha_def : goemansWilliamsonAlpha =
    sInf ((fun x : ℝ ↦ (Real.arccos x / Real.pi) / ((1 - x) / 2)) '' Ioo (-1) 1) := by rfl

/-- Reflection symmetry $x \mapsto -x$ for `Optimization.goemansWilliamsonAlpha`. -/
theorem goemansWilliamsonAlpha_eq_symm : goemansWilliamsonAlpha =
    sInf ((fun x : ℝ ↦ (1 - Real.arccos x / Real.pi) / ((1 + x) / 2)) '' Ioo (-1) 1) := by
  rw [goemansWilliamsonAlpha_def]; congr 1; ext y; constructor <;>
    (rintro ⟨x, hx, rfl⟩; refine ⟨-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩;
      dsimp only; rw [Real.arccos_neg]; field_simp [Real.pi_ne_zero]; ring)

private lemma two_div_pi_mem_lowerBounds_gw :
    ∀ y ∈ (fun x : ℝ ↦ (Real.arccos x / Real.pi) / ((1 - x) / 2)) '' Ioo (-1) 1,
      2 / Real.pi ≤ y := by
  rintro _ ⟨x, hx, rfl⟩; dsimp only; have h1mx : 0 < 1 - x := by linarith [hx.2]
  have hbound : 1 - x ≤ Real.arccos x := calc
    1 - x = Real.cos 0 - Real.cos (Real.arccos x) := by
      rw [Real.cos_zero, Real.cos_arccos hx.1.le hx.2.le]
    _ ≤ |0 - Real.arccos x| := (le_abs_self _).trans (Real.abs_cos_sub_cos_le 0 (Real.arccos x))
    _ = Real.arccos x := by rw [zero_sub, abs_neg, abs_of_nonneg (Real.arccos_nonneg x)]
  rw [show (Real.arccos x / Real.pi) / ((1 - x) / 2) = (2 / Real.pi) * (Real.arccos x / (1 - x)) by
    field_simp [Real.pi_ne_zero, h1mx.ne']]
  exact le_mul_of_one_le_right (by positivity) ((one_le_div h1mx).mpr hbound)

private lemma bddBelow_goemansWilliamson_image :
    BddBelow ((fun x : ℝ ↦ (Real.arccos x / Real.pi) / ((1 - x) / 2)) '' Ioo (-1) 1) :=
  ⟨2 / Real.pi, two_div_pi_mem_lowerBounds_gw⟩

/-- Explicit analytic lower bound $2 / \pi \le \alpha_{\mathrm{GW}}$. -/
theorem two_div_pi_le_goemansWilliamsonAlpha : 2 / Real.pi ≤ goemansWilliamsonAlpha :=
  le_csInf (Nonempty.image _ ⟨0, by norm_num, by norm_num⟩) two_div_pi_mem_lowerBounds_gw

/-- Strict positivity of `Optimization.goemansWilliamsonAlpha`. -/
theorem goemansWilliamsonAlpha_pos : 0 < goemansWilliamsonAlpha :=
  lt_of_lt_of_le (by positivity) two_div_pi_le_goemansWilliamsonAlpha

/-- Explicit rational upper bound $\alpha_{\mathrm{GW}} \le 8 / 9$, witnessed at $x = -1/2$. -/
theorem goemansWilliamsonAlpha_le_eight_ninths : goemansWilliamsonAlpha ≤ 8 / 9 := by
  rw [goemansWilliamsonAlpha_def]
  refine (csInf_le bddBelow_goemansWilliamson_image
    ⟨-1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩).trans_eq ?_; dsimp only
  have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  rw [show Real.arccos (-1 / 2) = 2 * Real.pi / 3 by
    rw [← hcos, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]]
  field_simp [Real.pi_ne_zero]; ring

/-- The Goemans–Williamson constant satisfies $\alpha_{\mathrm{GW}} < 1$. -/
theorem goemansWilliamsonAlpha_lt_one : goemansWilliamsonAlpha < 1 :=
  lt_of_le_of_lt goemansWilliamsonAlpha_le_eight_ninths (by norm_num)

/-- Fundamental negative-weight Goemans–Williamson inequality on $[-1, 1]$. -/
theorem goemansWilliamson_arccos_ge {t : ℝ} (ht : t ∈ Icc (-1) 1) :
    goemansWilliamsonAlpha * ((1 - t) / 2) ≤ Real.arccos t / Real.pi := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt1
  · simp [Real.arccos_one]
  · rcases eq_or_lt_of_le ht.1 with hm1 | hgt_m1
    · rw [← hm1, Real.arccos_neg_one, div_self Real.pi_ne_zero]
      linarith [goemansWilliamsonAlpha_lt_one]
    · exact (le_div_iff₀ (show 0 < (1 - t) / 2 by linarith)).mp
        (csInf_le bddBelow_goemansWilliamson_image ⟨t, ⟨hgt_m1, hlt1⟩, rfl⟩)

/-- Fundamental positive-weight Goemans–Williamson inequality on $[-1, 1]$. -/
theorem goemansWilliamson_one_sub_arccos_ge {t : ℝ} (ht : t ∈ Icc (-1) 1) :
    goemansWilliamsonAlpha * ((1 + t) / 2) ≤ 1 - Real.arccos t / Real.pi := by
  have h := goemansWilliamson_arccos_ge (t := -t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [Real.arccos_neg, show (Real.pi - Real.arccos t) / Real.pi = 1 - Real.arccos t / Real.pi by
    field_simp [Real.pi_ne_zero]] at h; linarith

/-- Unified signed Goemans–Williamson bound for $t \in [-1, 1]$ and $s \in \{-1, 1\}$. -/
theorem goemansWilliamson_signed_arccos_bound {t s : ℝ}
    (ht : t ∈ Icc (-1) 1) (hs : s ∈ ({-1, 1} : Set ℝ)) :
    s * goemansWilliamsonAlpha * t + (goemansWilliamsonAlpha - 1) ≤
      s * (1 - (2 / Real.pi) * Real.arccos t) := by
  rw [show (2 / Real.pi) * Real.arccos t = 2 * (Real.arccos t / Real.pi) by ring]
  rcases Set.mem_insert_iff.mp hs with rfl | hs1
  · linarith [goemansWilliamson_arccos_ge ht]
  · rw [Set.mem_singleton_iff.mp hs1]; linarith [goemansWilliamson_one_sub_arccos_ge ht]

/-- Expected binary quadratic objective $\mathbb{E}[z(r)^\top W z(r)]$ under
`ProbabilityTheory.stdGaussian (EuclideanSpace ℝ κ)`. -/
noncomputable def expectedHyperplaneQubo {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : Matrix ι ι ℝ) (V : Matrix κ ι ℝ) : ℝ :=
  ∫ r : EuclideanSpace ℝ κ,
    dotProduct (hyperplaneRound V r.ofLp) (W.mulVec (hyperplaneRound V r.ofLp))
    ∂(stdGaussian (EuclideanSpace ℝ κ))

/-- Definitional unfolding of `Optimization.expectedHyperplaneQubo`. -/
lemma expectedHyperplaneQubo_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : Matrix ι ι ℝ) (V : Matrix κ ι ℝ) : expectedHyperplaneQubo W V =
      ∫ r : EuclideanSpace ℝ κ,
        dotProduct (hyperplaneRound V r.ofLp) (W.mulVec (hyperplaneRound V r.ofLp))
        ∂(stdGaussian (EuclideanSpace ℝ κ)) := by rfl

private lemma integrable_hyperplaneRound_pair {ι κ : Type*} [Fintype κ]
    (V : Matrix κ ι ℝ) (i j : ι) :
    Integrable
      (fun r : EuclideanSpace ℝ κ ↦ hyperplaneRound V r.ofLp i * hyperplaneRound V r.ofLp j)
      (stdGaussian (EuclideanSpace ℝ κ)) :=
  Integrable.of_bound ((measurable_hyperplaneRound_coord V i).mul
    (measurable_hyperplaneRound_coord V j)).aestronglyMeasurable 1
    (ae_of_all _ fun _ ↦ by simp [hyperplaneRound])

private lemma qubo_dotProduct_eq_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : Matrix ι ι ℝ) (V : Matrix κ ι ℝ) (r : κ → ℝ) :
    dotProduct (hyperplaneRound V r) (W.mulVec (hyperplaneRound V r)) =
      ∑ i : ι, ∑ j : ι, W i j * (hyperplaneRound V r i * hyperplaneRound V r j) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma integrable_qubo_dotProduct {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : Matrix ι ι ℝ) (V : Matrix κ ι ℝ) :
    Integrable (fun r : EuclideanSpace ℝ κ ↦
      dotProduct (hyperplaneRound V r.ofLp) (W.mulVec (hyperplaneRound V r.ofLp)))
      (stdGaussian (EuclideanSpace ℝ κ)) := by
  simp_rw [qubo_dotProduct_eq_sum]
  exact integrable_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ (integrable_hyperplaneRound_pair V i j).const_mul (W i j)

private lemma unit_column_norm {ι κ : Type*} [Fintype κ] {V : Matrix κ ι ℝ}
    (hV : ∀ i : ι, (Vᵀ * V) i i = 1) (i : ι) : ‖WithLp.toLp 2 (fun k ↦ V k i)‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 (fun k ↦ V k i)‖ ^ 2 = 1 := by
    rw [norm_toLp_two_sq]; simpa [Matrix.mul_apply, dotProduct] using hV i
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun k ↦ V k i))]

/-- Closed-form arccosine evaluation of `Optimization.expectedHyperplaneQubo` on unit columns. -/
theorem expectedHyperplaneQubo_eq_arccos_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : Matrix ι ι ℝ) {V : Matrix κ ι ℝ} (hV : ∀ i : ι, (Vᵀ * V) i i = 1) :
    expectedHyperplaneQubo W V =
      ∑ i : ι, ∑ j : ι, W i j * (1 - (2 / Real.pi) * Real.arccos ((Vᵀ * V) i j)) := by
  rw [expectedHyperplaneQubo_def]; simp_rw [qubo_dotProduct_eq_sum]
  rw [integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ (integrable_hyperplaneRound_pair V i j).const_mul (W i j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (integrable_hyperplaneRound_pair V i j).const_mul (W i j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul]; congr 1; simp only [hyperplaneRound_apply]
  have hshep := integral_hyperplaneSign_mul_gaussian (unit_column_norm hV i) (unit_column_norm hV j)
  rwa [show dotProduct (fun k ↦ V k i) (fun k ↦ V k j) = (Vᵀ * V) i j by
    simp [Matrix.mul_apply, dotProduct]] at hshep

/-- **Goemans–Williamson General QUBO Rounding Guarantee**: for any weight matrix $W$ and
unit-column factor matrix $V$ (`(Vᵀ * V) i i = 1`),
$\mathbb{E}[z(r)^\top W z(r)] \ge \alpha_{\mathrm{GW}}\,\mathrm{tr}(W V^\top V)
- (1 - \alpha_{\mathrm{GW}}) \sum_{i, j} |W_{i j}|$. -/
theorem goemansWilliamson_expected_qubo_ge {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : Matrix ι ι ℝ) {V : Matrix κ ι ℝ} (hV : ∀ i : ι, (Vᵀ * V) i i = 1) :
    goemansWilliamsonAlpha * (W * (Vᵀ * V)).trace -
        (1 - goemansWilliamsonAlpha) * ∑ i : ι, ∑ j : ι, |W i j| ≤ expectedHyperplaneQubo W V := by
  rw [expectedHyperplaneQubo_eq_arccos_sum W hV]
  have htrace : (W * (Vᵀ * V)).trace = ∑ i : ι, ∑ j : ι, W i j * (Vᵀ * V) i j := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [htrace, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have ht : (Vᵀ * V) i j ∈ Icc (-1 : ℝ) 1 := by
    rw [show (Vᵀ * V) i j = dotProduct (fun k ↦ V k i) (fun k ↦ V k j) by
      simp [Matrix.mul_apply, dotProduct]]
    exact dotProduct_mem_Icc_of_unit (unit_column_norm hV i) (unit_column_norm hV j)
  have hs : hyperplaneSign (W i j) ∈ ({-1, 1} : Set ℝ) := by
    rcases hyperplaneSign_mem_pair (W i j) with h | h <;> simp [h]
  have hbound := mul_le_mul_of_nonneg_left
    (goemansWilliamson_signed_arccos_bound ht hs) (abs_nonneg (W i j))
  have hw_eq := abs_mul_hyperplaneSign (W i j)
  calc goemansWilliamsonAlpha * (W i j * (Vᵀ * V) i j) - (1 - goemansWilliamsonAlpha) * |W i j|
      = |W i j| * (hyperplaneSign (W i j) * goemansWilliamsonAlpha * (Vᵀ * V) i j +
          (goemansWilliamsonAlpha - 1)) := by
            linear_combination -goemansWilliamsonAlpha * (Vᵀ * V) i j * hw_eq
    _ ≤ |W i j| * (hyperplaneSign (W i j) *
          (1 - (2 / Real.pi) * Real.arccos ((Vᵀ * V) i j))) := hbound
    _ = W i j * (1 - (2 / Real.pi) * Real.arccos ((Vᵀ * V) i j)) := by
          linear_combination (1 - (2 / Real.pi) * Real.arccos ((Vᵀ * V) i j)) * hw_eq

/-- **Goemans–Williamson MaxCut Rounding Guarantee (1995)**: for nonnegative edge weights `w` and
unit-column factor matrix `V`, the expected rounded cut weight is at least $\alpha_{\mathrm{GW}}$
times the SDP relaxation value. -/
theorem goemansWilliamson_expected_maxCut_ge {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → ι → ℝ) (hw : ∀ i j, 0 ≤ w i j) {V : Matrix κ ι ℝ} (hV : ∀ i : ι, (Vᵀ * V) i i = 1) :
    goemansWilliamsonAlpha * (∑ i : ι, ∑ j : ι, w i j * (1 - (Vᵀ * V) i j) / 4) ≤
      ∫ r : EuclideanSpace ℝ κ, (∑ i : ι, ∑ j : ι,
        w i j * (1 - hyperplaneRound V r.ofLp i * hyperplaneRound V r.ofLp j) / 4)
        ∂(stdGaussian (EuclideanSpace ℝ κ)) := by
  let W : Matrix ι ι ℝ := Matrix.of fun i j ↦ -w i j / 4
  have hqubo := goemansWilliamson_expected_qubo_ge W hV
  have hcut_eq : ∫ r : EuclideanSpace ℝ κ, (∑ i : ι, ∑ j : ι,
      w i j * (1 - hyperplaneRound V r.ofLp i * hyperplaneRound V r.ofLp j) / 4)
      ∂(stdGaussian (EuclideanSpace ℝ κ)) =
      (∑ i : ι, ∑ j : ι, w i j / 4) + expectedHyperplaneQubo W V := by
    have hpt : (fun r : EuclideanSpace ℝ κ ↦ ∑ i : ι, ∑ j : ι,
        w i j * (1 - hyperplaneRound V r.ofLp i * hyperplaneRound V r.ofLp j) / 4) =
        fun r ↦ (∑ i : ι, ∑ j : ι, w i j / 4) +
          dotProduct (hyperplaneRound V r.ofLp) (W.mulVec (hyperplaneRound V r.ofLp)) := by
      ext r; simp only [dotProduct, Matrix.mulVec, W, Matrix.of_apply, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpt, integral_add (integrable_const _) (integrable_qubo_dotProduct W V), integral_const,
      probReal_univ, one_smul, expectedHyperplaneQubo_def]
  have htrace : (W * (Vᵀ * V)).trace = -∑ i : ι, ∑ j : ι, w i j * (Vᵀ * V) i j / 4 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, W,
      Matrix.of_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show ∑ k : κ, V k j * V k i = ∑ k : κ, V k i * V k j from
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]; ring
  have habs : ∑ i : ι, ∑ j : ι, |W i j| = ∑ i : ι, ∑ j : ι, w i j / 4 :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      have hnn : 0 ≤ w i j / 4 := div_nonneg (hw i j) (by norm_num)
      simp [W, show -w i j / 4 = -(w i j / 4) by ring, abs_neg, abs_of_nonneg hnn]
  have hgoal_lhs : goemansWilliamsonAlpha * (∑ i : ι, ∑ j : ι, w i j * (1 - (Vᵀ * V) i j) / 4) =
      goemansWilliamsonAlpha * (∑ i : ι, ∑ j : ι, w i j / 4) -
        goemansWilliamsonAlpha * (∑ i : ι, ∑ j : ι, w i j * (Vᵀ * V) i j / 4) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcut_eq, hgoal_lhs]; rw [htrace, habs] at hqubo; linarith

/-! ### 4. Planar Witnesses and Unit-Norm Hypothesis Sharpness -/

/-- On `Fin 2` with orthonormal columns `V = 1` and off-diagonal `W i j = if i = j then 0 else -1`,
`expectedHyperplaneQubo W V = 0` strictly exceeds `-2 * (1 - goemansWilliamsonAlpha)`. -/
theorem expectedHyperplaneQubo_offDiag_fin_two :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else -1
    let V : Matrix (Fin 2) (Fin 2) ℝ := 1
    expectedHyperplaneQubo W V = 0 ∧
      goemansWilliamsonAlpha * (W * (Vᵀ * V)).trace -
        (1 - goemansWilliamsonAlpha) * ∑ i : Fin 2, ∑ j : Fin 2, |W i j| <
          expectedHyperplaneQubo W V := by
  intro W V; have hV : ∀ i : Fin 2, (Vᵀ * V) i i = 1 := by simp [V]
  have hexp : expectedHyperplaneQubo W V = 0 := by
    rw [expectedHyperplaneQubo_eq_arccos_sum W hV]; simp [W, V, Fin.sum_univ_two, Real.arccos_zero]
  refine ⟨hexp, ?_⟩
  have htr : (W * (Vᵀ * V)).trace = 0 := by simp [W, V, Matrix.trace]
  have habs : ∑ i : Fin 2, ∑ j : Fin 2, |W i j| = 2 := by norm_num [W, Fin.sum_univ_two]
  rw [hexp, htr, habs]; linarith [goemansWilliamsonAlpha_lt_one]

/-- **Sharpness of the unit-column hypothesis**: when `V = 2 • 1` on `Fin 2` (column norm `2 ≠ 1`)
and `W = 1`, the Goemans–Williamson lower bound strictly exceeds `expectedHyperplaneQubo W V`. -/
theorem exists_non_unit_columns_qubo_bound_lt_fin_two :
    ∃ (W V : Matrix (Fin 2) (Fin 2) ℝ), expectedHyperplaneQubo W V <
      goemansWilliamsonAlpha * (W * (Vᵀ * V)).trace -
        (1 - goemansWilliamsonAlpha) * ∑ i : Fin 2, ∑ j : Fin 2, |W i j| := by
  let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1; refine ⟨I₂, (2 : ℝ) • I₂, ?_⟩
  have hexp : expectedHyperplaneQubo I₂ ((2 : ℝ) • I₂) = 2 := by
    rw [expectedHyperplaneQubo_def]
    have hpt : (fun r : EuclideanSpace ℝ (Fin 2) ↦
        dotProduct (hyperplaneRound ((2 : ℝ) • I₂) r.ofLp)
          (I₂.mulVec (hyperplaneRound ((2 : ℝ) • I₂) r.ofLp))) = fun _ ↦ (2 : ℝ) := by
      ext r; simp only [I₂, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, hyperplaneRound_apply,
        hyperplaneSign_mul_self]; norm_num
    rw [hpt, integral_const, probReal_univ, one_smul]
  have htr : (I₂ * (((2 : ℝ) • I₂)ᵀ * ((2 : ℝ) • I₂))).trace = 8 := by
    norm_num [I₂, Matrix.trace, Fin.sum_univ_two]
  have habs : ∑ i : Fin 2, ∑ j : Fin 2, |I₂ i j| = 2 := by norm_num [I₂, Fin.sum_univ_two]
  rw [hexp, htr, habs]
  have hpi4 : (1 / 2 : ℝ) < 2 / Real.pi := by
    rw [div_lt_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_lt_four]
  linarith [two_div_pi_le_goemansWilliamsonAlpha]

end Optimization

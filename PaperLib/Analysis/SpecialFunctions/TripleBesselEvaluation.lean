module

public import PaperLib.Analysis.Fourier.HankelTransform
public import PaperLib.Analysis.SpecialFunctions.TripleBesselIntegral

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Exact Evaluation of Improper Triple-Bessel Integrals

Exact evaluation of the improper triple-Bessel integral
$$\int_0^\infty r \, J_{\ell_1}(a_1 r) \, J_{\ell_2}(a_2 r) \, J_{\ell_3}(a_3 r) \, \mathrm{d}r$$
for integer orders `\ell_1 + \ell_2 + \ell_3 = 0` and positive parameters `a_1, a_2, a_3 > 0`,
under standard Lean axioms:
1. **Abelian regularization**: `P(R) → L` (`R → ∞`) implies `G(eps) → L` (`eps → 0⁺`).
2. **2D angular representation**: `tripleBesselGaussian` as a double angular integral.
3. **Triangle-law evaluation**: `(-1)^l₃ cos(l₁ υ₂ - l₂ υ₁) / (π a₁ a₂ sin υ₃)` on triangles.
4. **Outside-triangle vanishing**: vanishes when one side strictly exceeds the sum of others.
5. **Nondegenerate concrete witnesses**: equilateral unit-side and `(1, 1, 3)` vanishing.

## Main declarations

* `Real.tendsto_tripleBesselGaussian_of_tendsto_partial`
* `Real.tripleBesselAngularGauss`, `Real.tripleBesselAngularGauss_def`,
  `Real.tripleBesselAngularGauss_eq_toLp`, `Real.tripleBesselGaussian_eq_angularIntegral`
* `Real.tendsto_tripleBesselPartial_of_triangle`, `Real.tripleBesselIntegral_of_triangle`
* `Real.tendsto_tripleBesselPartial_zero_of_lt`, `Real.tripleBesselIntegral_eq_zero_of_lt`
* `Real.tendsto_tripleBesselPartial_equilateral_zero`,
  `Real.tripleBesselIntegral_equilateral_zero`,
  `Real.tripleBesselIntegral_equilateral_one_zero_neg_one`
* `Real.tendsto_tripleBesselPartial_one_one_three`, `Real.tripleBesselIntegral_one_one_three`

## References

* Djordje Bogdanović, Marija Dimitrijević Ćirić, Stefan Djordjević, Richard J. Szabo, *BV
  quantization of $ϕ^3$-theory on $λ$-Minkowski space: Tree-level correlation functions*,
  arXiv:2604.28114 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Real Topology InnerProductSpace

namespace Real

/-! ### Section 1: Abelian / Gaussian regularization theorem -/

private lemma tripleBesselPartial_bounded_on_Ici (l₁ l₂ l₃ : ℤ) {a₁ a₂ a₃ L : ℝ}
    (hL : Tendsto (tripleBesselPartial l₁ l₂ l₃ a₁ a₂ a₃) atTop (𝓝 L)) :
    ∃ M > 0, ∀ r : ℝ, 0 ≤ r → |tripleBesselPartial l₁ l₂ l₃ a₁ a₂ a₃ r| ≤ M := by
  let P := tripleBesselPartial l₁ l₂ l₃ a₁ a₂ a₃
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp hL 1 zero_lt_one
  set R₁ : ℝ := max 0 R₀
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R₁)).exists_bound_of_continuousOn
    (continuous_tripleBesselPartial l₁ l₂ l₃ a₁ a₂ a₃).continuousOn
  refine ⟨max C₀ (|L| + 1) + 1, ?_, fun r hr ↦ ?_⟩
  · linarith [(norm_nonneg (P 0)).trans (hC₀ 0 ⟨le_rfl, le_max_left 0 R₀⟩),
      le_max_left C₀ (|L| + 1)]
  · rcases le_or_gt r R₁ with hr1 | hr1
    · have hnorm : |P r| ≤ C₀ := by simpa only [Real.norm_eq_abs] using hC₀ r ⟨hr, hr1⟩
      linarith [le_max_left C₀ (|L| + 1)]
    · have hd : |P r - L| < 1 := by
        simpa only [Real.dist_eq] using hR₀ r ((le_max_right 0 R₀).trans hr1.le)
      linarith [(abs_sub_abs_le_abs_sub (P r) L).trans hd.le, le_max_right C₀ (|L| + 1)]

private lemma hasDerivAt_neg_exp_neg_mul_sq {eps : ℝ} (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -Real.exp (-eps * t ^ 2))
      (2 * eps * r * Real.exp (-eps * r ^ 2)) r := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -eps * t ^ 2) (-2 * eps * r) r := by
    convert (hasDerivAt_pow 2 r).const_mul (-eps) using 1; ring
  convert h1.exp.neg using 1; ring

private lemma tendsto_neg_exp_neg_mul_sq {eps : ℝ} (heps : 0 < eps) :
    Tendsto (fun r : ℝ ↦ -Real.exp (-eps * r ^ 2)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, neg_mul, neg_zero] using
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop heps))).neg

private lemma integrableOn_two_mul_eps_mul_exp {eps : ℝ} (heps : 0 < eps) :
    IntegrableOn (fun r : ℝ ↦ 2 * eps * r * Real.exp (-eps * r ^ 2)) (Ioi (0 : ℝ)) volume :=
  integrableOn_Ioi_deriv_of_nonneg
    (hasDerivAt_neg_exp_neg_mul_sq 0).continuousAt.continuousWithinAt
    (fun r _ ↦ hasDerivAt_neg_exp_neg_mul_sq r)
    (fun _ hr ↦ mul_nonneg (mul_nonneg (mul_nonneg two_pos.le heps.le) hr.le)
      (Real.exp_pos _).le)
    (tendsto_neg_exp_neg_mul_sq heps)

private lemma integral_Ioi_two_mul_eps_mul_exp {eps : ℝ} (heps : 0 < eps) :
    ∫ r in Ioi (0 : ℝ), 2 * eps * r * Real.exp (-eps * r ^ 2) = 1 := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto
    (hasDerivAt_neg_exp_neg_mul_sq (eps := eps) 0).continuousAt.continuousWithinAt
    (fun r _ ↦ hasDerivAt_neg_exp_neg_mul_sq r)
    (integrableOn_two_mul_eps_mul_exp heps) (tendsto_neg_exp_neg_mul_sq heps)]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.exp_zero,
    zero_sub, neg_neg]

private lemma integral_Ioc_two_mul_eps_mul_exp {eps R : ℝ} (hR : 0 ≤ R) :
    ∫ r in Ioc (0 : ℝ) R, 2 * eps * r * Real.exp (-eps * r ^ 2) =
      1 - Real.exp (-eps * R ^ 2) := by
  rw [← intervalIntegral.integral_of_le hR, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ ↦ hasDerivAt_neg_exp_neg_mul_sq (eps := eps) r)
    (Continuous.intervalIntegrable (by fun_prop) 0 R)]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.exp_zero]
  ring

private lemma integrableOn_gaussWeight_mul {g : ℝ → ℝ} {eps M : ℝ} (heps : 0 < eps)
    (hg_cont : Continuous g) (hg_bd : ∀ r : ℝ, 0 ≤ r → |g r| ≤ M) :
    IntegrableOn (fun r : ℝ ↦ (2 * eps * r * Real.exp (-eps * r ^ 2)) * g r)
      (Ioi (0 : ℝ)) volume := by
  refine ((integrableOn_two_mul_eps_mul_exp heps).const_mul M).mono'
    ((by fun_prop : Continuous fun r : ℝ ↦ 2 * eps * r * Real.exp (-eps * r ^ 2)).mul
      hg_cont).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (hg_bd r hr.le) (by positivity)).trans_eq (mul_comm _ _)

private lemma tripleBesselGaussian_eq_integral_partial (l₁ l₂ l₃ : ℤ)
    {a₁ a₂ a₃ L eps : ℝ} (heps : 0 < eps)
    (hL : Tendsto (tripleBesselPartial l₁ l₂ l₃ a₁ a₂ a₃) atTop (𝓝 L)) :
    tripleBesselGaussian l₁ l₂ l₃ a₁ a₂ a₃ eps =
      ∫ r in Ioi (0 : ℝ),
        (2 * eps * r * Real.exp (-eps * r ^ 2)) *
          tripleBesselPartial l₁ l₂ l₃ a₁ a₂ a₃ r := by
  let f := tripleBesselIntegrand l₁ l₂ l₃ a₁ a₂ a₃
  let P := tripleBesselPartial l₁ l₂ l₃ a₁ a₂ a₃
  obtain ⟨M, _, hM⟩ := tripleBesselPartial_bounded_on_Ici l₁ l₂ l₃ hL
  have hint_prod := integrableOn_gaussWeight_mul heps
    (continuous_tripleBesselPartial l₁ l₂ l₃ a₁ a₂ a₃) hM
  have hibp : ∀ R ≥ 0,
      (∫ r in (0 : ℝ)..R, Real.exp (-eps * r ^ 2) * f r) =
        Real.exp (-eps * R ^ 2) * P R +
          ∫ r in (0 : ℝ)..R, (2 * eps * r * Real.exp (-eps * r ^ 2)) * P r := fun R _ ↦ by
    have hu : ∀ r ∈ Set.uIcc 0 R, HasDerivAt (fun t : ℝ ↦ Real.exp (-eps * t ^ 2))
        (-2 * eps * r * Real.exp (-eps * r ^ 2)) r := fun r _ ↦ by
      convert ((hasDerivAt_pow 2 r).const_mul (-eps)).exp using 1; ring
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu
      (fun r _ ↦ hasDerivAt_tripleBesselPartial l₁ l₂ l₃ a₁ a₂ a₃ r)
      (Continuous.intervalIntegrable (by fun_prop) 0 R)
      (intervalIntegrable_tripleBesselIntegrand l₁ l₂ l₃ a₁ a₂ a₃ 0 R)
    rw [tripleBesselPartial_zero, mul_zero, sub_zero] at hparts
    rw [hparts, sub_eq_add_neg, ← intervalIntegral.integral_neg]
    congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hlhs : Tendsto (fun R : ℝ ↦ ∫ r in (0 : ℝ)..R, Real.exp (-eps * r ^ 2) * f r)
      atTop (𝓝 (tripleBesselGaussian l₁ l₂ l₃ a₁ a₂ a₃ eps)) := by
    rw [tripleBesselGaussian_def]
    exact intervalIntegral_tendsto_integral_Ioi 0
      (integrableOn_tripleBesselGaussian l₁ l₂ l₃ a₁ a₂ a₃ heps) tendsto_id
  have hbd_zero : Tendsto (fun R : ℝ ↦ Real.exp (-eps * R ^ 2) * P R) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa only [neg_neg, neg_zero, zero_mul] using
      (tendsto_neg_exp_neg_mul_sq heps).neg.mul_const M)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hM R hR) (Real.exp_pos _).le
  have hrhs : Tendsto (fun R : ℝ ↦ Real.exp (-eps * R ^ 2) * P R +
        ∫ r in (0 : ℝ)..R, (2 * eps * r * Real.exp (-eps * r ^ 2)) * P r) atTop
      (𝓝 (∫ r in Ioi (0 : ℝ), (2 * eps * r * Real.exp (-eps * r ^ 2)) * P r)) := by
    simpa only [id_eq, zero_add] using
      hbd_zero.add (intervalIntegral_tendsto_integral_Ioi 0 hint_prod tendsto_id)
  exact tendsto_nhds_unique hlhs
    (hrhs.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun R hR ↦ (hibp R hR).symm))

/-- **Abelian / Gaussian regularization theorem**: if the partial triple-Bessel integrals
`tripleBesselPartial l₁ l₂ l₃ a₁ a₂ a₃ R` converge to `L` as `R → ∞`, then the
Gaussian-regularized integral `tripleBesselGaussian l₁ l₂ l₃ a₁ a₂ a₃ eps` converges to `L` as
`eps → 0⁺`. -/
theorem tendsto_tripleBesselGaussian_of_tendsto_partial (l₁ l₂ l₃ : ℤ) {a₁ a₂ a₃ L : ℝ}
    (hL : Tendsto (tripleBesselPartial l₁ l₂ l₃ a₁ a₂ a₃) atTop (𝓝 L)) :
    Tendsto (tripleBesselGaussian l₁ l₂ l₃ a₁ a₂ a₃) (𝓝[>] 0) (𝓝 L) := by
  let P := tripleBesselPartial l₁ l₂ l₃ a₁ a₂ a₃
  obtain ⟨M, _, hM⟩ := tripleBesselPartial_bounded_on_Ici l₁ l₂ l₃ hL
  rw [Metric.tendsto_nhdsWithin_nhds]; intro δ hδ
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp hL (δ / 2) (half_pos hδ)
  set R₁ : ℝ := max 0 R₀
  have hR₁_nn : 0 ≤ R₁ := le_max_left 0 R₀
  have hK_pos : 0 < M + |L| := by positivity
  have htend_exp : Tendsto (fun eps : ℝ ↦ (M + |L|) * (1 - Real.exp (-eps * R₁ ^ 2)))
      (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun eps : ℝ ↦ (M + |L|) * (1 - Real.exp (-eps * R₁ ^ 2)) := by fun_prop
    simpa only [neg_zero, zero_mul, Real.exp_zero, sub_self, mul_zero] using hc.tendsto 0
  obtain ⟨η, hη_pos, hη⟩ :=
    Metric.mem_nhds_iff.mp (Metric.tendsto_nhds.mp htend_exp (δ / 2) (half_pos hδ))
  refine ⟨η, hη_pos, fun {eps} heps_pos heps_dist ↦ ?_⟩
  rw [mem_Ioi] at heps_pos
  have heps_tail : (M + |L|) * (1 - Real.exp (-eps * R₁ ^ 2)) < δ / 2 := by
    have hd : dist ((M + |L|) * (1 - Real.exp (-eps * R₁ ^ 2))) 0 < δ / 2 := hη heps_dist
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hK_pos.le (sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg R₁]))))] at hd
  let w : ℝ → ℝ := fun r ↦ 2 * eps * r * Real.exp (-eps * r ^ 2)
  have hw_nn : ∀ {r}, 0 ≤ r → 0 ≤ w r := fun {r} hr ↦
    mul_nonneg (mul_nonneg (mul_nonneg two_pos.le heps_pos.le) hr) (Real.exp_pos _).le
  have hw_int : IntegrableOn w (Ioi (0 : ℝ)) volume := integrableOn_two_mul_eps_mul_exp heps_pos
  have hw_one : ∫ r in Ioi (0 : ℝ), w r = 1 := integral_Ioi_two_mul_eps_mul_exp heps_pos
  have hwP_int : IntegrableOn (fun r ↦ w r * P r) (Ioi (0 : ℝ)) volume :=
    integrableOn_gaussWeight_mul heps_pos (continuous_tripleBesselPartial l₁ l₂ l₃ a₁ a₂ a₃) hM
  have hdiff : tripleBesselGaussian l₁ l₂ l₃ a₁ a₂ a₃ eps - L =
      ∫ r in Ioi (0 : ℝ), w r * (P r - L) := by
    rw [tripleBesselGaussian_eq_integral_partial l₁ l₂ l₃ heps_pos hL]
    conv_lhs =>
      rhs; rw [show L = ∫ r in Ioi (0 : ℝ), w r * L by rw [integral_mul_const, hw_one, one_mul]]
    rw [← integral_sub hwP_int (hw_int.mul_const L)]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  have htri_bd : ∀ r : ℝ, 0 ≤ r → |P r - L| ≤ M + |L| := fun r hr ↦
    (abs_sub_le (P r) 0 L).trans (by rw [sub_zero, zero_sub, abs_neg]; gcongr; exact hM r hr)
  have hnorm_int : IntegrableOn (fun r ↦ w r * |P r - L|) (Ioi (0 : ℝ)) volume :=
    integrableOn_gaussWeight_mul heps_pos
      ((continuous_tripleBesselPartial l₁ l₂ l₃ a₁ a₂ a₃).sub continuous_const).abs
      fun r hr ↦ by rw [abs_abs]; exact htri_bd r hr
  have hpiece1 : ∫ r in Ioc (0 : ℝ) R₁, w r * |P r - L| ≤
      (M + |L|) * (1 - Real.exp (-eps * R₁ ^ 2)) := by
    rw [← integral_Ioc_two_mul_eps_mul_exp hR₁_nn, ← integral_const_mul]
    refine setIntegral_mono_on (hnorm_int.mono_set Ioc_subset_Ioi_self)
      ((hw_int.mono_set Ioc_subset_Ioi_self).const_mul _) measurableSet_Ioc fun r hr ↦ ?_
    exact (mul_le_mul_of_nonneg_left (htri_bd r hr.1.le) (hw_nn hr.1.le)).trans_eq (mul_comm _ _)
  have hpiece2 : ∫ r in Ioi R₁, w r * |P r - L| ≤ δ / 2 := by
    have hIoi_sub : Ioi R₁ ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hR₁_nn
    have hle : ∫ r in Ioi R₁, w r * |P r - L| ≤ ∫ r in Ioi R₁, (δ / 2) * w r := by
      refine setIntegral_mono_on (hnorm_int.mono_set hIoi_sub)
        ((hw_int.mono_set hIoi_sub).const_mul (δ / 2)) measurableSet_Ioi fun r (hr : R₁ < r) ↦ ?_
      have hd : |P r - L| < δ / 2 := by
        simpa only [Real.dist_eq] using hR₀ r ((le_max_right 0 R₀).trans hr.le)
      exact (mul_le_mul_of_nonneg_left hd.le (hw_nn (lt_of_le_of_lt hR₁_nn hr).le)).trans_eq
        (mul_comm _ _)
    rw [integral_const_mul] at hle
    have hmono : ∫ r in Ioi R₁, w r ≤ ∫ r in Ioi (0 : ℝ), w r := setIntegral_mono_set hw_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ hw_nn hr.le) hIoi_sub.eventuallySubset
    rw [hw_one] at hmono; linarith [mul_le_mul_of_nonneg_left hmono (half_pos hδ).le]
  rw [Real.dist_eq, hdiff]
  have hnorm_le : |∫ r in Ioi (0 : ℝ), w r * (P r - L)| ≤
      ∫ r in Ioi (0 : ℝ), w r * |P r - L| := by
    rw [← Real.norm_eq_abs]; refine (norm_integral_le_integral_norm _).trans_eq
      (setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn hr.le)]
  have hunion : ∫ r in Ioi (0 : ℝ), w r * |P r - L| =
      (∫ r in Ioc (0 : ℝ) R₁, w r * |P r - L|) + ∫ r in Ioi R₁, w r * |P r - L| := by
    conv_lhs => rw [(Ioc_union_Ioi_eq_Ioi hR₁_nn).symm]
    exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hnorm_int.mono_set Ioc_subset_Ioi_self) (hnorm_int.mono_set (Ioi_subset_Ioi hR₁_nn))
  linarith

/-! ### Section 2: Exact 2D angular integral representation -/

/-- Exact 2D angular Gaussian integral representation of `tripleBesselGaussian`:
`(1 / (8 * π ^ 2 * eps)) * ∫ θ₁ in 0..2π, ∫ θ₂ in 0..2π,
  cos (l₁ * θ₁ + l₂ * θ₂) * exp (-‖a₁ u(θ₁) + a₂ u(θ₂) + a₃ u(0)‖ ^ 2 / (4 * eps))`,
where `u(θ) = MeasureTheory.polarVec2D 1 θ`. -/
def tripleBesselAngularGauss (l₁ l₂ : ℤ) (a₁ a₂ a₃ eps : ℝ) : ℝ :=
  (1 / (8 * π ^ 2 * eps)) *
    ∫ θ₁ in (0 : ℝ)..(2 * π), ∫ θ₂ in (0 : ℝ)..(2 * π),
      Real.cos ((l₁ : ℝ) * θ₁ + (l₂ : ℝ) * θ₂) *
        Real.exp (-‖a₁ • MeasureTheory.polarVec2D 1 θ₁ +
          a₂ • MeasureTheory.polarVec2D 1 θ₂ +
          a₃ • MeasureTheory.polarVec2D 1 0‖ ^ 2 / (4 * eps))

/-- Unfolding formula for `Real.tripleBesselAngularGauss`. -/
theorem tripleBesselAngularGauss_def (l₁ l₂ : ℤ) (a₁ a₂ a₃ eps : ℝ) :
    tripleBesselAngularGauss l₁ l₂ a₁ a₂ a₃ eps =
      (1 / (8 * π ^ 2 * eps)) *
        ∫ θ₁ in (0 : ℝ)..(2 * π), ∫ θ₂ in (0 : ℝ)..(2 * π),
          Real.cos ((l₁ : ℝ) * θ₁ + (l₂ : ℝ) * θ₂) *
            Real.exp (-‖a₁ • MeasureTheory.polarVec2D 1 θ₁ +
              a₂ • MeasureTheory.polarVec2D 1 θ₂ +
              a₃ • MeasureTheory.polarVec2D 1 0‖ ^ 2 / (4 * eps)) := by rfl

/-- Explicit `WithLp.toLp` coordinate form of `Real.tripleBesselAngularGauss`. -/
theorem tripleBesselAngularGauss_eq_toLp (l₁ l₂ : ℤ) (a₁ a₂ a₃ eps : ℝ) :
    tripleBesselAngularGauss l₁ l₂ a₁ a₂ a₃ eps =
      (1 / (8 * π ^ 2 * eps)) *
        ∫ θ₁ in (0 : ℝ)..(2 * π), ∫ θ₂ in (0 : ℝ)..(2 * π),
          Real.cos ((l₁ : ℝ) * θ₁ + (l₂ : ℝ) * θ₂) *
            Real.exp (-‖a₁ • (WithLp.toLp 2 ![Real.cos θ₁, Real.sin θ₁] :
                EuclideanSpace ℝ (Fin 2)) +
              a₂ • WithLp.toLp 2 ![Real.cos θ₂, Real.sin θ₂] +
              a₃ • WithLp.toLp 2 ![1, 0]‖ ^ 2 / (4 * eps)) := by
  rw [tripleBesselAngularGauss_def]
  have hvec : ∀ θ : ℝ, MeasureTheory.polarVec2D 1 θ =
      WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := fun θ ↦ by ext i; fin_cases i <;> simp
  simp only [hvec, Real.cos_zero, Real.sin_zero]

private lemma norm_sq_polar_linear_comb (a₁ a₂ a₃ α₁ α₂ α₃ : ℝ) :
    ‖a₁ • MeasureTheory.polarVec2D 1 α₁ + a₂ • MeasureTheory.polarVec2D 1 α₂ +
        a₃ • MeasureTheory.polarVec2D 1 α₃‖ ^ 2 =
      a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + 2 * a₁ * a₂ * Real.cos (α₁ - α₂) +
        2 * a₁ * a₃ * Real.cos (α₁ - α₃) + 2 * a₂ * a₃ * Real.cos (α₂ - α₃) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, MeasureTheory.polarVec2D_apply_zero,
    MeasureTheory.polarVec2D_apply_one, one_mul, Real.norm_eq_abs, sq_abs, Real.cos_sub]
  linear_combination a₁ ^ 2 * Real.sin_sq_add_cos_sq α₁ +
    a₂ ^ 2 * Real.sin_sq_add_cos_sq α₂ + a₃ ^ 2 * Real.sin_sq_add_cos_sq α₃

private lemma intervalIntegral_zero_two_pi_add_right {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : Function.Periodic f (2 * π)) (c : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * π), f (θ + c)) = ∫ θ in (0 : ℝ)..(2 * π), f θ := by
  have hcomp := intervalIntegral.integral_comp_add_right (a := 0) (b := 2 * π) f c
  rw [zero_add] at hcomp
  have hper := hf.intervalIntegral_add_eq 0 c
  rw [zero_add, add_comm c (2 * π)] at hper
  exact hcomp.trans hper.symm

private lemma continuous_triplePolar (a₁ a₂ a₃ : ℝ) :
    Continuous (fun θ : ℝ × ℝ × ℝ ↦
      a₁ • MeasureTheory.polarVec2D 1 θ.1 + a₂ • MeasureTheory.polarVec2D 1 θ.2.1 +
        a₃ • MeasureTheory.polarVec2D 1 θ.2.2) :=
  ((((MeasureTheory.continuous_polarVec2D_right 1).comp continuous_fst).const_smul a₁).add
    (((MeasureTheory.continuous_polarVec2D_right 1).comp
      (continuous_fst.comp continuous_snd)).const_smul a₂)).add
    (((MeasureTheory.continuous_polarVec2D_right 1).comp
      (continuous_snd.comp continuous_snd)).const_smul a₃)

private lemma continuous_tripleAngularPhase (l₁ l₂ l₃ : ℤ) (a₁ a₂ a₃ eps : ℝ) :
    Continuous (fun θ : ℝ × ℝ × ℝ ↦
      Complex.exp (Complex.I * ((l₁ : ℂ) * θ.1 + (l₂ : ℂ) * θ.2.1 + (l₃ : ℂ) * θ.2.2)) *
        (Real.exp (-‖a₁ • MeasureTheory.polarVec2D 1 θ.1 +
          a₂ • MeasureTheory.polarVec2D 1 θ.2.1 +
          a₃ • MeasureTheory.polarVec2D 1 θ.2.2‖ ^ 2 / (4 * eps)) : ℂ)) := by
  have hlin : Continuous fun θ : ℝ × ℝ × ℝ ↦
      Complex.I * ((l₁ : ℂ) * θ.1 + (l₂ : ℂ) * θ.2.1 + (l₃ : ℂ) * θ.2.2) :=
    (((Complex.continuous_ofReal.comp continuous_fst).const_mul (l₁ : ℂ)).add
      ((Complex.continuous_ofReal.comp
        (continuous_fst.comp continuous_snd)).const_mul (l₂ : ℂ))).add
      ((Complex.continuous_ofReal.comp
        (continuous_snd.comp continuous_snd)).const_mul (l₃ : ℂ)) |>.const_mul Complex.I
  exact (Complex.continuous_exp.comp hlin).mul
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      ((((continuous_triplePolar a₁ a₂ a₃).norm.pow 2).neg).div_const (4 * eps))))

private lemma integrable_cexp_neg_mul_sq_real {eps : ℝ} (heps : 0 < eps) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-eps * ‖x‖ ^ 2)) volume := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := EuclideanSpace ℝ (Fin 2)) (b := (eps : ℂ)) (by simpa using heps) 0 0
  refine h.norm.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, add_zero, Complex.norm_exp]
  congr 1
  rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma integral_exp_angular_innerVec (l : ℤ) (a r φ : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * π),
      Complex.exp (Complex.I * ((l : ℂ) * θ +
        a * (⟪MeasureTheory.polarVec2D 1 θ, MeasureTheory.polarVec2D r φ⟫_ℝ : ℂ)))) =
      2 * (π : ℂ) * Complex.I ^ l * Complex.exp (Complex.I * (l : ℂ) * φ) *
        (Real.besselJ l (a * r) : ℂ) := by
  have hcon : (∫ θ in (0 : ℝ)..(2 * π),
      Complex.exp (Complex.I * ((l : ℂ) * θ +
        a * (⟪MeasureTheory.polarVec2D 1 θ, MeasureTheory.polarVec2D r φ⟫_ℝ : ℂ)))) =
      ∫ θ in (0 : ℝ)..(2 * π),
        Complex.exp (Complex.I * ((l : ℂ) * θ + ((a * r : ℝ) : ℂ) * Real.cos (θ - φ))) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [MeasureTheory.inner_polarVec2D, one_mul]; congr 2; push_cast; ring
  rw [hcon, Complex.integral_exp_angular_add_besselJ_zero_two_pi, Real.ofReal_besselJ_intCast]

/-- **Exact 2D angular Gaussian integral identity**: when `l₁ + l₂ + l₃ = 0` and `0 < eps`,
`tripleBesselGaussian l₁ l₂ l₃ a₁ a₂ a₃ eps = tripleBesselAngularGauss l₁ l₂ a₁ a₂ a₃ eps`. -/
theorem tripleBesselGaussian_eq_angularIntegral {l₁ l₂ l₃ : ℤ} (hl : l₁ + l₂ + l₃ = 0)
    {a₁ a₂ a₃ eps : ℝ} (heps : 0 < eps) :
    tripleBesselGaussian l₁ l₂ l₃ a₁ a₂ a₃ eps =
      tripleBesselAngularGauss l₁ l₂ a₁ a₂ a₃ eps := by
  let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ ↦ MeasureTheory.polarVec2D 1 θ
  let w : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun θ₁ θ₂ θ₃ ↦
    a₁ • u θ₁ + a₂ • u θ₂ + a₃ • u θ₃
  let S₁ : Set ℝ := Ioc 0 (2 * π)
  let S₃ : Set (ℝ × ℝ × ℝ) := S₁ ×ˢ (S₁ ×ˢ S₁)
  let μ₃ : Measure (ℝ × ℝ × ℝ) := volume.restrict S₃
  let Φ : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ × ℝ) → ℂ := fun p ↦
    Complex.exp (-(eps : ℂ) * (‖p.1‖ : ℂ) ^ 2) *
      Complex.exp (Complex.I * (((l₁ : ℂ) * p.2.1 + (l₂ : ℂ) * p.2.2.1 + (l₃ : ℂ) * p.2.2.2) +
        (⟪w p.2.1 p.2.2.1 p.2.2.2, p.1⟫_ℝ : ℂ)))
  have hS₁_lt : volume S₁ < ⊤ := by rw [Real.volume_Ioc, sub_zero]; exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure μ₃ := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    change (volume : Measure (ℝ × ℝ × ℝ)) (S₁ ×ˢ (S₁ ×ˢ S₁)) < ⊤
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top hS₁_lt (ENNReal.mul_lt_top hS₁_lt hS₁_lt)⟩
  have hΦ_cont : Continuous Φ := by
    have hc2 : Continuous fun p : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ × ℝ) ↦
        Complex.I * (((l₁ : ℂ) * p.2.1 + (l₂ : ℂ) * p.2.2.1 + (l₃ : ℂ) * p.2.2.2) +
          (⟪w p.2.1 p.2.2.1 p.2.2.2, p.1⟫_ℝ : ℂ)) :=
      ((((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_snd)).const_mul _).add
        ((Complex.continuous_ofReal.comp
          (continuous_fst.comp (continuous_snd.comp continuous_snd))).const_mul _)).add
        ((Complex.continuous_ofReal.comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd))).const_mul _)).add
        (Complex.continuous_ofReal.comp
          (((continuous_triplePolar a₁ a₂ a₃).comp continuous_snd).inner continuous_fst))
        |>.const_mul Complex.I
    exact (Complex.continuous_exp.comp
      (((Complex.continuous_ofReal.comp (continuous_norm.comp continuous_fst)).pow 2).const_mul
        (-eps : ℂ))).mul (Complex.continuous_exp.comp hc2)
  have hΦ_int : Integrable Φ (volume.prod μ₃) := by
    refine ((integrable_cexp_neg_mul_sq_real heps).mul_prod (integrable_const (1 : ℝ))).mono'
      hΦ_cont.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    dsimp only [Φ]
    have hre1 : (-(eps : ℂ) * (‖p.1‖ : ℂ) ^ 2).re = -eps * ‖p.1‖ ^ 2 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hphase : Complex.I * (((l₁ : ℂ) * p.2.1 + (l₂ : ℂ) * p.2.2.1 + (l₃ : ℂ) * p.2.2.2) +
        (⟪w p.2.1 p.2.2.1 p.2.2.2, p.1⟫_ℝ : ℂ)) =
        ((((l₁ : ℝ) * p.2.1 + (l₂ : ℝ) * p.2.2.1 + (l₃ : ℝ) * p.2.2.2 +
          ⟪w p.2.1 p.2.2.1 p.2.2.2, p.1⟫_ℝ : ℝ) : ℂ)) * Complex.I := by push_cast; ring
    rw [norm_mul, Complex.norm_exp, hre1, hphase, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hS₃_eq :
      μ₃ = (volume.restrict S₁).prod ((volume.restrict S₁).prod (volume.restrict S₁)) := by
    dsimp only [μ₃, S₃]
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod, ← Measure.prod_restrict,
      ← Measure.prod_restrict]
  have horder1 : ∫ p, Φ p ∂(volume.prod μ₃) =
      ((16 * π ^ 4 * tripleBesselGaussian l₁ l₂ l₃ a₁ a₂ a₃ eps : ℝ) : ℂ) := by
    let J : ℤ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ := fun l a x ↦
      ∫ θ in (0 : ℝ)..(2 * π), Complex.exp (Complex.I * ((l : ℂ) * θ + a * (⟪u θ, x⟫_ℝ : ℂ)))
    let H : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦
      Complex.exp (-(eps : ℂ) * (‖x‖ : ℂ) ^ 2) * (J l₁ a₁ x * (J l₂ a₂ x * J l₃ a₃ x))
    rw [integral_prod _ hΦ_int]
    have hinner : ∀ x : EuclideanSpace ℝ (Fin 2), (∫ θ, Φ (x, θ) ∂μ₃) = H x := fun x ↦ by
      let f : ℤ → ℝ → ℝ → ℂ := fun l a θ ↦
        Complex.exp (Complex.I * ((l : ℂ) * θ + a * (⟪u θ, x⟫_ℝ : ℂ)))
      have hcongr : (fun θ : ℝ × ℝ × ℝ ↦ Φ (x, θ)) = fun θ ↦
          Complex.exp (-(eps : ℂ) * (‖x‖ : ℂ) ^ 2) *
            (f l₁ a₁ θ.1 * (f l₂ a₂ θ.2.1 * f l₃ a₃ θ.2.2)) := by
        ext θ; dsimp only [Φ, w, f]
        simp only [inner_add_left, real_inner_smul_left, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hcongr, integral_const_mul, hS₃_eq,
        integral_prod_mul (f l₁ a₁) (fun q : ℝ × ℝ ↦ f l₂ a₂ q.1 * f l₃ a₃ q.2),
        integral_prod_mul (f l₂ a₂) (f l₃ a₃)]
      dsimp only [S₁, H, J, f]
      simp only [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
    simp_rw [hinner]
    have houter_int : Integrable H volume := by
      convert hΦ_int.integral_prod_left using 1; ext x; exact (hinner x).symm
    rw [MeasureTheory.integral_eq_polar_euclideanFinTwo_zero_two_pi houter_int]
    have hrad : ∀ r ∈ Ioi (0 : ℝ),
        (r • ∫ φ in (0 : ℝ)..(2 * π), H (MeasureTheory.polarVec2D r φ)) =
        ((2 * π : ℝ) ^ 4 : ℂ) * ((Real.exp (-eps * r ^ 2) *
          tripleBesselIntegrand l₁ l₂ l₃ a₁ a₂ a₃ r : ℝ) : ℂ) := fun r (hr : 0 < r) ↦ by
      have hφ_const : ∀ φ : ℝ, H (MeasureTheory.polarVec2D r φ) =
          (2 * (π : ℂ)) ^ 3 * Complex.exp (-(eps : ℂ) * (r : ℂ) ^ 2) *
            ((Real.besselJ l₁ (a₁ * r) * Real.besselJ l₂ (a₂ * r) *
              Real.besselJ l₃ (a₃ * r) : ℝ) : ℂ) := fun φ ↦ by
        dsimp only [H]
        rw [MeasureTheory.norm_polarVec2D_of_nonneg hr.le]
        dsimp only [J, u]
        rw [integral_exp_angular_innerVec, integral_exp_angular_innerVec,
          integral_exp_angular_innerVec]
        have hI : Complex.I ^ l₁ * Complex.I ^ l₂ * Complex.I ^ l₃ = 1 := by
          rw [← zpow_add₀ Complex.I_ne_zero, ← zpow_add₀ Complex.I_ne_zero, hl, zpow_zero]
        have h0 : (l₁ : ℂ) + (l₂ : ℂ) + (l₃ : ℂ) = 0 := by exact_mod_cast hl
        have hE : Complex.exp (Complex.I * (l₁ : ℂ) * φ) *
            Complex.exp (Complex.I * (l₂ : ℂ) * φ) *
            Complex.exp (Complex.I * (l₃ : ℂ) * φ) = 1 := by
          rw [← Complex.exp_add, ← Complex.exp_add, show Complex.I * (l₁ : ℂ) * φ +
              Complex.I * (l₂ : ℂ) * φ + Complex.I * (l₃ : ℂ) * φ = 0 by
            linear_combination Complex.I * φ * h0, Complex.exp_zero]
        calc _ = (2 * (π : ℂ)) ^ 3 * Complex.exp (-(eps : ℂ) * (r : ℂ) ^ 2) *
              (Complex.I ^ l₁ * Complex.I ^ l₂ * Complex.I ^ l₃) *
              (Complex.exp (Complex.I * (l₁ : ℂ) * φ) *
                Complex.exp (Complex.I * (l₂ : ℂ) * φ) *
                Complex.exp (Complex.I * (l₃ : ℂ) * φ)) *
              ((Real.besselJ l₁ (a₁ * r) * Real.besselJ l₂ (a₂ * r) *
                Real.besselJ l₃ (a₃ * r) : ℝ) : ℂ) := by push_cast; ring
          _ = _ := by rw [hI, hE, mul_one, mul_one]
      simp_rw [hφ_const]
      rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul, Complex.real_smul,
        tripleBesselIntegrand_apply]
      push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hrad, integral_const_mul]
    have hcomp : (∫ r in Ioi (0 : ℝ),
        ((Real.exp (-eps * r ^ 2) * tripleBesselIntegrand l₁ l₂ l₃ a₁ a₂ a₃ r : ℝ) : ℂ)) =
        (tripleBesselGaussian l₁ l₂ l₃ a₁ a₂ a₃ eps : ℂ) := by
      simp_rw [← Complex.ofRealCLM_apply]
      rw [Complex.ofRealCLM.integral_comp_comm
          (integrableOn_tripleBesselGaussian l₁ l₂ l₃ a₁ a₂ a₃ heps),
        ← tripleBesselGaussian_def]
    rw [hcomp]; push_cast; ring
  have horder2 : ∫ p, Φ p ∂(volume.prod μ₃) =
      ((2 * π ^ 2 / eps : ℝ) : ℂ) *
        ∫ θ₁ in (0 : ℝ)..(2 * π), ∫ θ₂ in (0 : ℝ)..(2 * π),
          Complex.exp (Complex.I * ((l₁ : ℂ) * θ₁ + (l₂ : ℂ) * θ₂)) *
            (Real.exp (-‖w θ₁ θ₂ 0‖ ^ 2 / (4 * eps)) : ℂ) := by
    rw [integral_prod_symm _ hΦ_int]
    have hinner : ∀ θ : ℝ × ℝ × ℝ, (∫ x : EuclideanSpace ℝ (Fin 2), Φ (x, θ)) =
        ((π / eps : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((l₁ : ℂ) * θ.1 + (l₂ : ℂ) * θ.2.1 + (l₃ : ℂ) * θ.2.2)) *
            (Real.exp (-‖w θ.1 θ.2.1 θ.2.2‖ ^ 2 / (4 * eps)) : ℂ)) := fun θ ↦ by
      have hcon : (fun x : EuclideanSpace ℝ (Fin 2) ↦ Φ (x, θ)) = fun x ↦
          Complex.exp (Complex.I * ((l₁ : ℂ) * θ.1 + (l₂ : ℂ) * θ.2.1 + (l₃ : ℂ) * θ.2.2)) *
            Complex.exp (-(eps : ℂ) * (‖x‖ : ℂ) ^ 2 +
              Complex.I * (⟪w θ.1 θ.2.1 θ.2.2, x⟫_ℝ : ℂ)) := by
        ext x; dsimp only [Φ]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      rw [hcon, integral_const_mul]
      have hgauss := GaussianFourier.integral_cexp_neg_mul_sq_norm_add
        (V := EuclideanSpace ℝ (Fin 2)) (b := (eps : ℂ)) (by simpa using heps)
        Complex.I (w θ.1 θ.2.1 θ.2.2)
      have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
      rw [hrank] at hgauss
      have hpow : ((π : ℂ) / (eps : ℂ)) ^ ((2 : ℕ) / 2 : ℂ) = ((π / eps : ℝ) : ℂ) := by
        norm_num [Complex.cpow_one]
      have hexp_eq : Complex.exp (Complex.I ^ 2 * (‖w θ.1 θ.2.1 θ.2.2‖ : ℂ) ^ 2 /
            (4 * (eps : ℂ))) = (Real.exp (-‖w θ.1 θ.2.1 θ.2.2‖ ^ 2 / (4 * eps)) : ℂ) := by
        rw [Complex.I_sq, Complex.ofReal_exp]; congr 1; push_cast; ring
      rw [hgauss, hpow, hexp_eq]; ring
    simp_rw [hinner]
    let G : ℝ → ℝ → ℝ → ℂ := fun θ₁ θ₂ θ₃ ↦
      Complex.exp (Complex.I * ((l₁ : ℂ) * θ₁ + (l₂ : ℂ) * θ₂ + (l₃ : ℂ) * θ₃)) *
        (Real.exp (-‖w θ₁ θ₂ θ₃‖ ^ 2 / (4 * eps)) : ℂ)
    have hG_cont : Continuous fun θ : ℝ × ℝ × ℝ ↦ G θ.1 θ.2.1 θ.2.2 :=
      continuous_tripleAngularPhase l₁ l₂ l₃ a₁ a₂ a₃ eps
    have hc23 : ∀ θ₁ : ℝ, Continuous fun q : ℝ × ℝ ↦ G θ₁ q.1 q.2 := fun θ₁ ↦
      hG_cont.comp (continuous_const.prodMk continuous_id)
    have hG_int : Integrable (fun θ : ℝ × ℝ × ℝ ↦ G θ.1 θ.2.1 θ.2.2) μ₃ :=
      (hG_cont.continuousOn.integrableOn_compact
        (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
        (Set.prod_mono Ioc_subset_Icc_self
          (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))
    rw [hS₃_eq] at hG_int
    rw [integral_const_mul, hS₃_eq]
    have hG_fub : (∫ θ, G θ.1 θ.2.1 θ.2.2 ∂((volume.restrict S₁).prod
          ((volume.restrict S₁).prod (volume.restrict S₁)))) =
        ∫ θ₁ in (0 : ℝ)..(2 * π), ∫ θ₂ in (0 : ℝ)..(2 * π), ∫ θ₃ in (0 : ℝ)..(2 * π),
          G θ₁ θ₂ θ₃ := by
      rw [integral_prod _ hG_int]
      dsimp only [S₁]
      rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
      refine intervalIntegral.integral_congr fun θ₁ _ ↦ ?_
      have h23 : IntegrableOn (fun q : ℝ × ℝ ↦ G θ₁ q.1 q.2) (S₁ ×ˢ S₁) volume :=
        ((hc23 θ₁).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h23
      rw [integral_prod _ h23]
      simp only [S₁, ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
    have hsub_uIoc : Set.uIoc (0 : ℝ) (2 * π) ×ˢ Set.uIoc (0 : ℝ) (2 * π) ⊆
        Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π) := by
      rw [Set.uIoc_of_le (by positivity)]
      exact Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
    have hswap1 : (∫ θ₁ in (0 : ℝ)..(2 * π), ∫ θ₂ in (0 : ℝ)..(2 * π),
          ∫ θ₃ in (0 : ℝ)..(2 * π), G θ₁ θ₂ θ₃) =
        ∫ θ₁ in (0 : ℝ)..(2 * π), ∫ θ₃ in (0 : ℝ)..(2 * π),
          ∫ θ₂ in (0 : ℝ)..(2 * π), G θ₁ θ₂ θ₃ :=
      intervalIntegral.integral_congr fun θ₁ _ ↦ intervalIntegral_intervalIntegral_swap
        (((hc23 θ₁).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set hsub_uIoc)
    have hswap2 : (∫ θ₁ in (0 : ℝ)..(2 * π), ∫ θ₃ in (0 : ℝ)..(2 * π),
          ∫ θ₂ in (0 : ℝ)..(2 * π), G θ₁ θ₂ θ₃) =
        ∫ θ₃ in (0 : ℝ)..(2 * π), ∫ θ₁ in (0 : ℝ)..(2 * π),
          ∫ θ₂ in (0 : ℝ)..(2 * π), G θ₁ θ₂ θ₃ :=
      intervalIntegral_intervalIntegral_swap
        (((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun p : ℝ × ℝ ↦ fun θ₂ ↦ G p.1 θ₂ p.2)
          (hG_cont.comp ((continuous_fst.comp continuous_fst).prodMk
            (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))) 0 (2 * π)
          ).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          hsub_uIoc)
    rw [hG_fub, hswap1, hswap2]
    have hrot : ∀ θ₃ : ℝ,
        (∫ θ₁ in (0 : ℝ)..(2 * π), ∫ θ₂ in (0 : ℝ)..(2 * π), G θ₁ θ₂ θ₃) =
          ∫ ψ₁ in (0 : ℝ)..(2 * π), ∫ ψ₂ in (0 : ℝ)..(2 * π),
            Complex.exp (Complex.I * ((l₁ : ℂ) * ψ₁ + (l₂ : ℂ) * ψ₂)) *
              (Real.exp (-‖w ψ₁ ψ₂ 0‖ ^ 2 / (4 * eps)) : ℂ) := fun θ₃ ↦ by
      have hper₁ : Function.Periodic (fun θ₁ : ℝ ↦ ∫ θ₂ in (0 : ℝ)..(2 * π), G θ₁ θ₂ θ₃)
          (2 * π) := fun θ₁ ↦ intervalIntegral.integral_congr fun θ₂ _ ↦ by
        dsimp only [G, w, u]; rw [MeasureTheory.polarVec2D_add_two_pi]
        exact congrArg (· * _) (Complex.exp_eq_exp_iff_exists_int.mpr ⟨l₁, by push_cast; ring⟩)
      rw [← intervalIntegral_zero_two_pi_add_right hper₁ θ₃]
      refine intervalIntegral.integral_congr fun ψ₁ _ ↦ ?_
      have hper₂ : Function.Periodic (fun θ₂ : ℝ ↦ G (ψ₁ + θ₃) θ₂ θ₃) (2 * π) := fun θ₂ ↦ by
        dsimp only [G, w, u]; rw [MeasureTheory.polarVec2D_add_two_pi]
        exact congrArg (· * _) (Complex.exp_eq_exp_iff_exists_int.mpr ⟨l₂, by push_cast; ring⟩)
      rw [← intervalIntegral_zero_two_pi_add_right hper₂ θ₃]
      refine intervalIntegral.integral_congr fun ψ₂ _ ↦ ?_
      dsimp only [G, w, u]
      have hphase_eq : (l₁ : ℂ) * (ψ₁ + θ₃ : ℝ) + (l₂ : ℂ) * (ψ₂ + θ₃ : ℝ) + (l₃ : ℂ) * θ₃ =
          (l₁ : ℂ) * ψ₁ + (l₂ : ℂ) * ψ₂ := by
        have hsum0 : (l₁ : ℂ) + (l₂ : ℂ) + (l₃ : ℂ) = 0 := by exact_mod_cast hl
        push_cast; linear_combination (θ₃ : ℂ) * hsum0
      have hnorm_eq : ‖a₁ • MeasureTheory.polarVec2D 1 (ψ₁ + θ₃) +
          a₂ • MeasureTheory.polarVec2D 1 (ψ₂ + θ₃) + a₃ • MeasureTheory.polarVec2D 1 θ₃‖ ^ 2 =
          ‖a₁ • MeasureTheory.polarVec2D 1 ψ₁ + a₂ • MeasureTheory.polarVec2D 1 ψ₂ +
          a₃ • MeasureTheory.polarVec2D 1 0‖ ^ 2 := by
        rw [norm_sq_polar_linear_comb, norm_sq_polar_linear_comb]
        simp only [add_sub_add_right_eq_sub, add_sub_cancel_right, sub_zero]
      rw [hphase_eq, hnorm_eq]
    simp_rw [hrot]
    rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul]; push_cast; ring
  let F : ℝ → ℝ → ℂ := fun θ₁ θ₂ ↦
    Complex.exp (Complex.I * ((l₁ : ℂ) * θ₁ + (l₂ : ℂ) * θ₂)) *
      (Real.exp (-‖w θ₁ θ₂ 0‖ ^ 2 / (4 * eps)) : ℂ)
  have hF_cont : Continuous fun p : ℝ × ℝ ↦ F p.1 p.2 := by
    simpa only [Function.comp_def, F, w, u, Int.cast_zero, zero_mul, add_zero] using
      (continuous_tripleAngularPhase l₁ l₂ 0 a₁ a₂ a₃ eps).comp
        (continuous_fst.prodMk (continuous_snd.prodMk (continuous_const (y := (0 : ℝ)))))
  have hre := congrArg Complex.re (horder1.symm.trans horder2)
  rw [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] at hre
  change _ = (2 * π ^ 2 / eps) * (∫ θ₁ in (0 : ℝ)..(2 * π), ∫ θ₂ in (0 : ℝ)..(2 * π),
    F θ₁ θ₂).re at hre
  rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun θ₁ θ₂ ↦ F θ₁ θ₂) hF_cont 0 (2 * π)).intervalIntegrable 0 (2 * π))] at hre
  have hre_inner : (∫ θ₁ in (0 : ℝ)..(2 * π),
      Complex.reCLM (∫ θ₂ in (0 : ℝ)..(2 * π), F θ₁ θ₂)) =
      ∫ θ₁ in (0 : ℝ)..(2 * π), ∫ θ₂ in (0 : ℝ)..(2 * π),
        Real.cos ((l₁ : ℝ) * θ₁ + (l₂ : ℝ) * θ₂) * Real.exp (-‖w θ₁ θ₂ 0‖ ^ 2 / (4 * eps)) := by
    refine intervalIntegral.integral_congr fun θ₁ _ ↦ ?_
    have hF1 : Continuous (F θ₁) := hF_cont.comp (continuous_const.prodMk continuous_id)
    rw [← Complex.reCLM.intervalIntegral_comp_comm (hF1.intervalIntegrable 0 (2 * π))]
    refine intervalIntegral.integral_congr fun θ₂ _ ↦ ?_
    dsimp only [F]
    rw [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, show Complex.I * ((l₁ : ℂ) * (θ₁ : ℂ) + (l₂ : ℂ) * (θ₂ : ℂ)) =
        (((l₁ : ℝ) * θ₁ + (l₂ : ℝ) * θ₂ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  rw [hre_inner] at hre; rw [tripleBesselAngularGauss_def]
  have hpi : π ≠ 0 := Real.pi_ne_zero; have heps' : eps ≠ 0 := heps.ne'
  dsimp only [w, u] at hre; field_simp at hre ⊢; linarith

/-! ### Section 3: Triangle-law exact evaluation -/

private def equivProd2D : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma volume_preserving_equivProd2D : MeasurePreserving equivProd2D volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

private lemma volume_real_square_preimage :
    volume.real (equivProd2D ⁻¹' (Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π))) =
      (2 * π) ^ 2 := by
  rw [Measure.real_def,
    volume_preserving_equivProd2D.measure_preimage
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  ring

private lemma continuous_coord2D (i : Fin 2) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i

private lemma continuous_toLp2D :
    Continuous (fun p : ℝ × ℝ ↦ (WithLp.toLp 2 ![p.1, p.2] : EuclideanSpace ℝ (Fin 2))) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)

private lemma integrable_exp_neg_div_normSq {a : ℝ} (ha : 0 < a) :
    Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-‖y‖ ^ 2 / a)) volume :=
  (integrable_cexp_neg_mul_sq_real (inv_pos.mpr ha)).congr
    (ae_of_all _ fun _ ↦ congrArg Real.exp (by ring))

private lemma integral_exp_neg_div_normSq {a : ℝ} (ha : 0 < a) :
    ∫ y : EuclideanSpace ℝ (Fin 2), Real.exp (-‖y‖ ^ 2 / a) = π * a := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin 2))
    (b := a⁻¹) (inv_pos.mpr ha)
  have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  rw [hrank] at h
  norm_num at h
  refine Eq.trans ?_ h
  congr 1; ext y; exact congrArg Real.exp (by ring)

private lemma tripleBesselAngularGauss_eq_setIntegral_Icc (l₁ l₂ : ℤ)
    (a₁ a₂ a₃ eps : ℝ) :
    tripleBesselAngularGauss l₁ l₂ a₁ a₂ a₃ eps =
      (1 / (8 * π ^ 2 * eps)) *
        ∫ x in equivProd2D ⁻¹' (Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π)),
          Real.cos ((l₁ : ℝ) * x 0 + (l₂ : ℝ) * x 1) *
            Real.exp (-‖a₁ • MeasureTheory.polarVec2D 1 (x 0) +
              a₂ • MeasureTheory.polarVec2D 1 (x 1) +
              a₃ • MeasureTheory.polarVec2D 1 0‖ ^ 2 / (4 * eps)) := by
  let g : ℝ × ℝ → ℝ := fun p ↦ Real.cos ((l₁ : ℝ) * p.1 + (l₂ : ℝ) * p.2) *
    Real.exp (-‖a₁ • MeasureTheory.polarVec2D 1 p.1 + a₂ • MeasureTheory.polarVec2D 1 p.2 +
      a₃ • MeasureTheory.polarVec2D 1 0‖ ^ 2 / (4 * eps))
  have hg_cont : Continuous g := by
    have hp : Continuous fun p : ℝ × ℝ ↦ a₁ • MeasureTheory.polarVec2D 1 p.1 +
        a₂ • MeasureTheory.polarVec2D 1 p.2 + a₃ • MeasureTheory.polarVec2D 1 0 :=
      (continuous_triplePolar a₁ a₂ a₃).comp
        (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
    exact (Real.continuous_cos.comp
      ((continuous_fst.const_mul (l₁ : ℝ)).add (continuous_snd.const_mul (l₂ : ℝ)))).mul
      (Real.continuous_exp.comp (((hp.norm.pow 2).neg).div_const (4 * eps)))
  have hg_int_Ioc : IntegrableOn g (Ioc (0 : ℝ) (2 * π) ×ˢ Ioc (0 : ℝ) (2 * π)) volume :=
    (hg_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [tripleBesselAngularGauss_def]
  congr 1
  calc ∫ θ₁ in (0 : ℝ)..(2 * π), ∫ θ₂ in (0 : ℝ)..(2 * π), g (θ₁, θ₂)
      = ∫ θ₁ in Ioc (0 : ℝ) (2 * π), ∫ θ₂ in Ioc (0 : ℝ) (2 * π), g (θ₁, θ₂) := by
          simp only [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
    _ = ∫ p in Ioc (0 : ℝ) (2 * π) ×ˢ Ioc (0 : ℝ) (2 * π), g p := by
          rw [Measure.volume_eq_prod] at hg_int_Ioc
          rw [← setIntegral_prod _ hg_int_Ioc, Measure.volume_eq_prod]
    _ = ∫ p in Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π), g p :=
          setIntegral_congr_set (Measure.set_prod_ae_eq Ioc_ae_eq_Icc Ioc_ae_eq_Icc)
    _ = ∫ x in equivProd2D ⁻¹' (Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π)), g (equivProd2D x) :=
          (volume_preserving_equivProd2D.setIntegral_preimage_emb
            equivProd2D.measurableEmbedding g _).symm

private lemma eq_of_cos_eq_on_zero_two_pi {θ α : ℝ} (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hα0 : 0 < α) (hαπ : α < π) (hcos : Real.cos θ = Real.cos α) :
    θ = α ∨ θ = 2 * π - α := by
  rcases le_or_gt θ π with hθπ | hπθ
  · exact Or.inl (Real.strictAntiOn_cos.injOn ⟨hθ0, hθπ⟩ ⟨hα0.le, hαπ.le⟩ hcos)
  · have hcos' : Real.cos (2 * π - θ) = Real.cos α := by rw [Real.cos_two_pi_sub]; exact hcos
    have h := Real.strictAntiOn_cos.injOn ⟨by linarith, by linarith⟩ ⟨hα0.le, hαπ.le⟩ hcos'
    exact Or.inr (by linarith)

private lemma triangle_identities_of_cos {a₁ a₂ a₃ υ₁ υ₂ υ₃ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hυ₁ : 0 < υ₁) (hυ₂ : 0 < υ₂) (hυ₃ : 0 < υ₃) (hsum : υ₁ + υ₂ + υ₃ = π)
    (hc₁ : a₁ ^ 2 = a₂ ^ 2 + a₃ ^ 2 - 2 * a₂ * a₃ * Real.cos υ₁)
    (hc₂ : a₂ ^ 2 = a₁ ^ 2 + a₃ ^ 2 - 2 * a₁ * a₃ * Real.cos υ₂)
    (hc₃ : a₃ ^ 2 = a₁ ^ 2 + a₂ ^ 2 - 2 * a₁ * a₂ * Real.cos υ₃) :
    (a₁ + a₂ ≠ a₃ ∧ a₁ + a₃ ≠ a₂ ∧ a₂ + a₃ ≠ a₁) ∧
      a₁ * Real.cos υ₂ + a₂ * Real.cos υ₁ = a₃ ∧ a₁ * Real.sin υ₂ = a₂ * Real.sin υ₁ := by
  have hcos_lt : ∀ {υ : ℝ}, 0 < υ → υ < π → -1 < Real.cos υ ∧ Real.cos υ < 1 := fun {υ} h0 hπ ↦
    ⟨by rw [← Real.cos_pi]; exact Real.strictAntiOn_cos ⟨h0.le, hπ.le⟩ ⟨pi_pos.le, le_rfl⟩ hπ,
     by rw [← Real.cos_zero]; exact Real.strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ ⟨h0.le, hπ.le⟩ h0⟩
  have hlt1 := hcos_lt hυ₁ (by linarith)
  have hlt2 := hcos_lt hυ₂ (by linarith)
  have hlt3 := hcos_lt hυ₃ (by linarith)
  have hne12 : a₁ + a₂ ≠ a₃ := fun h ↦ by subst h; nlinarith [mul_pos ha₁ ha₂, hlt3.1]
  have hne13 : a₁ + a₃ ≠ a₂ := fun h ↦ by subst h; nlinarith [mul_pos ha₁ ha₃, hlt2.1]
  have hne23 : a₂ + a₃ ≠ a₁ := fun h ↦ by subst h; nlinarith [mul_pos ha₂ ha₃, hlt1.1]
  have hcos_sum : a₁ * Real.cos υ₂ + a₂ * Real.cos υ₁ = a₃ := by
    have hmul : 2 * a₃ * (a₁ * Real.cos υ₂ + a₂ * Real.cos υ₁ - a₃) = 0 := by linarith [hc₁, hc₂]
    rcases mul_eq_zero.mp hmul with _ | _ <;> linarith
  have hsin_eq : a₁ * Real.sin υ₂ = a₂ * Real.sin υ₁ := by
    have hs1 : 0 < Real.sin υ₁ := Real.sin_pos_of_pos_of_lt_pi hυ₁ (by linarith)
    have hs2 : 0 < Real.sin υ₂ := Real.sin_pos_of_pos_of_lt_pi hυ₂ (by linarith)
    have hsq1 : Real.sin υ₁ ^ 2 = 1 - Real.cos υ₁ ^ 2 := by linarith [Real.sin_sq_add_cos_sq υ₁]
    have hsq2 : Real.sin υ₂ ^ 2 = 1 - Real.cos υ₂ ^ 2 := by linarith [Real.sin_sq_add_cos_sq υ₂]
    have hdiff : (2 * a₃) ^ 2 * ((a₁ * Real.sin υ₂) ^ 2 - (a₂ * Real.sin υ₁) ^ 2) = 0 := by
      have e1 : 2 * a₁ * a₃ * Real.cos υ₂ = a₁ ^ 2 + a₃ ^ 2 - a₂ ^ 2 := by linarith [hc₂]
      have e2 : 2 * a₂ * a₃ * Real.cos υ₁ = a₂ ^ 2 + a₃ ^ 2 - a₁ ^ 2 := by linarith [hc₁]
      rw [mul_pow, mul_pow, mul_pow, hsq2, hsq1]
      linear_combination -(2 * a₁ * a₃ * Real.cos υ₂ + (a₁ ^ 2 + a₃ ^ 2 - a₂ ^ 2)) * e1 +
        (2 * a₂ * a₃ * Real.cos υ₁ + (a₂ ^ 2 + a₃ ^ 2 - a₁ ^ 2)) * e2
    have hsq_eq : (a₁ * Real.sin υ₂) ^ 2 = (a₂ * Real.sin υ₁) ^ 2 := by
      rcases mul_eq_zero.mp hdiff with _ | _ <;> [exfalso; linarith]
      nlinarith
    nlinarith [mul_pos ha₁ hs2, mul_pos ha₂ hs1]
  exact ⟨⟨hne12, hne13, hne23⟩, hcos_sum, hsin_eq⟩

private def triVecMap (a₁ a₂ a₃ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  a₁ • MeasureTheory.polarVec2D 1 (x 0) + a₂ • MeasureTheory.polarVec2D 1 (x 1) +
    a₃ • MeasureTheory.polarVec2D 1 0

private lemma continuous_triVecMap (a₁ a₂ a₃ : ℝ) : Continuous (triVecMap a₁ a₂ a₃) :=
  ((((MeasureTheory.continuous_polarVec2D_right 1).comp (continuous_coord2D 0)).const_smul a₁).add
    (((MeasureTheory.continuous_polarVec2D_right 1).comp
      (continuous_coord2D 1)).const_smul a₂)).add continuous_const

private noncomputable def triVecFDeriv (a₁ a₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin (PiLp.basisFun 2 ℝ (Fin 2))
    (PiLp.basisFun 2 ℝ (Fin 2))
    !![-a₁ * Real.sin (x 0), -a₂ * Real.sin (x 1);
        a₁ * Real.cos (x 0),  a₂ * Real.cos (x 1)])

private lemma triVecFDeriv_apply (a₁ a₂ : ℝ) (x v : EuclideanSpace ℝ (Fin 2)) :
    (triVecFDeriv a₁ a₂ x v 0 = -a₁ * Real.sin (x 0) * v 0 + -a₂ * Real.sin (x 1) * v 1) ∧
      (triVecFDeriv a₁ a₂ x v 1 = a₁ * Real.cos (x 0) * v 0 + a₂ * Real.cos (x 1) * v 1) := by
  let b := PiLp.basisFun 2 ℝ (Fin 2)
  have hrepr : ∀ i : Fin 2, triVecFDeriv a₁ a₂ x v i = b.repr (Matrix.toLin b b
      !![-a₁ * Real.sin (x 0), -a₂ * Real.sin (x 1);
          a₁ * Real.cos (x 0), a₂ * Real.cos (x 1)] v) i := fun _ ↦ rfl
  constructor <;> [rw [hrepr 0]; rw [hrepr 1]] <;>
  · rw [Matrix.repr_toLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [b, PiLp.basisFun_repr, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

private lemma det_triVecFDeriv (a₁ a₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (triVecFDeriv a₁ a₂ x).det = a₁ * a₂ * Real.sin (x 1 - x 0) := by
  rw [triVecFDeriv, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; rw [Real.sin_sub]; ring

private lemma hasStrictFDerivAt_triVecMap (a₁ a₂ a₃ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasStrictFDerivAt (triVecMap a₁ a₂ a₃) (triVecFDeriv a₁ a₂ x) x := by
  rw [hasStrictFDerivAt_piLp]; intro i
  have h0 := PiLp.hasStrictFDerivAt_apply (𝕜 := ℝ) (E := fun _ : Fin 2 ↦ ℝ) 2 x 0
  have h1 := PiLp.hasStrictFDerivAt_apply (𝕜 := ℝ) (E := fun _ : Fin 2 ↦ ℝ) 2 x 1
  fin_cases i
  · change HasStrictFDerivAt (fun z ↦ triVecMap a₁ a₂ a₃ z 0)
      (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 ∘SL triVecFDeriv a₁ a₂ x) x
    have d0 := ((Real.hasStrictDerivAt_cos (x 0)).comp_hasStrictFDerivAt x h0).const_mul a₁
    have d1 := ((Real.hasStrictDerivAt_cos (x 1)).comp_hasStrictFDerivAt x h1).const_mul a₂
    rw [show (fun z : EuclideanSpace ℝ (Fin 2) ↦ triVecMap a₁ a₂ a₃ z 0) =
        fun z ↦ a₁ * Real.cos (z 0) + a₂ * Real.cos (z 1) + a₃ by
      ext z; simp only [triVecMap, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        MeasureTheory.polarVec2D_apply_zero, one_mul, Real.cos_zero, mul_one],
      show PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 ∘SL triVecFDeriv a₁ a₂ x =
        a₁ • (-Real.sin (x 0) • PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0) +
        a₂ • (-Real.sin (x 1) • PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1) by
      ext v
      simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply, add_apply, smul_apply,
        smul_eq_mul, (triVecFDeriv_apply a₁ a₂ x v).1]; ring]
    exact (d0.add d1).add_const a₃
  · change HasStrictFDerivAt (fun z ↦ triVecMap a₁ a₂ a₃ z 1)
      (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1 ∘SL triVecFDeriv a₁ a₂ x) x
    have d0 := ((Real.hasStrictDerivAt_sin (x 0)).comp_hasStrictFDerivAt x h0).const_mul a₁
    have d1 := ((Real.hasStrictDerivAt_sin (x 1)).comp_hasStrictFDerivAt x h1).const_mul a₂
    rw [show (fun z : EuclideanSpace ℝ (Fin 2) ↦ triVecMap a₁ a₂ a₃ z 1) =
        fun z ↦ a₁ * Real.sin (z 0) + a₂ * Real.sin (z 1) by
      ext z; simp only [triVecMap, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        MeasureTheory.polarVec2D_apply_one, one_mul, Real.sin_zero, mul_zero, add_zero],
      show PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1 ∘SL triVecFDeriv a₁ a₂ x =
        a₁ • (Real.cos (x 0) • PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0) +
        a₂ • (Real.cos (x 1) • PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1) by
      ext v
      simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply, add_apply, smul_apply,
        smul_eq_mul, (triVecFDeriv_apply a₁ a₂ x v).2]; ring]
    exact d0.add d1

private lemma triVecMap_zero_iff_on_Icc {a₁ a₂ a₃ υ₁ υ₂ υ₃ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hυ₁ : 0 < υ₁) (hυ₂ : 0 < υ₂) (hυ₃ : 0 < υ₃) (hsum : υ₁ + υ₂ + υ₃ = π)
    (hc₁ : a₁ ^ 2 = a₂ ^ 2 + a₃ ^ 2 - 2 * a₂ * a₃ * Real.cos υ₁)
    (hc₂ : a₂ ^ 2 = a₁ ^ 2 + a₃ ^ 2 - 2 * a₁ * a₃ * Real.cos υ₂)
    (hcos_sum : a₁ * Real.cos υ₂ + a₂ * Real.cos υ₁ = a₃)
    (hsin_eq : a₁ * Real.sin υ₂ = a₂ * Real.sin υ₁)
    {x : EuclideanSpace ℝ (Fin 2)} (hx0 : x 0 ∈ Icc 0 (2 * π)) (hx1 : x 1 ∈ Icc 0 (2 * π)) :
    triVecMap a₁ a₂ a₃ x = 0 ↔
      x = WithLp.toLp 2 ![π - υ₂, π + υ₁] ∨ x = WithLp.toLp 2 ![π + υ₂, π - υ₁] := by
  have hs1 : 0 < Real.sin υ₁ := Real.sin_pos_of_pos_of_lt_pi hυ₁ (by linarith)
  have hs2 : 0 < Real.sin υ₂ := Real.sin_pos_of_pos_of_lt_pi hυ₂ (by linarith)
  have hcoord : triVecMap a₁ a₂ a₃ x = 0 ↔
      a₁ * Real.cos (x 0) + a₂ * Real.cos (x 1) + a₃ = 0 ∧
      a₁ * Real.sin (x 0) + a₂ * Real.sin (x 1) = 0 := by
    rw [PiLp.ext_iff, Fin.forall_fin_two]
    simp only [triVecMap, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      MeasureTheory.polarVec2D_apply_zero, MeasureTheory.polarVec2D_apply_one, one_mul,
      Real.cos_zero, mul_one, Real.sin_zero, mul_zero, add_zero, PiLp.zero_apply]
  have hcos_add_pi (υ : ℝ) : Real.cos (π + υ) = -Real.cos υ := by rw [add_comm, Real.cos_add_pi]
  have hsin_add_pi (υ : ℝ) : Real.sin (π + υ) = -Real.sin υ := by rw [add_comm, Real.sin_add_pi]
  rw [hcoord]
  constructor
  · rintro ⟨hxc, hxs⟩
    have hcos_sym : ∀ {p q θ φ υ : ℝ}, 0 < p → p * Real.cos θ + a₃ = -q * Real.cos φ →
        p * Real.sin θ = -q * Real.sin φ → q ^ 2 = p ^ 2 + a₃ ^ 2 - 2 * p * a₃ * Real.cos υ →
        Real.cos θ = Real.cos (π - υ) := fun {p q θ φ υ} hp e1 e2 hc ↦ by
      have hsq : (p * Real.cos θ + a₃) ^ 2 + (p * Real.sin θ) ^ 2 =
          (-q * Real.cos φ) ^ 2 + (-q * Real.sin φ) ^ 2 := by rw [e1, e2]
      have hrel : 2 * p * a₃ * (Real.cos θ + Real.cos υ) = 0 := by
        linear_combination hsq + hc - p ^ 2 * Real.sin_sq_add_cos_sq θ +
          q ^ 2 * Real.sin_sq_add_cos_sq φ
      rw [eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hrel).resolve_left (by positivity)),
        Real.cos_pi_sub]
    have hx0_cases := eq_of_cos_eq_on_zero_two_pi hx0.1 hx0.2 (by linarith) (by linarith)
      (hcos_sym (q := a₂) (φ := x 1) (υ := υ₂) ha₁ (by linarith) (by linarith) hc₂)
    have hx1_cases := eq_of_cos_eq_on_zero_two_pi hx1.1 hx1.2 (by linarith) (by linarith)
      (hcos_sym (q := a₁) (φ := x 0) (υ := υ₁) ha₂ (by linarith) (by linarith) hc₁)
    rcases hx0_cases with h0a | h0b <;> rcases hx1_cases with h1a | h1b
    · exfalso; rw [h0a, h1a, Real.sin_pi_sub, Real.sin_pi_sub] at hxs; nlinarith
    · left; ext i; fin_cases i <;> [exact h0a; (dsimp; rw [h1b]; ring)]
    · right; ext i; fin_cases i <;> [(dsimp; rw [h0b]; ring); exact h1a]
    · exfalso
      rw [h0b, h1b, show 2 * π - (π - υ₂) = π + υ₂ by ring,
        show 2 * π - (π - υ₁) = π + υ₁ by ring, hsin_add_pi, hsin_add_pi] at hxs
      nlinarith
  · rintro (rfl | rfl) <;>
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_pi_sub, hcos_add_pi,
        Real.sin_pi_sub, hsin_add_pi]
      constructor <;> linarith

private lemma cos_phase_at_triZero {l₁ l₂ l₃ : ℤ} (hl : l₁ + l₂ + l₃ = 0) (υ₁ υ₂ : ℝ) :
    Real.cos ((l₁ : ℝ) * (π - υ₂) + (l₂ : ℝ) * (π + υ₁)) =
      ((-1 : ℝ) ^ l₃) * Real.cos ((l₁ : ℝ) * υ₂ - (l₂ : ℝ) * υ₁) ∧
    Real.cos ((l₁ : ℝ) * (π + υ₂) + (l₂ : ℝ) * (π - υ₁)) =
      ((-1 : ℝ) ^ l₃) * Real.cos ((l₁ : ℝ) * υ₂ - (l₂ : ℝ) * υ₁) := by
  have hl12 : (l₁ : ℝ) + (l₂ : ℝ) = -(l₃ : ℝ) := by
    have h : (l₁ : ℝ) + (l₂ : ℝ) + (l₃ : ℝ) = 0 := by exact_mod_cast hl
    linarith
  constructor
  · rw [show (l₁ : ℝ) * (π - υ₂) + (l₂ : ℝ) * (π + υ₁) =
        -(((l₁ : ℝ) * υ₂ - (l₂ : ℝ) * υ₁) + (l₃ : ℝ) * π) by linear_combination π * hl12,
      Real.cos_neg, Real.cos_add_int_mul_pi, mul_comm]
  · rw [show (l₁ : ℝ) * (π + υ₂) + (l₂ : ℝ) * (π - υ₁) =
        ((l₁ : ℝ) * υ₂ - (l₂ : ℝ) * υ₁) - (l₃ : ℝ) * π by linear_combination π * hl12,
      Real.cos_sub_int_mul_pi, mul_comm]

private lemma tendsto_inv_mul_exp_neg_div_zero {k : ℝ} (hk : 0 < k) :
    Tendsto (fun eps : ℝ ↦ (1 / eps) * Real.exp (-k / eps)) (𝓝[>] 0) (𝓝 0) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_inv_nhdsGT_zero.const_mul_atTop hk)
  have h2 : Tendsto (fun eps : ℝ ↦ (1 / k) * ((k * eps⁻¹) ^ 1 * Real.exp (-(k * eps⁻¹))))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using h1.const_mul (1 / k)
  refine h2.congr fun eps ↦ ?_
  have hk' : k ≠ 0 := hk.ne'
  rw [pow_one, show -(k * eps⁻¹) = -k / eps by ring, ← mul_assoc, ← mul_assoc,
    one_div_mul_cancel hk', one_mul, ← one_div]

private lemma tendsto_exp_neg_div_zero {k : ℝ} (hk : 0 < k) :
    Tendsto (fun eps : ℝ ↦ Real.exp (-k / eps)) (𝓝[>] 0) (𝓝 0) :=
  Real.tendsto_exp_atBot.comp <|
    (tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hk)).congr
      fun _ ↦ by simp only [Function.comp_apply]; ring

private lemma exists_open_triVec_local_gauss (l₁ l₂ : ℤ) {a₁ a₂ a₃ r₀ η : ℝ}
    (hr₀ : 0 < r₀) (hη : 0 < η)
    {Q_op : Set (EuclideanSpace ℝ (Fin 2))} (hQ_op : IsOpen Q_op)
    {p : EuclideanSpace ℝ (Fin 2)} (hp_Q : p ∈ Q_op) (hFp : triVecMap a₁ a₂ a₃ p = 0)
    (hdet_ne : a₁ * a₂ * Real.sin (p 1 - p 0) ≠ 0) :
    ∃ U : Set (EuclideanSpace ℝ (Fin 2)), ∃ δ : ℝ, 0 < δ ∧
      IsOpen U ∧ p ∈ U ∧ U ⊆ Q_op ∩ Metric.ball p r₀ ∧
        ∀ {eps : ℝ}, 0 < eps →
          |(1 / (8 * π ^ 2 * eps)) *
              (∫ x in U, Real.cos ((l₁ : ℝ) * x 0 + (l₂ : ℝ) * x 1) *
                Real.exp (-‖triVecMap a₁ a₂ a₃ x‖ ^ 2 / (4 * eps))) -
            (Real.cos ((l₁ : ℝ) * p 0 + (l₂ : ℝ) * p 1) /
              |a₁ * a₂ * Real.sin (p 1 - p 0)|) / (2 * π)| ≤
            η / 4 +
              (abs (Real.cos ((l₁ : ℝ) * p 0 + (l₂ : ℝ) * p 1) /
                |a₁ * a₂ * Real.sin (p 1 - p 0)|) / π) *
                Real.exp (-(δ ^ 2 / 8) / eps) := by
  let F := triVecMap a₁ a₂ a₃
  have hdetp : (triVecFDeriv a₁ a₂ p).det ≠ 0 := by rw [det_triVecFDeriv]; exact hdet_ne
  have hf : HasStrictFDerivAt F
      ((triVecFDeriv a₁ a₂ p).toContinuousLinearEquivOfDetNeZero hdetp :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) p := by
    dsimp only [F]; rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact hasStrictFDerivAt_triVecMap a₁ a₂ a₃ p
  let Φ := hf.toOpenPartialHomeomorph F
  have h0_t : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Φ.target := by
    rw [← hFp]; exact hf.image_mem_toOpenPartialHomeomorph_target
  have hsymm_0 : Φ.symm 0 = p := by
    rw [← hFp]; exact Φ.left_inv hf.mem_toOpenPartialHomeomorph_source
  let c := Real.cos ((l₁ : ℝ) * p 0 + (l₂ : ℝ) * p 1) / |a₁ * a₂ * Real.sin (p 1 - p 0)|
  let h_fun : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
    Real.cos ((l₁ : ℝ) * (Φ.symm y) 0 + (l₂ : ℝ) * (Φ.symm y) 1) /
      |a₁ * a₂ * Real.sin ((Φ.symm y) 1 - (Φ.symm y) 0)|
  have hh_cont_at : ∀ y ∈ Φ.target, a₁ * a₂ * Real.sin ((Φ.symm y) 1 - (Φ.symm y) 0) ≠ 0 →
      ContinuousAt h_fun y := fun y hy hnz ↦
    ((Real.continuous_cos.comp (((continuous_coord2D 0).const_mul (l₁ : ℝ)).add
      ((continuous_coord2D 1).const_mul _))).continuousAt.comp (Φ.continuousAt_symm hy)).div
      ((((Real.continuous_sin.comp ((continuous_coord2D 1).sub (continuous_coord2D 0))).const_mul
        (a₁ * a₂)).abs).continuousAt.comp (Φ.continuousAt_symm hy)) (abs_ne_zero.mpr hnz)
  let W : Set (EuclideanSpace ℝ (Fin 2)) :=
    Q_op ∩ Φ.source ∩ Metric.ball p r₀ ∩ {x | a₁ * a₂ * Real.sin (x 1 - x 0) ≠ 0}
  have hW_open : IsOpen W := ((hQ_op.inter Φ.open_source).inter Metric.isOpen_ball).inter
    (isOpen_ne.preimage ((Real.continuous_sin.comp
      ((continuous_coord2D 1).sub (continuous_coord2D 0))).const_mul (a₁ * a₂)))
  have hη₀ : 0 < π * η / 2 := by positivity
  have hh0 : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), |h_fun y - c| < π * η / 2 :=
    (Metric.tendsto_nhds.mp (hh_cont_at 0 h0_t (by rwa [hsymm_0])) (π * η / 2) hη₀).mono
      fun y hy ↦ by
        rwa [show h_fun 0 = c from by simp only [h_fun, hsymm_0, c], Real.dist_eq] at hy
  have hmem_t : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), y ∈ Φ.target :=
    Φ.open_target.mem_nhds h0_t
  have hmem_W : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), Φ.symm y ∈ W :=
    (Φ.continuousAt_symm h0_t).preimage_mem_nhds (hW_open.mem_nhds (by
      rw [hsymm_0]
      exact ⟨⟨⟨hp_Q, hf.mem_toOpenPartialHomeomorph_source⟩, Metric.mem_ball_self hr₀⟩,
        hdet_ne⟩))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp (hmem_t.and (hmem_W.and hh0))
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 δ
  let U : Set (EuclideanSpace ℝ (Fin 2)) := Φ.symm '' B
  have hU_sub_W : U ⊆ W := by rintro x ⟨y, hy, rfl⟩; exact (hδ hy).2.1
  have hU_open : IsOpen U := by
    have hU_eq : U = Φ.source ∩ F ⁻¹' B := by
      ext x; exact ⟨by rintro ⟨y, hy, rfl⟩; exact ⟨Φ.map_target (hδ hy).1, by
          change F (Φ.symm y) ∈ B; rwa [show F = ⇑Φ from rfl, Φ.right_inv (hδ hy).1]⟩,
        by rintro ⟨hx, hFx⟩; exact ⟨F x, hFx, Φ.left_inv hx⟩⟩
    rw [hU_eq]
    exact Φ.open_source.inter (Metric.isOpen_ball.preimage (continuous_triVecMap _ _ _))
  have hF_img : F '' U = B := by
    ext y; exact ⟨by rintro ⟨x, ⟨y₀, hy₀, rfl⟩, rfl⟩; rwa [show F = ⇑Φ from rfl,
        Φ.right_inv (hδ hy₀).1],
      fun hy ↦ ⟨Φ.symm y, ⟨y, hy, rfl⟩, Φ.right_inv (hδ hy).1⟩⟩
  refine ⟨U, δ, hδ_pos, hU_open, ⟨0, Metric.mem_ball_self hδ_pos, hsymm_0⟩,
    fun x hx ↦ ⟨(hU_sub_W hx).1.1.1, (hU_sub_W hx).1.2⟩, fun {eps} heps_pos ↦ ?_⟩
  let g_ang : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    Real.cos ((l₁ : ℝ) * x 0 + (l₂ : ℝ) * x 1) * Real.exp (-‖F x‖ ^ 2 / (4 * eps))
  let G : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ h_fun y * Real.exp (-‖y‖ ^ 2 / (4 * eps))
  have hjac := integral_image_eq_integral_abs_det_fderiv_smul (μ := volume) hU_open.measurableSet
    (fun x _ ↦ (hasStrictFDerivAt_triVecMap a₁ a₂ a₃ x).hasFDerivAt.hasFDerivWithinAt)
    (Φ.injOn.mono fun x hx ↦ (hU_sub_W hx).1.1.2) G
  rw [hF_img] at hjac
  have hU_eq_B : ∫ x in U, g_ang x = ∫ y in B, G y := by
    refine (setIntegral_congr_fun hU_open.measurableSet fun x hx ↦ ?_).trans hjac.symm
    have hsy : Φ.symm (F x) = x := Φ.left_inv (hU_sub_W hx).1.1.2
    have hnz : |a₁ * a₂ * Real.sin (x 1 - x 0)| ≠ 0 := abs_ne_zero.mpr (hU_sub_W hx).2
    dsimp only [G, g_ang, h_fun, F]
    rw [smul_eq_mul, hsy, det_triVecFDeriv]; field_simp
  have hgauss_int := integrable_exp_neg_div_normSq (by positivity : 0 < 4 * eps)
  have hgauss_val : ∫ y : EuclideanSpace ℝ (Fin 2), Real.exp (-‖y‖ ^ 2 / (4 * eps)) =
      4 * π * eps := by rw [integral_exp_neg_div_normSq (by positivity)]; ring
  have htail_int := integrable_exp_neg_div_normSq (by positivity : 0 < 8 * eps)
  have hBc_le : ∫ y in Bᶜ, Real.exp (-‖y‖ ^ 2 / (4 * eps)) ≤
      Real.exp (-(δ ^ 2 / 8) / eps) * (8 * π * eps) := by
    have hmono : ∫ y in Bᶜ, Real.exp (-‖y‖ ^ 2 / (4 * eps)) ≤
        ∫ y in Bᶜ, Real.exp (-(δ ^ 2 / 8) / eps) * Real.exp (-‖y‖ ^ 2 / (8 * eps)) := by
      refine setIntegral_mono_on hgauss_int.integrableOn (htail_int.const_mul _).integrableOn
        measurableSet_ball.compl fun y hy ↦ ?_
      rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hy
      rw [← Real.exp_add, Real.exp_le_exp]
      have hsq : δ ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith
      rw [show -‖y‖ ^ 2 / (4 * eps) = -(‖y‖ ^ 2 / (8 * eps)) - ‖y‖ ^ 2 / (8 * eps) by ring,
        show -(δ ^ 2 / 8) / eps + -‖y‖ ^ 2 / (8 * eps) =
          -(δ ^ 2 / (8 * eps)) - ‖y‖ ^ 2 / (8 * eps) by ring]; gcongr
    rw [integral_const_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left ((setIntegral_le_integral htail_int
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).trans_eq
      (by rw [integral_exp_neg_div_normSq (by positivity)]; ring)) (Real.exp_pos _).le)
  have hG_cont : ContinuousOn G B := fun y hy ↦
    (hh_cont_at y (hδ hy).1 (hδ hy).2.1.2).continuousWithinAt.mul
      (Real.continuous_exp.comp
        (((continuous_norm.pow 2).neg).div_const (4 * eps))).continuousWithinAt
  have hG_int : IntegrableOn G B volume := by
    refine (hgauss_int.const_mul (|c| + π * η / 2)).integrableOn.mono'
      (hG_cont.aestronglyMeasurable measurableSet_ball) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    have hbd : |h_fun y| ≤ |c| + π * η / 2 := by
      linarith [(abs_sub_abs_le_abs_sub (h_fun y) c).trans (hδ hy).2.2.le]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right hbd (Real.exp_pos _).le
  have hsplit_B : (∫ y in B, G y) - c * (4 * π * eps) =
      (∫ y in B, (h_fun y - c) * Real.exp (-‖y‖ ^ 2 / (4 * eps))) -
        c * ∫ y in Bᶜ, Real.exp (-‖y‖ ^ 2 / (4 * eps)) := by
    have hB_eq : (∫ y in B, Real.exp (-‖y‖ ^ 2 / (4 * eps))) +
        ∫ y in Bᶜ, Real.exp (-‖y‖ ^ 2 / (4 * eps)) = 4 * π * eps :=
      (integral_add_compl measurableSet_ball hgauss_int).trans hgauss_val
    have hdiff : (∫ y in B, G y) - (∫ y in B, c * Real.exp (-‖y‖ ^ 2 / (4 * eps))) =
        ∫ y in B, (h_fun y - c) * Real.exp (-‖y‖ ^ 2 / (4 * eps)) := by
      rw [← integral_sub hG_int (hgauss_int.const_mul c).integrableOn]
      exact setIntegral_congr_fun measurableSet_ball fun y _ ↦ by dsimp only [G]; ring
    rw [integral_const_mul] at hdiff; rw [← hB_eq, mul_add, ← sub_sub, hdiff]
  have hterm1 : |∫ y in B, (h_fun y - c) * Real.exp (-‖y‖ ^ 2 / (4 * eps))| ≤
      (π * η / 2) * (4 * π * eps) := by
    rw [← Real.norm_eq_abs]; refine (norm_integral_le_integral_norm _).trans ?_
    have hle1 : ∫ y in B, ‖(h_fun y - c) * Real.exp (-‖y‖ ^ 2 / (4 * eps))‖ ≤
        ∫ y in B, (π * η / 2) * Real.exp (-‖y‖ ^ 2 / (4 * eps)) := by
      refine setIntegral_mono_on (((hG_int.sub (hgauss_int.const_mul c).integrableOn).congr_fun
          (fun y _ ↦ by dsimp only [G, Pi.sub_apply]; ring) measurableSet_ball).norm)
        (hgauss_int.const_mul _).integrableOn measurableSet_ball fun y hy ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (hδ hy).2.2.le (Real.exp_pos _).le
    rw [integral_const_mul] at hle1
    exact hle1.trans (mul_le_mul_of_nonneg_left ((setIntegral_le_integral hgauss_int
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).trans_eq hgauss_val) hη₀.le)
  have hterm2 : |c * ∫ y in Bᶜ, Real.exp (-‖y‖ ^ 2 / (4 * eps))| ≤
      |c| * (Real.exp (-(δ ^ 2 / 8) / eps) * (8 * π * eps)) := by
    rw [abs_mul, abs_of_nonneg (setIntegral_nonneg measurableSet_ball.compl
      fun _ _ ↦ (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left hBc_le (abs_nonneg c)
  have hpi : π ≠ 0 := Real.pi_ne_zero; have heps0 : eps ≠ 0 := heps_pos.ne'
  have htri := (abs_add_le _ _).trans (add_le_add hterm1 ((abs_neg _).trans_le hterm2))
  dsimp only [F]
  rw [show (1 / (8 * π ^ 2 * eps)) * (∫ x in U, g_ang x) - c / (2 * π) =
      (1 / (8 * π ^ 2 * eps)) * ((∫ y in B, G y) - c * (4 * π * eps)) by
    rw [hU_eq_B]; field_simp; ring, abs_mul,
    abs_of_pos (by positivity : 0 < 1 / (8 * π ^ 2 * eps)), hsplit_B, sub_eq_add_neg]
  exact (mul_le_mul_of_nonneg_left htri (by positivity)).trans_eq (by field_simp; ring)

private lemma tendsto_tripleBesselAngularGauss_of_triangle {l₁ l₂ l₃ : ℤ} (hl : l₁ + l₂ + l₃ = 0)
    {a₁ a₂ a₃ υ₁ υ₂ υ₃ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hυ₁ : 0 < υ₁) (hυ₂ : 0 < υ₂) (hυ₃ : 0 < υ₃) (hsum : υ₁ + υ₂ + υ₃ = π)
    (hc₁ : a₁ ^ 2 = a₂ ^ 2 + a₃ ^ 2 - 2 * a₂ * a₃ * Real.cos υ₁)
    (hc₂ : a₂ ^ 2 = a₁ ^ 2 + a₃ ^ 2 - 2 * a₁ * a₃ * Real.cos υ₂)
    (hc₃ : a₃ ^ 2 = a₁ ^ 2 + a₂ ^ 2 - 2 * a₁ * a₂ * Real.cos υ₃) :
    Tendsto (tripleBesselAngularGauss l₁ l₂ a₁ a₂ a₃) (𝓝[>] 0)
      (𝓝 (((-1 : ℝ) ^ l₃) * Real.cos ((l₁ : ℝ) * υ₂ - (l₂ : ℝ) * υ₁) /
        (π * a₁ * a₂ * Real.sin υ₃))) := by
  obtain ⟨_, hcos_sum, hsin_eq⟩ := triangle_identities_of_cos ha₁ ha₂ ha₃ hυ₁ hυ₂ hυ₃ hsum
    hc₁ hc₂ hc₃
  have hs3 : 0 < Real.sin υ₃ := Real.sin_pos_of_pos_of_lt_pi hυ₃ (by linarith)
  let F := triVecMap a₁ a₂ a₃
  let Q_op : Set (EuclideanSpace ℝ (Fin 2)) := equivProd2D ⁻¹' (Ioo 0 (2 * π) ×ˢ Ioo 0 (2 * π))
  let Q_cl : Set (EuclideanSpace ℝ (Fin 2)) := equivProd2D ⁻¹' (Icc 0 (2 * π) ×ˢ Icc 0 (2 * π))
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![π - υ₂, π + υ₁]
  let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![π + υ₂, π - υ₁]
  have hQ_mem : ∀ {u v : ℝ}, 0 < u → u < 2 * π → 0 < v → v < 2 * π →
      (WithLp.toLp 2 ![u, v] : EuclideanSpace ℝ (Fin 2)) ∈ Q_op := fun hu0 hu1 hv0 hv1 ↦ by
    simp only [Q_op, mem_preimage, mem_prod, mem_Ioo, equivProd2D, MeasurableEquiv.trans_apply,
      MeasurableEquiv.coe_toLp_symm, MeasurableEquiv.finTwoArrow_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]; exact ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩
  have hp₁_Q : p₁ ∈ Q_op := hQ_mem (by linarith) (by linarith) (by linarith) (by linarith)
  have hp₂_Q : p₂ ∈ Q_op := hQ_mem (by linarith) (by linarith) (by linarith) (by linarith)
  have hp_ne : p₁ ≠ p₂ := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp only [p₁, p₂, Matrix.cons_val_zero] at this; linarith
  have hFp₁ : F p₁ = 0 :=
    (triVecMap_zero_iff_on_Icc ha₁ ha₂ ha₃ hυ₁ hυ₂ hυ₃ hsum hc₁ hc₂ hcos_sum hsin_eq
      ⟨hp₁_Q.1.1.le, hp₁_Q.1.2.le⟩ ⟨hp₁_Q.2.1.le, hp₁_Q.2.2.le⟩).mpr (Or.inl rfl)
  have hFp₂ : F p₂ = 0 :=
    (triVecMap_zero_iff_on_Icc ha₁ ha₂ ha₃ hυ₁ hυ₂ hυ₃ hsum hc₁ hc₂ hcos_sum hsin_eq
      ⟨hp₂_Q.1.1.le, hp₂_Q.1.2.le⟩ ⟨hp₂_Q.2.1.le, hp₂_Q.2.2.le⟩).mpr (Or.inr rfl)
  have hQ_op_open : IsOpen Q_op := (isOpen_Ioo.preimage (continuous_coord2D 0)).inter
    (isOpen_Ioo.preimage (continuous_coord2D 1))
  have hQ_cl_compact : IsCompact Q_cl := by
    have himg : Q_cl = (fun p : ℝ × ℝ ↦ (WithLp.toLp 2 ![p.1, p.2] : EuclideanSpace ℝ (Fin 2))) ''
        (Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π)) := by
      ext x; exact ⟨fun hx ↦ ⟨(x 0, x 1), hx, by ext i; fin_cases i <;> rfl⟩,
        by rintro ⟨p, hp, rfl⟩; exact hp⟩
    rw [himg]; exact (isCompact_Icc.prod isCompact_Icc).image continuous_toLp2D
  have hQ_sub : Q_op ⊆ Q_cl := fun _ hx ↦ ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩
  have hdet1 : a₁ * a₂ * Real.sin (p₁ 1 - p₁ 0) = a₁ * a₂ * Real.sin υ₃ := by
    rw [show p₁ 1 - p₁ 0 = π - υ₃ by
      simp only [p₁, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith, Real.sin_pi_sub]
  have hdet2 : a₁ * a₂ * Real.sin (p₂ 1 - p₂ 0) = -(a₁ * a₂ * Real.sin υ₃) := by
    rw [show p₂ 1 - p₂ 0 = -(π - υ₃) by
      simp only [p₂, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith,
      Real.sin_neg, Real.sin_pi_sub]; ring
  let c : ℝ := ((-1 : ℝ) ^ l₃) * Real.cos ((l₁ : ℝ) * υ₂ - (l₂ : ℝ) * υ₁) /
    (a₁ * a₂ * Real.sin υ₃)
  have hphase := cos_phase_at_triZero hl υ₁ υ₂
  have hc1_eq : Real.cos ((l₁ : ℝ) * p₁ 0 + (l₂ : ℝ) * p₁ 1) /
      |a₁ * a₂ * Real.sin (p₁ 1 - p₁ 0)| = c := by
    rw [hdet1, abs_of_pos (by positivity)]
    simp only [p₁, Matrix.cons_val_zero, Matrix.cons_val_one, hphase.1, c]
  have hc2_eq : Real.cos ((l₁ : ℝ) * p₂ 0 + (l₂ : ℝ) * p₂ 1) /
      |a₁ * a₂ * Real.sin (p₂ 1 - p₂ 0)| = c := by
    rw [hdet2, abs_neg, abs_of_pos (by positivity)]
    simp only [p₂, Matrix.cons_val_zero, Matrix.cons_val_one, hphase.2, c]
  rw [Metric.tendsto_nhdsWithin_nhds]; intro η hη
  let r₀ : ℝ := dist p₁ p₂ / 2
  have hr₀ : 0 < r₀ := half_pos (dist_pos.mpr hp_ne)
  obtain ⟨U₁, δ₁, hδ₁_pos, hU₁_open, hp₁_U₁, hU₁_sub, hU₁_bd⟩ :=
    exists_open_triVec_local_gauss l₁ l₂ hr₀ hη hQ_op_open hp₁_Q hFp₁
      (by rw [hdet1]; positivity)
  obtain ⟨U₂, δ₂, hδ₂_pos, hU₂_open, hp₂_U₂, hU₂_sub, hU₂_bd⟩ :=
    exists_open_triVec_local_gauss l₁ l₂ hr₀ hη hQ_op_open hp₂_Q hFp₂
      (by rw [hdet2]; exact neg_ne_zero.mpr (by positivity))
  have hU₁_sub_Q : U₁ ⊆ Q_cl := fun x hx ↦ hQ_sub (hU₁_sub hx).1
  have hU₂_sub_Q : U₂ ⊆ Q_cl := fun x hx ↦ hQ_sub (hU₂_sub hx).1
  have hU_disj : Disjoint U₁ U₂ := Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    have htri := dist_triangle p₁ x p₂; rw [dist_comm p₁ x] at htri
    linarith [Metric.mem_ball.mp (hU₁_sub hx₁).2, Metric.mem_ball.mp (hU₂_sub hx₂).2,
      show r₀ + r₀ = dist p₁ p₂ by dsimp only [r₀]; ring]
  let K : Set (EuclideanSpace ℝ (Fin 2)) := Q_cl \ (U₁ ∪ U₂)
  have hK_compact : IsCompact K := hQ_cl_compact.diff (hU₁_open.union hU₂_open)
  have hc₀_ex : ∃ c₀, 0 < c₀ ∧ ∀ x ∈ K, c₀ ≤ ‖F x‖ := by
    by_cases hKne : K.Nonempty
    · obtain ⟨x₀, hx₀K, hx₀min⟩ := hK_compact.exists_isMinOn hKne
        (continuous_triVecMap a₁ a₂ a₃).norm.continuousOn
      have hFx₀ : F x₀ ≠ 0 := fun hz ↦ by
        rcases (triVecMap_zero_iff_on_Icc ha₁ ha₂ ha₃ hυ₁ hυ₂ hυ₃ hsum hc₁ hc₂ hcos_sum
          hsin_eq hx₀K.1.1 hx₀K.1.2).mp hz with rfl | rfl
        · exact hx₀K.2 (Or.inl hp₁_U₁)
        · exact hx₀K.2 (Or.inr hp₂_U₂)
      exact ⟨‖F x₀‖, norm_pos_iff.mpr hFx₀, fun x hx ↦ hx₀min hx⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      exact ⟨1, zero_lt_one, fun x hx ↦ by rw [hKne] at hx; exact False.elim hx⟩
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := hc₀_ex
  have ht_exp : ∀ {δ : ℝ}, 0 < δ → ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      (|c| / π) * Real.exp (-(δ ^ 2 / 8) / eps) < η / 6 := fun {δ} hδp ↦ by
    have hlim : Tendsto (fun eps : ℝ ↦ (|c| / π) * Real.exp (-(δ ^ 2 / 8) / eps))
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_exp_neg_div_zero
        (div_pos (sq_pos_of_pos hδp) (by norm_num : (0 : ℝ) < 8))).const_mul (|c| / π)
    refine (Metric.tendsto_nhds.mp hlim (η / 6) (by positivity)).mono fun eps he ↦ ?_
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at he
  have ht3 : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      (1 / (2 * eps)) * Real.exp (-c₀ ^ 2 / (4 * eps)) < η / 6 := by
    have hlim : Tendsto (fun eps : ℝ ↦ (1 / 2) * ((1 / eps) * Real.exp (-(c₀ ^ 2 / 4) / eps)))
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_inv_mul_exp_neg_div_zero
        (div_pos (sq_pos_of_pos hc₀_pos) (by norm_num : (0 : ℝ) < 4))).const_mul (1 / 2)
    refine (eventually_mem_nhdsWithin.and
        (Metric.tendsto_nhds.mp hlim (η / 6) (by positivity))).mono fun eps ⟨he0, he⟩ ↦ ?_
    have heps0 : 0 < eps := mem_Ioi.mp he0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at he
    rwa [show (1 / 2 : ℝ) * ((1 / eps) * Real.exp (-(c₀ ^ 2 / 4) / eps)) =
        (1 / (2 * eps)) * Real.exp (-c₀ ^ 2 / (4 * eps)) by
      rw [← mul_assoc, one_div_mul_one_div,
        show -(c₀ ^ 2 / 4) / eps = -c₀ ^ 2 / (4 * eps) by ring]] at he
  obtain ⟨η₂, hη₂_pos, hη₂⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((ht_exp hδ₁_pos).and ((ht_exp hδ₂_pos).and ht3))
  refine ⟨η₂, mem_Ioi.mp hη₂_pos, fun {eps} heps_pos heps_dist ↦ ?_⟩
  rw [mem_Ioi] at heps_pos; rw [Real.dist_eq, sub_zero, abs_of_pos heps_pos] at heps_dist
  have hbounds := hη₂ ⟨heps_pos, heps_dist⟩
  let g_ang : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    Real.cos ((l₁ : ℝ) * x 0 + (l₂ : ℝ) * x 1) * Real.exp (-‖F x‖ ^ 2 / (4 * eps))
  have hg_int_Q : IntegrableOn g_ang Q_cl volume :=
    ((Real.continuous_cos.comp (((continuous_coord2D 0).const_mul (l₁ : ℝ)).add
      ((continuous_coord2D 1).const_mul (l₂ : ℝ)))).mul (Real.continuous_exp.comp
      ((((continuous_triVecMap a₁ a₂ a₃).norm.pow 2).neg).div_const (4 * eps)))
      ).continuousOn.integrableOn_compact hQ_cl_compact
  have hQ_split : ∫ x in Q_cl, g_ang x =
      ((∫ x in U₁, g_ang x) + ∫ x in U₂, g_ang x) + ∫ x in K, g_ang x := by
    have hU_eq : Q_cl = (U₁ ∪ U₂) ∪ K := by
      ext x; exact ⟨fun hx ↦ by
        by_cases h : x ∈ U₁ ∪ U₂ <;> [exact Or.inl h; exact Or.inr ⟨hx, h⟩],
        by rintro ((h1 | h2) | hx) <;> [exact hU₁_sub_Q h1; exact hU₂_sub_Q h2; exact hx.1]⟩
    rw [hU_eq, setIntegral_union disjoint_sdiff_self_right hK_compact.measurableSet
      ((hg_int_Q.mono_set hU₁_sub_Q).union (hg_int_Q.mono_set hU₂_sub_Q))
      (hg_int_Q.mono_set Set.sdiff_subset), setIntegral_union hU_disj hU₂_open.measurableSet
        (hg_int_Q.mono_set hU₁_sub_Q) (hg_int_Q.mono_set hU₂_sub_Q)]
  have hU1_bd' := hU₁_bd heps_pos; rw [hc1_eq] at hU1_bd'
  have hU2_bd' := hU₂_bd heps_pos; rw [hc2_eq] at hU2_bd'
  have hK_bd : |(1 / (8 * π ^ 2 * eps)) * ∫ x in K, g_ang x| ≤
      (1 / (2 * eps)) * Real.exp (-c₀ ^ 2 / (4 * eps)) := by
    have hvol_K : volume.real K ≤ (2 * π) ^ 2 := by
      rw [← volume_real_square_preimage]
      exact measureReal_mono Set.sdiff_subset hQ_cl_compact.measure_lt_top.ne
    have hnorm : |∫ x in K, g_ang x| ≤ Real.exp (-c₀ ^ 2 / (4 * eps)) * (2 * π) ^ 2 := by
      have hk := norm_setIntegral_le_of_norm_le_const (f := g_ang) (s := K) (μ := volume)
        (hQ_cl_compact.measure_lt_top.trans_le' (measure_mono Set.sdiff_subset)) fun x hx ↦ by
          dsimp only [g_ang]; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          have hexp1 : Real.exp (-‖F x‖ ^ 2 / (4 * eps)) ≤ Real.exp (-c₀ ^ 2 / (4 * eps)) := by
            rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
            exact div_le_div_of_nonneg_right (by nlinarith [hc₀ x hx]) (by positivity)
          exact (mul_le_mul (Real.abs_cos_le_one _) hexp1 (Real.exp_pos _).le zero_le_one
            ).trans_eq (one_mul _)
      rw [Real.norm_eq_abs] at hk
      exact hk.trans (mul_le_mul_of_nonneg_left hvol_K (Real.exp_pos _).le)
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (8 * π ^ 2 * eps))]
    have hpi : π ≠ 0 := Real.pi_ne_zero; have heps0 : eps ≠ 0 := heps_pos.ne'
    exact (mul_le_mul_of_nonneg_left hnorm (by positivity)).trans_eq (by field_simp; ring)
  have hc_pi : c / π = ((-1 : ℝ) ^ l₃) * Real.cos ((l₁ : ℝ) * υ₂ - (l₂ : ℝ) * υ₁) /
      (π * a₁ * a₂ * Real.sin υ₃) := by dsimp only [c]; rw [div_div]; congr 1; ring
  rw [Real.dist_eq, tripleBesselAngularGauss_eq_setIntegral_Icc l₁ l₂ a₁ a₂ a₃ eps, ← hc_pi]
  change |(1 / (8 * π ^ 2 * eps)) * (∫ x in Q_cl, g_ang x) - c / π| < η
  rw [hQ_split, show (1 / (8 * π ^ 2 * eps)) *
      (((∫ x in U₁, g_ang x) + ∫ x in U₂, g_ang x) + ∫ x in K, g_ang x) - c / π =
      ((1 / (8 * π ^ 2 * eps)) * (∫ x in U₁, g_ang x) - c / (2 * π)) +
        ((1 / (8 * π ^ 2 * eps)) * (∫ x in U₂, g_ang x) - c / (2 * π)) +
        (1 / (8 * π ^ 2 * eps)) * (∫ x in K, g_ang x) by
    have hpi : π ≠ 0 := Real.pi_ne_zero; field_simp; ring]
  refine lt_of_le_of_lt ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) ?_
  linarith [hU1_bd'.trans_lt (add_lt_add_right hbounds.1 _),
    hU2_bd'.trans_lt (add_lt_add_right hbounds.2.1 _), hK_bd.trans_lt hbounds.2.2]

/-- **Triangle-law exact evaluation (convergence form)**: when `l₁ + l₂ + l₃ = 0` and
`a₁, a₂, a₃ > 0` satisfy the law of cosines with triangle angles `υ₁, υ₂, υ₃ > 0`,
`υ₁ + υ₂ + υ₃ = π`, the partial integrals `tripleBesselPartial l₁ l₂ l₃ a₁ a₂ a₃ R` converge
to `(-1) ^ l₃ * cos (l₁ * υ₂ - l₂ * υ₁) / (π * a₁ * a₂ * sin υ₃)` as `R → ∞`. -/
theorem tendsto_tripleBesselPartial_of_triangle {l₁ l₂ l₃ : ℤ} (hl : l₁ + l₂ + l₃ = 0)
    {a₁ a₂ a₃ υ₁ υ₂ υ₃ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hυ₁ : 0 < υ₁) (hυ₂ : 0 < υ₂) (hυ₃ : 0 < υ₃) (hsum : υ₁ + υ₂ + υ₃ = π)
    (hc₁ : a₁ ^ 2 = a₂ ^ 2 + a₃ ^ 2 - 2 * a₂ * a₃ * Real.cos υ₁)
    (hc₂ : a₂ ^ 2 = a₁ ^ 2 + a₃ ^ 2 - 2 * a₁ * a₃ * Real.cos υ₂)
    (hc₃ : a₃ ^ 2 = a₁ ^ 2 + a₂ ^ 2 - 2 * a₁ * a₂ * Real.cos υ₃) :
    Tendsto (tripleBesselPartial l₁ l₂ l₃ a₁ a₂ a₃) atTop
      (𝓝 (((-1 : ℝ) ^ l₃) * Real.cos ((l₁ : ℝ) * υ₂ - (l₂ : ℝ) * υ₁) /
        (π * a₁ * a₂ * Real.sin υ₃))) := by
  obtain ⟨⟨h₁₂, h₁₃, h₂₃⟩, _, _⟩ := triangle_identities_of_cos ha₁ ha₂ ha₃ hυ₁ hυ₂ hυ₃ hsum
    hc₁ hc₂ hc₃
  obtain ⟨L, hL⟩ := tendsto_tripleBesselPartial_of_nondegenerate l₁ l₂ l₃ ha₁ ha₂ ha₃ h₁₂ h₁₃ h₂₃
  have hg1 : Tendsto (tripleBesselGaussian l₁ l₂ l₃ a₁ a₂ a₃) (𝓝[>] 0) (𝓝 L) :=
    tendsto_tripleBesselGaussian_of_tendsto_partial l₁ l₂ l₃ hL
  have hg2 : Tendsto (tripleBesselGaussian l₁ l₂ l₃ a₁ a₂ a₃) (𝓝[>] 0)
      (𝓝 (((-1 : ℝ) ^ l₃) * Real.cos ((l₁ : ℝ) * υ₂ - (l₂ : ℝ) * υ₁) /
        (π * a₁ * a₂ * Real.sin υ₃))) :=
    (tendsto_tripleBesselAngularGauss_of_triangle hl ha₁ ha₂ ha₃ hυ₁ hυ₂ hυ₃ hsum hc₁ hc₂
      hc₃).congr' (eventually_mem_nhdsWithin.mono fun _ heps ↦
        (tripleBesselGaussian_eq_angularIntegral hl (mem_Ioi.mp heps)).symm)
  rwa [← tendsto_nhds_unique hg1 hg2]

/-- **Triangle-law exact evaluation (`tripleBesselIntegral` form)**: when `l₁ + l₂ + l₃ = 0` and
`a₁, a₂, a₃ > 0` form a triangle with angles `υ₁, υ₂, υ₃`,
`tripleBesselIntegral l₁ l₂ l₃ a₁ a₂ a₃ =
  (-1) ^ l₃ * cos (l₁ * υ₂ - l₂ * υ₁) / (π * a₁ * a₂ * sin υ₃)`. -/
theorem tripleBesselIntegral_of_triangle {l₁ l₂ l₃ : ℤ} (hl : l₁ + l₂ + l₃ = 0)
    {a₁ a₂ a₃ υ₁ υ₂ υ₃ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hυ₁ : 0 < υ₁) (hυ₂ : 0 < υ₂) (hυ₃ : 0 < υ₃) (hsum : υ₁ + υ₂ + υ₃ = π)
    (hc₁ : a₁ ^ 2 = a₂ ^ 2 + a₃ ^ 2 - 2 * a₂ * a₃ * Real.cos υ₁)
    (hc₂ : a₂ ^ 2 = a₁ ^ 2 + a₃ ^ 2 - 2 * a₁ * a₃ * Real.cos υ₂)
    (hc₃ : a₃ ^ 2 = a₁ ^ 2 + a₂ ^ 2 - 2 * a₁ * a₂ * Real.cos υ₃) :
    tripleBesselIntegral l₁ l₂ l₃ a₁ a₂ a₃ =
      ((-1 : ℝ) ^ l₃) * Real.cos ((l₁ : ℝ) * υ₂ - (l₂ : ℝ) * υ₁) /
        (π * a₁ * a₂ * Real.sin υ₃) := by
  rw [tripleBesselIntegral_def]
  exact (tendsto_tripleBesselPartial_of_triangle hl ha₁ ha₂ ha₃ hυ₁ hυ₂ hυ₃ hsum
    hc₁ hc₂ hc₃).limUnder_eq

/-! ### Section 4: Outside-triangle vanishing -/

private lemma tripleBesselGaussian_swap₂₃ (l₁ l₂ l₃ : ℤ) (a₁ a₂ a₃ eps : ℝ) :
    tripleBesselGaussian l₁ l₂ l₃ a₁ a₂ a₃ eps =
      tripleBesselGaussian l₁ l₃ l₂ a₁ a₃ a₂ eps := by
  simp only [tripleBesselGaussian_def, tripleBesselIntegrand_apply]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring

private lemma tripleBesselGaussian_rot₁₂₃ (l₁ l₂ l₃ : ℤ) (a₁ a₂ a₃ eps : ℝ) :
    tripleBesselGaussian l₁ l₂ l₃ a₁ a₂ a₃ eps =
      tripleBesselGaussian l₂ l₃ l₁ a₂ a₃ a₁ eps := by
  simp only [tripleBesselGaussian_def, tripleBesselIntegrand_apply]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring

private lemma tendsto_tripleBesselGaussian_zero_of_add_lt {l₁ l₂ l₃ : ℤ} (hl : l₁ + l₂ + l₃ = 0)
    {a₁ a₂ a₃ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hlt : a₁ + a₂ < a₃) :
    Tendsto (tripleBesselGaussian l₁ l₂ l₃ a₁ a₂ a₃) (𝓝[>] 0) (𝓝 0) := by
  let m : ℝ := a₃ - a₁ - a₂
  have hm : 0 < m := by dsimp only [m]; linarith
  have hlim : Tendsto (fun eps : ℝ ↦ (1 / 2) * ((1 / eps) * Real.exp (-(m ^ 2 / 4) / eps)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_inv_mul_exp_neg_div_zero
      (by positivity : 0 < m ^ 2 / 4)).const_mul (1 / 2)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_mem_nhdsWithin] with eps (heps : 0 < eps)
  rw [tripleBesselGaussian_eq_angularIntegral hl heps,
    tripleBesselAngularGauss_eq_setIntegral_Icc]
  let Q_cl : Set (EuclideanSpace ℝ (Fin 2)) :=
    equivProd2D ⁻¹' (Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π))
  have hQ_lt : volume Q_cl < ⊤ := by
    rw [volume_preserving_equivProd2D.measure_preimage
        (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet]
    exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  have hnorm_int := norm_setIntegral_le_of_norm_le_const (s := Q_cl) (μ := volume)
    (f := fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.cos ((l₁ : ℝ) * x 0 + (l₂ : ℝ) * x 1) *
        Real.exp (-‖triVecMap a₁ a₂ a₃ x‖ ^ 2 / (4 * eps)))
    hQ_lt fun x _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hpv : ∀ c θ : ℝ, ‖c • MeasureTheory.polarVec2D 1 θ‖ = |c| := fun c θ ↦ by
        rw [MeasureTheory.smul_polarVec2D, mul_one, MeasureTheory.norm_polarVec2D]
      have hvec_lb : m ≤ ‖triVecMap a₁ a₂ a₃ x‖ := by
        have h := norm_sub_le (triVecMap a₁ a₂ a₃ x)
          (a₁ • MeasureTheory.polarVec2D 1 (x 0) + a₂ • MeasureTheory.polarVec2D 1 (x 1))
        have hsub : triVecMap a₁ a₂ a₃ x -
            (a₁ • MeasureTheory.polarVec2D 1 (x 0) + a₂ • MeasureTheory.polarVec2D 1 (x 1)) =
            a₃ • MeasureTheory.polarVec2D 1 0 := by dsimp only [triVecMap]; abel
        have h12 := (norm_add_le (a₁ • MeasureTheory.polarVec2D 1 (x 0))
          (a₂ • MeasureTheory.polarVec2D 1 (x 1))).trans_eq (by
          rw [hpv, hpv, abs_of_nonneg ha₁, abs_of_nonneg ha₂])
        rw [hsub, hpv, abs_of_pos (by linarith : 0 < a₃)] at h
        dsimp only [m]; linarith
      have hexp_le : Real.exp (-‖triVecMap a₁ a₂ a₃ x‖ ^ 2 / (4 * eps)) ≤
          Real.exp (-m ^ 2 / (4 * eps)) := by
        rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      exact (mul_le_mul (Real.abs_cos_le_one _) hexp_le (Real.exp_pos _).le zero_le_one
        ).trans_eq (one_mul _)
  rw [volume_real_square_preimage] at hnorm_int
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 1 / (8 * π ^ 2 * eps))]
  have hpi : π ≠ 0 := Real.pi_ne_zero; have heps0 : eps ≠ 0 := heps.ne'
  refine (mul_le_mul_of_nonneg_left hnorm_int (by positivity)).trans_eq ?_
  rw [show -(m ^ 2 / 4) / eps = -m ^ 2 / (4 * eps) by ring]; field_simp; ring

/-- **Outside-triangle vanishing (convergence form)**: when `l₁ + l₂ + l₃ = 0`, `a₁, a₂, a₃ > 0`,
and one parameter strictly exceeds the sum of the other two, the improper triple-Bessel integral
converges to `0`. -/
theorem tendsto_tripleBesselPartial_zero_of_lt {l₁ l₂ l₃ : ℤ} (hl : l₁ + l₂ + l₃ = 0)
    {a₁ a₂ a₃ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hlt : a₁ + a₂ < a₃ ∨ a₁ + a₃ < a₂ ∨ a₂ + a₃ < a₁) :
    Tendsto (tripleBesselPartial l₁ l₂ l₃ a₁ a₂ a₃) atTop (𝓝 0) := by
  have hne : a₁ + a₂ ≠ a₃ ∧ a₁ + a₃ ≠ a₂ ∧ a₂ + a₃ ≠ a₁ := by
    rcases hlt with h | h | h <;> exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨L, hL⟩ := tendsto_tripleBesselPartial_of_nondegenerate l₁ l₂ l₃ ha₁ ha₂ ha₃
    hne.1 hne.2.1 hne.2.2
  have hg1 := tendsto_tripleBesselGaussian_of_tendsto_partial l₁ l₂ l₃ hL
  have hg2 : Tendsto (tripleBesselGaussian l₁ l₂ l₃ a₁ a₂ a₃) (𝓝[>] 0) (𝓝 0) := by
    rcases hlt with h | h | h
    · exact tendsto_tripleBesselGaussian_zero_of_add_lt hl ha₁.le ha₂.le h
    · have hl' : l₁ + l₃ + l₂ = 0 := by omega
      exact (tendsto_tripleBesselGaussian_zero_of_add_lt hl' ha₁.le ha₃.le h).congr fun eps ↦
        (tripleBesselGaussian_swap₂₃ l₁ l₂ l₃ a₁ a₂ a₃ eps).symm
    · have hl' : l₂ + l₃ + l₁ = 0 := by omega
      exact (tendsto_tripleBesselGaussian_zero_of_add_lt hl' ha₂.le ha₃.le h).congr fun eps ↦
        (tripleBesselGaussian_rot₁₂₃ l₁ l₂ l₃ a₁ a₂ a₃ eps).symm
  rwa [← tendsto_nhds_unique hg1 hg2]

/-- **Outside-triangle vanishing (`tripleBesselIntegral` form)**: when `l₁ + l₂ + l₃ = 0`,
`a₁, a₂, a₃ > 0`, and one parameter strictly exceeds the sum of the other two,
`tripleBesselIntegral l₁ l₂ l₃ a₁ a₂ a₃ = 0`. -/
theorem tripleBesselIntegral_eq_zero_of_lt {l₁ l₂ l₃ : ℤ} (hl : l₁ + l₂ + l₃ = 0)
    {a₁ a₂ a₃ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hlt : a₁ + a₂ < a₃ ∨ a₁ + a₃ < a₂ ∨ a₂ + a₃ < a₁) :
    tripleBesselIntegral l₁ l₂ l₃ a₁ a₂ a₃ = 0 := by
  rw [tripleBesselIntegral_def]
  exact (tendsto_tripleBesselPartial_zero_of_lt hl ha₁ ha₂ ha₃ hlt).limUnder_eq

/-! ### Section 5: Nondegenerate concrete witnesses -/

/-- Equilateral unit-side convergence witness (`l₁ = l₂ = l₃ = 0`, `a₁ = a₂ = a₃ = 1`):
`∫_0^∞ r J₀(r)^3 dr = 2 / (π √3)`. -/
theorem tendsto_tripleBesselPartial_equilateral_zero :
    Tendsto (tripleBesselPartial 0 0 0 1 1 1) atTop (𝓝 (2 / (π * Real.sqrt 3))) := by
  have h := tendsto_tripleBesselPartial_of_triangle (l₁ := 0) (l₂ := 0) (l₃ := 0) rfl
    (a₁ := 1) (a₂ := 1) (a₃ := 1) (υ₁ := π / 3) (υ₂ := π / 3) (υ₃ := π / 3)
    zero_lt_one zero_lt_one zero_lt_one (by positivity) (by positivity) (by positivity)
    (by ring) (by rw [Real.cos_pi_div_three]; norm_num)
    (by rw [Real.cos_pi_div_three]; norm_num) (by rw [Real.cos_pi_div_three]; norm_num)
  have hval : ((-1 : ℝ) ^ (0 : ℤ) * Real.cos ((0 : ℤ) * (π / 3) - (0 : ℤ) * (π / 3)) /
      (π * 1 * 1 * Real.sin (π / 3))) = 2 / (π * Real.sqrt 3) := by
    rw [Int.cast_zero, zero_mul, sub_self, Real.cos_zero, zpow_zero, one_mul, mul_one, mul_one,
      Real.sin_pi_div_three]; ring
  rwa [hval] at h

/-- Equilateral unit-side integral identity (`l₁ = l₂ = l₃ = 0`, `a₁ = a₂ = a₃ = 1`). -/
theorem tripleBesselIntegral_equilateral_zero :
    tripleBesselIntegral 0 0 0 1 1 1 = 2 / (π * Real.sqrt 3) := by
  rw [tripleBesselIntegral_def]; exact tendsto_tripleBesselPartial_equilateral_zero.limUnder_eq

/-- Equilateral unit-side sharp nonzero-order witness (`l₁ = 1, l₂ = 0, l₃ = -1`):
`∫_0^∞ r J₁(r) J₀(r) J_{-1}(r) dr = -1 / (π √3)`. -/
theorem tripleBesselIntegral_equilateral_one_zero_neg_one :
    tripleBesselIntegral 1 0 (-1) 1 1 1 = -(1 / (π * Real.sqrt 3)) := by
  have h := tripleBesselIntegral_of_triangle (l₁ := 1) (l₂ := 0) (l₃ := -1) (by omega)
    (a₁ := 1) (a₂ := 1) (a₃ := 1) (υ₁ := π / 3) (υ₂ := π / 3) (υ₃ := π / 3)
    zero_lt_one zero_lt_one zero_lt_one (by positivity) (by positivity) (by positivity)
    (by ring) (by rw [Real.cos_pi_div_three]; norm_num)
    (by rw [Real.cos_pi_div_three]; norm_num) (by rw [Real.cos_pi_div_three]; norm_num)
  rw [h, Int.cast_one, one_mul, Int.cast_zero, zero_mul, sub_zero, Real.cos_pi_div_three,
    Real.sin_pi_div_three, zpow_neg_one, inv_neg, inv_one]; ring

/-- Outside-triangle vanishing convergence witness (`a₁ = 1, a₂ = 1, a₃ = 3`). -/
theorem tendsto_tripleBesselPartial_one_one_three {l₁ l₂ l₃ : ℤ} (hl : l₁ + l₂ + l₃ = 0) :
    Tendsto (tripleBesselPartial l₁ l₂ l₃ 1 1 3) atTop (𝓝 0) :=
  tendsto_tripleBesselPartial_zero_of_lt hl zero_lt_one zero_lt_one (by norm_num)
    (Or.inl (by norm_num))

/-- Outside-triangle vanishing integral witness (`a₁ = 1, a₂ = 1, a₃ = 3`). -/
theorem tripleBesselIntegral_one_one_three {l₁ l₂ l₃ : ℤ} (hl : l₁ + l₂ + l₃ = 0) :
    tripleBesselIntegral l₁ l₂ l₃ 1 1 3 = 0 :=
  tripleBesselIntegral_eq_zero_of_lt hl zero_lt_one zero_lt_one (by norm_num)
    (Or.inl (by norm_num))

end Real

end

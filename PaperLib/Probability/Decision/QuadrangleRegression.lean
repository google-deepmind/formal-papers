module

public import PaperLib.Probability.Decision.RiskQuadrangle
public import Mathlib.Probability.Kernel.CondDistrib

import PaperLib.Data.EReal.Lattice
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.UniformOn
import Mathlib.Topology.Order.Bornology
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences
import TauCeti.Data.EReal.Operations

/-!
# Quadrangle Projections, Error-Shaping Decomposition, and Conditional Regression

Establishes uniform `L²`-ball coercivity of regular error measures along constant shifts, proves
Parts (c)–(e) of the Rockafellar–Uryasev Quadrangle Theorem together with full quadrangle
generation, derives the error-shaping and conditional-distribution regression decompositions, and
constructs the mean-based (`L²` variance) regular risk quadrangle with a non-degenerate witness on
`Bool` under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.IsRegularErrorMeasure.exists_coercivity_bound`: uniform `L²`-ball coercivity
  of a regular error measure along constant shifts.
* `ProbabilityTheory.IsRegularErrorMeasure.exists_Icc_eq_quadrangleStatistic`,
  `ProbabilityTheory.IsRegularErrorMeasure.isRegularDeviationMeasure_quadrangleDeviationOfError`,
  `ProbabilityTheory.IsRegularRegretMeasure.isRegularRiskMeasure_quadrangleRiskOfRegret`,
  `ProbabilityTheory.IsRegularErrorMeasure.isRegularRiskQuadrangle`: Quadrangle Theorem Parts
  (c)–(e) and full quadrangle generation from a regular error measure.
* `ProbabilityTheory.regressionResidualLp`, `ProbabilityTheory.error_shaping_decomposition`:
  `L²` regression residuals and the error-shaping decomposition over shift-invariant predictors.
* `ProbabilityTheory.expectation_regression_optimal_of_ae_condDistrib`: conditional-distribution
  optimality for expectation-type regression losses via kernel disintegration.
* `ProbabilityTheory.l2MeanQuadrangleError`,
  `ProbabilityTheory.isRegularRiskQuadrangle_l2MeanQuadrangle`,
  `ProbabilityTheory.exists_nontrivial_regularRiskQuadrangle_bool`: mean-based (`L²` variance)
  regular risk quadrangle and non-degenerate coin-flip witness.

## References

* Anton Malandii, Stan Uryasev, *Support Vector Regression: Risk Quadrangle Framework*,
  arXiv:2212.09178 (2022) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Set
open scoped Topology ENNReal RealInnerProductSpace

namespace ProbabilityTheory

section CoercivityAndProjections
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma norm_const_lp_two (c : ℝ) : ‖Lp.const 2 P c‖ = |c| := by
  have h := Lp.norm_const (p := (2 : ℝ≥0∞)) (μ := P) (c := c) (by norm_num)
  rwa [probReal_univ, Real.one_rpow, mul_one, Real.norm_eq_abs] at h

private lemma lp_const_smul (t c : ℝ) : t • Lp.const 2 P c = Lp.const 2 P (t * c) :=
  (Lp.constₗ 2 P ℝ).map_smul t c

private lemma lp_const_add (c₁ c₂ : ℝ) :
    Lp.const 2 P c₁ + Lp.const 2 P c₂ = Lp.const 2 P (c₁ + c₂) :=
  ((Lp.const 2 P).map_add c₁ c₂).symm

private lemma lp_const_sub (c₁ c₂ : ℝ) :
    Lp.const 2 P c₁ - Lp.const 2 P c₂ = Lp.const 2 P (c₁ - c₂) :=
  ((Lp.const 2 P).map_sub c₁ c₂).symm

private lemma lp_const_zero : Lp.const 2 P (0 : ℝ) = 0 := (Lp.const 2 P).map_zero

private lemma essSup_coe_ne_bot (X : Lp ℝ 2 P) :
    essSup (fun ω ↦ ((X : Ω → ℝ) ω : EReal)) P ≠ ⊥ := by
  intro hbot
  have hae : ∀ᵐ ω ∂P, ((X : Ω → ℝ) ω : EReal) ≤ ⊥ := by
    filter_upwards [ae_le_essSup (f := fun ω ↦ ((X : Ω → ℝ) ω : EReal)) (μ := P)] with ω hω
    rwa [hbot] at hω
  rcases hae.exists with ⟨ω, hω⟩
  exact EReal.coe_ne_bot _ (le_bot_iff.mp hω)

private lemma le_essSup_const_of_eq_coe {X : Lp ℝ 2 P} {c : ℝ}
    (hs : essSup (fun ω ↦ ((X : Ω → ℝ) ω : EReal)) P = (c : EReal)) :
    X ≤ Lp.const 2 P c := by
  rw [← Lp.coeFn_le]
  filter_upwards [ae_le_essSup (f := fun ω ↦ ((X : Ω → ℝ) ω : EReal)) (μ := P),
    Lp.coeFn_const 2 P c] with ω hω hc
  rw [hs, EReal.coe_le_coe_iff] at hω; simpa [hc] using hω

private lemma exists_pos_real_lt_of_pos {a b : EReal} (ha : 0 < a) (hb : 0 < b) :
    ∃ δ : ℝ, 0 < δ ∧ (δ : EReal) < a ∧ (δ : EReal) < b := by
  obtain ⟨x, hx0, hxa⟩ := exists_between ha
  obtain ⟨y, hy0, hyb⟩ := exists_between hb
  lift x to ℝ using ⟨hxa.ne_top, ne_bot_of_le_ne_bot EReal.zero_ne_bot hx0.le⟩
  lift y to ℝ using ⟨hyb.ne_top, ne_bot_of_le_ne_bot EReal.zero_ne_bot hy0.le⟩
  exact ⟨min x y, lt_min (EReal.coe_pos.mp hx0) (EReal.coe_pos.mp hy0),
    (EReal.coe_le_coe_iff.mpr (min_le_left x y)).trans_lt hxa,
    (EReal.coe_le_coe_iff.mpr (min_le_right x y)).trans_lt hyb⟩

/-- Uniform `L²`-ball coercivity of a regular error measure along constant shifts: there exist
`δ > 0` and `r > 0` depending only on `E` such that `δ * |c| < E(X - c)` whenever
`|c| ≥ max 1 (‖X‖ / r)`. -/
theorem IsRegularErrorMeasure.exists_coercivity_bound {E : Lp ℝ 2 P → EReal}
    (hE : IsRegularErrorMeasure P E) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ r : ℝ, 0 < r ∧
      ∀ (X : Lp ℝ 2 P) (c : ℝ), max 1 (‖X‖ / r) ≤ |c| →
        ((δ * |c| : ℝ) : EReal) < E (X - Lp.const 2 P c) := by
  obtain ⟨hE0, hEconv, hEcl, hEpos⟩ := isRegularErrorMeasure_iff.mp hE
  have h1_ne : Lp.const 2 P (1 : ℝ) ≠ 0 := fun h0 ↦ by
    have hn := congr_arg norm h0; rw [norm_const_lp_two 1, abs_one, norm_zero] at hn
    exact one_ne_zero hn
  have hm1_ne : Lp.const 2 P (-1 : ℝ) ≠ 0 := fun h0 ↦ by
    have hn := congr_arg norm h0; rw [norm_const_lp_two (-1), abs_neg, abs_one, norm_zero] at hn
    exact one_ne_zero hn
  obtain ⟨δ, hδ_pos, hδ1, hδm1⟩ :=
    exists_pos_real_lt_of_pos (hEpos _ h1_ne) (hEpos _ hm1_ne)
  have hopen : IsOpen {Z : Lp ℝ 2 P | E Z ≤ (δ : EReal)}ᶜ := (hEcl δ).isOpen_compl
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.isOpen_iff.mp hopen (Lp.const 2 P 1) (not_le.mpr hδ1)
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.isOpen_iff.mp hopen (Lp.const 2 P (-1)) (not_le.mpr hδm1)
  let r : ℝ := min (r₁ / 2) (r₂ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hr₁_pos) (half_pos hr₂_pos)
  refine ⟨δ, hδ_pos, r, hr_pos, fun X c hc ↦ ?_⟩
  have hc1 : 1 ≤ |c| := (le_max_left 1 (‖X‖ / r)).trans hc
  have hc_pos : 0 < |c| := zero_lt_one.trans_le hc1
  let t : ℝ := 1 / |c|
  have ht_pos : 0 < t := div_pos zero_lt_one hc_pos
  have hnorm_tX : ‖t • X‖ ≤ r := by
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le, one_div_mul_eq_div, div_le_iff₀ hc_pos]
    linarith [(div_le_iff₀ hr_pos).mp ((le_max_right 1 _).trans hc)]
  have hEW : (δ : EReal) < E (t • (X - Lp.const 2 P c)) := by
    rw [smul_sub, lp_const_smul]
    by_cases hc_nonneg : 0 ≤ c
    · have hc_pos' : 0 < c := by rwa [abs_of_nonneg hc_nonneg] at hc_pos
      rw [show t * c = 1 by dsimp [t]; rw [abs_of_nonneg hc_nonneg, one_div_mul_cancel hc_pos'.ne']]
      refine not_le.mp (hr₂ ?_)
      rw [Metric.mem_ball, dist_eq_norm, sub_sub, lp_const_add, add_neg_cancel, lp_const_zero,
        sub_zero]
      exact hnorm_tX.trans_lt (by linarith [min_le_right (r₁ / 2) (r₂ / 2)])
    · push Not at hc_nonneg
      rw [show t * c = -1 by dsimp [t]; rw [abs_of_neg hc_nonneg]; field_simp [hc_nonneg.ne]]
      refine not_le.mp (hr₁ ?_)
      rw [Metric.mem_ball, dist_eq_norm, sub_sub, lp_const_add, neg_add_cancel, lp_const_zero,
        sub_zero]
      exact hnorm_tX.trans_lt (by linarith [min_le_left (r₁ / 2) (r₂ / 2)])
  have hlt := hEW.trans_le (by
    simpa [hE0] using hEconv (X - Lp.const 2 P c) 0 ⟨ht_pos.le, div_le_one_of_le₀ hc1 hc_pos.le⟩)
  by_contra! hle
  rcases eq_or_ne (E (X - Lp.const 2 P c)) ⊤ with htop | hntop
  · rw [htop] at hle; exact hle.not_gt (EReal.coe_lt_top _)
  lift E (X - Lp.const 2 P c) to ℝ using ⟨hntop, hE.ne_bot _⟩ with v
  rw [EReal.coe_le_coe_iff] at hle
  rw [← EReal.coe_mul, EReal.coe_lt_coe_iff] at hlt
  dsimp [t] at hlt; rw [one_div_mul_eq_div, lt_div_iff₀ hc_pos] at hlt; linarith

private lemma continuous_sub_const_lp (X : Lp ℝ 2 P) :
    Continuous (fun c : ℝ ↦ X - Lp.const 2 P c) :=
  continuous_const.sub (Lp.constL 2 P ℝ).continuous

/-- Constant-shift invariance of `quadrangleDeviationOfError`. -/
theorem quadrangleDeviationOfError_add_const (E : Lp ℝ 2 P → EReal) (X : Lp ℝ 2 P) (d : ℝ) :
    quadrangleDeviationOfError P E (X + Lp.const 2 P d) = quadrangleDeviationOfError P E X := by
  simp only [quadrangleDeviationOfError_apply]
  refine le_antisymm (le_iInf fun c ↦ ?_) (le_iInf fun c ↦ ?_)
  · exact (iInf_le (fun u : ℝ ↦ E (X + Lp.const 2 P d - Lp.const 2 P u)) (c + d)).trans_eq
      (by rw [← lp_const_add, add_sub_add_right_eq_sub])
  · exact (iInf_le (fun u : ℝ ↦ E (X - Lp.const 2 P u)) (c - d)).trans_eq
      (by rw [← lp_const_sub, sub_sub_eq_add_sub])

/-- Translation equivariance `S(X + d) = S(X) + d` of `quadrangleStatistic`. -/
theorem quadrangleStatistic_add_const (E : Lp ℝ 2 P → EReal) (X : Lp ℝ 2 P) (d : ℝ) :
    quadrangleStatistic P E (X + Lp.const 2 P d) = (· + d) '' quadrangleStatistic P E X := by
  ext c; simp only [mem_quadrangleStatistic_iff, quadrangleDeviationOfError_add_const, mem_image]
  refine ⟨fun hc ↦ ⟨c - d, ?_, sub_add_cancel c d⟩, ?_⟩
  · rwa [← lp_const_sub, sub_sub_eq_add_sub]
  · rintro ⟨c₀, hc₀, rfl⟩; rwa [← lp_const_add, add_sub_add_right_eq_sub]

/-- When `V(Z) = E[Z] + E(Z)`, `quadrangleRiskOfRegret P V X = E[X] + D_E(X)`. -/
theorem quadrangleRiskOfRegret_eq_add_quadrangleDeviationOfError
    {V E : Lp ℝ 2 P → EReal} (hVE : ∀ Z, V Z = (l2Expectation P Z : EReal) + E Z)
    (X : Lp ℝ 2 P) :
    quadrangleRiskOfRegret P V X =
      (l2Expectation P X : EReal) + quadrangleDeviationOfError P E X := by
  simp only [quadrangleRiskOfRegret_apply, quadrangleDeviationOfError_apply, EReal.add_iInf_coe]
  refine iInf_congr fun c ↦ ?_
  rw [hVE, l2Expectation_sub, l2Expectation_const, ← add_assoc, ← EReal.coe_add, add_sub_cancel]

/-- Quadrangle Theorem, Part (e) (statistic coincidence): when `V(Z) = E[Z] + E(Z)`,
`quadrangleRegretStatistic P V X = quadrangleStatistic P E X`. -/
theorem quadrangleRegretStatistic_eq_quadrangleStatistic
    {V E : Lp ℝ 2 P → EReal} (hVE : ∀ Z, V Z = (l2Expectation P Z : EReal) + E Z)
    (X : Lp ℝ 2 P) :
    quadrangleRegretStatistic P V X = quadrangleStatistic P E X := by
  ext c
  rw [mem_quadrangleRegretStatistic_iff, mem_quadrangleStatistic_iff,
    quadrangleRiskOfRegret_eq_add_quadrangleDeviationOfError hVE, hVE,
    l2Expectation_sub, l2Expectation_const, ← add_assoc, ← EReal.coe_add, add_sub_cancel,
    EReal.coe_add_eq_coe_add_iff]

/-- Quadrangle Theorem, Part (e) (nonemptiness): whenever `quadrangleDeviationOfError P E X < ⊤`,
`quadrangleStatistic P E X` is nonempty. -/
theorem IsRegularErrorMeasure.quadrangleStatistic_nonempty {E : Lp ℝ 2 P → EReal}
    (hE : IsRegularErrorMeasure P E) {X : Lp ℝ 2 P}
    (hfin : quadrangleDeviationOfError P E X < ⊤) :
    (quadrangleStatistic P E X).Nonempty := by
  obtain ⟨δ, hδ, r, _, hcoerc⟩ := hE.exists_coercivity_bound
  rw [quadrangleDeviationOfError_apply, iInf_lt_iff] at hfin
  obtain ⟨c₀, hc₀⟩ := hfin
  lift E (X - Lp.const 2 P c₀) to ℝ using ⟨hc₀.ne, hE.ne_bot _⟩ with M hM
  let B : ℝ := max (max 1 (‖X‖ / r)) (max |c₀| ((M + 1) / δ))
  have hc₀_mem : c₀ ∈ Icc (-B) B := abs_le.mp ((le_max_left _ _).trans (le_max_right _ _))
  have hlsc : LowerSemicontinuousOn (fun c : ℝ ↦ E (X - Lp.const 2 P c)) (Icc (-B) B) :=
    (hE.lowerSemicontinuous.comp (continuous_sub_const_lp X)).lowerSemicontinuousOn _
  obtain ⟨c_star, _, hmin⟩ := hlsc.exists_isMinOn ⟨c₀, hc₀_mem⟩ isCompact_Icc
  refine ⟨c_star, ?_⟩
  rw [mem_quadrangleStatistic_iff, quadrangleDeviationOfError_apply]
  refine le_antisymm (le_iInf fun c ↦ ?_) (iInf_le _ c_star)
  by_cases hc : c ∈ Icc (-B) B
  · exact hmin hc
  · have habs : B < |c| := not_le.mp (fun h ↦ hc (abs_le.mp h))
    have hc_max : max 1 (‖X‖ / r) ≤ |c| := (le_max_left _ _).trans habs.le
    have hM_lt : M < δ * |c| := by
      have hdiv : (M + 1) / δ < |c| := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt habs
      rw [div_lt_iff₀ hδ] at hdiv; linarith
    calc
      E (X - Lp.const 2 P c_star) ≤ E (X - Lp.const 2 P c₀) := hmin hc₀_mem
      _ = (M : EReal) := hM.symm
      _ ≤ ((δ * |c| : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr hM_lt.le
      _ ≤ E (X - Lp.const 2 P c) := (hcoerc X c hc_max).le

/-- Quadrangle Theorem, Part (e) (compactness): whenever `quadrangleDeviationOfError P E X < ⊤`,
`quadrangleStatistic P E X` is compact. -/
theorem IsRegularErrorMeasure.isCompact_quadrangleStatistic {E : Lp ℝ 2 P → EReal}
    (hE : IsRegularErrorMeasure P E) {X : Lp ℝ 2 P}
    (hfin : quadrangleDeviationOfError P E X < ⊤) :
    IsCompact (quadrangleStatistic P E X) := by
  obtain ⟨δ, hδ, r, _, hcoerc⟩ := hE.exists_coercivity_bound
  have hd_nonneg : 0 ≤ quadrangleDeviationOfError P E X := by
    rw [quadrangleDeviationOfError_apply]; exact le_iInf fun _ ↦ hE.nonneg _
  lift quadrangleDeviationOfError P E X to ℝ
    using ⟨hfin.ne, ne_bot_of_le_ne_bot EReal.zero_ne_bot hd_nonneg⟩ with m hm
  let B : ℝ := max (max 1 (‖X‖ / r)) (m / δ)
  refine (isCompact_Icc (a := -B) (b := B)).of_isClosed_subset ?_ fun c hc ↦ ?_
  · have heq : quadrangleStatistic P E X = {c : ℝ | E (X - Lp.const 2 P c) ≤ (m : EReal)} := by
      ext c; rw [mem_quadrangleStatistic_iff, ← hm, mem_ofPred_eq]
      refine ⟨le_of_eq, fun h ↦ le_antisymm h ?_⟩
      rw [hm, quadrangleDeviationOfError_apply]
      exact iInf_le (fun d : ℝ ↦ E (X - Lp.const 2 P d)) c
    rw [heq]
    exact (hE.lowerSemicontinuous.comp (continuous_sub_const_lp X)).isClosed_preimage (m : EReal)
  · rw [mem_quadrangleStatistic_iff, ← hm] at hc
    rw [mem_Icc, ← abs_le]; by_contra! hgt
    have hlt := hcoerc X c ((le_max_left _ _).trans hgt.le)
    rw [hc, EReal.coe_lt_coe_iff] at hlt
    have hc2 : m / δ < |c| := (le_max_right _ _).trans_lt hgt
    rw [div_lt_iff₀ hδ] at hc2; linarith

/-- Quadrangle Theorem, Part (e) (convexity): `quadrangleStatistic P E X` is convex whenever
`quadrangleDeviationOfError P E X < ⊤`. -/
theorem IsRegularErrorMeasure.convex_quadrangleStatistic {E : Lp ℝ 2 P → EReal}
    (hE : IsRegularErrorMeasure P E) {X : Lp ℝ 2 P}
    (hfin : quadrangleDeviationOfError P E X < ⊤) :
    Convex ℝ (quadrangleStatistic P E X) := by
  obtain ⟨_, hEconv, _, _⟩ := isRegularErrorMeasure_iff.mp hE
  have hd_nonneg : 0 ≤ quadrangleDeviationOfError P E X := by
    rw [quadrangleDeviationOfError_apply]; exact le_iInf fun _ ↦ hE.nonneg _
  lift quadrangleDeviationOfError P E X to ℝ
    using ⟨hfin.ne, ne_bot_of_le_ne_bot EReal.zero_ne_bot hd_nonneg⟩ with m hm
  intro c₁ hc₁ c₂ hc₂ a b ha hb hab
  rw [mem_quadrangleStatistic_iff, ← hm] at hc₁ hc₂ ⊢
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  refine le_antisymm ?_ (by
    rw [hm, quadrangleDeviationOfError_apply]
    exact iInf_le (fun d : ℝ ↦ E (X - Lp.const 2 P d)) _)
  have hcomb : X - Lp.const 2 P (a • c₁ + (1 - a) • c₂) =
      a • (X - Lp.const 2 P c₁) + (1 - a) • (X - Lp.const 2 P c₂) := by
    simp only [smul_eq_mul, smul_sub, lp_const_smul]
    have hX : a • X + (1 - a) • X = X := by rw [← add_smul, add_sub_cancel, one_smul]
    rw [← lp_const_add, ← add_sub_add_comm, hX]
  rw [hcomb]
  calc
    E (a • (X - Lp.const 2 P c₁) + (1 - a) • (X - Lp.const 2 P c₂))
        ≤ (a : EReal) * E (X - Lp.const 2 P c₁) +
          ((1 - a : ℝ) : EReal) * E (X - Lp.const 2 P c₂) := hEconv _ _ ⟨ha, by linarith⟩
    _ = (m : EReal) := by rw [hc₁, hc₂]; norm_cast; ring

/-- Quadrangle Theorem, Part (e) (interval theorem): whenever `∃ c₀, E(X - c₀) < ⊤`,
`quadrangleStatistic P E X` is a nonempty closed bounded interval `[a, b]`. -/
theorem IsRegularErrorMeasure.exists_Icc_eq_quadrangleStatistic {E : Lp ℝ 2 P → EReal}
    (hE : IsRegularErrorMeasure P E) {X : Lp ℝ 2 P}
    (hfin : ∃ c₀ : ℝ, E (X - Lp.const 2 P c₀) < ⊤) :
    ∃ a b : ℝ, a ≤ b ∧ quadrangleStatistic P E X = Icc a b := by
  have hd_lt : quadrangleDeviationOfError P E X < ⊤ := by
    rw [quadrangleDeviationOfError_apply, iInf_lt_iff]; exact hfin
  have hne := hE.quadrangleStatistic_nonempty hd_lt
  have hcpt := hE.isCompact_quadrangleStatistic hd_lt
  refine ⟨sInf (quadrangleStatistic P E X), sSup (quadrangleStatistic P E X),
    csInf_le_csSup hne hcpt.bddBelow hcpt.bddAbove, Subset.antisymm
      hcpt.isBounded.subset_Icc_sInf_sSup
      ((hE.convex_quadrangleStatistic hd_lt).ordConnected.out
        (hcpt.sInf_mem hne) (hcpt.sSup_mem hne))⟩

/-- Quadrangle Theorem, Part (d): for every regular error measure `E`,
`quadrangleDeviationOfError P E` is a regular deviation measure. -/
theorem IsRegularErrorMeasure.isRegularDeviationMeasure_quadrangleDeviationOfError
    {E : Lp ℝ 2 P → EReal} (hE : IsRegularErrorMeasure P E) :
    IsRegularDeviationMeasure P (quadrangleDeviationOfError P E) := by
  obtain ⟨hE0, hEconv, hEcl, hEpos⟩ := isRegularErrorMeasure_iff.mp hE
  rw [isRegularDeviationMeasure_iff]
  refine ⟨fun c ↦ ?_, fun X Y t ht ↦ ?_, fun m ↦ ?_, fun X hX ↦ ?_⟩
  · rw [quadrangleDeviationOfError_apply]
    exact le_antisymm
      ((iInf_le (fun d : ℝ ↦ E (Lp.const 2 P c - Lp.const 2 P d)) c).trans_eq
        (by rw [sub_self, hE0])) (le_iInf fun _ ↦ hE.nonneg _)
  · rcases ht.1.eq_or_lt with rfl | ht0; · simp
    rcases ht.2.eq_or_lt with rfl | ht1; · simp
    have hDX_nn : 0 ≤ quadrangleDeviationOfError P E X := by
      rw [quadrangleDeviationOfError_apply]; exact le_iInf fun _ ↦ hE.nonneg _
    have hDY_nn : 0 ≤ quadrangleDeviationOfError P E Y := by
      rw [quadrangleDeviationOfError_apply]; exact le_iInf fun _ ↦ hE.nonneg _
    by_cases hX_top : quadrangleDeviationOfError P E X = ⊤
    · rw [hX_top, EReal.coe_mul_top_of_pos ht0,
        EReal.top_add_of_ne_bot (ne_bot_of_le_ne_bot EReal.zero_ne_bot
          (EReal.mul_nonneg (EReal.coe_nonneg.mpr (sub_pos.mpr ht1).le) hDY_nn))]; exact le_top
    by_cases hY_top : quadrangleDeviationOfError P E Y = ⊤
    · rw [hY_top, EReal.coe_mul_top_of_pos (sub_pos.mpr ht1),
        EReal.add_top_of_ne_bot (ne_bot_of_le_ne_bot EReal.zero_ne_bot
          (EReal.mul_nonneg (EReal.coe_nonneg.mpr ht0.le) hDX_nn))]; exact le_top
    obtain ⟨c₁, hc₁⟩ := hE.quadrangleStatistic_nonempty (lt_top_iff_ne_top.mpr hX_top)
    obtain ⟨c₂, hc₂⟩ := hE.quadrangleStatistic_nonempty (lt_top_iff_ne_top.mpr hY_top)
    rw [mem_quadrangleStatistic_iff] at hc₁ hc₂
    rw [← hc₁, ← hc₂, quadrangleDeviationOfError_apply]
    calc
      (⨅ c : ℝ, E (t • X + (1 - t) • Y - Lp.const 2 P c))
          ≤ E (t • X + (1 - t) • Y - Lp.const 2 P (t * c₁ + (1 - t) * c₂)) := iInf_le _ _
      _ = E (t • (X - Lp.const 2 P c₁) + (1 - t) • (Y - Lp.const 2 P c₂)) := by
        rw [smul_sub, smul_sub, lp_const_smul, lp_const_smul, ← lp_const_add, add_sub_add_comm]
      _ ≤ (t : EReal) * E (X - Lp.const 2 P c₁) +
          ((1 - t : ℝ) : EReal) * E (Y - Lp.const 2 P c₂) := hEconv _ _ ht
  · refine IsSeqClosed.isClosed fun u X hu hlim ↦ ?_
    have hex : ∀ n, ∃ c : ℝ, E (u n - Lp.const 2 P c) ≤ (m : EReal) := fun n ↦ by
      obtain ⟨c, hc⟩ := hE.quadrangleStatistic_nonempty ((hu n).trans_lt (EReal.coe_lt_top m))
      exact ⟨c, (mem_quadrangleStatistic_iff.mp hc).le.trans (hu n)⟩
    choose c hc using hex
    obtain ⟨δ, hδ, r, hr, hcoerc⟩ := hE.exists_coercivity_bound
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.norm.eventually (gt_mem_nhds (lt_add_one ‖X‖)))
    have hbdd : ∃ U : ℝ, ∀ n, ‖u n‖ ≤ U := by
      by_cases hN0 : N = 0
      · exact ⟨‖X‖ + 1, fun n ↦ (hN n (by omega)).le⟩
      · refine ⟨max (‖X‖ + 1) ((Finset.range N).sup'
            ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hN0)⟩ (fun k ↦ ‖u k‖)), fun n ↦ ?_⟩
        by_cases hn : n < N
        · exact (Finset.le_sup' (fun k ↦ ‖u k‖) (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
        · exact (hN n (Nat.le_of_not_lt hn)).le.trans (le_max_left _ _)
    obtain ⟨U, hU⟩ := hbdd
    let B : ℝ := max (max 1 (U / r)) ((m + 1) / δ)
    have hc_mem : ∀ n, c n ∈ Icc (-B) B := fun n ↦ by
      rw [mem_Icc, ← abs_le]; by_contra! hgt
      have hUn : ‖u n‖ / r ≤ U / r := div_le_div_of_nonneg_right (hU n) hr.le
      have hc1 : max 1 (‖u n‖ / r) ≤ |c n| :=
        (max_le_max_left 1 hUn).trans ((le_max_left _ _).trans hgt.le)
      have hlt := (hcoerc (u n) (c n) hc1).trans_le (hc n)
      rw [EReal.coe_lt_coe_iff] at hlt
      have hc2 : (m + 1) / δ < |c n| := (le_max_right _ _).trans_lt hgt
      rw [div_lt_iff₀ hδ] at hc2; linarith
    obtain ⟨c_star, _, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hc_mem
    have hdiff_lim : Tendsto (fun k ↦ u (φ k) - Lp.const 2 P (c (φ k))) atTop
        (𝓝 (X - Lp.const 2 P c_star)) :=
      (hlim.comp hφ_mono.tendsto_atTop).sub
        (((Lp.constL 2 P ℝ).continuous.tendsto c_star).comp hφ_lim)
    change quadrangleDeviationOfError P E X ≤ (m : EReal)
    rw [quadrangleDeviationOfError_apply]
    exact (iInf_le (fun d : ℝ ↦ E (X - Lp.const 2 P d)) c_star).trans
      ((hEcl m).mem_of_tendsto hdiff_lim (Eventually.of_forall fun k ↦ hc (φ k)))
  · by_cases htop : quadrangleDeviationOfError P E X = ⊤
    · rw [htop]; exact EReal.zero_lt_top
    obtain ⟨c_star, hc_star⟩ := hE.quadrangleStatistic_nonempty (lt_top_iff_ne_top.mpr htop)
    rw [← mem_quadrangleStatistic_iff.mp hc_star]
    exact hEpos _ (sub_ne_zero.mpr (hX c_star))

private lemma pos_coe_mul_iInf {ι : Sort*} {t : ℝ} (ht : 0 < t) (f : ι → EReal) :
    (t : EReal) * (⨅ i, f i) = ⨅ i, ((t : EReal) * f i) := by
  let iso : EReal ≃o EReal :=
    { toFun := fun x ↦ (t : EReal) * x
      invFun := fun x ↦ ((t⁻¹ : ℝ) : EReal) * x
      left_inv := fun x ↦ by
        dsimp only
        rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ ht.ne', EReal.coe_one, one_mul]
      right_inv := fun x ↦ by
        dsimp only
        rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ ht.ne', EReal.coe_one, one_mul]
      map_rel_iff' := fun {a b} ↦ EReal.coe_mul_le_coe_mul_iff ht a b }
  exact iso.map_iInf f

/-- Quadrangle Theorem, Part (d) (positive homogeneity transfer). -/
theorem IsPosHomogeneousLp.quadrangleDeviationOfError {E : Lp ℝ 2 P → EReal}
    (hpos : IsPosHomogeneousLp E) :
    IsPosHomogeneousLp (quadrangleDeviationOfError P E) := by
  rw [isPosHomogeneousLp_iff] at hpos ⊢
  intro t ht X
  simp only [quadrangleDeviationOfError_apply, pos_coe_mul_iInf ht]
  refine le_antisymm (le_iInf fun c ↦ ?_) (le_iInf fun c ↦ ?_)
  · exact (iInf_le (fun u : ℝ ↦ E (t • X - Lp.const 2 P u)) (t * c)).trans_eq
      (by rw [← lp_const_smul, ← smul_sub, hpos ht])
  · refine (iInf_le (fun u : ℝ ↦ (t : EReal) * E (X - Lp.const 2 P u)) (t⁻¹ * c)).trans_eq ?_
    rw [← hpos ht, smul_sub, lp_const_smul, mul_inv_cancel_left₀ ht.ne']

/-- Quadrangle Theorem, Part (d) (monotonicity bound transfer). -/
theorem IsRegularErrorMeasure.quadrangleDeviationOfError_le_essSup_sub {E : Lp ℝ 2 P → EReal}
    (hE : IsRegularErrorMeasure P E)
    (hbound : ∀ Z : Lp ℝ 2 P, Z ≤ 0 → E Z ≤ ((|l2Expectation P Z| : ℝ) : EReal)) (X : Lp ℝ 2 P) :
    quadrangleDeviationOfError P E X ≤
      essSup (fun ω ↦ ((X : Ω → ℝ) ω : EReal)) P - (l2Expectation P X : EReal) := by
  have _ := (isRegularErrorMeasure_iff.mp hE).1
  generalize hs : essSup (fun ω ↦ ((X : Ω → ℝ) ω : EReal)) P = s
  induction s using EReal.rec with
  | bot => exact absurd hs (essSup_coe_ne_bot X)
  | top => rw [sub_eq_add_neg (⊤ : EReal), ← EReal.coe_neg, EReal.top_add_coe]; exact le_top
  | coe c =>
    have hZ : X - Lp.const 2 P c ≤ 0 := sub_nonpos.mpr (le_essSup_const_of_eq_coe hs)
    calc
      quadrangleDeviationOfError P E X ≤ E (X - Lp.const 2 P c) := by
        rw [quadrangleDeviationOfError_apply]; exact iInf_le _ c
      _ ≤ ((|l2Expectation P (X - Lp.const 2 P c)| : ℝ) : EReal) := hbound _ hZ
      _ = (c : EReal) - (l2Expectation P X : EReal) := by
        rw [abs_of_nonpos (l2Expectation_nonpos_of_nonpos P hZ), l2Expectation_sub,
          l2Expectation_const, neg_sub, EReal.coe_sub]

/-- Quadrangle Theorem, Part (c): for every regular regret measure `V`,
`quadrangleRiskOfRegret P V` is a regular risk measure. -/
theorem IsRegularRegretMeasure.isRegularRiskMeasure_quadrangleRiskOfRegret
    {V : Lp ℝ 2 P → EReal} (hV : IsRegularRegretMeasure P V) :
    IsRegularRiskMeasure P (quadrangleRiskOfRegret P V) := by
  let E : Lp ℝ 2 P → EReal := fun Z ↦ V Z - (l2Expectation P Z : EReal)
  have hE : IsRegularErrorMeasure P E := (isRegularErrorMeasure_sub_l2Expectation_iff P).mpr hV
  have hVE : ∀ Z, V Z = (l2Expectation P Z : EReal) + E Z := fun Z ↦ by
    dsimp [E]; rw [add_comm, EReal.sub_add_cancel]
  rw [funext (quadrangleRiskOfRegret_eq_add_quadrangleDeviationOfError hVE)]
  exact (isRegularRiskMeasure_add_l2Expectation_iff P).mpr
    hE.isRegularDeviationMeasure_quadrangleDeviationOfError

/-- Quadrangle Theorem, Part (c) (positive homogeneity transfer). -/
theorem IsPosHomogeneousLp.quadrangleRiskOfRegret {V : Lp ℝ 2 P → EReal}
    (hpos : IsPosHomogeneousLp V) :
    IsPosHomogeneousLp (quadrangleRiskOfRegret P V) := by
  rw [isPosHomogeneousLp_iff] at hpos ⊢
  intro t ht X
  have ht0 : (0 : EReal) ≤ (t : EReal) := EReal.coe_nonneg.mpr ht.le
  simp only [quadrangleRiskOfRegret_apply, pos_coe_mul_iInf ht]
  refine le_antisymm (le_iInf fun c ↦ ?_) (le_iInf fun c ↦ ?_)
  · refine (iInf_le (fun u : ℝ ↦ (u : EReal) + V (t • X - Lp.const 2 P u)) (t * c)).trans_eq ?_
    rw [← lp_const_smul, ← smul_sub, hpos ht, EReal.coe_mul,
      EReal.left_distrib_of_nonneg_of_ne_top ht0 (EReal.coe_ne_top _)]
  · refine (iInf_le (fun u : ℝ ↦ (t : EReal) * ((u : EReal) + V (X - Lp.const 2 P u)))
        (t⁻¹ * c)).trans_eq ?_
    rw [EReal.left_distrib_of_nonneg_of_ne_top ht0 (EReal.coe_ne_top _), ← EReal.coe_mul,
      ← hpos ht, smul_sub, lp_const_smul, mul_inv_cancel_left₀ ht.ne']

/-- Quadrangle Theorem, Part (c) (monotonicity transfer). -/
theorem IsRegularRegretMeasure.monotone_quadrangleRiskOfRegret {V : Lp ℝ 2 P → EReal}
    (hV : IsRegularRegretMeasure P V) (hmono : Monotone V) :
    Monotone (quadrangleRiskOfRegret P V) := by
  let E : Lp ℝ 2 P → EReal := fun Z ↦ V Z - (l2Expectation P Z : EReal)
  have hE : IsRegularErrorMeasure P E := (isRegularErrorMeasure_sub_l2Expectation_iff P).mpr hV
  have hVE : ∀ Z, V Z = (l2Expectation P Z : EReal) + E Z := fun Z ↦ by
    dsimp [E]; rw [add_comm, EReal.sub_add_cancel]
  rw [hV.isRegularRiskMeasure_quadrangleRiskOfRegret.monotone_iff_deviation_le_essSup_sub]
  intro X
  rw [quadrangleRiskOfRegret_eq_add_quadrangleDeviationOfError hVE X, EReal.add_sub_cancel_left]
  exact hE.quadrangleDeviationOfError_le_essSup_sub
    (hV.monotone_iff_error_le_abs_l2Expectation.mp hmono) X

/-- Full Quadrangle Generation Theorem: every regular error measure `E` generates a complete
regular risk quadrangle `(R, D, V, E, S)`. -/
theorem IsRegularErrorMeasure.isRegularRiskQuadrangle {E : Lp ℝ 2 P → EReal}
    (hE : IsRegularErrorMeasure P E) :
    let V : Lp ℝ 2 P → EReal := fun X ↦ (l2Expectation P X : EReal) + E X
    let D : Lp ℝ 2 P → EReal := quadrangleDeviationOfError P E
    let R : Lp ℝ 2 P → EReal := quadrangleRiskOfRegret P V
    let S : Lp ℝ 2 P → Set ℝ := quadrangleStatistic P E
    IsRegularRiskQuadrangle P R D V E S := by
  intro V D R S
  have hV : IsRegularRegretMeasure P V := (isRegularRegretMeasure_add_l2Expectation_iff P).mpr hE
  have hD : IsRegularDeviationMeasure P D := hE.isRegularDeviationMeasure_quadrangleDeviationOfError
  have hR : IsRegularRiskMeasure P R := hV.isRegularRiskMeasure_quadrangleRiskOfRegret
  have hRD : ∀ X, R X = (l2Expectation P X : EReal) + D X :=
    quadrangleRiskOfRegret_eq_add_quadrangleDeviationOfError (fun _ ↦ rfl)
  rw [isRegularRiskQuadrangle_iff]
  refine ⟨hR, hD, hV, hE, fun _ ↦ rfl, fun X ↦ ?_, fun _ ↦ rfl, hRD,
    fun X ↦ EReal.add_sub_cancel_left.symm, fun _ ↦ rfl,
    fun X ↦ ⟨rfl, (quadrangleRegretStatistic_eq_quadrangleStatistic (fun _ ↦ rfl) X).symm⟩⟩
  rw [hRD, l2Expectation_sub, l2Expectation_const, sub_self, EReal.coe_zero, zero_add,
    sub_eq_add_neg, ← (Lp.const 2 P).map_neg]
  exact (quadrangleDeviationOfError_add_const E X (-l2Expectation P X)).symm

end CoercivityAndProjections

section Regression
variable {Ω α : Type*} [MeasurableSpace Ω]

/-- `L²(P)` regression residual `Y - f(X)` (defaulting to `Y` when `f ∘ X ∉ L²(P)`). -/
noncomputable def regressionResidualLp (P : Measure Ω) (X : Ω → α) (Y : Lp ℝ 2 P)
    (f : α → ℝ) : Lp ℝ 2 P :=
  @dite _ (MemLp (fun ω ↦ f (X ω)) 2 P) (Classical.propDecidable _)
    (fun h ↦ Y - h.toLp (fun ω ↦ f (X ω))) (fun _ ↦ Y)

theorem regressionResidualLp_def (P : Measure Ω) (X : Ω → α) (Y : Lp ℝ 2 P) (f : α → ℝ) :
    regressionResidualLp P X Y f =
      @dite _ (MemLp (fun ω ↦ f (X ω)) 2 P) (Classical.propDecidable _)
        (fun h ↦ Y - h.toLp (fun ω ↦ f (X ω))) (fun _ ↦ Y) := by rfl

@[simp, grind =]
theorem regressionResidualLp_of_memLp {P : Measure Ω} {X : Ω → α} {Y : Lp ℝ 2 P} {f : α → ℝ}
    (hf : MemLp (fun ω ↦ f (X ω)) 2 P) :
    regressionResidualLp P X Y f = Y - hf.toLp (fun ω ↦ f (X ω)) := by
  rw [regressionResidualLp_def]; exact dite_eq_left hf

@[simp, grind =]
theorem regressionResidualLp_of_not_memLp {P : Measure Ω} {X : Ω → α} {Y : Lp ℝ 2 P} {f : α → ℝ}
    (hf : ¬ MemLp (fun ω ↦ f (X ω)) 2 P) :
    regressionResidualLp P X Y f = Y := by
  rw [regressionResidualLp_def]; exact dite_eq_right hf

/-- Adding a constant `c` to a predictor shifts its `L²` residual by `-Lp.const 2 P c`. -/
theorem regressionResidualLp_add_const {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Lp ℝ 2 P} {f : α → ℝ} (hf : MemLp (fun ω ↦ f (X ω)) 2 P) (c : ℝ) :
    regressionResidualLp P X Y (fun x ↦ f x + c) =
      regressionResidualLp P X Y f - Lp.const 2 P c := by
  have hfc : MemLp (fun ω ↦ f (X ω) + c) 2 P := hf.add (memLp_const c)
  rw [regressionResidualLp_of_memLp hfc, regressionResidualLp_of_memLp hf]
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub Y (hfc.toLp _), hfc.coeFn_toLp,
    Lp.coeFn_sub (Y - hf.toLp _) (Lp.const 2 P c),
    Lp.coeFn_sub Y (hf.toLp _), hf.coeFn_toLp, Lp.coeFn_const 2 P c] with ω h1 h2 h3 h4 h5 h6
  simp only [Pi.sub_apply, h1, h2, h3, h4, h5, h6, Function.const_apply]; ring

/-- Error-Shaping Decomposition Theorem: over a shift-invariant predictor class `F` with a
finite-error member, `f_star ∈ F` minimizes `f ↦ E(Y - f(X))` (with finite error) iff
`0 ∈ S(Y - f_star(X))` and `f_star` minimizes `f ↦ D(Y - f(X))` over `{f ∈ F | 0 ∈ S(Y - f(X))}`
(and equivalently over all of `F`). -/
theorem error_shaping_decomposition {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Lp ℝ 2 P → EReal} (hE : IsRegularErrorMeasure P E)
    {X : Ω → α} {Y : Lp ℝ 2 P} {F : Set (α → ℝ)}
    (hF_lp : ∀ f ∈ F, MemLp (fun ω ↦ f (X ω)) 2 P)
    (hF_shift : ∀ f ∈ F, ∀ c : ℝ, (fun x ↦ f x + c) ∈ F)
    (hfin : ∃ f₀ ∈ F, E (regressionResidualLp P X Y f₀) < ⊤)
    {f_star : α → ℝ} (hf_star : f_star ∈ F) :
    let Z := regressionResidualLp P X Y
    ((IsMinOn (fun f ↦ E (Z f)) F f_star ∧ E (Z f_star) < ⊤) ↔
      0 ∈ quadrangleStatistic P E (Z f_star) ∧
        IsMinOn (fun f ↦ quadrangleDeviationOfError P E (Z f))
          {f ∈ F | 0 ∈ quadrangleStatistic P E (Z f)} f_star) ∧
    ((IsMinOn (fun f ↦ E (Z f)) F f_star ∧ E (Z f_star) < ⊤) ↔
      0 ∈ quadrangleStatistic P E (Z f_star) ∧
        IsMinOn (fun f ↦ quadrangleDeviationOfError P E (Z f)) F f_star) := by
  intro Z
  have h0_iff : ∀ g : α → ℝ, 0 ∈ quadrangleStatistic P E (Z g) ↔
      E (Z g) = quadrangleDeviationOfError P E (Z g) := fun g ↦ by
    rw [mem_quadrangleStatistic_iff, lp_const_zero (P := P), sub_zero]
  have hD_le_E : ∀ g : α → ℝ, quadrangleDeviationOfError P E (Z g) ≤ E (Z g) := fun g ↦ by
    rw [quadrangleDeviationOfError_apply]
    exact (iInf_le (fun c : ℝ ↦ E (Z g - Lp.const 2 P c)) 0).trans_eq
      (by rw [lp_const_zero (P := P), sub_zero])
  have h1 : IsMinOn (fun f ↦ E (Z f)) F f_star ∧ E (Z f_star) < ⊤ →
      0 ∈ quadrangleStatistic P E (Z f_star) ∧
        IsMinOn (fun f ↦ quadrangleDeviationOfError P E (Z f)) F f_star := by
    rintro ⟨hmin, _⟩
    have hstat : E (Z f_star) = quadrangleDeviationOfError P E (Z f_star) :=
      le_antisymm (by
        rw [quadrangleDeviationOfError_apply]
        refine le_iInf fun c ↦ ?_
        rw [← regressionResidualLp_add_const (Y := Y) (hF_lp f_star hf_star) c]
        exact hmin (hF_shift f_star hf_star c)) (hD_le_E f_star)
    refine ⟨(h0_iff f_star).mpr hstat, fun f hf ↦ ?_⟩
    dsimp; rw [← hstat, quadrangleDeviationOfError_apply]; refine le_iInf fun c ↦ ?_
    rw [← regressionResidualLp_add_const (Y := Y) (hF_lp f hf) c]
    exact hmin (hF_shift f hf c)
  have h2 : 0 ∈ quadrangleStatistic P E (Z f_star) ∧
        IsMinOn (fun f ↦ quadrangleDeviationOfError P E (Z f)) F f_star →
      0 ∈ quadrangleStatistic P E (Z f_star) ∧
        IsMinOn (fun f ↦ quadrangleDeviationOfError P E (Z f))
          {f ∈ F | 0 ∈ quadrangleStatistic P E (Z f)} f_star :=
    fun ⟨h0, hmin⟩ ↦ ⟨h0, fun _ hf ↦ hmin hf.1⟩
  have h3 : 0 ∈ quadrangleStatistic P E (Z f_star) ∧
        IsMinOn (fun f ↦ quadrangleDeviationOfError P E (Z f))
          {f ∈ F | 0 ∈ quadrangleStatistic P E (Z f)} f_star →
      IsMinOn (fun f ↦ E (Z f)) F f_star ∧ E (Z f_star) < ⊤ := by
    rintro ⟨h0_star, hmin_sub⟩
    have hle_fin : ∀ f ∈ F, E (Z f) < ⊤ → E (Z f_star) ≤ E (Z f) := by
      intro f hf hf_lt
      obtain ⟨c, hc⟩ := hE.quadrangleStatistic_nonempty ((hD_le_E f).trans_lt hf_lt)
      rw [mem_quadrangleStatistic_iff] at hc
      let g : α → ℝ := fun x ↦ f x + c
      have hZg : Z g = Z f - Lp.const 2 P c :=
        regressionResidualLp_add_const (Y := Y) (hF_lp f hf) c
      have hDg : quadrangleDeviationOfError P E (Z g) = quadrangleDeviationOfError P E (Z f) := by
        rw [hZg, sub_eq_add_neg, ← (Lp.const 2 P).map_neg, quadrangleDeviationOfError_add_const]
      calc
        E (Z f_star) = quadrangleDeviationOfError P E (Z f_star) := (h0_iff f_star).mp h0_star
        _ ≤ quadrangleDeviationOfError P E (Z g) :=
          hmin_sub ⟨hF_shift f hf c, by rw [h0_iff, hDg, hZg, hc]⟩
        _ = quadrangleDeviationOfError P E (Z f) := hDg
        _ ≤ E (Z f) := hD_le_E f
    refine ⟨fun f hf ↦ ?_, ?_⟩
    · dsimp
      by_cases htop : E (Z f) = ⊤
      · rw [htop]; exact le_top
      · exact hle_fin f hf (lt_top_iff_ne_top.mpr htop)
    · obtain ⟨f₀, hf₀, hf₀_lt⟩ := hfin; exact (hle_fin f₀ hf₀ hf₀_lt).trans_lt hf₀_lt
  exact ⟨⟨fun h ↦ h2 (h1 h), h3⟩, ⟨h1, fun h ↦ h3 (h2 h)⟩⟩

/-- Conditional-Distribution Optimality Theorem for Expectation-Type Regression: fiberwise
minimality of `f` under `condDistrib Y X P` implies global optimality over all measurable
predictors with integrable loss, and `P`-a.s. minimality of the extended-real conditional risk. -/
theorem expectation_regression_optimal_of_ae_condDistrib [MeasurableSpace α]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {ℓ : ℝ → ℝ} (hℓ_nonneg : ∀ z, 0 ≤ ℓ z) (hℓ_meas : Measurable ℓ)
    {f : α → ℝ} (hf_meas : Measurable f)
    (hf_int : Integrable (fun ω ↦ ℓ (Y ω - f (X ω))) P)
    (hopt : ∀ᵐ x ∂(P.map X), ∀ c : ℝ,
      Integrable (fun y ↦ ℓ (y - c)) (condDistrib Y X P x) →
        ∫ y, ℓ (y - f x) ∂(condDistrib Y X P x) ≤ ∫ y, ℓ (y - c) ∂(condDistrib Y X P x)) :
    (∀ g : α → ℝ, Measurable g → Integrable (fun ω ↦ ℓ (Y ω - g (X ω))) P →
      ∫ ω, ℓ (Y ω - f (X ω)) ∂P ≤ ∫ ω, ℓ (Y ω - g (X ω)) ∂P) ∧
    (∀ᵐ ω ∂P, Integrable (fun y ↦ ℓ (y - f (X ω))) (condDistrib Y X P (X ω)) ∧
      (∀ c : ℝ, Integrable (fun y ↦ ℓ (y - c)) (condDistrib Y X P (X ω)) →
        ∫ y, ℓ (y - f (X ω)) ∂(condDistrib Y X P (X ω)) ≤
          ∫ y, ℓ (y - c) ∂(condDistrib Y X P (X ω))) ∧
      IsMinOn (fun c : ℝ ↦ ∫⁻ y, ENNReal.ofReal (ℓ (y - c)) ∂(condDistrib Y X P (X ω)))
        univ (f (X ω))) := by
  have hdisint : ∀ (h : α → ℝ), Measurable h → Integrable (fun ω ↦ ℓ (Y ω - h (X ω))) P →
      (∀ᵐ x ∂(P.map X), Integrable (fun y ↦ ℓ (y - h x)) (condDistrib Y X P x)) ∧
        Integrable (fun x ↦ ∫ y, ℓ (y - h x) ∂(condDistrib Y X P x)) (P.map X) ∧
        ∫ ω, ℓ (Y ω - h (X ω)) ∂P =
          ∫ x, (∫ y, ℓ (y - h x) ∂(condDistrib Y X P x)) ∂(P.map X) := by
    intro h hh_meas hh_int
    let φ : α × ℝ → ℝ := fun z ↦ ℓ (z.2 - h z.1)
    have hφ_meas : Measurable φ := hℓ_meas.comp (measurable_snd.sub (hh_meas.comp measurable_fst))
    have hφ_int_map : Integrable φ (P.map fun ω ↦ (X ω, Y ω)) :=
      (integrable_map_measure hφ_meas.aestronglyMeasurable (hX.prodMk hY)).mpr hh_int
    have hφ_int_cp : Integrable φ ((P.map X) ⊗ₘ condDistrib Y X P) := by
      rwa [compProd_map_condDistrib hX hY]
    refine ⟨hφ_int_map.condDistrib_ae_map hX hY, hφ_int_map.integral_condDistrib_map hX hY, ?_⟩
    rw [← Measure.integral_compProd hφ_int_cp, compProd_map_condDistrib hX hY,
      integral_map (hX.prodMk hY) hφ_meas.aestronglyMeasurable]
  obtain ⟨hf_ae, hf_cond_int, hf_eq⟩ := hdisint f hf_meas hf_int
  have hmap : ∀ᵐ x ∂(P.map X),
      Integrable (fun y ↦ ℓ (y - f x)) (condDistrib Y X P x) ∧
        (∀ c : ℝ, Integrable (fun y ↦ ℓ (y - c)) (condDistrib Y X P x) →
          ∫ y, ℓ (y - f x) ∂(condDistrib Y X P x) ≤ ∫ y, ℓ (y - c) ∂(condDistrib Y X P x)) ∧
        IsMinOn (fun c : ℝ ↦ ∫⁻ y, ENNReal.ofReal (ℓ (y - c)) ∂(condDistrib Y X P x))
          univ (f x) := by
    filter_upwards [hf_ae, hopt] with x hfx hx
    refine ⟨hfx, hx, fun c _ ↦ ?_⟩; dsimp
    by_cases hc : Integrable (fun y ↦ ℓ (y - c)) (condDistrib Y X P x)
    · rw [← ofReal_integral_eq_lintegral_ofReal hfx (Eventually.of_forall fun _ ↦ hℓ_nonneg _),
        ← ofReal_integral_eq_lintegral_ofReal hc (Eventually.of_forall fun _ ↦ hℓ_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hx c hc)
    · have htop : ∫⁻ y, ENNReal.ofReal (ℓ (y - c)) ∂(condDistrib Y X P x) = ⊤ := by
        by_contra hne_top
        exact hc ⟨(hℓ_meas.comp (measurable_id.sub measurable_const)).aestronglyMeasurable, by
          rw [HasFiniteIntegral]
          convert lt_top_iff_ne_top.mpr hne_top using 1
          exact lintegral_congr fun y ↦ Real.eNorm_eq_ofReal (hℓ_nonneg _)⟩
      rw [htop]; exact le_top
  refine ⟨fun g hg_meas hg_int ↦ ?_, ae_of_ae_map hX hmap⟩
  obtain ⟨hg_ae, hg_cond_int, hg_eq⟩ := hdisint g hg_meas hg_int
  rw [hf_eq, hg_eq]; refine integral_mono_ae hf_cond_int hg_cond_int ?_
  filter_upwards [hopt, hg_ae] with x hx hxg using hx (g x) hxg

end Regression

section MeanQuadrangleWitness
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)

/-- Mean-based (`L²`) error functional `E(X) = ‖X‖² = ∫ ω, (X ω)² ∂P` on `Lp ℝ 2 P`. -/
noncomputable def l2MeanQuadrangleError (X : Lp ℝ 2 P) : EReal := ((‖X‖ ^ 2 : ℝ) : EReal)

theorem l2MeanQuadrangleError_def :
    l2MeanQuadrangleError P = fun X : Lp ℝ 2 P ↦ ((‖X‖ ^ 2 : ℝ) : EReal) := by rfl

@[simp, grind =]
theorem l2MeanQuadrangleError_apply (X : Lp ℝ 2 P) :
    l2MeanQuadrangleError P X = ((‖X‖ ^ 2 : ℝ) : EReal) := by rfl

/-- On `Lp ℝ 2 P`, `l2MeanQuadrangleError P X` equals the second moment `∫ ω, (X ω)² ∂P`. -/
theorem l2MeanQuadrangleError_eq_integral_sq (X : Lp ℝ 2 P) :
    l2MeanQuadrangleError P X = ((∫ ω, (X ω) ^ 2 ∂P : ℝ) : EReal) := by
  rw [l2MeanQuadrangleError_apply, ← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun ω ↦ by simp [sq])

/-- `l2MeanQuadrangleError P` is a regular error measure on every finite-measure space. -/
theorem isRegularErrorMeasure_l2MeanQuadrangleError :
    IsRegularErrorMeasure P (l2MeanQuadrangleError P) := by
  rw [isRegularErrorMeasure_iff]
  refine ⟨by simp, fun X Y t ht ↦ ?_,
    fun _ ↦ isClosed_le (EReal.continuous_coe_iff.mpr (continuous_norm.pow 2)) continuous_const,
    fun X hX ↦ EReal.coe_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hX))⟩
  simp only [l2MeanQuadrangleError_apply]; norm_cast
  have htri : ‖t • X + (1 - t) • Y‖ ≤ t * ‖X‖ + (1 - t) * ‖Y‖ :=
    (norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.1,
        Real.norm_of_nonneg (sub_nonneg.mpr ht.2)])
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hgap : 0 ≤ t * (1 - t) * (‖X‖ - ‖Y‖) ^ 2 :=
    mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg _)
  nlinarith

variable [IsProbabilityMeasure P]

private lemma norm_sq_sub_const_eq_var_add_sq (X : Lp ℝ 2 P) (c : ℝ) :
    ‖X - Lp.const 2 P c‖ ^ 2 =
      ‖X - Lp.const 2 P (l2Expectation P X)‖ ^ 2 + (l2Expectation P X - c) ^ 2 := by
  let μ := l2Expectation P X
  have hsplit : X - Lp.const 2 P c = (X - Lp.const 2 P μ) + Lp.const 2 P (μ - c) := by
    rw [← lp_const_sub]; abel
  have horth : ⟪X - Lp.const 2 P μ, Lp.const 2 P (μ - c)⟫ = 0 := by
    rw [show Lp.const 2 P (μ - c) = (μ - c) • Lp.const 2 P (1 : ℝ) by rw [lp_const_smul, mul_one],
      real_inner_comm, inner_smul_left, ← l2Expectation_eq_inner_const_one, l2Expectation_sub,
      l2Expectation_const]
    simp [μ]
  rw [hsplit, @norm_add_sq_real (Lp ℝ 2 P), horth, mul_zero, add_zero, norm_const_lp_two (P := P),
    sq_abs]

/-- Deviation generated from `l2MeanQuadrangleError P` equals the variance `‖X - E[X]‖²`. -/
theorem quadrangleDeviationOfError_l2MeanQuadrangleError (X : Lp ℝ 2 P) :
    quadrangleDeviationOfError P (l2MeanQuadrangleError P) X =
      ((‖X - Lp.const 2 P (l2Expectation P X)‖ ^ 2 : ℝ) : EReal) := by
  rw [quadrangleDeviationOfError_apply]
  refine le_antisymm
    (iInf_le (fun d : ℝ ↦ l2MeanQuadrangleError P (X - Lp.const 2 P d)) (l2Expectation P X))
    (le_iInf fun c ↦ ?_)
  rw [l2MeanQuadrangleError_apply, norm_sq_sub_const_eq_var_add_sq P X c, EReal.coe_le_coe_iff]
  nlinarith [sq_nonneg (l2Expectation P X - c)]

/-- Statistic of `l2MeanQuadrangleError P` is the singleton expectation `{E[X]}`. -/
theorem quadrangleStatistic_l2MeanQuadrangleError (X : Lp ℝ 2 P) :
    quadrangleStatistic P (l2MeanQuadrangleError P) X = {l2Expectation P X} := by
  ext c
  rw [mem_quadrangleStatistic_iff, quadrangleDeviationOfError_l2MeanQuadrangleError,
    l2MeanQuadrangleError_apply, norm_sq_sub_const_eq_var_add_sq P X c, EReal.coe_eq_coe_iff,
    mem_singleton_iff]
  exact ⟨fun h ↦ by linarith [sq_eq_zero_iff.mp (by linarith : (l2Expectation P X - c) ^ 2 = 0)],
    fun h ↦ by rw [h]; ring⟩

/-- The mean-based (`L²` variance) tuple forms a complete `IsRegularRiskQuadrangle` on every
probability space `(Ω, P)` with unique statistic `S(X) = {E[X]}`. -/
theorem isRegularRiskQuadrangle_l2MeanQuadrangle :
    IsRegularRiskQuadrangle P
      (fun X ↦ ((l2Expectation P X + ‖X - Lp.const 2 P (l2Expectation P X)‖ ^ 2 : ℝ) : EReal))
      (fun X ↦ ((‖X - Lp.const 2 P (l2Expectation P X)‖ ^ 2 : ℝ) : EReal))
      (fun X ↦ ((l2Expectation P X + ‖X‖ ^ 2 : ℝ) : EReal))
      (l2MeanQuadrangleError P)
      (fun X ↦ {l2Expectation P X}) := by
  have hgen := (isRegularErrorMeasure_l2MeanQuadrangleError P).isRegularRiskQuadrangle
  have hV_eq : (fun X ↦ (l2Expectation P X : EReal) + l2MeanQuadrangleError P X) =
      fun X ↦ ((l2Expectation P X + ‖X‖ ^ 2 : ℝ) : EReal) := by
    ext X; simp [l2MeanQuadrangleError_apply, EReal.coe_add]
  have hD_eq : quadrangleDeviationOfError P (l2MeanQuadrangleError P) =
      fun X ↦ ((‖X - Lp.const 2 P (l2Expectation P X)‖ ^ 2 : ℝ) : EReal) :=
    funext (quadrangleDeviationOfError_l2MeanQuadrangleError P)
  have hR_eq : quadrangleRiskOfRegret P
        (fun X ↦ ((l2Expectation P X + ‖X‖ ^ 2 : ℝ) : EReal)) =
      fun X ↦ ((l2Expectation P X + ‖X - Lp.const 2 P (l2Expectation P X)‖ ^ 2 : ℝ) : EReal) := by
    ext X
    rw [← hV_eq, quadrangleRiskOfRegret_eq_add_quadrangleDeviationOfError (fun _ ↦ rfl), hD_eq,
      EReal.coe_add]
  dsimp only at hgen
  rwa [hV_eq, hD_eq, hR_eq, funext (quadrangleStatistic_l2MeanQuadrangleError P)] at hgen

/-- Non-degenerate intended-domain witness on `Bool` under the uniform coin-flip measure:
there exist a probability measure `P` on `Bool`, a complete regular risk quadrangle
`(R, D, V, E, S)`, and a non-constant `X : Lp ℝ 2 P` with `D X = 1`, `E[X] < R X`, and
`S X = {1}`. -/
theorem exists_nontrivial_regularRiskQuadrangle_bool :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P)
      (R D V E : Lp ℝ 2 P → EReal) (S : Lp ℝ 2 P → Set ℝ) (X : Lp ℝ 2 P),
      IsRegularRiskQuadrangle P R D V E S ∧
      (∀ c : ℝ, X ≠ Lp.const 2 P c) ∧ D X = 1 ∧ (l2Expectation P X : EReal) < R X ∧ S X = {1} := by
  let P : Measure Bool := uniformOn (univ : Set Bool)
  let hP : IsProbabilityMeasure P := isProbabilityMeasure_uniformOn finite_univ univ_nonempty
  let X : Lp ℝ 2 P :=
    indicatorConstLp 2 (MeasurableSet.singleton true) (measure_ne_top P _) (2 : ℝ)
  have hPreal_true : P.real {true} = 1 / 2 := by
    rw [measureReal_def]; change (uniformOn (univ : Set Bool) {true}).toReal = 1 / 2
    rw [uniformOn_univ, Measure.count_singleton]; norm_num
  have hexpX : l2Expectation P X = 1 := by
    rw [l2Expectation_apply, integral_congr_ae (indicatorConstLp_coeFn (p := 2)
      (hs := MeasurableSet.singleton true) (hμs := measure_ne_top P _) (c := (2 : ℝ))),
      integral_indicator_const _ (MeasurableSet.singleton true), hPreal_true]; norm_num
  have hvarX : ‖X - Lp.const 2 P 1‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hae : ∀ᵐ b ∂P, ⟪((X - Lp.const 2 P 1 : Lp ℝ 2 P) : Bool → ℝ) b,
        ((X - Lp.const 2 P 1 : Lp ℝ 2 P) : Bool → ℝ) b⟫ = (1 : ℝ) := by
      filter_upwards [Lp.coeFn_sub X (Lp.const 2 P 1),
        indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.singleton true)
          (hμs := measure_ne_top P _) (c := (2 : ℝ)),
        Lp.coeFn_const 2 P (1 : ℝ)] with b hsub hind hconst
      rw [hsub, Pi.sub_apply, hind, hconst]; cases b <;> norm_num [Function.const]
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  refine ⟨P, hP,
    fun Z ↦ ((l2Expectation P Z + ‖Z - Lp.const 2 P (l2Expectation P Z)‖ ^ 2 : ℝ) : EReal),
    fun Z ↦ ((‖Z - Lp.const 2 P (l2Expectation P Z)‖ ^ 2 : ℝ) : EReal),
    fun Z ↦ ((l2Expectation P Z + ‖Z‖ ^ 2 : ℝ) : EReal),
    l2MeanQuadrangleError P, fun Z ↦ {l2Expectation P Z}, X,
    isRegularRiskQuadrangle_l2MeanQuadrangle P, ?_, ?_, ?_, ?_⟩
  · intro c hc
    have h0 : ‖X - Lp.const 2 P c‖ ^ 2 = 0 := by rw [hc, sub_self, norm_zero, sq, mul_zero]
    rw [norm_sq_sub_const_eq_var_add_sq P X c, hexpX, hvarX] at h0
    nlinarith [sq_nonneg (1 - c)]
  · dsimp only; rw [hexpX, hvarX]; norm_cast
  · dsimp only; rw [hexpX, hvarX]; norm_cast
  · dsimp only; rw [hexpX]

end MeanQuadrangleWitness

end ProbabilityTheory

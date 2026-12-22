module

public import PaperLib.Analysis.IntegralEquation.StieltjesConvolution

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym

/-!
# Bielecki Weighted Norms and Finite-Horizon Signed-Measure Volterra Resolvents

Uniform and Bielecki exponentially weighted norms on `[0, T]`, completeness of càdlàg paths under
uniform convergence, Laplace total-variation decay, the Bielecki–Picard fixed-point theorem on
càdlàg paths, and the finite-horizon signed-measure Volterra resolvent via exponentially weighted
Neumann series, including positivity for nonpositive kernels and absolutely continuous $L^1$
density renewal specializations.

## Main declarations

- **Weighted Bielecki norm & Laplace variation**: `MeasureTheory.supNormIcc`,
  `MeasureTheory.bieleckiNorm`, `MeasureTheory.laplaceVariation`,
  `MeasureTheory.exp_neg_mul_supNormIcc_le_bieleckiNorm`,
  `MeasureTheory.bieleckiNorm_le_supNormIcc`, `MeasureTheory.bieleckiNorm_signedConvFun_le`,
  `MeasureTheory.tendsto_laplaceVariation_atTop_zero`,
  `MeasureTheory.exists_pos_laplaceVariation_lt`.
- **Bielecki contraction on càdlàg paths**: `MeasureTheory.isCadlag_of_tendsto_supNormIcc`,
  `MeasureTheory.exists_isCadlag_tendsto_supNormIcc_of_cauchy`,
  `MeasureTheory.existsUnique_eqOn_fixedPoint_of_bieleckiContraction`,
  `MeasureTheory.tendstoUniformlyOn_iterate_of_bieleckiContraction`.
- **Finite-horizon signed-measure Volterra resolvent**:
  `MeasureTheory.IsVolterraMeasureResolventOn`, `MeasureTheory.iteratedSignedConvMeasure`,
  `MeasureTheory.volterraMeasureResolvent`,
  `MeasureTheory.isVolterraMeasureResolventOn_volterraMeasureResolvent`,
  `MeasureTheory.IsVolterraMeasureResolventOn.eq`,
  `MeasureTheory.volterraMeasureResolvent_restrict_Ioc`,
  `MeasureTheory.signedConvFun_volterraMeasureResolvent_inv_iff`.
- **Positivity, absolutely continuous $L^1$ densities & witnesses**:
  `MeasureTheory.volterraMeasureResolvent_eq_toSignedMeasure_sum_of_neg`,
  `MeasureTheory.signedConvFun_volterraMeasureResolvent_nonneg_of_neg`,
  `MeasureTheory.exists_withDensityᵥ_volterraMeasureResolvent`,
  `MeasureTheory.volterraMeasureResolvent_exp_neg_eq_volume`,
  `MeasureTheory.exists_not_tendsto_laplaceVariation_atTop_zero`.

## References

* Mingrui Wang, Prakash Chakraborty, *Volterra-Skorokhod Reflection and Fluid Limits of Loss
  Queues*, arXiv:2610.22607 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function Set Topology
open scoped ENNReal NNReal MeasureTheory

namespace MeasureTheory

/-! ### 1. Weighted Bielecki Norm & Laplace Total Variation -/

section BieleckiNorm

/-- Uniform supremum norm of `f : ℝ → ℝ` on `[0, T]`:
`‖f‖_{∞,[0,T]} = sup_{t ∈ [0, T]} |f(t)|`. -/
@[expose] def supNormIcc (T : ℝ) (f : ℝ → ℝ) : ℝ :=
  sSup ((fun t ↦ |f t|) '' Icc 0 T)

theorem supNormIcc_def (T : ℝ) (f : ℝ → ℝ) :
    supNormIcc T f = sSup ((fun t ↦ |f t|) '' Icc 0 T) := rfl

/-- Bielecki exponentially weighted norm of `f : ℝ → ℝ` on `[0, T]` with rate `β`:
`‖f‖_{β,T} = sup_{t ∈ [0, T]} e^{-β t} |f(t)|`. -/
@[expose] def bieleckiNorm (β T : ℝ) (f : ℝ → ℝ) : ℝ :=
  sSup ((fun t ↦ Real.exp (-β * t) * |f t|) '' Icc 0 T)

theorem bieleckiNorm_def (β T : ℝ) (f : ℝ → ℝ) :
    bieleckiNorm β T f = sSup ((fun t ↦ Real.exp (-β * t) * |f t|) '' Icc 0 T) := rfl

/-- Exponentially weighted Laplace total variation of a signed measure `μ` on `[0, T]`:
`∫_{[0, T]} e^{-β s} d|μ|(s)`. -/
@[expose] def laplaceVariation (μ : SignedMeasure ℝ) (β T : ℝ) : ℝ :=
  ∫ s in Icc 0 T, Real.exp (-β * s) ∂μ.totalVariation

theorem laplaceVariation_def (μ : SignedMeasure ℝ) (β T : ℝ) :
    laplaceVariation μ β T = ∫ s in Icc 0 T, Real.exp (-β * s) ∂μ.totalVariation := rfl

private lemma bddAbove_abs_image_of_bdd {T C : ℝ} {f : ℝ → ℝ}
    (hf : ∀ t ∈ Icc 0 T, |f t| ≤ C) : BddAbove ((fun t ↦ |f t|) '' Icc 0 T) :=
  ⟨C, by rintro _ ⟨t, ht, rfl⟩; exact hf t ht⟩

private lemma bddAbove_bielecki_image_of_bdd {β T C : ℝ} {f : ℝ → ℝ}
    (hf : ∀ t ∈ Icc 0 T, |f t| ≤ C) :
    BddAbove ((fun t ↦ Real.exp (-β * t) * |f t|) '' Icc 0 T) := by
  refine ⟨max (Real.exp (-β * 0)) (Real.exp (-β * T)) * max C 0, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have hexp : Real.exp (-β * t) ≤ max (Real.exp (-β * 0)) (Real.exp (-β * T)) := by
    rcases le_or_gt 0 β with hβ | hβ
    · exact (Real.exp_le_exp.mpr (by nlinarith [ht.1])).trans (le_max_left _ _)
    · exact (Real.exp_le_exp.mpr (by nlinarith [ht.2])).trans (le_max_right _ _)
  exact mul_le_mul hexp ((hf t ht).trans (le_max_left C 0)) (abs_nonneg _)
    (le_trans (Real.exp_pos _).le (le_max_left _ _))

/-- Any càdlàg function on `[0, T]` is uniformly bounded on `[0, T]`. -/
theorem exists_abs_le_of_isCadlag {f : ℝ → ℝ} {T : ℝ}
    (hf : IsCadlag ((Icc 0 T).domRestrict f)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, |f t| ≤ C := by
  have hbdd : Bornology.IsBounded (Set.range ((Icc 0 T).domRestrict f)) := by
    rw [← image_univ]; exact isBounded_image_of_isCadlag_of_isCompact hf isCompact_univ
  rcases hbdd.subset_closedBall 0 with ⟨C, hC⟩
  refine ⟨max C 0, le_max_right C 0, fun s hs ↦ ?_⟩
  exact (by simpa [Real.dist_eq] using hC ⟨⟨s, hs⟩, rfl⟩ : |f s| ≤ C).trans
    (le_max_left C 0)

theorem bddAbove_abs_image_of_isCadlag {f : ℝ → ℝ} {T : ℝ}
    (hf : IsCadlag ((Icc 0 T).domRestrict f)) : BddAbove ((fun t ↦ |f t|) '' Icc 0 T) :=
  let ⟨_, _, hC⟩ := exists_abs_le_of_isCadlag hf; bddAbove_abs_image_of_bdd hC

theorem bddAbove_bielecki_image_of_isCadlag {f : ℝ → ℝ} {β T : ℝ}
    (hf : IsCadlag ((Icc 0 T).domRestrict f)) :
    BddAbove ((fun t ↦ Real.exp (-β * t) * |f t|) '' Icc 0 T) :=
  let ⟨_, _, hC⟩ := exists_abs_le_of_isCadlag hf; bddAbove_bielecki_image_of_bdd hC

theorem supNormIcc_nonneg (T : ℝ) (f : ℝ → ℝ) : 0 ≤ supNormIcc T f :=
  Real.sSup_nonneg (by rintro _ ⟨t, _, rfl⟩; exact abs_nonneg _)

theorem bieleckiNorm_nonneg (β T : ℝ) (f : ℝ → ℝ) : 0 ≤ bieleckiNorm β T f :=
  Real.sSup_nonneg (by rintro _ ⟨t, _, rfl⟩; positivity)

@[simp, grind =] theorem supNormIcc_zero (T : ℝ) : supNormIcc T 0 = 0 := by
  rw [supNormIcc_def]; rcases lt_or_ge T 0 with hT | hT
  · simp [Icc_eq_empty_of_lt hT]
  · simp [(nonempty_Icc.mpr hT).image_const]

@[simp, grind =] theorem bieleckiNorm_zero (β T : ℝ) : bieleckiNorm β T 0 = 0 := by
  rw [bieleckiNorm_def]; rcases lt_or_ge T 0 with hT | hT
  · simp [Icc_eq_empty_of_lt hT]
  · simp [(nonempty_Icc.mpr hT).image_const]

@[simp, grind =] theorem supNormIcc_neg (T : ℝ) (f : ℝ → ℝ) :
    supNormIcc T (-f) = supNormIcc T f := by simp [supNormIcc_def]

@[simp, grind =] theorem bieleckiNorm_neg (β T : ℝ) (f : ℝ → ℝ) :
    bieleckiNorm β T (-f) = bieleckiNorm β T f := by simp [bieleckiNorm_def]

@[simp, grind =] theorem bieleckiNorm_zero_rate (T : ℝ) (f : ℝ → ℝ) :
    bieleckiNorm 0 T f = supNormIcc T f := by simp [bieleckiNorm_def, supNormIcc_def]

theorem supNormIcc_congr {T : ℝ} {f g : ℝ → ℝ} (hfg : EqOn f g (Icc 0 T)) :
    supNormIcc T f = supNormIcc T g :=
  congrArg sSup (image_congr fun _ ht ↦ by rw [hfg ht])

theorem bieleckiNorm_congr {β T : ℝ} {f g : ℝ → ℝ} (hfg : EqOn f g (Icc 0 T)) :
    bieleckiNorm β T f = bieleckiNorm β T g :=
  congrArg sSup (image_congr fun _ ht ↦ by rw [hfg ht])

@[simp, grind =] theorem supNormIcc_smul (T c : ℝ) (f : ℝ → ℝ) :
    supNormIcc T (c • f) = |c| * supNormIcc T f := by
  rw [supNormIcc_def, supNormIcc_def, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg (abs_nonneg c)]
  congr 1; ext y; simp only [mem_image, Set.mem_smul_set, Pi.smul_apply, smul_eq_mul, abs_mul]
  exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨|f t|, ⟨t, ht, rfl⟩, h⟩,
    fun ⟨_, ⟨t, ht, rfl⟩, h⟩ ↦ ⟨t, ht, h⟩⟩

@[simp, grind =] theorem bieleckiNorm_smul (β T c : ℝ) (f : ℝ → ℝ) :
    bieleckiNorm β T (c • f) = |c| * bieleckiNorm β T f := by
  rw [bieleckiNorm_def, bieleckiNorm_def, ← smul_eq_mul,
    ← Real.sSup_smul_of_nonneg (abs_nonneg c)]
  congr 1; ext y; simp only [mem_image, Set.mem_smul_set, Pi.smul_apply, smul_eq_mul, abs_mul]
  exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨Real.exp (-β * t) * |f t|, ⟨t, ht, rfl⟩, by linarith⟩,
    fun ⟨_, ⟨t, ht, rfl⟩, h⟩ ↦ ⟨t, ht, by linarith⟩⟩

theorem abs_le_supNormIcc {T : ℝ} {f : ℝ → ℝ}
    (hf : BddAbove ((fun t ↦ |f t|) '' Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    |f t| ≤ supNormIcc T f := le_csSup hf ⟨t, ht, rfl⟩

theorem exp_neg_mul_abs_le_bieleckiNorm {β T : ℝ} {f : ℝ → ℝ}
    (hf : BddAbove ((fun t ↦ Real.exp (-β * t) * |f t|) '' Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Real.exp (-β * t) * |f t| ≤ bieleckiNorm β T f := le_csSup hf ⟨t, ht, rfl⟩

theorem supNormIcc_le_iff {T C : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf : BddAbove ((fun t ↦ |f t|) '' Icc 0 T)) :
    supNormIcc T f ≤ C ↔ ∀ t ∈ Icc 0 T, |f t| ≤ C :=
  ⟨fun h t ht ↦ (abs_le_supNormIcc hf ht).trans h, fun h ↦
    csSup_le ((nonempty_Icc.mpr hT).image _) (by rintro _ ⟨t, ht, rfl⟩; exact h t ht)⟩

theorem bieleckiNorm_le_iff {β T C : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf : BddAbove ((fun t ↦ Real.exp (-β * t) * |f t|) '' Icc 0 T)) :
    bieleckiNorm β T f ≤ C ↔ ∀ t ∈ Icc 0 T, Real.exp (-β * t) * |f t| ≤ C :=
  ⟨fun h t ht ↦ (exp_neg_mul_abs_le_bieleckiNorm hf ht).trans h, fun h ↦
    csSup_le ((nonempty_Icc.mpr hT).image _) (by rintro _ ⟨t, ht, rfl⟩; exact h t ht)⟩

theorem supNormIcc_add_le {T : ℝ} (hT : 0 ≤ T) {f g : ℝ → ℝ}
    (hf : BddAbove ((fun t ↦ |f t|) '' Icc 0 T))
    (hg : BddAbove ((fun t ↦ |g t|) '' Icc 0 T)) :
    supNormIcc T (f + g) ≤ supNormIcc T f + supNormIcc T g := by
  refine csSup_le ((nonempty_Icc.mpr hT).image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact (abs_add_le (f t) (g t)).trans
    (add_le_add (abs_le_supNormIcc hf ht) (abs_le_supNormIcc hg ht))

theorem bieleckiNorm_add_le {β T : ℝ} (hT : 0 ≤ T) {f g : ℝ → ℝ}
    (hf : BddAbove ((fun t ↦ Real.exp (-β * t) * |f t|) '' Icc 0 T))
    (hg : BddAbove ((fun t ↦ Real.exp (-β * t) * |g t|) '' Icc 0 T)) :
    bieleckiNorm β T (f + g) ≤ bieleckiNorm β T f + bieleckiNorm β T g := by
  refine csSup_le ((nonempty_Icc.mpr hT).image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact (mul_le_mul_of_nonneg_left (abs_add_le (f t) (g t)) (Real.exp_pos _).le).trans
    ((mul_add _ _ _).le.trans (add_le_add (exp_neg_mul_abs_le_bieleckiNorm hf ht)
      (exp_neg_mul_abs_le_bieleckiNorm hg ht)))

theorem bieleckiNorm_sub_le {β T : ℝ} (hT : 0 ≤ T) {f g h : ℝ → ℝ}
    (hfg : BddAbove ((fun t ↦ Real.exp (-β * t) * |(f - g) t|) '' Icc 0 T))
    (hgh : BddAbove ((fun t ↦ Real.exp (-β * t) * |(g - h) t|) '' Icc 0 T)) :
    bieleckiNorm β T (f - h) ≤ bieleckiNorm β T (f - g) + bieleckiNorm β T (g - h) := by
  rw [show f - h = (f - g) + (g - h) by ext t; simp]; exact bieleckiNorm_add_le hT hfg hgh

/-- **Bielecki norm lower equivalence**: `e^{-β T} ‖f‖_{∞,[0,T]} ≤ ‖f‖_{β,T}` for
`β ≥ 0`, `T ≥ 0`, and bounded `f` on `[0, T]`. -/
theorem exp_neg_mul_supNormIcc_le_bieleckiNorm {β T : ℝ} (hβ : 0 ≤ β) (hT : 0 ≤ T)
    {f : ℝ → ℝ} (hf : BddAbove ((fun t ↦ |f t|) '' Icc 0 T)) :
    Real.exp (-β * T) * supNormIcc T f ≤ bieleckiNorm β T f := by
  obtain ⟨C, hC⟩ := hf
  have hbf := bddAbove_bielecki_image_of_bdd (β := β) fun t ht ↦ hC ⟨t, ht, rfl⟩
  rw [← le_div_iff₀' (Real.exp_pos _)]
  refine csSup_le ((nonempty_Icc.mpr hT).image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  rw [le_div_iff₀' (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [ht.2]))
    (abs_nonneg _)).trans (exp_neg_mul_abs_le_bieleckiNorm hbf ht)

/-- **Bielecki norm upper equivalence**: `‖f‖_{β,T} ≤ ‖f‖_{∞,[0,T]}` for `β ≥ 0`,
`T ≥ 0`, and bounded `f` on `[0, T]`. -/
theorem bieleckiNorm_le_supNormIcc {β T : ℝ} (hβ : 0 ≤ β) (hT : 0 ≤ T)
    {f : ℝ → ℝ} (hf : BddAbove ((fun t ↦ |f t|) '' Icc 0 T)) :
    bieleckiNorm β T f ≤ supNormIcc T f := by
  refine csSup_le ((nonempty_Icc.mpr hT).image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact ((mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))
    (abs_nonneg _)).trans_eq (one_mul _)).trans (abs_le_supNormIcc hf ht)

theorem eqOn_of_bieleckiNorm_sub_eq_zero {β T : ℝ} {f g : ℝ → ℝ}
    (hfg : BddAbove ((fun t ↦ Real.exp (-β * t) * |(f - g) t|) '' Icc 0 T))
    (h0 : bieleckiNorm β T (f - g) = 0) : EqOn f g (Icc 0 T) := fun t ht ↦
  sub_eq_zero.mp (abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right
    (by simpa [h0] using exp_neg_mul_abs_le_bieleckiNorm hfg ht) (Real.exp_pos _)))

theorem laplaceVariation_nonneg (μ : SignedMeasure ℝ) (β T : ℝ) :
    0 ≤ laplaceVariation μ β T :=
  setIntegral_nonneg measurableSet_Icc fun _ _ ↦ (Real.exp_pos _).le

private lemma integrableOn_exp_neg_mul_Icc (ν : Measure ℝ) [IsFiniteMeasure ν] (β T : ℝ) :
    IntegrableOn (fun s ↦ Real.exp (-β * s)) (Icc 0 T) ν :=
  Continuous.integrableOn_Icc (by fun_prop)

private lemma integrableOn_exp_neg_mul_Ioc (ν : Measure ℝ) [IsFiniteMeasure ν] (β T : ℝ) :
    IntegrableOn (fun s ↦ Real.exp (-β * s)) (Ioc 0 T) ν :=
  Continuous.integrableOn_Ioc (by fun_prop)

/-- Decomposition of `laplaceVariation` on `[0, T]` (`T ≥ 0`) into the atom at `0` plus
`(0, T]`. -/
theorem laplaceVariation_eq_add_setIntegral_Ioc (μ : SignedMeasure ℝ) (β : ℝ) {T : ℝ}
    (hT : 0 ≤ T) :
    laplaceVariation μ β T =
      μ.totalVariation.real {0} + ∫ s in Ioc 0 T, Real.exp (-β * s) ∂μ.totalVariation := by
  have hunion : Icc 0 T = {0} ∪ Ioc 0 T := by
    ext x; simp only [mem_Icc, mem_union, mem_singleton_iff, mem_Ioc]
    exact ⟨fun ⟨hx0, hxT⟩ ↦ (eq_or_lt_of_le hx0).imp Eq.symm fun h ↦ ⟨h, hxT⟩,
      by rintro (rfl | ⟨hx0, hxT⟩); exacts [⟨le_rfl, hT⟩, ⟨hx0.le, hxT⟩]⟩
  rw [laplaceVariation_def, hunion, setIntegral_union (by simp) measurableSet_Ioc
    ((integrableOn_exp_neg_mul_Icc _ β T).mono_set (by simp [hT]))
    (integrableOn_exp_neg_mul_Ioc _ β T), integral_singleton]
  simp [smul_eq_mul]

/-- When `|μ|({0}) = 0`, `laplaceVariation μ β T` agrees with the integral over `(0, T]`. -/
theorem laplaceVariation_eq_setIntegral_Ioc_of_singleton_zero {μ : SignedMeasure ℝ} (β T : ℝ)
    (hμ0 : μ.totalVariation {0} = 0) :
    laplaceVariation μ β T = ∫ s in Ioc 0 T, Real.exp (-β * s) ∂μ.totalVariation := by
  rcases lt_or_ge T 0 with hT | hT
  · simp [laplaceVariation_def, Icc_eq_empty_of_lt hT, Ioc_eq_empty (not_lt.mpr hT.le)]
  · rw [laplaceVariation_eq_add_setIntegral_Ioc μ β hT, measureReal_def, hμ0,
      ENNReal.toReal_zero, zero_add]

@[simp, grind =] theorem laplaceVariation_restrict_Ioc (μ : SignedMeasure ℝ) (β T : ℝ) :
    laplaceVariation (μ.restrict (Ioc 0 T)) β T =
      ∫ s in Ioc 0 T, Real.exp (-β * s) ∂μ.totalVariation := by
  have h0 : SignedMeasure.totalVariation (μ.restrict (Ioc 0 T)) {0} = 0 := by
    rw [SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_restrict
      measurableSet_Ioc, Measure.restrict_apply (measurableSet_singleton 0)]; simp
  rw [laplaceVariation_eq_setIntegral_Ioc_of_singleton_zero β T h0,
    SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_restrict measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, inter_self,
    ← SignedMeasure.totalVariation_eq_variation]

theorem laplaceVariation_le_totalVariation (μ : SignedMeasure ℝ) {β T : ℝ} (hβ : 0 ≤ β) :
    laplaceVariation μ β T ≤ μ.totalVariation.real (Icc 0 T) := by
  rw [laplaceVariation_def]
  exact (setIntegral_mono_on (integrableOn_exp_neg_mul_Icc μ.totalVariation β T)
    (integrableOn_const (hs := measure_ne_top _ _)) measurableSet_Icc fun s hs ↦
      Real.exp_le_one_iff.mpr (by nlinarith [hs.1])).trans_eq (by simp [smul_eq_mul])

/-- **Laplace total-variation decay**: if `|μ|({0}) = 0`, then `laplaceVariation μ β T → 0` as
`β → ∞`. -/
theorem tendsto_laplaceVariation_atTop_zero {μ : SignedMeasure ℝ} (T : ℝ)
    (hμ0 : μ.totalVariation {0} = 0) :
    Tendsto (fun β ↦ laplaceVariation μ β T) atTop (𝓝 0) := by
  simp_rw [laplaceVariation_eq_setIntegral_Ioc_of_singleton_zero _ T hμ0]
  have hbound : ∀ᶠ β in atTop, ∀ᵐ s ∂(μ.totalVariation.restrict (Ioc 0 T)),
      ‖Real.exp (-β * s)‖ ≤ (1 : ℝ) := eventually_atTop.mpr ⟨0, fun β hβ ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]; nlinarith [hs.1]⟩
  have hpt : ∀ᵐ s ∂(μ.totalVariation.restrict (Ioc 0 T)),
      Tendsto (fun β ↦ Real.exp (-β * s)) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact Real.tendsto_exp_atBot.comp (Tendsto.atBot_mul_const hs.1 tendsto_neg_atTop_atBot)
  simpa using tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop))
    hbound (integrableOn_const (hs := measure_ne_top _ _)) hpt

/-- When `|μ|({0}) = 0`, for any `T : ℝ` and `q > 0` there exists `β > 0` with
`laplaceVariation μ β T < q`. -/
theorem exists_pos_laplaceVariation_lt {μ : SignedMeasure ℝ} (T : ℝ)
    (hμ0 : μ.totalVariation {0} = 0) {q : ℝ} (hq : 0 < q) :
    ∃ β : ℝ, 0 < β ∧ laplaceVariation μ β T < q := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_laplaceVariation_atTop_zero T hμ0) q hq
  refine ⟨max N 1, lt_of_lt_of_le zero_lt_one (le_max_right N 1), ?_⟩
  simpa [Real.dist_eq, abs_of_nonneg (laplaceVariation_nonneg μ (max N 1) T)] using
    hN (max N 1) (le_max_left N 1)

private lemma integrableOn_sub_of_bdd_Icc {f : ℝ → ℝ} {T C : ℝ}
    (hf_meas : Measurable ((Icc 0 T).domRestrict f)) (hf_bdd : ∀ s ∈ Icc 0 T, |f s| ≤ C)
    (ν : Measure ℝ) [IsFiniteMeasure ν] {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntegrableOn (fun s ↦ f (t - s)) (Ioc 0 t) ν := by
  let subMap : Ioc (0 : ℝ) t → Icc (0 : ℝ) T :=
    fun s ↦ ⟨t - s.val, sub_nonneg.mpr s.property.2, (sub_le_self t s.property.1.le).trans ht.2⟩
  let g : ℝ → ℝ := fun s ↦
    if hs : s ∈ Ioc 0 t then (Icc 0 T).domRestrict f (subMap ⟨s, hs⟩) else 0
  have hg_meas : Measurable g :=
    Measurable.dite (s := Ioc 0 t) (f := fun s : Ioc (0 : ℝ) t ↦
      (Icc 0 T).domRestrict f (subMap s)) (g := fun _ ↦ (0 : ℝ))
      (hf_meas.comp (Measurable.subtype_mk (measurable_const.sub measurable_subtypeVal)))
      measurable_const measurableSet_Ioc
  refine (Integrable.integrableOn (Integrable.of_bound hg_meas.aestronglyMeasurable
    (max C 0) (ae_of_all _ fun s ↦ ?_))).congr_fun
    (fun s hs ↦ dite_eq_left hs) measurableSet_Ioc
  dsimp [g, subMap]; split_ifs with hs
  · exact (hf_bdd (t - s) ⟨sub_nonneg.mpr hs.2, (sub_le_self t hs.1.le).trans ht.2⟩).trans
      (le_max_left C 0)
  · simp [le_max_right C 0]

/-- **Weighted Bielecki convolution estimate**: for `T ≥ 0`, `β : ℝ`, and any bounded Borel
function `f` on `[0, T]`, `‖f ∗ μ‖_{β,T} ≤ laplaceVariation μ β T · ‖f‖_{β,T}`. -/
theorem bieleckiNorm_signedConvFun_le {f : ℝ → ℝ} {β T C : ℝ} (hT : 0 ≤ T)
    (hf_meas : Measurable ((Icc 0 T).domRestrict f)) (hf_bdd : ∀ s ∈ Icc 0 T, |f s| ≤ C)
    (μ : SignedMeasure ℝ) :
    bieleckiNorm β T (signedConvFun f μ) ≤ laplaceVariation μ β T * bieleckiNorm β T f := by
  have hbf := bddAbove_bielecki_image_of_bdd (β := β) hf_bdd
  refine csSup_le ((nonempty_Icc.mpr hT).image _) ?_; rintro _ ⟨t, ht, rfl⟩
  have hpt : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν], |∫ s in Ioc 0 t, f (t - s) ∂ν| ≤
      bieleckiNorm β T f * ∫ s in Ioc 0 t, Real.exp (β * (t - s)) ∂ν := fun ν _ ↦ by
    have hint1 := integrableOn_sub_of_bdd_Icc hf_meas hf_bdd ν ht
    have hint2 : IntegrableOn (fun s ↦ bieleckiNorm β T f * Real.exp (β * (t - s)))
        (Ioc 0 t) ν := Continuous.integrableOn_Ioc (by fun_prop)
    have hnorm : |∫ s in Ioc 0 t, f (t - s) ∂ν| ≤ ∫ s in Ioc 0 t, |f (t - s)| ∂ν := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := ν.restrict (Ioc 0 t))
        fun s ↦ f (t - s)
    refine hnorm.trans ((setIntegral_mono_on hint1.norm hint2 measurableSet_Ioc fun s hs ↦ ?_
      ).trans_eq (integral_const_mul _ _))
    have hts : t - s ∈ Icc 0 T := ⟨sub_nonneg.mpr hs.2, (sub_le_self t hs.1.le).trans ht.2⟩
    have hexp1 : Real.exp (β * (t - s)) * Real.exp (-β * (t - s)) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc |f (t - s)|
        = Real.exp (β * (t - s)) * (Real.exp (-β * (t - s)) * |f (t - s)|) := by
          rw [← mul_assoc, hexp1, one_mul]
      _ ≤ bieleckiNorm β T f * Real.exp (β * (t - s)) := by
          rw [mul_comm (bieleckiNorm β T f)]
          exact mul_le_mul_of_nonneg_left (exp_neg_mul_abs_le_bieleckiNorm hbf hts)
            (Real.exp_pos _).le
  have hcomb : |signedConvFun f μ t| ≤
      bieleckiNorm β T f * ∫ s in Ioc 0 t, Real.exp (β * (t - s)) ∂μ.totalVariation := by
    rw [signedConvFun_apply]
    refine (abs_sub _ _).trans ((add_le_add (hpt _) (hpt _)).trans_eq ?_)
    rw [← mul_add, SignedMeasure.totalVariation, Measure.restrict_add,
      integral_add_measure (Continuous.integrableOn_Ioc (by fun_prop))
        (Continuous.integrableOn_Ioc (by fun_prop))]
  have hexp_mul : Real.exp (-β * t) *
      (bieleckiNorm β T f * ∫ s in Ioc 0 t, Real.exp (β * (t - s)) ∂μ.totalVariation) =
      bieleckiNorm β T f * ∫ s in Ioc 0 t, Real.exp (-β * s) ∂μ.totalVariation := by
    rw [← mul_assoc, mul_comm (Real.exp (-β * t)), mul_assoc, ← integral_const_mul]
    refine congr_arg _ (setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_)
    rw [← Real.exp_add]; ring_nf
  have hmono : ∫ s in Ioc 0 t, Real.exp (-β * s) ∂μ.totalVariation ≤ laplaceVariation μ β T :=
    setIntegral_mono_set (integrableOn_exp_neg_mul_Icc μ.totalVariation β T)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      (Eventually.of_forall (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)))
  exact ((mul_le_mul_of_nonneg_left hcomb (Real.exp_pos _).le).trans_eq hexp_mul).trans
    ((mul_le_mul_of_nonneg_left hmono (bieleckiNorm_nonneg β T f)).trans_eq (mul_comm _ _))

end BieleckiNorm

/-! ### 2. Bielecki Contraction Theorem on Càdlàg Paths -/

section BieleckiContraction

private lemma nhdsLT_Icc_nonempty {T : ℝ} {t : Icc 0 T} (ht0 : 0 < t.val) {U : Set (Icc 0 T)}
    (hU : U ∈ 𝓝[<] t) : U.Nonempty := by
  obtain ⟨V, hV_open, htV, hVU⟩ := mem_nhdsWithin.mp hU
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV_open t htV
  let d := min (t.val / 2) (r / 2)
  have hd_pos : 0 < d := lt_min (half_pos ht0) (half_pos hr)
  let s : Icc 0 T := ⟨t.val - d, by linarith [min_le_left (t.val / 2) (r / 2)],
    (sub_le_self t.val hd_pos.le).trans t.property.2⟩
  refine ⟨s, hVU ⟨hball ?_, Subtype.coe_lt_coe.mp (sub_lt_self t.val hd_pos)⟩⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, show s.val - t.val = -d by ring, abs_neg,
    abs_of_pos hd_pos]; linarith [min_le_right (t.val / 2) (r / 2)]

/-- **Uniform limit of càdlàg paths is càdlàg**: if `u_n` are càdlàg on `[0, T]` and
`supNormIcc T (u_n - u_lim) → 0`, then `u_lim` is càdlàg on `[0, T]`. -/
theorem isCadlag_of_tendsto_supNormIcc {T : ℝ} {u : ℕ → ℝ → ℝ} {u_lim : ℝ → ℝ}
    (hcad : ∀ n, IsCadlag ((Icc 0 T).domRestrict (u n)))
    (hbdd : ∀ n, BddAbove ((fun t ↦ |(u n - u_lim) t|) '' Icc 0 T))
    (htend : Tendsto (fun n ↦ supNormIcc T (u n - u_lim)) atTop (𝓝 0)) :
    IsCadlag ((Icc 0 T).domRestrict u_lim) := by
  have hunif : TendstoUniformly (fun n ↦ (Icc 0 T).domRestrict (u n))
      ((Icc 0 T).domRestrict u_lim) atTop := Metric.tendstoUniformly_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ε hε
    refine eventually_atTop.mpr ⟨N, fun n hn t ↦ ?_⟩
    rw [dist_comm, Real.dist_eq]
    exact lt_of_le_of_lt (abs_le_supNormIcc (hbdd n) t.property)
      (by simpa [Real.dist_eq, abs_of_nonneg (supNormIcc_nonneg T _)] using hN n hn)
  refine ⟨fun t ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_, fun t ↦ ?_⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.mp
      (Metric.tendstoUniformly_iff.mp hunif (ε / 3) (by positivity))
    have hN' : ∀ s : Icc 0 T, |u_lim s.val - u N s.val| < ε / 3 := fun s ↦ by
      simpa [Real.dist_eq] using hN N le_rfl s
    filter_upwards [Metric.tendsto_nhds.mp ((hcad N).isRightContinuous t) (ε / 3) (by positivity)]
      with s hs
    have hs' : |u N s.val - u N t.val| < ε / 3 := by simpa [Real.dist_eq] using hs
    change |u_lim s.val - u_lim t.val| < ε
    have htri : |u_lim s.val - u_lim t.val| ≤
        |u_lim s.val - u N s.val| + |u N s.val - u N t.val| + |u_lim t.val - u N t.val| := by
      rw [show u_lim s.val - u_lim t.val =
          (u_lim s.val - u N s.val) + (u N s.val - u N t.val) + (u N t.val - u_lim t.val) by ring,
        abs_sub_comm (u_lim t.val)]
      exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    linarith [hN' s, hN' t]
  · rcases eq_or_lt_of_le t.property.1 with ht0 | ht0
    · have hempty : Iio t = (∅ : Set (Icc 0 T)) := by
        ext s; simp [← Subtype.coe_lt_coe, not_lt, ht0.symm.le.trans s.property.1]
      exact ⟨0, by simp [nhdsWithin, hempty]⟩
    · let L : ℕ → ℝ := fun n ↦ Classical.choose ((hcad n).tendsto_nhdsLT t)
      have hL : ∀ n, Tendsto ((Icc 0 T).domRestrict (u n)) (𝓝[<] t) (𝓝 (L n)) :=
        fun n ↦ Classical.choose_spec ((hcad n).tendsto_nhdsLT t)
      have hL_cauchy : CauchySeq L := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
        obtain ⟨N, hN⟩ := eventually_atTop.mp
          (Metric.tendstoUniformly_iff.mp hunif (ε / 4) (by positivity))
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        obtain ⟨s, hs1, hs2⟩ := nhdsLT_Icc_nonempty ht0
          (inter_mem (Metric.tendsto_nhds.mp (hL m) (ε / 4) (by positivity))
            (Metric.tendsto_nhds.mp (hL n) (ε / 4) (by positivity)))
        have hdm : |u m s.val - L m| < ε / 4 := by simpa [Real.dist_eq] using hs1
        have hdn : |u n s.val - L n| < ε / 4 := by simpa [Real.dist_eq] using hs2
        have hum : |u_lim s.val - u m s.val| < ε / 4 := by simpa [Real.dist_eq] using hN m hm s
        have hun : |u_lim s.val - u n s.val| < ε / 4 := by simpa [Real.dist_eq] using hN n hn s
        rw [Real.dist_eq]
        have htri : |L m - L n| ≤
            |u m s.val - L m| + |u_lim s.val - u m s.val| +
              |u_lim s.val - u n s.val| + |u n s.val - L n| := by
          rw [show L m - L n = (((L m - u m s.val) + (u m s.val - u_lim s.val)) +
              (u_lim s.val - u n s.val)) + (u n s.val - L n) by ring,
            abs_sub_comm (u m s.val) (L m), abs_sub_comm (u_lim s.val) (u m s.val)]
          exact (abs_add_le _ _).trans (add_le_add_left ((abs_add_le _ _).trans
            (add_le_add_left (abs_add_le _ _) _)) _)
        linarith
      obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hL_cauchy
      refine ⟨l, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
        (Metric.tendstoUniformly_iff.mp hunif (ε / 3) (by positivity))
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hl (ε / 3) (by positivity)
      let N := max N₁ N₂
      have hLN : |L N - l| < ε / 3 := by simpa [Real.dist_eq] using hN₂ N (le_max_right _ _)
      have hUN : ∀ s : Icc 0 T, |u_lim s.val - u N s.val| < ε / 3 := fun s ↦ by
        simpa [Real.dist_eq] using hN₁ N (le_max_left _ _) s
      filter_upwards [Metric.tendsto_nhds.mp (hL N) (ε / 3) (by positivity)] with s hs
      have hs' : |u N s.val - L N| < ε / 3 := by simpa [Real.dist_eq] using hs
      change |u_lim s.val - l| < ε
      have htri : |u_lim s.val - l| ≤
          |u_lim s.val - u N s.val| + |u N s.val - L N| + |L N - l| := by
        rw [show u_lim s.val - l =
          ((u_lim s.val - u N s.val) + (u N s.val - L N)) + (L N - l) by ring]
        exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      linarith [hUN s]

/-- **Completeness of càdlàg paths on `[0, T]` under `supNormIcc`**: every Cauchy sequence of
càdlàg paths on `[0, T]` converges uniformly to a càdlàg limit on `[0, T]`. -/
theorem exists_isCadlag_tendsto_supNormIcc_of_cauchy {T : ℝ} (hT : 0 ≤ T)
    {u : ℕ → ℝ → ℝ} (hcad : ∀ n, IsCadlag ((Icc 0 T).domRestrict (u n)))
    (hcauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, supNormIcc T (u m - u n) < ε) :
    ∃ u_lim : ℝ → ℝ, IsCadlag ((Icc 0 T).domRestrict u_lim) ∧
      Tendsto (fun n ↦ supNormIcc T (u n - u_lim)) atTop (𝓝 0) := by
  have hpt_cauchy : ∀ t ∈ Icc 0 T, CauchySeq (fun n ↦ u n t) := fun t ht ↦
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := hcauchy ε hε
      exact ⟨N, fun m hm n hn ↦ by
        rw [Real.dist_eq]
        exact lt_of_le_of_lt (abs_le_supNormIcc (bddAbove_abs_image_of_isCadlag (T := T)
          (f := u m - u n) ((hcad m).sub (hcad n))) ht) (hN m hm n hn)⟩
  classical
  let u_lim : ℝ → ℝ := fun t ↦ if ht : t ∈ Icc 0 T then
    Classical.choose (cauchySeq_tendsto_of_complete (hpt_cauchy t ht)) else 0
  have hu_tend : ∀ t (ht : t ∈ Icc 0 T), Tendsto (fun n ↦ u n t) atTop (𝓝 (u_lim t)) := by
    intro t ht; dsimp only [u_lim]; rw [dite_eq_left ht]
    exact Classical.choose_spec (cauchySeq_tendsto_of_complete (hpt_cauchy t ht))
  have hbound : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 T, |u n t - u_lim t| ≤ ε :=
    fun ε hε ↦ let ⟨N, hN⟩ := hcauchy ε hε
    ⟨N, fun n hn t ht ↦ le_of_tendsto ((tendsto_const_nhds.sub (hu_tend t ht)).abs)
      (eventually_atTop.mpr ⟨N, fun m hm ↦ (abs_le_supNormIcc
        (bddAbove_abs_image_of_isCadlag (T := T) (f := u n - u m)
          ((hcad n).sub (hcad m))) ht).trans (hN n hn m hm).le⟩)⟩
  have hbdd_lim : ∀ n, BddAbove ((fun t ↦ |(u n - u_lim) t|) '' Icc 0 T) := fun n ↦ by
    obtain ⟨N, hN⟩ := hbound 1 zero_lt_one
    obtain ⟨C, _, hC⟩ := exists_abs_le_of_isCadlag (T := T) (f := u n - u N)
      ((hcad n).sub (hcad N))
    exact bddAbove_abs_image_of_bdd (C := C + 1) fun t ht ↦ by
      rw [show (u n - u_lim) t = (u n t - u N t) + (u N t - u_lim t) by simp]
      exact (abs_add_le _ _).trans (add_le_add (hC t ht) (hN N le_rfl t ht))
  have hsup_tend : Tendsto (fun n ↦ supNormIcc T (u n - u_lim)) atTop (𝓝 0) :=
    Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := hbound (ε / 2) (by positivity)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (supNormIcc_nonneg T _)]
      exact lt_of_le_of_lt ((supNormIcc_le_iff hT (hbdd_lim n)).mpr (hN n hn)) (by linarith)
  exact ⟨u_lim, isCadlag_of_tendsto_supNormIcc hcad hbdd_lim hsup_tend, hsup_tend⟩

/-- **Bielecki contraction theorem on càdlàg paths**: if `Φ : (ℝ → ℝ) → (ℝ → ℝ)`
preserves càdlàg regularity on `[0, T]` and is `c`-contractive (`0 ≤ c < 1`) in
`bieleckiNorm β T` (`0 ≤ β`, `0 ≤ T`), then there exists a càdlàg fixed point `f_star` on
`[0, T]`, unique up to `EqOn · · (Icc 0 T)` among càdlàg fixed points, and for **every**
càdlàg initial path `f₀` the Picard iterates `Φ^[k] f₀` converge uniformly on `[0, T]`
(`supNormIcc T (Φ^[k] f₀ - f_star) → 0`). -/
theorem existsUnique_eqOn_fixedPoint_of_bieleckiContraction
    {β T c : ℝ} (hβ : 0 ≤ β) (hT : 0 ≤ T) (hc0 : 0 ≤ c) (hc1 : c < 1)
    {Φ : (ℝ → ℝ) → (ℝ → ℝ)}
    (hΦ_cad : ∀ f, IsCadlag ((Icc 0 T).domRestrict f) →
      IsCadlag ((Icc 0 T).domRestrict (Φ f)))
    (hΦ_contr : ∀ f g, IsCadlag ((Icc 0 T).domRestrict f) →
      IsCadlag ((Icc 0 T).domRestrict g) →
      bieleckiNorm β T (Φ f - Φ g) ≤ c * bieleckiNorm β T (f - g)) :
    ∃ f_star : ℝ → ℝ, IsCadlag ((Icc 0 T).domRestrict f_star) ∧
      EqOn (Φ f_star) f_star (Icc 0 T) ∧
      (∀ g, IsCadlag ((Icc 0 T).domRestrict g) → EqOn (Φ g) g (Icc 0 T) →
        EqOn g f_star (Icc 0 T)) ∧
      ∀ f₀, IsCadlag ((Icc 0 T).domRestrict f₀) →
        Tendsto (fun k ↦ supNormIcc T (Φ^[k] f₀ - f_star)) atTop (𝓝 0) := by
  have hsup_le_exp : ∀ f, IsCadlag ((Icc 0 T).domRestrict f) →
      supNormIcc T f ≤ Real.exp (β * T) * bieleckiNorm β T f := fun f hf ↦ by
    have hmul := mul_le_mul_of_nonneg_left
      (exp_neg_mul_supNormIcc_le_bieleckiNorm hβ hT (bddAbove_abs_image_of_isCadlag hf))
      (Real.exp_pos (β * T)).le
    rwa [← mul_assoc, show Real.exp (β * T) * Real.exp (-β * T) = 1 by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero, one_mul] at hmul
  let u₀ : ℝ → ℝ := 0
  have hcad_iter : ∀ f, IsCadlag ((Icc 0 T).domRestrict f) →
      ∀ n, IsCadlag ((Icc 0 T).domRestrict (Φ^[n] f)) := fun f hf n ↦ by
    induction n with
    | zero => exact hf
    | succ n ih => rw [Function.iterate_succ_apply']; exact hΦ_cad _ ih
  have hu₀ := hcad_iter u₀ IsCadlag.const
  let D₀ := bieleckiNorm β T (Φ u₀ - u₀)
  have hD₀ : 0 ≤ D₀ := bieleckiNorm_nonneg β T _
  have hstep : ∀ n : ℕ,
      bieleckiNorm β T (Φ^[n + 1] u₀ - Φ^[n] u₀) ≤ c ^ n * D₀ := fun n ↦ by
    induction n with
    | zero => simp [D₀]
    | succ n ih =>
      rw [Function.iterate_succ_apply']; nth_rw 2 [Function.iterate_succ_apply']
      exact (hΦ_contr _ _ (hu₀ (n + 1)) (hu₀ n)).trans
        ((mul_le_mul_of_nonneg_left ih hc0).trans_eq (by ring))
  have hdiff_le : ∀ m k : ℕ, bieleckiNorm β T (Φ^[m + k] u₀ - Φ^[m] u₀) ≤
      (c ^ m / (1 - c)) * D₀ := fun m k ↦ by
    have hsum_step : ∀ j : ℕ, bieleckiNorm β T (Φ^[m + j] u₀ - Φ^[m] u₀) ≤
        (∑ i ∈ Finset.range j, c ^ (m + i)) * D₀ := fun j ↦ by
      induction j with
      | zero => simp [D₀]
      | succ j ihj =>
        refine (bieleckiNorm_sub_le hT
          (bddAbove_bielecki_image_of_isCadlag ((hu₀ (m + (j + 1))).sub (hu₀ (m + j))))
          (bddAbove_bielecki_image_of_isCadlag ((hu₀ (m + j)).sub (hu₀ m)))).trans
          ((add_le_add (by simpa [add_assoc] using hstep (m + j)) ihj).trans_eq ?_)
        rw [Finset.sum_range_succ]; ring
    have hgeom_le : (∑ i ∈ Finset.range k, c ^ (m + i)) ≤ c ^ m / (1 - c) := by
      simp_rw [pow_add, ← Finset.mul_sum]
      rw [geom_sum_eq hc1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
      exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (sub_le_self 1 (pow_nonneg hc0 _)) (sub_pos.mpr hc1).le) (pow_nonneg hc0 m)).trans_eq
        (by ring)
    exact (hsum_step k).trans (mul_le_mul_of_nonneg_right hgeom_le hD₀)
  have hcauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      supNormIcc T (Φ^[m] u₀ - Φ^[n] u₀) < ε := fun ε hε ↦ by
    have htend0 :
        Tendsto (fun m : ℕ ↦ Real.exp (β * T) * (c ^ m / (1 - c)) * D₀) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds.mul ((tendsto_pow_atTop_nhds_zero_of_lt_one hc0
        hc1).div_const (1 - c))).mul_const D₀)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend0 ε hε
    have hbd_N : Real.exp (β * T) * (c ^ N / (1 - c)) * D₀ < ε := by
      simpa [Real.dist_eq, abs_of_nonneg hc0, abs_of_pos (sub_pos.mpr hc1),
        abs_of_nonneg hD₀] using hN N le_rfl
    have hmn_bound : ∀ a b : ℕ, N ≤ a → a ≤ b →
        supNormIcc T (Φ^[b] u₀ - Φ^[a] u₀) < ε := fun a b ha hab ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
      have hb1 := hsup_le_exp (Φ^[a + k] u₀ - Φ^[a] u₀) ((hu₀ (a + k)).sub (hu₀ a))
      have hb2 := mul_le_mul_of_nonneg_left (hdiff_le a k) (Real.exp_pos (β * T)).le
      have hmul' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (pow_le_pow_of_le_one hc0 hc1.le ha) (sub_pos.mpr hc1).le)
        hD₀) (Real.exp_pos (β * T)).le
      linarith
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rcases le_total m n with hmn | hnm
    · rw [← supNormIcc_neg,
        show -(Φ^[m] u₀ - Φ^[n] u₀) = Φ^[n] u₀ - Φ^[m] u₀ by ext; simp]
      exact hmn_bound m n hm hmn
    · exact hmn_bound n m hn hnm
  obtain ⟨f_star, hf_cad, hu_tend⟩ :=
    exists_isCadlag_tendsto_supNormIcc_of_cauchy hT hu₀ hcauchy
  have hfix : EqOn (Φ f_star) f_star (Icc 0 T) := by
    have hphi_cad := hΦ_cad f_star hf_cad
    refine eqOn_of_bieleckiNorm_sub_eq_zero
      (bddAbove_bielecki_image_of_isCadlag (hphi_cad.sub hf_cad))
      (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (bieleckiNorm_nonneg β T _))
    rw [zero_add]
    have hlim_zero : Tendsto (fun n ↦ bieleckiNorm β T (Φ^[n] u₀ - f_star)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu_tend
        (fun _ ↦ bieleckiNorm_nonneg β T _) (fun n ↦ bieleckiNorm_le_supNormIcc hβ hT
          (bddAbove_abs_image_of_isCadlag ((hu₀ n).sub hf_cad)))
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim_zero (ε / 2) (by positivity)
    have hN0 : bieleckiNorm β T (Φ^[N] u₀ - f_star) < ε / 2 := by
      simpa [Real.dist_eq, abs_of_nonneg (bieleckiNorm_nonneg β T _)] using hN N le_rfl
    have hN1 : bieleckiNorm β T (Φ^[N + 1] u₀ - f_star) < ε / 2 := by
      simpa [Real.dist_eq, abs_of_nonneg (bieleckiNorm_nonneg β T _)] using
        hN (N + 1) (Nat.le_succ N)
    have htri := bieleckiNorm_sub_le (β := β) hT
      (bddAbove_bielecki_image_of_isCadlag (hphi_cad.sub (hu₀ (N + 1))))
      (bddAbove_bielecki_image_of_isCadlag ((hu₀ (N + 1)).sub hf_cad))
    have hcontr := hΦ_contr f_star (Φ^[N] u₀) hf_cad (hu₀ N)
    have hiter_eq : Φ^[N + 1] u₀ = Φ (Φ^[N] u₀) := Function.iterate_succ_apply' Φ N u₀
    have hsymm :
        bieleckiNorm β T (f_star - Φ^[N] u₀) = bieleckiNorm β T (Φ^[N] u₀ - f_star) := by
      rw [← bieleckiNorm_neg]; exact bieleckiNorm_congr fun _ _ ↦ by simp [neg_sub]
    have hc_le :=
      mul_le_mul_of_nonneg_right hc1.le (bieleckiNorm_nonneg β T (Φ^[N] u₀ - f_star))
    rw [hiter_eq] at htri hN1; rw [hsymm] at hcontr; linarith
  have huniq : ∀ g, IsCadlag ((Icc 0 T).domRestrict g) → EqOn (Φ g) g (Icc 0 T) →
      EqOn g f_star (Icc 0 T) := fun g hg hfg ↦ by
    have hcontr : bieleckiNorm β T (g - f_star) ≤ c * bieleckiNorm β T (g - f_star) :=
      (bieleckiNorm_congr fun t ht ↦ by simp only [Pi.sub_apply, hfg ht, hfix ht]).trans_le
        (hΦ_contr g f_star hg hf_cad)
    have hnn := bieleckiNorm_nonneg β T (g - f_star)
    exact eqOn_of_bieleckiNorm_sub_eq_zero
      (bddAbove_bielecki_image_of_isCadlag (hg.sub hf_cad)) (by nlinarith)
  refine ⟨f_star, hf_cad, hfix, huniq, fun f₀ hf₀ ↦ ?_⟩
  have hb_iter : ∀ k : ℕ,
      bieleckiNorm β T (Φ^[k] f₀ - f_star) ≤ c ^ k * bieleckiNorm β T (f₀ - f_star) :=
    fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', bieleckiNorm_congr (g := Φ (Φ^[k] f₀) - Φ f_star)
          fun t ht ↦ by simp [hfix ht]]
        exact (hΦ_contr _ _ (hcad_iter f₀ hf₀ k) hf_cad).trans
          ((mul_le_mul_of_nonneg_left ih hc0).trans_eq (by ring))
  have hupper : Tendsto (fun k : ℕ ↦
      Real.exp (β * T) * (c ^ k * bieleckiNorm β T (f₀ - f_star))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul ((tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const
      (bieleckiNorm β T (f₀ - f_star))))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ ↦ supNormIcc_nonneg T _) fun k ↦
      (hsup_le_exp (Φ^[k] f₀ - f_star) ((hcad_iter f₀ hf₀ k).sub hf_cad)).trans
        (mul_le_mul_of_nonneg_left (hb_iter k) (Real.exp_pos (β * T)).le)

/-- `TendstoUniformlyOn` corollary of `existsUnique_eqOn_fixedPoint_of_bieleckiContraction` for
Picard iterates on `[0, T]`. -/
theorem tendstoUniformlyOn_iterate_of_bieleckiContraction
    {β T c : ℝ} (hβ : 0 ≤ β) (hT : 0 ≤ T) (hc0 : 0 ≤ c) (hc1 : c < 1)
    {Φ : (ℝ → ℝ) → (ℝ → ℝ)}
    (hΦ_cad : ∀ f, IsCadlag ((Icc 0 T).domRestrict f) →
      IsCadlag ((Icc 0 T).domRestrict (Φ f)))
    (hΦ_contr : ∀ f g, IsCadlag ((Icc 0 T).domRestrict f) →
      IsCadlag ((Icc 0 T).domRestrict g) →
      bieleckiNorm β T (Φ f - Φ g) ≤ c * bieleckiNorm β T (f - g))
    {f_star : ℝ → ℝ} (hf_star_cad : IsCadlag ((Icc 0 T).domRestrict f_star))
    (hf_star_fix : EqOn (Φ f_star) f_star (Icc 0 T))
    (f₀ : ℝ → ℝ) (hf₀ : IsCadlag ((Icc 0 T).domRestrict f₀)) :
    TendstoUniformlyOn (fun k ↦ Φ^[k] f₀) f_star atTop (Icc 0 T) := by
  obtain ⟨u_star, _, _, huniq, htend⟩ :=
    existsUnique_eqOn_fixedPoint_of_bieleckiContraction hβ hT hc0 hc1 hΦ_cad hΦ_contr
  have heq := huniq f_star hf_star_cad hf_star_fix
  have hcad_iter : ∀ k, IsCadlag ((Icc 0 T).domRestrict (Φ^[k] f₀)) := fun k ↦ by
    induction k with
    | zero => exact hf₀
    | succ k ih => rw [Function.iterate_succ_apply']; exact hΦ_cad _ ih
  have htend_f : Tendsto (fun k ↦ supNormIcc T (Φ^[k] f₀ - f_star)) atTop (𝓝 0) :=
    (htend f₀ hf₀).congr fun k ↦ supNormIcc_congr fun t ht ↦ by simp [heq ht]
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend_f ε hε
  refine eventually_atTop.mpr ⟨N, fun k hk t ht ↦ ?_⟩
  rw [dist_comm, Real.dist_eq]
  exact lt_of_le_of_lt (abs_le_supNormIcc (bddAbove_abs_image_of_isCadlag (T := T)
    (f := Φ^[k] f₀ - f_star) ((hcad_iter k).sub hf_star_cad)) ht)
    (by simpa [Real.dist_eq, abs_of_nonneg (supNormIcc_nonneg T _)] using hN k hk)

end BieleckiContraction

/-! ### 3. Finite-Horizon Signed-Measure Volterra Resolvent -/

section MeasureResolvent

/-- Predicate stating that `r` is the causal Volterra signed-measure resolvent of `μ` on `(0, T]`:
`r` is supported on `(0, T]` and satisfies
`r + (r ∗ μ|_{(0, T]})|_{(0, T]} = -μ|_{(0, T]}`. -/
@[expose] def IsVolterraMeasureResolventOn (μ r : SignedMeasure ℝ) (T : ℝ) : Prop :=
  r.restrict (Ioc 0 T) = r ∧
    r + (signedConvMeasure r (μ.restrict (Ioc 0 T))).restrict (Ioc 0 T) = -(μ.restrict (Ioc 0 T))

theorem isVolterraMeasureResolventOn_def (μ r : SignedMeasure ℝ) (T : ℝ) :
    IsVolterraMeasureResolventOn μ r T =
      (r.restrict (Ioc 0 T) = r ∧
        r + (signedConvMeasure r (μ.restrict (Ioc 0 T))).restrict (Ioc 0 T) =
          -(μ.restrict (Ioc 0 T))) := rfl

@[simp, grind =] theorem isVolterraMeasureResolventOn_iff {μ r : SignedMeasure ℝ} {T : ℝ} :
    IsVolterraMeasureResolventOn μ r T ↔
      r.restrict (Ioc 0 T) = r ∧
        r + (signedConvMeasure r (μ.restrict (Ioc 0 T))).restrict (Ioc 0 T) =
          -(μ.restrict (Ioc 0 T)) := Iff.rfl

/-- For causal kernels supported on `(0, ∞)` (`μ.restrict (Ioi 0) = μ`),
`IsVolterraMeasureResolventOn μ r T` is equivalent to the un-restricted convolution equation
`r.restrict (Ioc 0 T) = r` and
`r + (signedConvMeasure r μ).restrict (Ioc 0 T) = -(μ.restrict (Ioc 0 T))`. -/
theorem isVolterraMeasureResolventOn_iff_of_restrict_Ioi {μ r : SignedMeasure ℝ} {T : ℝ}
    (hμ : μ.restrict (Ioi 0) = μ) :
    IsVolterraMeasureResolventOn μ r T ↔
      r.restrict (Ioc 0 T) = r ∧
        r + (signedConvMeasure r μ).restrict (Ioc 0 T) = -(μ.restrict (Ioc 0 T)) := by
  have hioi : ∀ s : SignedMeasure ℝ, s.restrict (Ioc 0 T) = s → s.restrict (Ioi 0) = s :=
    fun s hs ↦ by
      rw [← hs, VectorMeasure.restrict_restrict _ measurableSet_Ioi measurableSet_Ioc,
        inter_eq_self_of_subset_right Ioc_subset_Ioi_self]
  refine ⟨fun ⟨hr, heq⟩ ↦ ⟨hr, ?_⟩, fun ⟨hr, heq⟩ ↦ ⟨hr, ?_⟩⟩
  · rw [← restrict_Ioc_signedConvMeasure (hioi r hr) hμ, hr]; exact heq
  · rw [← hr, restrict_Ioc_signedConvMeasure (hioi r hr) hμ, hr]; exact heq

/-- Iterated causal convolution powers of `ν` restricted to `(0, T]`:
`iteratedSignedConvMeasure ν T n` represents `(ν|_{(0, T]})^{*(n+1)}|_{(0, T]}`. -/
@[expose] def iteratedSignedConvMeasure (ν : SignedMeasure ℝ) (T : ℝ) : ℕ → SignedMeasure ℝ
  | 0 => ν.restrict (Ioc 0 T)
  | n + 1 => (signedConvMeasure (iteratedSignedConvMeasure ν T n)
      (ν.restrict (Ioc 0 T))).restrict (Ioc 0 T)

@[simp, grind =] theorem iteratedSignedConvMeasure_zero (ν : SignedMeasure ℝ) (T : ℝ) :
    iteratedSignedConvMeasure ν T 0 = ν.restrict (Ioc 0 T) := rfl

@[simp, grind =] theorem iteratedSignedConvMeasure_succ (ν : SignedMeasure ℝ) (T : ℝ)
    (n : ℕ) :
    iteratedSignedConvMeasure ν T (n + 1) =
      (signedConvMeasure (iteratedSignedConvMeasure ν T n)
        (ν.restrict (Ioc 0 T))).restrict (Ioc 0 T) := rfl

theorem restrict_Ioc_iteratedSignedConvMeasure (ν : SignedMeasure ℝ) (T : ℝ) (n : ℕ) :
    (iteratedSignedConvMeasure ν T n).restrict (Ioc 0 T) = iteratedSignedConvMeasure ν T n := by
  cases n <;> simp [VectorMeasure.restrict_restrict, measurableSet_Ioc]

theorem restrict_Ioi_iteratedSignedConvMeasure (ν : SignedMeasure ℝ) (T : ℝ) (n : ℕ) :
    (iteratedSignedConvMeasure ν T n).restrict (Ioi 0) = iteratedSignedConvMeasure ν T n := by
  rw [← restrict_Ioc_iteratedSignedConvMeasure ν T n,
    VectorMeasure.restrict_restrict _ measurableSet_Ioi measurableSet_Ioc,
    inter_eq_self_of_subset_right Ioc_subset_Ioi_self]

theorem iteratedSignedConvMeasure_congr_restrict (ν : SignedMeasure ℝ) (T : ℝ) (n : ℕ) :
    iteratedSignedConvMeasure (ν.restrict (Ioc 0 T)) T n = iteratedSignedConvMeasure ν T n := by
  induction n with
  | zero => simp [VectorMeasure.restrict_restrict, measurableSet_Ioc]
  | succ n ih => simp [ih, VectorMeasure.restrict_restrict, measurableSet_Ioc]

private lemma restrict_Ioc_totalVariation_eq_of_restrict {ρ : SignedMeasure ℝ} {T : ℝ}
    (hρ : ρ.restrict (Ioc 0 T) = ρ) :
    ρ.totalVariation.restrict (Ioc 0 T) = ρ.totalVariation := by
  rw [SignedMeasure.totalVariation_eq_variation]
  conv_rhs => rw [← hρ]
  rw [VectorMeasure.variation_restrict measurableSet_Ioc]

private lemma singleton_zero_totalVariation_of_restrict {ρ : SignedMeasure ℝ} {T : ℝ}
    (hρ : ρ.restrict (Ioc 0 T) = ρ) : ρ.totalVariation {0} = 0 := by
  rw [← restrict_Ioc_totalVariation_eq_of_restrict hρ,
    Measure.restrict_apply (measurableSet_singleton 0)]
  simp

/-- Submultiplicativity of `laplaceVariation` on `(0, T]` for signed measures supported on
`(0, T]`. -/
theorem laplaceVariation_signedConvMeasure_le {μ ν : SignedMeasure ℝ} {β T : ℝ}
    (hμ : μ.restrict (Ioc 0 T) = μ) (hν : ν.restrict (Ioc 0 T) = ν) :
    laplaceVariation ((signedConvMeasure μ ν).restrict (Ioc 0 T)) β T ≤
      laplaceVariation μ β T * laplaceVariation ν β T := by
  let ρ : SignedMeasure ℝ := (signedConvMeasure μ ν).restrict (Ioc 0 T)
  have hρ : ρ.restrict (Ioc 0 T) = ρ := by
    simp [ρ, VectorMeasure.restrict_restrict, measurableSet_Ioc]
  have hvar_sub : ρ.totalVariation ≤ μ.totalVariation ∗ ν.totalVariation := by
    calc ρ.totalVariation
        = (signedConvMeasure μ ν).totalVariation.restrict (Ioc 0 T) := by
          rw [SignedMeasure.totalVariation_eq_variation,
            VectorMeasure.variation_restrict measurableSet_Ioc,
            SignedMeasure.totalVariation_eq_variation]
      _ ≤ (signedConvMeasure μ ν).totalVariation := Measure.restrict_le_self
      _ ≤ μ.totalVariation ∗ ν.totalVariation := totalVariation_signedConvMeasure_le μ ν
  have hint : ∀ (σ : SignedMeasure ℝ), σ.restrict (Ioc 0 T) = σ →
      Integrable (fun s ↦ Real.exp (-β * s)) σ.totalVariation ∧
        ∫ s, Real.exp (-β * s) ∂σ.totalVariation = laplaceVariation σ β T :=
    fun σ hσ ↦ ⟨by
      rw [← restrict_Ioc_totalVariation_eq_of_restrict hσ]
      exact integrableOn_exp_neg_mul_Ioc _ β T, by
      rw [laplaceVariation_eq_setIntegral_Ioc_of_singleton_zero β T
          (singleton_zero_totalVariation_of_restrict hσ),
        ← restrict_Ioc_totalVariation_eq_of_restrict hσ]
      simp only [Measure.restrict_restrict measurableSet_Ioc, inter_self]⟩
  have hconv :
      ∫⁻ z, ENNReal.ofReal (Real.exp (-β * z)) ∂(μ.totalVariation ∗ ν.totalVariation) =
        (∫⁻ x, ENNReal.ofReal (Real.exp (-β * x)) ∂μ.totalVariation) *
          (∫⁻ y, ENNReal.ofReal (Real.exp (-β * y)) ∂ν.totalVariation) := by
    rw [Measure.lintegral_conv (by fun_prop)]
    simp_rw [show ∀ x y : ℝ, ENNReal.ofReal (Real.exp (-β * (x + y))) =
        ENNReal.ofReal (Real.exp (-β * x)) * ENNReal.ofReal (Real.exp (-β * y)) from
      fun x y ↦ by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; ring_nf]
    simp_rw [lintegral_const_mul _
      (by fun_prop : Measurable fun y ↦ ENNReal.ofReal (Real.exp (-β * y)))]
    rw [lintegral_mul_const _
      (by fun_prop : Measurable fun x ↦ ENNReal.ofReal (Real.exp (-β * x)))]
  have h1 : ENNReal.ofReal (laplaceVariation ρ β T) ≤
      ENNReal.ofReal (laplaceVariation μ β T * laplaceVariation ν β T) := by
    rw [laplaceVariation_eq_setIntegral_Ioc_of_singleton_zero β T
        (singleton_zero_totalVariation_of_restrict hρ),
      ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_mul_Ioc _ β T)
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    calc ∫⁻ s in Ioc 0 T, ENNReal.ofReal (Real.exp (-β * s)) ∂ρ.totalVariation
        ≤ ∫⁻ s, ENNReal.ofReal (Real.exp (-β * s)) ∂ρ.totalVariation :=
          lintegral_mono' Measure.restrict_le_self le_rfl
      _ ≤ ∫⁻ s, ENNReal.ofReal (Real.exp (-β * s))
            ∂(μ.totalVariation ∗ ν.totalVariation) :=
          lintegral_mono' hvar_sub le_rfl
      _ = (∫⁻ x, ENNReal.ofReal (Real.exp (-β * x)) ∂μ.totalVariation) *
            (∫⁻ y, ENNReal.ofReal (Real.exp (-β * y)) ∂ν.totalVariation) := hconv
      _ = ENNReal.ofReal (laplaceVariation μ β T) *
            ENNReal.ofReal (laplaceVariation ν β T) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (hint μ hμ).1
              (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
            ← ofReal_integral_eq_lintegral_ofReal (hint ν hν).1
              (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
            (hint μ hμ).2, (hint ν hν).2]
      _ = ENNReal.ofReal (laplaceVariation μ β T * laplaceVariation ν β T) :=
          (ENNReal.ofReal_mul (laplaceVariation_nonneg μ β T)).symm
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (laplaceVariation_nonneg μ β T) (laplaceVariation_nonneg ν β T))).mp h1

/-- Submultiplicative exponential variation bound for iterated convolution powers:
`laplaceVariation (iteratedSignedConvMeasure ν T n) β T ≤
  (laplaceVariation (ν.restrict (Ioc 0 T)) β T) ^ (n + 1)`. -/
theorem laplaceVariation_iteratedSignedConvMeasure_le (ν : SignedMeasure ℝ) (β T : ℝ)
    (n : ℕ) :
    laplaceVariation (iteratedSignedConvMeasure ν T n) β T ≤
      (laplaceVariation (ν.restrict (Ioc 0 T)) β T) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedSignedConvMeasure_succ]
    have hstep := laplaceVariation_signedConvMeasure_le (β := β)
      (restrict_Ioc_iteratedSignedConvMeasure ν T n)
      (restrict_Ioc_iteratedSignedConvMeasure ν T 0)
    rw [iteratedSignedConvMeasure_zero] at hstep
    exact hstep.trans ((mul_le_mul_of_nonneg_right ih (laplaceVariation_nonneg _ β T)).trans_eq
      (by ring))

/-- Exponential total-variation bound for iterated convolution powers on `(0, T]`:
`|(iteratedSignedConvMeasure ν T n)|(univ) ≤
  e^{β T} (laplaceVariation (ν.restrict (Ioc 0 T)) β T)^{n + 1}`. -/
theorem totalVariation_iteratedSignedConvMeasure_le (ν : SignedMeasure ℝ) {β : ℝ}
    (hβ : 0 ≤ β) (T : ℝ) (n : ℕ) :
    (iteratedSignedConvMeasure ν T n).totalVariation.real univ ≤
      Real.exp (β * T) * (laplaceVariation (ν.restrict (Ioc 0 T)) β T) ^ (n + 1) := by
  have hres := restrict_Ioc_iteratedSignedConvMeasure ν T n
  have hmono : (iteratedSignedConvMeasure ν T n).totalVariation.real univ =
      (iteratedSignedConvMeasure ν T n).totalVariation.real (Ioc 0 T) := by
    conv_lhs => rw [← restrict_Ioc_totalVariation_eq_of_restrict hres]
    rw [measureReal_restrict_apply MeasurableSet.univ, univ_inter]
  rw [hmono]
  have hlow : Real.exp (-β * T) *
      (iteratedSignedConvMeasure ν T n).totalVariation.real (Ioc 0 T) ≤
      laplaceVariation (iteratedSignedConvMeasure ν T n) β T := by
    rw [laplaceVariation_eq_setIntegral_Ioc_of_singleton_zero β T
        (singleton_zero_totalVariation_of_restrict hres),
      mul_comm, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
      (integrableOn_exp_neg_mul_Ioc _ β T) measurableSet_Ioc fun s hs ↦
        Real.exp_le_exp.mpr (by nlinarith [hs.2, hβ])
  have hmul := mul_le_mul_of_nonneg_left hlow (Real.exp_pos (β * T)).le
  rw [← mul_assoc, show Real.exp (β * T) * Real.exp (-β * T) = 1 by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero, one_mul] at hmul
  exact hmul.trans (mul_le_mul_of_nonneg_left
    (laplaceVariation_iteratedSignedConvMeasure_le ν β T n) (Real.exp_pos (β * T)).le)

private lemma summable_totalVariation_iteratedSignedConvMeasure (ν : SignedMeasure ℝ) (T : ℝ) :
    Summable fun n : ℕ ↦ (iteratedSignedConvMeasure ν T n).totalVariation.real univ := by
  let ν₀ := ν.restrict (Ioc 0 T)
  have hν₀_res : ν₀.restrict (Ioc 0 T) = ν₀ := by
    simp [ν₀, VectorMeasure.restrict_restrict, measurableSet_Ioc]
  obtain ⟨β, hβ_pos, hβ_lt⟩ := exists_pos_laplaceVariation_lt T
    (singleton_zero_totalVariation_of_restrict hν₀_res) (q := 1 / 2) (by norm_num)
  refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
    (fun n ↦ totalVariation_iteratedSignedConvMeasure_le ν hβ_pos.le T n) ?_
  have hgeom : Summable fun n : ℕ ↦ (laplaceVariation ν₀ β T) ^ n :=
    summable_geometric_of_lt_one (laplaceVariation_nonneg ν₀ β T) (by linarith)
  have hshift : Summable fun n : ℕ ↦ (laplaceVariation ν₀ β T) ^ (n + 1) := by
    simpa [pow_succ'] using hgeom.mul_left (laplaceVariation ν₀ β T)
  simpa [ν₀] using hshift.mul_left (Real.exp (β * T))

private lemma isFiniteMeasure_sum_jordan_part (ν : SignedMeasure ℝ) (T : ℝ)
    (part : JordanDecomposition ℝ → Measure ℝ)
    (hle : ∀ j : JordanDecomposition ℝ, part j ≤ j.posPart + j.negPart) :
    IsFiniteMeasure (Measure.sum fun n ↦
      part (iteratedSignedConvMeasure ν T n).toJordanDecomposition) := by
  constructor; rw [Measure.sum_apply _ MeasurableSet.univ]
  have hbound : ∀ n : ℕ, part (iteratedSignedConvMeasure ν T n).toJordanDecomposition univ ≤
      ENNReal.ofReal ((iteratedSignedConvMeasure ν T n).totalVariation.real univ) := fun n ↦ by
    have h1 := hle (iteratedSignedConvMeasure ν T n).toJordanDecomposition univ
    rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hsum_enn : (∑' n : ℕ, ENNReal.ofReal
      ((iteratedSignedConvMeasure ν T n).totalVariation.real univ)) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg)
      (summable_totalVariation_iteratedSignedConvMeasure ν T)]
    exact ENNReal.ofReal_ne_top
  exact lt_of_le_of_lt (tsum_le_tsum hbound) (lt_top_iff_ne_top.mpr hsum_enn)

/-- Finiteness of the summed Jordan positive parts of the Neumann series
`iteratedSignedConvMeasure ν T n`. -/
theorem isFiniteMeasure_sum_posPart (ν : SignedMeasure ℝ) (T : ℝ) :
    IsFiniteMeasure (Measure.sum fun n ↦
      (iteratedSignedConvMeasure ν T n).toJordanDecomposition.posPart) :=
  isFiniteMeasure_sum_jordan_part ν T JordanDecomposition.posPart
    fun _ ↦ Measure.le_add_right le_rfl

/-- Finiteness of the summed Jordan negative parts of the Neumann series
`iteratedSignedConvMeasure ν T n`. -/
theorem isFiniteMeasure_sum_negPart (ν : SignedMeasure ℝ) (T : ℝ) :
    IsFiniteMeasure (Measure.sum fun n ↦
      (iteratedSignedConvMeasure ν T n).toJordanDecomposition.negPart) :=
  isFiniteMeasure_sum_jordan_part ν T JordanDecomposition.negPart
    fun _ ↦ Measure.le_add_left le_rfl

/-- Finite-horizon signed-measure Volterra resolvent of `μ` on `(0, T]`, solving
`r + (r ∗ μ|_{(0, T]})|_{(0, T]} = -μ|_{(0, T]}` via the Neumann series
`∑_{n ≥ 0} (-μ|_{(0, T]})^{*(n+1)}|_{(0, T]}`. -/
@[expose] def volterraMeasureResolvent (μ : SignedMeasure ℝ) (T : ℝ) : SignedMeasure ℝ :=
  have : IsFiniteMeasure (Measure.sum fun n ↦
      (iteratedSignedConvMeasure (-μ) T n).toJordanDecomposition.posPart) :=
    isFiniteMeasure_sum_posPart (-μ) T
  have : IsFiniteMeasure (Measure.sum fun n ↦
      (iteratedSignedConvMeasure (-μ) T n).toJordanDecomposition.negPart) :=
    isFiniteMeasure_sum_negPart (-μ) T
  (Measure.sum fun n ↦
      (iteratedSignedConvMeasure (-μ) T n).toJordanDecomposition.posPart).toSignedMeasure -
    (Measure.sum fun n ↦
      (iteratedSignedConvMeasure (-μ) T n).toJordanDecomposition.negPart).toSignedMeasure

theorem volterraMeasureResolvent_def (μ : SignedMeasure ℝ) (T : ℝ) :
    volterraMeasureResolvent μ T =
      have : IsFiniteMeasure (Measure.sum fun n ↦
          (iteratedSignedConvMeasure (-μ) T n).toJordanDecomposition.posPart) :=
        isFiniteMeasure_sum_posPart (-μ) T
      have : IsFiniteMeasure (Measure.sum fun n ↦
          (iteratedSignedConvMeasure (-μ) T n).toJordanDecomposition.negPart) :=
        isFiniteMeasure_sum_negPart (-μ) T
      (Measure.sum fun n ↦
          (iteratedSignedConvMeasure (-μ) T n).toJordanDecomposition.posPart).toSignedMeasure -
        (Measure.sum fun n ↦
          (iteratedSignedConvMeasure (-μ) T n).toJordanDecomposition.negPart).toSignedMeasure :=
  rfl

private lemma summable_jordan_real_iterated (ν : SignedMeasure ℝ) (T : ℝ) (E : Set ℝ)
    (part : JordanDecomposition ℝ → Measure ℝ)
    (hle : ∀ j : JordanDecomposition ℝ, part j ≤ j.posPart + j.negPart) :
    Summable fun n : ℕ ↦
      (part (iteratedSignedConvMeasure ν T n).toJordanDecomposition).real E :=
  Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
    (fun _ ↦ ENNReal.toReal_mono (measure_ne_top _ _)
      ((hle _ E).trans (measure_mono (subset_univ _))))
    (summable_totalVariation_iteratedSignedConvMeasure ν T)

private lemma sum_jordan_real_apply (ν : SignedMeasure ℝ) (T : ℝ) {E : Set ℝ}
    (hE : MeasurableSet E) (part : JordanDecomposition ℝ → Measure ℝ)
    (hle : ∀ j : JordanDecomposition ℝ, part j ≤ j.posPart + j.negPart)
    (hfin : IsFiniteMeasure (Measure.sum fun n ↦
      part (iteratedSignedConvMeasure ν T n).toJordanDecomposition)) :
    (Measure.sum fun n ↦ part (iteratedSignedConvMeasure ν T n).toJordanDecomposition).real E =
      ∑' n : ℕ, (part (iteratedSignedConvMeasure ν T n).toJordanDecomposition).real E := by
  have hsum := summable_jordan_real_iterated ν T E part hle
  rw [measureReal_def, Measure.sum_apply _ hE]
  have hcongr : (∑' i : ℕ, part (iteratedSignedConvMeasure ν T i).toJordanDecomposition E) =
      ∑' n : ℕ, ENNReal.ofReal
        ((part (iteratedSignedConvMeasure ν T n).toJordanDecomposition).real E) :=
    tsum_congr fun n ↦ by
      have : IsFiniteMeasure (part (iteratedSignedConvMeasure ν T n).toJordanDecomposition) :=
        ⟨lt_of_le_of_lt (Measure.le_sum (fun m ↦
            part (iteratedSignedConvMeasure ν T m).toJordanDecomposition) n univ)
          hfin.measure_univ_lt_top⟩
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hcongr, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ measureReal_nonneg)]

/-- Setwise Neumann-series evaluation of `volterraMeasureResolvent`:
`volterraMeasureResolvent μ T E = ∑' n, iteratedSignedConvMeasure (-μ) T n E`. -/
@[simp, grind =] theorem volterraMeasureResolvent_apply (μ : SignedMeasure ℝ) (T : ℝ)
    {E : Set ℝ} (hE : MeasurableSet E) :
    volterraMeasureResolvent μ T E = ∑' n : ℕ, iteratedSignedConvMeasure (-μ) T n E := by
  have hp := isFiniteMeasure_sum_posPart (-μ) T
  have hn := isFiniteMeasure_sum_negPart (-μ) T
  rw [volterraMeasureResolvent_def, sub_apply,
    Measure.toSignedMeasure_apply_measurable hE, Measure.toSignedMeasure_apply_measurable hE,
    sum_jordan_real_apply (-μ) T hE _ (fun _ ↦ Measure.le_add_right le_rfl) hp,
    sum_jordan_real_apply (-μ) T hE _ (fun _ ↦ Measure.le_add_left le_rfl) hn,
    ← Summable.tsum_sub
      (summable_jordan_real_iterated (-μ) T E _ fun _ ↦ Measure.le_add_right le_rfl)
      (summable_jordan_real_iterated (-μ) T E _ fun _ ↦ Measure.le_add_left le_rfl)]
  exact tsum_congr fun n ↦
    ((iteratedSignedConvMeasure (-μ) T n).apply_eq_posPart_real_sub_negPart_real hE).symm

/-- Support of `volterraMeasureResolvent μ T` on `(0, T]`. -/
@[simp, grind =] theorem restrict_Ioc_volterraMeasureResolvent (μ : SignedMeasure ℝ) (T : ℝ) :
    (volterraMeasureResolvent μ T).restrict (Ioc 0 T) = volterraMeasureResolvent μ T := by
  ext E hE
  rw [VectorMeasure.restrict_apply _ measurableSet_Ioc hE,
    volterraMeasureResolvent_apply μ T (hE.inter measurableSet_Ioc),
    volterraMeasureResolvent_apply μ T hE]
  refine tsum_congr fun n ↦ ?_
  conv_rhs => rw [← restrict_Ioc_iteratedSignedConvMeasure (-μ) T n]
  rw [VectorMeasure.restrict_apply _ measurableSet_Ioc hE]

theorem restrict_Ioi_volterraMeasureResolvent (μ : SignedMeasure ℝ) (T : ℝ) :
    (volterraMeasureResolvent μ T).restrict (Ioi 0) = volterraMeasureResolvent μ T := by
  rw [← restrict_Ioc_volterraMeasureResolvent μ T,
    VectorMeasure.restrict_restrict _ measurableSet_Ioi measurableSet_Ioc,
    inter_eq_self_of_subset_right Ioc_subset_Ioi_self]

theorem volterraMeasureResolvent_singleton_zero
    (μ : SignedMeasure ℝ) (T : ℝ) : volterraMeasureResolvent μ T {0} = 0 := by
  rw [← restrict_Ioc_volterraMeasureResolvent μ T,
    VectorMeasure.restrict_apply _ measurableSet_Ioc (measurableSet_singleton 0)]; simp

@[simp, grind =] theorem totalVariation_volterraMeasureResolvent_singleton_zero
    (μ : SignedMeasure ℝ) (T : ℝ) : (volterraMeasureResolvent μ T).totalVariation {0} = 0 :=
  singleton_zero_totalVariation_of_restrict (restrict_Ioc_volterraMeasureResolvent μ T)

/-- Neumann-series evaluation of `signedConvFun` against `volterraMeasureResolvent`. -/
theorem signedConvFun_volterraMeasureResolvent {f : ℝ → ℝ} {T C : ℝ}
    (hf_meas : Measurable ((Icc 0 T).domRestrict f)) (hf_bdd : ∀ s ∈ Icc 0 T, |f s| ≤ C)
    (μ : SignedMeasure ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    signedConvFun f (volterraMeasureResolvent μ T) t =
      ∑' n : ℕ, signedConvFun f (iteratedSignedConvMeasure (-μ) T n) t := by
  have hp_fin := isFiniteMeasure_sum_posPart (-μ) T
  have hn_fin := isFiniteMeasure_sum_negPart (-μ) T
  have hsum_part : ∀ (part : JordanDecomposition ℝ → Measure ℝ)
      (hle : ∀ j : JordanDecomposition ℝ, part j ≤ j.posPart + j.negPart),
      Summable fun m ↦ ∫ s in Ioc 0 t, f (t - s)
        ∂part (iteratedSignedConvMeasure (-μ) T m).toJordanDecomposition := fun part hle ↦
    Summable.of_norm_bounded
      ((summable_totalVariation_iteratedSignedConvMeasure (-μ) T).mul_left (max C 0)) fun m ↦ by
        have : IsFiniteMeasure (part (iteratedSignedConvMeasure (-μ) T m).toJordanDecomposition) :=
          ⟨lt_of_le_of_lt (hle _ univ) (measure_lt_top _ _)⟩
        refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun s hs ↦ by
          rw [Real.norm_eq_abs]
          exact (hf_bdd (t - s) ⟨sub_nonneg.mpr hs.2, (sub_le_self t hs.1.le).trans ht.2⟩).trans
            (le_max_left C 0)).trans (mul_le_mul_of_nonneg_left
              (ENNReal.toReal_mono (measure_ne_top _ _)
                ((hle _ (Ioc 0 t)).trans (measure_mono (subset_univ _)))) (le_max_right C 0))
  have heval_part : ∀ (α : ℕ → Measure ℝ), IsFiniteMeasure (Measure.sum α) →
      (∫ s in Ioc 0 t, f (t - s) ∂Measure.sum α) =
        ∑' m : ℕ, ∫ s in Ioc 0 t, f (t - s) ∂α m := fun α _ ↦ by
    rw [← integral_indicator measurableSet_Ioc,
      integral_sum_measure ((integrable_indicator_iff measurableSet_Ioc).mpr
        (integrableOn_sub_of_bdd_Icc hf_meas hf_bdd (Measure.sum α) ht))]
    exact tsum_congr fun m ↦ integral_indicator measurableSet_Ioc
  rw [volterraMeasureResolvent_def, signedConvFun_sub_right hf_meas hf_bdd _ _ ht,
    signedConvFun_toSignedMeasure, signedConvFun_toSignedMeasure,
    heval_part _ hp_fin, heval_part _ hn_fin,
    ← Summable.tsum_sub (hsum_part _ fun _ ↦ Measure.le_add_right le_rfl)
      (hsum_part _ fun _ ↦ Measure.le_add_left le_rfl)]
  exact tsum_congr fun n ↦ (signedConvFun_apply f (iteratedSignedConvMeasure (-μ) T n) t).symm

private lemma measure_sum_conv (α : ℕ → Measure ℝ) (γ : Measure ℝ)
    [IsFiniteMeasure γ] :
    Measure.sum α ∗ γ = Measure.sum fun n ↦ α n ∗ γ := by
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [Measure.lintegral_conv hf, lintegral_sum_measure, lintegral_sum_measure]
  exact tsum_congr fun n ↦ (Measure.lintegral_conv hf).symm

private lemma summable_iteratedSignedConvMeasure_apply (ν : SignedMeasure ℝ) (T : ℝ)
    (E : Set ℝ) : Summable fun n : ℕ ↦ iteratedSignedConvMeasure ν T n E :=
  Summable.of_norm_bounded (summable_totalVariation_iteratedSignedConvMeasure ν T) fun _ ↦
    (SignedMeasure.norm_le_totalVariation _ E).trans
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _)))

/-- **Existence of the finite-horizon signed-measure Volterra resolvent**: for any signed measure
`μ` on `ℝ` and any `T : ℝ`, `volterraMeasureResolvent μ T` solves
`IsVolterraMeasureResolventOn μ (volterraMeasureResolvent μ T) T`. -/
theorem isVolterraMeasureResolventOn_volterraMeasureResolvent (μ : SignedMeasure ℝ) (T : ℝ) :
    IsVolterraMeasureResolventOn μ (volterraMeasureResolvent μ T) T := by
  refine ⟨restrict_Ioc_volterraMeasureResolvent μ T, ?_⟩
  let ν : SignedMeasure ℝ := (-μ).restrict (Ioc 0 T)
  have hν_eq : μ.restrict (Ioc 0 T) = -ν := by simp [ν, VectorMeasure.restrict_neg]
  let αp : ℕ → Measure ℝ := fun n ↦
    (iteratedSignedConvMeasure (-μ) T n).toJordanDecomposition.posPart
  let αn : ℕ → Measure ℝ := fun n ↦
    (iteratedSignedConvMeasure (-μ) T n).toJordanDecomposition.negPart
  have hp_fin : IsFiniteMeasure (Measure.sum αp) := isFiniteMeasure_sum_posPart (-μ) T
  have hn_fin : IsFiniteMeasure (Measure.sum αn) := isFiniteMeasure_sum_negPart (-μ) T
  let gp := ν.toJordanDecomposition.posPart
  let gn := ν.toJordanDecomposition.negPart
  have hsub_conv : signedConvMeasure (volterraMeasureResolvent μ T) ν =
      (((Measure.sum αp ∗ gp) + (Measure.sum αn ∗ gn)).toSignedMeasure -
        ((Measure.sum αp ∗ gn) + (Measure.sum αn ∗ gp)).toSignedMeasure) := by
    rw [volterraMeasureResolvent_def]
    change signedConvMeasure
      ((Measure.sum αp).toSignedMeasure - (Measure.sum αn).toSignedMeasure) ν = _
    rw [signedConvMeasure_sub_left]
    have h_pos : ∀ (A : Measure ℝ) [IsFiniteMeasure A], signedConvMeasure A.toSignedMeasure ν =
        (A ∗ gp).toSignedMeasure - (A ∗ gn).toSignedMeasure := fun A _ ↦ by
      conv_lhs => rw [← SignedMeasure.toSignedMeasure_toJordanDecomposition ν]
      rw [JordanDecomposition.toSignedMeasure, signedConvMeasure_sub_right,
        signedConvMeasure_toSignedMeasure, signedConvMeasure_toSignedMeasure]
    rw [h_pos (Measure.sum αp), h_pos (Measure.sum αn),
      Measure.toSignedMeasure_add, Measure.toSignedMeasure_add]; abel
  ext E hE
  have hmeas_inter : MeasurableSet (E ∩ Ioc 0 T) := hE.inter measurableSet_Ioc
  have htsum_conv : ∀ (α : ℕ → Measure ℝ) (γ : Measure ℝ)
      [IsFiniteMeasure (Measure.sum α)] [IsFiniteMeasure γ],
      Summable (fun n ↦ (α n ∗ γ).real (E ∩ Ioc 0 T)) ∧
        (Measure.sum fun n ↦ α n ∗ γ).real (E ∩ Ioc 0 T) =
          ∑' n, (α n ∗ γ).real (E ∩ Ioc 0 T) := fun α γ hαfin _ ↦ by
    have : IsFiniteMeasure (Measure.sum fun n ↦ α n ∗ γ) := by
      rw [← measure_sum_conv α γ]; infer_instance
    have hsum_r : Summable fun n ↦ (α n ∗ γ).real (E ∩ Ioc 0 T) := ENNReal.summable_toReal
      (by rw [← Measure.sum_apply _ hmeas_inter]; exact measure_ne_top _ _)
    refine ⟨hsum_r, ?_⟩
    rw [measureReal_def, Measure.sum_apply _ hmeas_inter]
    have hc : (∑' n, (α n ∗ γ) (E ∩ Ioc 0 T)) =
        ∑' n, ENNReal.ofReal ((α n ∗ γ).real (E ∩ Ioc 0 T)) := tsum_congr fun n ↦ by
      have : IsFiniteMeasure (α n) :=
        ⟨lt_of_le_of_lt (Measure.le_sum α n univ) hαfin.measure_univ_lt_top⟩
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hc, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_r,
      ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ measureReal_nonneg)]
  have hconv_eval : (signedConvMeasure (volterraMeasureResolvent μ T) ν).restrict (Ioc 0 T) E =
      ∑' n : ℕ, iteratedSignedConvMeasure (-μ) T (n + 1) E := by
    rw [VectorMeasure.restrict_apply _ measurableSet_Ioc hE, hsub_conv, sub_apply,
      Measure.toSignedMeasure_apply_measurable hmeas_inter,
      Measure.toSignedMeasure_apply_measurable hmeas_inter,
      measureReal_add_apply, measureReal_add_apply, measure_sum_conv αp gp,
      measure_sum_conv αn gn, measure_sum_conv αp gn, measure_sum_conv αn gp]
    obtain ⟨hs_pp, he_pp⟩ := htsum_conv αp gp; obtain ⟨hs_nn, he_nn⟩ := htsum_conv αn gn
    obtain ⟨hs_pn, he_pn⟩ := htsum_conv αp gn; obtain ⟨hs_np, he_np⟩ := htsum_conv αn gp
    rw [he_pp, he_nn, he_pn, he_np, ← hs_pp.tsum_add hs_nn, ← hs_pn.tsum_add hs_np,
      ← (hs_pp.add hs_nn).tsum_sub (hs_pn.add hs_np)]
    exact tsum_congr fun n ↦ by
      rw [iteratedSignedConvMeasure_succ, VectorMeasure.restrict_apply _ measurableSet_Ioc hE,
        signedConvMeasure_def, sub_apply, Measure.toSignedMeasure_apply_measurable hmeas_inter,
        Measure.toSignedMeasure_apply_measurable hmeas_inter,
        measureReal_add_apply, measureReal_add_apply]
  rw [add_apply, neg_apply, volterraMeasureResolvent_apply μ T hE, hν_eq,
    signedConvMeasure_neg_right, VectorMeasure.restrict_neg, neg_apply, hconv_eval,
    Summable.tsum_eq_zero_add (summable_iteratedSignedConvMeasure_apply (-μ) T E),
    iteratedSignedConvMeasure_zero]
  simp only [ν, VectorMeasure.restrict_neg, neg_apply, neg_neg]; ring

/-- **Uniqueness of the finite-horizon signed-measure Volterra resolvent**: any two solutions of
`IsVolterraMeasureResolventOn μ · T` are equal. -/
theorem IsVolterraMeasureResolventOn.eq {μ r₁ r₂ : SignedMeasure ℝ} {T : ℝ}
    (hr₁ : IsVolterraMeasureResolventOn μ r₁ T)
    (hr₂ : IsVolterraMeasureResolventOn μ r₂ T) : r₁ = r₂ := by
  let d : SignedMeasure ℝ := r₁ - r₂
  have hd_res : d.restrict (Ioc 0 T) = d := by
    simp [d, VectorMeasure.restrict_sub, hr₁.1, hr₂.1]
  let μ₀ : SignedMeasure ℝ := μ.restrict (Ioc 0 T)
  have hμ₀_res : μ₀.restrict (Ioc 0 T) = μ₀ := by
    simp [μ₀, VectorMeasure.restrict_restrict, measurableSet_Ioc]
  have hd_eq : d = -(signedConvMeasure d μ₀).restrict (Ioc 0 T) := by
    have hsub : (r₁ + (signedConvMeasure r₁ μ₀).restrict (Ioc 0 T)) -
        (r₂ + (signedConvMeasure r₂ μ₀).restrict (Ioc 0 T)) = 0 := by
      rw [hr₁.2, hr₂.2, sub_self]
    have hlin : (signedConvMeasure d μ₀).restrict (Ioc 0 T) =
        (signedConvMeasure r₁ μ₀).restrict (Ioc 0 T) -
          (signedConvMeasure r₂ μ₀).restrict (Ioc 0 T) := by
      simp [d, signedConvMeasure_sub_left, VectorMeasure.restrict_sub]
    ext E hE
    have hE0 := congrArg (fun ν : SignedMeasure ℝ ↦ ν E) hsub
    have hEl := congrArg (fun ν : SignedMeasure ℝ ↦ ν E) hlin
    simp only [sub_apply, add_apply, zero_apply] at hE0 hEl
    simp only [d, sub_apply, neg_apply, hEl]; linarith
  obtain ⟨β, hβ_pos, hβ_lt⟩ := exists_pos_laplaceVariation_lt T
    (singleton_zero_totalVariation_of_restrict hμ₀_res) (q := 1 / 2) (by norm_num)
  have hlap_eq : laplaceVariation d β T =
      laplaceVariation ((signedConvMeasure d μ₀).restrict (Ioc 0 T)) β T := by
    conv_lhs => rw [hd_eq]
    simp [laplaceVariation_def, SignedMeasure.totalVariation_neg]
  have hlap_le :
      laplaceVariation d β T ≤ laplaceVariation d β T * laplaceVariation μ₀ β T :=
    hlap_eq.trans_le (laplaceVariation_signedConvMeasure_le hd_res hμ₀_res)
  have hlap_nn := laplaceVariation_nonneg d β T
  have hlap_zero : laplaceVariation d β T = 0 := by nlinarith
  have htv_zero : d.totalVariation (Ioc 0 T) = 0 := by
    rcases le_or_gt T 0 with hT0 | hT0
    · simp [Ioc_eq_empty (not_lt.mpr hT0)]
    · have hlow : Real.exp (-β * T) * d.totalVariation.real (Ioc 0 T) ≤
          laplaceVariation d β T := by
        rw [laplaceVariation_eq_setIntegral_Ioc_of_singleton_zero β T
            (singleton_zero_totalVariation_of_restrict hd_res),
          mul_comm, ← smul_eq_mul, ← setIntegral_const]
        exact setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
          (integrableOn_exp_neg_mul_Ioc _ β T) measurableSet_Ioc fun s hs ↦
            Real.exp_le_exp.mpr (by nlinarith [hs.2, hβ_pos])
      rw [hlap_zero] at hlow
      exact (ENNReal.toReal_eq_zero_iff _).mp
        (le_antisymm (nonpos_of_mul_nonpos_right hlow (Real.exp_pos _)) measureReal_nonneg)
        |>.resolve_right (measure_ne_top _ _)
  exact sub_eq_zero.mp (by
    ext E hE; change d E = (0 : SignedMeasure ℝ) E
    rw [← hd_res, VectorMeasure.restrict_apply _ measurableSet_Ioc hE, zero_apply]
    exact SignedMeasure.null_of_totalVariation_zero d
      (measure_mono_null inter_subset_right htv_zero))

/-- Uniqueness bridge characterizing `volterraMeasureResolvent μ T`. -/
theorem eq_volterraMeasureResolvent_iff (μ r : SignedMeasure ℝ) (T : ℝ) :
    r = volterraMeasureResolvent μ T ↔ IsVolterraMeasureResolventOn μ r T :=
  ⟨fun h ↦ h ▸ isVolterraMeasureResolventOn_volterraMeasureResolvent μ T,
    fun hr ↦ hr.eq (isVolterraMeasureResolventOn_volterraMeasureResolvent μ T)⟩

/-- Restriction invariance of `volterraMeasureResolvent` in the kernel argument. -/
@[simp] theorem volterraMeasureResolvent_restrict_self (μ : SignedMeasure ℝ) (T : ℝ) :
    volterraMeasureResolvent (μ.restrict (Ioc 0 T)) T = volterraMeasureResolvent μ T := by
  symm; rw [eq_volterraMeasureResolvent_iff]
  simpa [IsVolterraMeasureResolventOn, VectorMeasure.restrict_restrict, measurableSet_Ioc] using
    isVolterraMeasureResolventOn_volterraMeasureResolvent μ T

/-- **Horizon consistency of `volterraMeasureResolvent`**: for `T₁ ≤ T₂`, restricting the
`T₂` resolvent to `(0, T₁]` recovers the `T₁` resolvent. -/
theorem volterraMeasureResolvent_restrict_Ioc
    (μ : SignedMeasure ℝ) {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    (volterraMeasureResolvent μ T₂).restrict (Ioc 0 T₁) =
      volterraMeasureResolvent μ T₁ := by
  rw [eq_volterraMeasureResolvent_iff, isVolterraMeasureResolventOn_iff]
  have hr₂ := isVolterraMeasureResolventOn_volterraMeasureResolvent μ T₂
  have hsub : Ioc 0 T₁ ⊆ Ioc 0 T₂ := Ioc_subset_Ioc_right hT
  refine ⟨by rw [VectorMeasure.restrict_restrict _ measurableSet_Ioc measurableSet_Ioc,
    inter_self], ?_⟩
  have hμ_sub : (μ.restrict (Ioc 0 T₂)).restrict (Ioc 0 T₁) = μ.restrict (Ioc 0 T₁) := by
    rw [VectorMeasure.restrict_restrict _ measurableSet_Ioc measurableSet_Ioc,
      inter_eq_self_of_subset_left hsub]
  have hμ_ioi : (μ.restrict (Ioc 0 T₂)).restrict (Ioi 0) = μ.restrict (Ioc 0 T₂) := by
    rw [VectorMeasure.restrict_restrict _ measurableSet_Ioi measurableSet_Ioc,
      inter_eq_self_of_subset_right Ioc_subset_Ioi_self]
  have hconv_sub : (signedConvMeasure ((volterraMeasureResolvent μ T₂).restrict (Ioc 0 T₁))
        (μ.restrict (Ioc 0 T₁))).restrict (Ioc 0 T₁) =
      ((signedConvMeasure (volterraMeasureResolvent μ T₂)
        (μ.restrict (Ioc 0 T₂))).restrict (Ioc 0 T₂)).restrict (Ioc 0 T₁) := by
    rw [← hμ_sub,
      restrict_Ioc_signedConvMeasure (restrict_Ioi_volterraMeasureResolvent μ T₂) hμ_ioi,
      VectorMeasure.restrict_restrict _ measurableSet_Ioc measurableSet_Ioc,
      inter_eq_self_of_subset_left hsub]
  rw [hconv_sub, ← VectorMeasure.restrict_add, hr₂.2, VectorMeasure.restrict_neg, hμ_sub]

/-- **Two-sided Volterra convolution inversion equivalence**: for bounded Borel functions
`f, g` on `[0, T]`, `g = f + f ∗ μ` on `[0, T]` if and only if
`f = g + g ∗ volterraMeasureResolvent μ T` on `[0, T]`. -/
theorem signedConvFun_volterraMeasureResolvent_inv_iff {f g : ℝ → ℝ} {T Cf Cg : ℝ}
    (hf_meas : Measurable ((Icc 0 T).domRestrict f)) (hf_bdd : ∀ s ∈ Icc 0 T, |f s| ≤ Cf)
    (hg_meas : Measurable ((Icc 0 T).domRestrict g)) (hg_bdd : ∀ s ∈ Icc 0 T, |g s| ≤ Cg)
    (μ : SignedMeasure ℝ) :
    EqOn g (fun t ↦ f t + signedConvFun f μ t) (Icc 0 T) ↔
      EqOn f (fun t ↦ g t + signedConvFun g (volterraMeasureResolvent μ T) t) (Icc 0 T) := by
  let μ₀ : SignedMeasure ℝ := μ.restrict (Ioc 0 T)
  let r : SignedMeasure ℝ := volterraMeasureResolvent μ T
  have hμ₀_ioi : μ₀.restrict (Ioi 0) = μ₀ := by
    rw [VectorMeasure.restrict_restrict _ measurableSet_Ioi measurableSet_Ioc,
      inter_eq_self_of_subset_right Ioc_subset_Ioi_self]
  have hr_ioi : r.restrict (Ioi 0) = r := restrict_Ioi_volterraMeasureResolvent μ T
  have hrel₂ : (signedConvMeasure r μ₀).restrict (Ioc 0 T) = -r - μ₀ := by
    ext E hE
    have h1 := congrArg (fun ν : SignedMeasure ℝ ↦ ν E)
      (isVolterraMeasureResolventOn_volterraMeasureResolvent μ T).2
    simp only [add_apply, neg_apply] at h1; simp only [sub_apply, neg_apply]; linarith
  have hrel₁ : (signedConvMeasure μ₀ r).restrict (Ioc 0 T) = -μ₀ - r := by
    rw [signedConvMeasure_comm, hrel₂]; ext E hE; simp only [sub_apply, neg_apply]; ring
  have hstep : ∀ {u v : ℝ → ℝ} {Cu Cv : ℝ},
      Measurable ((Icc 0 T).domRestrict u) → (∀ s ∈ Icc 0 T, |u s| ≤ Cu) →
      Measurable ((Icc 0 T).domRestrict v) → (∀ s ∈ Icc 0 T, |v s| ≤ Cv) →
      ∀ {α γ : SignedMeasure ℝ}, α.restrict (Ioi 0) = α → γ.restrict (Ioi 0) = γ →
      (signedConvMeasure α γ).restrict (Ioc 0 T) = -α - γ →
      EqOn v (fun t ↦ u t + signedConvFun u α t) (Icc 0 T) →
      EqOn u (fun t ↦ v t + signedConvFun v γ t) (Icc 0 T) :=
    fun {u v _ _} hu_m hu_b hv_m hv_b {α γ} hα hγ hrel huv t ht ↦ by
      have hdiff_eq : signedConvFun (v - u) γ t = signedConvFun (signedConvFun u α) γ t :=
        signedConvFun_congr fun s hs ↦ by simp [Pi.sub_apply, huv ⟨hs.1, hs.2.le.trans ht.2⟩]
      have hdiff_lin := signedConvFun_sub_left hv_m hv_b hu_m hu_b γ ht
      rw [hdiff_eq, signedConvFun_signedConvFun hu_m hu_b hα hγ ht,
        ← signedConvFun_restrict_Ioc u (signedConvMeasure α γ) ht.2, hrel,
        signedConvFun_sub_right hu_m hu_b (-α) γ ht, signedConvFun_neg_right] at hdiff_lin
      have hvt := huv ht; dsimp only at hvt ⊢; linarith
  have hcongr_μ₀ : EqOn (fun t ↦ f t + signedConvFun f μ t)
      (fun t ↦ f t + signedConvFun f μ₀ t) (Icc 0 T) :=
    fun t ht ↦ by simp [μ₀, signedConvFun_restrict_Ioc f μ ht.2]
  exact ⟨fun h ↦
      hstep hf_meas hf_bdd hg_meas hg_bdd hμ₀_ioi hr_ioi hrel₁ (h.trans hcongr_μ₀),
    fun h ↦
      (hstep hg_meas hg_bdd hf_meas hf_bdd hr_ioi hμ₀_ioi hrel₂ h).trans hcongr_μ₀.symm⟩

/-- **Positivity of `volterraMeasureResolvent` for nonpositive kernels**: if `μ ≤ 0` on
measurable subsets of `(0, T]`, then `volterraMeasureResolvent μ T` equals the nonnegative
measure series `(Measure.sum (posPart ∘ iteratedSignedConvMeasure (-μ) T)).toSignedMeasure`. -/
theorem volterraMeasureResolvent_eq_toSignedMeasure_sum_of_neg {μ : SignedMeasure ℝ} {T : ℝ}
    (hμ : ∀ E, MeasurableSet E → E ⊆ Ioc 0 T → μ E ≤ 0) :
    have : IsFiniteMeasure (Measure.sum fun n ↦
        (iteratedSignedConvMeasure (-μ) T n).toJordanDecomposition.posPart) :=
      isFiniteMeasure_sum_posPart (-μ) T
    volterraMeasureResolvent μ T =
      (Measure.sum fun n ↦
        (iteratedSignedConvMeasure (-μ) T n).toJordanDecomposition.posPart).toSignedMeasure := by
  let ν : SignedMeasure ℝ := (-μ).restrict (Ioc 0 T)
  have hν_pos : 0 ≤[univ] ν :=
    VectorMeasure.restrict_le_restrict_of_subset_le _ _ fun A hA _ ↦ by
      change (0 : ℝ) ≤ ν A
      rw [VectorMeasure.restrict_apply _ measurableSet_Ioc hA, neg_apply, neg_nonneg]
      exact hμ _ (hA.inter measurableSet_Ioc) inter_subset_right
  let ρ0 : Measure ℝ := ν.toMeasureOfZeroLE univ MeasurableSet.univ hν_pos
  have hρ0_eq : ν = ρ0.toSignedMeasure := by
    ext A hA; rw [Measure.toSignedMeasure_apply_measurable hA,
      SignedMeasure.toMeasureOfZeroLE_real_apply _ hν_pos MeasurableSet.univ hA, univ_inter]
  have hiter : ∀ n : ℕ, ∃ μn : Measure ℝ, ∃ _ : IsFiniteMeasure μn,
      iteratedSignedConvMeasure (-μ) T n = μn.toSignedMeasure := fun n ↦ by
    induction n with
    | zero => exact ⟨ρ0, inferInstance, hρ0_eq⟩
    | succ n ih =>
      obtain ⟨μn, _, hμn⟩ := ih
      refine ⟨(μn ∗ ρ0).restrict (Ioc 0 T), inferInstance, ?_⟩
      rw [iteratedSignedConvMeasure_succ, hμn, show (-μ).restrict (Ioc 0 T) = ρ0.toSignedMeasure
        from hρ0_eq, signedConvMeasure_toSignedMeasure]
      ext A hA
      rw [VectorMeasure.restrict_apply _ measurableSet_Ioc hA,
        Measure.toSignedMeasure_apply_measurable (hA.inter measurableSet_Ioc),
        Measure.toSignedMeasure_apply_measurable hA, measureReal_restrict_apply hA]
  have hneg_zero : ∀ n, (iteratedSignedConvMeasure (-μ) T n).toJordanDecomposition.negPart = 0 :=
    fun n ↦ by
      obtain ⟨μn, _, hμn⟩ := hiter n
      rw [hμn, SignedMeasure.toJordanDecomposition_eq
        (show μn.toSignedMeasure = JordanDecomposition.toSignedMeasure
          ⟨μn, 0, Measure.MutuallySingular.zero_right⟩ by
          simp [JordanDecomposition.toSignedMeasure])]
  have := isFiniteMeasure_sum_posPart (-μ) T; have := isFiniteMeasure_sum_negPart (-μ) T
  rw [volterraMeasureResolvent_def]; ext E hE
  rw [sub_apply, Measure.toSignedMeasure_apply_measurable hE,
    Measure.toSignedMeasure_apply_measurable hE, show (Measure.sum fun n ↦
      (iteratedSignedConvMeasure (-μ) T n).toJordanDecomposition.negPart) = 0 by simp [hneg_zero]]
  simp

/-- Nonnegative forcing convolved with `volterraMeasureResolvent μ T` stays nonnegative when
`μ ≤ 0` on `(0, T]`. -/
theorem signedConvFun_volterraMeasureResolvent_nonneg_of_neg {f : ℝ → ℝ}
    {μ : SignedMeasure ℝ} {T : ℝ}
    (hμ : ∀ E, MeasurableSet E → E ⊆ Ioc 0 T → μ E ≤ 0) {t : ℝ}
    (hf : ∀ s ∈ Icc 0 t, 0 ≤ f s) :
    0 ≤ signedConvFun f (volterraMeasureResolvent μ T) t := by
  have := isFiniteMeasure_sum_posPart (-μ) T
  rw [volterraMeasureResolvent_eq_toSignedMeasure_sum_of_neg hμ, signedConvFun_toSignedMeasure]
  exact setIntegral_nonneg measurableSet_Ioc fun s hs ↦
    hf (t - s) ⟨sub_nonneg.mpr hs.2, sub_le_self t hs.1.le⟩

/-- **Absolutely continuous $L^1$ renewal density of `volterraMeasureResolvent`**: if
`μ.restrict (Ioc 0 T) ≪ᵥ volume.toENNRealVectorMeasure`, then `volterraMeasureResolvent μ T`
admits an $L^1((0, T])$ Lebesgue density `k : ℝ → ℝ`. -/
theorem exists_withDensityᵥ_volterraMeasureResolvent {μ : SignedMeasure ℝ} {T : ℝ}
    (hμ : μ.restrict (Ioc 0 T) ≪ᵥ volume.toENNRealVectorMeasure) :
    ∃ k : ℝ → ℝ, IntegrableOn k (Ioc 0 T) volume ∧
      volterraMeasureResolvent μ T = (volume.restrict (Ioc 0 T)).withDensityᵥ k := by
  have hν_tv : SignedMeasure.totalVariation ((-μ).restrict (Ioc 0 T)) ≪ volume := by
    rw [VectorMeasure.restrict_neg, SignedMeasure.totalVariation_neg,
      SignedMeasure.absolutelyContinuous_ennreal_iff] at *
    simpa [VectorMeasure.equivMeasure.right_inv] using hμ
  have hiter_tv : ∀ n : ℕ,
      (iteratedSignedConvMeasure (-μ) T n).totalVariation ≪ volume := fun n ↦ by
    induction n with
    | zero => exact hν_tv
    | succ n _ =>
      rw [iteratedSignedConvMeasure_succ]
      let ρ : SignedMeasure ℝ :=
        (signedConvMeasure (iteratedSignedConvMeasure (-μ) T n)
          ((-μ).restrict (Ioc 0 T))).restrict (Ioc 0 T)
      have hle : ρ.totalVariation ≤
          (iteratedSignedConvMeasure (-μ) T n).totalVariation ∗
            SignedMeasure.totalVariation ((-μ).restrict (Ioc 0 T)) := by
        rw [SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_restrict
          measurableSet_Ioc, ← SignedMeasure.totalVariation_eq_variation]
        exact Measure.restrict_le_self.trans (totalVariation_signedConvMeasure_le _ _)
      exact Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦
        le_antisymm ((hle s).trans (Measure.conv_absolutelyContinuous hν_tv hs0).le) bot_le
  let r := volterraMeasureResolvent μ T
  have hr_ac : r ≪ᵥ volume.toENNRealVectorMeasure :=
    VectorMeasure.AbsolutelyContinuous.mk fun E hE hvol0 ↦ by
      rw [Measure.toENNRealVectorMeasure_apply_measurable hE] at hvol0
      rw [volterraMeasureResolvent_apply μ T hE]; convert tsum_zero with n
      exact (iteratedSignedConvMeasure (-μ) T n).null_of_totalVariation_zero (hiter_tv n hvol0)
  let k : ℝ → ℝ := r.rnDeriv volume
  have hk_int : Integrable k volume := SignedMeasure.integrable_rnDeriv r volume
  refine ⟨k, hk_int.integrableOn, ?_⟩
  have hr_eq := SignedMeasure.withDensityᵥ_rnDeriv_eq r volume hr_ac
  have hr_res : r.restrict (Ioc 0 T) = r := restrict_Ioc_volterraMeasureResolvent μ T
  change r = (volume.restrict (Ioc 0 T)).withDensityᵥ k
  conv_lhs => rw [← hr_res, ← hr_eq]
  ext E hE; rw [VectorMeasure.restrict_apply _ measurableSet_Ioc hE,
    withDensityᵥ_apply hk_int (hE.inter measurableSet_Ioc),
    withDensityᵥ_apply hk_int.integrableOn hE, Measure.restrict_restrict hE]

/-- **Positive exponential density witness**: for
`μ = (volume.restrict (Ioc 0 T)).withDensityᵥ (-c)` (`c ∈ ℝ`), evaluating
`volterraMeasureResolvent μ T` on `(0, t]` (`t ∈ [0, T]`) yields
`e^{c t} - 1 = ∫_0^t c e^{c s} ds` (positive for `c > 0`, `t > 0`). -/
theorem volterraMeasureResolvent_exp_neg_eq_volume {T t : ℝ} (c : ℝ) (ht : t ∈ Icc 0 T) :
    volterraMeasureResolvent ((volume.restrict (Ioc 0 T)).withDensityᵥ fun _ ↦ -c) T (Ioc 0 t) =
      Real.exp (c * t) - 1 := by
  let μ : SignedMeasure ℝ := (volume.restrict (Ioc 0 T)).withDensityᵥ fun _ ↦ -c
  let r : SignedMeasure ℝ := volterraMeasureResolvent μ T
  let f : ℝ → ℝ := fun s ↦ Real.exp (c * s)
  have hf_cont : Continuous f := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hf_meas : Measurable ((Icc 0 T).domRestrict f) :=
    hf_cont.measurable.comp measurable_subtypeVal
  have hf_bdd : ∀ s ∈ Icc 0 T, |f s| ≤ Real.exp (|c| * T) := fun s hs ↦ by
    dsimp [f]; rw [Real.abs_exp]; refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul, abs_of_nonneg hs.1]; exact mul_le_mul_of_nonneg_left hs.2 (abs_nonneg c)
  have h1_meas : Measurable ((Icc 0 T).domRestrict (fun _ : ℝ ↦ (1 : ℝ))) := measurable_const
  have h1_bdd : ∀ s ∈ Icc 0 T, |(1 : ℝ)| ≤ 1 := fun _ _ ↦ by norm_num
  have hode : EqOn (fun _ : ℝ ↦ (1 : ℝ)) (fun s ↦ f s + signedConvFun f μ s) (Icc 0 T) := by
    intro s hs; dsimp only
    have hg_int : IntegrableOn (fun _ : ℝ ↦ -c) (Ioc 0 T) volume :=
      integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    rw [signedConvFun_withDensityᵥ_Ioc hf_meas hf_bdd hg_int hs,
      ← intervalIntegral.integral_of_le hs.1]
    have hderiv : ∀ u ∈ uIcc 0 s,
        HasDerivAt (fun u ↦ Real.exp (c * (s - u))) (f (s - u) * -c) u := fun u _ ↦ by
      simpa [f, mul_comm, mul_neg] using
        (((hasDerivAt_const u s).sub (hasDerivAt_id u)).const_mul c).exp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (((hf_cont.comp
      (continuous_const.sub continuous_id)).mul continuous_const).intervalIntegrable 0 s)]
    dsimp [f]; simp
  have hinv := (signedConvFun_volterraMeasureResolvent_inv_iff
    hf_meas hf_bdd h1_meas h1_bdd μ).mp hode ht
  have hone : signedConvFun (fun _ : ℝ ↦ (1 : ℝ)) r t = r (Ioc 0 t) := by
    rw [signedConvFun_apply, setIntegral_const, setIntegral_const, smul_eq_mul, mul_one,
      smul_eq_mul, mul_one, r.apply_eq_posPart_real_sub_negPart_real measurableSet_Ioc]
  dsimp [f] at hinv; linarith [hinv, hone]

/-- **Sharpness of the `{0}`-atomless hypothesis in `tendsto_laplaceVariation_atTop_zero`**:
for `μ = δ₀` on `[0, 1]`, `laplaceVariation μ β 1 = 1` for all `β`, so decay to `0` fails. -/
theorem exists_not_tendsto_laplaceVariation_atTop_zero :
    ∃ (μ : SignedMeasure ℝ) (T : ℝ), 0 ≤ T ∧ μ.totalVariation {0} ≠ 0 ∧
      ¬ Tendsto (fun β ↦ laplaceVariation μ β T) atTop (𝓝 0) := by
  let μ : SignedMeasure ℝ := (Measure.dirac 0).toSignedMeasure
  have htv : μ.totalVariation = Measure.dirac 0 := by
    have hj :
        μ.toJordanDecomposition = ⟨Measure.dirac 0, 0, Measure.MutuallySingular.zero_right⟩ :=
      SignedMeasure.toJordanDecomposition_eq (by simp [μ, JordanDecomposition.toSignedMeasure])
    simp [SignedMeasure.totalVariation, hj]
  refine ⟨μ, 1, zero_le_one, by simp [htv], fun htend ↦ ?_⟩
  have hconst : ∀ β : ℝ, laplaceVariation μ β 1 = 1 := fun β ↦ by
    rw [laplaceVariation_eq_add_setIntegral_Ioc μ β zero_le_one, htv,
      setIntegral_measure_zero _ (by rw [Measure.dirac_apply' _ measurableSet_Ioc]; simp)]
    simp [measureReal_def]
  simp_rw [hconst] at htend; exact zero_ne_one (tendsto_nhds_unique htend tendsto_const_nhds)
end MeasureResolvent
end MeasureTheory

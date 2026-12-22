module

public import PaperLib.MeasureTheory.Function.Lp.Dual
public import PaperLib.Probability.Decision.NeymanPearson
public import Mathlib.Analysis.Normed.Module.WeakDual

import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic

/-!
# Weak-* Compactness and Representation of Randomized Tests on `σ`-Finite Spaces

This module formalizes the weak-* topological compactness and `L^∞` dual representation of the
space of randomized hypothesis tests on an arbitrary `σ`-finite measure space `(X, ν)` (Lehmann and
Romano, *Testing Statistical Hypotheses*, Appendix A.5; Rüschendorf, *Mathematische Statistik*,
Theorems 6.1.4–6.1.5).

Via the isometric isomorphism `MeasureTheory.Lp.dualOneEquivSigmaFinite` between `L^∞(ν)` and
`(L¹(ν))*`, randomized tests `φ : X → [0, 1]` embed into the weak-* unit ball of
`WeakDual ℝ (Lp ℝ 1 ν)` as the convex weak-* closed subset `ProbabilityTheory.weakTestSet ν` of
functionals `T` satisfying `0 ≤ T h ≤ ∫ x, h x ∂ν` for every almost-everywhere nonnegative
`h ∈ L¹(ν)`. Banach–Alaoglu (`WeakDual.isCompact_closedBall`) yields weak-* compactness of both
`weakTestSet ν` and any level-`α` constraint intersection `ProbabilityTheory.weakLevelTestSet`,
while testing against `indicatorConstLp` on finite-measure subsets from `MeasureTheory.spanningSets`
recovers a canonical `ProbabilityTheory.IsRandomizedTest` representative for every element.

## Main declarations

- `ProbabilityTheory.weakTestSet`: the weak-* test set `{T ∈ WeakDual ℝ (Lp ℝ 1 ν) | ∀ h ≥ 0,
  0 ≤ T h ≤ ∫ h ∂ν}`.
- `ProbabilityTheory.isClosed_weakTestSet`, `ProbabilityTheory.convex_weakTestSet`,
  `ProbabilityTheory.norm_le_one_of_mem_weakTestSet`, `ProbabilityTheory.isCompact_weakTestSet`:
  convexity, norm-1 boundedness, weak-* closedness, and weak-* compactness of `weakTestSet ν`.
- `ProbabilityTheory.toWeakTest`, `ProbabilityTheory.toWeakTest_apply`,
  `ProbabilityTheory.toWeakTest_mem_weakTestSet`: embedding randomized tests into `weakTestSet ν`.
- `ProbabilityTheory.exists_isRandomizedTest_of_mem_weakTestSet`: surjectivity of the integral
  pairing from `IsRandomizedTest` onto `weakTestSet ν` for `σ`-finite measures.
- `ProbabilityTheory.weakLevelTestSet`, `ProbabilityTheory.isCompact_weakLevelTestSet`,
  `ProbabilityTheory.convex_weakLevelTestSet`,
  `ProbabilityTheory.exists_isRandomizedTest_max_sInf_weakLevelTestSet`: weak-* compactness of
  level-`α` test sets and existence of maximin tests over indexed families of integrable functions.

## References

* Philipp Ketz, Adam McCloskey, Jan Scherer, *Numerical Analysis of Test Optimality*,
  arXiv:2512.19843 (2025) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace ProbabilityTheory

section WeakTestSet

variable {X : Type*} [MeasurableSpace X]

/-- The weak-* test set in `(L¹(ν))*`: continuous linear functionals `T : WeakDual ℝ (Lp ℝ 1 ν)`
satisfying `0 ≤ T h ≤ ∫ x, h x ∂ν` whenever `h : Lp ℝ 1 ν` is `ν`-almost everywhere nonnegative. -/
def weakTestSet (ν : Measure X) : Set (WeakDual ℝ (Lp ℝ 1 ν)) :=
  {T | ∀ h : Lp ℝ 1 ν, (0 ≤ᵐ[ν] h) → 0 ≤ T h ∧ T h ≤ ∫ x, h x ∂ν}

/-- Definitional unfolding of `ProbabilityTheory.weakTestSet`. -/
theorem weakTestSet_def (ν : Measure X) :
    weakTestSet ν =
      {T : WeakDual ℝ (Lp ℝ 1 ν) | ∀ h : Lp ℝ 1 ν, (0 ≤ᵐ[ν] h) → 0 ≤ T h ∧ T h ≤ ∫ x, h x ∂ν} :=
  by rfl

/-- Membership characterization for `ProbabilityTheory.weakTestSet`. -/
@[simp, grind =]
theorem mem_weakTestSet_iff {ν : Measure X} {T : WeakDual ℝ (Lp ℝ 1 ν)} :
    T ∈ weakTestSet ν ↔ ∀ h : Lp ℝ 1 ν, (0 ≤ᵐ[ν] h) → 0 ≤ T h ∧ T h ≤ ∫ x, h x ∂ν := by
  rfl

/-- The zero functional belongs to `weakTestSet ν`. -/
theorem zero_mem_weakTestSet (ν : Measure X) : (0 : WeakDual ℝ (Lp ℝ 1 ν)) ∈ weakTestSet ν := by
  intro h hh
  exact ⟨le_rfl, integral_nonneg_of_ae hh⟩

/-- `weakTestSet ν` is always nonempty. -/
theorem nonempty_weakTestSet (ν : Measure X) : (weakTestSet ν).Nonempty :=
  ⟨0, zero_mem_weakTestSet ν⟩

/-- `weakTestSet ν` is convex. -/
theorem convex_weakTestSet (ν : Measure X) : Convex ℝ (weakTestSet ν) := by
  intro T₁ hT₁ T₂ hT₂ a b ha hb hab h hh
  have h1 := hT₁ h hh
  have h2 := hT₂ h hh
  change 0 ≤ a * T₁ h + b * T₂ h ∧ a * T₁ h + b * T₂ h ≤ ∫ x, h x ∂ν
  refine ⟨add_nonneg (mul_nonneg ha h1.1) (mul_nonneg hb h2.1), ?_⟩
  calc
    a * T₁ h + b * T₂ h ≤ a * (∫ x, h x ∂ν) + b * (∫ x, h x ∂ν) :=
      add_le_add (mul_le_mul_of_nonneg_left h1.2 ha) (mul_le_mul_of_nonneg_left h2.2 hb)
    _ = (a + b) * ∫ x, h x ∂ν := by ring
    _ = ∫ x, h x ∂ν := by rw [hab, one_mul]

/-- `weakTestSet ν` is weak-* closed in `WeakDual ℝ (Lp ℝ 1 ν)`. -/
theorem isClosed_weakTestSet (ν : Measure X) : IsClosed (weakTestSet ν) := by
  have heq : weakTestSet ν =
      ⋂ (h : {h : Lp ℝ 1 ν // 0 ≤ᵐ[ν] h}),
        {T : WeakDual ℝ (Lp ℝ 1 ν) | 0 ≤ T h.val ∧ T h.val ≤ ∫ x, h.val x ∂ν} := by
    ext T
    simp only [mem_weakTestSet_iff, mem_iInter, mem_ofPred_eq, Subtype.forall]
  rw [heq]
  refine isClosed_iInter fun h ↦ ?_
  have hev : Continuous fun T : WeakDual ℝ (Lp ℝ 1 ν) ↦ T h.val :=
    WeakDual.continuous_eval continuous_id h.val
  exact (isClosed_le continuous_const hev).inter (isClosed_le hev continuous_const)

private lemma lp_eq_posPart_sub_negPart {ν : Measure X} (h : Lp ℝ 1 ν) :
    h = Lp.posPart h - Lp.negPart h := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (Lp.posPart h) (Lp.negPart h), Lp.coeFn_posPart h,
    Lp.coeFn_negPart_eq_max h] with x hsub hp hn
  rw [hsub, Pi.sub_apply, hp, hn]
  rcases le_total (h x) 0 with hx | hx
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]; ring
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]; ring

private lemma lp_posPart_nonneg {ν : Measure X} (h : Lp ℝ 1 ν) : 0 ≤ᵐ[ν] Lp.posPart h := by
  filter_upwards [Lp.coeFn_posPart h] with x hp
  change 0 ≤ (Lp.posPart h : X → ℝ) x
  rw [hp]
  exact le_max_right _ _

private lemma lp_negPart_nonneg {ν : Measure X} (h : Lp ℝ 1 ν) : 0 ≤ᵐ[ν] Lp.negPart h := by
  filter_upwards [Lp.coeFn_negPart_eq_max h] with x hn
  change 0 ≤ (Lp.negPart h : X → ℝ) x
  rw [hn]
  exact le_max_right _ _

private lemma lp_one_integrable {ν : Measure X} (h : Lp ℝ 1 ν) : Integrable h ν :=
  memLp_one_iff_integrable.mp (Lp.memLp h)

private lemma integral_posPart_add_negPart_eq_norm {ν : Measure X} (h : Lp ℝ 1 ν) :
    (∫ x, Lp.posPart h x ∂ν) + (∫ x, Lp.negPart h x ∂ν) = ‖h‖ := by
  rw [← integral_add (lp_one_integrable (Lp.posPart h)) (lp_one_integrable (Lp.negPart h))]
  have hae : (fun x ↦ Lp.posPart h x + Lp.negPart h x) =ᵐ[ν] fun x ↦ ‖h x‖ := by
    filter_upwards [Lp.coeFn_posPart h, Lp.coeFn_negPart_eq_max h] with x hp hn
    rw [hp, hn, Real.norm_eq_abs]
    rcases le_total (h x) 0 with hx | hx
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), abs_of_nonpos hx]; ring
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), abs_of_nonneg hx]; ring
  rw [integral_congr_ae hae, Lp.norm_def,
    eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable h),
    integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable h)]

/-- Every functional in `weakTestSet ν` has operator norm at most `1` as an element of
`StrongDual ℝ (Lp ℝ 1 ν)`. -/
theorem norm_le_one_of_mem_weakTestSet {ν : Measure X} {T : WeakDual ℝ (Lp ℝ 1 ν)}
    (hT : T ∈ weakTestSet ν) : ‖WeakDual.toStrongDual T‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h ↦ ?_
  rw [one_mul, WeakDual.toStrongDual_apply, Real.norm_eq_abs]
  have hp := hT (Lp.posPart h) (lp_posPart_nonneg h)
  have hn := hT (Lp.negPart h) (lp_negPart_nonneg h)
  have hsplit : T h = T (Lp.posPart h) - T (Lp.negPart h) := by
    conv_lhs => rw [lp_eq_posPart_sub_negPart h, map_sub]
  have hnorm_eq := integral_posPart_add_negPart_eq_norm h
  have hpos_le : ∫ x, Lp.posPart h x ∂ν ≤ ‖h‖ := by
    have hnn := integral_nonneg_of_ae (lp_negPart_nonneg h)
    linarith
  have hneg_le : ∫ x, Lp.negPart h x ∂ν ≤ ‖h‖ := by
    have hnn := integral_nonneg_of_ae (lp_posPart_nonneg h)
    linarith
  rw [hsplit, abs_le]
  constructor <;> linarith

/-- **Weak-* compactness of the space of randomized tests**: for any measure `ν`, `weakTestSet ν`
is weak-* compact in `WeakDual ℝ (Lp ℝ 1 ν)`. -/
theorem isCompact_weakTestSet (ν : Measure X) : IsCompact (weakTestSet ν) := by
  have hsub : weakTestSet ν ⊆ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1 := fun T hT ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using norm_le_one_of_mem_weakTestSet hT
  exact (WeakDual.isCompact_closedBall (0 : StrongDual ℝ (Lp ℝ 1 ν)) 1).of_isClosed_subset
    (isClosed_weakTestSet ν) hsub

/-- Every randomized test `φ` (`IsRandomizedTest φ`) belongs to `L^∞(ν)`. -/
theorem memLp_top_of_isRandomizedTest (ν : Measure X) {φ : X → ℝ} (hφ : IsRandomizedTest φ) :
    MemLp φ ∞ ν := by
  refine memLp_top_of_bound hφ.measurable.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hφ.nonneg x)]
  exact hφ.le_one x

/-- Canonical embedding of a randomized test `φ` into `WeakDual ℝ (Lp ℝ 1 ν)` via the integral
pairing `h ↦ ∫ x, φ x * h x ∂ν`. -/
def toWeakTest (ν : Measure X) [SigmaFinite ν] {φ : X → ℝ} (hφ : IsRandomizedTest φ) :
    WeakDual ℝ (Lp ℝ 1 ν) :=
  StrongDual.toWeakDual (Lp.toDual ℝ ν ∞ 1 ((memLp_top_of_isRandomizedTest ν hφ).toLp φ))

/-- Pointwise evaluation of `toWeakTest ν hφ` on `h : Lp ℝ 1 ν` equals `∫ x, φ x * h x ∂ν`. -/
@[simp, grind =]
theorem toWeakTest_apply (ν : Measure X) [SigmaFinite ν] {φ : X → ℝ} (hφ : IsRandomizedTest φ)
    (h : Lp ℝ 1 ν) :
    toWeakTest ν hφ h = ∫ x, φ x * h x ∂ν := by
  change StrongDual.toWeakDual
    (Lp.toDual ℝ ν ∞ 1 ((memLp_top_of_isRandomizedTest ν hφ).toLp φ)) h = _
  rw [StrongDual.toWeakDual_apply, Lp.toDual_apply]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_top_of_isRandomizedTest ν hφ).coeFn_toLp] with x hx
  rw [hx]

/-- Every embedded randomized test `toWeakTest ν hφ` lies in `weakTestSet ν`. -/
theorem toWeakTest_mem_weakTestSet (ν : Measure X) [SigmaFinite ν] {φ : X → ℝ}
    (hφ : IsRandomizedTest φ) :
    toWeakTest ν hφ ∈ weakTestSet ν := by
  intro h hh
  rw [toWeakTest_apply]
  have hint_prod : Integrable (fun x ↦ φ x * h x) ν :=
    (lp_one_integrable h).bdd_mul hφ.measurable.aestronglyMeasurable (Eventually.of_forall
      fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hφ.nonneg x)]; exact hφ.le_one x)
  refine ⟨integral_nonneg_of_ae (hh.mono fun x hx ↦ mul_nonneg (hφ.nonneg x) hx), ?_⟩
  refine integral_mono_ae hint_prod (lp_one_integrable h) (hh.mono fun x hx ↦ ?_)
  exact mul_le_of_le_one_left hx (hφ.le_one x)

/-- Product of a randomized test `φ` with any `ν`-integrable function `g` is `ν`-integrable. -/
theorem integrable_mul_of_isRandomizedTest {ν : Measure X} {φ g : X → ℝ} (hφ : IsRandomizedTest φ)
    (hg : Integrable g ν) : Integrable (fun x ↦ φ x * g x) ν :=
  hg.bdd_mul hφ.measurable.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hφ.nonneg x)]; exact hφ.le_one x)

/-- Integral pairing with a randomized test `φ` agrees with `toWeakTest ν hφ` on `toLp g`. -/
theorem toWeakTest_toLp {ν : Measure X} [SigmaFinite ν] {φ g : X → ℝ} (hφ : IsRandomizedTest φ)
    (hg : Integrable g ν) :
    toWeakTest ν hφ ((memLp_one_iff_integrable.mpr hg).toLp g) = ∫ x, φ x * g x ∂ν := by
  rw [toWeakTest_apply]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr hg)] with x hx
  rw [hx]

private lemma exists_measurable_pos_finite_subset {ν : Measure X} [SigmaFinite ν] {s : Set X}
    (hs_meas : MeasurableSet s) (hs_pos : ν s ≠ 0) :
    ∃ t : Set X, t ⊆ s ∧ MeasurableSet t ∧ 0 < ν t ∧ ν t ≠ ∞ := by
  by_contra! hnone
  have hzero : ∀ n : ℕ, ν (s ∩ spanningSets ν n) = 0 := by
    intro n
    have ht_meas : MeasurableSet (s ∩ spanningSets ν n) :=
      hs_meas.inter (measurableSet_spanningSets ν n)
    have ht_lt : ν (s ∩ spanningSets ν n) < ∞ :=
      (measure_mono Set.inter_subset_right).trans_lt (measure_spanningSets_lt_top ν n)
    have hnot_pos := hnone (s ∩ spanningSets ν n) Set.inter_subset_left ht_meas
    by_contra hne
    exact absurd (hnot_pos (pos_iff_ne_zero.mpr hne)) ht_lt.ne
  have hcover : s = ⋃ n : ℕ, s ∩ spanningSets ν n := by
    rw [← Set.inter_iUnion, iUnion_spanningSets, Set.inter_univ]
  have hs0 : ν s = 0 := by
    rw [hcover]
    exact measure_iUnion_null hzero
  exact hs_pos hs0

/-- **Representation of `weakTestSet ν` by randomized tests**: on a `σ`-finite measure space
`(X, ν)`, every functional `T ∈ weakTestSet ν` is integration against a measurable randomized test
`φ : X → [0, 1]`. -/
theorem exists_isRandomizedTest_of_mem_weakTestSet {ν : Measure X} [SigmaFinite ν]
    {T : WeakDual ℝ (Lp ℝ 1 ν)} (hT : T ∈ weakTestSet ν) :
    ∃ φ : X → ℝ, IsRandomizedTest φ ∧ ∀ h : Lp ℝ 1 ν, T h = ∫ x, φ x * h x ∂ν := by
  set gLp : Lp ℝ ∞ ν := (Lp.dualOneEquivSigmaFinite ℝ ν).symm (WeakDual.toStrongDual T)
  let gm : X → ℝ := (Lp.aestronglyMeasurable gLp).mk (gLp : X → ℝ)
  have hgm_meas : Measurable gm := (Lp.aestronglyMeasurable gLp).stronglyMeasurable_mk.measurable
  have hgm_ae : (gLp : X → ℝ) =ᵐ[ν] gm := (Lp.aestronglyMeasurable gLp).ae_eq_mk
  have hT_int (h : Lp ℝ 1 ν) : T h = ∫ x, gm x * h x ∂ν := by
    have h1 := Lp.integral_dualOneEquivSigmaFinite_symm_mul (WeakDual.toStrongDual T) h
    rw [WeakDual.toStrongDual_apply] at h1
    rw [← h1]
    refine integral_congr_ae ?_
    filter_upwards [hgm_ae] with x hx
    rw [hx]
  have hgm_setIntegral (t : Set X) (ht_meas : MeasurableSet t) (ht_top : ν t ≠ ∞) :
      T (indicatorConstLp 1 ht_meas ht_top (1 : ℝ)) = ∫ x in t, gm x ∂ν := by
    have h1 := Lp.toDual_indicatorConstLp (q' := 1) gLp ht_meas ht_top (1 : ℝ)
    have h2 : Lp.toDual ℝ ν ∞ 1 gLp = WeakDual.toStrongDual T := by
      simp [gLp]
    rw [h2, WeakDual.toStrongDual_apply, mul_one] at h1
    rw [h1]
    refine setIntegral_congr_ae ht_meas (hgm_ae.mono fun x hx _ ↦ hx)
  have hgm_integrableOn (t : Set X) (ht_meas : MeasurableSet t) (ht_top : ν t ≠ ∞) :
      IntegrableOn gm t ν := by
    have h1 : Integrable (fun x ↦ gLp x * indicatorConstLp 1 ht_meas ht_top (1 : ℝ) x) ν :=
      (Lp.memLp gLp).integrable_mul (Lp.memLp (indicatorConstLp 1 ht_meas ht_top (1 : ℝ)))
    have h2 : (fun x ↦ gLp x * indicatorConstLp 1 ht_meas ht_top (1 : ℝ) x) =ᵐ[ν]
        t.indicator gm := by
      filter_upwards [hgm_ae, indicatorConstLp_coeFn (p := 1) (hs := ht_meas) (hμs := ht_top)
        (c := (1 : ℝ))] with x hx1 hx2
      rw [hx1, hx2]
      by_cases hxt : x ∈ t <;> simp [hxt]
    exact (integrable_indicator_iff ht_meas).mp (h1.congr h2)
  have hind_nonneg (t : Set X) (ht_meas : MeasurableSet t) (ht_top : ν t ≠ ∞) :
      0 ≤ᵐ[ν] indicatorConstLp 1 ht_meas ht_top (1 : ℝ) := by
    filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := ht_meas) (hμs := ht_top)
      (c := (1 : ℝ))] with x hx
    change 0 ≤ (indicatorConstLp 1 ht_meas ht_top (1 : ℝ) : X → ℝ) x
    rw [hx]
    by_cases hxt : x ∈ t <;> simp [hxt]
  have hgm_nonneg : ∀ᵐ a ∂ν, (0 : ℝ) ≤ gm a := by
    rw [ae_iff]
    by_contra hne
    have hunion : {a : X | ¬ (0 : ℝ) ≤ gm a} =
        ⋃ n : ℕ, {a : X | gm a ≤ -(1 / ((n : ℝ) + 1))} := by
      ext a
      simp only [mem_ofPred_eq, not_le, mem_iUnion]
      constructor
      · intro ha
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.mpr ha)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    have hne_iUnion : ν (⋃ n : ℕ, {a : X | gm a ≤ -(1 / ((n : ℝ) + 1))}) ≠ 0 := by
      simpa only [← hunion] using hne
    have hex_n : ∃ n : ℕ, ν {a : X | gm a ≤ -(1 / ((n : ℝ) + 1))} ≠ 0 := by
      by_contra! hall
      exact hne_iUnion (measure_iUnion_null hall)
    obtain ⟨n, hn⟩ := hex_n
    set s := {a : X | gm a ≤ -(1 / ((n : ℝ) + 1))}
    have hs_meas : MeasurableSet s := measurableSet_le hgm_meas measurable_const
    obtain ⟨t, hts, ht_meas, ht_pos, ht_top⟩ := exists_measurable_pos_finite_subset hs_meas hn
    have hT0 := (hT _ (hind_nonneg t ht_meas ht_top)).1
    rw [hgm_setIntegral t ht_meas ht_top] at hT0
    have hint_le : ∫ x in t, gm x ∂ν ≤ ∫ _ in t, -(1 / ((n : ℝ) + 1)) ∂ν := by
      refine setIntegral_mono_on (hgm_integrableOn t ht_meas ht_top)
        (integrableOn_const ht_top) ht_meas fun x hx ↦ hts hx
    have hconst : (∫ _ in t, -(1 / ((n : ℝ) + 1)) ∂ν) =
        -(1 / ((n : ℝ) + 1)) * ν.real t := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hreal_pos : 0 < ν.real t := ENNReal.toReal_pos ht_pos.ne' ht_top
    have hneg : -(1 / ((n : ℝ) + 1)) * ν.real t < 0 := by
      have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      nlinarith
    linarith
  have hgm_le_one : ∀ᵐ a ∂ν, gm a ≤ (1 : ℝ) := by
    rw [ae_iff]
    by_contra hne
    have hunion : {a : X | ¬ gm a ≤ (1 : ℝ)} =
        ⋃ n : ℕ, {a : X | 1 + 1 / ((n : ℝ) + 1) ≤ gm a} := by
      ext a
      simp only [mem_ofPred_eq, not_le, mem_iUnion]
      constructor
      · intro ha
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr ha)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    have hne_iUnion : ν (⋃ n : ℕ, {a : X | 1 + 1 / ((n : ℝ) + 1) ≤ gm a}) ≠ 0 := by
      simpa only [← hunion] using hne
    have hex_n : ∃ n : ℕ, ν {a : X | 1 + 1 / ((n : ℝ) + 1) ≤ gm a} ≠ 0 := by
      by_contra! hall
      exact hne_iUnion (measure_iUnion_null hall)
    obtain ⟨n, hn⟩ := hex_n
    set s := {a : X | 1 + 1 / ((n : ℝ) + 1) ≤ gm a}
    have hs_meas : MeasurableSet s := measurableSet_le measurable_const hgm_meas
    obtain ⟨t, hts, ht_meas, ht_pos, ht_top⟩ := exists_measurable_pos_finite_subset hs_meas hn
    have hT1 := (hT _ (hind_nonneg t ht_meas ht_top)).2
    rw [hgm_setIntegral t ht_meas ht_top, integral_indicatorConstLp ht_meas ht_top (1 : ℝ),
      smul_eq_mul, mul_one] at hT1
    have hint_ge : (∫ _ in t, (1 + 1 / ((n : ℝ) + 1) : ℝ) ∂ν) ≤ ∫ x in t, gm x ∂ν := by
      refine setIntegral_mono_on (integrableOn_const ht_top)
        (hgm_integrableOn t ht_meas ht_top) ht_meas fun x hx ↦ hts hx
    have hconst : (∫ _ in t, (1 + 1 / ((n : ℝ) + 1) : ℝ) ∂ν) =
        (1 + 1 / ((n : ℝ) + 1)) * ν.real t := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hreal_pos : 0 < ν.real t := ENNReal.toReal_pos ht_pos.ne' ht_top
    have hgt : ν.real t < (1 + 1 / ((n : ℝ) + 1)) * ν.real t := by
      have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      nlinarith
    linarith
  let φ : X → ℝ := fun x ↦ max 0 (min 1 (gm x))
  have hφ_rand : IsRandomizedTest φ := by
    rw [isRandomizedTest_iff]
    refine ⟨measurable_const.max (measurable_const.min hgm_meas), fun x ↦ ?_⟩
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hφ_ae : φ =ᵐ[ν] gm := by
    filter_upwards [hgm_nonneg, hgm_le_one] with x h0 h1
    change max 0 (min 1 (gm x)) = gm x
    rw [min_eq_right h1, max_eq_right h0]
  refine ⟨φ, hφ_rand, fun h ↦ ?_⟩
  rw [hT_int h]
  refine integral_congr_ae ?_
  filter_upwards [hφ_ae] with x hx
  rw [hx]

end WeakTestSet

section WeakLevelTestSet

variable {X : Type*} [MeasurableSpace X]

/-- The level-`α` weak-* test set `weakLevelTestSet ν H₀ α = {T ∈ weakTestSet ν | ∀ f ∈ H₀,
T f ≤ α}` associated with a null density family `H₀ : Set (Lp ℝ 1 ν)` and level `α ∈ ℝ`. -/
def weakLevelTestSet (ν : Measure X) (H₀ : Set (Lp ℝ 1 ν)) (α : ℝ) :
    Set (WeakDual ℝ (Lp ℝ 1 ν)) :=
  {T ∈ weakTestSet ν | ∀ f ∈ H₀, T f ≤ α}

/-- Definitional unfolding of `ProbabilityTheory.weakLevelTestSet`. -/
theorem weakLevelTestSet_def (ν : Measure X) (H₀ : Set (Lp ℝ 1 ν)) (α : ℝ) :
    weakLevelTestSet ν H₀ α = {T ∈ weakTestSet ν | ∀ f ∈ H₀, T f ≤ α} := by rfl

/-- Membership characterization for `ProbabilityTheory.weakLevelTestSet`. -/
@[simp, grind =]
theorem mem_weakLevelTestSet_iff {ν : Measure X} {H₀ : Set (Lp ℝ 1 ν)} {α : ℝ}
    {T : WeakDual ℝ (Lp ℝ 1 ν)} :
    T ∈ weakLevelTestSet ν H₀ α ↔ T ∈ weakTestSet ν ∧ ∀ f ∈ H₀, T f ≤ α := by rfl

/-- For `α ≥ 0`, the zero functional belongs to `weakLevelTestSet ν H₀ α`. -/
theorem zero_mem_weakLevelTestSet (ν : Measure X) (H₀ : Set (Lp ℝ 1 ν)) {α : ℝ} (hα : 0 ≤ α) :
    (0 : WeakDual ℝ (Lp ℝ 1 ν)) ∈ weakLevelTestSet ν H₀ α :=
  ⟨zero_mem_weakTestSet ν, fun f _ ↦ by
    change (0 : ℝ) ≤ α
    exact hα⟩

/-- `weakLevelTestSet ν H₀ α` is convex. -/
theorem convex_weakLevelTestSet (ν : Measure X) (H₀ : Set (Lp ℝ 1 ν)) (α : ℝ) :
    Convex ℝ (weakLevelTestSet ν H₀ α) := by
  intro T₁ hT₁ T₂ hT₂ a b ha hb hab
  refine ⟨convex_weakTestSet ν hT₁.1 hT₂.1 ha hb hab, fun f hf ↦ ?_⟩
  change a * T₁ f + b * T₂ f ≤ α
  calc
    a * T₁ f + b * T₂ f ≤ a * α + b * α :=
      add_le_add (mul_le_mul_of_nonneg_left (hT₁.2 f hf) ha)
        (mul_le_mul_of_nonneg_left (hT₂.2 f hf) hb)
    _ = (a + b) * α := by ring
    _ = α := by rw [hab, one_mul]

/-- `weakLevelTestSet ν H₀ α` is weak-* closed in `WeakDual ℝ (Lp ℝ 1 ν)`. -/
theorem isClosed_weakLevelTestSet (ν : Measure X) (H₀ : Set (Lp ℝ 1 ν)) (α : ℝ) :
    IsClosed (weakLevelTestSet ν H₀ α) := by
  have heq : weakLevelTestSet ν H₀ α =
      weakTestSet ν ∩ ⋂ f : H₀, {T : WeakDual ℝ (Lp ℝ 1 ν) | T f.val ≤ α} := by
    ext T
    simp only [mem_weakLevelTestSet_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq, Subtype.forall]
  rw [heq]
  exact (isClosed_weakTestSet ν).inter
    (isClosed_iInter fun f ↦
      isClosed_le (WeakDual.continuous_eval continuous_id f.val) continuous_const)

/-- **Weak-* compactness of the level-`α` test set**: `weakLevelTestSet ν H₀ α` is weak-*
compact in `WeakDual ℝ (Lp ℝ 1 ν)`. -/
theorem isCompact_weakLevelTestSet (ν : Measure X) (H₀ : Set (Lp ℝ 1 ν)) (α : ℝ) :
    IsCompact (weakLevelTestSet ν H₀ α) :=
  (isCompact_weakTestSet ν).of_isClosed_subset (isClosed_weakLevelTestSet ν H₀ α)
    (fun _ hT ↦ hT.1)

/-- Continuous linear evaluation on `WeakDual ℝ (Lp ℝ 1 ν)` attains its maximum on
`weakLevelTestSet ν H₀ α` whenever it is nonempty. -/
theorem exists_isMaxOn_weakLevelTestSet_eval {ν : Measure X} {H₀ : Set (Lp ℝ 1 ν)} {α : ℝ}
    (hne : (weakLevelTestSet ν H₀ α).Nonempty) (g : Lp ℝ 1 ν) :
    ∃ TStar ∈ weakLevelTestSet ν H₀ α,
      IsMaxOn (fun T : WeakDual ℝ (Lp ℝ 1 ν) ↦ T g) (weakLevelTestSet ν H₀ α) TStar :=
  (isCompact_weakLevelTestSet ν H₀ α).exists_isMaxOn hne
    (WeakDual.continuous_eval continuous_id g).continuousOn

/-- Upper-semicontinuous infimum attainment on `weakLevelTestSet ν H₀ α`: for any family
`(h₁ : ι → Lp ℝ 1 ν)` and offsets `c : ι → ℝ` over a nonempty index subset `s : Set ι`
whose pointwise infimum is bounded below for each `T ∈ weakLevelTestSet ν H₀ α`, the infimal
objective `T ↦ sInf ((fun i ↦ T (h₁ i) - c i) '' s)` attains its maximum on
`weakLevelTestSet ν H₀ α`. -/
theorem exists_isMaxOn_weakLevelTestSet_sInf {ν : Measure X} {H₀ : Set (Lp ℝ 1 ν)} {α : ℝ}
    (hne : (weakLevelTestSet ν H₀ α).Nonempty) {ι : Type*} {s : Set ι} (hs_ne : s.Nonempty)
    (h₁ : ι → Lp ℝ 1 ν) (c : ι → ℝ)
    (hbdd : ∀ T ∈ weakLevelTestSet ν H₀ α, BddBelow ((fun i ↦ T (h₁ i) - c i) '' s)) :
    ∃ TStar ∈ weakLevelTestSet ν H₀ α,
      IsMaxOn (fun T : WeakDual ℝ (Lp ℝ 1 ν) ↦ sInf ((fun i ↦ T (h₁ i) - c i) '' s))
        (weakLevelTestSet ν H₀ α) TStar := by
  have husc : UpperSemicontinuousOn
      (fun T : WeakDual ℝ (Lp ℝ 1 ν) ↦ sInf ((fun i ↦ T (h₁ i) - c i) '' s))
      (weakLevelTestSet ν H₀ α) := by
    intro T _ y hy
    obtain ⟨i₀, hi₀, hi₀_lt⟩ : ∃ i₀ ∈ s, T (h₁ i₀) - c i₀ < y := by
      by_contra! hall
      have hle : y ≤ sInf ((fun i ↦ T (h₁ i) - c i) '' s) := by
        refine le_csInf (hs_ne.image _) ?_
        rintro _ ⟨i, hi, rfl⟩
        exact hall i hi
      linarith
    have hcont : Continuous (fun S : WeakDual ℝ (Lp ℝ 1 ν) ↦ S (h₁ i₀) - c i₀) :=
      (WeakDual.continuous_eval continuous_id (h₁ i₀)).sub continuous_const
    have hnhds : {S : WeakDual ℝ (Lp ℝ 1 ν) | S (h₁ i₀) - c i₀ < y} ∈ 𝓝 T :=
      (isOpen_lt hcont continuous_const).mem_nhds hi₀_lt
    filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with S hS_lt hS_mem
    exact (csInf_le (hbdd S hS_mem) ⟨i₀, hi₀, rfl⟩).trans_lt hS_lt
  exact husc.exists_isMaxOn hne (isCompact_weakLevelTestSet ν H₀ α)

/-- **Randomized-test maximin existence**: on a `σ`-finite measure space `(X, ν)` with level
`α` admitting a nonempty level-`α` weak-* test set, any infimal objective
`φ ↦ sInf ((fun i ↦ ∫ x, φ x * (h₁ i) x ∂ν - c i) '' s)` attains its supremum at an actual
`IsRandomizedTest` function `φStar`. -/
theorem exists_isRandomizedTest_max_sInf_weakLevelTestSet {ν : Measure X} [SigmaFinite ν]
    {H₀ : Set (Lp ℝ 1 ν)} {α : ℝ} (hne : (weakLevelTestSet ν H₀ α).Nonempty)
    {ι : Type*} {s : Set ι} (hs_ne : s.Nonempty) (h₁ : ι → Lp ℝ 1 ν) (c : ι → ℝ)
    (hbdd : ∀ T ∈ weakLevelTestSet ν H₀ α, BddBelow ((fun i ↦ T (h₁ i) - c i) '' s)) :
    ∃ φStar : X → ℝ, IsRandomizedTest φStar ∧
      (∀ f ∈ H₀, ∫ x, φStar x * f x ∂ν ≤ α) ∧
      ∀ φ : X → ℝ, IsRandomizedTest φ → (∀ f ∈ H₀, ∫ x, φ x * f x ∂ν ≤ α) →
        sInf ((fun i ↦ ∫ x, φ x * (h₁ i) x ∂ν - c i) '' s) ≤
          sInf ((fun i ↦ ∫ x, φStar x * (h₁ i) x ∂ν - c i) '' s) := by
  obtain ⟨TStar, hTStar_mem, hTStar_max⟩ :=
    exists_isMaxOn_weakLevelTestSet_sInf hne hs_ne h₁ c hbdd
  obtain ⟨φStar, hφStar_rand, hφStar_eq⟩ :=
    exists_isRandomizedTest_of_mem_weakTestSet hTStar_mem.1
  refine ⟨φStar, hφStar_rand, fun f hf ↦ ?_, fun φ hφ hφ_le ↦ ?_⟩
  · rw [← hφStar_eq f]
    exact hTStar_mem.2 f hf
  · have hTφ_mem : toWeakTest ν hφ ∈ weakLevelTestSet ν H₀ α :=
      ⟨toWeakTest_mem_weakTestSet ν hφ, fun f hf ↦ by rw [toWeakTest_apply]; exact hφ_le f hf⟩
    have hmax := hTStar_max hTφ_mem
    change sInf ((fun i ↦ toWeakTest ν hφ (h₁ i) - c i) '' s) ≤
      sInf ((fun i ↦ TStar (h₁ i) - c i) '' s) at hmax
    have h_lhs : (fun i ↦ toWeakTest ν hφ (h₁ i) - c i) =
        fun i ↦ ∫ x, φ x * (h₁ i) x ∂ν - c i := by
      ext i; rw [toWeakTest_apply]
    have h_rhs : (fun i ↦ TStar (h₁ i) - c i) =
        fun i ↦ ∫ x, φStar x * (h₁ i) x ∂ν - c i := by
      ext i; rw [hφStar_eq (h₁ i)]
    rw [h_lhs, h_rhs] at hmax
    exact hmax

end WeakLevelTestSet

section Witnesses

private noncomputable def uniformBoolTestMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

private lemma isProbabilityMeasure_uniformBoolTestMeasure :
    IsProbabilityMeasure uniformBoolTestMeasure := by
  refine ⟨?_⟩
  simp only [uniformBoolTestMeasure, FunLike.coe_add, Pi.add_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, smul_eq_mul, mul_one,
    one_div]
  exact ENNReal.inv_two_add_inv_two

private lemma integral_uniformBoolTestMeasure (g : Bool → ℝ) :
    ∫ b, g b ∂uniformBoolTestMeasure = (g false + g true) / 2 := by
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := by
    refine ⟨?_⟩; simp
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := by
    refine ⟨?_⟩; simp
  rw [uniformBoolTestMeasure,
    integral_add_measure (Integrable.of_finite) (Integrable.of_finite),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp only [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- Positive nontrivial witness on `Bool` for `weakTestSet`: there exists a probability measure
`ν` on `Bool` and a nonzero functional `T ∈ weakTestSet ν`. -/
theorem exists_weakTestSet_bool :
    ∃ (ν : Measure Bool) (T : WeakDual ℝ (Lp ℝ 1 ν)),
      IsProbabilityMeasure ν ∧ T ∈ weakTestSet ν ∧ T ≠ 0 := by
  have hprob : IsProbabilityMeasure uniformBoolTestMeasure :=
    isProbabilityMeasure_uniformBoolTestMeasure
  let φ : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hφ : IsRandomizedTest φ := by
    rw [isRandomizedTest_iff]
    exact ⟨.of_discrete, fun b ↦ by cases b <;> simp [φ]⟩
  refine ⟨uniformBoolTestMeasure, toWeakTest uniformBoolTestMeasure hφ, hprob,
    toWeakTest_mem_weakTestSet uniformBoolTestMeasure hφ, fun hzero ↦ ?_⟩
  let h1 : Lp ℝ 1 uniformBoolTestMeasure :=
    (memLp_const (1 : ℝ)).toLp (fun _ : Bool ↦ 1)
  have h_eval := congrArg (fun T : WeakDual ℝ (Lp ℝ 1 uniformBoolTestMeasure) ↦ T h1) hzero
  have h0 : (0 : WeakDual ℝ (Lp ℝ 1 uniformBoolTestMeasure)) h1 = 0 := rfl
  rw [toWeakTest_apply, h0] at h_eval
  have hae : (fun x : Bool ↦ φ x * (h1 : Bool → ℝ) x) =ᵐ[uniformBoolTestMeasure] φ := by
    filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp] with b hb
    rw [hb, mul_one]
  rw [integral_congr_ae hae, integral_uniformBoolTestMeasure] at h_eval
  norm_num [φ] at h_eval

/-- Negative nontrivial witness on `Bool`: there exists a probability measure `ν` on `Bool` and a
functional `T` outside `weakTestSet ν`. -/
theorem exists_not_weakTestSet_bool :
    ∃ (ν : Measure Bool) (T : WeakDual ℝ (Lp ℝ 1 ν)),
      IsProbabilityMeasure ν ∧ T ∉ weakTestSet ν := by
  have hprob : IsProbabilityMeasure uniformBoolTestMeasure :=
    isProbabilityMeasure_uniformBoolTestMeasure
  let T₁ : WeakDual ℝ (Lp ℝ 1 uniformBoolTestMeasure) :=
    toWeakTest uniformBoolTestMeasure (isRandomizedTest_const ⟨zero_le_one, le_rfl⟩)
  refine ⟨uniformBoolTestMeasure, (2 : ℝ) • T₁, hprob, fun hmem ↦ ?_⟩
  let h1 : Lp ℝ 1 uniformBoolTestMeasure :=
    (memLp_const (1 : ℝ)).toLp (fun _ : Bool ↦ 1)
  have hh_nonneg : 0 ≤ᵐ[uniformBoolTestMeasure] h1 := by
    filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp] with b hb
    change 0 ≤ (h1 : Bool → ℝ) b
    rw [hb]; exact zero_le_one
  have hle := (hmem h1 hh_nonneg).2
  have h1_int : ∫ b, (h1 : Bool → ℝ) b ∂uniformBoolTestMeasure = 1 := by
    have hae : (fun b : Bool ↦ (h1 : Bool → ℝ) b) =ᵐ[uniformBoolTestMeasure] fun _ ↦ 1 :=
      (memLp_const (1 : ℝ)).coeFn_toLp
    rw [integral_congr_ae hae, integral_uniformBoolTestMeasure]
    norm_num
  have hT₁_val : T₁ h1 = 1 := by
    rw [toWeakTest_apply]
    have hae : (fun b : Bool ↦ (1 : ℝ) * (h1 : Bool → ℝ) b) =ᵐ[uniformBoolTestMeasure]
        fun _ ↦ 1 := by
      filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp] with b hb
      rw [one_mul, hb]
    change ∫ b, (1 : ℝ) * (h1 : Bool → ℝ) b ∂uniformBoolTestMeasure = 1
    rw [integral_congr_ae hae, integral_uniformBoolTestMeasure]
    norm_num
  have hT_val : ((2 : ℝ) • T₁) h1 = 2 := by
    change 2 * T₁ h1 = 2
    rw [hT₁_val, mul_one]
  linarith

/-- Non-vacuous maximin attainment witness on `Bool` for
`exists_isRandomizedTest_max_sInf_weakLevelTestSet`. -/
theorem exists_weakLevelTestSet_max_bool :
    ∃ (ν : Measure Bool), ∃ (_ : IsProbabilityMeasure ν),
      let h₀ : Lp ℝ 1 ν := (memLp_const (1 : ℝ)).toLp (fun _ : Bool ↦ 1)
      ∃ φStar : Bool → ℝ, IsRandomizedTest φStar ∧
        ∫ x, φStar x * h₀ x ∂ν ≤ 1 / 2 ∧
        ∀ φ : Bool → ℝ, IsRandomizedTest φ → ∫ x, φ x * h₀ x ∂ν ≤ 1 / 2 →
          ∫ x, φ x * h₀ x ∂ν ≤ ∫ x, φStar x * h₀ x ∂ν := by
  have hprob : IsProbabilityMeasure uniformBoolTestMeasure :=
    isProbabilityMeasure_uniformBoolTestMeasure
  let ν := uniformBoolTestMeasure
  let h₀ : Lp ℝ 1 ν := (memLp_const (1 : ℝ)).toLp (fun _ : Bool ↦ 1)
  have hne : (weakLevelTestSet ν {h₀} (1 / 2)).Nonempty :=
    ⟨0, zero_mem_weakLevelTestSet ν {h₀} (by norm_num)⟩
  have hbdd : ∀ T ∈ weakLevelTestSet ν {h₀} (1 / 2),
      BddBelow ((fun _ : Unit ↦ T h₀ - 0) '' Set.univ) := fun T _ ↦
    ⟨T h₀, by rintro _ ⟨_, _, rfl⟩; simp⟩
  obtain ⟨φStar, hφStar_rand, hφStar_le, hφStar_max⟩ :=
    exists_isRandomizedTest_max_sInf_weakLevelTestSet hne Set.univ_nonempty
      (fun _ : Unit ↦ h₀) (fun _ : Unit ↦ (0 : ℝ)) hbdd
  refine ⟨ν, hprob, φStar, hφStar_rand, hφStar_le h₀ rfl, fun φ hφ hφ_le ↦ ?_⟩
  have hmax := hφStar_max φ hφ fun f hf ↦ by
    rw [mem_singleton_iff.mp hf]
    exact hφ_le
  simpa only [image_univ, range_const, csInf_singleton, sub_zero] using hmax

end Witnesses

end ProbabilityTheory

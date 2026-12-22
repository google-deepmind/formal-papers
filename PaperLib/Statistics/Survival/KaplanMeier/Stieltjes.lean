module

public import PaperLib.Statistics.Survival.Defs
public import PaperLib.Statistics.Survival.KaplanMeier.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance

/-!
# Kaplan–Meier Stieltjes Measures, Sample RMST, Truncated IBP, and Measurability

Finite-sample Stieltjes distribution function (`kaplanMeierCdf`), jump masses (`kaplanMeierJump`),
weighted-Dirac Stieltjes measure representation (`measure_kaplanMeierCdf`), sample restricted mean
survival time (`kaplanMeierRmst`), truncated integration-by-parts identities for both sample
Kaplan–Meier curves and general Borel probability laws on `ℝ`, second-moment / variance formulas
for truncated survival variables, joint measurability of sample Kaplan–Meier functionals, and the
distribution of minima of independent real random variables.

## Main declarations

- `ProbabilityTheory.kaplanMeierCdf`, `ProbabilityTheory.kaplanMeierJump`: finite-sample
  Kaplan–Meier cumulative distribution `StieltjesFunction` and its jump mass at each threshold.
- `ProbabilityTheory.measure_kaplanMeierCdf`, `ProbabilityTheory.integrable_kaplanMeierCdf`,
  `ProbabilityTheory.integral_kaplanMeierCdf`, `ProbabilityTheory.setIntegral_kaplanMeierCdf`:
  decomposition of the Kaplan–Meier Stieltjes measure as a finite sum of weighted Dirac masses over
  `eventTimeFinset` and resulting integral identities.
- `ProbabilityTheory.kaplanMeierRmst`: finite-sample restricted mean survival time
  $\int_{(0, a]} \hat S(x)\,dx$, together with truncated first-moment integration-by-parts
  identities (`setIntegral_id_Ioc_kaplanMeierCdf`, `setIntegral_id_Icc_kaplanMeierCdf`,
  `kaplanMeierRmst_eq_setIntegral_id_Icc_add`).
- `ProbabilityTheory.setIntegral_id_Icc_eq_add_rmst`,
  `ProbabilityTheory.setIntegral_id_Ioc_eq_add_rmst`,
  `ProbabilityTheory.integral_min_const_eq_rmst`,
  `ProbabilityTheory.integral_min_const_sq_eq_two_mul_setIntegral_mul_survivalFun`,
  `ProbabilityTheory.variance_min_const_eq`: population truncated integration-by-parts,
  Royston–Parmar second-moment identity, and truncated variance identity for laws on `[0, ∞)`.
- `ProbabilityTheory.measurable_kaplanMeier`, `ProbabilityTheory.measurable_kaplanMeier_uncurry`,
  `ProbabilityTheory.measurable_kaplanMeierCdf_apply`,
  `ProbabilityTheory.measurable_integral_kaplanMeierCdf`,
  `ProbabilityTheory.measurable_kaplanMeierRmst`: measurability of sample Kaplan–Meier estimators
  and Stieltjes/RMST integrals under measurable sampling.
- `ProbabilityTheory.survivalFun_map_min_prod`, `ProbabilityTheory.cdf_map_min_prod`,
  `ProbabilityTheory.hasLaw_min_of_indepFun`: survival, CDF, and law of independent bivariate
  minima.

## References

* Taiki Miyagawa, Akinori F. Ebihara, *Accurate Evaluation of Quickest Changepoint Detectors via
  Non-parametric Survival Analysis*, arXiv:2605.18798 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Kaplan–Meier CDF, jump masses, and Stieltjes measure -/

section KaplanMeierStieltjes

variable {ι : Type*} [Fintype ι]

/-- The Kaplan–Meier cumulative distribution function $\hat F(x) = 1 - \hat S(x)$, bundled as a
monotone right-continuous `StieltjesFunction` on `ℝ`. -/
noncomputable def kaplanMeierCdf (t : ι → ℝ) (δ : ι → Bool) : StieltjesFunction ℝ where
  toFun x := 1 - kaplanMeier t δ x
  mono' _ _ h := sub_le_sub_left (antitone_kaplanMeier t δ h) 1
  right_continuous' x := continuousWithinAt_const.sub (rightContinuous_kaplanMeier t δ x)

/-- Pointwise evaluation of `kaplanMeierCdf`. -/
@[simp, grind =]
theorem kaplanMeierCdf_apply (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    kaplanMeierCdf t δ x = 1 - kaplanMeier t δ x := by
  rfl

/-- Unapplied function coercion of `kaplanMeierCdf`. -/
theorem coe_kaplanMeierCdf (t : ι → ℝ) (δ : ι → Bool) :
    ⇑(kaplanMeierCdf t δ) = fun x ↦ 1 - kaplanMeier t δ x := by
  rfl

/-- Values of `kaplanMeierCdf` are nonnegative. -/
theorem kaplanMeierCdf_nonneg (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    0 ≤ kaplanMeierCdf t δ x := by
  simp [kaplanMeier_le_one]

/-- Values of `kaplanMeierCdf` are bounded above by `1`. -/
theorem kaplanMeierCdf_le_one (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    kaplanMeierCdf t δ x ≤ 1 := by
  simp [kaplanMeier_nonneg]

/-- Reindexing invariance of `kaplanMeierCdf`. -/
theorem kaplanMeierCdf_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι)
    (t : ι → ℝ) (δ : ι → Bool) :
    kaplanMeierCdf (t ∘ e) (δ ∘ e) = kaplanMeierCdf t δ := by
  ext x
  simp [kaplanMeier_comp_equiv]

/-- Jump mass $\Delta \hat F(u) = \hat S(u-) - \hat S(u)$ of the Kaplan–Meier estimator at `u`. -/
noncomputable def kaplanMeierJump (t : ι → ℝ) (δ : ι → Bool) (u : ℝ) : ℝ :=
  leftLim (kaplanMeier t δ) u - kaplanMeier t δ u

/-- Definitional expansion of `kaplanMeierJump`. -/
theorem kaplanMeierJump_def (t : ι → ℝ) (δ : ι → Bool) (u : ℝ) :
    kaplanMeierJump t δ u = leftLim (kaplanMeier t δ) u - kaplanMeier t δ u := by
  rfl

/-- Multiplicative representation $\Delta \hat F(u) = \hat S(u-) \cdot d(u) / Y(u)$ of the
Kaplan–Meier jump mass. -/
theorem kaplanMeierJump_eq_mul_div (t : ι → ℝ) (δ : ι → Bool) (u : ℝ) :
    kaplanMeierJump t δ u =
      leftLim (kaplanMeier t δ) u * ((eventCountAt t δ u : ℝ) / (atRiskCount t u : ℝ)) := by
  rw [kaplanMeierJump_def, kaplanMeier_eq_leftLim_mul]
  ring

private lemma leftLim_kaplanMeier_nonneg (t : ι → ℝ) (δ : ι → Bool) (u : ℝ) :
    0 ≤ leftLim (kaplanMeier t δ) u := by
  rw [leftLim_kaplanMeier]
  exact Finset.prod_nonneg fun v _ ↦
    sub_nonneg.mpr (eventCountAt_div_atRiskCount_le_one t δ v)

/-- Every Kaplan–Meier jump mass is nonnegative. -/
theorem kaplanMeierJump_nonneg (t : ι → ℝ) (δ : ι → Bool) (u : ℝ) :
    0 ≤ kaplanMeierJump t δ u := by
  rw [kaplanMeierJump_eq_mul_div]
  exact mul_nonneg (leftLim_kaplanMeier_nonneg t δ u)
    (eventCountAt_div_atRiskCount_nonneg t δ u)

/-- Outside `eventTimeFinset t δ`, the Kaplan–Meier jump mass vanishes. -/
theorem kaplanMeierJump_eq_zero_of_notMem_eventTimeFinset {t : ι → ℝ} {δ : ι → Bool} {u : ℝ}
    (hu : u ∉ eventTimeFinset t δ) : kaplanMeierJump t δ u = 0 := by
  rw [kaplanMeierJump_eq_mul_div, eventCountAt_eq_zero_of_notMem_eventTimeFinset hu]
  simp

/-- Reindexing invariance of `kaplanMeierJump`. -/
theorem kaplanMeierJump_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι)
    (t : ι → ℝ) (δ : ι → Bool) (u : ℝ) :
    kaplanMeierJump (t ∘ e) (δ ∘ e) u = kaplanMeierJump t δ u := by
  have hkm : kaplanMeier (t ∘ e) (δ ∘ e) = kaplanMeier t δ := by
    ext x
    exact kaplanMeier_comp_equiv e t δ x
  simp [kaplanMeierJump_def, hkm]

private lemma sum_kaplanMeierJump_Iic_aux (t : ι → ℝ) (δ : ι → Bool) :
    ∀ k : ℕ, ∀ x : ℝ, ((eventTimeFinset t δ).filter (· ≤ x)).card = k →
      ∑ u ∈ (eventTimeFinset t δ).filter (· ≤ x), kaplanMeierJump t δ u =
        kaplanMeierCdf t δ x
  | 0, x, hk => by
    have hempty : (eventTimeFinset t δ).filter (· ≤ x) = ∅ := Finset.card_eq_zero.mp hk
    rw [hempty, Finset.sum_empty, kaplanMeierCdf_apply,
      kaplanMeier_eq_one_of_filter_eq_empty hempty, sub_self]
  | k + 1, x, hk => by
    set S := (eventTimeFinset t δ).filter (· ≤ x)
    have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    let m := S.max' hS
    have hmS : m ∈ S := Finset.max'_mem S hS
    have hm_le_x : m ≤ x := (Finset.mem_filter.mp hmS).2
    have hS_eq_m : S = (eventTimeFinset t δ).filter (· ≤ m) := by
      ext u
      simp only [S, Finset.mem_filter]
      exact ⟨fun hu ↦ ⟨hu.1, Finset.le_max' S u (Finset.mem_filter.mpr hu)⟩,
        fun hu ↦ ⟨hu.1, hu.2.trans hm_le_x⟩⟩
    have hkm_x : kaplanMeier t δ x = kaplanMeier t δ m := by
      rw [kaplanMeier_def, kaplanMeier_def, ← hS_eq_m]
    have herase_eq_lt : S.erase m = (eventTimeFinset t δ).filter (· < m) := by
      ext u
      simp only [S, Finset.mem_erase, Finset.mem_filter]
      exact ⟨fun ⟨hne, huE, hux⟩ ↦
          ⟨huE, lt_of_le_of_ne (Finset.le_max' S u (Finset.mem_filter.mpr ⟨huE, hux⟩)) hne⟩,
        fun ⟨huE, hum⟩ ↦ ⟨hum.ne, huE, hum.le.trans hm_le_x⟩⟩
    rw [← Finset.add_sum_erase S _ hmS]
    by_cases hS' : (S.erase m).Nonempty
    · let m' := (S.erase m).max' hS'
      have hm' : m' ∈ S.erase m := Finset.max'_mem (S.erase m) hS'
      have hm'_lt : m' ∈ (eventTimeFinset t δ).filter (· < m) := by
        rwa [← herase_eq_lt]
      have hm'_lt_m : m' < m := (Finset.mem_filter.mp hm'_lt).2
      have herase_eq_m' : S.erase m = (eventTimeFinset t δ).filter (· ≤ m') := by
        ext u
        simp only [herase_eq_lt, Finset.mem_filter]
        exact ⟨fun hu ↦
            ⟨hu.1, Finset.le_max' (S.erase m) u (herase_eq_lt ▸ Finset.mem_filter.mpr hu)⟩,
          fun hu ↦ ⟨hu.1, hu.2.trans_lt hm'_lt_m⟩⟩
      have hcard' : ((eventTimeFinset t δ).filter (· ≤ m')).card = k := by
        rw [← herase_eq_m', Finset.card_erase_of_mem hmS, hk]
        rfl
      have hleft : leftLim (kaplanMeier t δ) m = kaplanMeier t δ m' := by
        rw [leftLim_kaplanMeier, kaplanMeier_def, ← herase_eq_lt, herase_eq_m']
      rw [herase_eq_m', sum_kaplanMeierJump_Iic_aux t δ k m' hcard',
        kaplanMeierJump_def, hleft, kaplanMeierCdf_apply, kaplanMeierCdf_apply, hkm_x]
      ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hS'
      have hlt_empty : (eventTimeFinset t δ).filter (· < m) = ∅ := by
        rw [← herase_eq_lt, hS']
      have hleft : leftLim (kaplanMeier t δ) m = 1 := by
        rw [leftLim_kaplanMeier, hlt_empty, Finset.prod_empty]
      rw [hS', Finset.sum_empty, add_zero, kaplanMeierJump_def, hleft, kaplanMeierCdf_apply, hkm_x]

/-- Cumulative sum of Kaplan–Meier jump masses up to `x` equals `kaplanMeierCdf t δ x`. -/
theorem sum_kaplanMeierJump_Iic (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    ∑ u ∈ (eventTimeFinset t δ).filter (· ≤ x), kaplanMeierJump t δ u =
      kaplanMeierCdf t δ x :=
  sum_kaplanMeierJump_Iic_aux t δ _ x rfl

/-- Sum of Kaplan–Meier jump masses over `(a, b]` equals the increment of `kaplanMeierCdf`. -/
theorem sum_kaplanMeierJump_Ioc (t : ι → ℝ) (δ : ι → Bool) {a b : ℝ} (hab : a ≤ b) :
    ∑ u ∈ (eventTimeFinset t δ).filter (fun u ↦ a < u ∧ u ≤ b), kaplanMeierJump t δ u =
      kaplanMeierCdf t δ b - kaplanMeierCdf t δ a := by
  have hunion : (eventTimeFinset t δ).filter (· ≤ b) =
      (eventTimeFinset t δ).filter (· ≤ a) ∪
        (eventTimeFinset t δ).filter (fun u ↦ a < u ∧ u ≤ b) := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hu, hub⟩
      rcases le_or_gt u a with hua | hau
      · exact Or.inl ⟨hu, hua⟩
      · exact Or.inr ⟨hu, hau, hub⟩
    · rintro (⟨hu, hua⟩ | ⟨hu, _, hub⟩)
      · exact ⟨hu, hua.trans hab⟩
      · exact ⟨hu, hub⟩
  have hdisj : Disjoint ((eventTimeFinset t δ).filter (· ≤ a))
      ((eventTimeFinset t δ).filter (fun u ↦ a < u ∧ u ≤ b)) := by
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    exact (Finset.mem_filter.mp hu₂).2.1.not_ge (Finset.mem_filter.mp hu₁).2
  have hb := sum_kaplanMeierJump_Iic t δ b
  rw [hunion, Finset.sum_union hdisj, sum_kaplanMeierJump_Iic t δ a] at hb
  linarith

private lemma measure_finset_sum_apply {α κ : Type*} [MeasurableSpace α]
    (s : Finset κ) (ν : κ → Measure α) (A : Set α) :
    (∑ k ∈ s, ν k) A = ∑ k ∈ s, ν k A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

/-- Decomposition of the Stieltjes measure of `kaplanMeierCdf` as a finite sum of jump-weighted
Dirac measures at the uncensored event times. -/
theorem measure_kaplanMeierCdf (t : ι → ℝ) (δ : ι → Bool) :
    (kaplanMeierCdf t δ).measure =
      ∑ u ∈ eventTimeFinset t δ, ENNReal.ofReal (kaplanMeierJump t δ u) • Measure.dirac u := by
  refine Measure.ext_of_Ioc' _ _ (fun a b _ ↦ ?_) (fun a b hab ↦ ?_)
  · rw [(kaplanMeierCdf t δ).measure_Ioc a b]
    exact ENNReal.ofReal_ne_top
  · rw [(kaplanMeierCdf t δ).measure_Ioc a b, ← sum_kaplanMeierJump_Ioc t δ hab.le,
      ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ kaplanMeierJump_nonneg t δ u),
      measure_finset_sum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ioc]
    by_cases h : a < u ∧ u ≤ b
    · have hmem : u ∈ Set.Ioc a b := h
      rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one,
        show (if a < u ∧ u ≤ b then ENNReal.ofReal (kaplanMeierJump t δ u) else 0) =
          ENNReal.ofReal (kaplanMeierJump t δ u) from ite_eq_left_iff.mpr fun h' ↦ absurd h h']
    · have hnmem : u ∉ Set.Ioc a b := h
      rw [Set.indicator_of_notMem hnmem, mul_zero,
        show (if a < u ∧ u ≤ b then ENNReal.ofReal (kaplanMeierJump t δ u) else 0) = 0 from
          ite_eq_right_iff.mpr fun h' ↦ absurd h' h]

/-- Every real-valued function is integrable with respect to the finite atomic Stieltjes measure
of `kaplanMeierCdf`. -/
theorem integrable_kaplanMeierCdf (t : ι → ℝ) (δ : ι → Bool) (φ : ℝ → ℝ) :
    Integrable φ (kaplanMeierCdf t δ).measure := by
  rw [measure_kaplanMeierCdf, integrable_finsetSum_measure]
  intro u _
  exact (integrable_dirac (a := u) (f := φ) (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Bochner integral of `φ` against `(kaplanMeierCdf t δ).measure` as a finite sum over
`eventTimeFinset t δ`. -/
theorem integral_kaplanMeierCdf (t : ι → ℝ) (δ : ι → Bool) (φ : ℝ → ℝ) :
    ∫ u, φ u ∂(kaplanMeierCdf t δ).measure =
      ∑ u ∈ eventTimeFinset t δ, kaplanMeierJump t δ u * φ u := by
  rw [measure_kaplanMeierCdf, integral_finsetSum_measure fun u _ ↦
    (integrable_dirac (a := u) (f := φ) (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (kaplanMeierJump_nonneg t δ u),
    smul_eq_mul]

/-- Set integral of `φ` over a measurable set `s` against `(kaplanMeierCdf t δ).measure`. -/
theorem setIntegral_kaplanMeierCdf (t : ι → ℝ) (δ : ι → Bool) (φ : ℝ → ℝ)
    {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ u in s, φ u ∂(kaplanMeierCdf t δ).measure =
      ∑ u ∈ eventTimeFinset t δ, s.indicator (fun u ↦ kaplanMeierJump t δ u * φ u) u := by
  rw [← integral_indicator hs, integral_kaplanMeierCdf]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : u ∈ s <;> simp [hu]

end KaplanMeierStieltjes

/-! ### Sample RMST and truncated Stieltjes integration-by-parts identities -/

section SampleRMSTAndIBP

variable {ι : Type*} [Fintype ι]

/-- Sample restricted mean survival time $\widehat{\mathrm{RMST}}(a) = \int_{(0, a]} \hat S(x)\,dx$
associated with the Kaplan–Meier estimator. -/
noncomputable def kaplanMeierRmst (t : ι → ℝ) (δ : ι → Bool) (a : ℝ) : ℝ :=
  ∫ x in Set.Ioc 0 a, kaplanMeier t δ x

/-- Definitional expansion of `kaplanMeierRmst`. -/
theorem kaplanMeierRmst_def (t : ι → ℝ) (δ : ι → Bool) (a : ℝ) :
    kaplanMeierRmst t δ a = ∫ x in Set.Ioc 0 a, kaplanMeier t δ x := by
  rfl

/-- For nonpositive horizons `a ≤ 0`, `kaplanMeierRmst t δ a = 0`. -/
theorem kaplanMeierRmst_of_nonpos (t : ι → ℝ) (δ : ι → Bool) {a : ℝ} (ha : a ≤ 0) :
    kaplanMeierRmst t δ a = 0 := by
  rw [kaplanMeierRmst_def, Set.Ioc_eq_empty_of_le ha, Measure.restrict_empty,
    integral_zero_measure]

/-- At horizon `0`, `kaplanMeierRmst` vanishes. -/
@[simp, grind =]
theorem kaplanMeierRmst_zero (t : ι → ℝ) (δ : ι → Bool) :
    kaplanMeierRmst t δ 0 = 0 :=
  kaplanMeierRmst_of_nonpos t δ le_rfl

private lemma integrableOn_kaplanMeier (t : ι → ℝ) (δ : ι → Bool) {s : Set ℝ}
    (hs : volume s ≠ ⊤) : IntegrableOn (kaplanMeier t δ) s := by
  have : IsFiniteMeasure (volume.restrict s) := ⟨by simp [lt_top_iff_ne_top.mpr hs]⟩
  refine Integrable.of_bound (antitone_kaplanMeier t δ).measurable.aestronglyMeasurable 1 ?_
  exact Filter.Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (kaplanMeier_nonneg t δ x)]
    exact kaplanMeier_le_one t δ x

/-- `kaplanMeierRmst` is always nonnegative. -/
theorem kaplanMeierRmst_nonneg (t : ι → ℝ) (δ : ι → Bool) (a : ℝ) :
    0 ≤ kaplanMeierRmst t δ a := by
  rw [kaplanMeierRmst_def]
  exact setIntegral_nonneg measurableSet_Ioc fun x _ ↦ kaplanMeier_nonneg t δ x

/-- For `0 ≤ a`, `kaplanMeierRmst t δ a` is bounded above by `a`. -/
theorem kaplanMeierRmst_le (t : ι → ℝ) (δ : ι → Bool) {a : ℝ} (ha : 0 ≤ a) :
    kaplanMeierRmst t δ a ≤ a := by
  rw [kaplanMeierRmst_def]
  calc
    ∫ x in Set.Ioc 0 a, kaplanMeier t δ x
      ≤ ∫ _ in Set.Ioc (0 : ℝ) a, (1 : ℝ) :=
        setIntegral_mono_on (integrableOn_kaplanMeier t δ (by simp))
          (integrableOn_const (by simp)) measurableSet_Ioc fun x _ ↦ kaplanMeier_le_one t δ x
    _ = a := by simp [Real.volume_real_Ioc_of_le ha]

/-- Reindexing invariance of `kaplanMeierRmst`. -/
theorem kaplanMeierRmst_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι)
    (t : ι → ℝ) (δ : ι → Bool) (a : ℝ) :
    kaplanMeierRmst (t ∘ e) (δ ∘ e) a = kaplanMeierRmst t δ a := by
  simp only [kaplanMeierRmst_def, kaplanMeier_comp_equiv]

/-- Representation of `kaplanMeierRmst` as an interval integral for `0 ≤ a`. -/
theorem kaplanMeierRmst_eq_intervalIntegral (t : ι → ℝ) (δ : ι → Bool) {a : ℝ} (ha : 0 ≤ a) :
    kaplanMeierRmst t δ a = ∫ x in (0 : ℝ)..a, kaplanMeier t δ x := by
  rw [kaplanMeierRmst_def, intervalIntegral.integral_of_le ha]

/-- Representation of `kaplanMeierRmst` as a set integral over `[0, a]`. -/
theorem kaplanMeierRmst_eq_setIntegral_Icc (t : ι → ℝ) (δ : ι → Bool) (a : ℝ) :
    kaplanMeierRmst t δ a = ∫ x in Set.Icc 0 a, kaplanMeier t δ x := by
  rw [kaplanMeierRmst_def, restrict_Ioc_eq_restrict_Icc]

/-- Truncated first-moment Stieltjes integration-by-parts identity on `(0, a]` for
`kaplanMeierCdf` and `kaplanMeierRmst`. -/
theorem setIntegral_id_Ioc_kaplanMeierCdf (t : ι → ℝ) (δ : ι → Bool) {a : ℝ} (ha : 0 ≤ a) :
    ∫ u in Set.Ioc 0 a, u ∂(kaplanMeierCdf t δ).measure =
      a * kaplanMeierCdf t δ a - a + kaplanMeierRmst t δ a := by
  have hcdf_int : IntegrableOn (kaplanMeierCdf t δ) (Set.Ioc 0 a) := by
    rw [coe_kaplanMeierCdf]
    exact (integrableOn_const (by simp)).sub (integrableOn_kaplanMeier t δ (by simp))
  have hrmst : kaplanMeierRmst t δ a = a - ∫ x in Set.Ioc 0 a, kaplanMeierCdf t δ x := by
    rw [kaplanMeierRmst_def]
    have hsub : (fun x ↦ kaplanMeier t δ x) = fun x ↦ (1 : ℝ) - kaplanMeierCdf t δ x := by
      ext x; simp
    rw [hsub, integral_sub (integrableOn_const (by simp)) hcdf_int]
    simp [Real.volume_real_Ioc_of_le ha]
  have hpoint : ∀ x : ℝ, kaplanMeierCdf t δ x =
      ∑ u ∈ eventTimeFinset t δ, (Set.Ici u).indicator (fun _ ↦ kaplanMeierJump t δ u) x := by
    intro x
    rw [← sum_kaplanMeierJump_Iic, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hux : u ≤ x <;> simp [hux]
  have hint_ind : ∀ u ∈ eventTimeFinset t δ,
      IntegrableOn ((Set.Ici u).indicator (fun _ ↦ kaplanMeierJump t δ u)) (Set.Ioc 0 a) := by
    intro u _
    have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 a)) := ⟨by simp⟩
    exact (integrable_const _).indicator measurableSet_Ici
  have hint_cdf : ∫ x in Set.Ioc 0 a, kaplanMeierCdf t δ x =
      ∑ u ∈ eventTimeFinset t δ,
        kaplanMeierJump t δ u * volume.real (Set.Ioc 0 a ∩ Set.Ici u) := by
    simp_rw [hpoint]
    rw [MeasureTheory.integral_finsetSum _ hint_ind]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul,
      mul_comm]
  rw [hrmst, hint_cdf, setIntegral_kaplanMeierCdf t δ (fun u ↦ u) measurableSet_Ioc,
    ← sum_kaplanMeierJump_Iic t δ a, Finset.mul_sum]
  have hterm :
      (∑ u ∈ (eventTimeFinset t δ).filter (· ≤ a), a * kaplanMeierJump t δ u) -
        ∑ u ∈ eventTimeFinset t δ,
          kaplanMeierJump t δ u * volume.real (Set.Ioc 0 a ∩ Set.Ici u) =
      ∑ u ∈ eventTimeFinset t δ,
        (Set.Ioc 0 a).indicator (fun u ↦ kaplanMeierJump t δ u * u) u := by
    rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rcases le_or_gt u 0 with hu0 | hu0
    · have h3 : Set.Ioc 0 a ∩ Set.Ici u = Set.Ioc 0 a :=
        Set.inter_eq_left.mpr fun x hx ↦ hu0.trans hx.1.le
      simp [hu0.trans ha, not_lt_of_ge hu0, h3, Real.volume_real_Ioc_of_le ha]
      ring
    · rcases le_or_gt u a with hua | hua
      · have h3 : Set.Ioc 0 a ∩ Set.Ici u = Set.Icc u a := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
          exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hu0.trans_le h.1, h.2⟩, h.1⟩⟩
        have hvol : volume.real (Set.Icc u a) = a - u := by
          rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hua)]
        simp [hua, hu0, h3, hvol]
        ring
      · have h3 : Set.Ioc 0 a ∩ Set.Ici u = ∅ := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_empty_iff_false,
            iff_false]
          rintro ⟨⟨_, hxa⟩, hux⟩
          linarith
        simp [not_le_of_gt hua, h3]
  linarith

/-- Truncated first-moment Stieltjes integration-by-parts identity on `[0, a]` for
`kaplanMeierCdf` and `kaplanMeierRmst`. -/
theorem setIntegral_id_Icc_kaplanMeierCdf (t : ι → ℝ) (δ : ι → Bool) {a : ℝ} (ha : 0 ≤ a) :
    ∫ u in Set.Icc 0 a, u ∂(kaplanMeierCdf t δ).measure =
      a * kaplanMeierCdf t δ a - a + kaplanMeierRmst t δ a := by
  rw [← setIntegral_id_Ioc_kaplanMeierCdf t δ ha,
    setIntegral_kaplanMeierCdf t δ (fun u ↦ u) measurableSet_Icc,
    setIntegral_kaplanMeierCdf t δ (fun u ↦ u) measurableSet_Ioc]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  · have hmem : u ∈ Set.Icc 0 a ↔ u ∈ Set.Ioc 0 a := by
      simp [Set.mem_Icc, Set.mem_Ioc, le_iff_lt_or_eq, eq_comm, hu0]
    by_cases h : u ∈ Set.Ioc 0 a <;> simp [h, hmem]

/-- Rearranged sample truncated RMST identity on `[0, a]`:
`kaplanMeierRmst t δ a = (∫ u in [0, a], u ∂(kaplanMeierCdf t δ).measure) + a * kaplanMeier t δ a`.
-/
theorem kaplanMeierRmst_eq_setIntegral_id_Icc_add (t : ι → ℝ) (δ : ι → Bool) {a : ℝ}
    (ha : 0 ≤ a) :
    kaplanMeierRmst t δ a =
      (∫ u in Set.Icc 0 a, u ∂(kaplanMeierCdf t δ).measure) + a * kaplanMeier t δ a := by
  rw [setIntegral_id_Icc_kaplanMeierCdf t δ ha, kaplanMeierCdf_apply]
  ring

end SampleRMSTAndIBP

/-! ### Population truncated IBP, second-moment / variance formulas, and minimum laws -/

section PopulationStieltjesAndMinLaw

/-- Truncated first-moment Stieltjes integration-by-parts identity on `[0, a]` relating
`∫ u in [0, a], u ∂μ`, `cdf μ a`, and `rmst μ a` for any probability measure `μ` on `ℝ`. -/
theorem setIntegral_id_Icc_eq_add_rmst {μ : Measure ℝ} [IsProbabilityMeasure μ] {a : ℝ}
    (ha : 0 ≤ a) :
    ∫ u in Set.Icc 0 a, u ∂μ = a * cdf μ a - a + rmst μ a := by
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 a)
  have : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  let g : ℝ × ℝ → ℝ≥0∞ := {p : ℝ × ℝ | p.1 < p.2}.indicator 1
  have hg_meas : Measurable g :=
    measurable_const.indicator (measurableSet_lt measurable_fst measurable_snd)
  have htonelli : ∫⁻ s, ∫⁻ u, g (s, u) ∂μ ∂ν = ∫⁻ u, ∫⁻ s, g (s, u) ∂ν ∂μ := by
    rw [← lintegral_prod _ hg_meas.aemeasurable, ← lintegral_prod_symm _ hg_meas.aemeasurable]
  have hlhs : (∫⁻ s, ∫⁻ u, g (s, u) ∂μ ∂ν).toReal = rmst μ a := by
    have hinner : ∀ s : ℝ, ∫⁻ u, g (s, u) ∂μ = ENNReal.ofReal (survivalFun μ s) := by
      intro s
      have h_ind : (fun u : ℝ ↦ g (s, u)) = (Set.Ioi s).indicator (fun _ ↦ 1) := by
        ext u
        dsimp only [g]
        by_cases hu : s < u
        · rw [Set.indicator_of_mem (show (s, u) ∈ {p : ℝ × ℝ | p.1 < p.2} from hu),
            Set.indicator_of_mem hu, Pi.one_apply]
        · rw [Set.indicator_of_notMem (show (s, u) ∉ {p : ℝ × ℝ | p.1 < p.2} from hu),
            Set.indicator_of_notMem hu]
      rw [h_ind, lintegral_indicator measurableSet_Ioi, setLIntegral_one,
        survivalFun_eq_measureReal_Ioi, Measure.real_def,
        ENNReal.ofReal_toReal (measure_ne_top μ _)]
    simp_rw [hinner]
    rw [rmst_def, ← integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun s ↦ survivalFun_nonneg μ s)
      (measurable_survivalFun μ).aestronglyMeasurable]
  have hinner_rhs : ∀ u : ℝ, ∫⁻ s, g (s, u) ∂ν = ENNReal.ofReal (max 0 (min u a)) := by
    intro u
    have h_ind : (fun s : ℝ ↦ g (s, u)) = (Set.Iio u).indicator (fun _ ↦ 1) := by
      ext s
      dsimp only [g]
      by_cases hs : s < u
      · rw [Set.indicator_of_mem (show (s, u) ∈ {p : ℝ × ℝ | p.1 < p.2} from hs),
          Set.indicator_of_mem hs, Pi.one_apply]
      · rw [Set.indicator_of_notMem (show (s, u) ∉ {p : ℝ × ℝ | p.1 < p.2} from hs),
          Set.indicator_of_notMem hs]
    rw [h_ind, lintegral_indicator measurableSet_Iio, setLIntegral_one]
    simp only [ν, Measure.restrict_apply measurableSet_Iio]
    have hsub1 : Set.Ioo 0 (min u a) ⊆ Set.Iio u ∩ Set.Ioc 0 a := fun s hs ↦
      ⟨hs.2.trans_le (min_le_left _ _), hs.1, hs.2.le.trans (min_le_right _ _)⟩
    have hsub2 : Set.Iio u ∩ Set.Ioc 0 a ⊆ Set.Ioc 0 (min u a) := fun s hs ↦
      ⟨hs.2.1, le_min hs.1.le hs.2.2⟩
    have hvol : volume (Set.Iio u ∩ Set.Ioc 0 a) = ENNReal.ofReal (min u a) := by
      refine le_antisymm ?_ ?_
      · exact (measure_mono hsub2).trans_eq (by rw [Real.volume_Ioc, sub_zero])
      · exact (measure_mono hsub1).trans_eq' (by rw [Real.volume_Ioo, sub_zero])
    rw [hvol]
    rcases le_total 0 (min u a) with h0 | h0
    · rw [max_eq_right h0]
    · rw [max_eq_left h0, ENNReal.ofReal_eq_zero.mpr h0, ENNReal.ofReal_zero]
  have hclamp_int : Integrable (fun u : ℝ ↦ max 0 (min u a)) μ := by
    refine Integrable.of_bound
      ((measurable_const.max (measurable_id.min measurable_const))).aestronglyMeasurable a ?_
    exact Filter.Eventually.of_forall fun u ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
      exact max_le ha (min_le_right u a)
  have hrmst_eq : rmst μ a = ∫ u, max 0 (min u a) ∂μ := by
    rw [← hlhs, htonelli]
    simp_rw [hinner_rhs]
    exact (integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun u ↦ le_max_left 0 (min u a))
      hclamp_int.aestronglyMeasurable).symm
  have hsplit : (fun u : ℝ ↦ max 0 (min u a)) =
      (Set.Icc 0 a).indicator id + (Set.Ioi a).indicator (fun _ ↦ a) := by
    ext u
    simp only [Pi.add_apply]
    rcases lt_or_ge u 0 with hu0 | hu0
    · simp [max_eq_left ((min_le_left u a).trans hu0.le), not_le_of_gt hu0,
        not_lt_of_ge (hu0.le.trans ha)]
    · rcases le_or_gt u a with hua | hua
      · simp [hu0, hua, not_lt_of_ge hua]
      · simp [hua.le, ha, not_le_of_gt hua, hua]
  have hint1 : Integrable ((Set.Icc 0 a).indicator (id : ℝ → ℝ)) μ := by
    refine Integrable.of_bound (measurable_id.indicator measurableSet_Icc).aestronglyMeasurable a ?_
    exact Filter.Eventually.of_forall fun u ↦ by
      by_cases hu : u ∈ Set.Icc 0 a
      · simp [hu, Real.norm_eq_abs, abs_of_nonneg hu.1, hu.2]
      · simp [hu, ha]
  have hint2 : Integrable ((Set.Ioi a).indicator (fun _ : ℝ ↦ a)) μ :=
    (integrable_const a).indicator measurableSet_Ioi
  rw [hsplit] at hrmst_eq
  change rmst μ a = ∫ u, ((Set.Icc 0 a).indicator (id : ℝ → ℝ) u +
    (Set.Ioi a).indicator (fun _ : ℝ ↦ a) u) ∂μ at hrmst_eq
  rw [integral_add hint1 hint2, integral_indicator measurableSet_Icc,
    integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul,
    ← survivalFun_eq_measureReal_Ioi, survivalFun_def] at hrmst_eq
  change rmst μ a = (∫ u in Set.Icc 0 a, u ∂μ) + (1 - cdf μ a) * a at hrmst_eq
  linarith

/-- Truncated first-moment Stieltjes integration-by-parts identity on `(0, a]` for any probability
measure `μ` on `ℝ`. -/
theorem setIntegral_id_Ioc_eq_add_rmst {μ : Measure ℝ} [IsProbabilityMeasure μ] {a : ℝ}
    (ha : 0 ≤ a) :
    ∫ u in Set.Ioc 0 a, u ∂μ = a * cdf μ a - a + rmst μ a := by
  rw [← setIntegral_id_Icc_eq_add_rmst ha, ← integral_indicator measurableSet_Ioc,
    ← integral_indicator measurableSet_Icc]
  congr 1
  ext u
  rcases eq_or_ne u 0 with rfl | hu0
  · simp [ha]
  · have hmem : u ∈ Set.Ioc 0 a ↔ u ∈ Set.Icc 0 a := by
      simp [Set.mem_Icc, Set.mem_Ioc, le_iff_lt_or_eq, eq_comm, hu0]
    by_cases h : u ∈ Set.Icc 0 a <;> simp [h, hmem]

/-- For a probability measure `μ` supported on `[0, ∞)` and horizon `0 ≤ a`, the expectation of
the truncated lifetime `u ↦ min u a` equals `rmst μ a`. -/
theorem integral_min_const_eq_rmst {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {a : ℝ} (ha : 0 ≤ a) :
    ∫ u, min u a ∂μ = rmst μ a :=
  (rmst_eq_integral_min h0 ha).symm

/-- Royston–Parmar second-moment identity for truncated survival variables on `[0, ∞)`:
`∫ u, (min u a) ^ 2 ∂μ = 2 * ∫ s in Set.Ioc 0 a, s * survivalFun μ s`. -/
theorem integral_min_const_sq_eq_two_mul_setIntegral_mul_survivalFun
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0) {a : ℝ} (ha : 0 ≤ a) :
    ∫ u, (min u a) ^ 2 ∂μ = 2 * ∫ s in Set.Ioc 0 a, s * survivalFun μ s := by
  have hnonneg : ∀ᵐ u ∂μ, 0 ≤ u := by
    rw [ae_iff]
    convert h0 using 2
    ext x; simp
  have hint_sq : Integrable (fun u : ℝ ↦ (min u a) ^ 2) μ := by
    refine Integrable.of_bound
      ((measurable_id.min measurable_const).pow_const 2).aestronglyMeasurable (a ^ 2) ?_
    filter_upwards [hnonneg] with u hu
    have h0u : 0 ≤ min u a := le_min hu ha
    have hua : min u a ≤ a := min_le_right u a
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have hint_s : IntegrableOn (fun s : ℝ ↦ s * survivalFun μ s) (Set.Ioo 0 a) := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioo 0 a)) := ⟨by simp⟩
    refine Integrable.of_bound
      (measurable_id.mul (measurable_survivalFun μ)).aestronglyMeasurable a ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hS0 : 0 ≤ survivalFun μ s := survivalFun_nonneg μ s
    have hS1 : survivalFun μ s ≤ 1 := survivalFun_le_one μ s
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs.1.le hS0)]
    nlinarith [hs.2]
  let ν : Measure ℝ := volume.restrict (Set.Ioo 0 a)
  have : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  let g : ℝ × ℝ → ℝ≥0∞ :=
    {p : ℝ × ℝ | p.1 < min p.2 a}.indicator fun p ↦ ENNReal.ofReal (2 * p.1)
  have hg_meas : Measurable g :=
    (ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_fst)).indicator
      (measurableSet_lt measurable_fst (measurable_snd.min measurable_const))
  have hlhs : (∫⁻ s, ∫⁻ u, g (s, u) ∂μ ∂ν).toReal =
      2 * ∫ s in Set.Ioc 0 a, s * survivalFun μ s := by
    have hae : (fun s : ℝ ↦ ∫⁻ u, g (s, u) ∂μ) =ᵐ[ν]
        fun s : ℝ ↦ ENNReal.ofReal (2 * s * survivalFun μ s) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have h_ind : (fun u : ℝ ↦ g (s, u)) =
          (Set.Ioi s).indicator (fun _ ↦ ENNReal.ofReal (2 * s)) := by
        ext u
        by_cases hu : s < u <;> simp [g, hu, hs.2, lt_min_iff]
      rw [h_ind, lintegral_indicator measurableSet_Ioi, setLIntegral_const,
        survivalFun_eq_measureReal_Ioi, Measure.real_def,
        ENNReal.ofReal_mul (mul_nonneg zero_le_two hs.1.le),
        ENNReal.ofReal_toReal (measure_ne_top μ (Set.Ioi s))]
    have hmul : (fun s : ℝ ↦ 2 * s * survivalFun μ s) = fun s ↦ 2 * (s * survivalFun μ s) := by
      ext s; ring
    rw [lintegral_congr_ae hae, ← integral_eq_lintegral_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
          mul_nonneg (by linarith [hs.1]) (survivalFun_nonneg μ s))
        ((hint_s.const_mul 2).congr (ae_of_all _ fun s ↦ by ring)).aestronglyMeasurable]
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc]
    simp_rw [hmul, integral_const_mul]
  have hrhs : (∫⁻ u, ∫⁻ s, g (s, u) ∂ν ∂μ).toReal = ∫ u, (min u a) ^ 2 ∂μ := by
    have hinner_u : ∀ᵐ u ∂μ, ∫⁻ s, g (s, u) ∂ν = ENNReal.ofReal ((min u a) ^ 2) := by
      filter_upwards [hnonneg] with u hu
      have hinter : Set.Iio (min u a) ∩ Set.Ioo 0 a = Set.Ioo 0 (min u a) := by
        ext s
        simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo]
        exact ⟨fun ⟨hsu, hs0, _⟩ ↦ ⟨hs0, hsu⟩,
          fun ⟨hs0, hsm⟩ ↦ ⟨hsm, hs0, hsm.trans_le (min_le_right u a)⟩⟩
      have h_ind : (fun s : ℝ ↦ g (s, u)) =
          (Set.Iio (min u a)).indicator (fun s ↦ ENNReal.ofReal (2 * s)) := by
        ext s
        dsimp only [g]
        by_cases hs : s < min u a
        · rw [Set.indicator_of_mem (show (s, u) ∈ {p : ℝ × ℝ | p.1 < min p.2 a} from hs),
            Set.indicator_of_mem hs]
        · rw [Set.indicator_of_notMem (show (s, u) ∉ {p : ℝ × ℝ | p.1 < min p.2 a} from hs),
            Set.indicator_of_notMem hs]
      rw [h_ind, lintegral_indicator measurableSet_Iio]
      dsimp only [ν]
      rw [Measure.restrict_restrict measurableSet_Iio, hinter, setLIntegral_congr Ioo_ae_eq_Ioc]
      have hint2s : IntegrableOn (fun s : ℝ ↦ 2 * s) (Set.Ioc 0 (min u a)) :=
        (continuous_const.mul continuous_id).integrableOn_Ioc
      rw [← ofReal_integral_eq_lintegral_ofReal hint2s
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ mul_nonneg zero_le_two hs.1.le),
        ← intervalIntegral.integral_of_le (le_min hu ha), intervalIntegral.integral_const_mul,
        integral_id]
      congr 1; ring
    rw [lintegral_congr_ae hinner_u,
      ← integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun u ↦ sq_nonneg (min u a))
        hint_sq.aestronglyMeasurable]
  have htonelli : ∫⁻ s, ∫⁻ u, g (s, u) ∂μ ∂ν = ∫⁻ u, ∫⁻ s, g (s, u) ∂ν ∂μ := by
    rw [← lintegral_prod _ hg_meas.aemeasurable, ← lintegral_prod_symm _ hg_meas.aemeasurable]
  rw [← hrhs, ← htonelli, hlhs]

/-- Exact variance formula for the truncated survival variable `u ↦ min u a` on `[0, ∞)`. -/
theorem variance_min_const_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {a : ℝ} (ha : 0 ≤ a) :
    ProbabilityTheory.variance (fun u : ℝ ↦ min u a) μ =
      2 * (∫ s in Set.Ioc 0 a, s * survivalFun μ s) - rmst μ a ^ 2 := by
  have hnonneg : ∀ᵐ u ∂μ, 0 ≤ u := by
    rw [ae_iff]; convert h0 using 2; ext x; simp
  have hlp : MemLp (fun u : ℝ ↦ min u a) 2 μ := by
    refine memLp_of_bounded (a := 0) (b := a) ?_
      (measurable_id.min measurable_const).aestronglyMeasurable 2
    filter_upwards [hnonneg] with u hu
    exact ⟨le_min hu ha, min_le_right u a⟩
  rw [variance_eq_sub hlp]
  have hsq : ((fun u : ℝ ↦ min u a) ^ 2) = fun u ↦ min u a ^ 2 := rfl
  rw [hsq, integral_min_const_sq_eq_two_mul_setIntegral_mul_survivalFun h0 ha,
    integral_min_const_eq_rmst h0 ha]

end PopulationStieltjesAndMinLaw

/-! ### Measurability of sample Kaplan–Meier functionals -/

section Measurability

private lemma atRiskCount_eq_sum_ite {ι : Type*} [Fintype ι] (t : ι → ℝ) (u : ℝ) :
    (atRiskCount t u : ℝ) = ∑ i : ι, if u ≤ t i then (1 : ℝ) else 0 := by
  rw [atRiskCount_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

private lemma eventCountAt_eq_sum_ite {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (u : ℝ) :
    (eventCountAt t δ u : ℝ) =
      ∑ i : ι, if t i = u ∧ δ i = true then (1 : ℝ) else 0 := by
  rw [eventCountAt_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

@[to_additive]
private lemma prod_eventTimeFinset_filter_eq_prod_fin {M : Type*} [CommMonoid M] {n : ℕ}
    (t : Fin n → ℝ) (δ : Fin n → Bool) (P : ℝ → Prop) [DecidablePred P] (f : ℝ → M) :
    ∏ u ∈ (eventTimeFinset t δ).filter P, f u =
      ∏ k : Fin n,
        if δ k = true ∧ P (t k) ∧ (∀ j : Fin n, j < k → δ j = true → t j ≠ t k) then
          f (t k)
        else 1 := by
  let Q : Fin n → Prop := fun k ↦
    δ k = true ∧ P (t k) ∧ (∀ j : Fin n, j < k → δ j = true → t j ≠ t k)
  rw [← Finset.prod_filter (p := Q)]
  symm
  refine Finset.prod_bij (fun k _ ↦ t k) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk
    obtain ⟨hδ, hP, _⟩ := (Finset.mem_filter.mp hk).2
    exact Finset.mem_filter.mpr ⟨mem_eventTimeFinset_iff.mpr ⟨k, hδ, rfl⟩, hP⟩
  · intro k₁ hk₁ k₂ hk₂ hteq
    obtain ⟨hδ₁, _, hmin₁⟩ := (Finset.mem_filter.mp hk₁).2
    obtain ⟨hδ₂, _, hmin₂⟩ := (Finset.mem_filter.mp hk₂).2
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact False.elim (hmin₂ k₁ hlt hδ₁ hteq)
    · rfl
    · exact False.elim (hmin₁ k₂ hgt hδ₂ hteq.symm)
  · intro u hu
    obtain ⟨huD, huP⟩ := Finset.mem_filter.mp hu
    obtain ⟨i₀, hδ₀, ht₀⟩ := mem_eventTimeFinset_iff.mp huD
    let F : Finset (Fin n) := Finset.univ.filter fun j ↦ δ j = true ∧ t j = u
    have hF : F.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hδ₀, ht₀⟩⟩
    let k := F.min' hF
    obtain ⟨hδk, htk⟩ := (Finset.mem_filter.mp (F.min'_mem hF)).2
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hδk, htk ▸ huP, ?_⟩, htk⟩
    intro j hjk hδj htj
    have hjF : j ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hδj, htj.trans htk⟩
    exact hjk.not_ge (F.min'_le j hjF)

private lemma measurable_atRiskCount_comp {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {T : ι → Ω → ℝ} (hT : ∀ i, Measurable (T i)) {G : Ω → ℝ} (hG : Measurable G) :
    Measurable fun ω ↦ (atRiskCount (fun i ↦ T i ω) (G ω) : ℝ) := by
  simp_rw [atRiskCount_eq_sum_ite]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  exact Measurable.ite (measurableSet_le hG (hT i)) measurable_const measurable_const

private lemma measurable_eventCountAt_comp {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {T : ι → Ω → ℝ} (hT : ∀ i, Measurable (T i))
    {Δ : ι → Ω → Bool} (hΔ : ∀ i, Measurable (Δ i))
    {G : Ω → ℝ} (hG : Measurable G) :
    Measurable fun ω ↦ (eventCountAt (fun i ↦ T i ω) (fun i ↦ Δ i ω) (G ω) : ℝ) := by
  simp_rw [eventCountAt_eq_sum_ite]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hs : MeasurableSet {ω : Ω | T i ω = G ω ∧ Δ i ω = true} :=
    (measurableSet_eq_fun (hT i) hG).inter (hΔ i (measurableSet_singleton true))
  exact Measurable.ite hs measurable_const measurable_const

@[to_additive]
private lemma measurable_prod_eventTimeFinset_fin {Ω M : Type*} [MeasurableSpace Ω]
    [CommMonoid M] [MeasurableSpace M] [MeasurableMul₂ M] {n : ℕ}
    {T : Fin n → Ω → ℝ} (hT : ∀ i, Measurable (T i))
    {Δ : Fin n → Ω → Bool} (hΔ : ∀ i, Measurable (Δ i))
    (P : Ω → ℝ → Prop) [∀ ω, DecidablePred (P ω)]
    (hP : ∀ k, MeasurableSet {ω | P ω (T k ω)})
    {f : Ω → ℝ → M} (hf : ∀ k, Measurable fun ω ↦ f ω (T k ω)) :
    Measurable fun ω ↦
      ∏ u ∈ (eventTimeFinset (fun i ↦ T i ω) (fun i ↦ Δ i ω)).filter (P ω), f ω u := by
  simp_rw [prod_eventTimeFinset_filter_eq_prod_fin]
  refine Finset.measurable_prod Finset.univ fun k _ ↦ ?_
  have hfirst : MeasurableSet {ω | ∀ j : Fin n, j < k → Δ j ω = true → T j ω ≠ T k ω} := by
    have hset : {ω | ∀ j : Fin n, j < k → Δ j ω = true → T j ω ≠ T k ω} =
        ⋂ j ∈ Finset.univ.filter (· < k),
          (Δ j ⁻¹' {true})ᶜ ∪ {ω | T j ω = T k ω}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ,
        true_and, Set.mem_union, Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h j hjk
        by_cases hΔj : Δ j ω = true
        · exact Or.inr (h j hjk hΔj)
        · exact Or.inl hΔj
      · intro h j hjk hΔj hTeq
        exact (h j hjk).elim (fun h1 ↦ h1 hΔj) (fun h2 ↦ h2 hTeq)
    rw [hset]
    exact Finset.measurableSet_biInter _ fun j _ ↦
      (hΔ j (measurableSet_singleton true)).compl.union (measurableSet_eq_fun (hT j) (hT k)).compl
  exact Measurable.ite
    ((hΔ k (measurableSet_singleton true)).inter ((hP k).inter hfirst))
    (hf k) measurable_const

private lemma measurable_kaplanMeier_comp_fin {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {T : Fin n → Ω → ℝ} (hT : ∀ i, Measurable (T i))
    {Δ : Fin n → Ω → Bool} (hΔ : ∀ i, Measurable (Δ i))
    {G : Ω → ℝ} (hG : Measurable G) :
    Measurable fun ω ↦ kaplanMeier (fun i ↦ T i ω) (fun i ↦ Δ i ω) (G ω) := by
  simp_rw [kaplanMeier_def]
  exact measurable_prod_eventTimeFinset_fin hT hΔ (fun ω u ↦ u ≤ G ω)
    (fun k ↦ measurableSet_le (hT k) hG)
    fun k ↦ measurable_const.sub
      ((measurable_eventCountAt_comp hT hΔ (hT k)).div (measurable_atRiskCount_comp hT (hT k)))

private lemma measurable_leftLim_kaplanMeier_comp_fin {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {T : Fin n → Ω → ℝ} (hT : ∀ i, Measurable (T i))
    {Δ : Fin n → Ω → Bool} (hΔ : ∀ i, Measurable (Δ i))
    {G : Ω → ℝ} (hG : Measurable G) :
    Measurable fun ω ↦ leftLim (kaplanMeier (fun i ↦ T i ω) (fun i ↦ Δ i ω)) (G ω) := by
  simp_rw [leftLim_kaplanMeier]
  exact measurable_prod_eventTimeFinset_fin hT hΔ (fun ω u ↦ u < G ω)
    (fun k ↦ measurableSet_lt (hT k) hG)
    fun k ↦ measurable_const.sub
      ((measurable_eventCountAt_comp hT hΔ (hT k)).div (measurable_atRiskCount_comp hT (hT k)))

/-- Joint measurability of `(ω, x) ↦ kaplanMeier (fun i ↦ T i ω) (fun i ↦ Δ i ω) x` on
`Ω × ℝ` for any finite measurable sample `(T, Δ)`. -/
@[fun_prop]
theorem measurable_kaplanMeier_uncurry {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {T : ι → Ω → ℝ} (hT : ∀ i, Measurable (T i))
    {Δ : ι → Ω → Bool} (hΔ : ∀ i, Measurable (Δ i)) :
    Measurable fun p : Ω × ℝ ↦ kaplanMeier (fun i ↦ T i p.1) (fun i ↦ Δ i p.1) p.2 := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have heq : (fun p : Ω × ℝ ↦ kaplanMeier (fun i ↦ T i p.1) (fun i ↦ Δ i p.1) p.2) =
      fun p : Ω × ℝ ↦ kaplanMeier (fun k ↦ T (e k) p.1) (fun k ↦ Δ (e k) p.1) p.2 := by
    ext p
    exact (kaplanMeier_comp_equiv e _ _ p.2).symm
  rw [heq]
  exact measurable_kaplanMeier_comp_fin
    (fun k ↦ (hT (e k)).comp measurable_fst)
    (fun k ↦ (hΔ (e k)).comp measurable_fst)
    measurable_snd

/-- Measurability of `ω ↦ kaplanMeier (fun i ↦ T i ω) (fun i ↦ Δ i ω) x` for any fixed
horizon `x : ℝ`. -/
@[fun_prop]
theorem measurable_kaplanMeier {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {T : ι → Ω → ℝ} (hT : ∀ i, Measurable (T i))
    {Δ : ι → Ω → Bool} (hΔ : ∀ i, Measurable (Δ i)) (x : ℝ) :
    Measurable fun ω ↦ kaplanMeier (fun i ↦ T i ω) (fun i ↦ Δ i ω) x :=
  (measurable_kaplanMeier_uncurry hT hΔ).comp (measurable_id.prodMk measurable_const)

/-- Measurability of `ω ↦ kaplanMeierCdf (fun i ↦ T i ω) (fun i ↦ Δ i ω) x` for any fixed
horizon `x : ℝ`. -/
@[fun_prop]
theorem measurable_kaplanMeierCdf_apply {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {T : ι → Ω → ℝ} (hT : ∀ i, Measurable (T i))
    {Δ : ι → Ω → Bool} (hΔ : ∀ i, Measurable (Δ i)) (x : ℝ) :
    Measurable fun ω ↦ kaplanMeierCdf (fun i ↦ T i ω) (fun i ↦ Δ i ω) x := by
  simp_rw [kaplanMeierCdf_apply]
  exact measurable_const.sub (measurable_kaplanMeier hT hΔ x)

/-- Measurability of the Kaplan–Meier Stieltjes integral
`ω ↦ ∫ u, φ u ∂(kaplanMeierCdf (fun i ↦ T i ω) (fun i ↦ Δ i ω)).measure` for any Borel
measurable integrand `φ : ℝ → ℝ`. -/
@[fun_prop]
theorem measurable_integral_kaplanMeierCdf {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {T : ι → Ω → ℝ} (hT : ∀ i, Measurable (T i))
    {Δ : ι → Ω → Bool} (hΔ : ∀ i, Measurable (Δ i))
    {φ : ℝ → ℝ} (hφ : Measurable φ) :
    Measurable fun ω ↦
      ∫ u, φ u ∂(kaplanMeierCdf (fun i ↦ T i ω) (fun i ↦ Δ i ω)).measure := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have heq : (fun ω ↦ ∫ u, φ u ∂(kaplanMeierCdf (fun i ↦ T i ω) (fun i ↦ Δ i ω)).measure) =
      fun ω ↦ ∑ u ∈ (eventTimeFinset (fun k ↦ T (e k) ω) (fun k ↦ Δ (e k) ω)).filter (fun _ ↦ True),
        kaplanMeierJump (fun k ↦ T (e k) ω) (fun k ↦ Δ (e k) ω) u * φ u := by
    ext ω
    have hcdf : kaplanMeierCdf (fun k ↦ T (e k) ω) (fun k ↦ Δ (e k) ω) =
        kaplanMeierCdf (fun i ↦ T i ω) (fun i ↦ Δ i ω) :=
      kaplanMeierCdf_comp_equiv e (fun i ↦ T i ω) (fun i ↦ Δ i ω)
    rw [← hcdf, integral_kaplanMeierCdf, Finset.filter_true]
  rw [heq]
  exact measurable_sum_eventTimeFinset_fin (fun k ↦ hT (e k)) (fun k ↦ hΔ (e k))
    (fun _ _ ↦ True) (fun _ ↦ MeasurableSet.univ) fun k ↦ by
      simp_rw [kaplanMeierJump_def]
      exact ((measurable_leftLim_kaplanMeier_comp_fin (fun j ↦ hT (e j)) (fun j ↦ hΔ (e j))
        (hT (e k))).sub (measurable_kaplanMeier_comp_fin (fun j ↦ hT (e j)) (fun j ↦ hΔ (e j))
          (hT (e k)))).mul (hφ.comp (hT (e k)))

/-- Measurability of the sample restricted mean survival time
`ω ↦ kaplanMeierRmst (fun i ↦ T i ω) (fun i ↦ Δ i ω) a` for any horizon `a : ℝ`. -/
@[fun_prop]
theorem measurable_kaplanMeierRmst {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {T : ι → Ω → ℝ} (hT : ∀ i, Measurable (T i))
    {Δ : ι → Ω → Bool} (hΔ : ∀ i, Measurable (Δ i)) (a : ℝ) :
    Measurable fun ω ↦ kaplanMeierRmst (fun i ↦ T i ω) (fun i ↦ Δ i ω) a := by
  simp_rw [kaplanMeierRmst_def]
  have hsm : StronglyMeasurable fun p : Ω × ℝ ↦
      kaplanMeier (fun i ↦ T i p.1) (fun i ↦ Δ i p.1) p.2 :=
    (measurable_kaplanMeier_uncurry hT hΔ).stronglyMeasurable
  exact hsm.integral_prod_right'.measurable

end Measurability

/-! ### Distribution of minima of independent random variables -/

section MinLaw

/-- Survival function of the pushforward of `μX.prod μY` under `(x, y) ↦ min x y`. -/
theorem survivalFun_map_min_prod (μX μY : Measure ℝ) [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] (t : ℝ) :
    survivalFun ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2) t =
      survivalFun μX t * survivalFun μY t := by
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ min p.1 p.2) := measurable_fst.min measurable_snd
  have : IsProbabilityMeasure ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2) :=
    inferInstance
  rw [survivalFun_eq_measureReal_Ioi, survivalFun_eq_measureReal_Ioi,
    survivalFun_eq_measureReal_Ioi, map_measureReal_apply hmeas measurableSet_Ioi]
  have hpre : (fun p : ℝ × ℝ ↦ min p.1 p.2) ⁻¹' Set.Ioi t = Set.Ioi t ×ˢ Set.Ioi t := by
    ext p; simp [lt_min_iff]
  rw [hpre, Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real_def,
    ← Measure.real_def]

/-- Cumulative distribution function of the pushforward of `μX.prod μY` under
`(x, y) ↦ min x y`. -/
theorem cdf_map_min_prod (μX μY : Measure ℝ) [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] (t : ℝ) :
    cdf ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2) t =
      1 - (1 - cdf μX t) * (1 - cdf μY t) := by
  have h := survivalFun_map_min_prod μX μY t
  rw [survivalFun_def, survivalFun_def, survivalFun_def] at h
  linarith

/-- Law of `ω ↦ min (X₀ ω) (Y₀ ω)` for independent real random variables `X₀` and `Y₀`. -/
theorem hasLaw_min_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {μX μY : Measure ℝ} {X₀ Y₀ : Ω → ℝ}
    (hX : HasLaw X₀ μX P) (hY : HasLaw Y₀ μY P) (hXY : X₀ ⟂ᵢ[P] Y₀) :
    HasLaw (fun ω ↦ min (X₀ ω) (Y₀ ω)) ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2) P := by
  have hpair : HasLaw (fun ω ↦ (X₀ ω, Y₀ ω)) (μX.prod μY) P := hXY.hasLaw_prod hX hY
  have hmin : HasLaw (fun p : ℝ × ℝ ↦ min p.1 p.2)
      ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2) (μX.prod μY) :=
    ⟨(measurable_fst.min measurable_snd).aemeasurable, rfl⟩
  exact hmin.comp hpair

end MinLaw

end ProbabilityTheory

module

public import PaperLib.Analysis.HarmonicAnalysis.MultilinearMuckenhoupt.SparseForm

import TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables

/-!
# Functions of Bounded Lower Oscillation on `ℝ`

This module develops the real-variable theory of functions of **bounded lower oscillation**
($\mathrm{BLO}$) in the sense of Coifman and Rochberg (1980) on bounded intervals and on `ℝ`:

1. **Bounded interval geometry and measurability**: Borel measurability, positive finite Lebesgue
   measure, order-connectedness characterization, and canonical endpoint (`sInf` / `sSup`) formulas
   for `MeasureTheory.IsBoundedInterval`.
2. **Guarded real essential infimum calculus**: coboundedness on non-null measures, `ae`
   lower-bound equivalence, comparison with set averages, subset antitonicity, and positive affine
   calculus for `essInf` on `ℝ`-valued functions.
3. **Lower mean oscillation and $\mathrm{BLO}$ seminorms**: junk-value-free lower mean oscillation
   `MeasureTheory.bloOscillation`, localized and global $\mathrm{BLO}$ seminorms and membership
   predicates (`MeasureTheory.bloSeminormOn`, `MeasureTheory.bloSeminorm`,
   `MeasureTheory.MemBLOOn`, `MeasureTheory.MemBLO`, `MeasureTheory.bloSeminormOnReal`,
   `MeasureTheory.bloSeminormReal`), and the `setAverage - essInf` characterization.
4. **Restriction, positive affine invariance, subadditivity, and vanishing**: domain restriction
   monotonicity, positive affine covariance, convex-cone subadditivity, translation and nonzero
   dilation invariance, and the almost-everywhere constancy characterization of vanishing
   seminorms.

Coifman--Rochberg embeddings into $\mathrm{BMO}$, the symmetric intersection with $L^\infty$, and
canonical logarithmic separation witnesses are developed in
`PaperLib.MeasureTheory.Function.BoundedLowerOscillation.CoifmanRochberg`.

## Main declarations

* `MeasureTheory.bloOscillation`, `MeasureTheory.bloSeminormOn`, `MeasureTheory.bloSeminorm`,
  `MeasureTheory.MemBLOOn`, `MeasureTheory.MemBLO`, `MeasureTheory.bloSeminormOnReal`,
  `MeasureTheory.bloSeminormReal`.
* `MeasureTheory.isBoundedInterval_iff_ordConnected`,
  `MeasureTheory.IsBoundedInterval.measurableSet`, `MeasureTheory.IsBoundedInterval.volumeReal_eq`,
  `MeasureTheory.le_essInf_iff_ae_le`,
  `MeasureTheory.bloOscillation_eq_ofReal_setAverage_sub_essInf`,
  `MeasureTheory.bloSeminormOnReal_eq_sSup`.
* `MeasureTheory.bloSeminormOn_const_mul_add_of_pos`, `MeasureTheory.bloSeminormOn_add_le`,
  `MeasureTheory.bloSeminorm_comp_add_right`, `MeasureTheory.bloSeminorm_comp_mul_left`,
  `MeasureTheory.bloSeminormOn_eq_zero_iff`, `MeasureTheory.bloSeminorm_eq_zero_iff`.

## References

* Chao Zhang, *Sharp constants in the one-sided John-Nirenberg inequality for functions of
  bounded lower oscillation*, arXiv:2608.10892 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Bounded Interval Geometry and Measurability -/

section BoundedIntervalGeometry

private lemma sInf_eq_and_sSup_eq_of_Ioo_subset_subset_Icc {I : Set ℝ} {a b : ℝ} (hab : a < b)
    (hlo : Ioo a b ⊆ I) (hhi : I ⊆ Icc a b) : sInf I = a ∧ sSup I = b := by
  have hne : I.Nonempty := ⟨(a + b) / 2, hlo ⟨by linarith, by linarith⟩⟩
  have hbdd_lo : BddBelow I := ⟨a, fun x hx ↦ (hhi hx).1⟩
  have hbdd_hi : BddAbove I := ⟨b, fun x hx ↦ (hhi hx).2⟩
  refine ⟨le_antisymm ?_ (le_csInf hne fun x hx ↦ (hhi hx).1),
    le_antisymm (csSup_le hne fun x hx ↦ (hhi hx).2) ?_⟩
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    exact (csInf_le hbdd_lo (hlo ⟨lt_min (by linarith) (by linarith),
      (min_le_left _ _).trans_lt (by linarith)⟩)).trans (min_le_right ((a + b) / 2) (a + ε))
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hle := le_csSup hbdd_hi (hlo ⟨lt_of_lt_of_le (by linarith)
      (le_max_left ((a + b) / 2) (b - ε / 2)), max_lt (by linarith) (by linarith)⟩)
    linarith [le_max_right ((a + b) / 2) (b - ε / 2)]

/-- Every nondegenerate bounded interval `I : Set ℝ` is Borel measurable. -/
theorem IsBoundedInterval.measurableSet {I : Set ℝ} (hI : IsBoundedInterval I) :
    MeasurableSet I := by
  obtain ⟨a, b, _, hlo, hhi⟩ := isBoundedInterval_iff.mp hI
  have hsub : I \ Ioo a b ⊆ ({a, b} : Set ℝ) := fun x hx ↦ by
    rcases eq_or_lt_of_le (hhi hx.1).1 with rfl | hax
    · exact mem_insert a {b}
    · rcases eq_or_lt_of_le (hhi hx.1).2 with rfl | hxb
      · exact mem_insert_of_mem a rfl
      · exact (hx.2 ⟨hax, hxb⟩).elim
  rw [← union_sdiff_cancel hlo]
  exact measurableSet_Ioo.union (((finite_singleton b).insert a).subset hsub).measurableSet

/-- Every nondegenerate bounded interval `I : Set ℝ` has strictly positive Lebesgue measure. -/
theorem IsBoundedInterval.volume_pos {I : Set ℝ} (hI : IsBoundedInterval I) : 0 < volume I :=
  (hI.exists_ball_ae_eq).choose_spec.choose_spec.2.2.2.2.1

/-- Every nondegenerate bounded interval `I : Set ℝ` has finite Lebesgue measure. -/
theorem IsBoundedInterval.volume_lt_top {I : Set ℝ} (hI : IsBoundedInterval I) : volume I < ∞ :=
  (hI.exists_ball_ae_eq).choose_spec.choose_spec.2.2.2.2.2

/-- Every nondegenerate bounded interval `I : Set ℝ` has positive real Lebesgue measure. -/
theorem IsBoundedInterval.volumeReal_pos {I : Set ℝ} (hI : IsBoundedInterval I) :
    0 < volume.real I :=
  ENNReal.toReal_pos hI.volume_pos.ne' hI.volume_lt_top.ne

/-- Order-theoretic characterization of nondegenerate bounded intervals on `ℝ`. -/
theorem isBoundedInterval_iff_ordConnected {I : Set ℝ} :
    IsBoundedInterval I ↔ OrdConnected I ∧ Bornology.IsBounded I ∧ I.Nontrivial := by
  rw [isBoundedInterval_iff]
  refine ⟨fun ⟨a, b, hab, hlo, hhi⟩ ↦ ?_, fun ⟨hord, hbdd, hnt⟩ ↦ ?_⟩
  · refine ⟨⟨fun x hx y hy z hz ↦ ?_⟩, (Metric.isBounded_Icc a b).subset hhi,
      ⟨a + (b - a) / 3, hlo ⟨by linarith, by linarith⟩,
        a + 2 * (b - a) / 3, hlo ⟨by linarith, by linarith⟩, by linarith⟩⟩
    rcases eq_or_lt_of_le hz.1 with rfl | hxz
    · exact hx
    · rcases eq_or_lt_of_le hz.2 with rfl | hzy
      · exact hy
      · exact hlo ⟨(hhi hx).1.trans_lt hxz, hzy.trans_le (hhi hy).2⟩
  · obtain ⟨x, hx, y, hy, hxy⟩ := hnt
    have hab : sInf I < sSup I := by
      rcases lt_or_gt_of_ne hxy with hlt | hlt
      · exact (csInf_le hbdd.bddBelow hx).trans_lt (hlt.trans_le (le_csSup hbdd.bddAbove hy))
      · exact (csInf_le hbdd.bddBelow hy).trans_lt (hlt.trans_le (le_csSup hbdd.bddAbove hx))
    refine ⟨sInf I, sSup I, hab, fun z hz ↦ ?_,
      fun z hz ↦ ⟨csInf_le hbdd.bddBelow hz, le_csSup hbdd.bddAbove hz⟩⟩
    obtain ⟨u, hu, huz⟩ := exists_lt_of_csInf_lt ⟨x, hx⟩ hz.1
    obtain ⟨v, hv, hzv⟩ := exists_lt_of_lt_csSup ⟨x, hx⟩ hz.2
    exact hord.out hu hv ⟨huz.le, hzv.le⟩

/-- For any nondegenerate bounded interval `I`, `sInf I < sSup I`. -/
theorem IsBoundedInterval.sInf_lt_sSup {I : Set ℝ} (hI : IsBoundedInterval I) :
    sInf I < sSup I := by
  obtain ⟨a, b, hab, hlo, hhi⟩ := isBoundedInterval_iff.mp hI
  obtain ⟨ha, hb⟩ := sInf_eq_and_sSup_eq_of_Ioo_subset_subset_Icc hab hlo hhi
  rwa [ha, hb]

/-- Every nondegenerate bounded interval `I` contains `Ioo (sInf I) (sSup I)`. -/
theorem IsBoundedInterval.Ioo_sInf_sSup_subset {I : Set ℝ} (hI : IsBoundedInterval I) :
    Ioo (sInf I) (sSup I) ⊆ I := by
  obtain ⟨a, b, hab, hlo, hhi⟩ := isBoundedInterval_iff.mp hI
  obtain ⟨ha, hb⟩ := sInf_eq_and_sSup_eq_of_Ioo_subset_subset_Icc hab hlo hhi
  rwa [ha, hb]

/-- Every nondegenerate bounded interval `I` is contained in `Icc (sInf I) (sSup I)`. -/
theorem IsBoundedInterval.subset_Icc_sInf_sSup {I : Set ℝ} (hI : IsBoundedInterval I) :
    I ⊆ Icc (sInf I) (sSup I) := by
  obtain ⟨a, b, hab, hlo, hhi⟩ := isBoundedInterval_iff.mp hI
  obtain ⟨ha, hb⟩ := sInf_eq_and_sSup_eq_of_Ioo_subset_subset_Icc hab hlo hhi
  rwa [ha, hb]

/-- Every nondegenerate bounded interval `I` agrees almost everywhere with
`Ioo (sInf I) (sSup I)`. -/
theorem IsBoundedInterval.ae_eq_Ioo_sInf_sSup {I : Set ℝ} (hI : IsBoundedInterval I) :
    I =ᵐ[volume] Ioo (sInf I) (sSup I) :=
  ae_eq_set.mpr
    ⟨measure_mono_null (sdiff_subset_sdiff_left hI.subset_Icc_sInf_sSup)
        (ae_eq_set.mp Ioo_ae_eq_Icc).2,
      measure_mono_null (sdiff_eq_empty.mpr hI.Ioo_sInf_sSup_subset ▸ subset_rfl) measure_empty⟩

/-- The real Lebesgue measure of a nondegenerate bounded interval `I` equals `sSup I - sInf I`. -/
theorem IsBoundedInterval.volumeReal_eq {I : Set ℝ} (hI : IsBoundedInterval I) :
    volume.real I = sSup I - sInf I := by
  rw [measureReal_def, measure_congr hI.ae_eq_Ioo_sInf_sSup, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hI.sInf_lt_sSup.le)]

end BoundedIntervalGeometry

/-! ### 2. Guarded Real `essInf` Calculus -/

section EssInfCalculus

private lemma restrict_ne_zero_of_measure_ne_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : μ s ≠ 0) : μ.restrict s ≠ 0 := fun h0 ↦
  hs (by simpa using congrArg (fun ν : Measure α ↦ ν univ) h0)

/-- On any nonzero measure space, every real-valued function is cobounded below with respect to
`ae μ`. -/
theorem isCoboundedUnder_ge_ae_of_ne_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (hμ : μ ≠ 0) (f : α → ℝ) : Filter.IsCoboundedUnder (· ≥ ·) (ae μ) f := by
  have : (ae μ).NeBot := ae_neBot.mpr hμ
  by_contra hnot
  have hall : ∀ n : ℕ, ∀ᵐ x ∂μ, (n : ℝ) ≤ f x := fun n ↦ by
    rw [IsCoboundedUnder, IsCobounded] at hnot
    push Not at hnot
    obtain ⟨b, hb, hnb⟩ := hnot n
    rw [eventually_map] at hb
    exact hb.mono fun _ hx ↦ hnb.le.trans hx
  obtain ⟨x, hx⟩ := (ae_all_iff.mpr hall).exists
  obtain ⟨n, hn⟩ := exists_nat_gt (f x)
  exact (hn.trans_le (hx n)).false

/-- If `f : α → ℝ` has an almost-everywhere real lower bound, then `essInf f μ ≤ f x` `μ`-a.e. -/
theorem ae_essInf_le_of_bddBelow {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hbdd : ∃ m : ℝ, ∀ᵐ x ∂μ, m ≤ f x) : ∀ᵐ x ∂μ, essInf f μ ≤ f x := by
  obtain ⟨m, hm⟩ := hbdd
  exact ae_essInf_le ⟨m, by rwa [eventually_map]⟩

/-- For `μ ≠ 0` and `f` essentially bounded below, `c ≤ essInf f μ` iff `c ≤ f x` `μ`-a.e. -/
theorem le_essInf_iff_ae_le {α : Type*} [MeasurableSpace α] {μ : Measure α} (hμ : μ ≠ 0)
    {f : α → ℝ} (hbdd : ∃ m : ℝ, ∀ᵐ x ∂μ, m ≤ f x) {c : ℝ} :
    c ≤ essInf f μ ↔ ∀ᵐ x ∂μ, c ≤ f x :=
  ⟨fun hc ↦ (ae_essInf_le_of_bddBelow hbdd).mono fun _ hx ↦ hc.trans hx,
    fun hc ↦ le_essInf_of_ae_le c hc (isCoboundedUnder_ge_ae_of_ne_zero hμ f)⟩

/-- On `s` with `0 < μ s < ∞`, `essInf f (μ.restrict s) ≤ ⨍ x in s, f x ∂μ`. -/
theorem essInf_le_setAverage {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    (hs₀ : μ s ≠ 0) (hs_top : μ s ≠ ∞) {f : α → ℝ} (hf : IntegrableOn f s μ)
    (hbdd : ∃ m : ℝ, ∀ᵐ x ∂μ.restrict s, m ≤ f x) :
    essInf f (μ.restrict s) ≤ ⨍ x in s, f x ∂μ := by
  let m₀ : ℝ := essInf f (μ.restrict s)
  have hle_int : ∫ x in s, m₀ ∂μ ≤ ∫ x in s, f x ∂μ :=
    integral_mono_ae (integrableOn_const hs_top) hf (ae_essInf_le_of_bddBelow hbdd)
  calc m₀ = ⨍ x in s, m₀ ∂μ := (setAverage_const hs₀ hs_top m₀).symm
    _ = (μ.real s)⁻¹ * ∫ x in s, m₀ ∂μ := by rw [setAverage_eq, smul_eq_mul]
    _ ≤ (μ.real s)⁻¹ * ∫ x in s, f x ∂μ :=
        mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr measureReal_nonneg)
    _ = ⨍ x in s, f x ∂μ := by rw [setAverage_eq, smul_eq_mul]

/-- Subset antitonicity of `essInf` when `s ⊆ t`, `μ s ≠ 0`, and `f` is bounded below on `t`. -/
theorem essInf_mono_subset {α : Type*} [MeasurableSpace α] {μ : Measure α} {s t : Set α}
    (hst : s ⊆ t) (hs₀ : μ s ≠ 0) {f : α → ℝ}
    (hbdd : ∃ m : ℝ, ∀ᵐ x ∂μ.restrict t, m ≤ f x) :
    essInf f (μ.restrict t) ≤ essInf f (μ.restrict s) :=
  le_essInf_of_ae_le _ (ae_restrict_of_ae_restrict_of_subset hst (ae_essInf_le_of_bddBelow hbdd))
    (isCoboundedUnder_ge_ae_of_ne_zero (restrict_ne_zero_of_measure_ne_zero hs₀) f)

/-- Adding a constant shifts `essInf` when `μ ≠ 0` and `f` is essentially bounded below. -/
theorem essInf_add_const {α : Type*} [MeasurableSpace α] {μ : Measure α} (hμ : μ ≠ 0)
    {f : α → ℝ} (hbdd : ∃ m : ℝ, ∀ᵐ x ∂μ, m ≤ f x) (c : ℝ) :
    essInf (fun x ↦ f x + c) μ = essInf f μ + c := by
  obtain ⟨m, hm⟩ := hbdd
  have hbdd' : ∃ m' : ℝ, ∀ᵐ x ∂μ, m' ≤ f x + c :=
    ⟨m + c, hm.mono fun _ hx ↦ add_le_add_left hx c⟩
  refine le_antisymm ?_ ?_
  · rw [← sub_le_iff_le_add, le_essInf_iff_ae_le hμ ⟨m, hm⟩]
    exact (ae_essInf_le_of_bddBelow hbdd').mono fun _ hx ↦ by linarith
  · rw [le_essInf_iff_ae_le hμ hbdd']
    exact (ae_essInf_le_of_bddBelow ⟨m, hm⟩).mono fun _ hx ↦ by linarith

/-- Subtracting a constant shifts `essInf` when `μ ≠ 0` and `f` is essentially bounded below. -/
theorem essInf_sub_const {α : Type*} [MeasurableSpace α] {μ : Measure α} (hμ : μ ≠ 0)
    {f : α → ℝ} (hbdd : ∃ m : ℝ, ∀ᵐ x ∂μ, m ≤ f x) (c : ℝ) :
    essInf (fun x ↦ f x - c) μ = essInf f μ - c := by
  simpa only [sub_eq_add_neg] using essInf_add_const hμ hbdd (-c)

/-- Nonnegative scalar homogeneity of `essInf` when `μ ≠ 0` and `f` is bounded below. -/
theorem essInf_const_mul_of_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α} (hμ : μ ≠ 0)
    {f : α → ℝ} (hbdd : ∃ m : ℝ, ∀ᵐ x ∂μ, m ≤ f x) {a : ℝ} (ha : 0 ≤ a) :
    essInf (fun x ↦ a * f x) μ = a * essInf f μ := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [essInf_const _ hμ]
  · obtain ⟨m, hm⟩ := hbdd
    have hbdd' : ∃ m' : ℝ, ∀ᵐ x ∂μ, m' ≤ a * f x :=
      ⟨a * m, hm.mono fun _ hx ↦ mul_le_mul_of_nonneg_left hx ha_pos.le⟩
    refine le_antisymm ?_ ?_
    · rw [← div_le_iff₀' ha_pos, le_essInf_iff_ae_le hμ ⟨m, hm⟩]
      exact (ae_essInf_le_of_bddBelow hbdd').mono fun _ hx ↦ (div_le_iff₀' ha_pos).mpr hx
    · rw [le_essInf_iff_ae_le hμ hbdd']
      exact (ae_essInf_le_of_bddBelow ⟨m, hm⟩).mono fun _ hx ↦
        mul_le_mul_of_nonneg_left hx ha_pos.le

end EssInfCalculus

/-! ### 3. Lower Mean Oscillation and Bounded Lower Oscillation Seminorms -/

section BLOSeminorms

/-- Lower mean oscillation of `f : ℝ → ℝ` on `s : Set ℝ` with respect to `μ`: `0` if `μ s = 0`,
`essSup_s ENNReal.ofReal (f_s - f)` if `f` is integrable on `s`, and `∞` otherwise. -/
noncomputable def bloOscillation (f : ℝ → ℝ) (s : Set ℝ)
    (μ : Measure ℝ := by volume_tac) : ℝ≥0∞ :=
  have := Classical.propDecidable (IntegrableOn f s μ)
  if μ s = 0 then 0
  else if IntegrableOn f s μ then
    essSup (fun y ↦ ENNReal.ofReal ((⨍ z in s, f z ∂μ) - f y)) (μ.restrict s)
  else ∞

/-- Definitional unfolding of `MeasureTheory.bloOscillation`. -/
theorem bloOscillation_def (f : ℝ → ℝ) (s : Set ℝ) (μ : Measure ℝ) :
    bloOscillation f s μ =
      (have := Classical.propDecidable (IntegrableOn f s μ)
       if μ s = 0 then 0
       else if IntegrableOn f s μ then
         essSup (fun y ↦ ENNReal.ofReal ((⨍ z in s, f z ∂μ) - f y)) (μ.restrict s)
       else ∞) := rfl

/-- On a `μ`-null set, `MeasureTheory.bloOscillation` vanishes. -/
theorem bloOscillation_of_measure_zero {f : ℝ → ℝ} {s : Set ℝ} {μ : Measure ℝ} (hs : μ s = 0) :
    bloOscillation f s μ = 0 := by
  simp [bloOscillation_def, hs]

/-- On a positive-measure set where `f` is not integrable, `bloOscillation` equals `∞`. -/
theorem bloOscillation_of_not_integrableOn {f : ℝ → ℝ} {s : Set ℝ} {μ : Measure ℝ}
    (hs : μ s ≠ 0) (hf : ¬ IntegrableOn f s μ) : bloOscillation f s μ = ∞ := by
  simp [bloOscillation_def, hs, hf]

/-- On a positive-measure set where `f` is integrable, `bloOscillation` equals the essential
supremum of `ENNReal.ofReal ((⨍ z in s, f z ∂μ) - f y)` on `μ.restrict s`. -/
theorem bloOscillation_of_integrableOn {f : ℝ → ℝ} {s : Set ℝ} {μ : Measure ℝ}
    (hs : μ s ≠ 0) (hf : IntegrableOn f s μ) :
    bloOscillation f s μ =
      essSup (fun y ↦ ENNReal.ofReal ((⨍ z in s, f z ∂μ) - f y)) (μ.restrict s) := by
  simp [bloOscillation_def, hs, hf]

/-- `MeasureTheory.bloOscillation` depends only on the `μ.restrict s`-a.e. class of `f`. -/
theorem bloOscillation_congr_ae {f g : ℝ → ℝ} {s : Set ℝ} {μ : Measure ℝ}
    (h : f =ᵐ[μ.restrict s] g) : bloOscillation f s μ = bloOscillation g s μ := by
  by_cases hs : μ s = 0
  · simp [bloOscillation_of_measure_zero hs]
  · have hint : IntegrableOn f s μ ↔ IntegrableOn g s μ := integrable_congr h
    by_cases hf : IntegrableOn f s μ
    · rw [bloOscillation_of_integrableOn hs hf, bloOscillation_of_integrableOn hs (hint.mp hf)]
      have havg : ⨍ z in s, f z ∂μ = ⨍ z in s, g z ∂μ := average_congr h
      exact essSup_congr_ae (h.mono fun y hy ↦ by dsimp only; rw [havg, hy])
    · rw [bloOscillation_of_not_integrableOn hs hf,
        bloOscillation_of_not_integrableOn hs (fun hg ↦ hf (hint.mpr hg))]

/-- `MeasureTheory.bloOscillation` is invariant under `μ`-almost-everywhere set congruence. -/
theorem bloOscillation_congr_set {f : ℝ → ℝ} {s t : Set ℝ} {μ : Measure ℝ} (hst : s =ᵐ[μ] t) :
    bloOscillation f s μ = bloOscillation f t μ := by
  have hμ : μ s = μ t := measure_congr hst
  have hrest : μ.restrict s = μ.restrict t := Measure.restrict_congr_set hst
  unfold bloOscillation IntegrableOn
  rw [hμ, hrest]

/-- On `s` with `0 < μ s < ∞` where `f` is integrable and bounded below, `bloOscillation f s μ`
equals `ENNReal.ofReal ((⨍ x in s, f x ∂μ) - essInf f (μ.restrict s))`. -/
theorem bloOscillation_eq_ofReal_setAverage_sub_essInf {f : ℝ → ℝ} {s : Set ℝ} {μ : Measure ℝ}
    (hs₀ : μ s ≠ 0) (hs_top : μ s ≠ ∞) (hf : IntegrableOn f s μ)
    (hbdd : ∃ m : ℝ, ∀ᵐ x ∂μ.restrict s, m ≤ f x) :
    bloOscillation f s μ = ENNReal.ofReal ((⨍ x in s, f x ∂μ) - essInf f (μ.restrict s)) := by
  rw [bloOscillation_of_integrableOn hs₀ hf]
  let A : ℝ := ⨍ x in s, f x ∂μ
  let m₀ : ℝ := essInf f (μ.restrict s)
  have hm₀A : m₀ ≤ A := essInf_le_setAverage hs₀ hs_top hf hbdd
  have hμs : μ.restrict s ≠ 0 := restrict_ne_zero_of_measure_ne_zero hs₀
  refine le_antisymm ?_ ?_
  · exact essSup_le_of_ae_le _ ((ae_essInf_le_of_bddBelow hbdd).mono fun y hy ↦
      ENNReal.ofReal_le_ofReal (by linarith))
  · rcases eq_or_lt_of_le (sub_nonneg.mpr hm₀A) with hzero | hpos
    · rw [← hzero, ENNReal.ofReal_zero]
      exact bot_le
    · refine le_of_forall_lt fun c hc ↦ ?_
      have hc_top : c ≠ ∞ := (hc.trans_le le_top).ne_top
      have hc_real : c.toReal < A - m₀ := by
        rw [← ENNReal.ofReal_lt_ofReal_iff hpos, ENNReal.ofReal_toReal hc_top]; exact hc
      let ε : ℝ := (A - m₀ - c.toReal) / 2
      have hε : 0 < ε := by dsimp [ε]; linarith
      have hnot_ae : ¬ (∀ᵐ y ∂μ.restrict s, m₀ + ε ≤ f y) := fun hae ↦ by
        linarith [(le_essInf_iff_ae_le hμs hbdd).mpr hae]
      by_contra hlt
      push Not at hlt
      let g : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (A - f y)
      refine hnot_ae (((ENNReal.ae_le_essSup g).mono fun y hy ↦ hy.trans hlt).mono fun y hy ↦ ?_)
      have hAy : A - f y ≤ c.toReal := by
        rcases le_or_gt (A - f y) 0 with hnp | _
        · exact hnp.trans ENNReal.toReal_nonneg
        · rw [← ENNReal.ofReal_toReal hc_top] at hy
          exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hy
      dsimp [ε]; linarith

/-- On `s` with `0 < μ s < ∞`, `bloOscillation f s μ < ∞` iff `f` is integrable and essentially
bounded below on `s`. -/
theorem bloOscillation_lt_top_iff {f : ℝ → ℝ} {s : Set ℝ} {μ : Measure ℝ}
    (hs₀ : μ s ≠ 0) (hs_top : μ s ≠ ∞) :
    bloOscillation f s μ < ∞ ↔ IntegrableOn f s μ ∧ ∃ m : ℝ, ∀ᵐ x ∂μ.restrict s, m ≤ f x := by
  refine ⟨fun hlt ↦ ?_, fun ⟨hf, hbdd⟩ ↦ ?_⟩
  · by_cases hf : IntegrableOn f s μ
    · rw [bloOscillation_of_integrableOn hs₀ hf] at hlt
      let g : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal ((⨍ z in s, f z ∂μ) - f y)
      let M : ℝ := (essSup g (μ.restrict s)).toReal
      refine ⟨hf, ⟨(⨍ z in s, f z ∂μ) - M, (ENNReal.ae_le_essSup g).mono fun x hx ↦ ?_⟩⟩
      have hsub : (⨍ z in s, f z ∂μ) - f x ≤ M := by
        rcases le_or_gt ((⨍ z in s, f z ∂μ) - f x) 0 with hnp | _
        · exact hnp.trans ENNReal.toReal_nonneg
        · have hx' : ENNReal.ofReal ((⨍ z in s, f z ∂μ) - f x) ≤ ENNReal.ofReal M :=
            hx.trans_eq (ENNReal.ofReal_toReal hlt.ne).symm
          exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hx'
      linarith
    · rw [bloOscillation_of_not_integrableOn hs₀ hf] at hlt
      exact (lt_irrefl ∞ hlt).elim
  · rw [bloOscillation_eq_ofReal_setAverage_sub_essInf hs₀ hs_top hf hbdd]
    exact ENNReal.ofReal_lt_top

/-- Localized $\mathrm{BLO}$ seminorm of `f : ℝ → ℝ` on `I₀ : Set ℝ` in `ℝ≥0∞`. -/
noncomputable def bloSeminormOn (f : ℝ → ℝ) (I₀ : Set ℝ) : ℝ≥0∞ :=
  ⨆ (I : Set ℝ) (_ : I ⊆ I₀) (_ : IsBoundedInterval I), bloOscillation f I volume

/-- Definitional unfolding of `MeasureTheory.bloSeminormOn`. -/
theorem bloSeminormOn_def (f : ℝ → ℝ) (I₀ : Set ℝ) :
    bloSeminormOn f I₀ =
      ⨆ (I : Set ℝ) (_ : I ⊆ I₀) (_ : IsBoundedInterval I), bloOscillation f I volume := rfl

/-- Global $\mathrm{BLO}$ seminorm of `f : ℝ → ℝ` on `ℝ` in `ℝ≥0∞`. -/
noncomputable def bloSeminorm (f : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ (I : Set ℝ) (_ : IsBoundedInterval I), bloOscillation f I volume

/-- Definitional unfolding of `MeasureTheory.bloSeminorm`. -/
theorem bloSeminorm_def (f : ℝ → ℝ) :
    bloSeminorm f = ⨆ (I : Set ℝ) (_ : IsBoundedInterval I), bloOscillation f I volume := rfl

/-- On any bounded subinterval `I ⊆ I₀`, `bloOscillation f I volume ≤ bloSeminormOn f I₀`. -/
theorem bloOscillation_le_bloSeminormOn {f : ℝ → ℝ} {I₀ I : Set ℝ} (hsub : I ⊆ I₀)
    (hI : IsBoundedInterval I) : bloOscillation f I volume ≤ bloSeminormOn f I₀ := by
  rw [bloSeminormOn_def]
  exact le_iSup₂_of_le I hsub (le_iSup_of_le hI le_rfl)

/-- On any bounded interval `I`, `bloOscillation f I volume ≤ bloSeminorm f`. -/
theorem bloOscillation_le_bloSeminorm {f : ℝ → ℝ} {I : Set ℝ} (hI : IsBoundedInterval I) :
    bloOscillation f I volume ≤ bloSeminorm f := by
  rw [bloSeminorm_def]
  exact le_iSup₂_of_le I hI le_rfl

/-- Localized $\mathrm{BLO}$ membership on `I₀`. -/
def MemBLOOn (f : ℝ → ℝ) (I₀ : Set ℝ) : Prop :=
  IntegrableOn f I₀ volume ∧ bloSeminormOn f I₀ < ∞

/-- Definitional unfolding of `MeasureTheory.MemBLOOn`. -/
theorem memBLOOn_def (f : ℝ → ℝ) (I₀ : Set ℝ) :
    MemBLOOn f I₀ = (IntegrableOn f I₀ volume ∧ bloSeminormOn f I₀ < ∞) := rfl

@[simp, grind =]
theorem memBLOOn_iff {f : ℝ → ℝ} {I₀ : Set ℝ} :
    MemBLOOn f I₀ ↔ IntegrableOn f I₀ volume ∧ bloSeminormOn f I₀ < ∞ := Iff.rfl

/-- Global $\mathrm{BLO}$ membership on `ℝ`. -/
def MemBLO (f : ℝ → ℝ) : Prop :=
  LocallyIntegrable f volume ∧ bloSeminorm f < ∞

/-- Definitional unfolding of `MeasureTheory.MemBLO`. -/
theorem memBLO_def (f : ℝ → ℝ) :
    MemBLO f = (LocallyIntegrable f volume ∧ bloSeminorm f < ∞) := rfl

@[simp, grind =]
theorem memBLO_iff {f : ℝ → ℝ} :
    MemBLO f ↔ LocallyIntegrable f volume ∧ bloSeminorm f < ∞ := Iff.rfl

/-- Real-valued localized $\mathrm{BLO}$ seminorm `(bloSeminormOn f I₀).toReal`. -/
noncomputable def bloSeminormOnReal (f : ℝ → ℝ) (I₀ : Set ℝ) : ℝ :=
  (bloSeminormOn f I₀).toReal

/-- Definitional unfolding of `MeasureTheory.bloSeminormOnReal`. -/
theorem bloSeminormOnReal_def (f : ℝ → ℝ) (I₀ : Set ℝ) :
    bloSeminormOnReal f I₀ = (bloSeminormOn f I₀).toReal := rfl

/-- Real-valued global $\mathrm{BLO}$ seminorm `(bloSeminorm f).toReal`. -/
noncomputable def bloSeminormReal (f : ℝ → ℝ) : ℝ :=
  (bloSeminorm f).toReal

/-- Definitional unfolding of `MeasureTheory.bloSeminormReal`. -/
theorem bloSeminormReal_def (f : ℝ → ℝ) :
    bloSeminormReal f = (bloSeminorm f).toReal := rfl

/-- Nonnegativity of `MeasureTheory.bloSeminormOnReal`. -/
theorem bloSeminormOnReal_nonneg (f : ℝ → ℝ) (I₀ : Set ℝ) : 0 ≤ bloSeminormOnReal f I₀ :=
  ENNReal.toReal_nonneg

/-- Nonnegativity of `MeasureTheory.bloSeminormReal`. -/
theorem bloSeminormReal_nonneg (f : ℝ → ℝ) : 0 ≤ bloSeminormReal f :=
  ENNReal.toReal_nonneg

/-- For `f ∈ BLO(I₀)`, `ENNReal.ofReal (bloSeminormOnReal f I₀) = bloSeminormOn f I₀`. -/
theorem ofReal_bloSeminormOnReal {f : ℝ → ℝ} {I₀ : Set ℝ} (hf : MemBLOOn f I₀) :
    ENNReal.ofReal (bloSeminormOnReal f I₀) = bloSeminormOn f I₀ :=
  ENNReal.ofReal_toReal hf.2.ne

/-- For `f ∈ BLO(ℝ)`, `ENNReal.ofReal (bloSeminormReal f) = bloSeminorm f`. -/
theorem ofReal_bloSeminormReal {f : ℝ → ℝ} (hf : MemBLO f) :
    ENNReal.ofReal (bloSeminormReal f) = bloSeminorm f :=
  ENNReal.ofReal_toReal hf.2.ne

/-- Integrability projection from `MeasureTheory.MemBLOOn`. -/
theorem MemBLOOn.integrableOn {f : ℝ → ℝ} {I₀ : Set ℝ} (hf : MemBLOOn f I₀) :
    IntegrableOn f I₀ volume := hf.1

/-- Finiteness of the localized $\mathrm{BLO}$ seminorm from `MeasureTheory.MemBLOOn`. -/
theorem MemBLOOn.bloSeminormOn_lt_top {f : ℝ → ℝ} {I₀ : Set ℝ} (hf : MemBLOOn f I₀) :
    bloSeminormOn f I₀ < ∞ := hf.2

/-- Restriction of integrability to any subset `I ⊆ I₀` for `f ∈ BLO(I₀)`. -/
theorem MemBLOOn.integrableOn_subset {f : ℝ → ℝ} {I₀ I : Set ℝ} (hf : MemBLOOn f I₀)
    (hsub : I ⊆ I₀) : IntegrableOn f I volume :=
  hf.1.mono_set hsub

/-- Every `f ∈ BLO(I₀)` is essentially bounded below on each bounded subinterval `I ⊆ I₀`. -/
theorem MemBLOOn.bddBelow_ae_restrict {f : ℝ → ℝ} {I₀ I : Set ℝ} (hf : MemBLOOn f I₀)
    (hsub : I ⊆ I₀) (hI : IsBoundedInterval I) :
    ∃ m : ℝ, ∀ᵐ x ∂volume.restrict I, m ≤ f x :=
  ((bloOscillation_lt_top_iff hI.volume_pos.ne' hI.volume_lt_top.ne).mp
    ((bloOscillation_le_bloSeminormOn hsub hI).trans_lt hf.2)).2

/-- For `f ∈ BLO(I₀)` and bounded `I ⊆ I₀`, `essInf f (volume.restrict I) ≤ f x` a.e. on `I`. -/
theorem MemBLOOn.ae_essInf_le {f : ℝ → ℝ} {I₀ I : Set ℝ} (hf : MemBLOOn f I₀)
    (hsub : I ⊆ I₀) (hI : IsBoundedInterval I) :
    ∀ᵐ x ∂volume.restrict I, essInf f (volume.restrict I) ≤ f x :=
  ae_essInf_le_of_bddBelow (hf.bddBelow_ae_restrict hsub hI)

/-- Fundamental $\mathrm{BLO}$ bound `(⨍ x in I, f x) - essInf f (volume.restrict I) ≤
bloSeminormOnReal f I₀` on bounded subintervals `I ⊆ I₀`. -/
theorem MemBLOOn.setAverage_sub_essInf_le {f : ℝ → ℝ} {I₀ I : Set ℝ} (hf : MemBLOOn f I₀)
    (hsub : I ⊆ I₀) (hI : IsBoundedInterval I) :
    (⨍ x in I, f x) - essInf f (volume.restrict I) ≤ bloSeminormOnReal f I₀ := by
  have hle : ENNReal.ofReal ((⨍ x in I, f x) - essInf f (volume.restrict I)) ≤
      ENNReal.ofReal (bloSeminormOnReal f I₀) := by
    rw [← bloOscillation_eq_ofReal_setAverage_sub_essInf hI.volume_pos.ne' hI.volume_lt_top.ne
      (hf.integrableOn_subset hsub) (hf.bddBelow_ae_restrict hsub hI),
      ofReal_bloSeminormOnReal hf]
    exact bloOscillation_le_bloSeminormOn hsub hI
  exact (ENNReal.ofReal_le_ofReal_iff (bloSeminormOnReal_nonneg f I₀)).mp hle

/-- Characterization of `bloSeminormOnReal f I₀ ≤ B` (`0 ≤ B`) via subinterval oscillations. -/
theorem MemBLOOn.bloSeminormOnReal_le_iff {f : ℝ → ℝ} {I₀ : Set ℝ} (hf : MemBLOOn f I₀)
    {B : ℝ} (hB : 0 ≤ B) :
    bloSeminormOnReal f I₀ ≤ B ↔
      ∀ ⦃I : Set ℝ⦄, I ⊆ I₀ → IsBoundedInterval I →
        (⨍ x in I, f x) - essInf f (volume.restrict I) ≤ B := by
  refine ⟨fun hle I hsub hI ↦ (hf.setAverage_sub_essInf_le hsub hI).trans hle, fun h ↦ ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hB, ofReal_bloSeminormOnReal hf, bloSeminormOn_def]
  refine iSup₂_le fun I hsub ↦ iSup_le fun hI ↦ ?_
  rw [bloOscillation_eq_ofReal_setAverage_sub_essInf hI.volume_pos.ne' hI.volume_lt_top.ne
    (hf.integrableOn_subset hsub) (hf.bddBelow_ae_restrict hsub hI)]
  exact ENNReal.ofReal_le_ofReal (h hsub hI)

/-- Criterion establishing `MemBLOOn f I₀` and `bloSeminormOn f I₀ ≤ ENNReal.ofReal B` (`0 ≤ B`). -/
theorem memBLOOn_of_forall_setAverage_sub_essInf_le {f : ℝ → ℝ} {I₀ : Set ℝ}
    (hf_int : IntegrableOn f I₀ volume) {B : ℝ} (hB : 0 ≤ B)
    (hbdd : ∀ ⦃I : Set ℝ⦄, I ⊆ I₀ → IsBoundedInterval I →
      (∃ m : ℝ, ∀ᵐ x ∂volume.restrict I, m ≤ f x) ∧
        (⨍ x in I, f x) - essInf f (volume.restrict I) ≤ B) :
    MemBLOOn f I₀ ∧ bloSeminormOn f I₀ ≤ ENNReal.ofReal B := by
  have hle : bloSeminormOn f I₀ ≤ ENNReal.ofReal B := by
    rw [bloSeminormOn_def]
    refine iSup₂_le fun I hsub ↦ iSup_le fun hI ↦ ?_
    obtain ⟨hm, hosc⟩ := hbdd hsub hI
    rw [bloOscillation_eq_ofReal_setAverage_sub_essInf hI.volume_pos.ne' hI.volume_lt_top.ne
      (hf_int.mono_set hsub) hm]
    exact (ENNReal.ofReal_le_ofReal_iff hB).mpr hosc
  exact ⟨⟨hf_int, hle.trans_lt ENNReal.ofReal_lt_top⟩, hle⟩

/-- On a bounded interval `I₀`, `bloSeminormOnReal f I₀` equals the real supremum `sSup` of
`(⨍ x in I, f x) - essInf f (volume.restrict I)` over bounded subintervals `I ⊆ I₀`. -/
theorem bloSeminormOnReal_eq_sSup {f : ℝ → ℝ} {I₀ : Set ℝ} (hI₀ : IsBoundedInterval I₀)
    (hf : MemBLOOn f I₀) :
    bloSeminormOnReal f I₀ =
      sSup ((fun I : Set ℝ ↦ (⨍ x in I, f x) - essInf f (volume.restrict I)) ''
        {I : Set ℝ | I ⊆ I₀ ∧ IsBoundedInterval I}) := by
  let S : Set ℝ := (fun I : Set ℝ ↦ (⨍ x in I, f x) - essInf f (volume.restrict I)) ''
    {I : Set ℝ | I ⊆ I₀ ∧ IsBoundedInterval I}
  have hmem₀ : (⨍ x in I₀, f x) - essInf f (volume.restrict I₀) ∈ S :=
    ⟨I₀, ⟨Subset.rfl, hI₀⟩, rfl⟩
  have hbdd : BddAbove S := ⟨bloSeminormOnReal f I₀, by
    rintro _ ⟨I, ⟨hsub, hI⟩, rfl⟩; exact hf.setAverage_sub_essInf_le hsub hI⟩
  have hsSup_nonneg : 0 ≤ sSup S :=
    (sub_nonneg.mpr (essInf_le_setAverage hI₀.volume_pos.ne' hI₀.volume_lt_top.ne
      hf.integrableOn (hf.bddBelow_ae_restrict Subset.rfl hI₀))).trans (le_csSup hbdd hmem₀)
  refine le_antisymm ?_ (csSup_le ⟨_, hmem₀⟩ fun _ ⟨I, ⟨hsub, hI⟩, hEq⟩ ↦
    hEq ▸ hf.setAverage_sub_essInf_le hsub hI)
  rw [hf.bloSeminormOnReal_le_iff hsSup_nonneg]
  exact fun I hsub hI ↦ le_csSup hbdd ⟨I, ⟨hsub, hI⟩, rfl⟩

end BLOSeminorms

/-! ### 4. Restriction, Positive Affine Invariance, Subadditivity, and Vanishing -/

section RestrictionAndInvariance

/-- Domain monotonicity of `MeasureTheory.bloSeminormOn`. -/
theorem bloSeminormOn_mono {f : ℝ → ℝ} {J I₀ : Set ℝ} (h : J ⊆ I₀) :
    bloSeminormOn f J ≤ bloSeminormOn f I₀ :=
  iSup₂_le fun _ hIJ ↦ iSup_le fun hI ↦ bloOscillation_le_bloSeminormOn (hIJ.trans h) hI

/-- Restriction of `MeasureTheory.MemBLOOn` to a subset `J ⊆ I₀`. -/
theorem MemBLOOn.mono {f : ℝ → ℝ} {J I₀ : Set ℝ} (hf : MemBLOOn f I₀) (h : J ⊆ I₀) :
    MemBLOOn f J :=
  ⟨hf.1.mono_set h, (bloSeminormOn_mono h).trans_lt hf.2⟩

/-- Domain monotonicity of `MeasureTheory.bloSeminormOnReal` for `f ∈ BLO(I₀)`. -/
theorem MemBLOOn.bloSeminormOnReal_mono {f : ℝ → ℝ} {J I₀ : Set ℝ} (hf : MemBLOOn f I₀)
    (h : J ⊆ I₀) : bloSeminormOnReal f J ≤ bloSeminormOnReal f I₀ :=
  ENNReal.toReal_mono hf.2.ne (bloSeminormOn_mono h)

/-- Every localized $\mathrm{BLO}$ seminorm is bounded by the global $\mathrm{BLO}$ seminorm. -/
theorem bloSeminormOn_le_bloSeminorm (f : ℝ → ℝ) (I₀ : Set ℝ) :
    bloSeminormOn f I₀ ≤ bloSeminorm f :=
  iSup₂_le fun _ _ ↦ iSup_le fun hI ↦ bloOscillation_le_bloSeminorm hI

/-- Every global `f ∈ BLO(ℝ)` restricts to `MemBLOOn f I₀` on any bounded interval `I₀`. -/
theorem MemBLO.memBLOOn {f : ℝ → ℝ} (hf : MemBLO f) {I₀ : Set ℝ} (hI₀ : IsBoundedInterval I₀) :
    MemBLOOn f I₀ :=
  ⟨(hf.1.integrableOn_isCompact isCompact_Icc).mono_set hI₀.subset_Icc_sInf_sSup,
    (bloSeminormOn_le_bloSeminorm f I₀).trans_lt hf.2⟩

/-- For `f ∈ BLO(ℝ)`, every localized real seminorm is at most `bloSeminormReal f`. -/
theorem MemBLO.bloSeminormOnReal_le_bloSeminormReal {f : ℝ → ℝ} (hf : MemBLO f) (I₀ : Set ℝ) :
    bloSeminormOnReal f I₀ ≤ bloSeminormReal f :=
  ENNReal.toReal_mono hf.2.ne (bloSeminormOn_le_bloSeminorm f I₀)

/-- Constant functions have zero localized $\mathrm{BLO}$ seminorm. -/
@[simp]
theorem bloSeminormOn_const (c : ℝ) (I₀ : Set ℝ) : bloSeminormOn (fun _ ↦ c) I₀ = 0 := by
  refine nonpos_iff_eq_zero.mp (iSup₂_le fun I _ ↦ iSup_le fun hI ↦ ?_)
  rw [bloOscillation_of_integrableOn hI.volume_pos.ne' (integrableOn_const hI.volume_lt_top.ne),
    setAverage_const hI.volume_pos.ne' hI.volume_lt_top.ne c]
  simp only [sub_self, ENNReal.ofReal_zero]
  exact essSup_le_of_ae_le 0 (ae_of_all _ fun _ ↦ le_rfl)

/-- The zero function has zero localized $\mathrm{BLO}$ seminorm. -/
@[simp]
theorem bloSeminormOn_zero (I₀ : Set ℝ) : bloSeminormOn 0 I₀ = 0 :=
  bloSeminormOn_const 0 I₀

/-- Every constant function belongs to `BLO(I₀)` on any bounded interval `I₀`. -/
theorem memBLOOn_const (c : ℝ) {I₀ : Set ℝ} (hI₀ : IsBoundedInterval I₀) :
    MemBLOOn (fun _ ↦ c) I₀ :=
  ⟨integrableOn_const hI₀.volume_lt_top.ne, by simp⟩

/-- Constant functions have zero global $\mathrm{BLO}$ seminorm. -/
@[simp]
theorem bloSeminorm_const (c : ℝ) : bloSeminorm (fun _ ↦ c) = 0 := by
  have heq : bloSeminorm (fun _ ↦ c) = bloSeminormOn (fun _ ↦ c) univ := by
    simp [bloSeminorm_def, bloSeminormOn_def]
  rw [heq, bloSeminormOn_const]

/-- The zero function has zero global $\mathrm{BLO}$ seminorm. -/
@[simp]
theorem bloSeminorm_zero : bloSeminorm 0 = 0 :=
  bloSeminorm_const 0

/-- Every constant function belongs to global `BLO(ℝ)`. -/
theorem memBLO_const (c : ℝ) : MemBLO (fun _ ↦ c) :=
  ⟨locallyIntegrable_const c, by simp⟩

/-- `MeasureTheory.bloSeminormOn` depends only on the `volume.restrict I₀`-a.e. class of `f`. -/
theorem bloSeminormOn_congr_ae {f g : ℝ → ℝ} {I₀ : Set ℝ} (h : f =ᵐ[volume.restrict I₀] g) :
    bloSeminormOn f I₀ = bloSeminormOn g I₀ :=
  iSup_congr fun _ ↦ iSup_congr fun hsub ↦ iSup_congr fun _ ↦
    bloOscillation_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub h)

/-- Transfer of `MeasureTheory.MemBLOOn` along `volume.restrict I₀`-a.e. equality. -/
theorem MemBLOOn.congr_ae {f g : ℝ → ℝ} {I₀ : Set ℝ} (hf : MemBLOOn f I₀)
    (h : f =ᵐ[volume.restrict I₀] g) : MemBLOOn g I₀ :=
  ⟨(integrable_congr h).mp hf.1, bloSeminormOn_congr_ae h ▸ hf.2⟩

/-- Adding a constant leaves `MeasureTheory.bloSeminormOn` unchanged for every `f : ℝ → ℝ`. -/
@[simp]
theorem bloSeminormOn_add_const (f : ℝ → ℝ) (b : ℝ) (I₀ : Set ℝ) :
    bloSeminormOn (fun x ↦ f x + b) I₀ = bloSeminormOn f I₀ := by
  refine iSup_congr fun I ↦ iSup_congr fun _ ↦ iSup_congr fun hI ↦ ?_
  have hb_int : IntegrableOn (fun _ ↦ b) I volume := integrableOn_const hI.volume_lt_top.ne
  have hint_iff : IntegrableOn (fun x ↦ f x + b) I volume ↔ IntegrableOn f I volume :=
    ⟨fun h ↦ by
      rw [show f = fun x ↦ (f x + b) - b by ext x; ring]
      exact h.sub hb_int, fun h ↦ h.add hb_int⟩
  by_cases hf : IntegrableOn f I volume
  · rw [bloOscillation_of_integrableOn hI.volume_pos.ne' (hint_iff.mpr hf),
      bloOscillation_of_integrableOn hI.volume_pos.ne' hf]
    have havg : (⨍ z in I, (f z + b)) = (⨍ z in I, f z) + b := by
      rw [setAverage_eq, setAverage_eq, integral_add hf hb_int, smul_add,
        ← setAverage_eq, ← setAverage_eq,
        setAverage_const hI.volume_pos.ne' hI.volume_lt_top.ne b]
    congr 1; ext y; rw [havg]; ring_nf
  · rw [bloOscillation_of_not_integrableOn hI.volume_pos.ne' (mt hint_iff.mp hf),
      bloOscillation_of_not_integrableOn hI.volume_pos.ne' hf]

/-- Subtracting a constant leaves `MeasureTheory.bloSeminormOn` unchanged. -/
@[simp]
theorem bloSeminormOn_sub_const (f : ℝ → ℝ) (b : ℝ) (I₀ : Set ℝ) :
    bloSeminormOn (fun x ↦ f x - b) I₀ = bloSeminormOn f I₀ := by
  simpa only [sub_eq_add_neg] using bloSeminormOn_add_const f (-b) I₀

/-- Positive scalar homogeneity of `MeasureTheory.bloSeminormOn` (`0 < a`). -/
theorem bloSeminormOn_const_mul_of_pos {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) (I₀ : Set ℝ) :
    bloSeminormOn (fun x ↦ a * f x) I₀ = ENNReal.ofReal a * bloSeminormOn f I₀ := by
  rw [bloSeminormOn_def, bloSeminormOn_def]
  simp_rw [ENNReal.mul_iSup]
  refine iSup_congr fun I ↦ iSup_congr fun _ ↦ iSup_congr fun hI ↦ ?_
  have hint_iff : IntegrableOn (fun x ↦ a * f x) I volume ↔ IntegrableOn f I volume :=
    ⟨fun h ↦ by
      rw [show f = fun x ↦ a⁻¹ * (a * f x) by ext x; exact (inv_mul_cancel_left₀ ha.ne' (f x)).symm]
      exact h.const_mul a⁻¹, fun h ↦ h.const_mul a⟩
  by_cases hf : IntegrableOn f I volume
  · rw [bloOscillation_of_integrableOn hI.volume_pos.ne' (hint_iff.mpr hf),
      bloOscillation_of_integrableOn hI.volume_pos.ne' hf, ← ENNReal.essSup_const_mul]
    have havg : (⨍ z in I, a * f z) = a * ⨍ z in I, f z := by
      rw [setAverage_eq, setAverage_eq, integral_const_mul, smul_eq_mul, smul_eq_mul]; ring
    congr 1; ext y; rw [havg, ← mul_sub, ENNReal.ofReal_mul ha.le]
  · rw [bloOscillation_of_not_integrableOn hI.volume_pos.ne' (mt hint_iff.mp hf),
      bloOscillation_of_not_integrableOn hI.volume_pos.ne' hf,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha).ne']

/-- Positive affine covariance of `MeasureTheory.bloSeminormOn` (`0 < a`). -/
theorem bloSeminormOn_const_mul_add_of_pos {a : ℝ} (ha : 0 < a) (b : ℝ) (f : ℝ → ℝ)
    (I₀ : Set ℝ) :
    bloSeminormOn (fun x ↦ a * f x + b) I₀ = ENNReal.ofReal a * bloSeminormOn f I₀ := by
  rw [bloSeminormOn_add_const, bloSeminormOn_const_mul_of_pos ha]

/-- Nonnegative affine covariance of `MeasureTheory.bloSeminormOnReal` for `f ∈ BLO(I₀)`. -/
theorem bloSeminormOnReal_const_mul_add_of_nonneg {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    {f : ℝ → ℝ} {I₀ : Set ℝ} (hf : MemBLOOn f I₀) :
    bloSeminormOnReal (fun x ↦ a * f x + b) I₀ = a * bloSeminormOnReal f I₀ := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [bloSeminormOnReal_def]
  · rw [bloSeminormOnReal_def, bloSeminormOn_const_mul_add_of_pos ha_pos,
      ← ofReal_bloSeminormOnReal hf, ← ENNReal.ofReal_mul ha_pos.le,
      ENNReal.toReal_ofReal (mul_nonneg ha_pos.le (bloSeminormOnReal_nonneg f I₀))]

/-- Closure of `MeasureTheory.MemBLOOn` on a bounded interval `I₀` under `a * f + b` (`0 ≤ a`). -/
theorem MemBLOOn.const_mul_add_of_nonneg {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {f : ℝ → ℝ} {I₀ : Set ℝ}
    (hf : MemBLOOn f I₀) (hI₀ : IsBoundedInterval I₀) :
    MemBLOOn (fun x ↦ a * f x + b) I₀ := by
  refine ⟨(hf.1.const_mul a).add (integrableOn_const hI₀.volume_lt_top.ne), ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  · rw [bloSeminormOn_const_mul_add_of_pos ha_pos]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2

/-- Subadditivity of `MeasureTheory.bloSeminormOn` on `BLO(I₀)`. -/
theorem bloSeminormOn_add_le {f g : ℝ → ℝ} {I₀ : Set ℝ} (hf : MemBLOOn f I₀)
    (hg : MemBLOOn g I₀) :
    bloSeminormOn (f + g) I₀ ≤ bloSeminormOn f I₀ + bloSeminormOn g I₀ := by
  refine iSup₂_le fun I hsub ↦ iSup_le fun hI ↦ ?_
  have hfI : IntegrableOn f I volume := hf.integrableOn_subset hsub
  have hgI : IntegrableOn g I volume := hg.integrableOn_subset hsub
  rw [bloOscillation_of_integrableOn hI.volume_pos.ne' (hfI.add hgI)]
  have havg : (⨍ z in I, (f + g) z) = (⨍ z in I, f z) + ⨍ z in I, g z := by
    rw [setAverage_eq, setAverage_eq, setAverage_eq, Pi.add_def, integral_add hfI hgI, smul_add]
  have hpt : ∀ y, ENNReal.ofReal ((⨍ z in I, (f + g) z) - (f + g) y) ≤
      ENNReal.ofReal ((⨍ z in I, f z) - f y) + ENNReal.ofReal ((⨍ z in I, g z) - g y) := fun y ↦ by
    rw [havg, Pi.add_apply, show (⨍ z in I, f z) + (⨍ z in I, g z) - (f y + g y) =
      ((⨍ z in I, f z) - f y) + ((⨍ z in I, g z) - g y) by ring]
    exact ENNReal.ofReal_add_le
  refine (essSup_mono_ae (ae_of_all _ hpt)).trans ((ENNReal.essSup_add_le _ _).trans ?_)
  rw [← bloOscillation_of_integrableOn hI.volume_pos.ne' hfI,
    ← bloOscillation_of_integrableOn hI.volume_pos.ne' hgI]
  exact add_le_add (bloOscillation_le_bloSeminormOn hsub hI)
    (bloOscillation_le_bloSeminormOn hsub hI)

/-- Closure of `MeasureTheory.MemBLOOn` under addition. -/
theorem MemBLOOn.add {f g : ℝ → ℝ} {I₀ : Set ℝ} (hf : MemBLOOn f I₀) (hg : MemBLOOn g I₀) :
    MemBLOOn (f + g) I₀ :=
  ⟨hf.1.add hg.1, (bloSeminormOn_add_le hf hg).trans_lt (ENNReal.add_lt_top.mpr ⟨hf.2, hg.2⟩)⟩

private lemma bloOscillation_comp_measurableEquiv {e : ℝ ≃ᵐ ℝ} {a : ℝ≥0∞}
    (he : volume.map e = a • (volume : Measure ℝ)) (ha₀ : a ≠ 0) (ha_top : a ≠ ∞)
    (f : ℝ → ℝ) (s : Set ℝ) (hs : MeasurableSet s) :
    bloOscillation (f ∘ e) (e ⁻¹' s) volume = bloOscillation f s volume := by
  have hvol : volume (e ⁻¹' s) = a * volume s := by
    rw [← Measure.map_apply e.measurable hs, he, smul_apply, smul_eq_mul]
  have hzero_iff : volume (e ⁻¹' s) = 0 ↔ volume s = 0 := by
    rw [hvol, mul_eq_zero, or_iff_right ha₀]
  by_cases hs₀ : volume s = 0
  · rw [bloOscillation_of_measure_zero (hzero_iff.mpr hs₀), bloOscillation_of_measure_zero hs₀]
  · have hpre₀ : volume (e ⁻¹' s) ≠ 0 := mt hzero_iff.mp hs₀
    have hint_iff : IntegrableOn (f ∘ e) (e ⁻¹' s) volume ↔ IntegrableOn f s volume := by
      rw [IntegrableOn, IntegrableOn, ← e.measurableEmbedding.integrable_map_iff,
        ← Measure.restrict_map e.measurable hs, he, Measure.restrict_smul]
      exact ⟨fun h ↦ by
        have h1 := h.smul_measure (c := a⁻¹) (ENNReal.inv_ne_top.mpr ha₀)
        rwa [smul_smul, ENNReal.inv_mul_cancel ha₀ ha_top, one_smul] at h1,
        fun h ↦ h.smul_measure ha_top⟩
    by_cases hf : IntegrableOn f s volume
    · rw [bloOscillation_of_integrableOn hpre₀ (hint_iff.mpr hf),
        bloOscillation_of_integrableOn hs₀ hf]
      have havg : (⨍ z in e ⁻¹' s, f (e z)) = ⨍ z in s, f z :=
        TauCeti.setAverage_comp_preimage_of_map_eq_smul he ha₀ ha_top f s
      let g : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal ((⨍ z in s, f z) - f y)
      have heq_fn : (fun y ↦ ENNReal.ofReal ((⨍ z in e ⁻¹' s, (f ∘ e) z) - (f ∘ e) y)) =
          g ∘ e := by
        ext y; dsimp only [Function.comp_apply, g]; rw [havg]
      rw [heq_fn, ← e.measurableEmbedding.essSup_map_measure,
        ← Measure.restrict_map e.measurable hs, he, Measure.restrict_smul,
        essSup_ennreal_smul_measure ha₀]
    · rw [bloOscillation_of_not_integrableOn hpre₀ (mt hint_iff.mp hf),
        bloOscillation_of_not_integrableOn hs₀ hf]

/-- Global translation invariance of `MeasureTheory.bloSeminorm`. -/
@[simp]
theorem bloSeminorm_comp_add_right (f : ℝ → ℝ) (x₀ : ℝ) :
    bloSeminorm (fun x ↦ f (x + x₀)) = bloSeminorm f := by
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.addRight x₀
  have he : volume.map e = (1 : ℝ≥0∞) • (volume : Measure ℝ) := by
    simpa [e] using map_add_right_eq_self (volume : Measure ℝ) x₀
  refine le_antisymm (iSup₂_le fun I hI ↦ ?_) (iSup₂_le fun I hI ↦ ?_)
  · obtain ⟨c, r, hr, _, hae, _, _, _⟩ := hI.exists_ball_ae_eq
    have hpre : ball c r = e ⁻¹' ball (c + x₀) r := by simp [e, preimage_add_right_ball]
    rw [bloOscillation_congr_set hae, hpre]
    change bloOscillation (f ∘ e) (e ⁻¹' ball (c + x₀) r) volume ≤ bloSeminorm f
    rw [bloOscillation_comp_measurableEquiv he one_ne_zero ENNReal.one_ne_top f _
      measurableSet_ball]
    exact bloOscillation_le_bloSeminorm (isBoundedInterval_ball (c + x₀) hr)
  · obtain ⟨c, r, hr, _, hae, _, _, _⟩ := hI.exists_ball_ae_eq
    have hpre : e ⁻¹' ball c r = ball (c - x₀) r := by simp [e, preimage_add_right_ball]
    rw [bloOscillation_congr_set hae,
      ← bloOscillation_comp_measurableEquiv he one_ne_zero ENNReal.one_ne_top f _
        measurableSet_ball, hpre]
    exact bloOscillation_le_bloSeminorm (isBoundedInterval_ball (c - x₀) hr)

/-- Global nonzero dilation invariance of `MeasureTheory.bloSeminorm`. -/
theorem bloSeminorm_comp_mul_left {t : ℝ} (ht : t ≠ 0) (f : ℝ → ℝ) :
    bloSeminorm (fun x ↦ f (t * x)) = bloSeminorm f := by
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.smul₀ t ht
  have he : volume.map e = ENNReal.ofReal |(t ^ Module.finrank ℝ ℝ)⁻¹| • (volume : Measure ℝ) :=
    Measure.map_addHaar_smul (volume : Measure ℝ) ht
  have ha₀ : ENNReal.ofReal |(t ^ Module.finrank ℝ ℝ)⁻¹| ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero (pow_ne_zero _ ht)))).ne'
  have hpre_ball : ∀ c r : ℝ, e ⁻¹' ball c r = ball (t⁻¹ * c) (|t⁻¹| * r) := fun c r ↦ by
    change (fun x : ℝ ↦ t • x) ⁻¹' ball c r = ball (t⁻¹ • c) (‖t⁻¹‖ * r)
    rw [Set.preimage_smul₀ ht, smul_ball (inv_ne_zero ht)]
  refine le_antisymm (iSup₂_le fun I hI ↦ ?_) (iSup₂_le fun I hI ↦ ?_)
  · obtain ⟨c, r, hr, _, hae, _, _, _⟩ := hI.exists_ball_ae_eq
    have heq_ball : ball c r = e ⁻¹' ball (t * c) (|t| * r) := by
      rw [hpre_ball, inv_mul_cancel_left₀ ht, ← mul_assoc, ← abs_mul,
        inv_mul_cancel₀ ht, abs_one, one_mul]
    rw [bloOscillation_congr_set hae, heq_ball]
    change bloOscillation (f ∘ e) (e ⁻¹' ball (t * c) (|t| * r)) volume ≤ bloSeminorm f
    rw [bloOscillation_comp_measurableEquiv he ha₀ ENNReal.ofReal_ne_top f _ measurableSet_ball]
    exact bloOscillation_le_bloSeminorm
      (isBoundedInterval_ball (t * c) (mul_pos (abs_pos.mpr ht) hr))
  · obtain ⟨c, r, hr, _, hae, _, _, _⟩ := hI.exists_ball_ae_eq
    rw [bloOscillation_congr_set hae,
      ← bloOscillation_comp_measurableEquiv he ha₀ ENNReal.ofReal_ne_top f _
        measurableSet_ball, hpre_ball]
    exact bloOscillation_le_bloSeminorm
      (isBoundedInterval_ball (t⁻¹ * c) (mul_pos (abs_pos.mpr (inv_ne_zero ht)) hr))

/-- If `bloSeminormOn f I₀ = 0`, then on every bounded subinterval `I ⊆ I₀` one has
`f x = essInf f (volume.restrict I)` almost everywhere. -/
theorem ae_eq_essInf_of_bloSeminormOn_eq_zero {f : ℝ → ℝ} {I₀ I : Set ℝ}
    (h0 : bloSeminormOn f I₀ = 0) (hsub : I ⊆ I₀) (hI : IsBoundedInterval I) :
    ∀ᵐ x ∂volume.restrict I, f x = essInf f (volume.restrict I) := by
  have hosc0 : bloOscillation f I volume = 0 :=
    nonpos_iff_eq_zero.mp ((bloOscillation_le_bloSeminormOn hsub hI).trans_eq h0)
  have hlt : bloOscillation f I volume < ∞ := hosc0 ▸ ENNReal.zero_lt_top
  obtain ⟨hfI, _⟩ := (bloOscillation_lt_top_iff hI.volume_pos.ne' hI.volume_lt_top.ne).mp hlt
  rw [bloOscillation_of_integrableOn hI.volume_pos.ne' hfI, ENNReal.essSup_eq_zero_iff] at hosc0
  let A : ℝ := ⨍ z in I, f z
  have hae_nonneg : ∀ᵐ x ∂volume.restrict I, 0 ≤ f x - A :=
    hosc0.mono fun x hx ↦ by linarith [ENNReal.ofReal_eq_zero.mp hx]
  have hg_int : IntegrableOn (fun x ↦ f x - A) I volume :=
    hfI.sub (integrableOn_const hI.volume_lt_top.ne)
  have hint_zero : ∫ x in I, (f x - A) = 0 := by
    rw [integral_sub hfI (integrableOn_const hI.volume_lt_top.ne), setIntegral_const, smul_eq_mul]
    have havg : ∫ x in I, f x = volume.real I * A := by
      dsimp [A]
      rw [setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hI.volumeReal_pos.ne', one_mul]
    linarith
  have hae_eq_A : ∀ᵐ x ∂volume.restrict I, f x = A :=
    ((integral_eq_zero_iff_of_nonneg_ae hae_nonneg hg_int).mp hint_zero).mono
      fun _ hx ↦ sub_eq_zero.mp hx
  have hess : essInf f (volume.restrict I) = A := by
    rw [essInf_congr_ae hae_eq_A,
      essInf_const A (restrict_ne_zero_of_measure_ne_zero hI.volume_pos.ne')]
  exact hae_eq_A.mono fun _ hx ↦ hx.trans hess.symm

/-- On a bounded interval `I₀`, `bloSeminormOn f I₀ = 0` iff `f` is a.e. constant on `I₀`. -/
theorem bloSeminormOn_eq_zero_iff {f : ℝ → ℝ} {I₀ : Set ℝ} (hI₀ : IsBoundedInterval I₀) :
    bloSeminormOn f I₀ = 0 ↔ ∃ c : ℝ, f =ᵐ[volume.restrict I₀] fun _ ↦ c :=
  ⟨fun h0 ↦ ⟨essInf f (volume.restrict I₀),
      ae_eq_essInf_of_bloSeminormOn_eq_zero h0 Subset.rfl hI₀⟩,
    fun ⟨c, hc⟩ ↦ by rw [bloSeminormOn_congr_ae hc, bloSeminormOn_const]⟩

/-- Globally on `ℝ`, `bloSeminorm f = 0` iff `f` is almost everywhere constant. -/
theorem bloSeminorm_eq_zero_iff (f : ℝ → ℝ) :
    bloSeminorm f = 0 ↔ ∃ c : ℝ, f =ᵐ[volume] fun _ ↦ c := by
  refine ⟨fun h0 ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · have hOn : bloSeminormOn f univ = 0 :=
      nonpos_iff_eq_zero.mp ((bloSeminormOn_le_bloSeminorm f univ).trans_eq h0)
    let J : ℕ → Set ℝ := fun n ↦ ball (0 : ℝ) ((n : ℝ) + 1)
    have hJ : ∀ n : ℕ, IsBoundedInterval (J n) := fun n ↦ isBoundedInterval_ball 0 (by positivity)
    let c₀ : ℝ := essInf f (volume.restrict (J 0))
    have hae_J : ∀ n : ℕ, ∀ᵐ x ∂volume.restrict (J n), f x = c₀ := fun n ↦ by
      have hn := ae_eq_essInf_of_bloSeminormOn_eq_zero hOn (subset_univ (J n)) (hJ n)
      have h0_eq := ae_eq_essInf_of_bloSeminormOn_eq_zero hOn (subset_univ (J 0)) (hJ 0)
      have hsub : J 0 ⊆ J n := ball_subset_ball (add_le_add_left (Nat.cast_le.mpr n.zero_le) 1)
      have : (ae (volume.restrict (J 0))).NeBot := ae_restrict_neBot.mpr (hJ 0).volume_pos.ne'
      obtain ⟨y, hy_n, hy_0⟩ :=
        ((ae_restrict_of_ae_restrict_of_subset hsub hn).and h0_eq).exists
      exact hn.mono fun _ hx ↦ hx.trans (hy_n.symm.trans hy_0)
    have huniv : (⋃ n : ℕ, J n) = univ := by
      ext x
      simp only [mem_iUnion, mem_univ, iff_true, J, Metric.mem_ball, dist_zero_right,
        Real.norm_eq_abs]
      obtain ⟨n, hn⟩ := exists_nat_gt |x|
      exact ⟨n, by linarith⟩
    have hae := (ae_restrict_iUnion_iff J (fun x ↦ f x = c₀)).mpr hae_J
    rw [huniv, Measure.restrict_univ] at hae
    exact ⟨c₀, hae⟩
  · have hOn : bloSeminorm f = bloSeminormOn f univ := by simp [bloSeminorm_def, bloSeminormOn_def]
    rw [hOn, bloSeminormOn_congr_ae (by simpa using hc), bloSeminormOn_const]

end RestrictionAndInvariance

end MeasureTheory

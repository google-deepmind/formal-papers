module

public import PaperLib.Analysis.TimeScales.Integral

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Guseinov Pushforward, Carathéodory Construction, and Subtype Delta Measure

Foundational measure-theoretic extension of `TimeScale.deltaMeasure` for bounded and general
time scales `𝕋 : TimeScale`:
1. **Bounded-interval jump operators & preimages**: carrier invariance `rho_mem_Icc`,
   `sigma_mem_Icc`, measurability `measurable_rho`, `measurable_sigma`, and exact preimage
   identities `inter_preimage_rho_Iic` and `inter_preimage_rho_Icc`.
2. **Exact singleton & interval delta-measures**: `deltaMeasure_singleton_eq`,
   `deltaMeasure_Icc_eq`, `deltaMeasure_Ico_real_eq`, `deltaMeasure_Iic_eq_of_mem`,
   `deltaMeasure_compl_Icc_eq_zero`, `isFiniteMeasure_deltaMeasure_of_subset_Icc`, and
   `isProbabilityMeasure_deltaMeasure_unit`.
3. **Guseinov pushforward & integral alignment**: `map_rho_volume_restrict_Icc`,
   `volume_leftScatteredSet_eq_zero`, `integral_deltaMeasure_eq_integral_rho`, and
   `deltaIntegral_eq_integral_rho`.
4. **Subtype measure & scattered bijection**: `TimeScale.deltaSubMeasure`,
   `map_coe_deltaSubMeasure`, `measurePreserving_coe_deltaSubMeasure`,
   `isProbabilityMeasure_deltaSubMeasure`, `deltaSubMeasure_singleton`, `deltaSubMeasure_Ico_eq`,
   `integral_deltaSubMeasure`, `bijOn_rho_leftScatteredSet`, and
   `tsum_rightScatteredSet_eq_deltaMeasure`.
5. **Carathéodory construction & Cabada–Vivero representation**: `TimeScale.nonMax`,
   `TimeScale.deltaSetFun`, `TimeScale.deltaOuterMeasure`,
   `TimeScale.borel_le_deltaOuterMeasure_caratheodory`, `TimeScale.caratheodoryDeltaMeasure`, and
   `TimeScale.caratheodoryDeltaMeasure_eq_deltaMeasure`.
6. **Regularity & canonical specializations**: `isLocallyFiniteMeasure_deltaMeasure`,
   `sigmaFinite_deltaMeasure`, `sigmaFinite_deltaSubMeasure`,
   `deltaMeasure_restrict_Ico_of_Icc_subset`, `deltaMeasure_restrict_Icc_of_Icc_subset`, and
   `deltaMeasure_of_finite`.

## Main declarations

`TimeScale.rho_mem_Icc`, `TimeScale.sigma_mem_Icc`, `TimeScale.measurable_rho`,
`TimeScale.measurable_sigma`, `TimeScale.inter_preimage_rho_Iic`,
`TimeScale.inter_preimage_rho_Icc`, `TimeScale.deltaMeasure_singleton_eq`,
`TimeScale.deltaMeasure_Icc_eq`, `TimeScale.deltaMeasure_Ico_real_eq`,
`TimeScale.deltaMeasure_Iic_eq_of_mem`, `TimeScale.deltaMeasure_compl_Icc_eq_zero`,
`TimeScale.map_rho_volume_restrict_Icc`, `TimeScale.rho_eq_self_of_not_isLeftScattered`,
`TimeScale.volume_leftScatteredSet_eq_zero`, `TimeScale.integral_deltaMeasure_eq_integral_rho`,
`TimeScale.deltaIntegral_eq_integral_rho`, `TimeScale.isProbabilityMeasure_deltaMeasure_unit`,
`TimeScale.deltaSubMeasure`, `TimeScale.map_coe_deltaSubMeasure`,
`TimeScale.measurePreserving_coe_deltaSubMeasure`, `TimeScale.isProbabilityMeasure_deltaSubMeasure`,
`TimeScale.deltaSubMeasure_singleton`, `TimeScale.deltaSubMeasure_Ico_eq`,
`TimeScale.integral_deltaSubMeasure`, `TimeScale.bijOn_rho_leftScatteredSet`,
`TimeScale.tsum_rightScatteredSet_eq_deltaMeasure`, `TimeScale.nonMax`, `TimeScale.deltaSetFun`,
`TimeScale.deltaOuterMeasure`, `TimeScale.borel_le_deltaOuterMeasure_caratheodory`,
`TimeScale.caratheodoryDeltaMeasure`, `TimeScale.caratheodoryDeltaMeasure_eq_deltaMeasure`,
`TimeScale.isLocallyFiniteMeasure_deltaMeasure`, `TimeScale.sigmaFinite_deltaMeasure`,
`TimeScale.sigmaFinite_deltaSubMeasure`, `TimeScale.deltaMeasure_eq_volume_restrict_Icc`,
`TimeScale.deltaMeasure_restrict_Ico_of_Icc_subset`,
`TimeScale.deltaMeasure_restrict_Icc_of_Icc_subset`, `TimeScale.deltaMeasure_of_finite`.

## References

* Rémi Lassalle, *Contraction criteria for Brownian filtrations samplings*, arXiv:2103.12093
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace TimeScale

/-! ### 1. Bounded-Interval Jump Operators and Preimage Identities -/

section JumpPreimages

/-- If `a ∈ 𝕋`, `(𝕋 : Set ℝ) ⊆ Set.Icc a b`, and `x ∈ Set.Icc a b`, then
`𝕋.rho x ∈ 𝕋.Icc a b`. -/
theorem rho_mem_Icc {𝕋 : TimeScale} {a b x : ℝ} (ha : a ∈ 𝕋)
    (hsub : (𝕋 : Set ℝ) ⊆ Set.Icc a b) (hx : x ∈ Set.Icc a b) :
    𝕋.rho x ∈ 𝕋.Icc a b := by
  have hmem : 𝕋.rho x ∈ 𝕋 := by
    rcases eq_or_lt_of_le hx.1 with rfl | hax
    · exact rho_mem ha
    · exact rho_mem_of_exists ⟨a, ha, hax⟩
  have hIcc := hsub hmem
  exact mem_Icc.mpr ⟨hIcc.1, hIcc.2, hmem⟩

/-- If `b ∈ 𝕋`, `(𝕋 : Set ℝ) ⊆ Set.Icc a b`, and `x ∈ Set.Icc a b`, then
`𝕋.sigma x ∈ 𝕋.Icc a b`. -/
theorem sigma_mem_Icc {𝕋 : TimeScale} {a b x : ℝ} (hb : b ∈ 𝕋)
    (hsub : (𝕋 : Set ℝ) ⊆ Set.Icc a b) (hx : x ∈ Set.Icc a b) :
    𝕋.sigma x ∈ 𝕋.Icc a b := by
  have hmem : 𝕋.sigma x ∈ 𝕋 := by
    rcases eq_or_lt_of_le hx.2 with rfl | hxb
    · exact sigma_mem hb
    · exact sigma_mem_of_exists ⟨b, hb, hxb⟩
  have hIcc := hsub hmem
  exact mem_Icc.mpr ⟨hIcc.1, hIcc.2, hmem⟩

/-- When `(𝕋 : Set ℝ) ⊆ Set.Icc a b` and `x ≤ a`, `𝕋.rho x = x`. -/
theorem rho_eq_self_of_subset_Icc {𝕋 : TimeScale} {a b x : ℝ}
    (hsub : (𝕋 : Set ℝ) ⊆ Set.Icc a b) (hx : x ≤ a) :
    𝕋.rho x = x :=
  rho_eq_self_of_forall_le fun _ hs ↦ hx.trans (hsub hs).1

/-- When `(𝕋 : Set ℝ) ⊆ Set.Icc a b` and `b ≤ x`, `𝕋.sigma x = x`. -/
theorem sigma_eq_self_of_subset_Icc {𝕋 : TimeScale} {a b x : ℝ}
    (hsub : (𝕋 : Set ℝ) ⊆ Set.Icc a b) (hx : b ≤ x) :
    𝕋.sigma x = x :=
  sigma_eq_self_of_forall_le fun _ hs ↦ (hsub hs).2.trans hx

/-- The backward jump operator `𝕋.rho : ℝ → ℝ` is Borel measurable. -/
theorem measurable_rho (𝕋 : TimeScale) : Measurable 𝕋.rho :=
  𝕋.rho_mono.measurable

/-- The forward jump operator `𝕋.sigma : ℝ → ℝ` is Borel measurable. -/
theorem measurable_sigma (𝕋 : TimeScale) : Measurable 𝕋.sigma :=
  𝕋.sigma_mono.measurable

/-- For every `t ∈ 𝕋`, `𝕋.rho (𝕋.sigma t) ≤ t`. -/
theorem rho_sigma_le {𝕋 : TimeScale} {t : ℝ} (ht : t ∈ 𝕋) :
    𝕋.rho (𝕋.sigma t) ≤ t := by
  by_cases h : t < 𝕋.sigma t
  · exact (IsRightScattered.rho_sigma ⟨ht, h⟩).le
  · have hsig : 𝕋.sigma t = t := le_antisymm (not_lt.mp h) (𝕋.le_sigma t)
    rw [hsig]
    exact 𝕋.rho_le t

/-- For every `t ∈ 𝕋`, `t ≤ 𝕋.sigma (𝕋.rho t)`. -/
theorem le_sigma_rho {𝕋 : TimeScale} {t : ℝ} (ht : t ∈ 𝕋) :
    t ≤ 𝕋.sigma (𝕋.rho t) := by
  by_cases h : 𝕋.rho t < t
  · exact (IsLeftScattered.sigma_rho ⟨ht, h⟩).symm.le
  · have hrho : 𝕋.rho t = t := le_antisymm (𝕋.rho_le t) (not_lt.mp h)
    rw [hrho]
    exact 𝕋.le_sigma t

/-- On a bounded time scale `(𝕋 : Set ℝ) ⊆ Set.Icc a b` with `b ∈ 𝕋`, the preimage of
`Set.Iic t` (`t ∈ 𝕋`) under `𝕋.rho` inside `Set.Icc a b` equals `Set.Icc a (𝕋.sigma t)`. -/
theorem inter_preimage_rho_Iic {𝕋 : TimeScale} {a b t : ℝ} (hb : b ∈ 𝕋)
    (hsub : (𝕋 : Set ℝ) ⊆ Set.Icc a b) (ht : t ∈ 𝕋) :
    Set.Icc a b ∩ 𝕋.rho ⁻¹' Set.Iic t = Set.Icc a (𝕋.sigma t) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_preimage, Set.mem_Iic]
  refine ⟨fun ⟨⟨hax, hxb⟩, hrx⟩ ↦ ⟨hax, ?_⟩, fun ⟨hax, hxs⟩ ↦ ⟨⟨hax, ?_⟩, ?_⟩⟩
  · by_contra hgt
    push Not at hgt
    have htb : t < b := (𝕋.le_sigma t).trans_lt (hgt.trans_le hxb)
    by_cases hrs : t < 𝕋.sigma t
    · have hsig_mem : 𝕋.sigma t ∈ 𝕋 := sigma_mem ht
      exact not_lt_of_ge ((le_rho_of_mem_of_lt hsig_mem hgt).trans hrx) hrs
    · have hsig_eq : 𝕋.sigma t = t := le_antisymm (not_lt.mp hrs) (𝕋.le_sigma t)
      have hrd : 𝕋.IsRightDense t := ⟨ht, ⟨b, hb, htb⟩, hsig_eq⟩
      obtain ⟨s, hs, hts, hsx⟩ := (isRightDense_iff_forall_exists.mp hrd).2 (x - t)
        (sub_pos.mpr (hsig_eq ▸ hgt))
      have hsx' : s < x := by linarith
      exact not_lt_of_ge ((le_rho_of_mem_of_lt hs hsx').trans hrx) hts
  · exact hxs.trans (hsub (sigma_mem ht)).2
  · exact (𝕋.rho_mono hxs).trans (rho_sigma_le ht)

/-- On a bounded time scale `(𝕋 : Set ℝ) ⊆ Set.Icc a b` with `a, b ∈ 𝕋`, the preimage of
`𝕋.Icc a t` (`t ∈ 𝕋`) under `𝕋.rho` inside `Set.Icc a b` equals `Set.Icc a (𝕋.sigma t)`. -/
theorem inter_preimage_rho_Icc {𝕋 : TimeScale} {a b t : ℝ} (ha : a ∈ 𝕋) (hb : b ∈ 𝕋)
    (hsub : (𝕋 : Set ℝ) ⊆ Set.Icc a b) (ht : t ∈ 𝕋) :
    Set.Icc a b ∩ 𝕋.rho ⁻¹' 𝕋.Icc a t = Set.Icc a (𝕋.sigma t) := by
  rw [← inter_preimage_rho_Iic hb hsub ht]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, mem_Icc, Set.mem_Iic]
  refine ⟨fun ⟨hx, h⟩ ↦ ⟨hx, h.2.1⟩, fun ⟨hx, hrx⟩ ↦ ⟨hx, ?_⟩⟩
  have hrho := rho_mem_Icc ha hsub hx
  rw [mem_Icc] at hrho
  exact ⟨hrho.1, hrx, hrho.2.2⟩

/-- On any open forward jump gap `Set.Ioo t (𝕋.sigma t)` with `t ∈ 𝕋`, the backward jump
operator takes the constant value `t`. -/
theorem rho_eq_of_mem_Ioo_sigma {𝕋 : TimeScale} {t x : ℝ} (ht : t ∈ 𝕋)
    (hx : x ∈ Set.Ioo t (𝕋.sigma t)) :
    𝕋.rho x = t := by
  refine le_antisymm ?_ (le_rho_of_mem_of_lt ht hx.1)
  rw [rho_eq_sSup_of_exists ⟨t, ht, hx.1⟩]
  refine csSup_le ⟨t, ht, hx.1⟩ fun s hs ↦ ?_
  by_contra hts
  push Not at hts
  exact 𝕋.notMem_of_lt_lt_sigma hts (hs.2.trans hx.2) hs.1

end JumpPreimages

/-! ### 2. Exact Interval, Singleton, and Support Identities for `deltaMeasure` -/

section MeasureIdentities

/-- The complement `(𝕋 : Set ℝ)ᶜ` is null for `𝕋.deltaMeasure`. -/
theorem deltaMeasure_compl_carrier_eq_zero (𝕋 : TimeScale) :
    𝕋.deltaMeasure (𝕋 : Set ℝ)ᶜ = 0 := by
  rw [deltaMeasure_def, add_apply, Measure.restrict_apply 𝕋.measurableSet.compl,
    Set.compl_inter_self, measure_empty, zero_add, Measure.sum_apply_of_countable]
  have hzero : ∀ t : 𝕋.rightScatteredSet,
      (ENNReal.ofReal (𝕋.mu t.val) • Measure.dirac t.val) (𝕋 : Set ℝ)ᶜ = 0 := fun t ↦ by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ 𝕋.measurableSet.compl]
    have hnot : t.val ∉ (𝕋 : Set ℝ)ᶜ := by simp [t.property.1]
    simp [hnot]
  simp [hzero]

/-- Intersecting any set `s : Set ℝ` with `(𝕋 : Set ℝ)` preserves its `𝕋.deltaMeasure`. -/
theorem deltaMeasure_inter_carrier (𝕋 : TimeScale) (s : Set ℝ) :
    𝕋.deltaMeasure (s ∩ 𝕋) = 𝕋.deltaMeasure s := by
  have hdiff : 𝕋.deltaMeasure (s \ (𝕋 : Set ℝ)) = 0 :=
    measure_mono_null (fun _ h ↦ h.2) (deltaMeasure_compl_carrier_eq_zero 𝕋)
  have hunion := measure_inter_add_sdiff s 𝕋.measurableSet (μ := 𝕋.deltaMeasure)
  rw [hdiff, add_zero] at hunion
  exact hunion

/-- When `(𝕋 : Set ℝ) ⊆ Set.Icc a b`, `(Set.Icc a b)ᶜ` is `𝕋.deltaMeasure`-null. -/
theorem deltaMeasure_compl_Icc_eq_zero {𝕋 : TimeScale} {a b : ℝ}
    (hsub : (𝕋 : Set ℝ) ⊆ Set.Icc a b) :
    𝕋.deltaMeasure (Set.Icc a b)ᶜ = 0 :=
  measure_mono_null (Set.compl_subset_compl.mpr hsub) (deltaMeasure_compl_carrier_eq_zero 𝕋)

/-- For every `t ∈ 𝕋`, `𝕋.deltaMeasure {t} = ENNReal.ofReal (𝕋.mu t)`. -/
theorem deltaMeasure_singleton_eq {𝕋 : TimeScale} {t : ℝ} (ht : t ∈ 𝕋) :
    𝕋.deltaMeasure {t} = ENNReal.ofReal (𝕋.mu t) := by
  classical
  rw [deltaMeasure_def, add_apply]
  have hvol : (volume.restrict (𝕋 : Set ℝ)) {t} = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton) zero_le
  rw [hvol, zero_add, Measure.sum_apply_of_countable]
  by_cases hrs : 𝕋.IsRightScattered t
  · let t0 : 𝕋.rightScatteredSet := ⟨t, hrs⟩
    rw [tsum_eq_single t0]
    · simp [t0]
    · intro s hs
      have hne : t ≠ s.val := fun h ↦ hs (Subtype.ext h.symm)
      simp [hne]
  · have hsig : 𝕋.sigma t = t :=
      le_antisymm (not_lt.mp fun hlt ↦ hrs ⟨ht, hlt⟩) (𝕋.le_sigma t)
    have hmu : 𝕋.mu t = 0 := by rw [mu_def, hsig, sub_self]
    rw [hmu, ENNReal.ofReal_zero]
    have hzero : ∀ s : 𝕋.rightScatteredSet,
        (ENNReal.ofReal (𝕋.mu s.val) • Measure.dirac s.val) {t} = 0 := fun s ↦ by
      have hne : t ≠ s.val := fun h ↦ hrs (h ▸ s.property)
      simp [hne]
    simp [hzero]

/-- For `s, t ∈ 𝕋` with `s ≤ t`, `𝕋.deltaMeasure (𝕋.Icc s t) = ENNReal.ofReal (𝕋.sigma t - s)`. -/
theorem deltaMeasure_Icc_eq {𝕋 : TimeScale} {s t : ℝ} (hs : s ∈ 𝕋) (ht : t ∈ 𝕋)
    (hst : s ≤ t) :
    𝕋.deltaMeasure (𝕋.Icc s t) = ENNReal.ofReal (𝕋.sigma t - s) := by
  have hunion : 𝕋.Icc s t = 𝕋.Ico s t ∪ {t} := by
    ext x
    simp only [mem_Icc, mem_Ico, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hsx, hxt, hxT⟩
      rcases eq_or_lt_of_le hxt with rfl | hlt
      · exact Or.inr rfl
      · exact Or.inl ⟨hsx, hlt, hxT⟩
    · rintro (⟨hsx, hxt, hxT⟩ | rfl)
      · exact ⟨hsx, hxt.le, hxT⟩
      · exact ⟨hst, le_rfl, ht⟩
  have hdisj : Disjoint (𝕋.Ico s t) {t} :=
    Set.disjoint_singleton_right.mpr fun h ↦ (mem_Ico.mp h).2.1.ne rfl
  rw [hunion, measure_union hdisj (MeasurableSet.singleton t), deltaMeasure_Ico_eq hs ht,
    deltaMeasure_singleton_eq ht, ← ENNReal.ofReal_add (sub_nonneg.mpr hst) (𝕋.mu_nonneg t),
    mu_def]
  ring_nf

/-- When `a ∈ 𝕋` and `(𝕋 : Set ℝ) ⊆ Set.Icc a b`, for every `t ∈ 𝕋`,
`𝕋.deltaMeasure (Set.Iic t) = ENNReal.ofReal (𝕋.sigma t - a)`. -/
theorem deltaMeasure_Iic_eq_of_mem {𝕋 : TimeScale} {a b t : ℝ} (ha : a ∈ 𝕋)
    (hsub : (𝕋 : Set ℝ) ⊆ Set.Icc a b) (ht : t ∈ 𝕋) :
    𝕋.deltaMeasure (Set.Iic t) = ENNReal.ofReal (𝕋.sigma t - a) := by
  have hinter : Set.Iic t ∩ (𝕋 : Set ℝ) = 𝕋.Icc a t := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, SetLike.mem_coe, mem_Icc]
    exact ⟨fun ⟨hxt, hxT⟩ ↦ ⟨(hsub hxT).1, hxt, hxT⟩, fun ⟨_, hxt, hxT⟩ ↦ ⟨hxt, hxT⟩⟩
  rw [← deltaMeasure_inter_carrier, hinter]
  exact deltaMeasure_Icc_eq ha ht (hsub ht).1

/-- When `a, b ∈ 𝕋` and `(𝕋 : Set ℝ) ⊆ Set.Icc a b`,
`𝕋.deltaMeasure Set.univ = ENNReal.ofReal (b - a)`. -/
theorem deltaMeasure_univ_eq_of_subset_Icc {𝕋 : TimeScale} {a b : ℝ} (ha : a ∈ 𝕋)
    (hb : b ∈ 𝕋) (hsub : (𝕋 : Set ℝ) ⊆ Set.Icc a b) :
    𝕋.deltaMeasure Set.univ = ENNReal.ofReal (b - a) := by
  have huniv : Set.univ ∩ (𝕋 : Set ℝ) = 𝕋.Icc a b := by
    ext x
    simp only [Set.univ_inter, SetLike.mem_coe, mem_Icc]
    exact ⟨fun hx ↦ ⟨(hsub hx).1, (hsub hx).2, hx⟩, fun ⟨_, _, hx⟩ ↦ hx⟩
  rw [← deltaMeasure_inter_carrier, huniv, deltaMeasure_Icc_eq ha hb (hsub ha).2,
    sigma_eq_self_of_subset_Icc hsub le_rfl]

/-- When `a, b ∈ 𝕋` and `(𝕋 : Set ℝ) ⊆ Set.Icc a b`, `𝕋.deltaMeasure` is a finite measure. -/
theorem isFiniteMeasure_deltaMeasure_of_subset_Icc {𝕋 : TimeScale} {a b : ℝ} (ha : a ∈ 𝕋)
    (hb : b ∈ 𝕋) (hsub : (𝕋 : Set ℝ) ⊆ Set.Icc a b) :
    IsFiniteMeasure 𝕋.deltaMeasure :=
  ⟨by rw [deltaMeasure_univ_eq_of_subset_Icc ha hb hsub]; exact ENNReal.ofReal_lt_top⟩

/-- When `0, 1 ∈ 𝕋` and `(𝕋 : Set ℝ) ⊆ Set.Icc 0 1`, `𝕋.deltaMeasure` is a probability
measure. -/
theorem isProbabilityMeasure_deltaMeasure_unit {𝕋 : TimeScale} (h0 : (0 : ℝ) ∈ 𝕋)
    (h1 : (1 : ℝ) ∈ 𝕋) (hsub : (𝕋 : Set ℝ) ⊆ Set.Icc 0 1) :
    IsProbabilityMeasure 𝕋.deltaMeasure :=
  ⟨by rw [deltaMeasure_univ_eq_of_subset_Icc h0 h1 hsub]; norm_num⟩

end MeasureIdentities

/-! ### 3. Guseinov Pushforward Representation and Integral Alignment -/

section GuseinovPushforward

private lemma measurableSet_Icc_real (a b : ℝ) : MeasurableSet (Set.Icc a b) :=
  (isClosed_Ici.inter isClosed_Iic).measurableSet

/-- **Guseinov pushforward representation**: for a bounded time scale `(𝕋 : Set ℝ) ⊆ Set.Icc a b`
with `a, b ∈ 𝕋`, `𝕋.deltaMeasure` is the pushforward of Lebesgue measure restricted to
`Set.Icc a b` under the backward jump operator `𝕋.rho`. -/
theorem map_rho_volume_restrict_Icc {𝕋 : TimeScale} {a b : ℝ} (ha : a ∈ 𝕋) (hb : b ∈ 𝕋)
    (hsub : (𝕋 : Set ℝ) ⊆ Set.Icc a b) :
    ((volume : Measure ℝ).restrict (Set.Icc a b)).map 𝕋.rho = 𝕋.deltaMeasure := by
  have hfin : IsFiniteMeasure (((volume : Measure ℝ).restrict (Set.Icc a b)).map 𝕋.rho) := by
    refine ⟨?_⟩
    rw [Measure.map_apply 𝕋.measurable_rho MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  refine Measure.ext_of_Iic _ _ fun r ↦ ?_
  rw [Measure.map_apply 𝕋.measurable_rho measurableSet_Iic,
    Measure.restrict_apply (𝕋.measurable_rho measurableSet_Iic), Set.inter_comm]
  rcases lt_or_ge r a with hlt_a | ha_le
  · have hL : Set.Icc a b ∩ 𝕋.rho ⁻¹' Set.Iic r = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_preimage, Set.mem_Iic,
        Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro hx
      have hrho := (mem_Icc.mp (rho_mem_Icc ha hsub hx)).1
      exact hlt_a.trans_le hrho
    have hR : Set.Iic r ∩ (𝕋 : Set ℝ) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, SetLike.mem_coe, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hxr hxT
      exact not_le_of_gt hlt_a ((hsub hxT).1.trans hxr)
    rw [hL, measure_empty, ← deltaMeasure_inter_carrier, hR, measure_empty]
  · rcases le_or_gt b r with hb_le | hlt_b
    · have hL : Set.Icc a b ∩ 𝕋.rho ⁻¹' Set.Iic r = Set.Icc a b := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_preimage, Set.mem_Iic,
          and_iff_left_iff_imp]
        intro hx
        exact (𝕋.rho_le x).trans (hx.2.trans hb_le)
      have hR : Set.Iic r ∩ (𝕋 : Set ℝ) = 𝕋.Icc a b := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Iic, SetLike.mem_coe, mem_Icc]
        exact ⟨fun ⟨_, hxT⟩ ↦ ⟨(hsub hxT).1, (hsub hxT).2, hxT⟩,
          fun ⟨_, hxb, hxT⟩ ↦ ⟨hxb.trans hb_le, hxT⟩⟩
      rw [hL, Real.volume_Icc, ← deltaMeasure_inter_carrier, hR,
        deltaMeasure_Icc_eq ha hb (hsub ha).2, sigma_eq_self_of_subset_Icc hsub le_rfl]
    · let S : Set ℝ := (𝕋 : Set ℝ) ∩ Set.Iic r
      let t : ℝ := sSup S
      have hS_ne : S.Nonempty := ⟨a, ha, ha_le⟩
      have hS_bdd : BddAbove S := ⟨r, fun _ hs ↦ hs.2⟩
      have hS_closed : IsClosed S := 𝕋.isClosed.inter isClosed_Iic
      have htS : t ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
      have htT : t ∈ 𝕋 := htS.1
      have htr : t ≤ r := htS.2
      have hL : Set.Icc a b ∩ 𝕋.rho ⁻¹' Set.Iic r = Set.Icc a b ∩ 𝕋.rho ⁻¹' Set.Iic t := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic]
        refine ⟨fun ⟨hx, hrx⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hrt⟩ ↦ ⟨hx, hrt.trans htr⟩⟩
        have hrhoT : 𝕋.rho x ∈ 𝕋 := (mem_Icc.mp (rho_mem_Icc ha hsub hx)).2.2
        exact le_csSup hS_bdd ⟨hrhoT, hrx⟩
      have hR : Set.Iic r ∩ (𝕋 : Set ℝ) = Set.Iic t ∩ (𝕋 : Set ℝ) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Iic, SetLike.mem_coe]
        exact ⟨fun ⟨hxr, hxT⟩ ↦ ⟨le_csSup hS_bdd ⟨hxT, hxr⟩, hxT⟩,
          fun ⟨hxt, hxT⟩ ↦ ⟨hxt.trans htr, hxT⟩⟩
      rw [hL, inter_preimage_rho_Iic hb hsub htT, Real.volume_Icc, ← deltaMeasure_inter_carrier,
        hR, deltaMeasure_inter_carrier, deltaMeasure_Iic_eq_of_mem ha hsub htT]

/-- If `t ∈ 𝕋` is not left-scattered, then `𝕋.rho t = t`. -/
theorem rho_eq_self_of_not_isLeftScattered {𝕋 : TimeScale} {t : ℝ} (ht : t ∈ 𝕋)
    (hns : ¬ 𝕋.IsLeftScattered t) :
    𝕋.rho t = t :=
  le_antisymm (𝕋.rho_le t) (not_lt.mp fun hlt ↦ hns ⟨ht, hlt⟩)

/-- The set `𝕋.leftScatteredSet` has Lebesgue measure zero. -/
theorem volume_leftScatteredSet_eq_zero (𝕋 : TimeScale) :
    volume 𝕋.leftScatteredSet = 0 :=
  𝕋.countable_leftScatteredSet.measure_zero volume

/-- The set `𝕋.rightScatteredSet` has Lebesgue measure zero. -/
theorem volume_rightScatteredSet_eq_zero (𝕋 : TimeScale) :
    volume 𝕋.rightScatteredSet = 0 :=
  𝕋.countable_rightScatteredSet.measure_zero volume

/-- Lebesgue almost everywhere on `(𝕋 : Set ℝ)`, `𝕋.rho t = t`. -/
theorem ae_rho_eq_self_restrict_carrier (𝕋 : TimeScale) :
    ∀ᵐ t ∂(volume.restrict (𝕋 : Set ℝ)), 𝕋.rho t = t := by
  have hnull : (volume.restrict (𝕋 : Set ℝ)) 𝕋.leftScatteredSet = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (volume_leftScatteredSet_eq_zero 𝕋))
      zero_le
  have hae_not : ∀ᵐ t ∂(volume.restrict (𝕋 : Set ℝ)), t ∉ 𝕋.leftScatteredSet := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hnull
  have hae_mem : ∀ᵐ t ∂(volume.restrict (𝕋 : Set ℝ)), t ∈ 𝕋 :=
    ae_restrict_mem 𝕋.measurableSet
  filter_upwards [hae_mem, hae_not] with t ht hns
  exact rho_eq_self_of_not_isLeftScattered ht hns

/-- Lower Lebesgue integral representation for `𝕋.deltaMeasure` via `𝕋.rho` on `Set.Icc a b`. -/
theorem lintegral_deltaMeasure_eq_lintegral_rho {𝕋 : TimeScale} {a b : ℝ} (ha : a ∈ 𝕋)
    (hb : b ∈ 𝕋) (hsub : (𝕋 : Set ℝ) ⊆ Set.Icc a b) {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f 𝕋.deltaMeasure) :
    ∫⁻ x, f x ∂𝕋.deltaMeasure = ∫⁻ x in Set.Icc a b, f (𝕋.rho x) := by
  have hf' : AEMeasurable f (((volume : Measure ℝ).restrict (Set.Icc a b)).map 𝕋.rho) := by
    rwa [map_rho_volume_restrict_Icc ha hb hsub]
  rw [← map_rho_volume_restrict_Icc ha hb hsub,
    lintegral_map' hf' 𝕋.measurable_rho.aemeasurable]

/-- Integrability with respect to `𝕋.deltaMeasure` corresponds to integrability of `f ∘ 𝕋.rho`
on `Set.Icc a b`. -/
theorem integrable_deltaMeasure_iff_integrableOn_rho {𝕋 : TimeScale} {a b : ℝ} (ha : a ∈ 𝕋)
    (hb : b ∈ 𝕋) (hsub : (𝕋 : Set ℝ) ⊆ Set.Icc a b) {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : AEStronglyMeasurable f 𝕋.deltaMeasure) :
    Integrable f 𝕋.deltaMeasure ↔ IntegrableOn (f ∘ 𝕋.rho) (Set.Icc a b) := by
  have hf' : AEStronglyMeasurable f
      (((volume : Measure ℝ).restrict (Set.Icc a b)).map 𝕋.rho) := by
    rwa [map_rho_volume_restrict_Icc ha hb hsub]
  rw [← map_rho_volume_restrict_Icc ha hb hsub]
  exact integrable_map_measure hf' 𝕋.measurable_rho.aemeasurable

/-- Bochner integral representation for `𝕋.deltaMeasure` via `𝕋.rho` on `Set.Icc a b`. -/
theorem integral_deltaMeasure_eq_integral_rho {𝕋 : TimeScale} {a b : ℝ} (ha : a ∈ 𝕋)
    (hb : b ∈ 𝕋) (hsub : (𝕋 : Set ℝ) ⊆ Set.Icc a b) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : AEStronglyMeasurable f 𝕋.deltaMeasure) :
    ∫ x, f x ∂𝕋.deltaMeasure = ∫ x in Set.Icc a b, f (𝕋.rho x) := by
  have hf' : AEStronglyMeasurable f
      (((volume : Measure ℝ).restrict (Set.Icc a b)).map 𝕋.rho) := by
    rwa [map_rho_volume_restrict_Icc ha hb hsub]
  rw [← map_rho_volume_restrict_Icc ha hb hsub,
    integral_map 𝕋.measurable_rho.aemeasurable hf']

/-- When `a, b ∈ 𝕋` and `(𝕋 : Set ℝ) ⊆ Set.Icc a b`, restricting `𝕋.deltaMeasure` to
`𝕋.Ico a b` leaves `𝕋.deltaMeasure` unchanged. -/
theorem deltaMeasure_restrict_Ico_eq_self {𝕋 : TimeScale} {a b : ℝ} (hb : b ∈ 𝕋)
    (hsub : (𝕋 : Set ℝ) ⊆ Set.Icc a b) :
    𝕋.deltaMeasure.restrict (𝕋.Ico a b) = 𝕋.deltaMeasure := by
  refine Measure.restrict_eq_self_of_ae_mem ?_
  rw [ae_iff]
  have hsub_compl : (𝕋.Ico a b)ᶜ ∩ (𝕋 : Set ℝ) ⊆ {b} := by
    intro x ⟨hx_not, hxT⟩
    have hxIcc := hsub hxT
    rcases eq_or_lt_of_le hxIcc.2 with rfl | hxb
    · rfl
    · exact absurd (mem_Ico.mpr ⟨hxIcc.1, hxb, hxT⟩) hx_not
  have hb_null : 𝕋.deltaMeasure {b} = 0 := by
    rw [deltaMeasure_singleton_eq hb, mu_def, sigma_eq_self_of_subset_Icc hsub le_rfl,
      sub_self, ENNReal.ofReal_zero]
  rw [← deltaMeasure_inter_carrier]
  exact measure_mono_null hsub_compl hb_null

/-- On a bounded time scale `(𝕋 : Set ℝ) ⊆ Set.Icc a b` with `a, b ∈ 𝕋`, the $\Delta$-integral
equals the Lebesgue integral of `f ∘ 𝕋.rho` on `Set.Icc a b`. -/
theorem deltaIntegral_eq_integral_rho {𝕋 : TimeScale} {a b : ℝ} (ha : a ∈ 𝕋) (hb : b ∈ 𝕋)
    (hsub : (𝕋 : Set ℝ) ⊆ Set.Icc a b) {f : ℝ → ℝ} (hf : AEStronglyMeasurable f 𝕋.deltaMeasure) :
    𝕋.deltaIntegral a b f = ∫ x in Set.Icc a b, f (𝕋.rho x) := by
  rw [deltaIntegral_def, deltaMeasure_restrict_Ico_eq_self hb hsub,
    integral_deltaMeasure_eq_integral_rho ha hb hsub hf]

end GuseinovPushforward

/-! ### 4. Subtype Measure `deltaSubMeasure` and Scattered Bijection -/

section SubtypeAndScattered

/-- The Lebesgue $\Delta$-measure pulled back to the subtype `𝕋`. -/
@[expose] noncomputable def deltaSubMeasure (𝕋 : TimeScale) : Measure 𝕋 :=
  𝕋.deltaMeasure.comap Subtype.val

/-- Definitional expansion of `TimeScale.deltaSubMeasure`. -/
theorem deltaSubMeasure_def (𝕋 : TimeScale) :
    𝕋.deltaSubMeasure = 𝕋.deltaMeasure.comap Subtype.val := rfl

/-- Evaluation of `𝕋.deltaSubMeasure` on a measurable subset of `𝕋`. -/
theorem deltaSubMeasure_apply {𝕋 : TimeScale} {s : Set 𝕋} (hs : MeasurableSet s) :
    𝕋.deltaSubMeasure s = 𝕋.deltaMeasure (Subtype.val '' s) := by
  rw [deltaSubMeasure_def]
  exact Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ ht ↦ (MeasurableEmbedding.subtypeVal 𝕋.measurableSet).measurableSet_image.mpr ht)
    𝕋.deltaMeasure hs

/-- Pushing forward `𝕋.deltaSubMeasure` along `Subtype.val` recovers `𝕋.deltaMeasure`. -/
theorem map_coe_deltaSubMeasure (𝕋 : TimeScale) :
    𝕋.deltaSubMeasure.map Subtype.val = 𝕋.deltaMeasure := by
  ext A hA
  have himg : Subtype.val '' (Subtype.val ⁻¹' A : Set 𝕋) = A ∩ (𝕋 : Set ℝ) := by
    ext x
    simp
  rw [Measure.map_apply measurable_subtypeVal hA,
    deltaSubMeasure_apply (hA.preimage measurable_subtypeVal), himg,
    deltaMeasure_inter_carrier]

/-- Singleton `𝕋.deltaSubMeasure` mass at `t : 𝕋` equals `ENNReal.ofReal (𝕋.mu t.1)`. -/
@[simp]
theorem deltaSubMeasure_singleton (𝕋 : TimeScale) (t : 𝕋) :
    𝕋.deltaSubMeasure {t} = ENNReal.ofReal (𝕋.mu t.val) := by
  rw [deltaSubMeasure_apply (MeasurableSet.singleton t), Set.image_singleton,
    deltaMeasure_singleton_eq t.property]

/-- On the subtype `𝕋`, `𝕋.deltaSubMeasure (Set.Ico s t) = ENNReal.ofReal (t.1 - s.1)`. -/
theorem deltaSubMeasure_Ico_eq (𝕋 : TimeScale) (s t : 𝕋) :
    𝕋.deltaSubMeasure (Set.Ico s t) = ENNReal.ofReal (t.val - s.val) := by
  have hmeas : MeasurableSet (Set.Ico s t) := by
    have hpre : Set.Ico s t = Subtype.val ⁻¹' Set.Ico s.val t.val := by
      ext x; simp
    rw [hpre]
    exact (measurableSet_Ici.inter measurableSet_Iio).preimage measurable_subtypeVal
  have himg : Subtype.val '' Set.Ico s t = 𝕋.Ico s.val t.val := by
    ext x
    simp only [Set.mem_image, Set.mem_Ico, Subtype.exists, mem_Ico]
    constructor
    · rintro ⟨y, hyT, ⟨hsy, hyt⟩, rfl⟩
      exact ⟨hsy, hyt, hyT⟩
    · rintro ⟨hsx, hxt, hxT⟩
      exact ⟨x, hxT, ⟨hsx, hxt⟩, rfl⟩
  rw [deltaSubMeasure_apply hmeas, himg, deltaMeasure_Ico_eq s.property t.property]

/-- On the subtype `𝕋`, for `s ≤ t`,
`𝕋.deltaSubMeasure (Set.Icc s t) = ENNReal.ofReal (𝕋.sigma t.1 - s.1)`. -/
theorem deltaSubMeasure_Icc_eq {𝕋 : TimeScale} {s t : 𝕋} (hst : s ≤ t) :
    𝕋.deltaSubMeasure (Set.Icc s t) = ENNReal.ofReal (𝕋.sigma t.val - s.val) := by
  have hmeas : MeasurableSet (Set.Icc s t) := by
    have hpre : Set.Icc s t = Subtype.val ⁻¹' Set.Icc s.val t.val := by
      ext x; simp
    rw [hpre]
    exact (measurableSet_Icc_real s.val t.val).preimage measurable_subtypeVal
  have himg : Subtype.val '' Set.Icc s t = 𝕋.Icc s.val t.val := by
    ext x
    simp only [Set.mem_image, Set.mem_Icc, Subtype.exists, mem_Icc]
    constructor
    · rintro ⟨y, hyT, ⟨hsy, hyt⟩, rfl⟩
      exact ⟨hsy, hyt, hyT⟩
    · rintro ⟨hsx, hxt, hxT⟩
      exact ⟨x, hxT, ⟨hsx, hxt⟩, rfl⟩
  rw [deltaSubMeasure_apply hmeas, himg, deltaMeasure_Icc_eq s.property t.property hst]

/-- When `a, b ∈ 𝕋` and `(𝕋 : Set ℝ) ⊆ Set.Icc a b`, `𝕋.deltaSubMeasure` is finite. -/
theorem isFiniteMeasure_deltaSubMeasure_of_subset_Icc {𝕋 : TimeScale} {a b : ℝ} (ha : a ∈ 𝕋)
    (hb : b ∈ 𝕋) (hsub : (𝕋 : Set ℝ) ⊆ Set.Icc a b) :
    IsFiniteMeasure 𝕋.deltaSubMeasure := by
  refine ⟨?_⟩
  rw [deltaSubMeasure_apply MeasurableSet.univ, Set.image_univ, Subtype.range_coe_subtype]
  calc 𝕋.deltaMeasure {x | x ∈ 𝕋} ≤ 𝕋.deltaMeasure Set.univ := measure_mono (Set.subset_univ _)
    _ < ⊤ := by rw [deltaMeasure_univ_eq_of_subset_Icc ha hb hsub]; exact ENNReal.ofReal_lt_top

/-- When `0, 1 ∈ 𝕋` and `(𝕋 : Set ℝ) ⊆ Set.Icc 0 1`, `𝕋.deltaSubMeasure` is a probability
measure on `𝕋`. -/
theorem isProbabilityMeasure_deltaSubMeasure {𝕋 : TimeScale} (h0 : (0 : ℝ) ∈ 𝕋)
    (h1 : (1 : ℝ) ∈ 𝕋) (hsub : (𝕋 : Set ℝ) ⊆ Set.Icc 0 1) :
    IsProbabilityMeasure 𝕋.deltaSubMeasure := by
  refine ⟨?_⟩
  rw [deltaSubMeasure_apply MeasurableSet.univ, Set.image_univ, Subtype.range_coe_subtype]
  have heq : ({x | x ∈ 𝕋} : Set ℝ) = Set.univ ∩ (𝕋 : Set ℝ) := by
    ext x; simp
  rw [heq, deltaMeasure_inter_carrier, deltaMeasure_univ_eq_of_subset_Icc h0 h1 hsub]
  norm_num

/-- Lifting a function `f : ℝ → E` to `𝕋` preserves its integral between `𝕋.deltaSubMeasure`
and `𝕋.deltaMeasure`. -/
theorem integral_comp_deltaSubMeasure {𝕋 : TimeScale} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : AEStronglyMeasurable f 𝕋.deltaMeasure) :
    ∫ t : 𝕋, f t.val ∂𝕋.deltaSubMeasure = ∫ x, f x ∂𝕋.deltaMeasure := by
  have hf' : AEStronglyMeasurable f (𝕋.deltaSubMeasure.map Subtype.val) := by
    rwa [map_coe_deltaSubMeasure]
  rw [← map_coe_deltaSubMeasure, integral_map measurable_subtypeVal.aemeasurable hf']

/-- Lifting a function `f : ℝ → E` to `𝕋` relates its `𝕋.deltaSubMeasure`-integral to a
Lebesgue integral on `Set.Icc a b` via `𝕋.rho`. -/
theorem integral_comp_deltaSubMeasure_eq_integral_rho {𝕋 : TimeScale} {a b : ℝ} (ha : a ∈ 𝕋)
    (hb : b ∈ 𝕋) (hsub : (𝕋 : Set ℝ) ⊆ Set.Icc a b) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : AEStronglyMeasurable f 𝕋.deltaMeasure) :
    ∫ t : 𝕋, f t.val ∂𝕋.deltaSubMeasure = ∫ x in Set.Icc a b, f (𝕋.rho x) := by
  rw [integral_comp_deltaSubMeasure hf, integral_deltaMeasure_eq_integral_rho ha hb hsub hf]

/-- Expressing the `𝕋.deltaSubMeasure`-integral of `f : 𝕋 → E` as a Lebesgue integral over
`Set.Icc a b` via `𝕋.rho` and zero extension off `𝕋`. -/
theorem integral_deltaSubMeasure {𝕋 : TimeScale} {a b : ℝ} (ha : a ∈ 𝕋) (hb : b ∈ 𝕋)
    (hsub : (𝕋 : Set ℝ) ⊆ Set.Icc a b) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : 𝕋 → E} (hf : AEStronglyMeasurable f 𝕋.deltaSubMeasure) :
    ∫ t : 𝕋, f t ∂𝕋.deltaSubMeasure =
      ∫ x in Set.Icc a b, Function.extend Subtype.val f (fun _ ↦ 0) (𝕋.rho x) := by
  let g : ℝ → E := Function.extend Subtype.val f (fun _ ↦ 0)
  have hcomp : g ∘ Subtype.val = f :=
    funext fun t ↦ Subtype.val_injective.extend_apply f (fun _ ↦ 0) t
  have hEmb : MeasurableEmbedding (Subtype.val : 𝕋 → ℝ) :=
    ⟨Subtype.val_injective, measurable_subtypeVal, fun {s} hs ↦
      (MeasurableEmbedding.subtypeVal 𝕋.measurableSet).measurableSet_image.mpr hs⟩
  have hg_meas : AEStronglyMeasurable g 𝕋.deltaMeasure := by
    rw [← map_coe_deltaSubMeasure, hEmb.aestronglyMeasurable_map_iff, hcomp]
    exact hf
  have hleft : ∫ t : 𝕋, f t ∂𝕋.deltaSubMeasure = ∫ t : 𝕋, g t.val ∂𝕋.deltaSubMeasure := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    exact (Subtype.val_injective.extend_apply f (fun _ ↦ 0) t).symm
  rw [hleft, integral_comp_deltaSubMeasure_eq_integral_rho ha hb hsub hg_meas]

/-- The backward jump operator `𝕋.rho` defines a bijection from `𝕋.leftScatteredSet` onto
`𝕋.rightScatteredSet`. -/
theorem bijOn_rho_leftScatteredSet (𝕋 : TimeScale) :
    Set.BijOn 𝕋.rho 𝕋.leftScatteredSet 𝕋.rightScatteredSet := by
  refine Set.InvOn.bijOn (f' := 𝕋.sigma) ⟨fun _ ht ↦ ht.sigma_rho, fun _ hs ↦ hs.rho_sigma⟩
    (fun _ ht ↦ ht.isRightScattered_rho) (fun _ hs ↦ hs.isLeftScattered_sigma)

/-- The forward jump operator `𝕋.sigma` defines a bijection from `𝕋.rightScatteredSet` onto
`𝕋.leftScatteredSet`. -/
theorem bijOn_sigma_rightScatteredSet (𝕋 : TimeScale) :
    Set.BijOn 𝕋.sigma 𝕋.rightScatteredSet 𝕋.leftScatteredSet := by
  refine Set.InvOn.bijOn (f' := 𝕋.rho) ⟨fun _ hs ↦ hs.rho_sigma, fun _ ht ↦ ht.sigma_rho⟩
    (fun _ hs ↦ hs.isLeftScattered_sigma) (fun _ ht ↦ ht.isRightScattered_rho)

/-- Restricting `𝕋.deltaMeasure` to `𝕋.rightScatteredSet` retains precisely the Dirac sum over
all right-scattered points. -/
theorem deltaMeasure_restrict_rightScatteredSet (𝕋 : TimeScale) :
    𝕋.deltaMeasure.restrict 𝕋.rightScatteredSet =
      Measure.sum (fun t : 𝕋.rightScatteredSet ↦
        ENNReal.ofReal (𝕋.mu t.val) • Measure.dirac t.val) := by
  rw [deltaMeasure_def, Measure.restrict_add]
  have hvol : (volume.restrict (𝕋 : Set ℝ)).restrict 𝕋.rightScatteredSet = 0 := by
    rw [Measure.restrict_eq_zero]
    exact le_antisymm
      ((Measure.restrict_apply_le _ _).trans_eq (volume_rightScatteredSet_eq_zero 𝕋))
      zero_le
  have hdir : ∀ t : 𝕋.rightScatteredSet,
      (Measure.dirac t.val).restrict 𝕋.rightScatteredSet = Measure.dirac t.val := by
    intro t
    ext A hA
    rw [Measure.restrict_apply hA,
      Measure.dirac_apply' _ (hA.inter 𝕋.countable_rightScatteredSet.measurableSet),
      Measure.dirac_apply' _ hA]
    by_cases hA_mem : t.val ∈ A <;> simp [Set.indicator, hA_mem, t.property]
  rw [hvol, zero_add, Measure.restrict_sum_of_countable]
  congr 1
  ext t
  rw [Measure.restrict_smul, hdir t]

/-- The lower Lebesgue integral of any `f : ℝ → ℝ≥0∞` over `𝕋.rightScatteredSet` with respect
to `𝕋.deltaMeasure` equals the countable sum over right-scattered points weighted by `𝕋.mu`. -/
theorem tsum_rightScatteredSet_eq_deltaMeasure (𝕋 : TimeScale) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in 𝕋.rightScatteredSet, f x ∂𝕋.deltaMeasure =
      ∑' t : 𝕋.rightScatteredSet, ENNReal.ofReal (𝕋.mu t.val) * f t.val := by
  rw [deltaMeasure_restrict_rightScatteredSet, lintegral_sum_measure]
  refine tsum_congr fun t ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- Decomposition of the lower Lebesgue integral with respect to `𝕋.deltaMeasure` into the
Lebesgue integral over `(𝕋 : Set ℝ)` and the right-scattered point-mass sum. -/
theorem lintegral_deltaMeasure_eq_add_tsum (𝕋 : TimeScale) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x ∂𝕋.deltaMeasure =
      (∫⁻ x in (𝕋 : Set ℝ), f x) +
        ∑' t : 𝕋.rightScatteredSet, ENNReal.ofReal (𝕋.mu t.val) * f t.val := by
  rw [deltaMeasure_def, lintegral_add_measure, lintegral_sum_measure]
  congr 1
  refine tsum_congr fun t ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- Bochner integral over `𝕋.rightScatteredSet` with respect to `𝕋.deltaMeasure` expressed as a
countable sum over right-scattered points. -/
theorem integral_rightScatteredSet_eq_tsum (𝕋 : TimeScale) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E}
    (hf : IntegrableOn f 𝕋.rightScatteredSet 𝕋.deltaMeasure) :
    ∫ x in 𝕋.rightScatteredSet, f x ∂𝕋.deltaMeasure =
      ∑' t : 𝕋.rightScatteredSet, 𝕋.mu t.val • f t.val := by
  have hf' : Integrable f (Measure.sum (fun t : 𝕋.rightScatteredSet ↦
      ENNReal.ofReal (𝕋.mu t.val) • Measure.dirac t.val)) := by
    rw [← deltaMeasure_restrict_rightScatteredSet]
    exact hf.integrable
  rw [deltaMeasure_restrict_rightScatteredSet, integral_sum_measure hf']
  refine tsum_congr fun t ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (𝕋.mu_nonneg t.val)]

end SubtypeAndScattered

/-! ### 5. Carathéodory Construction and Cabada–Vivero Representation -/

section Caratheodory

/-- The non-maximal subset `𝕋^*` of `𝕋`, consisting of points strictly below some element of `𝕋`.
-/
@[expose] def nonMax (𝕋 : TimeScale) : Set ℝ := {t ∈ 𝕋 | ∃ s ∈ 𝕋, t < s}

@[simp, grind =]
theorem mem_nonMax {𝕋 : TimeScale} {t : ℝ} :
    t ∈ 𝕋.nonMax ↔ t ∈ 𝕋 ∧ ∃ s ∈ 𝕋, t < s := Iff.rfl

theorem nonMax_subset_carrier (𝕋 : TimeScale) : 𝕋.nonMax ⊆ 𝕋 := fun _ ht ↦ ht.1

theorem rightScatteredSet_subset_nonMax (𝕋 : TimeScale) :
    𝕋.rightScatteredSet ⊆ 𝕋.nonMax :=
  fun _ ht ↦ ⟨ht.1, exists_lt_of_lt_sigma ht.2⟩

theorem subsingleton_carrier_sdiff_nonMax (𝕋 : TimeScale) :
    ((𝕋 : Set ℝ) \ 𝕋.nonMax).Subsingleton := by
  intro x hx y hy
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hx.2 ⟨hx.1, y, hy.1, hlt⟩
  · exact hy.2 ⟨hy.1, x, hx.1, hgt⟩

/-- Pre-measure `m_Δ` generating the Carathéodory $\Delta$-outer measure on `ℝ`: assigns `0` when
`u` meets no non-maximal point of `𝕋`, and `inf { ofReal (b - a) | a, b ∈ 𝕋, a ≤ b, u ∩ 𝕋^* ⊆
[a, b) }` otherwise. -/
@[expose] noncomputable def deltaSetFun (𝕋 : TimeScale) (u : Set ℝ) : ℝ≥0∞ := by
  classical
  exact if u ∩ 𝕋.nonMax = ∅ then 0
    else ⨅ (a ∈ 𝕋) (b ∈ 𝕋) (_ : a ≤ b) (_ : u ∩ 𝕋.nonMax ⊆ Set.Ico a b),
      ENNReal.ofReal (b - a)

theorem deltaSetFun_def (𝕋 : TimeScale) (u : Set ℝ) :
    𝕋.deltaSetFun u = @ite _ (u ∩ 𝕋.nonMax = ∅) (Classical.propDecidable _) 0
      (⨅ (a ∈ 𝕋) (b ∈ 𝕋) (_ : a ≤ b) (_ : u ∩ 𝕋.nonMax ⊆ Set.Ico a b),
        ENNReal.ofReal (b - a)) := rfl

/-- The Carathéodory pre-measure of the empty set is `0`. -/
theorem deltaSetFun_empty (𝕋 : TimeScale) : 𝕋.deltaSetFun ∅ = 0 := by
  classical simp [deltaSetFun_def]

@[simp]
theorem deltaSetFun_of_eq_empty {𝕋 : TimeScale} {u : Set ℝ} (h : u ∩ 𝕋.nonMax = ∅) :
    𝕋.deltaSetFun u = 0 := by
  rw [deltaSetFun_def, ite_eq_left h]

theorem deltaSetFun_of_ne_empty {𝕋 : TimeScale} {u : Set ℝ} (h : u ∩ 𝕋.nonMax ≠ ∅) :
    𝕋.deltaSetFun u = ⨅ (a ∈ 𝕋) (b ∈ 𝕋) (_ : a ≤ b) (_ : u ∩ 𝕋.nonMax ⊆ Set.Ico a b),
      ENNReal.ofReal (b - a) := by
  rw [deltaSetFun_def, ite_eq_right h]

@[gcongr]
theorem deltaSetFun_mono {𝕋 : TimeScale} {u v : Set ℝ} (hvu : v ⊆ u) :
    𝕋.deltaSetFun v ≤ 𝕋.deltaSetFun u := by
  by_cases hv : v ∩ 𝕋.nonMax = ∅
  · rw [deltaSetFun_of_eq_empty hv]; exact bot_le
  by_cases hu : u ∩ 𝕋.nonMax = ∅
  · exfalso; apply hv
    exact Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      (Set.eq_empty_iff_forall_notMem.mp hu) x ⟨hvu hx.1, hx.2⟩
  rw [deltaSetFun_of_ne_empty hv, deltaSetFun_of_ne_empty hu]
  refine le_iInf fun a ↦ le_iInf fun ha ↦ le_iInf fun b ↦ le_iInf fun hb ↦
    le_iInf fun hab ↦ le_iInf fun hcov ↦ ?_
  exact iInf_le_of_le a <| iInf_le_of_le ha <| iInf_le_of_le b <| iInf_le_of_le hb <|
    iInf_le_of_le hab <| iInf_le _ ((Set.inter_subset_inter_left _ hvu).trans hcov)

/-- Carathéodory subadditivity of `𝕋.deltaSetFun` on half-lines `Set.Iio c`. -/
theorem deltaSetFun_caratheodory (𝕋 : TimeScale) (c : ℝ) (u : Set ℝ) :
    𝕋.deltaSetFun (u ∩ Set.Iio c) + 𝕋.deltaSetFun (u \ Set.Iio c) ≤ 𝕋.deltaSetFun u := by
  by_cases h1 : (u ∩ Set.Iio c) ∩ 𝕋.nonMax = ∅
  · rw [deltaSetFun_of_eq_empty h1, zero_add]; exact deltaSetFun_mono Set.sdiff_subset
  by_cases h2 : (u \ Set.Iio c) ∩ 𝕋.nonMax = ∅
  · rw [deltaSetFun_of_eq_empty h2, add_zero]; exact deltaSetFun_mono Set.inter_subset_left
  have h0 : u ∩ 𝕋.nonMax ≠ ∅ := fun h ↦ h1 (by rw [Set.inter_right_comm, h, Set.empty_inter])
  rw [deltaSetFun_of_ne_empty h0]
  refine le_iInf fun a ↦ le_iInf fun ha ↦ le_iInf fun b ↦ le_iInf fun hb ↦
    le_iInf fun _ ↦ le_iInf fun hcov ↦ ?_
  obtain ⟨x₁, ⟨hx₁u, hx₁c⟩, hx₁T⟩ := Set.ne_empty_iff_nonempty.mp h1
  obtain ⟨x₂, ⟨hx₂u, hx₂c⟩, hx₂T⟩ := Set.ne_empty_iff_nonempty.mp h2
  have hx₁_ico : x₁ ∈ Set.Ico a b := hcov ⟨hx₁u, hx₁T⟩
  have hx₂_ico : x₂ ∈ Set.Ico a b := hcov ⟨hx₂u, hx₂T⟩
  have hx₂_ge : c ≤ x₂ := not_lt.mp hx₂c
  have hSc_ne : ((𝕋 : Set ℝ) ∩ Set.Ici c).Nonempty := ⟨x₂, hx₂T.1, hx₂_ge⟩
  have hSc_bdd : BddBelow ((𝕋 : Set ℝ) ∩ Set.Ici c) := ⟨c, fun _ hx ↦ hx.2⟩
  let cT : ℝ := sInf ((𝕋 : Set ℝ) ∩ Set.Ici c)
  have hcT_mem : cT ∈ (𝕋 : Set ℝ) ∩ Set.Ici c :=
    (𝕋.isClosed.inter isClosed_Ici).closure_subset_iff.mpr Set.Subset.rfl
      (csInf_mem_closure hSc_ne hSc_bdd)
  have ha_le : a ≤ cT := hx₁_ico.1.trans (hx₁c.le.trans hcT_mem.2)
  have hcT_le : cT ≤ b := (csInf_le hSc_bdd ⟨hx₂T.1, hx₂_ge⟩).trans hx₂_ico.2.le
  have hm1 : 𝕋.deltaSetFun (u ∩ Set.Iio c) ≤ ENNReal.ofReal (cT - a) := by
    rw [deltaSetFun_of_ne_empty h1]
    exact iInf_le_of_le a <| iInf_le_of_le ha <| iInf_le_of_le cT <| iInf_le_of_le hcT_mem.1 <|
      iInf_le_of_le ha_le <| iInf_le _ fun y hy ↦ ⟨(hcov ⟨hy.1.1, hy.2⟩).1,
        hy.1.2.trans_le hcT_mem.2⟩
  have hm2 : 𝕋.deltaSetFun (u \ Set.Iio c) ≤ ENNReal.ofReal (b - cT) := by
    rw [deltaSetFun_of_ne_empty h2]
    exact iInf_le_of_le cT <| iInf_le_of_le hcT_mem.1 <| iInf_le_of_le b <| iInf_le_of_le hb <|
      iInf_le_of_le hcT_le <| iInf_le _ fun y hy ↦
        ⟨csInf_le hSc_bdd ⟨hy.2.1, not_lt.mp hy.1.2⟩, (hcov ⟨hy.1.1, hy.2⟩).2⟩
  calc 𝕋.deltaSetFun (u ∩ Set.Iio c) + 𝕋.deltaSetFun (u \ Set.Iio c)
      ≤ ENNReal.ofReal (cT - a) + ENNReal.ofReal (b - cT) := add_le_add hm1 hm2
    _ = ENNReal.ofReal ((cT - a) + (b - cT)) :=
        (ENNReal.ofReal_add (sub_nonneg.mpr ha_le) (sub_nonneg.mpr hcT_le)).symm
    _ = ENNReal.ofReal (b - a) := by ring_nf

/-- Carathéodory outer measure generated by `𝕋.deltaSetFun`. -/
@[expose] noncomputable def deltaOuterMeasure (𝕋 : TimeScale) : OuterMeasure ℝ :=
  OuterMeasure.boundedBy 𝕋.deltaSetFun

theorem deltaOuterMeasure_def (𝕋 : TimeScale) :
    𝕋.deltaOuterMeasure = OuterMeasure.boundedBy 𝕋.deltaSetFun := rfl

/-- Every Borel subset of `ℝ` is Carathéodory measurable for `𝕋.deltaOuterMeasure`. -/
theorem borel_le_deltaOuterMeasure_caratheodory (𝕋 : TimeScale) :
    (inferInstance : MeasurableSpace ℝ) ≤ 𝕋.deltaOuterMeasure.caratheodory := by
  rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Iio]
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨c, rfl⟩
  exact OuterMeasure.boundedBy_caratheodory (𝕋.deltaSetFun_caratheodory c)

/-- Borel measure on `ℝ` induced from `𝕋.deltaOuterMeasure` via Carathéodory's theorem. -/
@[expose] noncomputable def caratheodoryDeltaMeasure (𝕋 : TimeScale) : Measure ℝ :=
  𝕋.deltaOuterMeasure.toMeasure 𝕋.borel_le_deltaOuterMeasure_caratheodory

theorem caratheodoryDeltaMeasure_def (𝕋 : TimeScale) :
    𝕋.caratheodoryDeltaMeasure =
      𝕋.deltaOuterMeasure.toMeasure 𝕋.borel_le_deltaOuterMeasure_caratheodory := rfl

theorem caratheodoryDeltaMeasure_apply {𝕋 : TimeScale} {s : Set ℝ} (hs : MeasurableSet s) :
    𝕋.caratheodoryDeltaMeasure s = 𝕋.deltaOuterMeasure s :=
  toMeasure_apply _ 𝕋.borel_le_deltaOuterMeasure_caratheodory hs

/-- For `a, b ∈ 𝕋`, `𝕋.deltaMeasure (Set.Ico a b) = ENNReal.ofReal (b - a)`. -/
theorem deltaMeasure_Ico_real_eq {𝕋 : TimeScale} {a b : ℝ} (ha : a ∈ 𝕋) (hb : b ∈ 𝕋) :
    𝕋.deltaMeasure (Set.Ico a b) = ENNReal.ofReal (b - a) := by
  rw [← deltaMeasure_inter_carrier]
  exact deltaMeasure_Ico_eq ha hb

private lemma deltaMeasure_apply_measurable {𝕋 : TimeScale} {s : Set ℝ} (hs : MeasurableSet s) :
    𝕋.deltaMeasure s = volume (s ∩ 𝕋) +
      ∑' t : 𝕋.rightScatteredSet, s.indicator (fun x ↦ ENNReal.ofReal (𝕋.mu x)) t.val := by
  rw [deltaMeasure_def, add_apply, Measure.restrict_apply hs, Measure.sum_apply_of_countable]
  congr 1
  refine tsum_congr fun t ↦ ?_
  rw [smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
  by_cases ht : t.val ∈ s <;> simp [ht]

private lemma deltaMeasure_eq_zero_of_disjoint_nonMax {𝕋 : TimeScale} {u : Set ℝ}
    (hu : u ∩ 𝕋.nonMax = ∅) : 𝕋.deltaMeasure u = 0 := by
  let N : Set ℝ := ((𝕋 : Set ℝ) \ 𝕋.nonMax) ∪ (𝕋 : Set ℝ)ᶜ
  have hsub : u ⊆ N := fun x hxu ↦ by
    by_cases hxT : x ∈ 𝕋
    · exact Or.inl ⟨hxT, fun hnm ↦ (Set.eq_empty_iff_forall_notMem.mp hu) x ⟨hxu, hnm⟩⟩
    · exact Or.inr hxT
  have hN_meas : MeasurableSet N :=
    (𝕋.subsingleton_carrier_sdiff_nonMax.countable.measurableSet).union 𝕋.measurableSet.compl
  have hvol : volume (N ∩ 𝕋) = 0 := by
    have hNT : N ∩ 𝕋 = (𝕋 : Set ℝ) \ 𝕋.nonMax := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff, Set.mem_compl_iff,
        SetLike.mem_coe, N]; tauto
    rw [hNT]
    exact 𝕋.subsingleton_carrier_sdiff_nonMax.countable.measure_zero _
  have hdir : ∀ t : 𝕋.rightScatteredSet, t.val ∉ N := fun t htN ↦ htN.elim
    (fun ⟨_, hnm⟩ ↦ hnm (𝕋.rightScatteredSet_subset_nonMax t.property)) (fun hnT ↦ hnT t.property.1)
  have hzero : 𝕋.deltaMeasure N = 0 := by
    rw [deltaMeasure_apply_measurable hN_meas, hvol, zero_add]
    exact tsum_eq_zero_iff.mpr fun t ↦ Set.indicator_of_notMem (hdir t) _
  exact le_antisymm ((measure_mono hsub).trans hzero.le) bot_le

/-- `𝕋.deltaMeasure ≤ 𝕋.caratheodoryDeltaMeasure` via the outer-measure bounding property. -/
theorem deltaMeasure_le_caratheodoryDeltaMeasure (𝕋 : TimeScale) :
    𝕋.deltaMeasure ≤ 𝕋.caratheodoryDeltaMeasure := by
  classical
  have hout : 𝕋.deltaMeasure.toOuterMeasure ≤ 𝕋.deltaOuterMeasure := by
    rw [deltaOuterMeasure_def, OuterMeasure.le_boundedBy]
    intro u
    change 𝕋.deltaMeasure u ≤ 𝕋.deltaSetFun u
    by_cases hu : u ∩ 𝕋.nonMax = ∅
    · rw [deltaSetFun_of_eq_empty hu, deltaMeasure_eq_zero_of_disjoint_nonMax hu]
    · rw [deltaSetFun_of_ne_empty hu]
      refine le_iInf fun a ↦ le_iInf fun ha ↦ le_iInf fun b ↦ le_iInf fun hb ↦
        le_iInf fun _ ↦ le_iInf fun hcov ↦ ?_
      have hsub : u ⊆ Set.Ico a b ∪ (u \ 𝕋.nonMax) := fun x hx ↦
        if hnm : x ∈ 𝕋.nonMax then Or.inl (hcov ⟨hx, hnm⟩) else Or.inr ⟨hx, hnm⟩
      have hdiff_emp : (u \ 𝕋.nonMax) ∩ 𝕋.nonMax = ∅ := by ext x; simp
      calc 𝕋.deltaMeasure u
          ≤ 𝕋.deltaMeasure (Set.Ico a b ∪ (u \ 𝕋.nonMax)) := measure_mono hsub
        _ ≤ 𝕋.deltaMeasure (Set.Ico a b) + 𝕋.deltaMeasure (u \ 𝕋.nonMax) := measure_union_le _ _
        _ = ENNReal.ofReal (b - a) := by
            rw [deltaMeasure_Ico_real_eq ha hb, deltaMeasure_eq_zero_of_disjoint_nonMax hdiff_emp,
              add_zero]
  exact Measure.le_iff.mpr fun s hs ↦ by
    rw [caratheodoryDeltaMeasure_apply hs]; exact hout s

/-- On every half-open interval `Set.Ico x y`, `𝕋.caratheodoryDeltaMeasure (Set.Ico x y)` is
finite and bounded above by `𝕋.deltaMeasure (Set.Ico x y)`. -/
theorem caratheodoryDeltaMeasure_Ico_le_deltaMeasure (𝕋 : TimeScale) (x y : ℝ) :
    𝕋.caratheodoryDeltaMeasure (Set.Ico x y) ≤ 𝕋.deltaMeasure (Set.Ico x y) ∧
      𝕋.caratheodoryDeltaMeasure (Set.Ico x y) ≠ ⊤ := by
  let u := Set.Ico x y ∩ 𝕋.nonMax
  by_cases hu : u = ∅
  · have hle : 𝕋.caratheodoryDeltaMeasure (Set.Ico x y) = 0 := by
      rw [caratheodoryDeltaMeasure_apply _root_.measurableSet_Ico]
      exact le_antisymm ((OuterMeasure.boundedBy_le _).trans (deltaSetFun_of_eq_empty hu).le) bot_le
    rw [hle]; exact ⟨bot_le, by simp⟩
  · have hu_ne : u.Nonempty := Set.ne_empty_iff_nonempty.mp hu
    have hu_bddB : BddBelow u := ⟨x, fun _ hz ↦ hz.1.1⟩
    have hu_bddA : BddAbove u := ⟨y, fun _ hz ↦ hz.1.2.le⟩
    let a : ℝ := sInf u
    let s : ℝ := sSup u
    have hu_sub_T : u ⊆ (𝕋 : Set ℝ) := Set.inter_subset_right.trans 𝕋.nonMax_subset_carrier
    have ha_mem : a ∈ 𝕋 :=
      𝕋.isClosed.closure_subset_iff.mpr hu_sub_T (csInf_mem_closure hu_ne hu_bddB)
    have hs_mem : s ∈ 𝕋 :=
      𝕋.isClosed.closure_subset_iff.mpr hu_sub_T (csSup_mem_closure hu_ne hu_bddA)
    have hxa : x ≤ a := le_csInf hu_ne fun _ hz ↦ hz.1.1
    have hsy : s ≤ y := csSup_le hu_ne fun _ hz ↦ hz.1.2.le
    obtain ⟨z₀, hz₀⟩ := hu_ne
    have has : a ≤ s := (csInf_le hu_bddB hz₀).trans (le_csSup hu_bddA hz₀)
    by_cases hsu : s ∈ u
    · have hs_lt_y : s < y := hsu.1.2
      let b : ℝ := 𝕋.sigma s
      have hb_mem : b ∈ 𝕋 := sigma_mem hs_mem
      have hs_lt_b : s < b := by
        rcases (𝕋.le_sigma s).eq_or_lt with hsb_eq | hlt
        · exfalso
          obtain ⟨t₀, ht₀, hst₀⟩ := hsu.2.2
          have hne_s : ({r ∈ 𝕋 | s < r} : Set ℝ).Nonempty := ⟨t₀, ht₀, hst₀⟩
          have hinf_lt : sInf {r ∈ 𝕋 | s < r} < y := by
            rwa [← sigma_eq_sInf_of_exists hne_s, ← hsb_eq]
          obtain ⟨w, hw_mem, hwy⟩ := exists_lt_of_csInf_lt hne_s hinf_lt
          by_cases hwnm : ∃ r ∈ 𝕋, w < r
          · exact hw_mem.2.not_ge (le_csSup hu_bddA ⟨⟨hsu.1.1.trans hw_mem.2.le, hwy⟩, hw_mem.1,
              hwnm⟩)
          · have hinf_lt' : sInf {r ∈ 𝕋 | s < r} < w := by
              rw [← sigma_eq_sInf_of_exists hne_s, ← hsb_eq]; exact hw_mem.2
            obtain ⟨w', hw'_mem, hw'w⟩ := exists_lt_of_csInf_lt hne_s hinf_lt'
            exact hw'_mem.2.not_ge (le_csSup hu_bddA
              ⟨⟨hsu.1.1.trans hw'_mem.2.le, hw'w.trans hwy⟩, hw'_mem.1, w, hw_mem.1, hw'w⟩)
        · exact hlt
      have hle_b : 𝕋.caratheodoryDeltaMeasure (Set.Ico x y) ≤ ENNReal.ofReal (b - a) := by
        rw [caratheodoryDeltaMeasure_apply _root_.measurableSet_Ico]
        refine (OuterMeasure.boundedBy_le _).trans ?_
        rw [deltaSetFun_of_ne_empty hu]
        exact iInf_le_of_le a <| iInf_le_of_le ha_mem <| iInf_le_of_le b <| iInf_le_of_le hb_mem <|
          iInf_le_of_le (has.trans hs_lt_b.le) <| iInf_le _ fun z hz ↦
            ⟨csInf_le hu_bddB hz, (le_csSup hu_bddA hz).trans_lt hs_lt_b⟩
      have hsub_T : Set.Ico a b ∩ (𝕋 : Set ℝ) ⊆ Set.Ico x y ∩ (𝕋 : Set ℝ) := by
        rintro w ⟨⟨haw, hwb⟩, hwT⟩
        refine ⟨⟨hxa.trans haw, ?_⟩, hwT⟩
        have hws : w ≤ s := by
          by_contra! hsw
          exact 𝕋.notMem_of_lt_lt_sigma hsw hwb hwT
        exact hws.trans_lt hs_lt_y
      have hcan_le : 𝕋.deltaMeasure (Set.Ico a b) ≤ 𝕋.deltaMeasure (Set.Ico x y) := by
        rw [deltaMeasure_apply_measurable _root_.measurableSet_Ico,
          deltaMeasure_apply_measurable _root_.measurableSet_Ico]
        refine add_le_add (measure_mono hsub_T) (tsum_le_tsum fun t ↦ ?_)
        by_cases h1 : t.val ∈ Set.Ico a b
        · have h2 : t.val ∈ Set.Ico x y := (hsub_T ⟨h1, t.property.1⟩).1
          rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
        · rw [Set.indicator_of_notMem h1]; exact bot_le
      rw [deltaMeasure_Ico_real_eq ha_mem hb_mem] at hcan_le
      exact ⟨hle_b.trans hcan_le, ne_of_lt (lt_of_le_of_lt hle_b ENNReal.ofReal_lt_top)⟩
    · have hle_s : 𝕋.caratheodoryDeltaMeasure (Set.Ico x y) ≤ ENNReal.ofReal (s - a) := by
        rw [caratheodoryDeltaMeasure_apply _root_.measurableSet_Ico]
        refine (OuterMeasure.boundedBy_le _).trans ?_
        rw [deltaSetFun_of_ne_empty hu]
        exact iInf_le_of_le a <| iInf_le_of_le ha_mem <| iInf_le_of_le s <| iInf_le_of_le hs_mem <|
          iInf_le_of_le has <| iInf_le _ fun z hz ↦
            ⟨csInf_le hu_bddB hz, lt_of_le_of_ne (le_csSup hu_bddA hz) fun hzs ↦ hsu (hzs ▸ hz)⟩
      have hcan_le : ENNReal.ofReal (s - a) ≤ 𝕋.deltaMeasure (Set.Ico x y) := by
        rw [← deltaMeasure_Ico_real_eq ha_mem hs_mem]
        exact measure_mono (Set.Ico_subset_Ico hxa hsy)
      exact ⟨hle_s.trans hcan_le, ne_of_lt (lt_of_le_of_lt hle_s ENNReal.ofReal_lt_top)⟩

/-- **Cabada–Vivero Theorem**: for every time scale `𝕋 : TimeScale`, the Carathéodory
$\Delta$-measure `𝕋.caratheodoryDeltaMeasure` equals `𝕋.deltaMeasure`. -/
theorem caratheodoryDeltaMeasure_eq_deltaMeasure (𝕋 : TimeScale) :
    𝕋.caratheodoryDeltaMeasure = 𝕋.deltaMeasure :=
  Measure.ext_of_Ico' 𝕋.caratheodoryDeltaMeasure 𝕋.deltaMeasure
    (fun a b _ ↦ (𝕋.caratheodoryDeltaMeasure_Ico_le_deltaMeasure a b).2)
    fun a b _ ↦ le_antisymm (𝕋.caratheodoryDeltaMeasure_Ico_le_deltaMeasure a b).1
      (𝕋.deltaMeasure_le_caratheodoryDeltaMeasure (Set.Ico a b))

end Caratheodory

/-! ### 6. Regularity and Canonical Specializations -/

section RegularityAndSpecializations

/-- Every `𝕋.deltaMeasure` is locally finite on `ℝ`. -/
theorem isLocallyFiniteMeasure_deltaMeasure (𝕋 : TimeScale) :
    IsLocallyFiniteMeasure 𝕋.deltaMeasure := by
  refine ⟨fun x ↦ ⟨Set.Ico (x - 1) (x + 1),
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨sub_lt_self x zero_lt_one, lt_add_one x⟩)
      Set.Ioo_subset_Ico_self, ?_⟩⟩
  rw [← 𝕋.caratheodoryDeltaMeasure_eq_deltaMeasure]
  exact (𝕋.caratheodoryDeltaMeasure_Ico_le_deltaMeasure (x - 1) (x + 1)).2.lt_top

/-- Every `𝕋.deltaMeasure` is $\sigma$-finite on `ℝ`. -/
theorem sigmaFinite_deltaMeasure (𝕋 : TimeScale) : SigmaFinite 𝕋.deltaMeasure := by
  have hloc : IsLocallyFiniteMeasure 𝕋.deltaMeasure := 𝕋.isLocallyFiniteMeasure_deltaMeasure
  infer_instance

/-- Every `𝕋.deltaSubMeasure` is $\sigma$-finite on the subtype `𝕋`. -/
theorem sigmaFinite_deltaSubMeasure (𝕋 : TimeScale) : SigmaFinite 𝕋.deltaSubMeasure := by
  refine ⟨⟨⟨fun n : ℕ ↦ Subtype.val ⁻¹' Set.Ico (-(n : ℝ)) (n : ℝ), fun _ ↦ Set.mem_univ _,
    ?_, ?_⟩⟩⟩
  · intro n
    rw [deltaSubMeasure_apply (_root_.measurableSet_Ico.preimage measurable_subtypeVal)]
    have hsub : Subtype.val '' ((Subtype.val : 𝕋 → ℝ) ⁻¹' Set.Ico (-(n : ℝ)) (n : ℝ)) ⊆
        Set.Ico (-(n : ℝ)) (n : ℝ) := Set.image_preimage_subset _ _
    refine lt_of_le_of_lt (measure_mono hsub) ?_
    rw [← 𝕋.caratheodoryDeltaMeasure_eq_deltaMeasure]
    exact (𝕋.caratheodoryDeltaMeasure_Ico_le_deltaMeasure (-(n : ℝ)) (n : ℝ)).2.lt_top
  · ext t
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_Ico, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt |t.val|
    exact ⟨n, (abs_lt.mp hn).1.le, (abs_lt.mp hn).2⟩

/-- `Subtype.val : 𝕋 → ℝ` is measure-preserving from `(𝕋, 𝕋.deltaSubMeasure)` to
`(ℝ, 𝕋.deltaMeasure)`. -/
theorem measurePreserving_coe_deltaSubMeasure (𝕋 : TimeScale) :
    MeasurePreserving (Subtype.val : 𝕋 → ℝ) 𝕋.deltaSubMeasure 𝕋.deltaMeasure :=
  ⟨measurable_subtypeVal, 𝕋.map_coe_deltaSubMeasure⟩

/-- For any `t ∉ 𝕋`, `𝕋.deltaMeasure {t} = 0`. -/
theorem deltaMeasure_apply_singleton_of_notMem {𝕋 : TimeScale} {t : ℝ} (ht : t ∉ 𝕋) :
    𝕋.deltaMeasure {t} = 0 :=
  measure_mono_null (Set.singleton_subset_iff.mpr ht) 𝕋.deltaMeasure_compl_carrier_eq_zero

/-- Any time scale whose carrier is a singleton `{a}` has zero `deltaMeasure`. -/
theorem deltaMeasure_singleton_carrier_eq_zero {𝕋 : TimeScale} {a : ℝ}
    (h𝕋 : (𝕋 : Set ℝ) = {a}) : 𝕋.deltaMeasure = 0 := by
  have hempty : IsEmpty 𝕋.rightScatteredSet := ⟨fun ⟨t, ht⟩ ↦ by
    have hta : t = a := Set.mem_singleton_iff.mp (h𝕋 ▸ ht.1)
    subst hta
    have hsig : 𝕋.sigma t = t :=
      sigma_eq_self_of_forall_le fun s hs ↦ (Set.mem_singleton_iff.mp (h𝕋 ▸ hs)).le
    exact (hsig ▸ ht.2).false⟩
  have hvol : volume (𝕋 : Set ℝ) = 0 := by rw [h𝕋]; simp
  rw [deltaMeasure_def, Measure.restrict_eq_zero.mpr hvol, Measure.sum_of_isEmpty, add_zero]

/-- Restricting `𝕋.deltaMeasure` to `Set.Ico a b` when `Set.Icc a b ⊆ 𝕋` coincides with
Lebesgue measure restricted to `Set.Icc a b`. -/
theorem deltaMeasure_restrict_Ico_of_Icc_subset {𝕋 : TimeScale} {a b : ℝ}
    (hsub : Set.Icc a b ⊆ 𝕋) :
    𝕋.deltaMeasure.restrict (Set.Ico a b) = volume.restrict (Set.Icc a b) := by
  classical
  ext s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs, deltaMeasure_def, add_apply,
    Measure.restrict_apply (hs.inter _root_.measurableSet_Ico),
    Measure.sum_apply_of_countable]
  have hinter : s ∩ Set.Ico a b ∩ (𝕋 : Set ℝ) = s ∩ Set.Ico a b :=
    Set.inter_eq_left.mpr (Set.inter_subset_right.trans (Set.Ico_subset_Icc_self.trans hsub))
  have htsum : (∑' t : 𝕋.rightScatteredSet,
      (ENNReal.ofReal (𝕋.mu t.val) • Measure.dirac t.val) (s ∩ Set.Ico a b)) = 0 := by
    refine tsum_eq_zero_iff.mpr fun t ↦ ?_
    simp only [smul_apply, Measure.dirac_apply' _ (hs.inter _root_.measurableSet_Ico), smul_eq_mul]
    by_cases hmem : t.val ∈ s ∩ Set.Ico a b
    · exfalso
      have hsig_le : 𝕋.sigma t.val ≤ t.val := le_of_forall_pos_lt_add fun ε hε ↦ by
        let m : ℝ := (t.val + min b (t.val + ε)) / 2
        have hmin : t.val < min b (t.val + ε) := lt_min hmem.2.2 (lt_add_of_pos_right t.val hε)
        have htm : t.val < m := by dsimp [m]; linarith
        have hmb : m ≤ b := by dsimp [m]; linarith [min_le_left b (t.val + ε), hmem.2.2.le]
        have hmT : m ∈ 𝕋 := hsub ⟨hmem.2.1.trans htm.le, hmb⟩
        exact (sigma_le_of_mem_of_lt hmT htm).trans_lt
          (by dsimp [m]; linarith [min_le_right b (t.val + ε)])
      exact t.property.2.not_ge hsig_le
    · simp [hmem]
  rw [hinter, htsum, add_zero]
  have hdiff : (s ∩ Set.Icc a b) \ (s ∩ Set.Ico a b) ⊆ {b} := fun x hx ↦
    Set.mem_singleton_iff.mpr (le_antisymm hx.1.2.2 (not_lt.mp fun hlt ↦
      hx.2 ⟨hx.1.1, hx.1.2.1, hlt⟩))
  refine le_antisymm (measure_mono (Set.inter_subset_inter_right _ Set.Ico_subset_Icc_self)) ?_
  calc volume (s ∩ Set.Icc a b)
      ≤ volume ((s ∩ Set.Ico a b) ∪ ((s ∩ Set.Icc a b) \ (s ∩ Set.Ico a b))) :=
          measure_mono fun x hx ↦ if h : x ∈ s ∩ Set.Ico a b then Or.inl h else Or.inr ⟨hx, h⟩
    _ ≤ volume (s ∩ Set.Ico a b) + volume ((s ∩ Set.Icc a b) \ (s ∩ Set.Ico a b)) :=
          measure_union_le _ _
    _ ≤ volume (s ∩ Set.Ico a b) + volume ({b} : Set ℝ) := add_le_add le_rfl (measure_mono hdiff)
    _ = volume (s ∩ Set.Ico a b) := by simp

/-- Restricting `𝕋.deltaMeasure` to `Set.Icc a b` when `a ≤ b` and `Set.Icc a b ⊆ 𝕋` equals
Lebesgue measure on `Set.Icc a b` plus the right-endpoint Dirac atom `𝕋.mu b • δ_b`. -/
theorem deltaMeasure_restrict_Icc_of_Icc_subset {𝕋 : TimeScale} {a b : ℝ} (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ 𝕋) :
    𝕋.deltaMeasure.restrict (Set.Icc a b) =
      volume.restrict (Set.Icc a b) + ENNReal.ofReal (𝕋.mu b) • Measure.dirac b := by
  have hpart : Set.Icc a b = Set.Ico a b ∪ {b} := (Set.Ico_union_right hab).symm
  have hdisj : Disjoint (Set.Ico a b) {b} :=
    Set.disjoint_singleton_right.mpr fun hb ↦ lt_irrefl b hb.2
  conv_lhs => rw [hpart, Measure.restrict_union hdisj (MeasurableSet.singleton b)]
  rw [deltaMeasure_restrict_Ico_of_Icc_subset hsub]
  congr 1
  ext s hs
  rw [Measure.restrict_apply hs, smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
  by_cases hb : b ∈ s
  · have hinter : s ∩ {b} = {b} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hb)
    rw [hinter, deltaMeasure_singleton_eq (hsub (Set.right_mem_Icc.mpr hab))]
    simp [hb]
  · simp [Set.inter_singleton_eq_empty.mpr hb, hb]

/-- Any finite time scale `𝕋` has purely atomic `deltaMeasure` equal to the Dirac sum over all
points of `𝕋` weighted by `𝕋.mu`. -/
theorem deltaMeasure_of_finite {𝕋 : TimeScale} (hf : (𝕋 : Set ℝ).Finite) :
    𝕋.deltaMeasure =
      Measure.sum (fun t : 𝕋 ↦ ENNReal.ofReal (𝕋.mu t.val) • Measure.dirac t.val) := by
  classical
  have _ : Countable 𝕋 := hf.countable.to_subtype
  ext s hs
  rw [deltaMeasure_def, add_apply, Measure.restrict_apply hs,
    (hf.subset Set.inter_subset_right).countable.measure_zero, zero_add,
    Measure.sum_apply_of_countable, Measure.sum_apply_of_countable]
  simp only [smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
  let f : 𝕋 → ℝ≥0∞ := fun t ↦ s.indicator (fun x ↦ ENNReal.ofReal (𝕋.mu x)) t.val
  have h1 : (∑' t : 𝕋.rightScatteredSet, ENNReal.ofReal (𝕋.mu t.val) * s.indicator 1 t.val) =
      ∑' t : 𝕋.rightScatteredSet, s.indicator (fun x ↦ ENNReal.ofReal (𝕋.mu x)) t.val :=
    tsum_congr fun t ↦ by by_cases ht : t.val ∈ s <;> simp [ht]
  have h2 : (∑' t : 𝕋, ENNReal.ofReal (𝕋.mu t.val) * s.indicator 1 t.val) = ∑' t : 𝕋, f t :=
    tsum_congr fun t ↦ by by_cases ht : t.val ∈ s <;> simp [f, ht]
  rw [h1, h2]
  let e : 𝕋.rightScatteredSet ≃ {t : 𝕋 // t.val ∈ 𝕋.rightScatteredSet} :=
    { toFun := fun t ↦ ⟨⟨t.val, t.property.1⟩, t.property⟩
      invFun := fun t ↦ ⟨t.val.val, t.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsub : (∑' t : 𝕋.rightScatteredSet,
      s.indicator (fun x ↦ ENNReal.ofReal (𝕋.mu x)) t.val) =
      ∑' t : 𝕋, ({t : 𝕋 | t.val ∈ 𝕋.rightScatteredSet}).indicator f t :=
    (e.tsum_eq fun t : {t : 𝕋 // t.val ∈ 𝕋.rightScatteredSet} ↦ f t.val).trans
      (tsum_subtype {t : 𝕋 | t.val ∈ 𝕋.rightScatteredSet} f)
  rw [hsub]
  refine tsum_congr fun t ↦ ?_
  by_cases hrs : t.val ∈ 𝕋.rightScatteredSet
  · rw [Set.indicator_of_mem (show t ∈ {t : 𝕋 | t.val ∈ 𝕋.rightScatteredSet} from hrs)]
  · rw [Set.indicator_of_notMem (show t ∉ {t : 𝕋 | t.val ∈ 𝕋.rightScatteredSet} from hrs)]
    have hmu : 𝕋.mu t.val = 0 := by
      rw [mu_def, le_antisymm (not_lt.mp fun hlt ↦ hrs ⟨t.property, hlt⟩)
          (𝕋.le_sigma t.val), sub_self]
    by_cases hmem : t.val ∈ s <;> simp [f, hmem, hmu]

end RegularityAndSpecializations

/-! ### 7. Concrete Interval and Discrete Time-Scale Witnesses -/

section Witnesses

/-- Any time scale whose carrier is `Set.Icc a b` has `deltaMeasure` equal to Lebesgue measure
restricted to `Set.Icc a b`. -/
theorem deltaMeasure_eq_volume_restrict_Icc {𝕋 : TimeScale} {a b : ℝ}
    (h𝕋 : (𝕋 : Set ℝ) = Set.Icc a b) :
    𝕋.deltaMeasure = volume.restrict (Set.Icc a b) := by
  have hempty : IsEmpty 𝕋.rightScatteredSet := by
    refine ⟨fun ⟨t, ht⟩ ↦ ?_⟩
    have htIcc : t ∈ Set.Icc a b := h𝕋 ▸ ht.1
    have hlt := ht.2
    rcases eq_or_lt_of_le htIcc.2 with rfl | htb
    · have hsig : 𝕋.sigma t = t :=
        sigma_eq_self_of_forall_le fun s hs ↦ (h𝕋 ▸ SetLike.mem_coe.mpr hs).2
      rw [hsig] at hlt
      exact lt_irrefl t hlt
    · have hsig_le : 𝕋.sigma t ≤ t := by
        refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
        let m : ℝ := min b (t + ε / 2)
        have hm_gt : t < m := lt_min htb (by linarith)
        have hm_mem : m ∈ 𝕋 := by
          rw [← SetLike.mem_coe, h𝕋]
          exact ⟨htIcc.1.trans hm_gt.le, min_le_left _ _⟩
        have h1 : 𝕋.sigma t ≤ m := sigma_le_of_mem_of_lt hm_mem hm_gt
        have h2 : m ≤ t + ε / 2 := min_le_right _ _
        linarith
      exact not_le_of_gt hlt hsig_le
  rw [deltaMeasure_def, h𝕋, Measure.sum_of_isEmpty, add_zero]

/- On the unit interval time scale `[0, 1]`, `deltaMeasure` equals `volume.restrict (Set.Icc 0 1)`,
both `deltaMeasure` and `deltaSubMeasure` are probability measures, and pushing forward
`volume.restrict (Set.Icc 0 1)` by `rho` recovers `deltaMeasure`. -/
example :
    let U : TimeScale := ⟨Set.Icc 0 1, ⟨0, by norm_num⟩, isClosed_Ici.inter isClosed_Iic⟩
    U.deltaMeasure = volume.restrict (Set.Icc 0 1) ∧
      IsProbabilityMeasure U.deltaMeasure ∧
      IsProbabilityMeasure U.deltaSubMeasure ∧
      ((volume : Measure ℝ).restrict (Set.Icc 0 1)).map U.rho = U.deltaMeasure := by
  dsimp only
  let U : TimeScale := ⟨Set.Icc 0 1, ⟨0, by norm_num⟩, isClosed_Ici.inter isClosed_Iic⟩
  have hU : (U : Set ℝ) = Set.Icc 0 1 := rfl
  have h0 : (0 : ℝ) ∈ U := show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num
  have h1 : (1 : ℝ) ∈ U := show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num
  have hsub : (U : Set ℝ) ⊆ Set.Icc 0 1 := hU.subset
  exact ⟨deltaMeasure_eq_volume_restrict_Icc hU,
    isProbabilityMeasure_deltaMeasure_unit h0 h1 hsub,
    isProbabilityMeasure_deltaSubMeasure h0 h1 hsub,
    map_rho_volume_restrict_Icc h0 h1 hsub⟩

/- On the two-point time scale `{0, 1}`, `deltaMeasure` equals the Dirac measure at `0`,
satisfying probability and pushforward normalization with mass `1` at `0` and `0` at `1`. -/
example :
    let D : TimeScale := ⟨({0, 1} : Set ℝ), ⟨0, by simp⟩,
      ((Set.finite_singleton (1 : ℝ)).insert 0).isClosed⟩
    D.deltaMeasure = Measure.dirac 0 ∧
      IsProbabilityMeasure D.deltaMeasure ∧
      IsProbabilityMeasure D.deltaSubMeasure ∧
      D.deltaMeasure {0} = 1 ∧
      D.deltaMeasure {1} = 0 ∧
      ((volume : Measure ℝ).restrict (Set.Icc 0 1)).map D.rho = D.deltaMeasure := by
  dsimp only
  let D : TimeScale := ⟨({0, 1} : Set ℝ), ⟨0, by simp⟩,
    ((Set.finite_singleton (1 : ℝ)).insert 0).isClosed⟩
  have h0 : (0 : ℝ) ∈ D := show (0 : ℝ) ∈ ({0, 1} : Set ℝ) by simp
  have h1 : (1 : ℝ) ∈ D := show (1 : ℝ) ∈ ({0, 1} : Set ℝ) by simp
  have hsub : (D : Set ℝ) ⊆ Set.Icc 0 1 := by
    intro x hx
    rcases hx with rfl | rfl <;> norm_num
  have hsig0 : D.sigma 0 = 1 := by
    refine le_antisymm (sigma_le_of_mem_of_lt h1 zero_lt_one) ?_
    rw [sigma_eq_sInf_of_exists ⟨1, h1, zero_lt_one⟩]
    refine le_csInf ⟨1, h1, zero_lt_one⟩ ?_
    rintro x ⟨hx, hx0⟩
    rcases hx with rfl | rfl
    · exact absurd hx0 (lt_irrefl 0)
    · exact le_rfl
  have hsig1 : D.sigma 1 = 1 := sigma_eq_self_of_subset_Icc hsub le_rfl
  have hvolD : volume (D : Set ℝ) = 0 :=
    ((Set.finite_singleton (1 : ℝ)).insert 0).countable.measure_zero volume
  have hD_dirac : D.deltaMeasure = Measure.dirac 0 := by
    rw [deltaMeasure_def, Measure.restrict_eq_zero.mpr hvolD, zero_add]
    have hrs0 : D.IsRightScattered 0 := ⟨h0, by rw [hsig0]; norm_num⟩
    have hrs_eq : ∀ t : D.rightScatteredSet, t = ⟨0, hrs0⟩ := fun t ↦ by
      rcases t.property.1 with ht0 | ht1
      · exact Subtype.ext ht0
      · have hlt := t.property.2
        rw [ht1, hsig1] at hlt
        exact absurd hlt (lt_irrefl 1)
    ext A hA
    rw [Measure.sum_apply_of_countable]
    rw [tsum_eq_single ⟨0, hrs0⟩ fun t ht ↦ absurd (hrs_eq t) ht]
    simp [mu_def, hsig0]
  refine ⟨hD_dirac,
    isProbabilityMeasure_deltaMeasure_unit h0 h1 hsub,
    isProbabilityMeasure_deltaSubMeasure h0 h1 hsub,
    ?_, ?_,
    map_rho_volume_restrict_Icc h0 h1 hsub⟩
  · rw [deltaMeasure_singleton_eq h0, mu_def, hsig0]; norm_num
  · rw [deltaMeasure_singleton_eq h1, mu_def, hsig1]; norm_num

end Witnesses

end TimeScale

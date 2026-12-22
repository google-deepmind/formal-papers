module

public import PaperLib.Probability.VariationalSPDE.CylindricalWiener

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Burkholder–Davis–Gundy $L^1$ Bound for Cylindrical Wiener Integrals

Builds on `ProbabilityTheory.IsCylindricalHSWienerIntegral` to establish:

1. **Progressive & supremum regularity helpers**: `[0, t]`-integrals of strongly progressive
   processes are `ℱ t`-strongly measurable
   (`IsStronglyProgressiveOn.stronglyMeasurable_setIntegral_Icc`),
   together with compact-`Iic` supremum bounds and integrability helpers.
2. **Finite-grid stopped Wiener integrals**: stopping a cylindrical Wiener integral `I` at a
   finite-grid stopping time `τ` preserves the Wiener-integral representation and satisfies
   `E[sup_{s ≤ T} ‖I_{s ∧ τ}‖^2] ≤ 4 E[∫_0^τ ‖Φ_s‖_HS^2 ds]`
   (`IsCylindricalHSWienerIntegral.integral_sq_sSup_stopped_grid_le`).
3. **Elementary $p = 1$ BDG inequality**: dyadic hitting times yield Lenglart's tail inequality
   and, by layer-cake integration,
   `E[sup_{t ≤ T} ‖I_t‖] ≤ 9 E[(∫_0^T ‖Φ_s‖_HS^2 ds)^{1/2}]`
   (`IsCylindricalHSWienerIntegral.integral_sSup_norm_le_bdg`).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace Topology Interval

namespace ProbabilityTheory

/-! ### Progressive measurability and running-supremum helpers -/

section Helpers

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]

private lemma isCompact_Iic_nnreal (T : ℝ≥0) : IsCompact (Iic T) := by
  rw [← Set.Icc_bot]; exact isCompact_Icc

/-- Boundedness above of `(fun t ↦ ‖f t‖) '' Iic T` for any function continuous on `Iic T`. -/
theorem bddAbove_norm_image_Iic {T : ℝ≥0} {f : ℝ≥0 → E} (hf : ContinuousOn f (Iic T)) :
    BddAbove ((fun t : ℝ≥0 ↦ ‖f t‖) '' Iic T) :=
  ((isCompact_Iic_nnreal T).image_of_continuousOn hf.norm).bddAbove

/-- Boundedness above of `(fun t ↦ |f t|) '' Iic T` for a real function continuous on `Iic T`. -/
theorem bddAbove_abs_image_Iic {T : ℝ≥0} {f : ℝ≥0 → ℝ} (hf : ContinuousOn f (Iic T)) :
    BddAbove ((fun t : ℝ≥0 ↦ |f t|) '' Iic T) :=
  ((isCompact_Iic_nnreal T).image_of_continuousOn hf.abs).bddAbove

private lemma sSup_norm_image_Iic_nonneg {T : ℝ≥0} (f : ℝ≥0 → E) :
    0 ≤ sSup ((fun t : ℝ≥0 ↦ ‖f t‖) '' Iic T) :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _

private lemma sSup_abs_image_Iic_nonneg {T : ℝ≥0} (f : ℝ≥0 → ℝ) :
    0 ≤ sSup ((fun t : ℝ≥0 ↦ |f t|) '' Iic T) :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _

/-- Pointwise norm is bounded by the running supremum on `Iic T`. -/
theorem norm_le_sSup_image_Iic {T t : ℝ≥0} (ht : t ≤ T) {f : ℝ≥0 → E}
    (hf : ContinuousOn f (Iic T)) :
    ‖f t‖ ≤ sSup ((fun s : ℝ≥0 ↦ ‖f s‖) '' Iic T) :=
  le_csSup (bddAbove_norm_image_Iic hf) ⟨t, ht, rfl⟩

/-- Pointwise absolute value is bounded by the running supremum on `Iic T`. -/
theorem abs_le_sSup_image_Iic {T t : ℝ≥0} (ht : t ≤ T) {f : ℝ≥0 → ℝ}
    (hf : ContinuousOn f (Iic T)) :
    |f t| ≤ sSup ((fun s : ℝ≥0 ↦ |f s|) '' Iic T) :=
  le_csSup (bddAbove_abs_image_Iic hf) ⟨t, ht, rfl⟩

/-- Measurability of the running supremum of `|X t ω|` on `Iic T`. -/
theorem measurable_sSup_abs_image_Iic {T : ℝ≥0} {X : ℝ≥0 → Ω → ℝ}
    (hX : ∀ t ≤ T, StronglyMeasurable (X t))
    (hcont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ X t ω) (Iic T)) :
    Measurable (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ |X t ω|) '' Iic T)) := by
  have heq : (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ |X t ω|) '' Iic T)) =
      fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T) := by
    funext ω; simp [Real.norm_eq_abs]
  rw [heq]
  exact measurable_sSup_norm_image_Iic (T := T) hX hcont

/-- A process that is strongly adapted on `[0, T]` with continuous paths on `[0, T]` is strongly
progressive on `[0, T]`. -/
theorem isStronglyProgressiveOn_of_continuousOn {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    {X : ℝ≥0 → Ω → E} (hadapt : ∀ t ≤ T, StronglyMeasurable[ℱ t] (X t))
    (hcont : ∀ ω, ContinuousOn (fun t ↦ X t ω) (Iic T)) :
    IsStronglyProgressiveOn ℱ T X := fun t ht ↦
  @stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable Ω E (Iic t)
    _ _ _ _ _ _ _ (ℱ t) (fun (s : Iic t) ω ↦ X s ω)
    (fun ω ↦ ((hcont ω).mono (Iic_subset_Iic.mpr ht)).domRestrict)
    (fun s ↦ (hadapt s (s.property.trans ht)).mono (ℱ.mono s.property))

/-- The `[0, t]`-time integral of a strongly progressive process on `[0, T]` is
`ℱ t`-strongly measurable for every `t ≤ T`. -/
theorem IsStronglyProgressiveOn.stronglyMeasurable_setIntegral_Icc [NormedSpace ℝ E]
    {ℱ : Filtration ℝ≥0 mΩ} {T t : ℝ≥0} (ht : t ≤ T) {f : ℝ≥0 → Ω → E}
    (hf : IsStronglyProgressiveOn ℱ T f) :
    StronglyMeasurable[ℱ t] (fun ω ↦ ∫ s in Icc (0 : ℝ) t, f s.toNNReal ω) := by
  let mP : MeasurableSpace (ℝ × Ω) := MeasurableSpace.prod inferInstance (ℱ t)
  let φ : ℝ × Ω → Iic t × Ω := fun p ↦ (⟨min p.1.toNNReal t, min_le_right _ _⟩, p.2)
  have hφ : @Measurable (ℝ × Ω) (Iic t × Ω) mP
      (Subtype.instMeasurableSpace.prod (ℱ t)) φ :=
    (((continuous_real_toNNReal.measurable.comp (@measurable_fst ℝ Ω _ (ℱ t))).min
      measurable_const).subtype_mk).prodMk (@measurable_snd ℝ Ω _ (ℱ t))
  have hbase : StronglyMeasurable[mP] (fun p : ℝ × Ω ↦ f (min p.1.toNNReal t) p.2) :=
    (hf t ht).comp_measurable hφ
  have hint : StronglyMeasurable[ℱ t]
      (fun ω ↦ ∫ s in Icc (0 : ℝ) t, f (min s.toNNReal t) ω) :=
    @StronglyMeasurable.integral_prod_left' ℝ Ω E _ (ℱ t)
      (volume.restrict (Icc (0 : ℝ) t)) _ _ _ _ hbase
  have heq : (fun ω ↦ ∫ s in Icc (0 : ℝ) t, f (min s.toNNReal t) ω) =
      fun ω ↦ ∫ s in Icc (0 : ℝ) t, f s.toNNReal ω := by
    funext ω
    refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs.2)]
  rwa [heq] at hint

/-- On a finite measure space, the square root of any nonnegative integrable function is
integrable. -/
theorem integrable_sqrt_of_integrable {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ}
    (hf : Integrable f P) (hnn : ∀ ω, 0 ≤ f ω) :
    Integrable (fun ω ↦ Real.sqrt (f ω)) P := by
  refine (hf.add (integrable_const (1 : ℝ))).mono'
    (Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  dsimp only [Pi.add_apply]
  nlinarith [Real.sq_sqrt (hnn ω), sq_nonneg (Real.sqrt (f ω) - 1)]

/-- The running supremum of `|X - Y|` on `[0, T]` is integrable whenever `X` and `Y` are
adapted continuous processes with integrable running suprema. -/
theorem integrable_sSup_abs_sub {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {X Y : ℝ≥0 → Ω → ℝ}
    (hXa : ∀ t ≤ T, StronglyMeasurable[ℱ t] (X t))
    (hXc : ∀ ω, ContinuousOn (fun t ↦ X t ω) (Iic T))
    (hXi : Integrable (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T)) P)
    (hYa : ∀ t ≤ T, StronglyMeasurable[ℱ t] (Y t))
    (hYc : ∀ ω, ContinuousOn (fun t ↦ Y t ω) (Iic T))
    (hYi : Integrable (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖Y t ω‖) '' Iic T)) P) :
    Integrable (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ |X t ω - Y t ω|) '' Iic T)) P := by
  have hmeas := measurable_sSup_abs_image_Iic (T := T)
    (fun t ht ↦ ((hXa t ht).sub (hYa t ht)).mono (ℱ.le t))
    (fun ω ↦ (hXc ω).sub (hYc ω))
  refine (hXi.add hYi).mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sSup_abs_image_Iic_nonneg _)]
  dsimp only [Pi.add_apply]
  refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  have h1 := norm_le_sSup_image_Iic ht (hXc ω)
  have h2 := norm_le_sSup_image_Iic ht (hYc ω)
  rw [Real.norm_eq_abs] at h1 h2
  linarith [abs_sub (X t ω) (Y t ω)]

/-- Pointwise measurability of level sets `{ω | τ ω = t j}` for a stopping time valued in a
strictly increasing finite grid `t 0, ..., t N`. -/
theorem measurableSet_eq_grid_of_stop {ℱ : Filtration ℝ≥0 mΩ} {N : ℕ} {t : ℕ → ℝ≥0}
    (ht0 : t 0 = 0) (ht_mono : StrictMonoOn t (Iic N))
    {τ : Ω → ℝ≥0} (hτ_val : ∀ ω, ∃ j ≤ N, τ ω = t j)
    (hτ_stop : ∀ i ≤ N, MeasurableSet[ℱ (t i)] {ω | τ ω ≤ t i})
    {j : ℕ} (hjN : j ≤ N) : MeasurableSet {ω | τ ω = t j} := by
  by_cases hj0 : j = 0
  · subst hj0
    have heq : {ω | τ ω = t 0} = {ω | τ ω ≤ t 0} := by ext ω; simp [ht0]
    rw [heq]; exact ℱ.le _ _ (hτ_stop 0 (Nat.zero_le _))
  · have heq : {ω | τ ω = t j} = {ω | τ ω ≤ t j} \ {ω | τ ω ≤ t (j - 1)} := by
      ext ω
      obtain ⟨k, hkN, hτk⟩ := hτ_val ω
      change τ ω = t j ↔ τ ω ≤ t j ∧ ¬ τ ω ≤ t (j - 1)
      rw [hτk]
      constructor
      · intro hkj_eq
        have hkj : k = j := ht_mono.injOn (mem_Iic.mpr hkN) (mem_Iic.mpr hjN) hkj_eq
        subst hkj
        exact ⟨le_rfl, (ht_mono (mem_Iic.mpr (by omega)) (mem_Iic.mpr hjN) (by omega)).not_ge⟩
      · rintro ⟨hle, hnot⟩
        have hkj : k ≤ j := le_of_not_gt fun hgt ↦
          hle.not_gt (ht_mono (mem_Iic.mpr hjN) (mem_Iic.mpr hkN) hgt)
        have hjk : j - 1 < k := lt_of_not_ge fun hge ↦
          hnot (ht_mono.monotoneOn (mem_Iic.mpr hkN) (mem_Iic.mpr (by omega)) hge)
        have : k = j := by omega
        rw [this]
    rw [heq]
    exact (ℱ.le _ _ (hτ_stop j hjN)).diff (ℱ.le _ _ (hτ_stop (j - 1) (by omega)))

end Helpers

/-! ### Finite-grid stopped Wiener integrals and elementary $p = 1$ BDG inequality -/

section StoppedAndBdg

variable {Ω κ U H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [TopologicalSpace.SeparableSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Stopping a cylindrical Hilbert–Schmidt Wiener integral at a finite-grid stopping time `τ`
yields a cylindrical Hilbert–Schmidt Wiener integral with `L^2`-supremum bounded by
`4 * E[∫_0^τ ‖Φ_s‖_HS^2 ds]`. -/
theorem IsCylindricalHSWienerIntegral.integral_sq_sSup_stopped_grid_le
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U} {T : ℝ≥0}
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I)
    {N : ℕ} {t : ℕ → ℝ≥0} (ht0 : t 0 = 0) (htN : t N = T)
    (ht_mono : StrictMonoOn t (Iic N))
    {τ : Ω → ℝ≥0} (hτ_val : ∀ ω, ∃ j ≤ N, τ ω = t j)
    (hτ_stop : ∀ i ≤ N, MeasurableSet[ℱ (t i)] {ω | τ ω ≤ t i}) :
    ∫ ω, (sSup ((fun s : ℝ≥0 ↦ ‖I (min s (τ ω)) ω‖) '' Iic T)) ^ 2 ∂P ≤
      4 * ∫ ω, (∫ s in Icc (0 : ℝ) (τ ω),
        (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P := by
  classical
  have ht_le {i : ℕ} (hi : i ≤ N) : t i ≤ T :=
    htN ▸ ht_mono.monotoneOn (mem_Iic.mpr hi) (mem_Iic.mpr le_rfl) hi
  let L : ℕ → Ω → (H →L[ℝ] H) := fun i ω ↦
    if t i < τ ω then ContinuousLinearMap.id ℝ H else 0
  let Φstep : ℕ → ℝ≥0 → Ω → (U →L[ℝ] H) := fun i s ω ↦
    if s ∈ Ioc (t i) (t (i + 1)) then (L i ω).comp (Φ s ω) else 0
  let Jstep : ℕ → ℝ≥0 → Ω → H := fun i s ω ↦
    L i ω (I (min (max s (t i)) (t (i + 1))) ω - I (t i) ω)
  have hstep_wiener (i : ℕ) (hi : i < N) :
      IsCylindricalHSWienerIntegral ℱ P β e T (Φstep i) (Jstep i) := by
    have hti_le : t i ≤ t (i + 1) := ht_mono.monotoneOn (mem_Iic.mpr hi.le)
      (mem_Iic.mpr (Nat.succ_le_of_lt hi)) (Nat.le_succ i)
    have hL_meas : StronglyMeasurable[ℱ (t i)] (L i) := by
      have hset : MeasurableSet[ℱ (t i)] {ω | t i < τ ω} := by
        have heq : {ω | t i < τ ω} = {ω | τ ω ≤ t i}ᶜ := by ext ω; simp [not_le]
        rw [heq]; exact (hτ_stop i hi.le).compl
      have heq : L i = {ω | t i < τ ω}.indicator (fun _ ↦ ContinuousLinearMap.id ℝ H) := by
        funext ω; by_cases h : t i < τ ω <;> simp [L, h]
      rw [heq]; exact stronglyMeasurable_const.indicator hset
    have hL_bd (ω : Ω) : ‖L i ω‖ ≤ 1 := by
      by_cases h : t i < τ ω
      · simp only [L, h, ↓reduceIte]; exact ContinuousLinearMap.norm_id_le
      · simp [L, h]
    exact hI.indicator_Ioc_comp_left hβ hti_le (ht_le (Nat.succ_le_of_lt hi)) hL_meas zero_le_one
      hL_bd
  have hsum_wiener : ∀ m ≤ N, IsCylindricalHSWienerIntegral ℱ P β e T
      (fun s ω ↦ ∑ i ∈ Finset.range m, Φstep i s ω)
      (fun s ω ↦ ∑ i ∈ Finset.range m, Jstep i s ω) := by
    intro m hm
    induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact isCylindricalHSWienerIntegral_zero (H := H) hβ.isCylindricalPreBrownian e T
    | succ m ih =>
      simpa only [Finset.sum_range_succ] using
        (ih (Nat.le_of_succ_le hm)).wAdd hβ (hstep_wiener m (Nat.lt_of_succ_le hm))
  have hJ_eq (s : ℝ≥0) (ω : Ω) :
      ∑ i ∈ Finset.range N, Jstep i s ω = I (min s (τ ω)) ω := by
    obtain ⟨j, hjN, hτj⟩ := hτ_val ω
    have hsplit : ∑ i ∈ Finset.range N, Jstep i s ω =
        ∑ i ∈ Finset.range j, (I (min (max s (t i)) (t (i + 1))) ω - I (t i) ω) := by
      rw [← Finset.sum_subset (Finset.range_mono hjN) fun i hi hnot ↦ ?_]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hilt : i < j := Finset.mem_range.mp hi
        have hlt : t i < τ ω := hτj ▸ ht_mono (mem_Iic.mpr (hilt.le.trans hjN))
          (mem_Iic.mpr hjN) hilt
        simp [Jstep, L, hlt]
      · have hjle : j ≤ i := not_lt.mp (by simpa [Finset.mem_range] using hnot)
        have hnotlt : ¬ t i < τ ω := not_lt.mpr (hτj ▸ ht_mono.monotoneOn (mem_Iic.mpr hjN)
          (mem_Iic.mpr (Finset.mem_range.mp hi).le) hjle)
        simp [Jstep, L, hnotlt]
    rw [hsplit, hτj]
    have htele : ∀ k ≤ j,
        ∑ i ∈ Finset.range k, (I (min (max s (t i)) (t (i + 1))) ω - I (t i) ω) =
          I (min s (t k)) ω := by
      intro k hk
      induction k with
      | zero => simp [ht0, hI.eval_zero ω]
      | succ k ihk =>
        rw [Finset.sum_range_succ, ihk (Nat.le_of_succ_le hk)]
        have htk_le : t k ≤ t (k + 1) := ht_mono.monotoneOn
          (mem_Iic.mpr ((Nat.le_of_succ_le hk).trans hjN))
          (mem_Iic.mpr (hk.trans hjN)) (Nat.le_succ k)
        by_cases hsk : s ≤ t k
        · rw [min_eq_left hsk, max_eq_right hsk, min_eq_left htk_le, sub_self, add_zero,
            min_eq_left (hsk.trans htk_le)]
        · have hks : t k ≤ s := le_of_not_ge hsk
          rw [min_eq_right hks, max_eq_left hks, add_sub_cancel]
    exact htele j le_rfl
  have hΦ_eq (ω : Ω) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) T) :
      (∑ i ∈ Finset.range N, Φstep i s.toNNReal ω) =
        if s ≤ (τ ω : ℝ) then Φ s.toNNReal ω else 0 := by
    obtain ⟨j, hjN, hτj⟩ := hτ_val ω
    have hs_pos : (0 : ℝ≥0) < s.toNNReal := Real.toNNReal_pos.mpr hs.1
    have hs_leT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
    have hex : ∃! i, i < N ∧ s.toNNReal ∈ Ioc (t i) (t (i + 1)) := by
      have hset : (Finset.filter (fun i ↦ s.toNNReal ≤ t i) (Finset.Iic N)).Nonempty :=
        ⟨N, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr le_rfl, htN.symm ▸ hs_leT⟩⟩
      let m := (Finset.filter (fun i ↦ s.toNNReal ≤ t i) (Finset.Iic N)).min' hset
      have hm_mem := Finset.mem_filter.mp (Finset.min'_mem _ hset)
      have hm_leN : m ≤ N := Finset.mem_Iic.mp hm_mem.1
      have hm_pos : 0 < m := by
        by_contra h0; push Not at h0
        have hm0 : m = 0 := Nat.eq_zero_of_le_zero h0
        exact hs_pos.not_ge (ht0 ▸ hm0 ▸ hm_mem.2)
      have hm_pred : t (m - 1) < s.toNNReal := by
        by_contra hge; push Not at hge
        have hmem_p : m - 1 ∈ Finset.filter (fun i ↦ s.toNNReal ≤ t i) (Finset.Iic N) :=
          Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (by omega), hge⟩
        have := Finset.min'_le _ _ hmem_p
        omega
      refine ⟨m - 1,
        ⟨by omega, hm_pred, by rw [Nat.sub_add_cancel hm_pos]; exact hm_mem.2⟩, ?_⟩
      rintro i ⟨hiN, hi1, hi2⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : i + 1 ≤ m - 1 := by omega
        have := ht_mono.monotoneOn (mem_Iic.mpr (Nat.succ_le_of_lt hiN))
          (mem_Iic.mpr (by omega)) hle
        exact hm_pred.not_ge (hi2.trans this)
      · have hle : m ≤ i := by omega
        have := ht_mono.monotoneOn (mem_Iic.mpr hm_leN) (mem_Iic.mpr hiN.le) hle
        exact hi1.not_ge (hm_mem.2.trans this)
    obtain ⟨i, ⟨hiN, hi_mem⟩, hi_uniq⟩ := hex
    rw [Finset.sum_eq_single i
      (fun l hl hne ↦ by
        have hnot : s.toNNReal ∉ Ioc (t l) (t (l + 1)) := fun hm ↦
          hne (hi_uniq l ⟨Finset.mem_range.mp hl, hm⟩)
        simp only [Φstep, hnot, ↓reduceIte])
      (fun h ↦ (h (Finset.mem_range.mpr hiN)).elim)]
    simp only [Φstep, hi_mem, ↓reduceIte]
    have hiff : t i < τ ω ↔ s ≤ (τ ω : ℝ) := by
      rw [hτj]
      constructor
      · intro hlt
        have hij : i < j := lt_of_not_ge fun hge ↦
          hlt.not_ge (ht_mono.monotoneOn (mem_Iic.mpr hjN) (mem_Iic.mpr hiN.le) hge)
        have hle : t (i + 1) ≤ t j := ht_mono.monotoneOn
          (mem_Iic.mpr (Nat.succ_le_of_lt hiN)) (mem_Iic.mpr hjN) (Nat.succ_le_of_lt hij)
        exact Real.toNNReal_le_iff_le_coe.mp (hi_mem.2.trans hle)
      · intro hle
        exact hi_mem.1.trans_le (Real.toNNReal_le_iff_le_coe.mpr hle)
    by_cases hcond : s ≤ (τ ω : ℝ)
    · simp [L, hiff.mpr hcond, hcond]
    · simp [L, show ¬ t i < τ ω from fun h ↦ hcond (hiff.mp h), hcond]
  have hbd := (hsum_wiener N le_rfl).integral_sq_sSup_norm_le hβ
  have hJ_fun :
      (fun ω ↦
        (sSup ((fun s : ℝ≥0 ↦ ‖∑ i ∈ Finset.range N, Jstep i s ω‖) '' Iic T)) ^ 2) =
        fun ω ↦ (sSup ((fun s : ℝ≥0 ↦ ‖I (min s (τ ω)) ω‖) '' Iic T)) ^ 2 := by
    funext ω; congr 3; ext x; simp [hJ_eq]
  rw [hJ_fun] at hbd
  refine hbd.trans_eq ?_
  congr 1
  refine integral_congr_ae (hI.ae_integrableOn_hilbertSchmidtNorm_sq.mono fun ω _ ↦ ?_)
  dsimp only
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc]
  have hτ_leT : (τ ω : ℝ) ≤ (T : ℝ) := by
    obtain ⟨j, hjN, hτj⟩ := hτ_val ω; exact NNReal.coe_le_coe.mpr (hτj ▸ ht_le hjN)
  have hrew : ∀ s ∈ Ioc (0 : ℝ) T,
      (∑ i ∈ Finset.range N, Φstep i s.toNNReal ω).hilbertSchmidtNorm ^ 2 =
        (Ioc (0 : ℝ) (τ ω)).indicator
          (fun r ↦ (Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2) s := by
    intro s hs
    rw [hΦ_eq ω hs]
    by_cases hle : s ≤ (τ ω : ℝ)
    · have hmem : s ∈ Ioc (0 : ℝ) (τ ω) := ⟨hs.1, hle⟩
      simp [hle, Set.indicator_of_mem hmem]
    · simp [hle]
  rw [setIntegral_congr_fun measurableSet_Ioc hrew,
    setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr (Ioc_subset_Ioc_right hτ_leT)]

private lemma lintegral_min_div_sq {x : ℝ} (hx : 0 ≤ x) :
    ∫⁻ a : ℝ in Ioi 0, ENNReal.ofReal (4 * min x (a ^ 2) / a ^ 2) =
      ENNReal.ofReal (8 * Real.sqrt x) := by
  rcases hx.eq_or_lt with rfl | hxpos
  · have hzero : ∀ a ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (4 * min (0 : ℝ) (a ^ 2) / a ^ 2) = 0 := by
      intro a _; rw [min_eq_left (sq_nonneg a)]; simp
    rw [setLIntegral_congr_fun measurableSet_Ioi hzero]; simp
  · have hspos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
    have hsplit : Ioi (0 : ℝ) = Ioc 0 (Real.sqrt x) ∪ Ioi (Real.sqrt x) :=
      (Ioc_union_Ioi_eq_Ioi hspos.le).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) (Real.sqrt x)) (Ioi (Real.sqrt x)) :=
      Set.disjoint_left.mpr fun a ha1 ha2 ↦ not_lt_of_ge ha1.2 ha2
    rw [hsplit, lintegral_union measurableSet_Ioi hdisj]
    have h1 : ∫⁻ a : ℝ in Ioc 0 (Real.sqrt x), ENNReal.ofReal (4 * min x (a ^ 2) / a ^ 2) =
        ENNReal.ofReal (4 * Real.sqrt x) := by
      have hcon : ∀ a ∈ Ioc (0 : ℝ) (Real.sqrt x),
          ENNReal.ofReal (4 * min x (a ^ 2) / a ^ 2) = ENNReal.ofReal 4 := by
        intro a ha
        have ha2 : a ^ 2 ≤ x := by
          have := pow_le_pow_left₀ ha.1.le ha.2 2
          rwa [Real.sq_sqrt hx] at this
        rw [min_eq_right ha2, mul_div_cancel_right₀ _ (pow_pos ha.1 2).ne']
      rw [setLIntegral_congr_fun measurableSet_Ioc hcon, setLIntegral_const,
        Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    have h2 : ∫⁻ a : ℝ in Ioi (Real.sqrt x), ENNReal.ofReal (4 * min x (a ^ 2) / a ^ 2) =
        ENNReal.ofReal (4 * Real.sqrt x) := by
      have hcon : ∀ a ∈ Ioi (Real.sqrt x),
          ENNReal.ofReal (4 * min x (a ^ 2) / a ^ 2) =
            ENNReal.ofReal (4 * x * a ^ (-2 : ℝ)) := by
        intro a ha
        have ha2 : x ≤ a ^ 2 := by
          have := pow_le_pow_left₀ hspos.le ha.le 2
          rwa [Real.sq_sqrt hx] at this
        have ha_pos : 0 < a := hspos.trans ha
        rw [min_eq_left ha2]
        congr 1
        rw [Real.rpow_neg ha_pos.le, Real.rpow_two, div_eq_mul_inv, mul_assoc]
      rw [setLIntegral_congr_fun measurableSet_Ioi hcon]
      have hint :
          IntegrableOn (fun a : ℝ ↦ 4 * x * a ^ (-2 : ℝ)) (Ioi (Real.sqrt x)) volume :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hspos).const_mul (4 * x)
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        ((ae_restrict_mem measurableSet_Ioi).mono fun a ha ↦
          mul_nonneg (by positivity) (Real.rpow_nonneg (hspos.trans ha).le _))]
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hspos]
      congr 1
      have hr : (-2 : ℝ) + 1 = -1 := by norm_num
      rw [hr, Real.rpow_neg_one, neg_div, div_neg_eq_neg_div, div_one, neg_neg]
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx
      field_simp [hspos.ne']
      linarith
    rw [h1, h2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring

/-- **Elementary $p = 1$ Burkholder–Davis–Gundy inequality** for cylindrical
Hilbert–Schmidt Wiener integrals with explicit constant `9`. -/
theorem IsCylindricalHSWienerIntegral.integral_sSup_norm_le_bdg
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U} {T : ℝ≥0}
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I) :
    ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖I t ω‖) '' Iic T) ∂P ≤
      9 * ∫ ω, Real.sqrt (∫ s in Icc (0 : ℝ) T,
        (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P := by
  classical
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let S : Ω → ℝ := fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖I t ω‖) '' Iic T)
  let A : ℝ≥0 → Ω → ℝ := fun t ω ↦
    ∫ s in Icc (0 : ℝ) t, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2
  have hS_nonneg (ω : Ω) : 0 ≤ S ω := sSup_norm_image_Iic_nonneg _
  have hA_nonneg (t : ℝ≥0) (ω : Ω) : 0 ≤ A t ω :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
  have hS_int : Integrable S P :=
    (hI.hasContinuousSupMoment.memLp_sSup_norm.mono_exponent one_le_two).integrable le_rfl
  have hAT_int : Integrable (A T) P := hI.integrable_integral_hilbertSchmidtNorm_sq
  have hsqrt_int : Integrable (fun ω ↦ Real.sqrt (A T ω)) P :=
    integrable_sqrt_of_integrable hAT_int (hA_nonneg T)
  rcases eq_or_ne T 0 with rfl | hT0
  · have hS0 (ω : Ω) : S ω = 0 := by
      have himg : ((fun t : ℝ≥0 ↦ ‖I t ω‖) '' Iic (0 : ℝ≥0)) = {0} := by
        ext x; simp only [mem_image, mem_Iic, mem_singleton_iff]
        constructor
        · rintro ⟨t, ht, rfl⟩; rw [le_antisymm ht zero_le, hI.eval_zero ω, norm_zero]
        · rintro rfl; exact ⟨0, le_rfl, by rw [hI.eval_zero ω, norm_zero]⟩
      simp [S, himg]
    have hLHS : ∫ ω, S ω ∂P = 0 := by simp [hS0]
    rw [hLHS]
    exact mul_nonneg (by norm_num) (integral_nonneg fun ω ↦ Real.sqrt_nonneg _)
  have hTpos : (0 : ℝ≥0) < T := pos_iff_ne_zero.mpr hT0
  have hA_prog : IsStronglyProgressiveOn ℱ T (fun t ω ↦ (Φ t ω).hilbertSchmidtNorm ^ 2) :=
    isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hI.isStronglyProgressiveOn
      (fun t ht ω ↦ hI.isHilbertSchmidt ht ω)
  have hA_sm (t : ℝ≥0) (ht : t ≤ T) : StronglyMeasurable[ℱ t] (A t) :=
    hA_prog.stronglyMeasurable_setIntegral_Icc ht
  have htail (a : ℝ) (ha : 0 < a) :
      P {ω | a < S ω} ≤ P {ω | a ^ 2 ≤ A T ω} +
        ENNReal.ofReal (4 / a ^ 2) * ∫⁻ ω, ENNReal.ofReal (min (A T ω) (a ^ 2)) ∂P := by
    let t : ℕ → ℕ → ℝ≥0 := fun n k ↦ ((k : ℝ≥0) / (2 ^ n : ℝ≥0)) * T
    have ht0 (n : ℕ) : t n 0 = 0 := by simp [t]
    have htN (n : ℕ) : t n (2 ^ n) = T := by
      apply NNReal.eq; dsimp only [t]; simp
    have ht_mono (n : ℕ) : StrictMonoOn (t n) (Iic (2 ^ n)) := by
      intro i _ j _ hij
      have hlt : (i : ℝ≥0) < (j : ℝ≥0) := by exact_mod_cast hij
      exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hlt (by positivity)) hTpos
    let τ : ℕ → Ω → ℝ≥0 := fun n ω ↦
      if h : (Finset.filter (fun k ↦ a ^ 2 ≤ A (t n k) ω) (Finset.Iic (2 ^ n))).Nonempty
      then t n ((Finset.filter (fun k ↦ a ^ 2 ≤ A (t n k) ω) (Finset.Iic (2 ^ n))).min' h)
      else T
    have hτ_val (n : ℕ) (ω : Ω) : ∃ j ≤ 2 ^ n, τ n ω = t n j := by
      by_cases h : (Finset.filter (fun k ↦ a ^ 2 ≤ A (t n k) ω) (Finset.Iic (2 ^ n))).Nonempty
      · refine ⟨(Finset.filter (fun k ↦ a ^ 2 ≤ A (t n k) ω)
            (Finset.Iic (2 ^ n))).min' h, ?_, ?_⟩
        · exact Finset.mem_Iic.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1
        · simp [τ, h]
      · exact ⟨2 ^ n, le_rfl, by simp [τ, h, htN n]⟩
    have hτ_le_iff (n i : ℕ) (hi : i ≤ 2 ^ n) (ω : Ω) :
        τ n ω ≤ t n i ↔ i = 2 ^ n ∨ ∃ k ≤ i, a ^ 2 ≤ A (t n k) ω := by
      by_cases hiN : i = 2 ^ n
      · subst hiN; rw [htN n]
        obtain ⟨j, hjN, hτj⟩ := hτ_val n ω
        have hle : t n j ≤ T := htN n ▸ (ht_mono n).monotoneOn (mem_Iic.mpr hjN)
          (mem_Iic.mpr le_rfl) hjN
        exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hτj ▸ hle⟩
      · simp only [hiN, false_or]
        by_cases hne :
            (Finset.filter (fun k ↦ a ^ 2 ≤ A (t n k) ω) (Finset.Iic (2 ^ n))).Nonempty
        · simp only [τ, hne, ↓reduceDIte]
          set m := (Finset.filter (fun k ↦ a ^ 2 ≤ A (t n k) ω) (Finset.Iic (2 ^ n))).min' hne
          have hm_mem := Finset.mem_filter.mp (Finset.min'_mem _ hne)
          have hm_le : m ≤ 2 ^ n := Finset.mem_Iic.mp hm_mem.1
          constructor
          · intro hle
            have hmi : m ≤ i := le_of_not_gt fun hgt ↦
              hle.not_gt (ht_mono n (mem_Iic.mpr hi) (mem_Iic.mpr hm_le) hgt)
            exact ⟨m, hmi, hm_mem.2⟩
          · rintro ⟨k, hki, hka⟩
            have hkm : m ≤ k := Finset.min'_le _ k (Finset.mem_filter.mpr
              ⟨Finset.mem_Iic.mpr (hki.trans hi), hka⟩)
            exact (ht_mono n).monotoneOn (mem_Iic.mpr hm_le) (mem_Iic.mpr hi) (hkm.trans hki)
        · simp only [τ, hne, ↓reduceDIte]
          have hlt : t n i < T := htN n ▸ ht_mono n (mem_Iic.mpr hi) (mem_Iic.mpr le_rfl)
            (lt_of_le_of_ne hi hiN)
          constructor
          · intro hle; exact (hlt.not_ge hle).elim
          · rintro ⟨k, hki, hka⟩
            exact (hne ⟨k, Finset.mem_filter.mpr
              ⟨Finset.mem_Iic.mpr (hki.trans hi), hka⟩⟩).elim
    have hτ_stop (n i : ℕ) (hi : i ≤ 2 ^ n) :
        MeasurableSet[ℱ (t n i)] {ω | τ n ω ≤ t n i} := by
      have heq : {ω | τ n ω ≤ t n i} =
          if i = 2 ^ n then univ else ⋃ k ∈ Finset.Iic i, {ω | a ^ 2 ≤ A (t n k) ω} := by
        ext ω
        change τ n ω ≤ t n i ↔ _
        rw [hτ_le_iff n i hi ω]
        by_cases hiN : i = 2 ^ n <;> simp [hiN]
      rw [heq]
      by_cases hiN : i = 2 ^ n
      · simp [hiN]
      · simp only [hiN, ↓reduceIte]
        refine Finset.measurableSet_biUnion _ fun k hk ↦ ?_
        have hki : k ≤ i := Finset.mem_Iic.mp hk
        have htk_le : t n k ≤ t n i := (ht_mono n).monotoneOn
          (mem_Iic.mpr (hki.trans hi)) (mem_Iic.mpr hi) hki
        have htkT : t n k ≤ T := htN n ▸ (ht_mono n).monotoneOn
          (mem_Iic.mpr (hki.trans hi)) (mem_Iic.mpr le_rfl) (hki.trans hi)
        exact ℱ.mono htk_le _ ((hA_sm (t n k) htkT).measurable measurableSet_Ici)
    have hstep (n : ℕ) :
        P {ω | a < S ω} ≤ P {ω | a ^ 2 ≤ A T ω} +
          ENNReal.ofReal (4 / a ^ 2) * ENNReal.ofReal (∫ ω, A (τ n ω) ω ∂P) := by
      let Sₙ : Ω → ℝ := fun ω ↦
        sSup ((fun s : ℝ≥0 ↦ ‖I (min s (τ n ω)) ω‖) '' Iic T)
      have hsub_ae : ({ω | a < S ω} : Set Ω) ≤ᵐ[P]
          ({ω | a ^ 2 ≤ A T ω} ∪ {ω | a < Sₙ ω}) := by
        filter_upwards [hI.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω hSω
        by_cases hAT : a ^ 2 ≤ A T ω
        · exact Or.inl hAT
        · right
          have hτT : τ n ω = T := by
            by_cases hne : (Finset.filter (fun k ↦ a ^ 2 ≤ A (t n k) ω)
                (Finset.Iic (2 ^ n))).Nonempty
            · obtain ⟨k, hk⟩ := hne
              have hk' := Finset.mem_filter.mp hk
              have htkT : t n k ≤ T := htN n ▸ (ht_mono n).monotoneOn
                (mem_Iic.mpr (Finset.mem_Iic.mp hk'.1)) (mem_Iic.mpr le_rfl)
                (Finset.mem_Iic.mp hk'.1)
              have hmono : A (t n k) ω ≤ A T ω := setIntegral_mono_set hω
                (Eventually.of_forall fun _ ↦ sq_nonneg _)
                (Eventually.of_forall (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr htkT)))
              exact (hAT (hk'.2.trans hmono)).elim
            · simp [τ, hne]
          have hSn_eq : Sₙ ω = S ω := by
            dsimp only [Sₙ, S]; congr 1; ext x; simp only [mem_image, mem_Iic]
            constructor
            · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, by rw [hτT, min_eq_left hs]⟩
            · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, by rw [hτT, min_eq_left hs]⟩
          change a < Sₙ ω
          rwa [hSn_eq]
      have hdoob := hI.integral_sq_sSup_stopped_grid_le hβ (ht0 n) (htN n) (ht_mono n)
        (hτ_val n) (hτ_stop n)
      have hSn_le_S (ω : Ω) : Sₙ ω ≤ S ω := by
        refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
        rintro _ ⟨s, hs, rfl⟩
        exact norm_le_sSup_image_Iic ((min_le_left s _).trans hs)
          (hI.hasContinuousSupMoment.continuousOn_path ω)
      have hSn_nonneg (ω : Ω) : 0 ≤ Sₙ ω := sSup_norm_image_Iic_nonneg _
      have hSn_meas : Measurable Sₙ := by
        have heq : Sₙ = fun ω ↦ ∑ j ∈ Finset.Iic (2 ^ n),
            ({ω' | τ n ω' = t n j}).indicator
              (fun ω' ↦ sSup ((fun s : ℝ≥0 ↦
                ‖I (min s (t n j)) ω'‖) '' Iic T)) ω := by
          funext ω
          obtain ⟨j, hjN, hτj⟩ := hτ_val n ω
          rw [Finset.sum_eq_single j
            (fun k hk hne ↦ Set.indicator_of_notMem (fun (h : τ n ω = t n k) ↦
              hne ((ht_mono n).injOn (mem_Iic.mpr (Finset.mem_Iic.mp hk))
                (mem_Iic.mpr hjN) (h.symm.trans hτj))) _)
            (fun h ↦ (h (Finset.mem_Iic.mpr hjN)).elim)]
          rw [Set.indicator_of_mem hτj]
          simp only [Sₙ, hτj]
        rw [heq]
        refine Finset.measurable_sum _ fun j hj ↦ ?_
        have hjN := Finset.mem_Iic.mp hj
        have hset := measurableSet_eq_grid_of_stop (ht0 n) (ht_mono n) (hτ_val n) (hτ_stop n) hjN
        have hsup_m : Measurable
            (fun ω' ↦ sSup ((fun s : ℝ≥0 ↦ ‖I (min s (t n j)) ω'‖) '' Iic T)) :=
          measurable_sSup_norm_image_Iic (T := T)
            (fun s hs ↦ ((hI.hasContinuousSupMoment.stronglyAdapted
              ((min_le_left s _).trans hs)).mono (ℱ.le _)))
            (fun ω' ↦ (hI.hasContinuousSupMoment.continuousOn_path ω').comp
              (continuous_id.min continuous_const).continuousOn
              (fun s hs ↦ (min_le_left s _).trans hs))
        exact hsup_m.indicator hset
      have hSn_sq_int : Integrable (fun ω ↦ Sₙ ω ^ 2) P :=
        (hI.hasContinuousSupMoment.memLp_sSup_norm.mono' hSn_meas.aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (hSn_nonneg ω)]
            exact hSn_le_S ω)).integrable_sq
      have hmarkov : P {ω | a < Sₙ ω} ≤
          ENNReal.ofReal (4 / a ^ 2) * ENNReal.ofReal (∫ ω, A (τ n ω) ω ∂P) := by
        have hinc : {ω | a < Sₙ ω} ⊆
            {ω | ENNReal.ofReal (a ^ 2) ≤ ENNReal.ofReal (Sₙ ω ^ 2)} :=
          fun ω hω ↦ ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ha.le hω.le 2)
        have hmk := mul_meas_ge_le_lintegral₀ (μ := P)
          (ENNReal.continuous_ofReal.measurable.comp (hSn_meas.pow_const 2)).aemeasurable
          (ENNReal.ofReal (a ^ 2))
        have hpos_e : ENNReal.ofReal (a ^ 2) ≠ 0 :=
          (ENNReal.ofReal_pos.mpr (sq_pos_of_pos ha)).ne'
        have hle1 : P {ω | a < Sₙ ω} ≤
            (ENNReal.ofReal (a ^ 2))⁻¹ * ∫⁻ ω, ENNReal.ofReal (Sₙ ω ^ 2) ∂P := by
          have hle' := mul_le_mul' (le_refl (ENNReal.ofReal (a ^ 2))⁻¹) hmk
          rw [← mul_assoc, ENNReal.inv_mul_cancel hpos_e ENNReal.ofReal_ne_top, one_mul] at hle'
          exact (measure_mono hinc).trans hle'
        rw [← ofReal_integral_eq_lintegral_ofReal hSn_sq_int
          (Eventually.of_forall fun _ ↦ sq_nonneg _)] at hle1
        refine hle1.trans ?_
        rw [← ENNReal.ofReal_inv_of_pos (sq_pos_of_pos ha),
          ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg a)),
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 / a ^ 2)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hmul := mul_le_mul_of_nonneg_left hdoob (inv_nonneg.mpr (sq_nonneg a))
        linarith [show (a ^ 2)⁻¹ * (4 * ∫ ω, A (τ n ω) ω ∂P) =
          4 / a ^ 2 * ∫ ω, A (τ n ω) ω ∂P by ring]
      exact ((measure_mono_ae hsub_ae).trans (measure_union_le _ _)).trans
        (add_le_add le_rfl hmarkov)
    have hAτ_tendsto : Tendsto (fun n ↦ ∫ ω, A (τ n ω) ω ∂P) atTop
        (𝓝 (∫ ω, min (A T ω) (a ^ 2) ∂P)) := by
      have hAτ_asm (n : ℕ) : AEStronglyMeasurable (fun ω ↦ A (τ n ω) ω) P := by
        have heq : (fun ω ↦ A (τ n ω) ω) = fun ω ↦ ∑ j ∈ Finset.Iic (2 ^ n),
            ({ω' | τ n ω' = t n j}).indicator (A (t n j)) ω := by
          funext ω
          obtain ⟨j, hjN, hτj⟩ := hτ_val n ω
          rw [Finset.sum_eq_single j
            (fun k hk hne ↦ Set.indicator_of_notMem (fun (h : τ n ω = t n k) ↦
              hne ((ht_mono n).injOn (mem_Iic.mpr (Finset.mem_Iic.mp hk))
                (mem_Iic.mpr hjN) (h.symm.trans hτj))) _)
            (fun h ↦ (h (Finset.mem_Iic.mpr hjN)).elim)]
          rw [Set.indicator_of_mem hτj, hτj]
        rw [heq]
        refine Finset.aestronglyMeasurable_fun_sum _ fun j hj ↦ ?_
        have hjN := Finset.mem_Iic.mp hj
        have htjT : t n j ≤ T := htN n ▸ (ht_mono n).monotoneOn
          (mem_Iic.mpr hjN) (mem_Iic.mpr le_rfl) hjN
        have hset := measurableSet_eq_grid_of_stop (ht0 n) (ht_mono n) (hτ_val n) (hτ_stop n) hjN
        exact ((hA_sm (t n j) htjT).mono (ℱ.le _)).aestronglyMeasurable.indicator hset
      refine tendsto_integral_of_dominated_convergence (A T) hAτ_asm hAT_int (fun n ↦ ?_) ?_
      · filter_upwards [hI.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω
        rw [Real.norm_of_nonneg (hA_nonneg (τ n ω) ω)]
        obtain ⟨j, hjN, hτj⟩ := hτ_val n ω
        have hleT : t n j ≤ T := htN n ▸ (ht_mono n).monotoneOn
          (mem_Iic.mpr hjN) (mem_Iic.mpr le_rfl) hjN
        exact setIntegral_mono_set hω (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr (hτj ▸ hleT))))
      · filter_upwards [hI.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω
        have hA_cont : ContinuousOn (fun r : ℝ ↦ ∫ s in Icc (0 : ℝ) r,
            (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc 0 T) := by
          have hint_iv : IntervalIntegrable
              (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) volume 0 T :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le (NNReal.coe_nonneg T)).mpr hω
          have hc := intervalIntegral.continuousOn_primitive_interval' hint_iv (left_mem_uIcc)
          rw [uIcc_of_le (NNReal.coe_nonneg T)] at hc
          refine hc.congr fun r hr ↦ ?_
          dsimp only
          rw [intervalIntegral.integral_of_le hr.1, integral_Icc_eq_integral_Ioc]
        have hA_uc := isCompact_Icc.uniformContinuousOn_of_continuous hA_cont
        by_cases hAT : A T ω < a ^ 2
        · rw [min_eq_left hAT.le]
          refine tendsto_const_nhds.congr fun n ↦ ?_
          symm
          have hne : ¬ (Finset.filter (fun k ↦ a ^ 2 ≤ A (t n k) ω)
              (Finset.Iic (2 ^ n))).Nonempty := by
            rintro ⟨k, hk⟩
            have hk' := Finset.mem_filter.mp hk
            have hleT : t n k ≤ T := htN n ▸ (ht_mono n).monotoneOn
              (mem_Iic.mpr (Finset.mem_Iic.mp hk'.1)) (mem_Iic.mpr le_rfl)
              (Finset.mem_Iic.mp hk'.1)
            have hmono : A (t n k) ω ≤ A T ω := setIntegral_mono_set hω
              (Eventually.of_forall fun _ ↦ sq_nonneg _)
              (Eventually.of_forall (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hleT)))
            linarith [hk'.2, hmono, hAT]
          simp [τ, hne]
        · have hge : a ^ 2 ≤ A T ω := le_of_not_gt hAT
          rw [min_eq_right hge]
          refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
          obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hA_uc ε hε
          obtain ⟨n₀, hn₀⟩ :=
            exists_pow_lt_of_lt_one (div_pos hδpos (NNReal.coe_pos.mpr hTpos))
              (by norm_num : (1 / 2 : ℝ) < 1)
          refine ⟨n₀, fun n hn ↦ ?_⟩
          have hne : (Finset.filter (fun k ↦ a ^ 2 ≤ A (t n k) ω)
              (Finset.Iic (2 ^ n))).Nonempty :=
            ⟨2 ^ n, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr le_rfl, htN n ▸ hge⟩⟩
          set m := (Finset.filter (fun k ↦ a ^ 2 ≤ A (t n k) ω) (Finset.Iic (2 ^ n))).min' hne
          have hm_mem := Finset.mem_filter.mp (Finset.min'_mem _ hne)
          have hm_le : m ≤ 2 ^ n := Finset.mem_Iic.mp hm_mem.1
          have hτ_eq : τ n ω = t n m := by simp [τ, hne, m]
          rw [hτ_eq]
          have hm_pos : 0 < m := by
            by_contra hm0; push Not at hm0
            have hm0' : m = 0 := Nat.eq_zero_of_le_zero hm0
            have hA0 : A (t n 0) ω = 0 := by simp [A, ht0 n]
            have : a ^ 2 ≤ 0 := hA0 ▸ hm0' ▸ hm_mem.2
            linarith [sq_pos_of_pos ha]
          have hprev : A (t n (m - 1)) ω < a ^ 2 := by
            by_contra hge'; push Not at hge'
            have hmem_p : m - 1 ∈ Finset.filter (fun k ↦ a ^ 2 ≤ A (t n k) ω)
                (Finset.Iic (2 ^ n)) :=
              Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (by omega), hge'⟩
            have := Finset.min'_le _ _ hmem_p
            omega
          have hdist_t : dist (t n m : ℝ) (t n (m - 1) : ℝ) < δ := by
            have hsub : (t n m : ℝ) - (t n (m - 1) : ℝ) = (T : ℝ) * (2 ^ n : ℝ)⁻¹ := by
              have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
                simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ m)
              simp only [t, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow,
                NNReal.coe_ofNat, hcast]
              field_simp; ring
            rw [Real.dist_eq, hsub, abs_of_nonneg (by positivity)]
            have hpow : (2 ^ n : ℝ)⁻¹ < δ / (T : ℝ) := by
              have hmon : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ n₀ :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
              have hrew : (1 / 2 : ℝ) ^ n = (2 ^ n : ℝ)⁻¹ := by rw [one_div, inv_pow]
              linarith
            have := (lt_div_iff₀ (NNReal.coe_pos.mpr hTpos)).mp hpow
            linarith
          have htm_mem : (t n m : ℝ) ∈ Icc (0 : ℝ) T :=
            ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr (htN n ▸ (ht_mono n).monotoneOn
              (mem_Iic.mpr hm_le) (mem_Iic.mpr le_rfl) hm_le)⟩
          have htm1_mem : (t n (m - 1) : ℝ) ∈ Icc (0 : ℝ) T :=
            ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr (htN n ▸ (ht_mono n).monotoneOn
              (mem_Iic.mpr (by omega)) (mem_Iic.mpr le_rfl) (by omega))⟩
          have hdiff := hδ _ htm_mem _ htm1_mem hdist_t
          rw [Real.dist_eq, abs_lt] at hdiff
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hm_mem.2)]
          linarith
    have hlim_rhs : Tendsto (fun n ↦ P {ω | a ^ 2 ≤ A T ω} +
        ENNReal.ofReal (4 / a ^ 2) * ENNReal.ofReal (∫ ω, A (τ n ω) ω ∂P)) atTop
        (𝓝 (P {ω | a ^ 2 ≤ A T ω} +
          ENNReal.ofReal (4 / a ^ 2) * ENNReal.ofReal (∫ ω, min (A T ω) (a ^ 2) ∂P))) :=
      tendsto_const_nhds.add
        (ENNReal.Tendsto.const_mul ((ENNReal.continuous_ofReal.tendsto _).comp hAτ_tendsto)
          (Or.inr ENNReal.ofReal_ne_top))
    have hle_lim : P {ω | a < S ω} ≤ P {ω | a ^ 2 ≤ A T ω} +
        ENNReal.ofReal (4 / a ^ 2) * ENNReal.ofReal (∫ ω, min (A T ω) (a ^ 2) ∂P) :=
      ge_of_tendsto' hlim_rhs hstep
    have hmin_int : Integrable (fun ω ↦ min (A T ω) (a ^ 2)) P :=
      hAT_int.mono' (hAT_int.aestronglyMeasurable.inf aestronglyMeasurable_const)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (le_min (hA_nonneg T ω) (sq_nonneg a))]
          exact min_le_left _ _)
    rwa [ofReal_integral_eq_lintegral_ofReal hmin_int
      (Eventually.of_forall fun ω ↦ le_min (hA_nonneg T ω) (sq_nonneg a))] at hle_lim
  have hS_lint : ∫⁻ ω, ENNReal.ofReal (S ω) ∂P ≤
      ∫⁻ ω, ENNReal.ofReal (9 * Real.sqrt (A T ω)) ∂P := by
    rw [lintegral_eq_lintegral_meas_lt P (Eventually.of_forall hS_nonneg) hS_int.aemeasurable]
    have hstep1 : ∫⁻ a in Ioi (0 : ℝ), P {ω | a < S ω} ≤
        ∫⁻ a in Ioi (0 : ℝ), (P {ω | a ≤ Real.sqrt (A T ω)} +
          ENNReal.ofReal (4 / a ^ 2) * ∫⁻ ω, ENNReal.ofReal (min (A T ω) (a ^ 2)) ∂P) := by
      refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun a ha ↦ ?_)
      have hset : {ω | a ^ 2 ≤ A T ω} = {ω | a ≤ Real.sqrt (A T ω)} := by
        ext ω; simp only [mem_ofPred_eq]
        exact (Real.le_sqrt ha.le (hA_nonneg T ω)).symm
      simpa only [hset] using htail a ha
    refine hstep1.trans ?_
    have hm1 : Measurable fun a : ℝ ↦ P {ω | a ≤ Real.sqrt (A T ω)} :=
      Antitone.measurable fun a b hab ↦ measure_mono fun ω hω ↦ hab.trans hω
    rw [lintegral_add_left hm1]
    have hterm1 : ∫⁻ a in Ioi (0 : ℝ), P {ω | a ≤ Real.sqrt (A T ω)} =
        ∫⁻ ω, ENNReal.ofReal (Real.sqrt (A T ω)) ∂P :=
      (lintegral_eq_lintegral_meas_le P (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
        hsqrt_int.aemeasurable).symm
    have hterm2 : ∫⁻ a in Ioi (0 : ℝ),
        ENNReal.ofReal (4 / a ^ 2) * (∫⁻ ω, ENNReal.ofReal (min (A T ω) (a ^ 2)) ∂P) =
        ∫⁻ ω, ENNReal.ofReal (8 * Real.sqrt (A T ω)) ∂P := by
      have hpull (a : ℝ) (ha : a ∈ Ioi (0 : ℝ)) :
          ENNReal.ofReal (4 / a ^ 2) * (∫⁻ ω, ENNReal.ofReal (min (A T ω) (a ^ 2)) ∂P) =
            ∫⁻ ω, ENNReal.ofReal (4 * min (A T ω) (a ^ 2) / a ^ 2) ∂P := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun ω ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 / a ^ 2)]
        congr 1; ring
      rw [setLIntegral_congr_fun measurableSet_Ioi hpull]
      have hprod_meas : AEMeasurable
          (fun p : ℝ × Ω ↦ ENNReal.ofReal (4 * min (A T p.2) (p.1 ^ 2) / p.1 ^ 2))
          ((volume.restrict (Ioi (0 : ℝ))).prod P) := by
        have hA_meas : Measurable (A T) := ((hA_sm T le_rfl).mono (ℱ.le T)).measurable
        exact (ENNReal.continuous_ofReal.measurable.comp
          (((measurable_const.mul ((hA_meas.comp measurable_snd).min
            (measurable_fst.pow_const 2))).div (measurable_fst.pow_const 2)))).aemeasurable
      rw [lintegral_lintegral_swap hprod_meas]
      refine lintegral_congr fun ω ↦ lintegral_min_div_sq (hA_nonneg T ω)
    have hm_sqrt : Measurable (fun ω ↦ ENNReal.ofReal (Real.sqrt (A T ω))) :=
      ENNReal.continuous_ofReal.measurable.comp
        (Real.continuous_sqrt.measurable.comp ((hA_sm T le_rfl).mono (ℱ.le T)).measurable)
    rw [hterm1, hterm2, ← lintegral_add_left hm_sqrt]
    refine (lintegral_congr fun ω ↦ ?_).le
    rw [← ENNReal.ofReal_add (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))]
    congr 1; ring
  have hL := ofReal_integral_eq_lintegral_ofReal hS_int (Eventually.of_forall hS_nonneg)
  have hR := ofReal_integral_eq_lintegral_ofReal (hsqrt_int.const_mul 9)
    (Eventually.of_forall fun ω ↦ mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  rw [← hL, ← hR] at hS_lint
  rw [integral_const_mul] at hS_lint
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num)
    (integral_nonneg fun _ ↦ Real.sqrt_nonneg _))).mp hS_lint

end StoppedAndBdg

end ProbabilityTheory

module

public import PaperLib.Probability.PointProcess.ArrivalTimeChange
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization

/-!
# Planar Epigraph Time-Change and Symmetric Radial Exploration

Cumulative-area time-change for planar Poisson random measures on one-sided epigraph strips,
area-preserving two-sided symmetric radial exploration mapping Lebesgue measure on a punctured
planar strip to `nnvolume.prod (uniformMeasure 0 1)`, and the marked exponential renewal
realization of `nnvolume.prod Q` yielding the `(expMeasure 1).prod Q` law and post-first-occurrence
independence of the first arrival and its boundary mark.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace TauCeti.Probability

/-! ### Planar epigraph strips and cumulative-area time-change -/

/-- The one-sided planar strip strictly to the right of `x₀`, above `u`, and at or below `M`. -/
def stripRegion (x₀ : ℝ) (u : ℝ → ℝ) (M : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | x₀ < p.1 ∧ u p.1 < p.2 ∧ p.2 ≤ M}

/-- Defining equation for `TauCeti.Probability.stripRegion`. -/
theorem stripRegion_def (x₀ : ℝ) (u : ℝ → ℝ) (M : ℝ) :
    stripRegion x₀ u M = {p : ℝ × ℝ | x₀ < p.1 ∧ u p.1 < p.2 ∧ p.2 ≤ M} := (rfl)

@[simp, grind =] theorem mem_stripRegion_iff {x₀ M : ℝ} {u : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ stripRegion x₀ u M ↔ x₀ < p.1 ∧ u p.1 < p.2 ∧ p.2 ≤ M := (Iff.rfl)

/-- Product measurability of `stripRegion x₀ u M` for measurable `u`. -/
theorem measurableSet_stripRegion {x₀ M : ℝ} {u : ℝ → ℝ} (hu : Measurable u) :
    MeasurableSet (stripRegion x₀ u M) :=
  (measurableSet_lt measurable_const measurable_fst).inter <|
    (measurableSet_lt (hu.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)

/-- Planar Lebesgue measure of `stripRegion x₀ u M ∩ (Ioc a b ×ˢ univ)`. -/
theorem volume_prod_stripRegion_inter_Ioc {x₀ a b M : ℝ} {u : ℝ → ℝ}
    (hu : Measurable u) (hx₀ : x₀ ≤ a) (hab : a ≤ b) (hle : ∀ x ∈ Ioc a b, u x ≤ M)
    (hint : IntervalIntegrable (fun x ↦ M - u x) volume a b) :
    ((volume : Measure ℝ).prod volume) (stripRegion x₀ u M ∩ (Ioc a b ×ˢ univ)) =
      ENNReal.ofReal (∫ x in a..b, (M - u x)) := by
  rw [Measure.prod_apply ((measurableSet_stripRegion hu).inter
    (measurableSet_Ioc.prod MeasurableSet.univ)),
    show (fun x ↦ volume (Prod.mk x ⁻¹' (stripRegion x₀ u M ∩ (Ioc a b ×ˢ univ)))) =
      (Ioc a b).indicator fun x ↦ ENNReal.ofReal (M - u x) from funext fun x ↦ by
      by_cases hx : x ∈ Ioc a b
      · rw [show Prod.mk x ⁻¹' (stripRegion x₀ u M ∩ (Ioc a b ×ˢ univ)) = Ioc (u x) M by
          ext t; simp [hx, hx₀.trans_lt hx.1], Real.volume_Ioc, indicator_of_mem hx]
      · rw [show Prod.mk x ⁻¹' (stripRegion x₀ u M ∩ (Ioc a b ×ˢ univ)) = ∅ by ext t; simp [hx],
          measure_empty, indicator_of_notMem hx],
    lintegral_indicator measurableSet_Ioc, ← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hint)
      ((ae_restrict_iff' measurableSet_Ioc).mpr <| Eventually.of_forall fun x hx ↦
        sub_nonneg.mpr (hle x hx)), ← intervalIntegral.integral_of_le hab]

/-- Cumulative planar strip area to the right of `x₀` under height `M` and above `u`. -/
def stripCumArea (x₀ : ℝ) (u : ℝ → ℝ) (M : ℝ) (x : ℝ) : ℝ≥0 :=
  (∫ z in x₀..x, (M - u z)).toNNReal

/-- Defining equation for `TauCeti.Probability.stripCumArea`. -/
theorem stripCumArea_def (x₀ : ℝ) (u : ℝ → ℝ) (M : ℝ) (x : ℝ) :
    stripCumArea x₀ u M x = (∫ z in x₀..x, (M - u z)).toNNReal := (rfl)

@[simp, grind =] theorem stripCumArea_self (x₀ : ℝ) (u : ℝ → ℝ) (M : ℝ) :
    stripCumArea x₀ u M x₀ = 0 := by simp [stripCumArea_def]

private lemma intervalIntegral_pos_of_pos_on_Ioc {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hpos : ∀ x ∈ Ioc a b, 0 < f x) (hint : IntervalIntegrable f volume a b) :
    0 < ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le hab.le, setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioc).mpr <| Eventually.of_forall fun x hx ↦ (hpos x hx).le)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp hint)]
  exact (Real.volume_Ioc (a := a) (b := b) ▸ ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).trans_le
    (measure_mono fun x hx ↦ ⟨ne_of_gt (hpos x hx), hx⟩)

private lemma continuousOn_stripIntegral {x₀ M : ℝ} {u : ℝ → ℝ}
    (hint : ∀ b, x₀ ≤ b → IntervalIntegrable (fun x ↦ M - u x) volume x₀ b) :
    ContinuousOn (fun x ↦ ∫ z in x₀..x, (M - u z)) (Ici x₀) := fun c hc ↦ by
  have hle : x₀ ≤ c + 1 := by linarith [mem_Ici.mp hc]
  have h1 : ContinuousOn (fun x ↦ ∫ z in x₀..x, (M - u z)) (Icc x₀ (c + 1)) := by
    simpa [uIcc_of_le hle] using
      intervalIntegral.continuousOn_primitive_interval' (hint (c + 1) hle) left_mem_uIcc
  exact (h1 c ⟨hc, by linarith⟩).mono_of_mem_nhdsWithin <|
    mem_nhdsWithin.mpr ⟨Iio (c + 1), isOpen_Iio, lt_add_one c, fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1.le⟩⟩

private lemma continuous_stripCumArea_max {x₀ M : ℝ} {u : ℝ → ℝ}
    (hint : ∀ b, x₀ ≤ b → IntervalIntegrable (fun x ↦ M - u x) volume x₀ b) :
    Continuous fun p : ℝ × ℝ ↦ stripCumArea x₀ u M (max x₀ p.1) :=
  continuous_real_toNNReal.comp <| (continuousOn_stripIntegral hint).comp_continuous
    (continuous_const.max continuous_fst) (fun _ ↦ le_max_left _ _)

private lemma map_restrict_stripCumArea_eq_max {x₀ M : ℝ} {u : ℝ → ℝ} (hu : Measurable u)
    (μ : Measure (ℝ × ℝ)) :
    (μ.restrict (stripRegion x₀ u M)).map (fun p : ℝ × ℝ ↦ stripCumArea x₀ u M p.1) =
      (μ.restrict (stripRegion x₀ u M)).map (fun p : ℝ × ℝ ↦ stripCumArea x₀ u M (max x₀ p.1)) :=
  Measure.map_congr <| (ae_restrict_iff' (measurableSet_stripRegion hu)).mpr <|
    Eventually.of_forall fun _ hp ↦ congrArg (stripCumArea x₀ u M) (max_eq_right hp.1.le).symm

/-- Pushing planar Lebesgue measure restricted to `stripRegion x₀ u M` forward along
`stripCumArea x₀ u M ∘ Prod.fst` yields `nnvolume`. -/
theorem map_stripCumArea_volume_prod {x₀ M : ℝ} {u : ℝ → ℝ}
    (hu : Measurable u) (hult : ∀ x, x₀ < x → u x < M)
    (hint : ∀ b, x₀ ≤ b → IntervalIntegrable (fun x ↦ M - u x) volume x₀ b)
    (htop : Tendsto (fun x ↦ ∫ z in x₀..x, (M - u z)) atTop atTop) :
    (((volume : Measure ℝ).prod volume).restrict (stripRegion x₀ u M)).map
        (fun p : ℝ × ℝ ↦ stripCumArea x₀ u M p.1) = nnvolume := by
  have hF_mono : StrictMonoOn (fun x ↦ ∫ z in x₀..x, (M - u z)) (Ici x₀) := fun a ha b hb hab ↦ by
    have hi := (hint a ha).symm.trans (hint b hb)
    linarith [intervalIntegral_pos_of_pos_on_Ioc hab
      (fun z hz ↦ sub_pos.mpr (hult z (ha.trans_lt hz.1))) hi,
      intervalIntegral.integral_add_adjacent_intervals (hint a ha) hi]
  have hφ := (continuous_stripCumArea_max hint).measurable
  rw [map_restrict_stripCumArea_eq_max hu]
  have h_eval (s : ℝ≥0) : (((volume : Measure ℝ).prod volume).restrict (stripRegion x₀ u M)).map
      (fun p : ℝ × ℝ ↦ stripCumArea x₀ u M (max x₀ p.1)) (Iic s) = (s : ℝ≥0∞) := by
    obtain ⟨c, hc⟩ := ((htop.eventually_ge_atTop (s : ℝ)).and (eventually_ge_atTop x₀)).exists
    obtain ⟨b, hb, hFb⟩ := intermediate_value_Icc hc.2
      ((continuousOn_stripIntegral hint).mono Icc_subset_Ici_self)
      ⟨by simp [intervalIntegral.integral_same], hc.1⟩
    rw [Measure.map_apply hφ measurableSet_Iic, Measure.restrict_apply (hφ measurableSet_Iic),
      show (fun p : ℝ × ℝ ↦ stripCumArea x₀ u M (max x₀ p.1)) ⁻¹' Iic s ∩ stripRegion x₀ u M =
          stripRegion x₀ u M ∩ (Ioc x₀ b ×ˢ univ) by
        ext ⟨x, t⟩; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_stripRegion_iff,
          mem_prod, mem_Ioc, mem_univ, and_true]
        have hiff (hx₀ : x₀ < x) : stripCumArea x₀ u M (max x₀ x) ≤ s ↔ x ≤ b := by
          rw [max_eq_right hx₀.le, stripCumArea_def, Real.toNNReal_le_iff_le_coe, ← hFb]
          exact hF_mono.le_iff_le hx₀.le hb.1
        exact ⟨fun ⟨hle, hx₀, h1, h2⟩ ↦ ⟨⟨hx₀, h1, h2⟩, hx₀, (hiff hx₀).mp hle⟩,
          fun ⟨⟨hx₀, h1, h2⟩, _, hxb⟩ ↦ ⟨(hiff hx₀).mpr hxb, hx₀, h1, h2⟩⟩,
      volume_prod_stripRegion_inter_Ioc hu le_rfl hb.1 (fun x hx ↦ (hult x hx.1).le) (hint b hb.1),
      show (∫ x in x₀..b, (M - u x)) = (s : ℝ) from hFb, ENNReal.ofReal_coe_nnreal]
  exact Measure.ext_of_Iic' _ nnvolume (fun s ↦ by rw [h_eval s]; exact ENNReal.coe_ne_top)
    (fun s ↦ by rw [h_eval s, nnvolume_Iic])

/-- **Planar strip cumulative-area time-change.** Pushing the restriction of a planar Poisson
random measure to `stripRegion x₀ u M` forward along `stripCumArea x₀ u M ∘ Prod.fst` produces a
unit-rate Poisson random measure on `ℝ≥0`. -/
theorem IsPoissonRandomMeasure.map_stripCumArea_eq_nnvolume
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure (ℝ × ℝ)} {Λ : Measure (ℝ × ℝ)}
    (hN : IsPoissonRandomMeasure P N Λ) {x₀ M : ℝ} {u : ℝ → ℝ}
    (hΛ : Λ.restrict (stripRegion x₀ u M) =
      ((volume : Measure ℝ).prod volume).restrict (stripRegion x₀ u M))
    (hu : Measurable u) (hult : ∀ x, x₀ < x → u x < M)
    (hint : ∀ b, x₀ ≤ b → IntervalIntegrable (fun x ↦ M - u x) volume x₀ b)
    (htop : Tendsto (fun x ↦ ∫ z in x₀..x, (M - u z)) atTop atTop) :
    IsPoissonRandomMeasure P (fun ω ↦ ((N ω).restrict (stripRegion x₀ u M)).map
      (fun p : ℝ × ℝ ↦ stripCumArea x₀ u M p.1)) nnvolume := by
  simp_rw [map_restrict_stripCumArea_eq_max hu]
  exact (hΛ ▸ hN.restrict (measurableSet_stripRegion hu)).map_eq_nnvolume
    (continuous_stripCumArea_max hint).measurable
    ((map_restrict_stripCumArea_eq_max hu _).symm.trans
      (map_stripCumArea_volume_prod hu hult hint htop))

/-- **Inter-arrival area increments along a planar strip.** The cumulative-area inter-arrival
increments are i.i.d. `expMeasure 1` random variables and are jointly independent of the
restriction of `N` to any measurable set `R₂` disjoint from `stripRegion x₀ u M`. -/
theorem IsPoissonRandomMeasure.stripCumArea_interarrival_iid
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure (ℝ × ℝ)} {Λ : Measure (ℝ × ℝ)}
    (hN : IsPoissonRandomMeasure P N Λ) {x₀ M : ℝ} {u : ℝ → ℝ}
    (hΛ : Λ.restrict (stripRegion x₀ u M) =
      ((volume : Measure ℝ).prod volume).restrict (stripRegion x₀ u M))
    (hu : Measurable u) (hult : ∀ x, x₀ < x → u x < M)
    (hint : ∀ b, x₀ ≤ b → IntervalIntegrable (fun x ↦ M - u x) volume x₀ b)
    (htop : Tendsto (fun x ↦ ∫ z in x₀..x, (M - u z)) atTop atTop)
    {R₂ : Set (ℝ × ℝ)} (hR₂ : MeasurableSet R₂) (hdisj : Disjoint (stripRegion x₀ u M) R₂) :
    let Δ : ℕ → Ω → ℝ≥0 := fun n ω ↦
      (((N ω).restrict (stripRegion x₀ u M)).map
        (fun p : ℝ × ℝ ↦ stripCumArea x₀ u M p.1)).interarrivalTime n
    ProbabilityTheory.iIndepFun Δ P ∧ (∀ n, HasLaw (fun ω ↦ (Δ n ω : ℝ)) (expMeasure 1) P) ∧
      IndepFun (fun ω n ↦ Δ n ω) (fun ω ↦ (N ω).restrict R₂) P := by
  have hP1 : IsPoissonRandomMeasure P (fun ω ↦ ((N ω).restrict (stripRegion x₀ u M)).map
      (fun p : ℝ × ℝ ↦ stripCumArea x₀ u M p.1)) (ENNReal.ofReal 1 • nnvolume) := by
    simpa only [ENNReal.ofReal_one, one_smul] using
      hN.map_stripCumArea_eq_nnvolume hΛ hu hult hint htop
  refine ⟨hP1.iIndepFun_interarrivalTime zero_lt_one,
    fun n ↦ hP1.hasLaw_coe_interarrivalTime zero_lt_one n,
    ((hN.indepFun_restrict (measurableSet_stripRegion hu) hR₂ hdisj).comp
      (Measure.measurable_interarrivalTime_pi.comp
        (Measure.measurable_map _ (continuous_stripCumArea_max hint).measurable))
      measurable_id).congr (Eventually.of_forall fun ω ↦ by
        change (((N ω).restrict (stripRegion x₀ u M)).map
          (fun p ↦ stripCumArea x₀ u M (max x₀ p.1))).interarrivalTime = _
        rw [← map_restrict_stripCumArea_eq_max hu]) EventuallyEq.rfl⟩

/-! ### Two-sided symmetric radial exploration -/

/-- The punctured two-sided planar strip around `x₀`, strictly above `u` and at or below `M`. -/
def symStripRegion (x₀ : ℝ) (u : ℝ → ℝ) (M : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ≠ x₀ ∧ u p.1 < p.2 ∧ p.2 ≤ M}

/-- Defining equation for `TauCeti.Probability.symStripRegion`. -/
theorem symStripRegion_def (x₀ : ℝ) (u : ℝ → ℝ) (M : ℝ) :
    symStripRegion x₀ u M = {p : ℝ × ℝ | p.1 ≠ x₀ ∧ u p.1 < p.2 ∧ p.2 ≤ M} := (rfl)

@[simp, grind =] theorem mem_symStripRegion_iff {x₀ M : ℝ} {u : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ symStripRegion x₀ u M ↔ p.1 ≠ x₀ ∧ u p.1 < p.2 ∧ p.2 ≤ M := (Iff.rfl)

/-- Product measurability of `symStripRegion x₀ u M` for measurable `u`. -/
theorem measurableSet_symStripRegion {x₀ M : ℝ} {u : ℝ → ℝ} (hu : Measurable u) :
    MeasurableSet (symStripRegion x₀ u M) :=
  (measurableSet_eq_fun measurable_fst measurable_const).compl.inter <|
    (measurableSet_lt (hu.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)

/-- Symmetric cumulative area inside `[x₀ - z, x₀ + z]` under height `M` and above `u`. -/
def symStripArea (x₀ : ℝ) (u : ℝ → ℝ) (M : ℝ) (z : ℝ) : ℝ≥0 :=
  (∫ x in (x₀ - z)..(x₀ + z), (M - u x)).toNNReal

/-- Defining equation for `TauCeti.Probability.symStripArea`. -/
theorem symStripArea_def (x₀ : ℝ) (u : ℝ → ℝ) (M : ℝ) (z : ℝ) :
    symStripArea x₀ u M z = (∫ x in (x₀ - z)..(x₀ + z), (M - u x)).toNNReal := (rfl)

@[simp, grind =] theorem symStripArea_zero (x₀ : ℝ) (u : ℝ → ℝ) (M : ℝ) :
    symStripArea x₀ u M 0 = 0 := by simp [symStripArea_def]

/-- Symmetric radial-area and normalized vertical-boundary coordinate map on `ℝ × ℝ`. -/
def symExploreMap (x₀ : ℝ) (u : ℝ → ℝ) (M : ℝ) (p : ℝ × ℝ) : ℝ≥0 × ℝ :=
  let z := |p.1 - x₀|; let a := M - u (x₀ - z); let b := M - u (x₀ + z)
  (symStripArea x₀ u M z,
    if p.1 < x₀ then (p.2 - u (x₀ - z)) / (a + b) else (a + (M - p.2)) / (a + b))

/-- Defining equation for `TauCeti.Probability.symExploreMap`. -/
theorem symExploreMap_def (x₀ : ℝ) (u : ℝ → ℝ) (M : ℝ) (p : ℝ × ℝ) :
    symExploreMap x₀ u M p = (symStripArea x₀ u M |p.1 - x₀|,
      if p.1 < x₀ then
        (p.2 - u (x₀ - |p.1 - x₀|)) / ((M - u (x₀ - |p.1 - x₀|)) + (M - u (x₀ + |p.1 - x₀|)))
      else
        ((M - u (x₀ - |p.1 - x₀|)) + (M - p.2)) /
          ((M - u (x₀ - |p.1 - x₀|)) + (M - u (x₀ + |p.1 - x₀|)))) := (rfl)

@[simp, grind =] theorem symExploreMap_fst (x₀ : ℝ) (u : ℝ → ℝ) (M : ℝ) (p : ℝ × ℝ) :
    (symExploreMap x₀ u M p).1 = symStripArea x₀ u M |p.1 - x₀| := (rfl)

@[simp, grind =] theorem symExploreMap_snd (x₀ : ℝ) (u : ℝ → ℝ) (M : ℝ) (p : ℝ × ℝ) :
    (symExploreMap x₀ u M p).2 =
      if p.1 < x₀ then
        (p.2 - u (x₀ - |p.1 - x₀|)) / ((M - u (x₀ - |p.1 - x₀|)) + (M - u (x₀ + |p.1 - x₀|)))
      else
        ((M - u (x₀ - |p.1 - x₀|)) + (M - p.2)) /
          ((M - u (x₀ - |p.1 - x₀|)) + (M - u (x₀ + |p.1 - x₀|))) := (rfl)

private lemma continuous_symStripIntegral {x₀ M : ℝ} {u : ℝ → ℝ}
    (hint : ∀ a b, IntervalIntegrable (fun x ↦ M - u x) volume a b) :
    Continuous fun z : ℝ ↦ ∫ x in (x₀ - z)..(x₀ + z), (M - u x) := by
  have hF (z : ℝ) : ∫ x in (x₀ - z)..(x₀ + z), (M - u x) =
      (∫ x in x₀..(x₀ + z), (M - u x)) - (∫ x in x₀..(x₀ - z), (M - u x)) := by
    linarith [intervalIntegral.integral_add_adjacent_intervals (hint x₀ (x₀ - z))
      (hint (x₀ - z) (x₀ + z))]
  simp_rw [hF]; have hp := intervalIntegral.continuous_primitive hint x₀
  exact (hp.comp (continuous_const.add continuous_id)).sub
    (hp.comp (continuous_const.sub continuous_id))

/-- Measurability of `symExploreMap x₀ u M` for measurable `u` with locally integrable `M - u`. -/
theorem measurable_symExploreMap {x₀ M : ℝ} {u : ℝ → ℝ}
    (hu : Measurable u) (hint : ∀ a b, IntervalIntegrable (fun x ↦ M - u x) volume a b) :
    Measurable (symExploreMap x₀ u M) := by
  have hz : Measurable fun p : ℝ × ℝ ↦ |p.1 - x₀| := by fun_prop
  have hmL : Measurable fun p : ℝ × ℝ ↦ u (x₀ - |p.1 - x₀|) := hu.comp (measurable_const.sub hz)
  have hmR : Measurable fun p : ℝ × ℝ ↦ u (x₀ + |p.1 - x₀|) := hu.comp (measurable_const.add hz)
  exact ((continuous_symStripIntegral hint).measurable.real_toNNReal.comp hz).prodMk
    (Measurable.ite (measurableSet_lt measurable_fst measurable_const)
      ((measurable_snd.sub hmL).div ((measurable_const.sub hmL).add (measurable_const.sub hmR)))
      (((measurable_const.sub hmL).add (measurable_const.sub measurable_snd)).div
        ((measurable_const.sub hmL).add (measurable_const.sub hmR))))

private lemma ofReal_min_add_ofReal_min_eq {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    ENNReal.ofReal (min a (θ * (a + b))) + ENNReal.ofReal (min b (θ * (a + b) - a)) =
      ENNReal.ofReal (a + b) * uniformMeasure 0 1 (Iic θ) := by
  have hu : uniformMeasure 0 1 (Iic θ) = ENNReal.ofReal (max 0 (min 1 θ)) := by
    rw [uniformMeasure_apply, show Iic θ ∩ Ioc (0 : ℝ) 1 = Ioc 0 (min 1 θ) by
        ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff]; tauto,
      Real.volume_Ioc, sub_zero, sub_zero, ENNReal.ofReal_one, inv_one, one_mul]
    rcases le_total 0 (min 1 θ) with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
  rw [hu, ← ENNReal.ofReal_mul hab.le]
  rcases le_total θ 0 with h0 | h0
  · rw [ENNReal.ofReal_of_nonpos ((min_le_right _ _).trans (by nlinarith)),
      ENNReal.ofReal_of_nonpos ((min_le_right _ _).trans (by nlinarith)), zero_add,
      min_eq_right (h0.trans zero_le_one), max_eq_left h0, mul_zero, ENNReal.ofReal_zero]
  · rcases le_total (θ * (a + b)) a with ha' | ha'
    · rw [min_eq_right ha', ENNReal.ofReal_of_nonpos ((min_le_right _ _).trans (by linarith)),
        add_zero, min_eq_right (by nlinarith : θ ≤ 1), max_eq_right h0]; ring_nf
    · rcases le_total θ 1 with h1 | h1
      · rw [min_eq_left ha', min_eq_right (by nlinarith : θ * (a + b) - a ≤ b),
          ← ENNReal.ofReal_add ha (by linarith), min_eq_right h1, max_eq_right h0]; ring_nf
      · rw [min_eq_left ha', min_eq_left (by nlinarith : b ≤ θ * (a + b) - a),
          ← ENNReal.ofReal_add ha hb, min_eq_left h1, max_eq_right zero_le_one, mul_one]

private lemma lintegral_Ico_sub_left (x₀ R : ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ico (x₀ - R) x₀, g (x₀ - x) = ∫⁻ z in Ioc 0 R, g z := by
  rw [← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ioc,
    ← (Measure.measurePreserving_sub_left volume x₀).lintegral_comp_emb
      (measurableEmbedding_subLeft x₀)]
  refine lintegral_congr fun z ↦ ?_
  have h : x₀ - z ∈ Ico (x₀ - R) x₀ ↔ z ∈ Ioc 0 R :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  by_cases hz : z ∈ Ioc 0 R <;> simp [hz, h]

private lemma lintegral_Ioc_add_left (x₀ R : ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioc x₀ (x₀ + R), g (x - x₀) = ∫⁻ z in Ioc 0 R, g z := by
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
    ← (measurePreserving_add_left volume x₀).lintegral_comp_emb (measurableEmbedding_addLeft x₀)]
  refine lintegral_congr fun z ↦ ?_
  have h : x₀ + z ∈ Ioc x₀ (x₀ + R) ↔ z ∈ Ioc 0 R :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  by_cases hz : z ∈ Ioc 0 R <;> simp [hz, h]

private lemma volume_prod_symExplore_Iic {x₀ M : ℝ} {u : ℝ → ℝ}
    (hu : Measurable u) (hle : ∀ x, u x ≤ M)
    (hpos : ∀ z > 0, 0 < (M - u (x₀ - z)) + (M - u (x₀ + z)))
    (hint : ∀ a b, IntervalIntegrable (fun x ↦ M - u x) volume a b)
    (htop : Tendsto (fun z ↦ ∫ x in (x₀ - z)..(x₀ + z), (M - u x)) atTop atTop)
    (s : ℝ≥0) (θ : ℝ) :
    (((volume : Measure ℝ).prod volume).restrict (symStripRegion x₀ u M)).map
        (symExploreMap x₀ u M) (Iic s ×ˢ Iic θ) =
      (nnvolume.prod (uniformMeasure 0 1)) (Iic s ×ˢ Iic θ) := by
  have hnn : 0 ≤ᵐ[volume] fun x ↦ M - u x := Eventually.of_forall fun x ↦ sub_nonneg.mpr (hle x)
  have hF_mono : StrictMonoOn (fun z ↦ ∫ x in (x₀ - z)..(x₀ + z), (M - u x)) (Ici 0) :=
    fun z₁ hz₁ z₂ _ hlt ↦ by
      have hz₁0 : 0 ≤ z₁ := mem_Ici.mp hz₁
      have hL : ∫ x in (x₀ - z₂)..(x₀ - z₁), (M - u x) =
          ∫ z in z₁..z₂, (M - u (x₀ - z)) := by
        simpa [sub_eq_add_neg] using
          (intervalIntegral.integral_comp_sub_left (fun x ↦ M - u x) x₀ (a := z₁) (b := z₂)).symm
      have hR : ∫ x in (x₀ + z₁)..(x₀ + z₂), (M - u x) =
          ∫ z in z₁..z₂, (M - u (x₀ + z)) := by
        simpa using
          (intervalIntegral.integral_comp_add_left (fun x ↦ M - u x) x₀ (a := z₁) (b := z₂)).symm
      have hiL : IntervalIntegrable (fun z ↦ M - u (x₀ - z)) volume z₁ z₂ := by
        simpa [sub_sub_cancel] using ((hint (x₀ - z₂) (x₀ - z₁)).comp_sub_left x₀).symm
      have hiR : IntervalIntegrable (fun z ↦ M - u (x₀ + z)) volume z₁ z₂ := by
        simpa [add_sub_cancel_left] using (hint (x₀ + z₁) (x₀ + z₂)).comp_add_left x₀
      have hsum_pos : 0 < ∫ z in z₁..z₂, ((M - u (x₀ - z)) + (M - u (x₀ + z))) :=
        intervalIntegral_pos_of_pos_on_Ioc hlt (fun z hz ↦ hpos z (hz₁0.trans_lt hz.1))
          (hiL.add hiR)
      rw [intervalIntegral.integral_add hiL hiR] at hsum_pos
      linarith [intervalIntegral.integral_add_adjacent_intervals (hint (x₀ - z₂) (x₀ - z₁))
          (hint (x₀ - z₁) (x₀ + z₂)),
        intervalIntegral.integral_add_adjacent_intervals (hint (x₀ - z₁) (x₀ + z₁))
          (hint (x₀ + z₁) (x₀ + z₂))]
  have hm := measurable_symExploreMap (x₀ := x₀) hu hint
  obtain ⟨c, hc⟩ := ((htop.eventually_ge_atTop (s : ℝ)).and (eventually_ge_atTop (0 : ℝ))).exists
  obtain ⟨R, hR, hFR⟩ := intermediate_value_Icc hc.2 (continuous_symStripIntegral hint).continuousOn
    ⟨by simp [intervalIntegral.integral_same], hc.1⟩
  rw [Measure.map_apply hm (measurableSet_Iic.prod measurableSet_Iic),
    Measure.restrict_apply (hm (measurableSet_Iic.prod measurableSet_Iic)),
    Measure.prod_prod, nnvolume_Iic]
  let E := symExploreMap x₀ u M ⁻¹' (Iic s ×ˢ Iic θ) ∩ symStripRegion x₀ u M
  let EL := E ∩ {p : ℝ × ℝ | p.1 < x₀}; let ER := E ∩ {p : ℝ × ℝ | x₀ < p.1}
  have hEm : MeasurableSet E :=
    (hm (measurableSet_Iic.prod measurableSet_Iic)).inter (measurableSet_symStripRegion hu)
  have hELm : MeasurableSet EL := hEm.inter (measurableSet_lt measurable_fst measurable_const)
  have hERm : MeasurableSet ER := hEm.inter (measurableSet_lt measurable_const measurable_fst)
  rw [show symExploreMap x₀ u M ⁻¹' (Iic s ×ˢ Iic θ) ∩ symStripRegion x₀ u M = EL ∪ ER by
        ext p; simp only [EL, ER, E, mem_union, mem_inter_iff, mem_ofPred_eq,
          mem_symStripRegion_iff]
        exact ⟨fun ⟨h1, hne, h2, h3⟩ ↦ (lt_or_gt_of_ne hne).imp (fun h ↦ ⟨⟨h1, hne, h2, h3⟩, h⟩)
          (fun h ↦ ⟨⟨h1, hne, h2, h3⟩, h⟩), fun h ↦ h.elim And.left And.left⟩,
    measure_union (disjoint_left.mpr fun p (h1 : p ∈ EL) (h2 : p ∈ ER) ↦
      not_lt_of_gt (mem_ofPred_eq.mp h1.2) (mem_ofPred_eq.mp h2.2)) hERm]
  let a (z : ℝ) : ℝ := M - u (x₀ - z); let b (z : ℝ) : ℝ := M - u (x₀ + z)
  have hA {z : ℝ} (hz : 0 ≤ z) : symStripArea x₀ u M z ≤ s ↔ z ≤ R := by
    rw [symStripArea_def, Real.toNNReal_le_iff_le_coe, ← hFR]; exact hF_mono.le_iff_le hz hR.1
  have hEL : ((volume : Measure ℝ).prod volume) EL =
      ∫⁻ z in Ioc 0 R, ENNReal.ofReal (min (a z) (θ * (a z + b z))) := by
    rw [Measure.prod_apply hELm, show (fun x ↦ volume (Prod.mk x ⁻¹' EL)) =
        (Ico (x₀ - R) x₀).indicator fun x ↦
          ENNReal.ofReal (min (a (x₀ - x)) (θ * (a (x₀ - x) + b (x₀ - x)))) from funext fun x ↦ by
      by_cases hx : x ∈ Ico (x₀ - R) x₀
      · have habs : |x - x₀| = x₀ - x := by rw [abs_of_neg (by linarith [hx.2])]; ring
        have hc : 0 < M - u x + (M - u (x₀ + (x₀ - x))) := by
          simpa [sub_sub_cancel] using hpos (x₀ - x) (by linarith [hx.2])
        rw [show Prod.mk x ⁻¹' EL = Ioc (u x) (min M (u x + θ * (a (x₀ - x) + b (x₀ - x)))) by
              ext t; simp only [EL, E, a, b, mem_preimage, mem_inter_iff, mem_prod, mem_Iic,
                mem_symStripRegion_iff, mem_ofPred_eq, symExploreMap_fst, symExploreMap_snd,
                mem_Ioc, le_min_iff, habs, hx.2, ↓reduceIte, sub_sub_cancel, div_le_iff₀ hc]
              have hA' := (hA (z := x₀ - x) (by linarith [hx.2])).mpr (by linarith [hx.1])
              exact ⟨fun ⟨⟨⟨_, hdiv⟩, _, h1, h2⟩, _⟩ ↦ ⟨h1, h2, by linarith⟩,
                fun ⟨h1, h2, h3⟩ ↦ ⟨⟨⟨hA', by linarith⟩, ne_of_lt hx.2, h1, h2⟩, trivial⟩⟩,
            Real.volume_Ioc, indicator_of_mem hx, ← min_sub_sub_right, add_sub_cancel_left]
        simp [a]
      · rw [show Prod.mk x ⁻¹' EL = ∅ by
              ext t; simp only [EL, E, mem_preimage, mem_inter_iff, mem_prod, mem_Iic,
                mem_symStripRegion_iff, mem_ofPred_eq, symExploreMap_fst, mem_empty_iff_false,
                iff_false, not_and]
              rintro ⟨⟨hA', _⟩, _⟩ hxlt
              rw [show |x - x₀| = x₀ - x by rw [abs_of_neg (by linarith)]; ring] at hA'
              exact hx ⟨by linarith [(hA (by linarith)).mp hA'], hxlt⟩,
            measure_empty, indicator_of_notMem hx],
      lintegral_indicator measurableSet_Ico]
    exact lintegral_Ico_sub_left x₀ R fun z ↦ ENNReal.ofReal (min (a z) (θ * (a z + b z)))
  have hER : ((volume : Measure ℝ).prod volume) ER =
      ∫⁻ z in Ioc 0 R, ENNReal.ofReal (min (b z) (θ * (a z + b z) - a z)) := by
    rw [Measure.prod_apply hERm, show (fun x ↦ volume (Prod.mk x ⁻¹' ER)) =
        (Ioc x₀ (x₀ + R)).indicator fun x ↦ ENNReal.ofReal (min (b (x - x₀))
          (θ * (a (x - x₀) + b (x - x₀)) - a (x - x₀))) from funext fun x ↦ by
      by_cases hx : x ∈ Ioc x₀ (x₀ + R)
      · have habs : |x - x₀| = x - x₀ := abs_of_pos (sub_pos.mpr hx.1)
        have hc : 0 < M - u (x₀ - (x - x₀)) + (M - u x) := by
          simpa [add_sub_cancel] using hpos (x - x₀) (sub_pos.mpr hx.1)
        let ℓ := max (u x) (M + a (x - x₀) - θ * (a (x - x₀) + b (x - x₀)))
        have hℓ_eq : M - ℓ = min (b (x - x₀)) (θ * (a (x - x₀) + b (x - x₀)) - a (x - x₀)) := by
          dsimp only [ℓ, b]; rw [add_sub_cancel]
          rcases le_total (u x) (M + a (x - x₀) - θ * (a (x - x₀) + (M - u x))) with h | h
          · rw [max_eq_right h, min_eq_right (by linarith)]; ring
          · rw [max_eq_left h, min_eq_left (by linarith)]
        rw [le_antisymm ((measure_mono (show Prod.mk x ⁻¹' ER ⊆ Icc ℓ M from fun t ht ↦ by
              simp only [ER, E, mem_preimage, mem_inter_iff, mem_prod, mem_Iic,
                mem_symStripRegion_iff, mem_ofPred_eq, symExploreMap_fst, symExploreMap_snd, habs,
                not_lt_of_gt hx.1, ↓reduceIte, add_sub_cancel, div_le_iff₀ hc] at ht
              have hdiv : M - u (x₀ - (x - x₀)) + (M - t) ≤ θ * (a (x - x₀) + b (x - x₀)) := by
                simpa [a, b] using ht.1.1.2
              exact ⟨max_le ht.1.2.2.1.le (by dsimp only [a]; linarith), ht.1.2.2.2⟩)).trans_eq
              Real.volume_Icc)
            (Real.volume_Ioc.symm.trans_le (measure_mono (show Ioc ℓ M ⊆ Prod.mk x ⁻¹' ER from
              fun t ⟨hℓt, htM⟩ ↦ by
                simp only [ER, E, mem_preimage, mem_inter_iff, mem_prod, mem_Iic,
                  mem_symStripRegion_iff, mem_ofPred_eq, symExploreMap_fst, symExploreMap_snd, habs,
                  not_lt_of_gt hx.1, ↓reduceIte, add_sub_cancel, div_le_iff₀ hc]
                have ht' : M + a (x - x₀) - θ * (a (x - x₀) + b (x - x₀)) ≤ t :=
                  (le_max_right _ _).trans hℓt.le
                exact ⟨⟨⟨(hA (by linarith [hx.1])).mpr (by linarith [hx.2]),
                  by dsimp only [a, b] at ht'; rw [add_sub_cancel] at ht'; linarith⟩,
                  ne_of_gt hx.1, (le_max_left _ _).trans_lt hℓt, htM⟩, hx.1⟩))),
          indicator_of_mem hx, hℓ_eq]
      · rw [show Prod.mk x ⁻¹' ER = ∅ by
              ext t; simp only [ER, E, mem_preimage, mem_inter_iff, mem_prod, mem_Iic,
                mem_symStripRegion_iff, mem_ofPred_eq, symExploreMap_fst, mem_empty_iff_false,
                iff_false, not_and]
              rintro ⟨⟨hA', _⟩, _⟩ hxgt; rw [abs_of_pos (sub_pos.mpr hxgt)] at hA'
              exact hx ⟨hxgt, by linarith [(hA (by linarith)).mp hA']⟩,
            measure_empty, indicator_of_notMem hx],
      lintegral_indicator measurableSet_Ioc]
    exact lintegral_Ioc_add_left x₀ R fun z ↦ ENNReal.ofReal (min (b z) (θ * (a z + b z) - a z))
  have ha_m : Measurable a := measurable_const.sub (hu.comp (measurable_const.sub measurable_id))
  have hb_m : Measurable b := measurable_const.sub (hu.comp (measurable_const.add measurable_id))
  rw [hEL, hER, ← lintegral_add_left (f := fun z ↦ ENNReal.ofReal (min (a z) (θ * (a z + b z))))
      (ENNReal.measurable_ofReal.comp (ha_m.min (measurable_const.mul (ha_m.add hb_m)))),
    lintegral_congr_ae <| ((ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.of_forall fun _ hz ↦ hz)).mono fun z hz ↦ ofReal_min_add_ofReal_min_eq
        (sub_nonneg.mpr (hle _)) (sub_nonneg.mpr (hle _)) (hpos z hz.1),
    lintegral_mul_const _ (f := fun z ↦ ENNReal.ofReal (a z + b z))
      (ENNReal.measurable_ofReal.comp (ha_m.add hb_m))]
  congr 1
  rw [lintegral_congr_ae <| ((ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.of_forall fun _ hz ↦ hz)).mono fun z hz ↦ ENNReal.ofReal_add
        (sub_nonneg.mpr (hle _)) (sub_nonneg.mpr (hle _)),
    lintegral_add_left (f := fun z ↦ ENNReal.ofReal (a z)) (ENNReal.measurable_ofReal.comp ha_m),
    ← lintegral_Ico_sub_left x₀ R (fun z ↦ ENNReal.ofReal (a z)),
    ← lintegral_Ioc_add_left x₀ R (fun z ↦ ENNReal.ofReal (b z)),
    show (fun x ↦ ENNReal.ofReal (a (x₀ - x))) = fun x ↦ ENNReal.ofReal (M - u x) by
      funext x; simp [a],
    show (fun x ↦ ENNReal.ofReal (b (x - x₀))) = fun x ↦ ENNReal.ofReal (M - u x) by
      funext x; simp [b],
    Measure.restrict_congr_set Ico_ae_eq_Ioc, ← lintegral_union measurableSet_Ioc
      (disjoint_left.mpr fun x (h1 : x ∈ Ioc (x₀ - R) x₀) (h2 : x ∈ Ioc x₀ (x₀ + R)) ↦
        not_lt_of_ge h1.2 h2.1),
    Ioc_union_Ioc_eq_Ioc (by linarith [hR.1]) (by linarith [hR.1]),
    ← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [hR.1])).mp (hint _ _))
      (ae_restrict_of_ae hnn),
    ← intervalIntegral.integral_of_le (by linarith [hR.1]),
    show (∫ x in (x₀ - R)..(x₀ + R), (M - u x)) = (s : ℝ) from hFR, ENNReal.ofReal_coe_nnreal]

/-- **Area-preserving symmetric radial pushforward.** Under `symExploreMap x₀ u M`, planar
Lebesgue measure restricted to `symStripRegion x₀ u M` pushes forward to
`nnvolume.prod (uniformMeasure 0 1)` whenever `u ≤ M` and at least one side has positive deficit
at every radius `z > 0`. -/
theorem map_symExploreMap_eq_prod {x₀ M : ℝ} {u : ℝ → ℝ}
    (hu : Measurable u) (hle : ∀ x, u x ≤ M)
    (hpos : ∀ z > 0, 0 < (M - u (x₀ - z)) + (M - u (x₀ + z)))
    (hint : ∀ a b, IntervalIntegrable (fun x ↦ M - u x) volume a b)
    (htop : Tendsto (fun z ↦ ∫ x in (x₀ - z)..(x₀ + z), (M - u x)) atTop atTop) :
    (((volume : Measure ℝ).prod volume).restrict (symStripRegion x₀ u M)).map
        (symExploreMap x₀ u M) = nnvolume.prod (uniformMeasure 0 1) := by
  refine (Measure.prod_eq_generateFrom
    (C := range (Iic : ℝ≥0 → Set ℝ≥0)) (D := range (Iic : ℝ → Set ℝ))
    (by rw [← borel_eq_generateFrom_Iic, ← BorelSpace.measurable_eq])
    (by rw [← borel_eq_generateFrom_Iic, ← BorelSpace.measurable_eq])
    (by simpa only [image_univ] using isPiSystem_image_Iic (univ : Set ℝ≥0))
    (by simpa only [image_univ] using isPiSystem_image_Iic (univ : Set ℝ))
    ⟨fun n : ℕ ↦ Iic (n : ℝ≥0), fun n ↦ ⟨n, rfl⟩,
      fun n ↦ by rw [nnvolume_Iic]; exact ENNReal.coe_lt_top,
      iUnion_eq_univ_iff.mpr fun s ↦ ⟨⌈(s : ℝ)⌉₊, by exact_mod_cast Nat.le_ceil (s : ℝ)⟩⟩
    ⟨fun n : ℕ ↦ Iic (n : ℝ), fun n ↦ ⟨n, rfl⟩, fun n ↦ measure_lt_top _ _,
      iUnion_eq_univ_iff.mpr fun x ↦ ⟨⌈x⌉₊, Nat.le_ceil x⟩⟩ ?_).symm
  rintro _ ⟨s, rfl⟩ _ ⟨θ, rfl⟩
  rw [volume_prod_symExplore_Iic hu hle hpos hint htop s θ, Measure.prod_prod]

/-- **Symmetric radial exploration of a planar Poisson random measure.** Pushing `N` restricted to
`symStripRegion x₀ u M` forward along `symExploreMap x₀ u M` gives a Poisson random measure with
product intensity `nnvolume.prod (uniformMeasure 0 1)`. -/
theorem IsPoissonRandomMeasure.map_symExploreMap_eq_prod
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure (ℝ × ℝ)} {Λ : Measure (ℝ × ℝ)}
    (hN : IsPoissonRandomMeasure P N Λ) {x₀ M : ℝ} {u : ℝ → ℝ}
    (hΛ : Λ.restrict (symStripRegion x₀ u M) =
      ((volume : Measure ℝ).prod volume).restrict (symStripRegion x₀ u M))
    (hu : Measurable u) (hle : ∀ x, u x ≤ M)
    (hpos : ∀ z > 0, 0 < (M - u (x₀ - z)) + (M - u (x₀ + z)))
    (hint : ∀ a b, IntervalIntegrable (fun x ↦ M - u x) volume a b)
    (htop : Tendsto (fun z ↦ ∫ x in (x₀ - z)..(x₀ + z), (M - u x)) atTop atTop) :
    IsPoissonRandomMeasure P
      (fun ω ↦ ((N ω).restrict (symStripRegion x₀ u M)).map (symExploreMap x₀ u M))
      (nnvolume.prod (uniformMeasure 0 1)) :=
  TauCeti.Probability.map_symExploreMap_eq_prod hu hle hpos hint htop ▸
    (hΛ ▸ hN.restrict (measurableSet_symStripRegion hu)).map (measurable_symExploreMap hu hint)

/-! ### Marked exponential renewal and first-occurrence exploration law -/

/-- Marked renewal arrival measure placing a unit mass at `(arrival E (n + 1) ω, U n ω)`. -/
def markedRenewalArrivalMeasure {Ω α : Type*} [MeasurableSpace α]
    (E : ℕ → Ω → ℝ≥0) (U : ℕ → Ω → α) (ω : Ω) : Measure (ℝ≥0 × α) :=
  Measure.sum fun n ↦ Measure.dirac (arrival E (n + 1) ω, U n ω)

/-- Defining equation for `TauCeti.Probability.markedRenewalArrivalMeasure`. -/
theorem markedRenewalArrivalMeasure_def {Ω α : Type*} [MeasurableSpace α]
    (E : ℕ → Ω → ℝ≥0) (U : ℕ → Ω → α) (ω : Ω) :
    markedRenewalArrivalMeasure E U ω =
      Measure.sum fun n ↦ Measure.dirac (arrival E (n + 1) ω, U n ω) := (rfl)

/-- Measurability of `markedRenewalArrivalMeasure E U` for measurable increments and marks. -/
@[fun_prop] theorem measurable_markedRenewalArrivalMeasure {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {E : ℕ → Ω → ℝ≥0} {U : ℕ → Ω → α}
    (hE : ∀ n, Measurable (E n)) (hU : ∀ n, Measurable (U n)) :
    Measurable (markedRenewalArrivalMeasure E U) :=
  Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    simp only [markedRenewalArrivalMeasure_def, Measure.sum_apply _ hs]
    exact Measurable.tsum fun n ↦ (Measure.measurable_coe hs).comp
      (Measure.measurable_dirac.comp ((measurable_arrival hE (n + 1)).prodMk (hU n)))

@[simp, grind =] theorem map_fst_markedRenewalArrivalMeasure {Ω α : Type*} [MeasurableSpace α]
    (E : ℕ → Ω → ℝ≥0) (U : ℕ → Ω → α) (ω : Ω) :
    (markedRenewalArrivalMeasure E U ω).map Prod.fst = renewalArrivalMeasure E ω := by
  rw [markedRenewalArrivalMeasure_def, Measure.map_sum measurable_fst.aemeasurable,
    renewalArrivalMeasure_def]
  exact congrArg Measure.sum (funext fun n ↦ Measure.map_dirac' measurable_fst _)

/-- **Marked exponential renewal equals 2D Poisson on `ℝ≥0 × α`.** Independent unit-rate
exponential inter-arrival times paired with an independent i.i.d. sequence of `Q`-distributed
marks form a Poisson random measure with intensity `nnvolume.prod Q`. -/
theorem isPoissonRandomMeasure_markedRenewalArrival {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} {Q : Measure α} [IsProbabilityMeasure Q]
    {E : ℕ → Ω → ℝ≥0} {U : ℕ → Ω → α}
    (hE : ∀ n, Measurable (E n)) (hE_indep : ProbabilityTheory.iIndepFun E P)
    (hE_law : ∀ n, HasLaw (fun ω ↦ (E n ω : ℝ)) (expMeasure 1) P)
    (hU : ∀ n, Measurable (U n)) (hU_indep : ProbabilityTheory.iIndepFun U P)
    (hU_law : ∀ n, HasLaw (U n) Q P)
    (hEU : IndepFun (fun ω n ↦ E n ω) (fun ω n ↦ U n ω) P) :
    IsPoissonRandomMeasure P (markedRenewalArrivalMeasure E U) (nnvolume.prod Q) := by
  let := hE_indep.isProbabilityMeasure
  refine isPoissonRandomMeasure_of_laplaceFunctional
    (measurable_markedRenewalArrivalMeasure hE hU) fun f hf ↦ ?_
  let P_E := P.map fun ω n ↦ E n ω; let P_U := Measure.infinitePi fun _ : ℕ ↦ Q
  have hE_pi : Measurable fun ω n ↦ E n ω := measurable_pi_iff.mpr hE
  have hU_pi : Measurable fun ω n ↦ U n ω := measurable_pi_iff.mpr hU
  have hpair_law : P.map (fun ω ↦ (fun n ↦ E n ω, fun n ↦ U n ω)) = P_E.prod P_U :=
    (by rw [hU_indep.map_fun_eq_infinitePi_map hU]
        exact congrArg _ (funext fun n ↦ (hU_law n).map_eq) : P.map (fun ω n ↦ U n ω) = P_U) ▸
      (indepFun_iff_map_prod_eq_prod_map_map hE_pi.aemeasurable hU_pi.aemeasurable).mp hEU
  have hE_can (k : ℕ) : Measurable (arrival (fun n (e : ℕ → ℝ≥0) ↦ e n) k) :=
    measurable_arrival (fun n ↦ measurable_pi_apply n) k
  let φ (s : ℝ≥0) : ℝ≥0∞ := ∫⁻ a, (ENNReal.expNeg (f (s, a)) : ℝ≥0∞) ∂Q
  have hφ_m : Measurable φ :=
    (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp hf)).lintegral_prod_right'
  have hφ_le (s : ℝ≥0) : φ s ≤ 1 :=
    (lintegral_mono fun _ ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)).trans_eq (by simp)
  let h (s : ℝ≥0) : ℝ≥0∞ := if φ s = 0 then ∞ else ENNReal.ofReal (-Real.log (φ s).toReal)
  have hh_m : Measurable h := Measurable.ite (measurableSet_eq_fun hφ_m measurable_const)
    measurable_const
    (ENNReal.measurable_ofReal.comp (Real.measurable_log.comp hφ_m.ennreal_toReal).neg)
  have hh_exp (s : ℝ≥0) : (ENNReal.expNeg (h s) : ℝ≥0∞) = φ s := by
    by_cases h0 : φ s = 0
    · simp [h, h0]
    · have htop : φ s ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hφ_le s)
      have hpos : 0 < (φ s).toReal := ENNReal.toReal_pos h0 htop
      simp only [h, h0, ↓reduceIte]
      rw [ENNReal.ofReal, ENNReal.expNeg_coe]
      change ENNReal.ofReal (Real.exp (-((-Real.log (φ s).toReal).toNNReal : ℝ))) = φ s
      rw [Real.coe_toNNReal _ (neg_nonneg.mpr (Real.log_nonpos hpos.le
        (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hφ_le s)))),
        neg_neg, Real.exp_log hpos, ENNReal.ofReal_toReal htop]
  have hinner (e : ℕ → ℝ≥0) :
      ∫⁻ u, (ENNReal.expNeg (∑' n, f (arrival (fun j (w : ℕ → ℝ≥0) ↦ w j) (n + 1) e, u n)) : ℝ≥0∞)
          ∂P_U =
        (ENNReal.expNeg (∑' n, h (arrival (fun j (w : ℕ → ℝ≥0) ↦ w j) (n + 1) e)) : ℝ≥0∞) := by
    let t (n : ℕ) := arrival (fun j (w : ℕ → ℝ≥0) ↦ w j) (n + 1) e
    have hgN (N : ℕ) : ∫⁻ u, (ENNReal.expNeg (∑ n ∈ Finset.range N, f (t n, u n)) : ℝ≥0∞) ∂P_U =
        (ENNReal.expNeg (∑ n ∈ Finset.range N, h (t n)) : ℝ≥0∞) := by
      simp_rw [ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
      have htm (n : ℕ) : Measurable fun a : α ↦ (ENNReal.expNeg (f (t n, a)) : ℝ≥0∞) :=
        measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
          (hf.comp (measurable_const.prodMk measurable_id)))
      rw [lintegral_prod_eq_prod_lintegral_of_indepFun (μ := P_U) (Finset.range N)
        (fun n (u : ℕ → α) ↦ (ENNReal.expNeg (f (t n, u n)) : ℝ≥0∞))
        ((iIndepFun_eval_infinitePi (fun _ : ℕ ↦ Q)).comp _ htm)
        (fun n ↦ (htm n).comp (measurable_pi_apply n))]
      exact Finset.prod_congr rfl fun n _ ↦ by
        rw [(measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) n).lintegral_comp (htm n), hh_exp]
    exact tendsto_nhds_unique ((tendsto_lintegral_of_dominated_convergence (μ := P_U) (fun _ ↦ 1)
      (fun N ↦ measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
        (Finset.measurable_sum _ fun n _ ↦
          hf.comp (measurable_const.prodMk (measurable_pi_apply n)))))
      (fun _ ↦ Eventually.of_forall fun _ ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _))
      (by simp) (Eventually.of_forall fun u ↦
        (ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).continuousAt.tendsto.comp
          (ENNReal.tendsto_nat_tsum fun n ↦ f (t n, u n)))).congr hgN)
      ((ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).continuousAt.tendsto.comp
        (ENNReal.tendsto_nat_tsum fun n ↦ h (t n)))
  have hF_m : Measurable fun p : (ℕ → ℝ≥0) × (ℕ → α) ↦
      (ENNReal.expNeg (∑' n, f (arrival (fun j (w : ℕ → ℝ≥0) ↦ w j) (n + 1) p.1, p.2 n)) : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
      (Measurable.tsum fun n ↦ hf.comp (((hE_can (n + 1)).comp measurable_fst).prodMk
        ((measurable_pi_apply n).comp measurable_snd))))
  have hLHS : P.laplaceFunctional (markedRenewalArrivalMeasure E U) f =
      P.laplaceFunctional (renewalArrivalMeasure E) h := by
    rw [Measure.laplaceFunctional_def, Measure.laplaceFunctional_def]
    simp_rw [show ∀ ω, (ENNReal.expNeg (∫⁻ p, f p ∂markedRenewalArrivalMeasure E U ω) : ℝ≥0∞) =
      (ENNReal.expNeg (∑' n, f (arrival (fun j w ↦ w j) (n + 1) (fun n ↦ E n ω), U n ω)) : ℝ≥0∞)
      from fun ω ↦ by simp [markedRenewalArrivalMeasure_def, lintegral_sum_measure,
        lintegral_dirac' _ hf, arrival_def]]
    rw [← lintegral_map hF_m (hE_pi.prodMk hU_pi), hpair_law, lintegral_prod _ hF_m.aemeasurable]
    simp_rw [hinner]
    rw [lintegral_map (f := fun x : ℕ → ℝ≥0 ↦
        (ENNReal.expNeg (∑' n, h (arrival (fun j (w : ℕ → ℝ≥0) ↦ w j) (n + 1) x)) : ℝ≥0∞))
      (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
        (Measurable.tsum fun n ↦ hh_m.comp (hE_can (n + 1))))) hE_pi]
    exact lintegral_congr fun ω ↦ by
      simp [renewalArrivalMeasure_def, lintegral_sum_measure, lintegral_dirac' _ hh_m, arrival_def]
  rw [hLHS, (show IsPoissonRandomMeasure P (renewalArrivalMeasure E) nnvolume by
      simpa only [ENNReal.ofReal_one, one_smul] using
        isPoissonRandomMeasure_renewalArrivalMeasure zero_lt_one hE hE_indep hE_law
    ).laplaceFunctional_eq_expNeg hh_m]; congr 2
  rw [lintegral_prod (fun p : ℝ≥0 × α ↦ (1 : ℝ≥0∞) - (ENNReal.expNeg (f p) : ℝ≥0∞))
    (measurable_const.sub (measurable_coe_nnreal_ennreal.comp
      (ENNReal.measurable_expNeg.comp hf))).aemeasurable]
  refine lintegral_congr fun s ↦ ?_
  rw [hh_exp s, lintegral_sub (f := fun _ : α ↦ (1 : ℝ≥0∞))
    (g := fun y : α ↦ (ENNReal.expNeg (f (s, y)) : ℝ≥0∞))
    (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
      (hf.comp (measurable_const.prodMk measurable_id))))
    (ne_top_of_le_ne_top ENNReal.one_ne_top (hφ_le s))
    (Eventually.of_forall fun _ ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _))]
  simp [φ]

end TauCeti.Probability

namespace MeasureTheory.Measure

/-- The real mark associated to the first occurrence of `μ : Measure (ℝ≥0 × ℝ)`. -/
def firstMark (μ : Measure (ℝ≥0 × ℝ)) : ℝ :=
  sInf {x : ℝ | ∀ q : ℚ, (μ.map Prod.fst).occurrenceTime 0 < ENNReal.ofReal (q : ℝ) →
    1 ≤ μ (Iic (Real.toNNReal (q : ℝ)) ×ˢ Iic x)}

/-- Defining equation for `MeasureTheory.Measure.firstMark`. -/
theorem firstMark_def (μ : Measure (ℝ≥0 × ℝ)) :
    μ.firstMark = sInf {x : ℝ | ∀ q : ℚ,
      (μ.map Prod.fst).occurrenceTime 0 < ENNReal.ofReal (q : ℝ) →
        1 ≤ μ (Iic (Real.toNNReal (q : ℝ)) ×ˢ Iic x)} := (rfl)

/-- Unconditional Giry measurability of `MeasureTheory.Measure.firstMark`. -/
@[fun_prop] theorem measurable_firstMark : Measurable (firstMark : Measure (ℝ≥0 × ℝ) → ℝ) := by
  let P (μ : Measure (ℝ≥0 × ℝ)) (x : ℝ) : Prop :=
    ∀ q : ℚ, (μ.map Prod.fst).occurrenceTime 0 < ENNReal.ofReal (q : ℝ) →
      1 ≤ μ (Iic (Real.toNNReal (q : ℝ)) ×ˢ Iic x)
  have hPm (x : ℝ) : MeasurableSet {μ | P μ x} :=
    (show {μ | P μ x} = ⋂ q : ℚ, (({μ | (μ.map Prod.fst).occurrenceTime 0 <
        ENNReal.ofReal (q : ℝ)})ᶜ ∪ {μ | 1 ≤ μ (Iic (Real.toNNReal (q : ℝ)) ×ˢ Iic x)}) by
      ext μ; simp only [P, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff]
      exact forall_congr' fun _ ↦ imp_iff_not_or) ▸ MeasurableSet.iInter fun q ↦
      (measurableSet_lt ((Measure.measurable_occurrenceTime 0).comp
        (Measure.measurable_map Prod.fst measurable_fst)) measurable_const).compl.union
        (measurableSet_le measurable_const
          (Measure.measurable_coe (measurableSet_Iic.prod measurableSet_Iic)))
  refine measurable_of_Iio fun b ↦ ?_
  have hup (μ : Measure (ℝ≥0 × ℝ)) {x y : ℝ} (hx : P μ x) (hxy : x ≤ y) : P μ y :=
    fun q hq ↦ (hx q hq).trans (measure_mono (Set.prod_mono Subset.rfl (Iic_subset_Iic.mpr hxy)))
  let A := (⋃ q : ℚ, {μ | P μ (q : ℝ)}) ∩ (⋂ q : ℚ, {μ | P μ (q : ℝ)})ᶜ
  have hA : MeasurableSet A :=
    (MeasurableSet.iUnion fun q : ℚ ↦ hPm q).inter (MeasurableSet.iInter fun q : ℚ ↦ hPm q).compl
  rw [show firstMark ⁻¹' Iio b =
      (A ∩ ⋃ q : ℚ, {μ | (q : ℝ) < b ∧ P μ q}) ∪ (Aᶜ ∩ {μ | (0 : ℝ) < b}) by
    ext μ; change sInf {x | P μ x} < b ↔ _
    simp only [A, mem_union, mem_inter_iff, mem_compl_iff, mem_iUnion, mem_iInter, mem_ofPred_eq]
    by_cases hg : (∃ q : ℚ, P μ q) ∧ ¬ ∀ q : ℚ, P μ q
    · have hne : {x | P μ x}.Nonempty := let ⟨q, hq⟩ := hg.1; ⟨q, hq⟩
      have hbdd : BddBelow {x | P μ x} := let ⟨q, hq⟩ := not_forall.mp hg.2
        ⟨q, fun x hx ↦ by by_contra hlt; push Not at hlt; exact hq (hup μ hx hlt.le)⟩
      rw [show sInf {x | P μ x} < b ↔ ∃ q : ℚ, (q : ℝ) < b ∧ P μ q from
        ⟨fun h ↦ let ⟨x, hx, hxb⟩ := (csInf_lt_iff hbdd hne).mp h
          let ⟨q, hxq, hqb⟩ := exists_rat_btwn hxb; ⟨q, hqb, hup μ hx hxq.le⟩,
        fun ⟨q, hqb, hq⟩ ↦ (csInf_le hbdd hq).trans_lt hqb⟩]
      exact ⟨fun h ↦ Or.inl ⟨hg, h⟩, fun h ↦ h.elim And.right fun hn ↦ (hn.1 hg).elim⟩
    · have hzero : sInf {x | P μ x} = 0 := by
        by_cases h1 : ∃ q : ℚ, P μ q
        · have hall : ∀ q : ℚ, P μ q := by by_contra hn; exact hg ⟨h1, hn⟩
          rw [show {x | P μ x} = univ from eq_univ_iff_forall.mpr fun x ↦
            let ⟨q, hq⟩ := exists_rat_lt x; hup μ (hall q) hq.le, Real.sInf_univ]
        · push Not at h1
          rw [show {x | P μ x} = ∅ from eq_empty_iff_forall_notMem.mpr fun x hx ↦
            let ⟨q, hq⟩ := exists_rat_gt x; h1 q (hup μ hx hq.le), Real.sInf_empty]
      rw [hzero]
      exact ⟨fun h ↦ Or.inr ⟨hg, h⟩, fun h ↦ h.elim (fun h' ↦ (hg h'.1).elim) And.right⟩]
  exact (hA.inter (MeasurableSet.iUnion fun q : ℚ ↦ (MeasurableSet.const _).inter (hPm q))).union
    (hA.compl.inter (MeasurableSet.const _))

/-- On a marked renewal arrival measure with `E 1 ω > 0`, `firstMark` recovers `U 0 ω`. -/
theorem firstMark_markedRenewalArrivalMeasure {Ω : Type*} {E : ℕ → Ω → ℝ≥0} {U : ℕ → Ω → ℝ}
    {ω : Ω} (hE1 : 0 < E 1 ω) : (markedRenewalArrivalMeasure E U ω).firstMark = U 0 ω := by
  have hm (q : ℚ) (x : ℝ) : MeasurableSet (Iic (Real.toNNReal (q : ℝ)) ×ˢ Iic x) :=
    measurableSet_Iic.prod measurableSet_Iic
  rw [firstMark_def, map_fst_markedRenewalArrivalMeasure, occurrenceTime_renewalArrivalMeasure,
    show {x : ℝ | ∀ q : ℚ, (arrival E 1 ω : ℝ≥0∞) < ENNReal.ofReal (q : ℝ) →
        1 ≤ markedRenewalArrivalMeasure E U ω (Iic (Real.toNNReal (q : ℝ)) ×ˢ Iic x)} =
      Ici (U 0 ω) by
    ext x; simp only [mem_ofPred_eq, mem_Ici]
    refine ⟨fun hx ↦ ?_, fun hux q hq ↦ ?_⟩
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (arrival E 1 ω : ℝ) < (arrival E 2 ω : ℝ) by
        simp only [arrival_succ, NNReal.coe_add]
        exact lt_add_of_pos_right _ (NNReal.coe_pos.mpr hE1))
      have hqpos : 0 < (q : ℝ) := (arrival E 1 ω).coe_nonneg.trans_lt hq1
      have hle1 := hx q (ENNReal.ofReal_coe_nnreal ▸ (ENNReal.ofReal_lt_ofReal_iff hqpos).mpr hq1)
      rw [markedRenewalArrivalMeasure_def, Measure.sum_apply _ (hm q x),
        tsum_eq_single 0 fun n hn ↦ by
          rw [Measure.dirac_apply' _ (hm q x)]; refine indicator_of_notMem (fun hmem ↦ ?_) _
          have h1 : (arrival E 2 ω : ℝ) ≤ (arrival E (n + 1) ω : ℝ) := by
            exact_mod_cast monotone_arrival E ω (Nat.succ_le_succ (Nat.one_le_iff_ne_zero.mpr hn))
          have h2 : (arrival E (n + 1) ω : ℝ) ≤ (q : ℝ) := by
            have := hmem.1; rwa [mem_Iic, ← NNReal.coe_le_coe, Real.coe_toNNReal _ hqpos.le] at this
          linarith, Measure.dirac_apply' _ (hm q x)] at hle1
      by_contra hux
      rw [indicator_of_notMem (show (arrival E 1 ω, U 0 ω) ∉ Iic (Real.toNNReal (q : ℝ)) ×ˢ Iic x
        from fun h ↦ hux h.2)] at hle1
      exact not_le_of_gt zero_lt_one hle1
    · have hq' : (arrival E 1 ω : ℝ) < (q : ℝ) :=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (arrival E 1 ω).coe_nonneg).mp
          (ENNReal.ofReal_coe_nnreal.symm ▸ hq)
      rw [markedRenewalArrivalMeasure_def, Measure.sum_apply _ (hm q x)]
      refine le_trans ?_ (le_tsum (f := fun n ↦
        Measure.dirac (arrival E (n + 1) ω, U n ω) (Iic (Real.toNNReal (q : ℝ)) ×ˢ Iic x)) 0)
      rw [Measure.dirac_apply' _ (hm q x), indicator_of_mem
        (show (arrival E 1 ω, U 0 ω) ∈ Iic (Real.toNNReal (q : ℝ)) ×ˢ Iic x from
          ⟨(Real.le_toNNReal_iff_coe_le ((arrival E 1 ω).coe_nonneg.trans hq'.le)).mpr hq'.le,
            hux⟩), Pi.one_apply], csInf_Ici]

/-- The post-first-occurrence measure obtained by restricting `μ` to times strictly after its first
occurrence time and shifting the time coordinate back to `0`. -/
def postFirstOccurrence {α : Type*} [MeasurableSpace α] (μ : Measure (ℝ≥0 × α)) :
    Measure (ℝ≥0 × α) :=
  let t₀ := (μ.map Prod.fst).occurrenceTime 0
  (μ.restrict {p : ℝ≥0 × α | t₀ < (p.1 : ℝ≥0∞)}).map fun p ↦ (p.1 - t₀.toNNReal, p.2)

/-- Defining equation for `MeasureTheory.Measure.postFirstOccurrence`. -/
theorem postFirstOccurrence_def {α : Type*} [MeasurableSpace α] (μ : Measure (ℝ≥0 × α)) :
    μ.postFirstOccurrence =
      (μ.restrict {p : ℝ≥0 × α | (μ.map Prod.fst).occurrenceTime 0 < (p.1 : ℝ≥0∞)}).map
        fun p ↦ (p.1 - ((μ.map Prod.fst).occurrenceTime 0).toNNReal, p.2) := (rfl)

/-- On a marked renewal arrival measure with `E 1 ω > 0`, `postFirstOccurrence` shifts by one. -/
theorem postFirstOccurrence_markedRenewalArrivalMeasure {Ω α : Type*} [MeasurableSpace α]
    {E : ℕ → Ω → ℝ≥0} {U : ℕ → Ω → α} {ω : Ω} (hE1 : 0 < E 1 ω) :
    (markedRenewalArrivalMeasure E U ω).postFirstOccurrence =
      markedRenewalArrivalMeasure (fun n ω' ↦ E (n + 1) ω') (fun n ω' ↦ U (n + 1) ω') ω := by
  have hsh : Measurable fun p : ℝ≥0 × α ↦ (p.1 - arrival E 1 ω, p.2) :=
    (measurable_fst.sub measurable_const).prodMk measurable_snd
  have hgt_m : MeasurableSet {p : ℝ≥0 × α | (arrival E 1 ω : ℝ≥0∞) < (p.1 : ℝ≥0∞)} :=
    measurableSet_lt measurable_const (measurable_coe_nnreal_ennreal.comp measurable_fst)
  rw [postFirstOccurrence_def, map_fst_markedRenewalArrivalMeasure,
    occurrenceTime_renewalArrivalMeasure, ENNReal.toNNReal_coe]
  ext s hs
  rw [Measure.map_apply hsh hs, Measure.restrict_apply (hsh hs), markedRenewalArrivalMeasure_def,
    markedRenewalArrivalMeasure_def, Measure.sum_apply _ ((hsh hs).inter hgt_m),
    Measure.sum_apply _ hs]
  let g (i : ℕ) : ℝ≥0∞ := Measure.dirac (arrival E (i + 1) ω, U i ω)
    ((fun p : ℝ≥0 × α ↦ (p.1 - arrival E 1 ω, p.2)) ⁻¹' s ∩
      {p | (arrival E 1 ω : ℝ≥0∞) < (p.1 : ℝ≥0∞)})
  have hsplit : ∑' i, g i = g 0 + ∑' n, g (n + 1) :=
    tendsto_nhds_unique ((ENNReal.tendsto_nat_tsum g).comp (tendsto_add_atTop_nat 1))
      ((tendsto_const_nhds.add (ENNReal.tendsto_nat_tsum fun n ↦ g (n + 1))).congr fun N ↦
        (add_comm _ _).trans (Finset.sum_range_succ' g N).symm)
  have h0 : g 0 = 0 := by
    dsimp only [g]; rw [Measure.dirac_apply' _ ((hsh hs).inter hgt_m)]
    exact indicator_of_notMem (show (arrival E 1 ω, U 0 ω) ∉
      (fun p : ℝ≥0 × α ↦ (p.1 - arrival E 1 ω, p.2)) ⁻¹' s ∩
        {p | (arrival E 1 ω : ℝ≥0∞) < (p.1 : ℝ≥0∞)} from
      fun h ↦ lt_irrefl _ (mem_ofPred_eq.mp h.2)) _
  change ∑' i, g i = _; rw [hsplit, h0, zero_add]; refine tsum_congr fun n ↦ ?_
  have hadd (k : ℕ) : arrival E (k + 2) ω =
      arrival (fun j ω' ↦ E (j + 1) ω') (k + 1) ω + arrival E 1 ω := by
    induction k with
    | zero => simp [arrival_succ, add_comm]
    | succ k ih => rw [arrival_succ (n := k + 2), ih, arrival_succ (n := k + 1)]; ring
  have hgt : arrival E 1 ω < arrival E (n + 2) ω :=
    (by simp only [arrival_succ]; exact lt_add_of_pos_right _ hE1 : arrival E 1 ω < arrival E 2 ω
      ).trans_le (monotone_arrival E ω (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n))))
  have hsub := (tsub_eq_iff_eq_add_of_le hgt.le).mpr (hadd n)
  dsimp only [g]; rw [Measure.dirac_apply' _ ((hsh hs).inter hgt_m), Measure.dirac_apply' _ hs]
  have hiff : (arrival E (n + 2) ω, U (n + 1) ω) ∈
      (fun p : ℝ≥0 × α ↦ (p.1 - arrival E 1 ω, p.2)) ⁻¹' s ∩
        {p | (arrival E 1 ω : ℝ≥0∞) < (p.1 : ℝ≥0∞)} ↔
      (arrival (fun j ω' ↦ E (j + 1) ω') (n + 1) ω, U (n + 1) ω) ∈ s := by simp [hsub, hgt]
  by_cases hm : (arrival (fun j ω' ↦ E (j + 1) ω') (n + 1) ω, U (n + 1) ω) ∈ s
  · rw [indicator_of_mem (hiff.mpr hm), indicator_of_mem hm]; rfl
  · rw [indicator_of_notMem (mt hiff.mp hm), indicator_of_notMem hm]

end MeasureTheory.Measure

namespace TauCeti.Probability

private def postFirstOccurrenceMeas (μ : Measure (ℝ≥0 × ℝ)) : Measure (ℝ≥0 × ℝ) :=
  Measure.sum fun n : ℕ ↦
    let W : Set (ℝ≥0 × ℝ) := Ico (n : ℝ≥0) ((n + 1 : ℕ) : ℝ≥0) ×ˢ univ
    if μ W < ∞ then
      ((μ.restrict W).restrict {p | (μ.map Prod.fst).occurrenceTime 0 < (p.1 : ℝ≥0∞)}).map
        fun p ↦ (p.1 - ((μ.map Prod.fst).occurrenceTime 0).toNNReal, p.2)
    else 0

private lemma measurable_postFirstOccurrenceMeas : Measurable postFirstOccurrenceMeas := by
  have ht0 : Measurable fun μ : Measure (ℝ≥0 × ℝ) ↦ (μ.map Prod.fst).occurrenceTime 0 :=
    (Measure.measurable_occurrenceTime 0).comp (Measure.measurable_map Prod.fst measurable_fst)
  let shift (t₀ : ℝ≥0∞) (p : ℝ≥0 × ℝ) : (ℝ≥0 × ℝ) ⊕ Unit :=
    if t₀ < (p.1 : ℝ≥0∞) then Sum.inl (p.1 - t₀.toNNReal, p.2) else Sum.inr ()
  have hshift_u : Measurable (Function.uncurry shift) :=
    Measurable.ite (measurableSet_lt measurable_fst
      (measurable_coe_nnreal_ennreal.comp (measurable_fst.comp measurable_snd)))
      (measurable_inl.comp (((measurable_fst.comp measurable_snd).sub
        measurable_fst.ennreal_toNNReal).prodMk (measurable_snd.comp measurable_snd)))
      measurable_const
  refine Measure.measurable_sum.comp (measurable_pi_iff.mpr fun n ↦ ?_)
  let W : Set (ℝ≥0 × ℝ) := Ico (n : ℝ≥0) ((n + 1 : ℕ) : ℝ≥0) ×ˢ univ
  have hWm : MeasurableSet W := measurableSet_Ico.prod MeasurableSet.univ
  let piece (μ : Measure (ℝ≥0 × ℝ)) : FiniteMeasure (ℝ≥0 × ℝ) :=
    if h : μ W < ∞ then ⟨μ.restrict W, isFiniteMeasure_restrict.mpr h.ne⟩ else 0
  have hpiece : Measurable piece := Measurable.subtype_mk <|
    Measure.measurable_of_measurable_coe _ fun s hs ↦
      (show (fun μ : Measure (ℝ≥0 × ℝ) ↦ (piece μ : Measure (ℝ≥0 × ℝ)) s) =
          fun μ ↦ if μ W < ∞ then μ (s ∩ W) else 0 by
        funext μ; by_cases hfin : μ W < ∞ <;> simp [piece, hfin, Measure.restrict_apply hs]) ▸
        Measurable.ite (measurableSet_lt (Measure.measurable_coe hWm) measurable_const)
          (Measure.measurable_coe (hs.inter hWm)) measurable_const
  have hcomap : Measurable (Measure.comap (Sum.inl : ℝ≥0 × ℝ → (ℝ≥0 × ℝ) ⊕ Unit)) :=
    Measure.measurable_of_measurable_coe _ fun s hs ↦
      (show (fun ν : Measure ((ℝ≥0 × ℝ) ⊕ Unit) ↦ ν.comap Sum.inl s) =
          fun ν ↦ ν (Sum.inl '' s) from funext fun ν ↦
        Measure.comap_apply _ Sum.inl_injective (fun _ h ↦ measurableSet_inl_image.mpr h) ν hs) ▸
      Measure.measurable_coe (measurableSet_inl_image.mpr hs)
  refine (show (fun μ : Measure (ℝ≥0 × ℝ) ↦ if μ W < ∞ then
        ((μ.restrict W).restrict {p | (μ.map Prod.fst).occurrenceTime 0 < (p.1 : ℝ≥0∞)}).map
          fun p ↦ (p.1 - ((μ.map Prod.fst).occurrenceTime 0).toNNReal, p.2) else 0) =
      fun μ ↦ ((piece μ : Measure (ℝ≥0 × ℝ)).map
        (shift ((μ.map Prod.fst).occurrenceTime 0))).comap Sum.inl by
    funext μ; ext s hs
    rw [Measure.comap_apply _ Sum.inl_injective (fun _ h ↦ measurableSet_inl_image.mpr h) _ hs]
    by_cases hfin : μ W < ∞
    · have hsh : Measurable fun p : ℝ≥0 × ℝ ↦
          (p.1 - ((μ.map Prod.fst).occurrenceTime 0).toNNReal, p.2) :=
        (measurable_fst.sub measurable_const).prodMk measurable_snd
      have hs1 : Measurable (shift ((μ.map Prod.fst).occurrenceTime 0)) :=
        hshift_u.comp (measurable_const.prodMk measurable_id)
      rw [show (piece μ : Measure (ℝ≥0 × ℝ)) = μ.restrict W by simp [piece, hfin],
        Measure.map_apply hs1 (measurableSet_inl_image.mpr hs),
        ite_eq_left hfin, Measure.map_apply hsh hs, Measure.restrict_apply (hsh hs)]
      congr 1; ext p; simp only [shift, mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_image]
      by_cases hgt : (μ.map Prod.fst).occurrenceTime 0 < (p.1 : ℝ≥0∞) <;> simp [hgt]
    · simp [piece, hfin]) ▸
    hcomap.comp ((TauCeti.MeasureTheory.measurable_map_finiteMeasure_of_measurable_uncurry
      hshift_u).comp (hpiece.prodMk ht0))

private lemma postFirstOccurrenceMeas_eq {μ : Measure (ℝ≥0 × ℝ)}
    (hfin : ∀ n : ℕ, μ (Iic (n : ℝ≥0) ×ˢ univ) < ∞) :
    postFirstOccurrenceMeas μ = μ.postFirstOccurrence := by
  have hsh : Measurable fun p : ℝ≥0 × ℝ ↦
      (p.1 - ((μ.map Prod.fst).occurrenceTime 0).toNNReal, p.2) :=
    (measurable_fst.sub measurable_const).prodMk measurable_snd
  have hgt : MeasurableSet {p : ℝ≥0 × ℝ | (μ.map Prod.fst).occurrenceTime 0 < (p.1 : ℝ≥0∞)} :=
    measurableSet_lt measurable_const (measurable_coe_nnreal_ennreal.comp measurable_fst)
  ext s hs
  rw [postFirstOccurrenceMeas, Measure.sum_apply _ hs, Measure.postFirstOccurrence_def,
    Measure.map_apply hsh hs, Measure.restrict_apply (hsh hs),
    show (fun p : ℝ≥0 × ℝ ↦ (p.1 - ((μ.map Prod.fst).occurrenceTime 0).toNNReal, p.2)) ⁻¹' s ∩
        {p | (μ.map Prod.fst).occurrenceTime 0 < (p.1 : ℝ≥0∞)} =
      ⋃ n : ℕ, (((fun p ↦ (p.1 - ((μ.map Prod.fst).occurrenceTime 0).toNNReal, p.2)) ⁻¹' s ∩
        {p | (μ.map Prod.fst).occurrenceTime 0 < (p.1 : ℝ≥0∞)}) ∩
        (Ico (n : ℝ≥0) ((n + 1 : ℕ) : ℝ≥0) ×ˢ univ)) by
      ext ⟨t, y⟩; simp only [mem_iUnion, mem_inter_iff, mem_prod, mem_Ico, mem_univ, and_true]
      exact ⟨fun h ↦ ⟨⌊(t : ℝ)⌋₊, h, by exact_mod_cast Nat.floor_le t.coe_nonneg,
        by exact_mod_cast Nat.lt_floor_add_one (t : ℝ)⟩, fun ⟨_, h, _⟩ ↦ h⟩,
    measure_iUnion (fun i j hij ↦ disjoint_left.mpr fun p h1 h2 ↦ hij <|
        le_antisymm (Nat.lt_succ_iff.mp (by exact_mod_cast h1.2.1.1.trans_lt h2.2.1.2))
          (Nat.lt_succ_iff.mp (by exact_mod_cast h2.2.1.1.trans_lt h1.2.1.2)))
      (fun n ↦ ((hsh hs).inter hgt).inter (measurableSet_Ico.prod MeasurableSet.univ))]
  refine tsum_congr fun n ↦ ?_
  have hlt : μ (Ico (n : ℝ≥0) ((n + 1 : ℕ) : ℝ≥0) ×ˢ univ) < ∞ :=
    (measure_mono (Set.prod_mono (show Ico (n : ℝ≥0) ((n + 1 : ℕ) : ℝ≥0) ⊆
      Iic ((n + 1 : ℕ) : ℝ≥0) from fun _ h ↦ h.2.le) Subset.rfl)).trans_lt (hfin (n + 1))
  rw [ite_eq_left hlt, Measure.map_apply hsh hs, Measure.restrict_apply (hsh hs),
    Measure.restrict_apply ((hsh hs).inter hgt)]

private lemma map_nnrealExpMeasure_toReal :
    (nnrealExpMeasure 1).map NNReal.toReal = expMeasure 1 := by
  rw [nnrealExpMeasure_def, Measure.map_map (by fun_prop) measurable_real_toNNReal]
  exact (Measure.map_congr <| (ae_pos_expMeasure 1).mono fun x hx ↦
    Real.coe_toNNReal x hx.le).trans Measure.map_id

private lemma hasLaw_eval_nnrealExp_prod (Q : Measure ℝ) [IsProbabilityMeasure Q] (n : ℕ) :
    let := isProbabilityMeasure_nnrealExpMeasure zero_lt_one
    HasLaw (fun w : ℕ → ℝ≥0 × ℝ ↦ ((w n).1 : ℝ)) (expMeasure 1)
      (Measure.infinitePi fun _ : ℕ ↦ (nnrealExpMeasure 1).prod Q) := by
  let := isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  have hmp : MeasurePreserving (fun w : ℕ → ℝ≥0 × ℝ ↦ (w n).1)
      (Measure.infinitePi fun _ : ℕ ↦ (nnrealExpMeasure 1).prod Q) (nnrealExpMeasure 1) :=
    (⟨measurable_fst, by simp⟩ : MeasurePreserving Prod.fst ((nnrealExpMeasure 1).prod Q) _).comp
      (measurePreserving_eval_infinitePi _ n)
  simpa only [map_nnrealExpMeasure_toReal] using
    (hasLaw_map (P := nnrealExpMeasure 1) (X := NNReal.toReal) (by fun_prop)).fun_comp hmp.hasLaw

private lemma isPoissonRandomMeasure_canonicalMarked (Q : Measure ℝ) [IsProbabilityMeasure Q] :
    let := isProbabilityMeasure_nnrealExpMeasure zero_lt_one
    IsPoissonRandomMeasure (Measure.infinitePi fun _ : ℕ ↦ (nnrealExpMeasure 1).prod Q)
      (markedRenewalArrivalMeasure (fun n (w : ℕ → ℝ≥0 × ℝ) ↦ (w n).1) (fun n w ↦ (w n).2))
      (nnvolume.prod Q) := by
  let := isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  let P_E := Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1
  let P_U := Measure.infinitePi fun _ : ℕ ↦ Q
  let P_can := Measure.infinitePi fun _ : ℕ ↦ (nnrealExpMeasure 1).prod Q
  have hEU_ind := iIndepFun_eval_infinitePi (fun _ : ℕ ↦ (nnrealExpMeasure 1).prod Q)
  have h1m : Measurable (fun w : ℕ → ℝ≥0 × ℝ ↦ fun n ↦ (w n).1) :=
    measurable_pi_iff.mpr fun n ↦ measurable_fst.comp (measurable_pi_apply n)
  have h2m : Measurable (fun w : ℕ → ℝ≥0 × ℝ ↦ fun n ↦ (w n).2) :=
    measurable_pi_iff.mpr fun n ↦ measurable_snd.comp (measurable_pi_apply n)
  have hpair : IndepFun (fun w : ℕ → ℝ≥0 × ℝ ↦ fun n ↦ (w n).1) (fun w n ↦ (w n).2) P_can := by
    have hsplit : Measurable (fun p : (ℕ → ℝ≥0) × (ℕ → ℝ) ↦ fun n ↦ (p.1 n, p.2 n)) :=
      measurable_pi_iff.mpr fun n ↦ ((measurable_pi_apply n).comp measurable_fst).prodMk
        ((measurable_pi_apply n).comp measurable_snd)
    have hinv : (P_E.prod P_U).map (fun p n ↦ (p.1 n, p.2 n)) = P_can :=
      Measure.eq_infinitePi _ fun s t ht ↦ by
        let t' : ℕ → Set (ℝ≥0 × ℝ) := fun i ↦ if i ∈ s then t i else Set.univ
        have ht' : ∀ i, MeasurableSet (t' i) := fun i ↦ by
          by_cases hi : i ∈ s <;> simp [t', hi, ht]
        have hpi_eq : Set.pi (s : Set ℕ) t = Set.pi (s : Set ℕ) t' :=
          Set.pi_congr rfl fun i hi ↦ by simp [t', Finset.mem_coe.mp hi]
        rw [hpi_eq, Measure.map_apply hsplit (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht' i),
          Measure.prod_apply ((MeasurableSet.pi s.countable_toSet fun i _ ↦ ht' i).preimage hsplit)]
        simp_rw [show ∀ e : ℕ → ℝ≥0, P_U (Prod.mk e ⁻¹'
            ((fun p : (ℕ → ℝ≥0) × (ℕ → ℝ) ↦ fun n ↦ (p.1 n, p.2 n)) ⁻¹' Set.pi s t')) =
            ∏ i ∈ s, Q (Prod.mk (e i) ⁻¹' t' i) from fun e ↦ by
          rw [show Prod.mk e ⁻¹' ((fun p : (ℕ → ℝ≥0) × (ℕ → ℝ) ↦ fun n ↦ (p.1 n, p.2 n)) ⁻¹'
                Set.pi s t') = Set.pi s fun i ↦ Prod.mk (e i) ⁻¹' t' i by ext u; simp,
            Measure.infinitePi_pi _ fun i _ ↦ (ht' i).preimage measurable_prodMk_left]]
        rw [lintegral_prod_eq_prod_lintegral_of_indepFun (μ := P_E) s
            (fun i (e : ℕ → ℝ≥0) ↦ Q (Prod.mk (e i) ⁻¹' t' i))
            ((iIndepFun_eval_infinitePi _).comp _ fun i ↦ measurable_measure_prodMk_left (ht' i))
            (fun i ↦ (measurable_measure_prodMk_left (ht' i)).comp (measurable_pi_apply i))]
        exact Finset.prod_congr rfl fun i hi ↦ by
          rw [(measurePreserving_eval_infinitePi _ i).lintegral_comp
            (measurable_measure_prodMk_left (ht' i))]
          simp only [t', hi, ↓reduceIte]
          exact (Measure.prod_apply (ht i hi)).symm
    have hmap : P_can.map (fun w ↦ (fun n ↦ (w n).1, fun n ↦ (w n).2)) = P_E.prod P_U := by
      rw [← hinv, Measure.map_map (h1m.prodMk h2m) hsplit]; exact Measure.map_id
    have hm1 : P_can.map (fun w n ↦ (w n).1) = P_E := by
      rw [show (fun w : ℕ → ℝ≥0 × ℝ ↦ fun n ↦ (w n).1) =
        Prod.fst ∘ fun w ↦ (fun n ↦ (w n).1, fun n ↦ (w n).2) from rfl,
        ← Measure.map_map measurable_fst (h1m.prodMk h2m), hmap, Measure.map_fst_prod]; simp
    have hm2 : P_can.map (fun w n ↦ (w n).2) = P_U := by
      rw [show (fun w : ℕ → ℝ≥0 × ℝ ↦ fun n ↦ (w n).2) =
        Prod.snd ∘ fun w ↦ (fun n ↦ (w n).1, fun n ↦ (w n).2) from rfl,
        ← Measure.map_map measurable_snd (h1m.prodMk h2m), hmap, Measure.map_snd_prod]; simp
    exact (indepFun_iff_map_prod_eq_prod_map_map h1m.aemeasurable h2m.aemeasurable).mpr
      (by rw [hmap, hm1, hm2])
  exact isPoissonRandomMeasure_markedRenewalArrival
    (fun n ↦ measurable_fst.comp (measurable_pi_apply n))
    (hEU_ind.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)) (hasLaw_eval_nnrealExp_prod Q)
    (fun n ↦ measurable_snd.comp (measurable_pi_apply n))
    (hEU_ind.comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd))
    (fun n ↦ ((⟨measurable_snd, by simp⟩ : MeasurePreserving Prod.snd
      ((nnrealExpMeasure 1).prod Q) Q).comp (measurePreserving_eval_infinitePi _ n)).hasLaw) hpair

private lemma identDistrib_firstOccurrence_markedRenewal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (ℝ≥0 × ℝ)} {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod Q)) :
    let P_can : Measure (ℕ → ℝ≥0 × ℝ) :=
      Measure.infinitePi fun _ : ℕ ↦ (nnrealExpMeasure 1).prod Q
    IdentDistrib
      (fun ω ↦ (((((N ω).map Prod.fst).occurrenceTime 0).toReal, (N ω).firstMark),
        (N ω).postFirstOccurrence))
      (fun w : ℕ → ℝ≥0 × ℝ ↦ ((((w 0).1 : ℝ), (w 0).2),
        markedRenewalArrivalMeasure (fun n w' ↦ (w' (n + 1)).1)
          (fun n w' ↦ (w' (n + 1)).2) w)) P P_can := by
  let := isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  let P_can := Measure.infinitePi fun _ : ℕ ↦ (nnrealExpMeasure 1).prod Q
  have hM_can := isPoissonRandomMeasure_canonicalMarked Q
  let Φ (μ : Measure (ℝ≥0 × ℝ)) :=
    (((((μ.map Prod.fst).occurrenceTime 0).toReal, μ.firstMark), postFirstOccurrenceMeas μ))
  have hid_m := (hN.identDistrib hM_can).comp <|
    ((((Measure.measurable_occurrenceTime 0).comp
      (Measure.measurable_map Prod.fst measurable_fst)).ennreal_toReal).prodMk
      Measure.measurable_firstMark).prodMk measurable_postFirstOccurrenceMeas
  have hfin_box (n : ℕ) : (nnvolume.prod Q) (Iic (n : ℝ≥0) ×ˢ univ) < ∞ := by
    rw [Measure.prod_prod, nnvolume_Iic, measure_univ, mul_one]; exact ENNReal.coe_lt_top
  have hae_N : (Φ ∘ N) =ᵐ[P] fun ω ↦
      (((((N ω).map Prod.fst).occurrenceTime 0).toReal, (N ω).firstMark),
        (N ω).postFirstOccurrence) := by
    filter_upwards [ae_all_iff.mpr fun n ↦ hN.ae_lt_top (measurableSet_Iic.prod MeasurableSet.univ)
      (hfin_box n)] with ω hω
    simp [Φ, postFirstOccurrenceMeas_eq hω]
  have hae_M : (Φ ∘ markedRenewalArrivalMeasure (fun k (w' : ℕ → ℝ≥0 × ℝ) ↦ (w' k).1)
      (fun k w' ↦ (w' k).2)) =ᵐ[P_can] fun w ↦ ((((w 0).1 : ℝ), (w 0).2),
        markedRenewalArrivalMeasure (fun n w' ↦ (w' (n + 1)).1)
          (fun n w' ↦ (w' (n + 1)).2) w) := by
    filter_upwards [ae_all_iff.mpr fun n ↦ hM_can.ae_lt_top
        (measurableSet_Iic.prod MeasurableSet.univ) (hfin_box n),
      ae_pos_of_hasLaw_expMeasure (hasLaw_eval_nnrealExp_prod Q 1)] with w hw hE1
    have hE1' : 0 < (fun k (w' : ℕ → ℝ≥0 × ℝ) ↦ (w' k).1) 1 w := by exact_mod_cast hE1
    simp only [Function.comp_apply, Φ, postFirstOccurrenceMeas_eq hw,
      Measure.postFirstOccurrence_markedRenewalArrivalMeasure
        (E := fun k (w' : ℕ → ℝ≥0 × ℝ) ↦ (w' k).1) (U := fun k w' ↦ (w' k).2) hE1',
      Measure.firstMark_markedRenewalArrivalMeasure
        (E := fun k (w' : ℕ → ℝ≥0 × ℝ) ↦ (w' k).1) (U := fun k w' ↦ (w' k).2) hE1',
      map_fst_markedRenewalArrivalMeasure, occurrenceTime_renewalArrivalMeasure, arrival_succ,
      arrival_zero, zero_add, ENNReal.coe_toReal]
  exact (IdentDistrib.of_ae_eq hid_m.aemeasurable_fst hae_N).symm.trans
    (hid_m.trans (IdentDistrib.of_ae_eq hid_m.aemeasurable_snd hae_M))

/-- **Joint law of the first occurrence time and mark.** For any Poisson random measure on
`ℝ≥0 × ℝ` with intensity `nnvolume.prod Q` (`[IsProbabilityMeasure Q]`), the first occurrence
time and its mark have exact joint law `(expMeasure 1).prod Q`. -/
theorem IsPoissonRandomMeasure.hasLaw_firstOccurrence_firstMark_prod
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ≥0 × ℝ)} {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod Q)) :
    HasLaw (fun ω ↦ ((((N ω).map Prod.fst).occurrenceTime 0).toReal, (N ω).firstMark))
      ((expMeasure 1).prod Q) P := by
  let := isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  have hm : Measurable (Prod.map NNReal.toReal (id : ℝ → ℝ)) :=
    (by fun_prop : Measurable NNReal.toReal).prodMap measurable_id
  have hmap : ((nnrealExpMeasure 1).prod Q).map (Prod.map NNReal.toReal (id : ℝ → ℝ)) =
      (expMeasure 1).prod Q := by
    rw [← Measure.map_prod_map _ _ (by fun_prop : Measurable NNReal.toReal) measurable_id,
      Measure.map_id, map_nnrealExpMeasure_toReal]
  exact ((identDistrib_firstOccurrence_markedRenewal hN).comp measurable_fst).symm.hasLaw
    (hmap ▸ (hasLaw_map (P := (nnrealExpMeasure 1).prod Q) hm.aemeasurable).fun_comp
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (nnrealExpMeasure 1).prod Q) 0).hasLaw)

/-- **Independence of the first occurrence and mark from the post-first-occurrence process.** -/
theorem IsPoissonRandomMeasure.indepFun_firstOccurrence_postFirstOccurrence
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ≥0 × ℝ)} {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod Q)) :
    IndepFun
      (fun ω ↦ ((((N ω).map Prod.fst).occurrenceTime 0).toReal, (N ω).firstMark))
      (fun ω ↦ (N ω).postFirstOccurrence) P := by
  let := hN.isProbabilityMeasure; let := isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  let P_can := Measure.infinitePi fun _ : ℕ ↦ (nnrealExpMeasure 1).prod Q
  have hid := identDistrib_firstOccurrence_markedRenewal hN
  have hid1 : IdentDistrib
      (fun ω ↦ ((((N ω).map Prod.fst).occurrenceTime 0).toReal, (N ω).firstMark))
      (fun w : ℕ → ℝ≥0 × ℝ ↦ (((w 0).1 : ℝ), (w 0).2)) P P_can := hid.comp measurable_fst
  have hid2 : IdentDistrib (fun ω ↦ (N ω).postFirstOccurrence)
      (fun w : ℕ → ℝ≥0 × ℝ ↦ markedRenewalArrivalMeasure (fun n w' ↦ (w' (n + 1)).1)
        (fun n w' ↦ (w' (n + 1)).2) w) P P_can := hid.comp measurable_snd
  rw [indepFun_iff_map_prod_eq_prod_map_map hid1.aemeasurable_fst hid2.aemeasurable_fst,
    hid.map_eq, hid1.map_eq, hid2.map_eq]
  have hind : IndepFun (fun w : ℕ → ℝ≥0 × ℝ ↦ w 0) (fun w n ↦ w (n + 1)) P_can :=
    (indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ (nnrealExpMeasure 1).prod Q)
      (S := {0}) (T := {n | 0 < n}) (disjoint_singleton_left.mpr (by simp))).comp
      (measurable_pi_apply (⟨0, rfl⟩ : ({0} : Set ℕ)))
      (measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (⟨n + 1, Nat.succ_pos n⟩ : {n | 0 < n}))
  exact (indepFun_iff_map_prod_eq_prod_map_map
    (((by fun_prop : Measurable NNReal.toReal).prodMap measurable_id).comp
      (measurable_pi_apply 0)).aemeasurable
    (measurable_markedRenewalArrivalMeasure
      (fun n ↦ measurable_fst.comp (measurable_pi_apply (n + 1)))
      (fun n ↦ measurable_snd.comp (measurable_pi_apply (n + 1)))).aemeasurable).mp <|
    (hind.comp ((by fun_prop : Measurable NNReal.toReal).prodMap measurable_id)
      (measurable_markedRenewalArrivalMeasure (fun n ↦ measurable_fst.comp (measurable_pi_apply n))
        (fun n ↦ measurable_snd.comp (measurable_pi_apply n)))).congr
      EventuallyEq.rfl (Eventually.of_forall fun w ↦ by
        simp [Function.comp_def, markedRenewalArrivalMeasure_def, arrival_def])

/-- **Renewal restart invariance.** The shifted post-first-occurrence measure has the same
distribution as `N`. -/
theorem IsPoissonRandomMeasure.identDistrib_postFirstOccurrence
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ≥0 × ℝ)} {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod Q)) :
    IdentDistrib (fun ω ↦ (N ω).postFirstOccurrence) N P P := by
  let := isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  let P_can := Measure.infinitePi fun _ : ℕ ↦ (nnrealExpMeasure 1).prod Q
  have hsh : MeasurePreserving (fun w : ℕ → ℝ≥0 × ℝ ↦ fun n ↦ w (n + 1)) P_can P_can :=
    ⟨measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (n + 1),
      Measure.map_infinitePi_infinitePi_of_inj fun _ _ h ↦ Nat.succ.inj h⟩
  have hM_m : Measurable (markedRenewalArrivalMeasure
      (fun n (w : ℕ → ℝ≥0 × ℝ) ↦ (w n).1) (fun n w ↦ (w n).2)) :=
    measurable_markedRenewalArrivalMeasure (fun n ↦ measurable_fst.comp (measurable_pi_apply n))
      (fun n ↦ measurable_snd.comp (measurable_pi_apply n))
  exact ((identDistrib_firstOccurrence_markedRenewal hN).comp measurable_snd).trans <|
    (show IdentDistrib
        (fun w : ℕ → ℝ≥0 × ℝ ↦ markedRenewalArrivalMeasure (fun n w' ↦ (w' (n + 1)).1)
          (fun n w' ↦ (w' (n + 1)).2) w)
        (markedRenewalArrivalMeasure (fun n (w : ℕ → ℝ≥0 × ℝ) ↦ (w n).1) (fun n w ↦ (w n).2))
        P_can P_can by
      rw [show (fun w : ℕ → ℝ≥0 × ℝ ↦ markedRenewalArrivalMeasure (fun n w' ↦ (w' (n + 1)).1)
            (fun n w' ↦ (w' (n + 1)).2) w) =
          markedRenewalArrivalMeasure (fun n (w' : ℕ → ℝ≥0 × ℝ) ↦ (w' n).1) (fun n w' ↦ (w' n).2) ∘
            (fun w n ↦ w (n + 1)) by funext w; simp [markedRenewalArrivalMeasure_def, arrival_def]]
      exact ⟨(hM_m.comp hsh.measurable).aemeasurable, hM_m.aemeasurable, by
        rw [← Measure.map_map hM_m hsh.measurable, hsh.map_eq]⟩).trans
      ((isPoissonRandomMeasure_canonicalMarked Q).identDistrib hN)

/-- **Symmetric radial exploration first-occurrence `(Exp(1), Unif(0, 1))` law.** -/
theorem IsPoissonRandomMeasure.hasLaw_symExplore_firstOccurrence_uniform
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure (ℝ × ℝ)} {Λ : Measure (ℝ × ℝ)}
    (hN : IsPoissonRandomMeasure P N Λ) {x₀ M : ℝ} {u : ℝ → ℝ}
    (hΛ : Λ.restrict (symStripRegion x₀ u M) =
      ((volume : Measure ℝ).prod volume).restrict (symStripRegion x₀ u M))
    (hu : Measurable u) (hle : ∀ x, u x ≤ M)
    (hpos : ∀ z > 0, 0 < (M - u (x₀ - z)) + (M - u (x₀ + z)))
    (hint : ∀ a b, IntervalIntegrable (fun x ↦ M - u x) volume a b)
    (htop : Tendsto (fun z ↦ ∫ x in (x₀ - z)..(x₀ + z), (M - u x)) atTop atTop) :
    let N_exp : Ω → Measure (ℝ≥0 × ℝ) :=
      fun ω ↦ ((N ω).restrict (symStripRegion x₀ u M)).map (symExploreMap x₀ u M)
    HasLaw (fun ω ↦ ((((N_exp ω).map Prod.fst).occurrenceTime 0).toReal, (N_exp ω).firstMark))
        ((expMeasure 1).prod (uniformMeasure 0 1)) P ∧
      IndepFun
        (fun ω ↦ ((((N_exp ω).map Prod.fst).occurrenceTime 0).toReal, (N_exp ω).firstMark))
        (fun ω ↦ (N_exp ω).postFirstOccurrence) P :=
  let hP := hN.map_symExploreMap_eq_prod hΛ hu hle hpos hint htop
  ⟨hP.hasLaw_firstOccurrence_firstMark_prod, hP.indepFun_firstOccurrence_postFirstOccurrence⟩

/-! ### Positive and negative witnesses -/

/-- Positive and negative membership witnesses for `stripRegion` and `symStripRegion`. -/
theorem witness_stripRegion_membership :
    (((1 : ℝ), (0 : ℝ)) ∈ stripRegion 0 (fun x ↦ if x = 0 then (0 : ℝ) else -1) 1 ∧
      ((1 : ℝ), (0 : ℝ)) ∈ symStripRegion 0 (fun x ↦ if x = 0 then (0 : ℝ) else -1) 1) ∧
    (((0 : ℝ), (0 : ℝ)) ∉ stripRegion 0 (fun x ↦ if x = 0 then (0 : ℝ) else -1) 1 ∧
      ((0 : ℝ), (0 : ℝ)) ∉ symStripRegion 0 (fun x ↦ if x = 0 then (0 : ℝ) else -1) 1) := by
  norm_num

/-- Active witness for `map_symExploreMap_eq_prod` on `u x = if x = 0 then 0 else -1`. -/
theorem witness_map_symExploreMap_eq_prod :
    (((volume : Measure ℝ).prod volume).restrict
        (symStripRegion 0 (fun x ↦ if x = 0 then (0 : ℝ) else -1) 1)).map
      (symExploreMap 0 (fun x ↦ if x = 0 then (0 : ℝ) else -1) 1) =
        nnvolume.prod (uniformMeasure 0 1) := by
  let u : ℝ → ℝ := fun x ↦ if x = 0 then 0 else -1
  have hu : Measurable u := Measurable.ite
    (measurableSet_eq_fun measurable_id measurable_const) measurable_const measurable_const
  have hae : (fun x : ℝ ↦ (1 : ℝ) - u x) =ᵐ[volume] fun _ ↦ (2 : ℝ) := by
    filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := (0 : ℝ)))] with x hx
    have hne : x ≠ 0 := hx; simp [u, hne]; norm_num
  refine map_symExploreMap_eq_prod hu (fun x ↦ by split_ifs <;> norm_num)
    (fun z hz ↦ by
      have h1 : 0 - z ≠ 0 := by linarith
      have h2 : 0 + z ≠ 0 := by linarith
      simp only [h1, h2, ↓reduceIte]; norm_num)
    (fun a b ↦ (intervalIntegrable_const (c := (2 : ℝ))).congr_ae (ae_restrict_of_ae hae.symm)) ?_
  exact (Tendsto.const_mul_atTop (r := (4 : ℝ)) (by norm_num) tendsto_id).congr fun z ↦ by
    rw [intervalIntegral.integral_congr_ae (hae.mono fun _ hx _ ↦ hx),
      intervalIntegral.integral_const, smul_eq_mul]; change 4 * z = _; ring

/-- Negative witness: for `u x = 1 - (1 + x ^ 2)⁻¹`, the restricted strip has finite measure `π`,
so its pushforward under `symExploreMap` cannot equal `nnvolume.prod (uniformMeasure 0 1)`. -/
theorem witness_map_symExploreMap_ne_prod_of_finiteArea :
    (((volume : Measure ℝ).prod volume).restrict
        (symStripRegion 0 (fun x ↦ 1 - (1 + x ^ 2)⁻¹) 1)).map
      (symExploreMap 0 (fun x ↦ 1 - (1 + x ^ 2)⁻¹) 1) ≠
        nnvolume.prod (uniformMeasure 0 1) := by
  let u : ℝ → ℝ := fun x ↦ 1 - (1 + x ^ 2)⁻¹
  have hu : Measurable u := by fun_prop
  have hcont : Continuous fun x : ℝ ↦ (1 : ℝ) - u x := by
    rw [show (fun x : ℝ ↦ (1 : ℝ) - u x) = fun x ↦ (1 + x ^ 2)⁻¹ by funext x; simp [u]]
    exact (continuous_const.add (continuous_pow 2)).inv₀ fun x ↦
      ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg x))
  have hm := measurable_symExploreMap (x₀ := 0) hu fun a b ↦ hcont.intervalIntegrable a b
  intro heq
  have huniv := congrArg (fun μ : Measure (ℝ≥0 × ℝ) ↦ μ univ) heq
  have hnn_top : nnvolume (univ : Set ℝ≥0) = ∞ := by
    rw [nnvolume_apply, show (((↑) : ℝ≥0 → ℝ) '' univ) = Ici (0 : ℝ) by ext x; simp]
    exact Real.volume_Ici
  rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ,
    ← univ_prod_univ, Measure.prod_prod, hnn_top, measure_univ, ENNReal.top_mul one_ne_zero]
    at huniv
  have hlt : ((volume : Measure ℝ).prod volume) (symStripRegion 0 u 1) < ∞ := by
    rw [Measure.prod_apply (measurableSet_symStripRegion hu)]
    refine (lintegral_mono (g := fun x ↦ ENNReal.ofReal (1 + x ^ 2)⁻¹) fun x ↦ ?_).trans_lt ?_
    · by_cases hx : x = 0
      · rw [show Prod.mk x ⁻¹' symStripRegion 0 u 1 = ∅ by ext t; simp [hx], measure_empty]
        exact zero_le
      · rw [show Prod.mk x ⁻¹' symStripRegion 0 u 1 = Ioc (u x) 1 by ext t; simp [hx],
          Real.volume_Ioc]; simp [u]
    · rw [← ofReal_integral_eq_lintegral_ofReal integrable_inv_one_add_sq
        (Eventually.of_forall fun _ ↦ inv_nonneg.mpr (by positivity))]
      exact ENNReal.ofReal_lt_top
  exact hlt.ne huniv

end TauCeti.Probability

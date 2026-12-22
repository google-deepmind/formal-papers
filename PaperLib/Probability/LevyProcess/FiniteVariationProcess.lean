module

public import PaperLib.Probability.LevyProcess.Basic
public import PaperLib.Probability.LevyProcess.TemperedStable
public import PaperLib.Probability.SkorokhodSpace.Oscillation
public import TauCeti.MeasureTheory.Measure.IntegerValued.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.PointProcess.Poisson.Law

/-!
# Canonical Finite-Variation Lévy Processes on Poisson Random Measure Space

Canonical construction and sample-path analysis of general two-sided finite-variation pure-jump
Lévy processes with deterministic linear drift and Borel jump-size masking on the Poisson random
measure space `Measure (ℝ × ℝ)`:
$$X_a^S(t, \omega) = a t + \int_{(0, t] \times (S \cap (0, \infty))} u \, \omega(ds, du) -
  \int_{(0, t] \times (S \cap (-\infty, 0))} (-u) \, \omega(ds, du).$$

## Main declarations

- `ProbabilityTheory.fvPrmIntensity`, `ProbabilityTheory.fvPrmLaw`,
  `ProbabilityTheory.isPoissonRandomMeasure_fvPrmLaw`:
  homogeneous space-time intensity `(volume.restrict (Ioi 0)).prod ν` and its Poisson law.
- `ProbabilityTheory.fvPrmGood`, `ProbabilityTheory.ae_fvPrmGood`,
  `ProbabilityTheory.fvPrmTimeSimple`, `ProbabilityTheory.ae_fvPrmTimeSimple`:
  Borel full-measure events for local absolute jump-sum finiteness, integrality, and absence of
  zero-size or simultaneous jumps.
- `ProbabilityTheory.fvPrmProcess`, `ProbabilityTheory.fvPrmProcess_add_disjoint`,
  `ProbabilityTheory.isCadlag_fvPrmProcess`, `ProbabilityTheory.isLevyProcess_fvPrmProcess`,
  `ProbabilityTheory.fvPrmD01`, `ProbabilityTheory.measurable_fvPrmD01`,
  `ProbabilityTheory.indepFun_fvPrmD01_of_disjoint`:
  càdlàg Lévy process property, Skorokhod $\mathcal{D}[0, 1]$ restriction, disjoint jump-band
  additivity, and independence of disjoint bands.
- `ProbabilityTheory.abs_fvPrmProcess_zero_le_lintegral`,
  `ProbabilityTheory.lintegral_abs_fvPrmProcess_zero_le`,
  `ProbabilityTheory.integrable_fvPrmProcess_zero`,
  `ProbabilityTheory.integral_abs_fvPrmProcess_zero_le`:
  first-moment $L^1$ bounds for driftless jump bands (including small jumps of any
  finite-variation Lévy measure).

## References

* Viktor Khamzin, Mikhail Lifshits, *Estimates of $mm$-entropy of a stable Lévy process*,
  arXiv:2605.28204 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open TauCeti.Probability (IsPoissonRandomMeasure)
open scoped ENNReal NNReal ProbabilityTheory Real Topology unitInterval

namespace ProbabilityTheory

/-! ### Space-time Poisson law and full-measure configuration events -/

section PrmSetup

/-- Space-time intensity `(volume.restrict (Ioi 0)).prod ν` for a two-sided Lévy measure `ν`. -/
def fvPrmIntensity (ν : Measure ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioi (0 : ℝ))).prod ν

theorem fvPrmIntensity_def (ν : Measure ℝ) :
    fvPrmIntensity ν = (volume.restrict (Ioi (0 : ℝ))).prod ν := rfl

instance instSigmaFiniteFvPrmIntensity (ν : Measure ℝ) [SigmaFinite ν] :
    SigmaFinite (fvPrmIntensity ν) := by
  rw [fvPrmIntensity_def]; infer_instance

/-- Canonical Poisson random measure law on `Measure (ℝ × ℝ)` associated with intensity
`(volume.restrict (Ioi 0)).prod ν`. -/
def fvPrmLaw (ν : Measure ℝ) [SigmaFinite ν] : Measure (Measure (ℝ × ℝ)) :=
  (fvPrmIntensity ν).poissonLaw

theorem fvPrmLaw_def (ν : Measure ℝ) [SigmaFinite ν] :
    fvPrmLaw ν = (fvPrmIntensity ν).poissonLaw := rfl

instance instIsProbabilityMeasureFvPrmLaw (ν : Measure ℝ) [SigmaFinite ν] :
    IsProbabilityMeasure (fvPrmLaw ν) := by
  rw [fvPrmLaw_def]; infer_instance

private lemma isPRM_poissonLaw {X : Type*} [MeasurableSpace X] (Λ : Measure X) [SigmaFinite Λ] :
    IsPoissonRandomMeasure Λ.poissonLaw id Λ :=
  TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional measurable_id
    fun _ hf ↦ Measure.laplaceFunctional_poissonLaw Λ hf

/-- Under `fvPrmLaw ν`, the identity coordinate map is a Poisson random measure with intensity
`fvPrmIntensity ν`. -/
theorem isPoissonRandomMeasure_fvPrmLaw (ν : Measure ℝ) [SigmaFinite ν] :
    IsPoissonRandomMeasure (fvPrmLaw ν) id (fvPrmIntensity ν) :=
  isPRM_poissonLaw (fvPrmIntensity ν)

private lemma measurable_prmAbsLinteg {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    Measurable (fun ω : Measure (ℝ × ℝ) ↦ ∫⁻ p in A, ENNReal.ofReal |p.2| ∂ω) := by
  have h := Measure.measurable_lintegral
    ((ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp measurable_snd)).indicator hA)
  convert h using 1; ext ω; exact (lintegral_indicator hA _).symm

private lemma measurable_prmPosLinteg {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    Measurable (fun ω : Measure (ℝ × ℝ) ↦ ∫⁻ p in A, ENNReal.ofReal p.2 ∂ω) := by
  have h := Measure.measurable_lintegral
    ((ENNReal.measurable_ofReal.comp measurable_snd).indicator hA)
  convert h using 1; ext ω; exact (lintegral_indicator hA _).symm

private lemma measurable_prmNegLinteg {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    Measurable (fun ω : Measure (ℝ × ℝ) ↦ ∫⁻ p in A, ENNReal.ofReal (-p.2) ∂ω) := by
  have h := Measure.measurable_lintegral
    ((ENNReal.measurable_ofReal.comp measurable_snd.neg).indicator hA)
  convert h using 1; ext ω; exact (lintegral_indicator hA _).symm

/-- Borel full-measure event on which positive and negative jump-size sums over `(0, n]` are
simultaneously finite. -/
def fvPrmGood (ω : Measure (ℝ × ℝ)) : Prop :=
  (∀ n : ℕ, ∫⁻ p in Ioc (0 : ℝ) n ×ˢ Ioi (0 : ℝ), ENNReal.ofReal p.2 ∂ω < ∞) ∧
  (∀ n : ℕ, ∫⁻ p in Ioc (0 : ℝ) n ×ˢ Iio (0 : ℝ), ENNReal.ofReal (-p.2) ∂ω < ∞)

theorem fvPrmGood_def (ω : Measure (ℝ × ℝ)) : fvPrmGood ω ↔
    (∀ n : ℕ, ∫⁻ p in Ioc (0 : ℝ) n ×ˢ Ioi (0 : ℝ), ENNReal.ofReal p.2 ∂ω < ∞) ∧
    (∀ n : ℕ, ∫⁻ p in Ioc (0 : ℝ) n ×ˢ Iio (0 : ℝ), ENNReal.ofReal (-p.2) ∂ω < ∞) := Iff.rfl

/-- `fvPrmGood` is a Borel measurable set in `Measure (ℝ × ℝ)`. -/
theorem measurableSet_fvPrmGood : MeasurableSet {ω : Measure (ℝ × ℝ) | fvPrmGood ω} := by
  rw [show {ω : Measure (ℝ × ℝ) | fvPrmGood ω} =
      (⋂ n : ℕ, {ω | ∫⁻ p in Ioc (0 : ℝ) n ×ˢ Ioi (0 : ℝ), ENNReal.ofReal p.2 ∂ω < ∞}) ∩
      (⋂ n : ℕ, {ω | ∫⁻ p in Ioc (0 : ℝ) n ×ˢ Iio (0 : ℝ), ENNReal.ofReal (-p.2) ∂ω < ∞}) by
    ext ω; simp [fvPrmGood_def]]
  exact (MeasurableSet.iInter fun n ↦ measurableSet_lt
      (measurable_prmPosLinteg (measurableSet_Ioc.prod measurableSet_Ioi)) measurable_const).inter
    (MeasurableSet.iInter fun n ↦ measurableSet_lt
      (measurable_prmNegLinteg (measurableSet_Ioc.prod measurableSet_Iio)) measurable_const)

/-- Restricting a `fvPrmGood` configuration to a subset preserves `fvPrmGood`. -/
theorem fvPrmGood.restrict {ω : Measure (ℝ × ℝ)} (hω : fvPrmGood ω) (B : Set (ℝ × ℝ)) :
    fvPrmGood (ω.restrict B) := by
  refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · rw [Measure.restrict_restrict (measurableSet_Ioc.prod measurableSet_Ioi)]
    exact (lintegral_mono_set inter_subset_left).trans_lt (hω.1 n)
  · rw [Measure.restrict_restrict (measurableSet_Ioc.prod measurableSet_Iio)]
    exact (lintegral_mono_set inter_subset_left).trans_lt (hω.2 n)

private lemma ae_lintegral_lt_top_of_fin_meas {Λ : Measure (ℝ × ℝ)} [SigmaFinite Λ]
    {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) (hΛ : Λ B < ∞) {f : ℝ × ℝ → ℝ} (hf : Measurable f)
    (_hnn : ∀ p ∈ B, 0 ≤ f p) : ∀ᵐ ω ∂Λ.poissonLaw, ∫⁻ p in B, ENNReal.ofReal (f p) ∂ω < ∞ := by
  let E : ℕ → Set (ℝ × ℝ) := fun k ↦ B ∩ {p | (k : ℝ) ≤ f p}
  have hEm (k : ℕ) : MeasurableSet (E k) := hB.inter (measurableSet_le measurable_const hf)
  have hE_anti : Antitone E := fun _ _ hij _ hx ↦
    ⟨hx.1, (Nat.cast_le.mpr hij).trans (show (_ : ℝ) ≤ f _ from hx.2)⟩
  have hE_empty : (⋂ k : ℕ, E k) = ∅ := Set.eq_empty_of_forall_notMem fun p hp ↦
    let ⟨k, hk⟩ := exists_nat_gt (f p); hk.not_ge (Set.mem_iInter.mp hp k).2
  have hprm := isPRM_poissonLaw Λ
  filter_upwards [hprm.ae_lt_top hB hΛ, ae_all_iff.mpr fun k : ℕ ↦
      hprm.ae_exists_eq_natCast (hEm k) ((measure_mono inter_subset_left).trans_lt hΛ)]
    with ω hωB hωE
  dsimp only [id_eq] at hωB hωE
  have htend : Tendsto (fun k ↦ ω (E k)) atTop (𝓝 0) := by
    simpa [hE_empty, Function.comp_def] using tendsto_measure_iInter_atTop
      (fun k ↦ (hEm k).nullMeasurableSet) hE_anti
      ⟨0, ((measure_mono inter_subset_left).trans_lt hωB).ne⟩
  obtain ⟨K, hK⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds zero_lt_one))
  obtain ⟨m, hm⟩ := hωE K
  have hEK0 : ω (E K) = 0 := by
    have hm0 : m = 0 := Nat.lt_one_iff.mp (by exact_mod_cast (hm ▸ hK K le_rfl : (m : ℝ≥0∞) < 1))
    simp [hm, hm0]
  have hle : ∫⁻ p in B, ENNReal.ofReal (f p) ∂ω ≤
      ∫⁻ p in B ∩ {p | f p < (K : ℝ)}, ENNReal.ofReal K ∂ω +
        ∫⁻ p in E K, ENNReal.ofReal (f p) ∂ω := by
    have hsplit : B ⊆ (B ∩ {p | f p < (K : ℝ)}) ∪ E K := fun p hp ↦
      (lt_or_ge (f p) K).imp (fun h ↦ ⟨hp, h⟩) (fun h ↦ ⟨hp, h⟩)
    refine (lintegral_mono_set hsplit).trans ((lintegral_union_le _ _ _).trans ?_)
    refine add_le_add ?_ le_rfl
    refine setLIntegral_mono' (hB.inter (measurableSet_lt hf measurable_const)) fun p hp ↦ ?_
    exact ENNReal.ofReal_le_ofReal hp.2.le
  refine hle.trans_lt (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
  · rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((measure_mono inter_subset_left).trans_lt hωB)
  · rw [Measure.restrict_eq_zero.mpr hEK0, lintegral_zero_measure]
    exact ENNReal.zero_lt_top

/-- Under `fvPrmLaw ν` for any finite-variation Lévy measure `ν`, `fvPrmGood` holds almost
surely. -/
theorem ae_fvPrmGood {ν : Measure ℝ} [SigmaFinite ν] (hν : IsFiniteVariationLevyMeasure ν) :
    ∀ᵐ ω ∂fvPrmLaw ν, fvPrmGood ω := by
  let Λ := fvPrmIntensity ν
  have hprm := isPRM_poissonLaw Λ
  have hpos_small (n : ℕ) :
      ∀ᵐ ω ∂fvPrmLaw ν, ∫⁻ p in Ioc (0 : ℝ) n ×ˢ Ioc (0 : ℝ) 1, ENNReal.ofReal p.2 ∂ω < ∞ := by
    refine ae_lt_top (measurable_prmPosLinteg (measurableSet_Ioc.prod measurableSet_Ioc)) ?_
    let g : ℝ × ℝ → ℝ≥0∞ :=
      (Ioc (0 : ℝ) n ×ˢ Ioc (0 : ℝ) 1).indicator (fun p ↦ ENNReal.ofReal p.2)
    have hg : Measurable g :=
      (ENNReal.measurable_ofReal.comp measurable_snd).indicator
        (measurableSet_Ioc.prod measurableSet_Ioc)
    rw [show (fun ω : Measure (ℝ × ℝ) ↦
          ∫⁻ p in Ioc (0 : ℝ) n ×ˢ Ioc (0 : ℝ) 1, ENNReal.ofReal p.2 ∂ω) =
        fun ω ↦ ∫⁻ p, g p ∂ω from funext fun ω ↦ (lintegral_indicator
          (measurableSet_Ioc.prod measurableSet_Ioc) _).symm,
      fvPrmLaw_def, ← Measure.lintegral_join hg.aemeasurable, Measure.join_poissonLaw,
      lintegral_indicator (measurableSet_Ioc.prod measurableSet_Ioc), fvPrmIntensity_def,
      ← Measure.prod_restrict,
      lintegral_prod (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2) (by fun_prop)]
    simp only [lintegral_const, Measure.restrict_apply_univ,
      Measure.restrict_apply measurableSet_Ioc,
      inter_eq_self_of_subset_left Ioc_subset_Ioi_self, Real.volume_Ioc, sub_zero]
    have hfin : ∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal x ∂ν < ∞ := by
      refine (lintegral_mono_ae (g := fun x ↦ ENNReal.ofReal (min ‖x‖ 1)) ?_).trans_lt
        ((setLIntegral_le_lintegral _ _).trans_lt hν.2)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [Real.norm_eq_abs, abs_of_pos hx.1, min_eq_left hx.2]
    exact (ENNReal.mul_lt_top hfin ENNReal.ofReal_lt_top).ne
  have hneg_small (n : ℕ) :
      ∀ᵐ ω ∂fvPrmLaw ν, ∫⁻ p in Ioc (0 : ℝ) n ×ˢ Ico (-1 : ℝ) 0, ENNReal.ofReal (-p.2) ∂ω < ∞ := by
    refine ae_lt_top (measurable_prmNegLinteg (measurableSet_Ioc.prod measurableSet_Ico)) ?_
    let g : ℝ × ℝ → ℝ≥0∞ :=
      (Ioc (0 : ℝ) n ×ˢ Ico (-1 : ℝ) 0).indicator (fun p ↦ ENNReal.ofReal (-p.2))
    have hg : Measurable g :=
      (ENNReal.measurable_ofReal.comp measurable_snd.neg).indicator
        (measurableSet_Ioc.prod measurableSet_Ico)
    rw [show (fun ω : Measure (ℝ × ℝ) ↦
          ∫⁻ p in Ioc (0 : ℝ) n ×ˢ Ico (-1 : ℝ) 0, ENNReal.ofReal (-p.2) ∂ω) =
        fun ω ↦ ∫⁻ p, g p ∂ω from funext fun ω ↦ (lintegral_indicator
          (measurableSet_Ioc.prod measurableSet_Ico) _).symm,
      fvPrmLaw_def, ← Measure.lintegral_join hg.aemeasurable, Measure.join_poissonLaw,
      lintegral_indicator (measurableSet_Ioc.prod measurableSet_Ico), fvPrmIntensity_def,
      ← Measure.prod_restrict,
      lintegral_prod (fun p : ℝ × ℝ ↦ ENNReal.ofReal (-p.2)) (by fun_prop)]
    simp only [lintegral_const, Measure.restrict_apply_univ,
      Measure.restrict_apply measurableSet_Ioc,
      inter_eq_self_of_subset_left Ioc_subset_Ioi_self, Real.volume_Ioc, sub_zero]
    have hfin : ∫⁻ x in Ico (-1 : ℝ) 0, ENNReal.ofReal (-x) ∂ν < ∞ := by
      refine (lintegral_mono_ae (g := fun x ↦ ENNReal.ofReal (min ‖x‖ 1)) ?_).trans_lt
        ((setLIntegral_le_lintegral _ _).trans_lt hν.2)
      filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
      rw [Real.norm_eq_abs, abs_of_neg hx.2, min_eq_left (by linarith [hx.1])]
    exact (ENNReal.mul_lt_top hfin ENNReal.ofReal_lt_top).ne
  have hpos_big (n : ℕ) :
      ∀ᵐ ω ∂fvPrmLaw ν, ∫⁻ p in Ioc (0 : ℝ) n ×ˢ Ioi (1 : ℝ), ENNReal.ofReal p.2 ∂ω < ∞ := by
    have hΛ : Λ (Ioc (0 : ℝ) n ×ˢ Ioi (1 : ℝ)) < ∞ := by
      rw [show Λ = (volume.restrict (Ioi (0 : ℝ))).prod ν from rfl, Measure.prod_prod,
        Measure.restrict_apply measurableSet_Ioc,
        inter_eq_self_of_subset_left Ioc_subset_Ioi_self, Real.volume_Ioc, sub_zero]
      have htail : ν (Ioi 1) < ∞ :=
        (measure_mono (show Ioi (1 : ℝ) ⊆ {x : ℝ | 1 ≤ ‖x‖} from fun x hx ↦ by
          change 1 ≤ ‖x‖; rw [Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hx)]; exact hx.le
        )).trans_lt (hν.1.measure_norm_ge_lt_top zero_lt_one)
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top htail
    exact ae_lintegral_lt_top_of_fin_meas (measurableSet_Ioc.prod measurableSet_Ioi) hΛ
      measurable_snd fun p hp ↦ (zero_lt_one.trans hp.2).le
  have hneg_big (n : ℕ) :
      ∀ᵐ ω ∂fvPrmLaw ν,
        ∫⁻ p in Ioc (0 : ℝ) n ×ˢ Iio (-1 : ℝ), ENNReal.ofReal (-p.2) ∂ω < ∞ := by
    have hΛ : Λ (Ioc (0 : ℝ) n ×ˢ Iio (-1 : ℝ)) < ∞ := by
      rw [show Λ = (volume.restrict (Ioi (0 : ℝ))).prod ν from rfl, Measure.prod_prod,
        Measure.restrict_apply measurableSet_Ioc,
        inter_eq_self_of_subset_left Ioc_subset_Ioi_self, Real.volume_Ioc, sub_zero]
      have htail : ν (Iio (-1)) < ∞ :=
        (measure_mono (show Iio (-1 : ℝ) ⊆ {x : ℝ | 1 ≤ ‖x‖} from fun x hx ↦ by
          change 1 ≤ ‖x‖; rw [Real.norm_eq_abs, abs_of_neg (by linarith [show x < -1 from hx])]
          linarith [show x < -1 from hx])).trans_lt (hν.1.measure_norm_ge_lt_top zero_lt_one)
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top htail
    exact ae_lintegral_lt_top_of_fin_meas (measurableSet_Ioc.prod measurableSet_Iio) hΛ
      measurable_snd.neg fun p hp ↦ by linarith [show p.2 < -1 from hp.2]
  simp_rw [fvPrmGood_def]
  rw [eventually_and, ae_all_iff, ae_all_iff]
  refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · filter_upwards [hpos_small n, hpos_big n] with ω hs hb
    have hunion : Ioc (0 : ℝ) n ×ˢ Ioi (0 : ℝ) =
        (Ioc (0 : ℝ) n ×ˢ Ioc (0 : ℝ) 1) ∪ (Ioc (0 : ℝ) n ×ˢ Ioi (1 : ℝ)) := by
      rw [← Set.prod_union, Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact (lintegral_mono_set hunion.subset).trans_lt
      ((lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hs, hb⟩))
  · filter_upwards [hneg_small n, hneg_big n] with ω hs hb
    have hunion : Ioc (0 : ℝ) n ×ˢ Iio (0 : ℝ) =
        (Ioc (0 : ℝ) n ×ˢ Ico (-1 : ℝ) 0) ∪ (Ioc (0 : ℝ) n ×ˢ Iio (-1 : ℝ)) := by
      rw [← Set.prod_union, union_comm, Iio_union_Ico_eq_Iio (by norm_num : (-1 : ℝ) ≤ 0)]
    exact (lintegral_mono_set hunion.subset).trans_lt
      ((lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hs, hb⟩))

/-- A good configuration assigns finite mass to `(0, t] × {u | r < |u|}` for every `t ≥ 0` and
`r > 0`. -/
theorem fvPrmGood.measure_abs_gt_lt_top {ω : Measure (ℝ × ℝ)} (hω : fvPrmGood ω)
    {t r : ℝ} (hr : 0 < r) : ω (Ioc (0 : ℝ) t ×ˢ {u : ℝ | r < |u|}) < ∞ := by
  obtain ⟨n, hn⟩ := exists_nat_ge t
  have hsub1 : Ioc (0 : ℝ) t ×ˢ {u : ℝ | r < u} ⊆ Ioc (0 : ℝ) n ×ˢ Ioi 0 := by
    rintro ⟨s, u⟩ ⟨hs, hu⟩
    exact ⟨⟨hs.1, hs.2.trans hn⟩, hr.trans hu⟩
  have hsub2 : Ioc (0 : ℝ) t ×ˢ {u : ℝ | u < -r} ⊆ Ioc (0 : ℝ) n ×ˢ Iio 0 := by
    rintro ⟨s, u⟩ ⟨hs, hu⟩
    exact ⟨⟨hs.1, hs.2.trans hn⟩, (show u < -r from hu).trans (neg_neg_iff_pos.mpr hr)⟩
  have hm1 : ENNReal.ofReal r * ω (Ioc 0 t ×ˢ {u : ℝ | r < u}) ≤
      ∫⁻ p in Ioc (0 : ℝ) n ×ˢ Ioi 0, ENNReal.ofReal p.2 ∂ω := by
    rw [← setLIntegral_const (Ioc (0 : ℝ) t ×ˢ {u : ℝ | r < u}) (ENNReal.ofReal r)]
    refine (setLIntegral_mono' (measurableSet_Ioc.prod (measurableSet_lt measurable_const
      measurable_id)) fun ⟨s, u⟩ hp ↦ ENNReal.ofReal_le_ofReal (show r < u from hp.2).le).trans
      (lintegral_mono_set hsub1)
  have hm2 : ENNReal.ofReal r * ω (Ioc 0 t ×ˢ {u : ℝ | u < -r}) ≤
      ∫⁻ p in Ioc (0 : ℝ) n ×ˢ Iio 0, ENNReal.ofReal (-p.2) ∂ω := by
    rw [← setLIntegral_const (Ioc (0 : ℝ) t ×ˢ {u : ℝ | u < -r}) (ENNReal.ofReal r)]
    refine (setLIntegral_mono' (measurableSet_Ioc.prod (measurableSet_lt measurable_id
      measurable_const)) fun ⟨s, u⟩ hp ↦
        ENNReal.ofReal_le_ofReal (by linarith [show u < -r from hp.2])).trans
      (lintegral_mono_set hsub2)
  have hrne : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hfin1 : ω (Ioc 0 t ×ˢ {u : ℝ | r < u}) < ∞ := by
    refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
    rw [htop, ENNReal.mul_top hrne] at hm1
    exact (hω.1 n).not_ge hm1
  have hfin2 : ω (Ioc 0 t ×ˢ {u : ℝ | u < -r}) < ∞ := by
    refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
    rw [htop, ENNReal.mul_top hrne] at hm2
    exact (hω.2 n).not_ge hm2
  have hunion : Ioc (0 : ℝ) t ×ˢ {u : ℝ | r < |u|} =
      (Ioc 0 t ×ˢ {u : ℝ | r < u}) ∪ (Ioc 0 t ×ˢ {u : ℝ | u < -r}) := by
    ext ⟨s, u⟩; simp only [mem_prod, mem_Ioc, mem_ofPred_eq, mem_union, lt_abs, lt_neg]; tauto
  rw [hunion]
  exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hfin1, hfin2⟩)

/-- A configuration `ω` is **time-simple** if it is integer-valued, puts zero mass at jump size
`0` on `(0, ∞)`, and has at most one nonzero jump at any positive time `t > 0`. -/
def fvPrmTimeSimple (ω : Measure (ℝ × ℝ)) : Prop :=
  ω.IsIntegerValued ∧ ω (Ioi (0 : ℝ) ×ˢ {0}) = 0 ∧
    ∀ t : ℝ, 0 < t → ω ({t} ×ˢ {u : ℝ | u ≠ 0}) ≤ 1

theorem fvPrmTimeSimple_def (ω : Measure (ℝ × ℝ)) : fvPrmTimeSimple ω ↔
    ω.IsIntegerValued ∧ ω (Ioi (0 : ℝ) ×ˢ {0}) = 0 ∧
      ∀ t : ℝ, 0 < t → ω ({t} ×ˢ {u : ℝ | u ≠ 0}) ≤ 1 := Iff.rfl

private lemma poissonMeasure_ge_two_le (r : ℝ≥0) :
    poissonMeasure r {k : ℕ | 2 ≤ k} ≤ ENNReal.ofReal ((r : ℝ) ^ 2) := by
  have hc : {k : ℕ | 2 ≤ k} = ({0, 1} : Set ℕ)ᶜ := by ext k; simp; omega
  rw [hc, measure_compl (by simp) (measure_ne_top _ _), measure_univ]
  have h01 : poissonMeasure r {0, 1} = poissonMeasure r {0} + poissonMeasure r {1} := by
    rw [← Set.singleton_union, measure_union (by simp) (by simp)]
  rw [h01, poissonMeasure_singleton, poissonMeasure_singleton]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one, pow_one,
    Nat.factorial_one]
  have h1 : 1 - (r : ℝ) ≤ Real.exp (-(r : ℝ)) := by linarith [Real.add_one_le_exp (-(r : ℝ))]
  have hle : 1 - (r : ℝ) ^ 2 ≤
      Real.exp (-(r : ℝ)) + Real.exp (-(r : ℝ)) * (r : ℝ) := by
    nlinarith [NNReal.coe_nonneg r]
  have hadd : ENNReal.ofReal (Real.exp (-(r : ℝ))) +
      ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ)) =
      ENNReal.ofReal (Real.exp (-(r : ℝ)) + Real.exp (-(r : ℝ)) * (r : ℝ)) :=
    (ENNReal.ofReal_add (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) r.val_nonneg)).symm
  rw [hadd, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Under `fvPrmLaw ν` for any Lévy measure `ν`, `fvPrmTimeSimple` holds almost surely. -/
theorem ae_fvPrmTimeSimple {ν : Measure ℝ} [SigmaFinite ν] (hν : IsLevyMeasure ν) :
    ∀ᵐ ω ∂fvPrmLaw ν, fvPrmTimeSimple ω := by
  let Λ := fvPrmIntensity ν
  have hprm := isPRM_poissonLaw Λ
  have hint : ∀ᵐ ω ∂fvPrmLaw ν, ω.IsIntegerValued := hprm.ae_isIntegerValued
  have hzero : ∀ᵐ ω ∂fvPrmLaw ν, ω (Ioi (0 : ℝ) ×ˢ {0}) = 0 := by
    have hΛ0 : Λ (Ioi (0 : ℝ) ×ˢ {0}) = 0 := by
      rw [show Λ = (volume.restrict (Ioi (0 : ℝ))).prod ν from rfl, Measure.prod_prod, hν.1,
        mul_zero]
    have hlaw := hprm.hasLaw (measurableSet_Ioi.prod (measurableSet_singleton 0))
      (hΛ0 ▸ ENNReal.zero_lt_top)
    rw [hΛ0, ENNReal.toNNReal_zero, TauCeti.Probability.poissonMeasure_zero,
      Measure.map_dirac' Measurable.of_discrete, Nat.cast_zero] at hlaw
    exact (ae_map_iff hlaw.aemeasurable (measurableSet_singleton 0)).mp
      (by rw [hlaw.map_eq]; simp)
  let A (k : ℕ) : Set ℝ := {u : ℝ | ((k : ℝ) + 1)⁻¹ ≤ |u|}
  have hA_meas (k : ℕ) : MeasurableSet (A k) :=
    measurableSet_le measurable_const continuous_abs.measurable
  let badCell (n k N j : ℕ) : Set (Measure (ℝ × ℝ)) :=
    {ω | 2 ≤ ω (Ioc ((j : ℝ) * n / N) (((j : ℝ) + 1) * n / N) ×ˢ A k)}
  let badUnion (n k N : ℕ) : Set (Measure (ℝ × ℝ)) := ⋃ j ∈ Finset.range N, badCell n k N j
  let bad (n k : ℕ) : Set (Measure (ℝ × ℝ)) := ⋂ N : ℕ, badUnion n k (N + 1)
  have hcell_meas (n k N j : ℕ) : MeasurableSet (badCell n k N j) :=
    measurableSet_le measurable_const
      (Measure.measurable_coe (measurableSet_Ioc.prod (hA_meas k)))
  have hbad_meas (n k : ℕ) : MeasurableSet (bad n k) :=
    MeasurableSet.iInter fun N ↦ Finset.measurableSet_biUnion _ fun j _ ↦ hcell_meas n k (N + 1) j
  have hbad_null (n k : ℕ) : fvPrmLaw ν (bad n k) = 0 := by
    let r : ℝ := (ν (A k)).toReal
    have hr_lt : ν (A k) < ∞ := hν.measure_norm_ge_lt_top (by positivity)
    have hlim : Tendsto (fun N : ℕ ↦ ENNReal.ofReal ((((n : ℝ) * r) ^ 2) / (N + 1 : ℝ)))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun N : ℕ ↦ (((n : ℝ) * r) ^ 2) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
    refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun N ↦ ?_) zero_le
    let M : ℕ := N + 1
    have hMpos : (0 : ℝ) < M := by positivity
    have hsub : bad n k ⊆ badUnion n k M := iInter_subset _ N
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    have hcell_le (j : ℕ) : fvPrmLaw ν (badCell n k M j) ≤
        ENNReal.ofReal ((((n : ℝ) * r) / M) ^ 2) := by
      let box : Set (ℝ × ℝ) := Ioc ((j : ℝ) * n / M) (((j : ℝ) + 1) * n / M) ×ˢ A k
      have hbox_m : MeasurableSet box := measurableSet_Ioc.prod (hA_meas k)
      have hbox_sub : Ioc ((j : ℝ) * n / M) (((j : ℝ) + 1) * n / M) ⊆ Ioi (0 : ℝ) :=
        fun x hx ↦ lt_of_le_of_lt (by positivity) hx.1
      have hlen : (((j : ℝ) + 1) * n / M) - ((j : ℝ) * n / M) = (n : ℝ) / M := by ring
      have hΛbox : Λ box = ENNReal.ofReal ((n : ℝ) / M) * ν (A k) := by
        rw [show Λ = (volume.restrict (Ioi (0 : ℝ))).prod ν from rfl, Measure.prod_prod,
          Measure.restrict_apply measurableSet_Ioc, inter_eq_self_of_subset_left hbox_sub,
          Real.volume_Ioc, hlen]
      have hΛfin : Λ box < ∞ := hΛbox ▸ ENNReal.mul_lt_top ENNReal.ofReal_lt_top hr_lt
      have hrate : ((Λ box).toNNReal : ℝ) = (n : ℝ) * r / M := by
        rw [ENNReal.coe_toNNReal_eq_toReal, hΛbox, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by positivity)]
        change (n : ℝ) / M * r = _; ring
      have hlaw := hprm.hasLaw hbox_m hΛfin
      dsimp only [id_eq] at hlaw
      rw [fvPrmLaw_def]
      change Λ.poissonLaw ((fun ω ↦ ω box) ⁻¹' Ici (2 : ℝ≥0∞)) ≤ _
      rw [← Measure.map_apply (Measure.measurable_coe hbox_m) measurableSet_Ici,
        hlaw.map_eq, Measure.map_apply Measurable.of_discrete measurableSet_Ici,
        show (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' Ici (2 : ℝ≥0∞) = {m : ℕ | 2 ≤ m} by ext m; simp]
      exact (poissonMeasure_ge_two_le (Λ box).toNNReal).trans_eq (by rw [hrate])
    calc ∑ j ∈ Finset.range M, fvPrmLaw ν (badCell n k M j)
        ≤ ∑ _ ∈ Finset.range M, ENNReal.ofReal ((((n : ℝ) * r) / M) ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ hcell_le j
      _ = (M : ℝ≥0∞) * ENNReal.ofReal ((((n : ℝ) * r) / M) ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal ((((n : ℝ) * r) ^ 2) / M) := by
          rw [← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_mul (Nat.cast_nonneg M)]
          congr 1; field_simp
      _ = ENNReal.ofReal ((((n : ℝ) * r) ^ 2) / (N + 1 : ℝ)) := by simp [M]
  have hsimple : ∀ᵐ ω ∂fvPrmLaw ν, ∀ t : ℝ, 0 < t → ω ({t} ×ˢ {u : ℝ | u ≠ 0}) ≤ 1 := by
    have hae : ∀ᵐ ω ∂fvPrmLaw ν, ∀ n k : ℕ, ω ∉ bad n k :=
      ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun k ↦ ae_iff.mpr (by simpa using hbad_null n k)
    filter_upwards [hae, hint] with ω hω hω_int t ht
    by_contra! hgt
    have ht_union : ({t} ×ˢ {u : ℝ | u ≠ 0}) = ⋃ k : ℕ, ({t} ×ˢ A k) := by
      ext ⟨s, u⟩; simp only [mem_prod, mem_singleton_iff, mem_ofPred_eq, mem_iUnion, A]
      exact ⟨fun ⟨hs, hu⟩ ↦ let ⟨k, hk⟩ := exists_nat_one_div_lt (abs_pos.mpr hu)
          ⟨k, hs, by simpa [one_div] using hk.le⟩,
        fun ⟨k, hs, hk⟩ ↦ ⟨hs, abs_pos.mp (lt_of_lt_of_le (by positivity) hk)⟩⟩
    have htend :
        Tendsto (fun k : ℕ ↦ ω ({t} ×ˢ A k)) atTop (𝓝 (ω ({t} ×ˢ {u : ℝ | u ≠ 0}))) := by
      rw [ht_union]
      exact tendsto_measure_iUnion_atTop fun m n hmn ↦
        Set.prod_mono Subset.rfl fun u (hu : _ ≤ |u|) ↦
          (inv_anti₀ (by positivity) (by gcongr)).trans hu
    obtain ⟨k, hk⟩ := (htend.eventually (lt_mem_nhds hgt)).exists
    obtain ⟨n, hn⟩ := exists_nat_ge t
    have hn_pos : 0 < (n : ℝ) := ht.trans_le hn
    refine hω n k (mem_iInter.mpr fun N ↦ ?_)
    let M : ℕ := N + 1
    have hMpos : (0 : ℝ) < M := by positivity
    let x : ℝ := t * M / n
    have hx_pos : 0 < x := by positivity
    have hx_le : x ≤ M := (div_le_iff₀ hn_pos).mpr (by nlinarith)
    let j : ℕ := if x = (⌊x⌋₊ : ℝ) then ⌊x⌋₊ - 1 else ⌊x⌋₊
    have hj_bounds : (j : ℝ) < x ∧ x ≤ (j : ℝ) + 1 := by
      dsimp only [j]; split_ifs with heq
      · have h1 : 1 ≤ ⌊x⌋₊ := Nat.floor_pos.mpr (by
          by_contra! hlt; have hf0 : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hlt
          rw [hf0, Nat.cast_zero] at heq; linarith)
        rw [Nat.cast_sub h1, Nat.cast_one]; constructor <;> linarith
      · exact ⟨lt_of_le_of_ne (Nat.floor_le hx_pos.le) (Ne.symm heq), (Nat.lt_floor_add_one x).le⟩
    have hj_lt : j < M := by exact_mod_cast (hj_bounds.1.trans_le hx_le : (j : ℝ) < (M : ℝ))
    have ht_mem : t ∈ Ioc ((j : ℝ) * n / M) (((j : ℝ) + 1) * n / M) := by
      refine ⟨(div_lt_iff₀ hMpos).mpr ?_, (le_div_iff₀ hMpos).mpr ?_⟩
      · exact (lt_div_iff₀ hn_pos).mp hj_bounds.1
      · exact (div_le_iff₀ hn_pos).mp hj_bounds.2
    let box : Set (ℝ × ℝ) := Ioc ((j : ℝ) * n / M) (((j : ℝ) + 1) * n / M) ×ˢ A k
    have hbox_m : MeasurableSet box := measurableSet_Ioc.prod (hA_meas k)
    have h1_lt : 1 < ω box :=
      hk.trans_le (measure_mono (Set.prod_mono (singleton_subset_iff.mpr ht_mem) Subset.rfl))
    have hlt2 : (2 : ℝ≥0∞) ≤ ω box := by
      rcases Measure.isIntegerValued_iff.mp hω_int box hbox_m with ⟨m, hm⟩ | htop
      · have hm1 : 1 < m := by exact_mod_cast (hm ▸ h1_lt : (1 : ℝ≥0∞) < (m : ℝ≥0∞))
        exact hm ▸ (by exact_mod_cast (show 2 ≤ m by omega) : (2 : ℝ≥0∞) ≤ (m : ℝ≥0∞))
      · exact htop ▸ le_top
    exact mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj_lt, hlt2⟩
  filter_upwards [hint, hzero, hsimple] with ω hi hz hs
  exact ⟨hi, hz, hs⟩

/-- Restricting a `fvPrmTimeSimple` configuration to a subset preserves `fvPrmTimeSimple`. -/
theorem fvPrmTimeSimple.restrict {ω : Measure (ℝ × ℝ)} (hω : fvPrmTimeSimple ω)
    (B : Set (ℝ × ℝ)) : fvPrmTimeSimple (ω.restrict B) :=
  ⟨hω.1.restrict, le_antisymm ((Measure.restrict_le_self _).trans_eq hω.2.1) zero_le,
    fun t ht ↦ (Measure.restrict_le_self _).trans (hω.2.2 t ht)⟩

end PrmSetup

/-! ### Canonical finite-variation PRM process, measurability, and càdlàg paths -/

section ProcessDefAndBasic

theorem fvPrmGood.pos_lintegral_lt_top {ω : Measure (ℝ × ℝ)} (hω : fvPrmGood ω)
    {S : Set ℝ} {t : ℝ} : ∫⁻ p in Ioc (0 : ℝ) t ×ˢ (S ∩ Ioi 0), ENNReal.ofReal p.2 ∂ω < ∞ := by
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact (lintegral_mono_set (Set.prod_mono (Ioc_subset_Ioc_right hn) inter_subset_right)).trans_lt
    (hω.1 n)

theorem fvPrmGood.neg_lintegral_lt_top {ω : Measure (ℝ × ℝ)} (hω : fvPrmGood ω)
    {S : Set ℝ} {t : ℝ} : ∫⁻ p in Ioc (0 : ℝ) t ×ˢ (S ∩ Iio 0), ENNReal.ofReal (-p.2) ∂ω < ∞ := by
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact (lintegral_mono_set (Set.prod_mono (Ioc_subset_Ioc_right hn) inter_subset_right)).trans_lt
    (hω.2 n)

/-- Canonical finite-variation pure-jump Lévy process with linear drift `a` and jump-size mask
`S` on the Poisson random measure space `Measure (ℝ × ℝ)`, vanishing off `MeasurableSet S`,
`0 ≤ t`, and `fvPrmGood ω` to guarantee unconditional measurability and càdlàg paths. -/
def fvPrmProcess (a : ℝ) (S : Set ℝ) (t : ℝ) (ω : Measure (ℝ × ℝ)) : ℝ :=
  if 0 ≤ t then
    {S' : Set ℝ | MeasurableSet S'}.indicator (fun _ ↦
      {ω' : Measure (ℝ × ℝ) | fvPrmGood ω'}.indicator (fun ω' ↦
        a * t + (∫⁻ p in Ioc (0 : ℝ) t ×ˢ (S ∩ Ioi 0), ENNReal.ofReal p.2 ∂ω').toReal -
          (∫⁻ p in Ioc (0 : ℝ) t ×ˢ (S ∩ Iio 0), ENNReal.ofReal (-p.2) ∂ω').toReal) ω) S
  else 0

theorem fvPrmProcess_def (a : ℝ) (S : Set ℝ) (t : ℝ) (ω : Measure (ℝ × ℝ)) :
    fvPrmProcess a S t ω =
      if 0 ≤ t then
        {S' : Set ℝ | MeasurableSet S'}.indicator (fun _ ↦
          {ω' : Measure (ℝ × ℝ) | fvPrmGood ω'}.indicator (fun ω' ↦
            a * t + (∫⁻ p in Ioc (0 : ℝ) t ×ˢ (S ∩ Ioi 0), ENNReal.ofReal p.2 ∂ω').toReal -
              (∫⁻ p in Ioc (0 : ℝ) t ×ˢ (S ∩ Iio 0), ENNReal.ofReal (-p.2) ∂ω').toReal) ω) S
      else 0 := rfl

@[simp, grind =]
theorem fvPrmProcess_of_nonpos (a : ℝ) (S : Set ℝ) {t : ℝ} (ht : t ≤ 0)
    (ω : Measure (ℝ × ℝ)) : fvPrmProcess a S t ω = 0 := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [fvPrmProcess_def, ite_eq_left le_rfl]
    by_cases hS : MeasurableSet S <;> by_cases hω : fvPrmGood ω <;> simp [hS, hω]
  · rw [fvPrmProcess_def, ite_eq_right (not_le.mpr hlt)]

theorem fvPrmProcess_zero (a : ℝ) (S : Set ℝ) (ω : Measure (ℝ × ℝ)) :
    fvPrmProcess a S 0 ω = 0 := fvPrmProcess_of_nonpos a S le_rfl ω

theorem fvPrmProcess_of_not_good (a : ℝ) (S : Set ℝ) (t : ℝ) {ω : Measure (ℝ × ℝ)}
    (hω : ¬ fvPrmGood ω) : fvPrmProcess a S t ω = 0 := by
  by_cases ht : 0 ≤ t <;> by_cases hS : MeasurableSet S <;> simp [fvPrmProcess_def, ht, hS, hω]

theorem fvPrmProcess_of_not_measurableSet (a : ℝ) {S : Set ℝ} (hS : ¬ MeasurableSet S)
    (t : ℝ) (ω : Measure (ℝ × ℝ)) : fvPrmProcess a S t ω = 0 := by
  by_cases ht : 0 ≤ t <;> by_cases hω : fvPrmGood ω <;> simp [fvPrmProcess_def, ht, hS, hω]

theorem fvPrmProcess_pos {a : ℝ} {S : Set ℝ} (hS : MeasurableSet S) {t : ℝ} (ht : 0 ≤ t)
    {ω : Measure (ℝ × ℝ)} (hω : fvPrmGood ω) :
    fvPrmProcess a S t ω =
      a * t + (∫⁻ p in Ioc (0 : ℝ) t ×ˢ (S ∩ Ioi 0), ENNReal.ofReal p.2 ∂ω).toReal -
        (∫⁻ p in Ioc (0 : ℝ) t ×ˢ (S ∩ Iio 0), ENNReal.ofReal (-p.2) ∂ω).toReal := by
  rw [fvPrmProcess_def, ite_eq_left ht, indicator_of_mem hS, indicator_of_mem hω]

/-- Additivity of `fvPrmProcess` over disjoint measurable jump-size bands. -/
theorem fvPrmProcess_add_disjoint (a₁ a₂ : ℝ) {S₁ S₂ : Set ℝ} (hS₁ : MeasurableSet S₁)
    (hS₂ : MeasurableSet S₂) (hdisj : Disjoint S₁ S₂) (t : ℝ) (ω : Measure (ℝ × ℝ)) :
    fvPrmProcess (a₁ + a₂) (S₁ ∪ S₂) t ω = fvPrmProcess a₁ S₁ t ω + fvPrmProcess a₂ S₂ t ω := by
  by_cases hcond : 0 ≤ t ∧ fvPrmGood ω
  · obtain ⟨ht, hω⟩ := hcond
    rw [fvPrmProcess_pos (hS₁.union hS₂) ht hω, fvPrmProcess_pos hS₁ ht hω,
      fvPrmProcess_pos hS₂ ht hω]
    have hpos_eq : Ioc (0 : ℝ) t ×ˢ ((S₁ ∪ S₂) ∩ Ioi 0) =
        (Ioc (0 : ℝ) t ×ˢ (S₁ ∩ Ioi 0)) ∪ (Ioc (0 : ℝ) t ×ˢ (S₂ ∩ Ioi 0)) := by
      rw [← Set.prod_union, union_inter_distrib_right]
    have hneg_eq : Ioc (0 : ℝ) t ×ˢ ((S₁ ∪ S₂) ∩ Iio 0) =
        (Ioc (0 : ℝ) t ×ˢ (S₁ ∩ Iio 0)) ∪ (Ioc (0 : ℝ) t ×ˢ (S₂ ∩ Iio 0)) := by
      rw [← Set.prod_union, union_inter_distrib_right]
    have hpos_disj :
        Disjoint (Ioc (0 : ℝ) t ×ˢ (S₁ ∩ Ioi 0)) (Ioc (0 : ℝ) t ×ˢ (S₂ ∩ Ioi 0)) :=
      Set.disjoint_prod.mpr (Or.inr ((hdisj.mono_left inter_subset_left).mono_right
        inter_subset_left))
    have hneg_disj :
        Disjoint (Ioc (0 : ℝ) t ×ˢ (S₁ ∩ Iio 0)) (Ioc (0 : ℝ) t ×ˢ (S₂ ∩ Iio 0)) :=
      Set.disjoint_prod.mpr (Or.inr ((hdisj.mono_left inter_subset_left).mono_right
        inter_subset_left))
    rw [hpos_eq, lintegral_union (measurableSet_Ioc.prod (hS₂.inter measurableSet_Ioi)) hpos_disj,
      ENNReal.toReal_add hω.pos_lintegral_lt_top.ne hω.pos_lintegral_lt_top.ne,
      hneg_eq, lintegral_union (measurableSet_Ioc.prod (hS₂.inter measurableSet_Iio)) hneg_disj,
      ENNReal.toReal_add hω.neg_lintegral_lt_top.ne hω.neg_lintegral_lt_top.ne]
    ring
  · rcases not_and_or.mp hcond with ht | hω
    · have htle : t ≤ 0 := (not_le.mp ht).le
      simp [fvPrmProcess_of_nonpos _ _ htle]
    · simp [fvPrmProcess_of_not_good _ _ _ hω]

/-- Decomposition of `fvPrmProcess a univ` into the jump bands `S` and `Sᶜ`. -/
theorem fvPrmProcess_eq_add_split (a : ℝ) {S : Set ℝ} (hS : MeasurableSet S) (t : ℝ)
    (ω : Measure (ℝ × ℝ)) :
    fvPrmProcess a Set.univ t ω = fvPrmProcess a S t ω + fvPrmProcess 0 Sᶜ t ω := by
  simpa [Set.union_compl_self, add_zero] using
    fvPrmProcess_add_disjoint a 0 hS hS.compl disjoint_compl_right t ω

/-- Spatial restriction on configuration space masks the jump-size set of `fvPrmProcess` on
`fvPrmGood` configurations. -/
theorem fvPrmProcess_restrict_space (a : ℝ) {S B : Set ℝ} (hS : MeasurableSet S)
    (hB : MeasurableSet B) (t : ℝ) {ω : Measure (ℝ × ℝ)} (hω : fvPrmGood ω) :
    fvPrmProcess a S t (ω.restrict (Set.univ ×ˢ B)) = fvPrmProcess a (S ∩ B) t ω := by
  by_cases ht : 0 ≤ t
  · rw [fvPrmProcess_pos hS ht (hω.restrict _), fvPrmProcess_pos (hS.inter hB) ht hω,
      Measure.restrict_restrict (measurableSet_Ioc.prod (hS.inter measurableSet_Ioi)),
      Measure.restrict_restrict (measurableSet_Ioc.prod (hS.inter measurableSet_Iio))]
    have hpos : (Ioc (0 : ℝ) t ×ˢ (S ∩ Ioi 0)) ∩ (Set.univ ×ˢ B) =
        Ioc (0 : ℝ) t ×ˢ ((S ∩ B) ∩ Ioi 0) := by ext ⟨s, u⟩; simp; tauto
    have hneg : (Ioc (0 : ℝ) t ×ˢ (S ∩ Iio 0)) ∩ (Set.univ ×ˢ B) =
        Ioc (0 : ℝ) t ×ˢ ((S ∩ B) ∩ Iio 0) := by ext ⟨s, u⟩; simp; tauto
    rw [hpos, hneg]
  · rw [fvPrmProcess_of_nonpos _ _ (not_le.mp ht).le,
      fvPrmProcess_of_nonpos _ _ (not_le.mp ht).le]

/-- Increment decomposition `X_a^S(t) - X_a^S(s)` on `(s, t]` via time-restricted configuration. -/
theorem fvPrmProcess_sub_eq_restrict_time (a : ℝ) {S : Set ℝ} (hS : MeasurableSet S)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {ω : Measure (ℝ × ℝ)} (hω : fvPrmGood ω) :
    fvPrmProcess a S t ω - fvPrmProcess a S s ω =
      a * (t - s) + fvPrmProcess 0 S t (ω.restrict (Ioc s t ×ˢ Set.univ)) := by
  have ht : 0 ≤ t := hs.trans hst
  rw [fvPrmProcess_pos hS ht hω, fvPrmProcess_pos hS hs hω,
    fvPrmProcess_pos hS ht (hω.restrict _), zero_mul, zero_add]
  have hsplit_pos : Ioc (0 : ℝ) t ×ˢ (S ∩ Ioi 0) =
      (Ioc (0 : ℝ) s ×ˢ (S ∩ Ioi 0)) ∪ (Ioc s t ×ˢ (S ∩ Ioi 0)) := by
    rw [← Set.union_prod, Ioc_union_Ioc_eq_Ioc hs hst]
  have hdisj_pos :
      Disjoint (Ioc (0 : ℝ) s ×ˢ (S ∩ Ioi 0)) (Ioc s t ×ˢ (S ∩ Ioi 0)) :=
    Set.disjoint_prod.mpr (Or.inl (disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1))
  have hsplit_neg : Ioc (0 : ℝ) t ×ˢ (S ∩ Iio 0) =
      (Ioc (0 : ℝ) s ×ˢ (S ∩ Iio 0)) ∪ (Ioc s t ×ˢ (S ∩ Iio 0)) := by
    rw [← Set.union_prod, Ioc_union_Ioc_eq_Ioc hs hst]
  have hdisj_neg :
      Disjoint (Ioc (0 : ℝ) s ×ˢ (S ∩ Iio 0)) (Ioc s t ×ˢ (S ∩ Iio 0)) :=
    Set.disjoint_prod.mpr (Or.inl (disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1))
  have hm_pos : MeasurableSet (Ioc s t ×ˢ (S ∩ Ioi 0)) :=
    measurableSet_Ioc.prod (hS.inter measurableSet_Ioi)
  have hm_neg : MeasurableSet (Ioc s t ×ˢ (S ∩ Iio 0)) :=
    measurableSet_Ioc.prod (hS.inter measurableSet_Iio)
  have hpos_eq :
      ∫⁻ p in Ioc (0 : ℝ) t ×ˢ (S ∩ Ioi 0), ENNReal.ofReal p.2 ∂ω =
        ∫⁻ p in Ioc (0 : ℝ) s ×ˢ (S ∩ Ioi 0), ENNReal.ofReal p.2 ∂ω +
          ∫⁻ p in Ioc s t ×ˢ (S ∩ Ioi 0), ENNReal.ofReal p.2 ∂ω := by
    rw [hsplit_pos, lintegral_union hm_pos hdisj_pos]
  have hneg_eq :
      ∫⁻ p in Ioc (0 : ℝ) t ×ˢ (S ∩ Iio 0), ENNReal.ofReal (-p.2) ∂ω =
        ∫⁻ p in Ioc (0 : ℝ) s ×ˢ (S ∩ Iio 0), ENNReal.ofReal (-p.2) ∂ω +
          ∫⁻ p in Ioc s t ×ˢ (S ∩ Iio 0), ENNReal.ofReal (-p.2) ∂ω := by
    rw [hsplit_neg, lintegral_union hm_neg hdisj_neg]
  have hres_pos :
      ∫⁻ p in Ioc (0 : ℝ) t ×ˢ (S ∩ Ioi 0), ENNReal.ofReal p.2 ∂(ω.restrict (Ioc s t ×ˢ Set.univ)) =
        ∫⁻ p in Ioc s t ×ˢ (S ∩ Ioi 0), ENNReal.ofReal p.2 ∂ω := by
    rw [Measure.restrict_restrict (measurableSet_Ioc.prod (hS.inter measurableSet_Ioi)),
      Set.prod_inter_prod, Set.inter_eq_right.mpr (Ioc_subset_Ioc_left hs), Set.inter_univ]
  have hres_neg :
      ∫⁻ p in Ioc (0 : ℝ) t ×ˢ (S ∩ Iio 0),
          ENNReal.ofReal (-p.2) ∂(ω.restrict (Ioc s t ×ˢ Set.univ)) =
        ∫⁻ p in Ioc s t ×ˢ (S ∩ Iio 0), ENNReal.ofReal (-p.2) ∂ω := by
    rw [Measure.restrict_restrict (measurableSet_Ioc.prod (hS.inter measurableSet_Iio)),
      Set.prod_inter_prod, Set.inter_eq_right.mpr (Ioc_subset_Ioc_left hs), Set.inter_univ]
  rw [hpos_eq, ENNReal.toReal_add (fun h ↦ hω.pos_lintegral_lt_top.ne (by rw [hpos_eq, h, top_add]))
      (fun h ↦ hω.pos_lintegral_lt_top.ne (by rw [hpos_eq, h, add_top])),
    hneg_eq, ENNReal.toReal_add (fun h ↦ hω.neg_lintegral_lt_top.ne (by rw [hneg_eq, h, top_add]))
      (fun h ↦ hω.neg_lintegral_lt_top.ne (by rw [hneg_eq, h, add_top])),
    hres_pos, hres_neg]
  ring

/-- Pointwise Giry measurability of `fvPrmProcess a S t`. -/
@[fun_prop]
theorem measurable_fvPrmProcess (a : ℝ) (S : Set ℝ) (t : ℝ) :
    Measurable (fvPrmProcess a S t) := by
  by_cases hcond : MeasurableSet S ∧ 0 ≤ t
  · obtain ⟨hS, ht⟩ := hcond
    have hpos := (measurable_prmPosLinteg (A := Ioc (0 : ℝ) t ×ˢ (S ∩ Ioi (0 : ℝ)))
      (measurableSet_Ioc.prod (hS.inter measurableSet_Ioi))).ennreal_toReal
    have hneg := (measurable_prmNegLinteg (A := Ioc (0 : ℝ) t ×ˢ (S ∩ Iio (0 : ℝ)))
      (measurableSet_Ioc.prod (hS.inter measurableSet_Iio))).ennreal_toReal
    have hf : Measurable (fun ω : Measure (ℝ × ℝ) ↦
        a * t + (∫⁻ p in Ioc (0 : ℝ) t ×ˢ (S ∩ Ioi 0), ENNReal.ofReal p.2 ∂ω).toReal -
          (∫⁻ p in Ioc (0 : ℝ) t ×ˢ (S ∩ Iio 0), ENNReal.ofReal (-p.2) ∂ω).toReal) :=
      (measurable_const.add hpos).sub hneg
    have hfv : fvPrmProcess a S t = {ω : Measure (ℝ × ℝ) | fvPrmGood ω}.indicator
        (fun ω ↦ a * t +
          (∫⁻ p in Ioc (0 : ℝ) t ×ˢ (S ∩ Ioi 0), ENNReal.ofReal p.2 ∂ω).toReal -
          (∫⁻ p in Ioc (0 : ℝ) t ×ˢ (S ∩ Iio 0), ENNReal.ofReal (-p.2) ∂ω).toReal) := by
      ext ω; rw [fvPrmProcess_def, ite_eq_left ht, indicator_of_mem hS]
    rw [hfv]
    exact hf.indicator measurableSet_fvPrmGood
  · convert measurable_const (a := (0 : ℝ)) using 1
    ext ω
    rcases not_and_or.mp hcond with hS | ht
    · exact fvPrmProcess_of_not_measurableSet a hS t ω
    · exact fvPrmProcess_of_nonpos a S (not_le.mp ht).le ω

private lemma isCadlag_lintegral_Ioc {ω : Measure (ℝ × ℝ)} {B : Set ℝ} (hB : MeasurableSet B)
    {g : ℝ × ℝ → ℝ≥0∞} (_hg : Measurable g)
    (hfin : ∀ n : ℕ, ∫⁻ p in Ioc (0 : ℝ) n ×ˢ B, g p ∂ω < ∞) :
    IsCadlag (fun t : ℝ≥0 ↦ (∫⁻ p in Ioc (0 : ℝ) (t : ℝ) ×ˢ B, g p ∂ω).toReal) := by
  let μ := ω.withDensity g
  have hμ (u : ℝ) : μ (Ioc (0 : ℝ) u ×ˢ B) = ∫⁻ p in Ioc (0 : ℝ) u ×ˢ B, g p ∂ω :=
    withDensity_apply g (measurableSet_Ioc.prod hB)
  have hμ_fin (u : ℝ) : μ (Ioc (0 : ℝ) u ×ˢ B) ≠ ∞ := by
    obtain ⟨n, hn⟩ := exists_nat_ge u
    rw [hμ]
    exact ((lintegral_mono_set (Set.prod_mono (Ioc_subset_Ioc_right hn) Subset.rfl)).trans_lt
      (hfin n)).ne
  have hmono : Monotone (fun t : ℝ≥0 ↦ (∫⁻ p in Ioc (0 : ℝ) (t : ℝ) ×ˢ B, g p ∂ω).toReal) := by
    intro s t hst
    dsimp only
    rw [← hμ s, ← hμ t]
    exact ENNReal.toReal_mono (hμ_fin t)
      (measure_mono (Set.prod_mono (Ioc_subset_Ioc_right hst) Subset.rfl))
  refine ⟨fun t ↦ ?_, fun t ↦ ⟨_, hmono.tendsto_nhdsLT t⟩⟩
  let A (k : ℕ) : Set (ℝ × ℝ) := Ioc (0 : ℝ) ((t : ℝ) + ((k : ℝ) + 1)⁻¹) ×ˢ B
  have hfin0 : μ (A 0) ≠ ∞ := hμ_fin _
  have hinter : ⋂ k : ℕ, A k = Ioc (0 : ℝ) (t : ℝ) ×ˢ B := by
    ext ⟨a, b⟩; simp only [A, mem_iInter, mem_prod, mem_Ioc]
    refine ⟨fun h ↦ ⟨⟨(h 0).1.1, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩, (h 0).2⟩, fun h k ↦
      ⟨⟨h.1.1, h.1.2.trans (by linarith [show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity])⟩, h.2⟩⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    linarith [(h k).1.2, show ((k : ℝ) + 1)⁻¹ < ε by simpa [one_div] using hk]
  have hlim_μ := tendsto_measure_iInter_atTop (μ := μ) (s := A)
    (fun _ ↦ (measurableSet_Ioc.prod hB).nullMeasurableSet)
    (fun _ _ hkl ↦ Set.prod_mono (Ioc_subset_Ioc_right (by gcongr)) Subset.rfl) ⟨0, hfin0⟩
  rw [hinter] at hlim_μ
  have hseq : Tendsto (fun k : ℕ ↦ (μ (A k)).toReal) atTop (𝓝 (μ (Ioc (0 : ℝ) t ×ˢ B)).toReal) :=
    (ENNReal.continuousAt_toReal (hμ_fin t)).tendsto.comp hlim_μ
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have ht_lt : a < (μ (Ioc (0 : ℝ) t ×ˢ B)).toReal := by rwa [hμ]
    filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
    have hle : (μ (Ioc (0 : ℝ) t ×ˢ B)).toReal ≤ (μ (Ioc (0 : ℝ) s ×ˢ B)).toReal :=
      ENNReal.toReal_mono (hμ_fin s)
        (measure_mono (Set.prod_mono (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hs.le))
          Subset.rfl))
    rw [← hμ]; exact ht_lt.trans_le hle
  · obtain ⟨k, hk⟩ := (hseq.eventually (gt_mem_nhds (by simpa [hμ] using hb))).exists
    filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right t
      (inv_pos.mpr (Nat.cast_add_one_pos k : (0 : ℝ≥0) < (k : ℝ≥0) + 1)))] with s hs
    have hle : (μ (Ioc (0 : ℝ) s ×ˢ B)).toReal ≤ (μ (A k)).toReal :=
      ENNReal.toReal_mono (hμ_fin _)
        (measure_mono (Set.prod_mono (Ioc_subset_Ioc_right (by exact_mod_cast hs.2.le))
          Subset.rfl))
    rw [← hμ]; exact hle.trans_lt hk

/-- Every path of `fvPrmProcess a S` is càdlàg on `[0, ∞)`. -/
theorem isCadlag_fvPrmProcess (a : ℝ) (S : Set ℝ) (ω : Measure (ℝ × ℝ)) :
    IsCadlag (fun t : ℝ≥0 ↦ fvPrmProcess a S (t : ℝ) ω) := by
  by_cases hcond : MeasurableSet S ∧ fvPrmGood ω
  · obtain ⟨hS, hω⟩ := hcond
    have hcad_drift : IsCadlag (fun t : ℝ≥0 ↦ a * (t : ℝ)) :=
      (continuous_const.mul NNReal.continuous_coe).isCadlag
    have hcad_pos := isCadlag_lintegral_Ioc (ω := ω) (hS.inter measurableSet_Ioi)
      (g := fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2) (ENNReal.measurable_ofReal.comp measurable_snd)
      fun n ↦ (lintegral_mono_set (Set.prod_mono Subset.rfl inter_subset_right)).trans_lt (hω.1 n)
    have hcad_neg := isCadlag_lintegral_Ioc (ω := ω) (hS.inter measurableSet_Iio)
      (g := fun p : ℝ × ℝ ↦ ENNReal.ofReal (-p.2))
      (ENNReal.measurable_ofReal.comp measurable_snd.neg) fun n ↦
        (lintegral_mono_set (Set.prod_mono Subset.rfl inter_subset_right)).trans_lt (hω.2 n)
    have heq : (fun t : ℝ≥0 ↦ fvPrmProcess a S (t : ℝ) ω) =
        fun t : ℝ≥0 ↦ a * (t : ℝ) +
          (∫⁻ p in Ioc (0 : ℝ) (t : ℝ) ×ˢ (S ∩ Ioi 0), ENNReal.ofReal p.2 ∂ω).toReal -
          (∫⁻ p in Ioc (0 : ℝ) (t : ℝ) ×ˢ (S ∩ Iio 0), ENNReal.ofReal (-p.2) ∂ω).toReal :=
      funext fun t ↦ fvPrmProcess_pos hS t.val_nonneg hω
    rw [heq]
    exact (hcad_drift.add hcad_pos).sub hcad_neg
  · convert IsCadlag.const (c := (0 : ℝ)) using 1
    ext t
    rcases not_and_or.mp hcond with hS | hω
    · exact fvPrmProcess_of_not_measurableSet a hS (t : ℝ) ω
    · exact fvPrmProcess_of_not_good a S (t : ℝ) hω

end ProcessDefAndBasic

/-! ### Lévy process property, Skorokhod restriction, and disjoint-band independence -/

section LevyAndIndep

private lemma cadlagOnIcc_of_isCadlag_nnreal {f : ℝ → ℝ}
    (hf : IsCadlag (fun t : ℝ≥0 ↦ f (t : ℝ))) : IsCadlagOnIcc (fun t : I ↦ f (t : ℝ)) := by
  let ι : I → ℝ≥0 := fun t ↦ ⟨(t : ℝ), t.property.1⟩
  have hι : Continuous ι := continuous_subtypeVal.nonnegMk _
  refine ⟨fun t _ ↦ (hf.isRightContinuous (ι t)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ι
        ((hι.tendsto t).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun _ h ↦ h)),
    fun t _ ↦ let ⟨L, hL⟩ := hf.tendsto_nhdsLT (ι t); ⟨L, hL.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ι
        ((hι.tendsto t).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun _ h ↦ h))⟩⟩

private lemma volume_restrict_Ioi_map_sub (s : ℝ) :
    (volume.restrict (Ioi s)).map (fun x ↦ x - s) = volume.restrict (Ioi (0 : ℝ)) := by
  ext U hU
  rw [Measure.map_apply (measurable_sub_const s) hU,
    Measure.restrict_apply ((measurable_sub_const s) hU), Measure.restrict_apply hU,
    show ((fun x ↦ x - s) ⁻¹' U) ∩ Ioi s = (fun x ↦ x - s) ⁻¹' (U ∩ Ioi 0) by ext x; simp]
  simpa only [sub_eq_add_neg] using
    (measurePreserving_add_right (volume : Measure ℝ) (-s)).measure_preimage
      (hU.inter measurableSet_Ioi).nullMeasurableSet

private lemma measurePreserving_shift_fvPrmIntensity (ν : Measure ℝ) [SigmaFinite ν] {s : ℝ}
    (hs : 0 ≤ s) :
    MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1 - s, p.2))
      ((fvPrmIntensity ν).restrict (Ioi s ×ˢ Set.univ)) (fvPrmIntensity ν) := by
  have hm : Measurable (fun p : ℝ × ℝ ↦ (p.1 - s, p.2)) :=
    (measurable_fst.sub_const s).prodMk measurable_snd
  refine ⟨hm, ?_⟩
  rw [fvPrmIntensity_def, ← Measure.prod_restrict, Measure.restrict_univ,
    Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_self_of_subset_left (Ioi_subset_Ioi hs)]
  have hprod : ((volume.restrict (Ioi s)).prod ν).map (Prod.map (fun x ↦ x - s) id) =
      ((volume.restrict (Ioi s)).map (fun x ↦ x - s)).prod (ν.map id) :=
    (Measure.map_prod_map (volume.restrict (Ioi s)) ν (measurable_sub_const s) measurable_id).symm
  rw [show (fun p : ℝ × ℝ ↦ (p.1 - s, p.2)) = Prod.map (fun x ↦ x - s) id from rfl, hprod,
    volume_restrict_Ioi_map_sub s, Measure.map_id, ← fvPrmIntensity_def]

private lemma measurable_restrict_set {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    Measurable fun ω : Measure (ℝ × ℝ) ↦ ω.restrict s :=
  Measure.measurable_measure.mpr fun A hA ↦ by
    simpa only [Measure.restrict_apply hA] using Measure.measurable_coe (hA.inter hs)

/-- For any finite-variation Lévy measure `ν`, measurable jump-size set `S`, and linear drift
`a`, `fvPrmProcess a S` is a càdlàg Lévy process under `fvPrmLaw ν`. -/
theorem isLevyProcess_fvPrmProcess {ν : Measure ℝ} [SigmaFinite ν]
    (hν : IsFiniteVariationLevyMeasure ν) (a : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    IsLevyProcess (fvPrmLaw ν) (fvPrmProcess a S) := by
  let P := fvPrmLaw ν
  let X := fvPrmProcess a S
  have hindep : HasIndepIncrements (fun t : ℝ≥0 ↦ X t) P := by
    intro n t ht
    have hdisj : Pairwise (Disjoint on fun i : Fin n ↦
        Ioc (t i.castSucc : ℝ) (t i.succ : ℝ) ×ˢ (Set.univ : Set ℝ)) := fun i j hij ↦ by
      wlog hlt : i < j generalizing i j
      · exact (this j i hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
      exact Set.disjoint_prod.mpr (Or.inl (disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge
        (h1.2.trans (NNReal.coe_le_coe.mpr (ht (Fin.succ_le_castSucc_iff.mpr hlt)))) h2.1))
    have hres := (isPRM_poissonLaw (fvPrmIntensity ν)).iIndepFun_restrict
      (fun _ ↦ measurableSet_Ioc.prod .univ) hdisj
    let φ (i : Fin n) (μ : Measure (ℝ × ℝ)) : ℝ :=
      a * ((t i.succ : ℝ) - (t i.castSucc : ℝ)) + fvPrmProcess 0 S (t i.succ : ℝ) μ
    have hφm (i : Fin n) : Measurable (φ i) :=
      measurable_const.add (measurable_fvPrmProcess 0 S _)
    refine (hres.comp φ hφm).congr fun i ↦ ?_
    filter_upwards [ae_fvPrmGood hν] with ω hω
    exact (fvPrmProcess_sub_eq_restrict_time a hS (t i.castSucc).val_nonneg
      (NNReal.coe_le_coe.mpr (ht (Fin.castSucc_le_succ i))) hω).symm
  have hstat : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
      P.map (fun ω ↦ X t ω - X s ω) = P.map (X (t - s)) := by
    intro s t hs hst
    let shift : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 - s, p.2)
    have hmp := measurePreserving_shift_fvPrmIntensity ν hs
    let N : Measure (ℝ × ℝ) → Measure (ℝ × ℝ) := fun ω ↦
      (ω.restrict (Ioi s ×ˢ Set.univ)).map shift
    have hNm : Measurable N :=
      (Measure.measurable_map shift hmp.measurable).comp
        (measurable_restrict_set (measurableSet_Ioi.prod .univ))
    have hPRM_N : IsPoissonRandomMeasure P N (fvPrmIntensity ν) := by
      have h1 := ((isPRM_poissonLaw (fvPrmIntensity ν)).restrict (s := Ioi s ×ˢ Set.univ)
        (measurableSet_Ioi.prod .univ)).map hmp.measurable
      simpa only [N, shift, P, id_eq, hmp.map_eq, ← fvPrmLaw_def] using h1
    have hmap_N : P.map N = P :=
      (hPRM_N.identDistrib (isPRM_poissonLaw _)).map_eq.trans
        (by simp only [Measure.map_id, P, fvPrmLaw_def])
    have hae_N : ∀ᵐ ω ∂P, fvPrmGood (N ω) :=
      (ae_map_iff hNm.aemeasurable measurableSet_fvPrmGood).mp
        (by rw [hmap_N]; exact ae_fvPrmGood hν)
    have hae_eq : (fun ω ↦ X t ω - X s ω) =ᵐ[P] (fun ω ↦ X (t - s) (N ω)) := by
      filter_upwards [ae_fvPrmGood hν, hae_N] with ω hω hωN
      dsimp only [X]
      rw [fvPrmProcess_sub_eq_restrict_time a hS hs hst hω,
        fvPrmProcess_pos hS (sub_nonneg.mpr hst) hωN, fvPrmProcess_pos hS (hs.trans hst)
          (hω.restrict _), zero_mul, zero_add]
      have hpos :
          ∫⁻ p in Ioc (0 : ℝ) (t - s) ×ˢ (S ∩ Ioi 0), ENNReal.ofReal p.2 ∂(N ω) =
            ∫⁻ p in Ioc 0 t ×ˢ (S ∩ Ioi 0),
              ENNReal.ofReal p.2 ∂(ω.restrict (Ioc s t ×ˢ Set.univ)) := by
        dsimp only [N]
        rw [setLIntegral_map (measurableSet_Ioc.prod (hS.inter measurableSet_Ioi))
            (by fun_prop) hmp.measurable,
          Measure.restrict_restrict (measurableSet_Ioc.prod (hS.inter measurableSet_Ioi)),
          Set.prod_inter_prod, Set.inter_univ, Set.inter_eq_right.mpr (Ioc_subset_Ioc_left hs),
          Measure.restrict_restrict
            ((measurableSet_Ioc.prod (hS.inter measurableSet_Ioi)).preimage hmp.measurable)]
        congr 2; ext ⟨r, u⟩
        simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Ioc, mem_Ioi, mem_univ, and_true]
        constructor
        · rintro ⟨⟨⟨hr1, hr2⟩, hu⟩, hrs⟩; exact ⟨⟨hrs, by linarith⟩, hu⟩
        · rintro ⟨⟨hr1, hr2⟩, hu⟩; exact ⟨⟨⟨by linarith, by linarith⟩, hu⟩, hr1⟩
      have hneg :
          ∫⁻ p in Ioc (0 : ℝ) (t - s) ×ˢ (S ∩ Iio 0), ENNReal.ofReal (-p.2) ∂(N ω) =
            ∫⁻ p in Ioc 0 t ×ˢ (S ∩ Iio 0),
              ENNReal.ofReal (-p.2) ∂(ω.restrict (Ioc s t ×ˢ Set.univ)) := by
        dsimp only [N]
        rw [setLIntegral_map (measurableSet_Ioc.prod (hS.inter measurableSet_Iio))
            (by fun_prop) hmp.measurable,
          Measure.restrict_restrict (measurableSet_Ioc.prod (hS.inter measurableSet_Iio)),
          Set.prod_inter_prod, Set.inter_univ, Set.inter_eq_right.mpr (Ioc_subset_Ioc_left hs),
          Measure.restrict_restrict
            ((measurableSet_Ioc.prod (hS.inter measurableSet_Iio)).preimage hmp.measurable)]
        congr 2; ext ⟨r, u⟩
        simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Ioc, mem_Iio, mem_univ, and_true]
        constructor
        · rintro ⟨⟨⟨hr1, hr2⟩, hu⟩, hrs⟩; exact ⟨⟨hrs, by linarith⟩, hu⟩
        · rintro ⟨⟨hr1, hr2⟩, hu⟩; exact ⟨⟨⟨by linarith, by linarith⟩, hu⟩, hr1⟩
      rw [hpos, hneg]; ring
    rw [Measure.map_congr hae_eq]
    dsimp only [X]
    rw [show (fun ω ↦ fvPrmProcess a S (t - s) (N ω)) = fvPrmProcess a S (t - s) ∘ N from rfl,
      ← Measure.map_map (measurable_fvPrmProcess a S (t - s)) hNm, hmap_N]
  have hcont : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃ε : ℝ⦄, 0 < ε →
      Tendsto (fun s ↦ P {ω | ε < ‖X s ω - X t ω‖}) (𝓝[Ici 0] t) (𝓝 0) := by
    intro t ht ε hε
    have hmX (u : ℝ) : Measurable (X u) := measurable_fvPrmProcess a S u
    have hzero_lim : Tendsto (fun h : ℝ ↦ P {ω | ε < |X h ω|}) (𝓝[≥] 0) (𝓝 0) := by
      refine tendsto_of_seq_tendsto fun u hu ↦ ?_
      have hunn : ∀ᶠ n in atTop, 0 ≤ u n := (tendsto_nhdsWithin_iff.mp hu).2
      let f (n : ℕ) (ω : Measure (ℝ × ℝ)) : ℝ≥0∞ := ({ω | ε < |X (u n) ω|}).indicator 1 ω
      have hEm (n : ℕ) : MeasurableSet {ω | ε < |X (u n) ω|} :=
        measurableSet_lt measurable_const (continuous_abs.measurable.comp (hmX (u n)))
      have hf_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (𝓝 0) := ae_of_all _ fun ω ↦ by
        have hrc' : Tendsto (fun r : ℝ≥0 ↦ X (r : ℝ) ω) (𝓝[≥] 0) (𝓝 0) := by
          simpa [X, fvPrmProcess_zero] using (continuousWithinAt_Ioi_iff_Ici.mp
            ((isCadlag_fvPrmProcess a S ω).isRightContinuous 0)).tendsto
        have hmax : Tendsto (fun n ↦ max (u n) 0) atTop (𝓝 (0 : ℝ)) := by
          simpa using (hu.mono_right nhdsWithin_le_nhds).max (tendsto_const_nhds (x := (0 : ℝ)))
        have h1 : Tendsto (fun n ↦ (⟨max (u n) 0, le_max_right _ _⟩ : ℝ≥0)) atTop (𝓝[≥] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (NNReal.tendsto_coe.mp hmax)
            (.of_forall fun _ ↦ NNReal.coe_nonneg _)
        have htend : Tendsto (fun n ↦ X (u n) ω) atTop (𝓝 0) := (hrc'.comp h1).congr'
          (hunn.mono fun n hn ↦ by change X (max (u n) 0) ω = _; rw [max_eq_left hn])
        have hev : ∀ᶠ n in atTop, |X (u n) ω| < ε :=
          ((continuous_abs.tendsto 0).comp htend).eventually
            (by simpa [abs_zero] using (show ∀ᶠ y in 𝓝 (0 : ℝ), y < ε from Iio_mem_nhds hε))
        exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ by simp [f, not_lt_of_ge hn.le])
      have hdom := tendsto_lintegral_of_dominated_convergence (μ := P) (F := f) (f := fun _ ↦ 0)
        (bound := fun _ ↦ 1) (fun n ↦ measurable_const.indicator (hEm n))
        (fun n ↦ ae_of_all _ fun ω ↦ by by_cases h : ε < |X (u n) ω| <;> simp [f, h])
        (by simp) hf_lim
      rw [lintegral_zero] at hdom; exact hdom.congr fun n ↦ lintegral_indicator_one (hEm n)
    have habs_tend : Tendsto (fun s : ℝ ↦ |s - t|) (𝓝[Ici 0] t) (𝓝[≥] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa [sub_self, abs_zero] using
          ((continuous_sub_right t).abs.tendsto t).mono_left nhdsWithin_le_nhds)
        (.of_forall fun _ ↦ abs_nonneg _)
    have hstep {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) :
        P {ω | ε < |X (d - c) ω|} = P {ω | ε < |X d ω - X c ω|} := by
      have hU : MeasurableSet {x : ℝ | ε < |x|} :=
        measurableSet_lt measurable_const continuous_abs.measurable
      have hmsub : Measurable (fun ω ↦ X d ω - X c ω) := (hmX d).sub (hmX c)
      have h1 := congrArg (fun μ : Measure ℝ ↦ μ {x | ε < |x|}) (hstat hc hcd)
      rw [Measure.map_apply hmsub hU, Measure.map_apply (hmX (d - c)) hU] at h1; exact h1.symm
    refine (hzero_lim.comp habs_tend).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 ≤ s)
    change P {ω | ε < |X |s - t| ω|} = P {ω | ε < |X s ω - X t ω|}
    rcases le_total t s with hts | hst
    · rw [abs_of_nonneg (sub_nonneg.mpr hts)]; exact hstep ht hts
    · rw [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]; simpa only [abs_sub_comm] using hstep hs hst
  exact ⟨⟨inferInstance, fun t _ ↦ measurable_fvPrmProcess a S t,
      ae_of_all _ (fvPrmProcess_zero a S), hindep, hstat, hcont⟩,
    isCadlag_fvPrmProcess a S, fvPrmProcess_zero a S⟩

/-- Restriction of `fvPrmProcess a S` to `[0, 1]` satisfies `IsCadlagOnIcc`. -/
theorem isCadlagOnIcc_fvPrmProcess (a : ℝ) (S : Set ℝ) (ω : Measure (ℝ × ℝ)) :
    IsCadlagOnIcc (fun t : I ↦ fvPrmProcess a S (t : ℝ) ω) :=
  cadlagOnIcc_of_isCadlag_nnreal (f := fun r ↦ fvPrmProcess a S r ω)
    (isCadlag_fvPrmProcess a S ω)

/-- Restriction of `fvPrmProcess a S` to the unit interval `[0, 1]` as a `SkorokhodD01`. -/
def fvPrmD01 (a : ℝ) (S : Set ℝ) (ω : Measure (ℝ × ℝ)) : SkorokhodD01 :=
  ⟨fun t : I ↦ fvPrmProcess a S (t : ℝ) ω, isCadlagOnIcc_fvPrmProcess a S ω⟩

theorem fvPrmD01_def (a : ℝ) (S : Set ℝ) (ω : Measure (ℝ × ℝ)) :
    fvPrmD01 a S ω =
      ⟨fun t : I ↦ fvPrmProcess a S (t : ℝ) ω, isCadlagOnIcc_fvPrmProcess a S ω⟩ := rfl

@[simp, grind =]
theorem fvPrmD01_apply (a : ℝ) (S : Set ℝ) (ω : Measure (ℝ × ℝ)) (t : I) :
    fvPrmD01 a S ω t = fvPrmProcess a S (t : ℝ) ω := rfl

theorem fvPrmD01_zero (a : ℝ) (S : Set ℝ) (ω : Measure (ℝ × ℝ)) :
    fvPrmD01 a S ω 0 = 0 := fvPrmProcess_zero a S ω

/-- Additivity of `fvPrmD01` over disjoint measurable jump-size bands. -/
theorem fvPrmD01_add_disjoint (a₁ a₂ : ℝ) {S₁ S₂ : Set ℝ} (hS₁ : MeasurableSet S₁)
    (hS₂ : MeasurableSet S₂) (hdisj : Disjoint S₁ S₂) (ω : Measure (ℝ × ℝ)) :
    fvPrmD01 (a₁ + a₂) (S₁ ∪ S₂) ω = fvPrmD01 a₁ S₁ ω + fvPrmD01 a₂ S₂ ω := by
  ext t; exact fvPrmProcess_add_disjoint a₁ a₂ hS₁ hS₂ hdisj t.val ω

/-- Decomposition of `fvPrmD01 a univ` into the jump bands `S` and `Sᶜ`. -/
theorem fvPrmD01_eq_add_split (a : ℝ) {S : Set ℝ} (hS : MeasurableSet S)
    (ω : Measure (ℝ × ℝ)) : fvPrmD01 a Set.univ ω = fvPrmD01 a S ω + fvPrmD01 0 Sᶜ ω := by
  ext t; exact fvPrmProcess_eq_add_split a hS t.val ω

/-- Borel measurability of `fvPrmD01 a S` into `SkorokhodD01`. -/
@[fun_prop]
theorem measurable_fvPrmD01 (a : ℝ) (S : Set ℝ) : Measurable (fvPrmD01 a S) :=
  SkorokhodD01.measurable_of_eval fun t ↦ by
    simpa only [fvPrmD01_apply] using measurable_fvPrmProcess a S (t : ℝ)

/-- Independence of `fvPrmD01` across disjoint measurable jump-size bands under `fvPrmLaw ν`. -/
theorem indepFun_fvPrmD01_of_disjoint {ν : Measure ℝ} [SigmaFinite ν]
    (hν : IsFiniteVariationLevyMeasure ν) (a₁ a₂ : ℝ) {S₁ S₂ : Set ℝ}
    (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂) (hdisj : Disjoint S₁ S₂) :
    IndepFun (fvPrmD01 a₁ S₁) (fvPrmD01 a₂ S₂) (fvPrmLaw ν) := by
  have hdisj_prod : Disjoint ((Set.univ : Set ℝ) ×ˢ S₁) ((Set.univ : Set ℝ) ×ˢ S₂) :=
    Set.disjoint_prod.mpr (Or.inr hdisj)
  have hind := (isPRM_poissonLaw (fvPrmIntensity ν)).indepFun_restrict
    (MeasurableSet.univ.prod hS₁) (MeasurableSet.univ.prod hS₂) hdisj_prod
  refine (hind.comp (measurable_fvPrmD01 a₁ S₁) (measurable_fvPrmD01 a₂ S₂)).congr ?_ ?_
  · filter_upwards [ae_fvPrmGood hν] with ω hω
    ext t; simp [fvPrmProcess_restrict_space a₁ hS₁ hS₁ t.val hω]
  · filter_upwards [ae_fvPrmGood hν] with ω hω
    ext t; simp [fvPrmProcess_restrict_space a₂ hS₂ hS₂ t.val hω]

end LevyAndIndep

/-! ### First-moment $L^1$ bounds for driftless jump bands -/

section L1Bounds

/-- Pathwise $L^1$ domination of a driftless jump band `fvPrmProcess 0 S t ω` by the space-time
Poisson integral of `|u|`. -/
theorem abs_fvPrmProcess_zero_le_lintegral {S : Set ℝ} (hS : MeasurableSet S) {t : ℝ} (ht : 0 ≤ t)
    (ω : Measure (ℝ × ℝ)) :
    ENNReal.ofReal |fvPrmProcess 0 S t ω| ≤
      ∫⁻ p in Ioc (0 : ℝ) t ×ˢ S, ENNReal.ofReal |p.2| ∂ω := by
  by_cases hω : fvPrmGood ω
  · rw [fvPrmProcess_pos hS ht hω, zero_mul, zero_add]
    have hpos_lt : ∫⁻ p in Ioc (0 : ℝ) t ×ˢ (S ∩ Ioi 0), ENNReal.ofReal p.2 ∂ω < ∞ :=
      hω.pos_lintegral_lt_top
    have hneg_lt : ∫⁻ p in Ioc (0 : ℝ) t ×ˢ (S ∩ Iio 0), ENNReal.ofReal (-p.2) ∂ω < ∞ :=
      hω.neg_lintegral_lt_top
    have habs : |(∫⁻ p in Ioc (0 : ℝ) t ×ˢ (S ∩ Ioi 0), ENNReal.ofReal p.2 ∂ω).toReal -
          (∫⁻ p in Ioc (0 : ℝ) t ×ˢ (S ∩ Iio 0), ENNReal.ofReal (-p.2) ∂ω).toReal| ≤
        (∫⁻ p in Ioc (0 : ℝ) t ×ˢ (S ∩ Ioi 0), ENNReal.ofReal p.2 ∂ω).toReal +
          (∫⁻ p in Ioc (0 : ℝ) t ×ˢ (S ∩ Iio 0), ENNReal.ofReal (-p.2) ∂ω).toReal :=
      (abs_sub _ _).trans (by
        rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg])
    refine (ENNReal.ofReal_le_ofReal habs).trans ?_
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hpos_lt.ne, ENNReal.ofReal_toReal hneg_lt.ne]
    have hpos_eq : ∫⁻ p in Ioc (0 : ℝ) t ×ˢ (S ∩ Ioi 0), ENNReal.ofReal p.2 ∂ω =
        ∫⁻ p in Ioc (0 : ℝ) t ×ˢ (S ∩ Ioi 0), ENNReal.ofReal |p.2| ∂ω :=
      setLIntegral_congr_fun (measurableSet_Ioc.prod (hS.inter measurableSet_Ioi)) fun p hp ↦ by
        rw [abs_of_pos hp.2.2]
    have hneg_eq : ∫⁻ p in Ioc (0 : ℝ) t ×ˢ (S ∩ Iio 0), ENNReal.ofReal (-p.2) ∂ω =
        ∫⁻ p in Ioc (0 : ℝ) t ×ˢ (S ∩ Iio 0), ENNReal.ofReal |p.2| ∂ω :=
      setLIntegral_congr_fun (measurableSet_Ioc.prod (hS.inter measurableSet_Iio)) fun p hp ↦ by
        rw [abs_of_neg hp.2.2]
    have hdisj : Disjoint (Ioc (0 : ℝ) t ×ˢ (S ∩ Ioi 0)) (Ioc (0 : ℝ) t ×ˢ (S ∩ Iio 0)) :=
      Set.disjoint_prod.mpr (Or.inr (Set.disjoint_left.mpr fun _ h1 h2 ↦
        not_lt_of_ge h1.2.le h2.2))
    rw [hpos_eq, hneg_eq,
      ← lintegral_union (measurableSet_Ioc.prod (hS.inter measurableSet_Iio)) hdisj]
    exact lintegral_mono_set (Set.union_subset (Set.prod_mono Subset.rfl inter_subset_left)
      (Set.prod_mono Subset.rfl inter_subset_left))
  · rw [fvPrmProcess_of_not_good _ _ _ hω]; simp

/-- First-moment `lintegral` bound for `fvPrmProcess 0 S t` under `fvPrmLaw ν`. -/
theorem lintegral_abs_fvPrmProcess_zero_le {ν : Measure ℝ} [SigmaFinite ν] {S : Set ℝ}
    (hS : MeasurableSet S) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ ω, ENNReal.ofReal |fvPrmProcess 0 S t ω| ∂fvPrmLaw ν ≤
      ENNReal.ofReal t * ∫⁻ u in S, ENNReal.ofReal |u| ∂ν := by
  let g : ℝ × ℝ → ℝ≥0∞ := (Ioc (0 : ℝ) t ×ˢ S).indicator (fun p ↦ ENNReal.ofReal |p.2|)
  have hg : Measurable g := (ENNReal.measurable_ofReal.comp
    (continuous_abs.measurable.comp measurable_snd)).indicator (measurableSet_Ioc.prod hS)
  calc ∫⁻ ω, ENNReal.ofReal |fvPrmProcess 0 S t ω| ∂fvPrmLaw ν
      ≤ ∫⁻ ω, ∫⁻ p in Ioc (0 : ℝ) t ×ˢ S, ENNReal.ofReal |p.2| ∂ω ∂fvPrmLaw ν :=
        lintegral_mono (abs_fvPrmProcess_zero_le_lintegral hS ht)
    _ = ∫⁻ ω, ∫⁻ p, g p ∂ω ∂fvPrmLaw ν := lintegral_congr fun ω ↦
        (lintegral_indicator (measurableSet_Ioc.prod hS) _).symm
    _ = ∫⁻ p, g p ∂fvPrmIntensity ν := by
        rw [fvPrmLaw_def, ← Measure.lintegral_join hg.aemeasurable, Measure.join_poissonLaw]
    _ = ENNReal.ofReal t * ∫⁻ u in S, ENNReal.ofReal |u| ∂ν := by
        rw [lintegral_indicator (measurableSet_Ioc.prod hS), fvPrmIntensity_def,
          ← Measure.prod_restrict,
          lintegral_prod (fun p : ℝ × ℝ ↦ ENNReal.ofReal |p.2|) (by fun_prop)]
        dsimp only
        rw [lintegral_const, Measure.restrict_apply_univ, Measure.restrict_apply measurableSet_Ioc,
          inter_eq_self_of_subset_left Ioc_subset_Ioi_self, Real.volume_Ioc, sub_zero, mul_comm]

/-- Bochner integrability of `fvPrmProcess 0 S t` when `∫_{S} |u| dν < ∞`. -/
theorem integrable_fvPrmProcess_zero {ν : Measure ℝ} [SigmaFinite ν] {S : Set ℝ}
    (hS : MeasurableSet S) {t : ℝ} (ht : 0 ≤ t) (hfin : ∫⁻ u in S, ENNReal.ofReal |u| ∂ν < ∞) :
    Integrable (fvPrmProcess 0 S t) (fvPrmLaw ν) := by
  refine ⟨(measurable_fvPrmProcess 0 S t).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  refine (lintegral_mono fun ω ↦ (Real.eNorm_eq_ofReal_abs _).le).trans_lt ?_
  exact (lintegral_abs_fvPrmProcess_zero_le hS ht).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)

/-- First-moment `L^1` expectation bound `E |X_0^S(t)| ≤ t * ∫_S |u| dν`. -/
theorem integral_abs_fvPrmProcess_zero_le {ν : Measure ℝ} [SigmaFinite ν] {S : Set ℝ}
    (hS : MeasurableSet S) {t : ℝ} (ht : 0 ≤ t) (hfin : ∫⁻ u in S, ENNReal.ofReal |u| ∂ν < ∞) :
    ∫ ω, |fvPrmProcess 0 S t ω| ∂fvPrmLaw ν ≤ t * (∫⁻ u in S, ENNReal.ofReal |u| ∂ν).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
      (continuous_abs.measurable.comp (measurable_fvPrmProcess 0 S t)).aestronglyMeasurable]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne)
    (lintegral_abs_fvPrmProcess_zero_le hS ht)).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht]

end L1Bounds

end ProbabilityTheory



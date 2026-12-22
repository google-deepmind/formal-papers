module

public import PaperLib.MeasureTheory.OptimalTransport.BoxOrder
public import PaperLib.MeasureTheory.OptimalTransport.Concentration.Representation

import TauCeti.MeasureTheory.Measure.UnitIntervalMap

/-!
# Nakajima Coupling Representation and Quotient Observable Distance

This module proves Nakajima's coupling representation of Gromov's observable extended distance
`MeasureTheory.obsEDist` (`MeasureTheory.obsEDist_eq_obsEDistCoupling`), and lifts observable
distance to `MetricMeasure.FullProbMMSpace` and `MetricMeasure.MMClass`.

## Main declarations

- `MeasureTheory.obsEDistCoupling`, `MeasureTheory.obsEDistCoupling_def`,
  `MeasureTheory.obsEDistCoupling_le`, `MeasureTheory.obsEDist_eq_obsEDistCoupling`: coupling
  formulation of observable extended distance on standard Borel probability spaces.
- `MetricMeasure.FullProbMMSpace.obsEDist`, `MetricMeasure.FullProbMMSpace.obsDist`,
  `MetricMeasure.FullProbMMSpace.obsEDist_le_boxEDist`,
  `MetricMeasure.FullProbMMSpace.obsEDist_eq_of_mmIso`,
  `MetricMeasure.FullProbMMSpace.exists_isCoupling_kyFanHausdorffEDist_lt`,
  `MetricMeasure.FullProbMMSpace.exists_isCoupling_forall_kyFanEDist_lt`,
  `MetricMeasure.FullProbMMSpace.exists_lipschitz_of_tendsto_obsEDist`: lifted observable
  distance, bounds, metric properties, Box-distance comparison, invariance, coupling extraction,
  and representation wrappers.
- `MetricMeasure.MMClass.obsEDist`, `MetricMeasure.MMClass.obsDist`,
  `MetricMeasure.MMClass.obsDist_le_boxDist`, `MetricMeasure.MMClass.obsDist_ofProbMeasure_eq`,
  `MetricMeasure.MMClass.obsDist_ofProbMeasure_le`: quotient observable distance on $\mathcal{X}$.

## References

* Shigeaki Yokota, *Metrization of the Fell Topology and the Wijsman Topology for the Box Metric
  on Closed Downward Families*, arXiv:2610.27795 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set
open scoped ENNReal NNReal Topology unitInterval

namespace MeasureTheory

/-! ### Part 1: Nakajima Coupling Representation of Observable Distance -/

section CouplingRepresentation

/-- Nakajima coupling formulation of observable extended distance: the infimum of the Ky Fan
Hausdorff distance between coordinate pullbacks of `1`-Lipschitz functions over all couplings of
`μ` and `ν`. -/
def obsEDistCoupling {X Y : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    [PseudoEMetricSpace Y] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) : ℝ≥0∞ :=
  ⨅ (π : Measure (X × Y)) (_ : TauCeti.IsCoupling π μ ν),
    kyFanHausdorffEDist π ((· ∘ Prod.fst) '' {f : X → ℝ | LipschitzWith 1 f})
      ((· ∘ Prod.snd) '' {g : Y → ℝ | LipschitzWith 1 g})

theorem obsEDistCoupling_def {X Y : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    [PseudoEMetricSpace Y] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) :
    obsEDistCoupling μ ν =
      ⨅ (π : Measure (X × Y)) (_ : TauCeti.IsCoupling π μ ν),
        kyFanHausdorffEDist π ((· ∘ Prod.fst) '' {f : X → ℝ | LipschitzWith 1 f})
          ((· ∘ Prod.snd) '' {g : Y → ℝ | LipschitzWith 1 g}) := (rfl)

theorem obsEDistCoupling_le {X Y : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    [PseudoEMetricSpace Y] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {π : Measure (X × Y)} (hπ : TauCeti.IsCoupling π μ ν) :
    obsEDistCoupling μ ν ≤
      kyFanHausdorffEDist π ((· ∘ Prod.fst) '' {f : X → ℝ | LipschitzWith 1 f})
        ((· ∘ Prod.snd) '' {g : Y → ℝ | LipschitzWith 1 g}) :=
  iInf₂_le π hπ

private lemma kyFanHausdorffEDist_comp_prod {X Y : Type*}
    [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [PseudoEMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {π : Measure (X × Y)} {Φ : I → X × Y} (hΦ : MeasurePreserving Φ volume π) :
    kyFanHausdorffEDist volume ((· ∘ (Prod.fst ∘ Φ)) '' {f : X → ℝ | LipschitzWith 1 f})
        ((· ∘ (Prod.snd ∘ Φ)) '' {g : Y → ℝ | LipschitzWith 1 g}) =
      kyFanHausdorffEDist π ((· ∘ Prod.fst) '' {f : X → ℝ | LipschitzWith 1 f})
        ((· ∘ Prod.snd) '' {g : Y → ℝ | LipschitzWith 1 g}) := by
  have hkf : ∀ (f : X → ℝ) (_ : LipschitzWith 1 f) (g : Y → ℝ) (_ : LipschitzWith 1 g),
      kyFanEDist volume (f ∘ (Prod.fst ∘ Φ)) (g ∘ (Prod.snd ∘ Φ)) =
        kyFanEDist π (f ∘ Prod.fst) (g ∘ Prod.snd) := fun f hf g hg ↦ by
    rw [← Function.comp_assoc f Prod.fst Φ, ← Function.comp_assoc g Prod.snd Φ]
    exact kyFanEDist_comp_measurePreserving hΦ
      (hf.continuous.measurable.comp measurable_fst)
      (hg.continuous.measurable.comp measurable_snd)
  rw [kyFanHausdorffEDist_def, kyFanHausdorffEDist_def]
  simp only [iSup_image, iInf_image]
  exact congrArg₂ max
    (iSup_congr fun f ↦ iSup_congr fun hf ↦ iInf_congr fun g ↦ iInf_congr fun hg ↦ hkf f hf g hg)
    (iSup_congr fun g ↦ iSup_congr fun hg ↦ iInf_congr fun f ↦ iInf_congr fun hf ↦ hkf f hf g hg)

/-- **Nakajima coupling representation**: on standard Borel spaces where `μ` is a probability
measure, Gromov's observable extended distance equals `obsEDistCoupling`. -/
theorem obsEDist_eq_obsEDistCoupling {X Y : Type*}
    [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [StandardBorelSpace X]
    [PseudoEMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] [StandardBorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) :
    obsEDist μ ν = obsEDistCoupling μ ν := by
  refine le_antisymm ?_ ?_
  · rw [obsEDistCoupling_def]
    refine le_iInf fun π ↦ le_iInf fun hπ ↦ ?_
    have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    obtain ⟨Φ, hΦ⟩ := Measure.exists_measurePreserving_from_unitInterval π
    refine (obsEDist_le (hπ.measurePreserving_fst.comp hΦ)
      (hπ.measurePreserving_snd.comp hΦ)).trans_eq ?_
    exact kyFanHausdorffEDist_comp_prod hΦ
  · rw [obsEDist_def]
    refine le_iInf fun φ ↦ le_iInf fun ψ ↦ le_iInf fun hφ ↦ le_iInf fun hψ ↦ ?_
    let Φ : I → X × Y := fun s ↦ (φ s, ψ s)
    let π : Measure (X × Y) := volume.map Φ
    have hΦ_meas : Measurable Φ := hφ.measurable.prodMk hψ.measurable
    have hπ : TauCeti.IsCoupling π μ ν :=
      TauCeti.isCoupling_map_prodMk_of_measurePreserving hφ hψ
    refine (obsEDistCoupling_le hπ).trans_eq ?_
    exact (kyFanHausdorffEDist_comp_prod (hΦ_meas.measurePreserving volume)).symm

end CouplingRepresentation

end MeasureTheory

/-! ### Part 2: Lifting Observable Distance to `FullProbMMSpace` and `MMClass` -/

namespace MetricMeasure

open MeasureTheory

namespace FullProbMMSpace

/-- Observable extended distance between two full-support probability mm-spaces. -/
def obsEDist (X Y : FullProbMMSpace) : ℝ≥0∞ :=
  MeasureTheory.obsEDist X.space.reference Y.space.reference

theorem obsEDist_def (X Y : FullProbMMSpace) :
    X.obsEDist Y = MeasureTheory.obsEDist X.space.reference Y.space.reference := (rfl)

/-- Real-valued observable distance between two full-support probability mm-spaces. -/
def obsDist (X Y : FullProbMMSpace) : ℝ :=
  (X.obsEDist Y).toReal

theorem obsDist_def (X Y : FullProbMMSpace) : X.obsDist Y = (X.obsEDist Y).toReal := (rfl)

theorem obsEDist_le_one (X Y : FullProbMMSpace) : X.obsEDist Y ≤ 1 := by
  rw [obsEDist_def]
  exact MeasureTheory.obsEDist_le_one X.space.reference Y.space.reference

theorem obsEDist_ne_top (X Y : FullProbMMSpace) : X.obsEDist Y ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (obsEDist_le_one X Y)

theorem obsDist_nonneg (X Y : FullProbMMSpace) : 0 ≤ X.obsDist Y :=
  ENNReal.toReal_nonneg

theorem obsDist_le_one (X Y : FullProbMMSpace) : X.obsDist Y ≤ 1 := by
  rw [obsDist_def]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (obsEDist_le_one X Y)

@[simp]
theorem obsEDist_self (X : FullProbMMSpace) : X.obsEDist X = 0 := by
  rw [obsEDist_def]
  exact MeasureTheory.obsEDist_self X.space.reference

@[simp]
theorem obsDist_self (X : FullProbMMSpace) : X.obsDist X = 0 := by
  simp [obsDist_def]

theorem obsEDist_comm (X Y : FullProbMMSpace) : X.obsEDist Y = Y.obsEDist X := by
  rw [obsEDist_def, obsEDist_def]
  exact MeasureTheory.obsEDist_comm X.space.reference Y.space.reference

theorem obsDist_comm (X Y : FullProbMMSpace) : X.obsDist Y = Y.obsDist X := by
  simp [obsDist_def, obsEDist_comm]

theorem obsEDist_triangle (X Y Z : FullProbMMSpace) :
    X.obsEDist Z ≤ X.obsEDist Y + Y.obsEDist Z := by
  rw [obsEDist_def, obsEDist_def, obsEDist_def]
  exact MeasureTheory.obsEDist_triangle X.space.reference Y.space.reference Z.space.reference

theorem obsDist_triangle (X Y Z : FullProbMMSpace) :
    X.obsDist Z ≤ X.obsDist Y + Y.obsDist Z := by
  rw [obsDist_def, obsDist_def, obsDist_def,
    ← ENNReal.toReal_add (obsEDist_ne_top X Y) (obsEDist_ne_top Y Z)]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨obsEDist_ne_top X Y, obsEDist_ne_top Y Z⟩)
    (obsEDist_triangle X Y Z)

/-- Observable distance is bounded above by Box distance on `FullProbMMSpace`. -/
theorem obsEDist_le_boxEDist (X Y : FullProbMMSpace) :
    X.obsEDist Y ≤ MetricMeasure.boxEDist X Y := by
  rw [obsEDist_def]
  refine (MeasureTheory.obsEDist_le_boxEDist X.space.reference Y.space.reference).trans ?_
  rw [MetricMeasure.boxEDist_def]
  refine le_iInf fun π ↦ le_iInf fun S ↦ le_iInf fun hS ↦ ?_
  by_cases hSne : S = ∅
  · simp [hSne]
  · obtain ⟨Φ, hΦ⟩ :=
      Measure.exists_measurePreserving_from_unitInterval (π : Measure (X.carrier × Y.carrier))
    refine MeasureTheory.boxEDist_le (π.property.measurePreserving_fst.comp hΦ)
      (π.property.measurePreserving_snd.comp hΦ) (hΦ.measurable hS.measurableSet) ?_ ?_
    · rw [hΦ.measure_preimage hS.measurableSet.nullMeasurableSet]
      exact tsub_le_iff_left.mpr ((tsub_le_iff_left.mp (le_max_right _ _)).trans_eq (add_comm _ _))
    · intro s hs t ht
      have hdis : ENNReal.ofReal |dist (Φ s).1 (Φ t).1 - dist (Φ s).2 (Φ t).2| ≤
          max (setDistortion S) (1 - (π : Measure (X.carrier × Y.carrier)) S) := by
        refine le_trans ?_ (le_max_left _ _)
        simp only [setDistortion_def, hSne, ↓reduceIte]
        exact le_iSup₂ (f := fun (p : S) (q : S) ↦
          ENNReal.ofReal |dist p.val.1 q.val.1 - dist p.val.2 q.val.2|) ⟨Φ s, hs⟩ ⟨Φ t, ht⟩
      refine max_le ?_ ?_
      · rw [edist_dist, edist_dist, ← ENNReal.ofReal_sub _ dist_nonneg]
        exact (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans hdis
      · rw [edist_dist, edist_dist, ← ENNReal.ofReal_sub _ dist_nonneg]
        exact (ENNReal.ofReal_le_ofReal
          ((le_abs_self _).trans_eq (abs_sub_comm _ _))).trans hdis

theorem obsDist_le_boxDist (X Y : FullProbMMSpace) : X.obsDist Y ≤ MetricMeasure.boxDist X Y := by
  rw [obsDist_def, MetricMeasure.boxDist_def]
  exact ENNReal.toReal_mono (MetricMeasure.boxEDist_ne_top X Y) (obsEDist_le_boxEDist X Y)

/-- Invariance of `obsEDist` under metric measure isomorphism. -/
theorem obsEDist_eq_of_mmIso {X X' Y Y' : FullProbMMSpace} (hX : MMIso X X')
    (hY : MMIso Y Y') : X.obsEDist Y = X'.obsEDist Y' := by
  have hle : ∀ {A A' B B' : FullProbMMSpace}, MMIso A A' → MMIso B B' →
      A.obsEDist B ≤ A'.obsEDist B' := fun {A A' B B'} hA hB ↦
    calc A.obsEDist B
        ≤ A.obsEDist A' + A'.obsEDist B' + B'.obsEDist B := by
          rw [add_assoc]
          exact (obsEDist_triangle A A' B).trans (add_le_add le_rfl (obsEDist_triangle A' B' B))
      _ ≤ MetricMeasure.boxEDist A A' + A'.obsEDist B' + MetricMeasure.boxEDist B' B :=
          add_le_add (add_le_add (obsEDist_le_boxEDist A A') le_rfl) (obsEDist_le_boxEDist B' B)
      _ = A'.obsEDist B' := by
          rw [(boxEDist_eq_zero_iff A A').mpr hA,
            (boxEDist_eq_zero_iff B' B).mpr (mmIso_symm hB)]
          simp
  exact le_antisymm (hle hX hY) (hle (mmIso_symm hX) (mmIso_symm hY))

theorem obsDist_eq_of_mmIso {X X' Y Y' : FullProbMMSpace} (hX : MMIso X X')
    (hY : MMIso Y Y') : X.obsDist Y = X'.obsDist Y' := by
  simp [obsDist_def, obsEDist_eq_of_mmIso hX hY]

/-- Unpack a strict `kyFanHausdorffEDist` bound on a coupling to forward `1`-Lipschitz
approximations. -/
theorem exists_lipschitz_right_of_kyFanHausdorffEDist_lt {X Y : FullProbMMSpace}
    {π : Measure (X.carrier × Y.carrier)} {c : ℝ≥0∞}
    (hH : kyFanHausdorffEDist π ((· ∘ Prod.fst) '' {f : X.carrier → ℝ | LipschitzWith 1 f})
      ((· ∘ Prod.snd) '' {g : Y.carrier → ℝ | LipschitzWith 1 g}) < c)
    {f : X.carrier → ℝ} (hf : LipschitzWith 1 f) :
    ∃ g : Y.carrier → ℝ, LipschitzWith 1 g ∧ kyFanEDist π (f ∘ Prod.fst) (g ∘ Prod.snd) < c := by
  have hinf : (⨅ v ∈ (· ∘ Prod.snd) '' {g : Y.carrier → ℝ | LipschitzWith 1 g},
      kyFanEDist π (f ∘ Prod.fst) v) < c :=
    (le_iSup₂ (f := fun u (_ : u ∈ (· ∘ Prod.fst) '' {h : X.carrier → ℝ | LipschitzWith 1 h}) ↦
      ⨅ v ∈ (· ∘ Prod.snd) '' {g : Y.carrier → ℝ | LipschitzWith 1 g}, kyFanEDist π u v)
      (f ∘ Prod.fst) ⟨f, hf, rfl⟩).trans_lt ((le_max_left _ _).trans_lt hH)
  obtain ⟨_, ⟨g, hg, rfl⟩, hkf⟩ := by simpa only [iInf_lt_iff, exists_prop] using hinf
  exact ⟨g, hg, hkf⟩

/-- Unpack a strict `kyFanHausdorffEDist` bound on a coupling to backward `1`-Lipschitz
approximations. -/
theorem exists_lipschitz_left_of_kyFanHausdorffEDist_lt {X Y : FullProbMMSpace}
    {π : Measure (X.carrier × Y.carrier)} {c : ℝ≥0∞}
    (hH : kyFanHausdorffEDist π ((· ∘ Prod.fst) '' {f : X.carrier → ℝ | LipschitzWith 1 f})
      ((· ∘ Prod.snd) '' {g : Y.carrier → ℝ | LipschitzWith 1 g}) < c)
    {g : Y.carrier → ℝ} (hg : LipschitzWith 1 g) :
    ∃ f : X.carrier → ℝ, LipschitzWith 1 f ∧ kyFanEDist π (f ∘ Prod.fst) (g ∘ Prod.snd) < c := by
  have hinf : (⨅ u ∈ (· ∘ Prod.fst) '' {f : X.carrier → ℝ | LipschitzWith 1 f},
      kyFanEDist π u (g ∘ Prod.snd)) < c :=
    (le_iSup₂ (f := fun v (_ : v ∈ (· ∘ Prod.snd) '' {h : Y.carrier → ℝ | LipschitzWith 1 h}) ↦
      ⨅ u ∈ (· ∘ Prod.fst) '' {f : X.carrier → ℝ | LipschitzWith 1 f}, kyFanEDist π u v)
      (g ∘ Prod.snd) ⟨g, hg, rfl⟩).trans_lt ((le_max_right _ _).trans_lt hH)
  obtain ⟨_, ⟨f, hf, rfl⟩, hkf⟩ := by simpa only [iInf_lt_iff, exists_prop] using hinf
  exact ⟨f, hf, hkf⟩

/-- Coupling extraction from `X.obsDist Y < h` using Nakajima's coupling representation. -/
theorem exists_isCoupling_kyFanHausdorffEDist_lt {X Y : FullProbMMSpace} {h : ℝ}
    (hlt : X.obsDist Y < h) :
    ∃ π : TauCeti.Coupling X.probMeasure Y.probMeasure,
      kyFanHausdorffEDist (π : Measure (X.carrier × Y.carrier))
        ((· ∘ Prod.fst) '' {f : X.carrier → ℝ | LipschitzWith 1 f})
        ((· ∘ Prod.snd) '' {g : Y.carrier → ℝ | LipschitzWith 1 g}) < ENNReal.ofReal h := by
  have hpos : 0 < h := (obsDist_nonneg X Y).trans_lt hlt
  have hed : obsEDistCoupling X.space.reference Y.space.reference < ENNReal.ofReal h := by
    rw [← MeasureTheory.obsEDist_eq_obsEDistCoupling, ← obsEDist_def,
      ← ENNReal.ofReal_toReal (obsEDist_ne_top X Y), ← obsDist_def]
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hlt
  rw [obsEDistCoupling_def] at hed
  obtain ⟨π_meas, hπ_cp, hH⟩ := by simpa only [iInf_lt_iff, exists_prop] using hed
  have hprob : IsProbabilityMeasure π_meas := hπ_cp.isProbabilityMeasure
  exact ⟨⟨⟨π_meas, hprob⟩, hπ_cp⟩, hH⟩

/-- Unpacked coupling witness from `X.obsDist Y < h`: every `1`-Lipschitz function on either
space is approximated within `ENNReal.ofReal h` in Ky Fan distance along the coupling. -/
theorem exists_isCoupling_forall_kyFanEDist_lt {X Y : FullProbMMSpace} {h : ℝ}
    (hlt : X.obsDist Y < h) :
    ∃ π : TauCeti.Coupling X.probMeasure Y.probMeasure,
      (∀ f : X.carrier → ℝ, LipschitzWith 1 f →
        ∃ g : Y.carrier → ℝ, LipschitzWith 1 g ∧
          kyFanEDist (π : Measure (X.carrier × Y.carrier))
            (f ∘ Prod.fst) (g ∘ Prod.snd) < ENNReal.ofReal h) ∧
      (∀ g : Y.carrier → ℝ, LipschitzWith 1 g →
        ∃ f : X.carrier → ℝ, LipschitzWith 1 f ∧
          kyFanEDist (π : Measure (X.carrier × Y.carrier))
            (f ∘ Prod.fst) (g ∘ Prod.snd) < ENNReal.ofReal h) := by
  obtain ⟨π, hH⟩ := exists_isCoupling_kyFanHausdorffEDist_lt hlt
  exact ⟨π, fun _ hf ↦ exists_lipschitz_right_of_kyFanHausdorffEDist_lt hH hf,
    fun _ hg ↦ exists_lipschitz_left_of_kyFanHausdorffEDist_lt hH hg⟩

theorem tendsto_obsEDist_iff_tendsto_obsDist {ι : Type*} {l : Filter ι}
    {X Y : ι → FullProbMMSpace} :
    Tendsto (fun i ↦ (X i).obsEDist (Y i)) l (𝓝 0) ↔
      Tendsto (fun i ↦ (X i).obsDist (Y i)) l (𝓝 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [Function.comp_def, ENNReal.toReal_zero, ← obsDist_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  · have heq : (fun i ↦ ENNReal.ofReal ((X i).obsDist (Y i))) =
        fun i ↦ (X i).obsEDist (Y i) :=
      funext fun i ↦ by rw [obsDist_def, ENNReal.ofReal_toReal (obsEDist_ne_top (X i) (Y i))]
    simpa only [Function.comp_def, ENNReal.ofReal_zero, heq] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h

/-- Ozawa–Yokota–Shioya representation wrapper for `FullProbMMSpace.obsEDist`. -/
theorem exists_lipschitz_of_tendsto_obsEDist {X : ℕ → FullProbMMSpace} {Y : FullProbMMSpace}
    (hconc : Tendsto (fun n ↦ (X n).obsEDist Y) atTop (𝓝 0)) :
    ∃ (p : ∀ n, (X n).carrier → Y.carrier) (K : ∀ n, Set (X n).carrier)
      (ε : ℕ → ℝ) (y₀ : Y.carrier),
      (∀ n, Measurable (p n)) ∧ (∀ n, IsCompact (K n)) ∧
      (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      (∀ n, kyFanHausdorffEDist (X n).space.reference
        {f : (X n).carrier → ℝ | LipschitzWith 1 f}
        ((· ∘ p n) '' {g : Y.carrier → ℝ | LipschitzWith 1 g}) ≤ ENNReal.ofReal (ε n)) ∧
      Tendsto (fun n ↦ ((X n).space.reference.map (p n)).toProbabilityMeasure)
        atTop (𝓝 Y.probMeasure) ∧
      (∀ n, ∀ x ∈ K n, ∀ x' ∈ K n, dist (p n x) (p n x') ≤ dist x x' + ε n) ∧
      (∀ n, (X n).space.reference (K n)ᶜ ≤ ENNReal.ofReal (ε n)) ∧
      (∀ n, ∀ x ∈ (K n)ᶜ, p n x = y₀) := by
  have hY_eq : Y.space.reference.toProbabilityMeasure = Y.probMeasure :=
    Subtype.ext (Measure.coe_toProbabilityMeasure _)
  simpa only [obsEDist_def, hY_eq] using
    MeasureTheory.exists_almostLipschitz_of_tendsto_obsEDist (X := fun n ↦ (X n).carrier)
      (Y := Y.carrier) (μ := fun n ↦ (X n).space.reference) (ν := Y.space.reference) hconc

/-- Ozawa–Yokota–Shioya representation wrapper for `FullProbMMSpace.obsDist`. -/
theorem exists_lipschitz_of_tendsto_obsDist {X : ℕ → FullProbMMSpace} {Y : FullProbMMSpace}
    (hconc : Tendsto (fun n ↦ (X n).obsDist Y) atTop (𝓝 0)) :
    ∃ (p : ∀ n, (X n).carrier → Y.carrier) (K : ∀ n, Set (X n).carrier)
      (ε : ℕ → ℝ) (y₀ : Y.carrier),
      (∀ n, Measurable (p n)) ∧ (∀ n, IsCompact (K n)) ∧
      (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      (∀ n, kyFanHausdorffEDist (X n).space.reference
        {f : (X n).carrier → ℝ | LipschitzWith 1 f}
        ((· ∘ p n) '' {g : Y.carrier → ℝ | LipschitzWith 1 g}) ≤ ENNReal.ofReal (ε n)) ∧
      Tendsto (fun n ↦ ((X n).space.reference.map (p n)).toProbabilityMeasure)
        atTop (𝓝 Y.probMeasure) ∧
      (∀ n, ∀ x ∈ K n, ∀ x' ∈ K n, dist (p n x) (p n x') ≤ dist x x' + ε n) ∧
      (∀ n, (X n).space.reference (K n)ᶜ ≤ ENNReal.ofReal (ε n)) ∧
      (∀ n, ∀ x ∈ (K n)ᶜ, p n x = y₀) :=
  exists_lipschitz_of_tendsto_obsEDist (tendsto_obsEDist_iff_tendsto_obsDist.mpr hconc)

private lemma measure_obsEDist_ofProbMeasure_right {Z : Type*} [PseudoEMetricSpace Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] [StandardBorelSpace Z]
    (ρ : Measure Z) {Y : Type} [MetricSpace Y] [MeasurableSpace Y]
    [CompleteSpace Y] [SecondCountableTopology Y] [BorelSpace Y] (ν : ProbabilityMeasure Y) :
    MeasureTheory.obsEDist ρ (ofProbMeasure ν).space.reference =
      MeasureTheory.obsEDist ρ (ν : Measure Y) := by
  have hzero : MeasureTheory.obsEDist (ofProbMeasure ν).space.reference (ν : Measure Y) = 0 :=
    MeasureTheory.obsEDist_eq_zero_of_measurePreserving_isometry
      (ofProbMeasureInclusion_isometry ν) (ofProbMeasureInclusion_measurePreserving ν)
  have hzero' : MeasureTheory.obsEDist (ν : Measure Y) (ofProbMeasure ν).space.reference = 0 := by
    rwa [MeasureTheory.obsEDist_comm]
  refine le_antisymm
    ((MeasureTheory.obsEDist_triangle _ (ν : Measure Y) _).trans_eq (by rw [hzero', add_zero]))
    ((MeasureTheory.obsEDist_triangle _ _ _).trans_eq (by rw [hzero, add_zero]))

theorem obsEDist_ofProbMeasure_right (X : FullProbMMSpace) {Y : Type} [MetricSpace Y]
    [MeasurableSpace Y] [CompleteSpace Y] [SecondCountableTopology Y] [BorelSpace Y]
    (ν : ProbabilityMeasure Y) :
    X.obsEDist (ofProbMeasure ν) = MeasureTheory.obsEDist X.space.reference (ν : Measure Y) := by
  rw [obsEDist_def]
  exact measure_obsEDist_ofProbMeasure_right X.space.reference ν

theorem obsEDist_ofProbMeasure_eq {X Y : Type} [MetricSpace X] [MeasurableSpace X]
    [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [CompleteSpace Y] [SecondCountableTopology Y]
    [BorelSpace Y] (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    (ofProbMeasure μ).obsEDist (ofProbMeasure ν) =
      MeasureTheory.obsEDist (μ : Measure X) (ν : Measure Y) := by
  rw [obsEDist_ofProbMeasure_right, MeasureTheory.obsEDist_comm,
    measure_obsEDist_ofProbMeasure_right, MeasureTheory.obsEDist_comm]

end FullProbMMSpace

namespace MMClass

/-- Extended observable distance lifted to $\mathcal{X}$. -/
def obsEDist : MMClass → MMClass → ℝ≥0∞ :=
  Quotient.lift₂ FullProbMMSpace.obsEDist
    fun _ _ _ _ h₁ h₂ ↦ FullProbMMSpace.obsEDist_eq_of_mmIso h₁ h₂

theorem obsEDist_def (X Y : MMClass) :
    X.obsEDist Y = Quotient.lift₂ FullProbMMSpace.obsEDist
      (fun _ _ _ _ h₁ h₂ ↦ FullProbMMSpace.obsEDist_eq_of_mmIso h₁ h₂) X Y := (rfl)

@[simp]
theorem obsEDist_mk (X Y : FullProbMMSpace) :
    (mk X).obsEDist (mk Y) = X.obsEDist Y := (rfl)

/-- Real-valued observable distance lifted to $\mathcal{X}$. -/
def obsDist : MMClass → MMClass → ℝ :=
  Quotient.lift₂ FullProbMMSpace.obsDist
    fun _ _ _ _ h₁ h₂ ↦ FullProbMMSpace.obsDist_eq_of_mmIso h₁ h₂

theorem obsDist_def (X Y : MMClass) :
    X.obsDist Y = Quotient.lift₂ FullProbMMSpace.obsDist
      (fun _ _ _ _ h₁ h₂ ↦ FullProbMMSpace.obsDist_eq_of_mmIso h₁ h₂) X Y := (rfl)

@[simp]
theorem obsDist_mk (X Y : FullProbMMSpace) :
    (mk X).obsDist (mk Y) = X.obsDist Y := (rfl)

theorem obsEDist_le_one (X Y : MMClass) : X.obsEDist Y ≤ 1 :=
  X.ind fun A ↦ Y.ind fun B ↦ FullProbMMSpace.obsEDist_le_one A B

theorem obsEDist_ne_top (X Y : MMClass) : X.obsEDist Y ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (obsEDist_le_one X Y)

@[simp]
theorem obsEDist_self (X : MMClass) : X.obsEDist X = 0 :=
  X.ind FullProbMMSpace.obsEDist_self

theorem obsEDist_comm (X Y : MMClass) : X.obsEDist Y = Y.obsEDist X :=
  X.ind fun A ↦ Y.ind fun B ↦ FullProbMMSpace.obsEDist_comm A B

theorem obsEDist_triangle (X Y Z : MMClass) :
    X.obsEDist Z ≤ X.obsEDist Y + Y.obsEDist Z :=
  X.ind fun A ↦ Y.ind fun B ↦ Z.ind fun C ↦ FullProbMMSpace.obsEDist_triangle A B C

theorem obsEDist_le_boxEDist (X Y : MMClass) : X.obsEDist Y ≤ X.boxEDist Y :=
  X.ind fun A ↦ Y.ind fun B ↦ FullProbMMSpace.obsEDist_le_boxEDist A B

theorem obsDist_eq_toReal_obsEDist (X Y : MMClass) : X.obsDist Y = (X.obsEDist Y).toReal :=
  X.ind fun A ↦ Y.ind fun B ↦ FullProbMMSpace.obsDist_def A B

theorem obsDist_nonneg (X Y : MMClass) : 0 ≤ X.obsDist Y :=
  X.ind fun A ↦ Y.ind fun B ↦ FullProbMMSpace.obsDist_nonneg A B

theorem obsDist_le_one (X Y : MMClass) : X.obsDist Y ≤ 1 :=
  X.ind fun A ↦ Y.ind fun B ↦ FullProbMMSpace.obsDist_le_one A B

@[simp]
theorem obsDist_self (X : MMClass) : X.obsDist X = 0 :=
  X.ind FullProbMMSpace.obsDist_self

theorem obsDist_comm (X Y : MMClass) : X.obsDist Y = Y.obsDist X :=
  X.ind fun A ↦ Y.ind fun B ↦ FullProbMMSpace.obsDist_comm A B

theorem obsDist_triangle (X Y Z : MMClass) :
    X.obsDist Z ≤ X.obsDist Y + Y.obsDist Z :=
  X.ind fun A ↦ Y.ind fun B ↦ Z.ind fun C ↦ FullProbMMSpace.obsDist_triangle A B C

theorem obsDist_le_boxDist (X Y : MMClass) : X.obsDist Y ≤ dist X Y :=
  X.ind fun A ↦ Y.ind fun B ↦ FullProbMMSpace.obsDist_le_boxDist A B

theorem obsDist_sub_abs_le_boxDist (X₁ X₂ Y₁ Y₂ : MMClass) :
    |X₁.obsDist Y₁ - X₂.obsDist Y₂| ≤ dist X₁ X₂ + dist Y₁ Y₂ := by
  have hle : ∀ A₁ A₂ B₁ B₂ : MMClass,
      A₁.obsDist B₁ - A₂.obsDist B₂ ≤ dist A₁ A₂ + dist B₁ B₂ := fun A₁ A₂ B₁ B₂ ↦ by
    have h1 : A₁.obsDist B₁ ≤ A₁.obsDist A₂ + A₂.obsDist B₂ + B₂.obsDist B₁ := by
      rw [add_assoc]
      exact (obsDist_triangle A₁ A₂ B₁).trans (add_le_add le_rfl (obsDist_triangle A₂ B₂ B₁))
    have h2 : A₁.obsDist A₂ ≤ dist A₁ A₂ := obsDist_le_boxDist A₁ A₂
    have h3 : B₂.obsDist B₁ ≤ dist B₁ B₂ :=
      (obsDist_le_boxDist B₂ B₁).trans_eq (dist_comm B₂ B₁)
    linarith
  exact abs_sub_le_iff.mpr ⟨hle X₁ X₂ Y₁ Y₂,
    by simpa only [dist_comm X₂ X₁, dist_comm Y₂ Y₁] using hle X₂ X₁ Y₂ Y₁⟩

theorem obsEDist_ofProbMeasure_eq {X Y : Type} [MetricSpace X] [MeasurableSpace X]
    [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [CompleteSpace Y] [SecondCountableTopology Y]
    [BorelSpace Y] (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    (ofProbMeasure μ).obsEDist (ofProbMeasure ν) =
      MeasureTheory.obsEDist (μ : Measure X) (ν : Measure Y) := by
  rw [ofProbMeasure_def, ofProbMeasure_def, obsEDist_mk]
  exact FullProbMMSpace.obsEDist_ofProbMeasure_eq μ ν

theorem obsDist_ofProbMeasure_eq {X Y : Type} [MetricSpace X] [MeasurableSpace X]
    [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [CompleteSpace Y] [SecondCountableTopology Y]
    [BorelSpace Y] (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    (ofProbMeasure μ).obsDist (ofProbMeasure ν) =
      (MeasureTheory.obsEDist (μ : Measure X) (ν : Measure Y)).toReal := by
  rw [obsDist_eq_toReal_obsEDist, obsEDist_ofProbMeasure_eq]

theorem obsDist_ofProbMeasure_le {X Y : Type} [MetricSpace X] [MeasurableSpace X]
    [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [CompleteSpace Y] [SecondCountableTopology Y]
    [BorelSpace Y] (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    (ofProbMeasure μ).obsDist (ofProbMeasure ν) ≤
      (MeasureTheory.boxEDist (μ : Measure X) (ν : Measure Y)).toReal := by
  rw [obsDist_ofProbMeasure_eq]
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
    (MeasureTheory.boxEDist_le_one (μ : Measure X) (ν : Measure Y)))
    (MeasureTheory.obsEDist_le_boxEDist (μ : Measure X) (ν : Measure Y))

end MMClass

end MetricMeasure

module

public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.Basic
public import PaperLib.MeasureTheory.OptimalTransport.MetricMeasure.Isomorphism

import Mathlib.MeasureTheory.Measure.RegularityCompacts
import TauCeti.MeasureTheory.OptimalTransport.Gluing

/-!
# Box Distance and Metric Measure Isomorphism Classes

This module formalizes metric measure spaces $(X, d_X, \mu_X)$ equipped with a full-support
Borel probability measure, their isomorphism classes $\mathcal{X}$ modulo measure-preserving
isometries, the closed-good-set Box metric $\Box(X, Y)$, Gromov's Lipschitz order relation
$Y \prec X$, the additive-error oriented Box distance $\Box_\succ(X, Y)$, and the gluing
triangle inequalities for both distances.

## Main declarations

- `MetricMeasure.FullProbMMSpace`, `MetricMeasure.FullProbMMSpace.ofProbMeasure`,
  `MetricMeasure.FullProbMMSpace.ofProbMeasureInclusion`,
  `MetricMeasure.FullProbMMSpace.exists_map_ofProbMeasure_of_eq`, `MetricMeasure.MMIso`,
  `MetricMeasure.mmSetoid`, `MetricMeasure.MMClass`, `MetricMeasure.MMClass.mk`,
  `MetricMeasure.MMClass.ofProbMeasure`, `MetricMeasure.MMClass.point`: full-support Polish
  probability metric measure spaces and their quotient space $\mathcal{X}$.
- `MetricMeasure.setDistortion`, `MetricMeasure.orientedSetDistortion`,
  `MetricMeasure.boxEDist`, `MetricMeasure.boxDist`, `MetricMeasure.orientedBoxEDist`,
  `MetricMeasure.orientedBoxDist`, `MetricMeasure.LipschitzLe`, `MetricMeasure.prodCoupling`:
  closed-good-set distortion, symmetric and oriented Box distances, and Lipschitz order.
- `MetricMeasure.boxEDist_le_one`, `MetricMeasure.boxEDist_self`, `MetricMeasure.boxEDist_comm`,
  `MetricMeasure.boxEDist_triangle`, `MetricMeasure.boxDist_triangle`,
  `MetricMeasure.orientedBoxEDist_triangle`, `MetricMeasure.orientedBoxDist_triangle`:
  bounds, symmetry, self-vanishing, and gluing triangle inequalities for symmetric and oriented
  Box distances.

## References

* Shigeaki Yokota, *Metrization of the Fell Topology and the Wijsman Topology for the Box Metric
  on Closed Downward Families*, arXiv:2610.27795 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

namespace MetricMeasure

/-! ### Part 1: Full-Support Probability Metric Measure Spaces and Isomorphism Classes -/

/-- A metric measure space $(X, d_X, \mu_X)$ whose carrier is a complete separable metric space
and whose reference measure is a Borel probability measure with full topological support
$\mathrm{supp}(\mu_X) = X$. -/
structure FullProbMMSpace where
  /-- The underlying Polish carrier type. -/
  carrier : Type
  /-- The complete metric structure on `carrier`. -/
  metricSpace : MetricSpace carrier
  /-- The measurable structure on `carrier`. -/
  measurableSpace : MeasurableSpace carrier
  /-- Completeness of `carrier`. -/
  completeSpace : CompleteSpace carrier
  /-- Second countability (separability) of `carrier`. -/
  secondCountable : SecondCountableTopology carrier
  /-- Borel compatibility of `measurableSpace` and `metricSpace`. -/
  borelSpace : BorelSpace carrier
  /-- The underlying `TauCeti.MetricMeasureSpace`. -/
  space : TauCeti.MetricMeasureSpace carrier
  /-- The reference measure is a probability measure. -/
  isProbability : IsProbabilityMeasure space.reference
  /-- The reference measure has full support. -/
  fullSupport : space.support = Set.univ

namespace FullProbMMSpace

instance instMetricSpaceCarrier (X : FullProbMMSpace) : MetricSpace X.carrier :=
  X.metricSpace

instance instMeasurableSpaceCarrier (X : FullProbMMSpace) : MeasurableSpace X.carrier :=
  X.measurableSpace

instance instCompleteSpaceCarrier (X : FullProbMMSpace) : CompleteSpace X.carrier :=
  X.completeSpace

instance instSecondCountableCarrier (X : FullProbMMSpace) :
    SecondCountableTopology X.carrier :=
  X.secondCountable

instance instBorelSpaceCarrier (X : FullProbMMSpace) : BorelSpace X.carrier :=
  X.borelSpace

instance instIsProbabilityMeasure (X : FullProbMMSpace) :
    IsProbabilityMeasure X.space.reference :=
  X.isProbability

/-- The reference measure bundled as a `MeasureTheory.ProbabilityMeasure`. -/
@[expose] def probMeasure (X : FullProbMMSpace) : ProbabilityMeasure X.carrier :=
  ⟨X.space.reference, X.isProbability⟩

theorem probMeasure_def (X : FullProbMMSpace) :
    X.probMeasure = ⟨X.space.reference, X.isProbability⟩ := rfl

@[simp]
theorem toMeasure_probMeasure (X : FullProbMMSpace) :
    (X.probMeasure : Measure X.carrier) = X.space.reference := rfl

/-- Every full-support probability mm-space has a nonempty carrier. -/
instance instNonemptyCarrier (X : FullProbMMSpace) : Nonempty X.carrier := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h0 : X.space.reference Set.univ = 0 := by simp [Set.univ_eq_empty_iff.mpr h]
  have h1 : X.space.reference Set.univ = 1 := measure_univ
  exact zero_ne_one (h0.symm.trans h1)

/-- Every nonempty open set in `X.carrier` has positive reference measure. -/
theorem measure_pos_of_isOpen (X : FullProbMMSpace) {U : Set X.carrier} (hU : IsOpen U)
    (hUne : U.Nonempty) : 0 < X.space.reference U := by
  obtain ⟨x, hxU⟩ := hUne
  have hx : x ∈ X.space.support := X.fullSupport.symm ▸ Set.mem_univ x
  exact (X.space.mem_support_iff x).mp hx U (hU.mem_nhds hxU)

/-- Restricting any Borel probability measure on a Polish metric space to its topological support
yields a full-support probability mm-space. -/
@[expose] def ofProbMeasure {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [CompleteSpace Y]
    [SecondCountableTopology Y] [BorelSpace Y] (ν : ProbabilityMeasure Y) : FullProbMMSpace :=
  let M : TauCeti.MetricMeasureSpace Y := TauCeti.MetricMeasureSpace.ofFinite (ν : Measure Y)
  { carrier := M.support
    metricSpace := inferInstance
    measurableSpace := inferInstance
    completeSpace := inferInstance
    secondCountable := inferInstance
    borelSpace := inferInstance
    space := M.supportSpace
    isProbability := ⟨by
      rw [TauCeti.MetricMeasureSpace.reference_supportSpace,
        TauCeti.MetricMeasureSpace.supportMeasure_apply, Set.image_univ,
        Subtype.range_coe_subtype, Set.ofPred_mem_eq]
      have hcompl : M.reference M.supportᶜ = 0 := M.measure_compl_support
      have huniv : M.reference M.support + M.reference M.supportᶜ = 1 := by
        rw [measure_add_measure_compl M.isClosed_support.measurableSet,
          TauCeti.MetricMeasureSpace.reference_ofFinite, measure_univ]
      simpa [hcompl] using huniv⟩
    fullSupport := M.supportSpace.support_def.trans M.support_supportSpace }

/-- Canonical measure-preserving isometric embedding of `ofProbMeasure ν` into `Y`. -/
@[expose] def ofProbMeasureInclusion {Y : Type} [MetricSpace Y] [MeasurableSpace Y]
    [CompleteSpace Y] [SecondCountableTopology Y] [BorelSpace Y] (ν : ProbabilityMeasure Y) :
    TauCeti.MeasurePreservingIsometry (ofProbMeasure ν).space
      (TauCeti.MetricMeasureSpace.ofFinite (ν : Measure Y)) :=
  (TauCeti.MetricMeasureSpace.ofFinite (ν : Measure Y)).supportInclusion

theorem ofProbMeasureInclusion_isometry {Y : Type} [MetricSpace Y] [MeasurableSpace Y]
    [CompleteSpace Y] [SecondCountableTopology Y] [BorelSpace Y] (ν : ProbabilityMeasure Y) :
    Isometry (ofProbMeasureInclusion ν) :=
  (ofProbMeasureInclusion ν).isometry

theorem ofProbMeasureInclusion_measurePreserving {Y : Type} [MetricSpace Y] [MeasurableSpace Y]
    [CompleteSpace Y] [SecondCountableTopology Y] [BorelSpace Y] (ν : ProbabilityMeasure Y) :
    MeasurePreserving (ofProbMeasureInclusion ν)
      (ofProbMeasure ν).space.reference (ν : Measure Y) := by
  have h := (ofProbMeasureInclusion ν).measurePreserving
  rwa [TauCeti.MetricMeasureSpace.reference_ofFinite] at h

theorem range_ofProbMeasureInclusion {Y : Type} [MetricSpace Y] [MeasurableSpace Y]
    [CompleteSpace Y] [SecondCountableTopology Y] [BorelSpace Y] (ν : ProbabilityMeasure Y) :
    Set.range (ofProbMeasureInclusion ν) = (ν : Measure Y).support := by
  have hfun : (ofProbMeasureInclusion ν : (ofProbMeasure ν).carrier → Y) = Subtype.val := by
    ext x
    exact TauCeti.MetricMeasureSpace.supportInclusion_apply _ x
  rw [hfun]
  change Set.range (Subtype.val : (TauCeti.MetricMeasureSpace.ofFinite (ν : Measure Y)).support →
    Y) = (ν : Measure Y).support
  rw [Subtype.range_coe_subtype]
  ext y
  simp [TauCeti.MetricMeasureSpace.support_def, TauCeti.MetricMeasureSpace.reference_ofFinite]

theorem isClosedEmbedding_ofProbMeasureInclusion {Y : Type} [MetricSpace Y] [MeasurableSpace Y]
    [CompleteSpace Y] [SecondCountableTopology Y] [BorelSpace Y] (ν : ProbabilityMeasure Y) :
    Topology.IsClosedEmbedding (ofProbMeasureInclusion ν) :=
  (ofProbMeasureInclusion_isometry ν).isClosedEmbedding

/-- Pushing a full-support probability mm-space forward along a `1`-Lipschitz map produces a
measure-preserving `1`-Lipschitz map onto the support space of any `ν` equal to the pushforward.
-/
theorem exists_map_ofProbMeasure_of_eq (X : FullProbMMSpace) {Y : Type} [MetricSpace Y]
    [MeasurableSpace Y] [CompleteSpace Y] [SecondCountableTopology Y] [BorelSpace Y]
    {u : X.carrier → Y} (hu : LipschitzWith 1 u)
    (ν : ProbabilityMeasure Y) (hν : (ν : Measure Y) = X.space.reference.map u) :
    ∃ f : X.carrier → (ofProbMeasure ν).carrier,
      LipschitzWith 1 f ∧
        MeasurePreserving f X.space.reference (ofProbMeasure ν).space.reference := by
  let M : TauCeti.MetricMeasureSpace Y := TauCeti.MetricMeasureSpace.ofFinite (ν : Measure Y)
  have hrange : ∀ x : X.carrier, u x ∈ M.support := by
    intro x
    rw [TauCeti.MetricMeasureSpace.mem_support_iff]
    intro U hU
    obtain ⟨O, hO_sub, hO_open, hxO⟩ := mem_nhds_iff.mp hU
    have hpre_open : IsOpen (u ⁻¹' O) := hO_open.preimage hu.continuous
    have hpos : 0 < X.space.reference (u ⁻¹' O) := X.measure_pos_of_isOpen hpre_open ⟨x, hxO⟩
    have hmap : M.reference O = X.space.reference (u ⁻¹' O) := by
      rw [TauCeti.MetricMeasureSpace.reference_ofFinite, hν]
      exact Measure.map_apply hu.continuous.measurable hO_open.measurableSet
    exact hpos.trans_le (hmap ▸ measure_mono hO_sub)
  let f : X.carrier → (ofProbMeasure ν).carrier := fun x ↦ ⟨u x, hrange x⟩
  refine ⟨f, fun x₁ x₂ ↦ hu x₁ x₂, ?_⟩
  have hmeas : Measurable f := (hu.continuous.subtype_mk hrange).measurable
  refine ⟨hmeas, ?_⟩
  ext s hs
  have hs_val : MeasurableSet (Subtype.val '' s) :=
    (MeasurableEmbedding.subtypeVal M.isClosed_support.measurableSet).measurableSet_image.mpr hs
  rw [Measure.map_apply hmeas hs]
  have hpre : f ⁻¹' s = u ⁻¹' (Subtype.val '' s) := by
    ext x
    constructor
    · intro hx; exact ⟨f x, hx, rfl⟩
    · rintro ⟨⟨y, hy⟩, hys, hyx⟩
      obtain rfl : y = u x := hyx
      exact hys
  let s' : Set M.support := s
  have hspace : (ofProbMeasure ν).space.reference s = M.supportSpace.reference s' := rfl
  rw [hpre, hspace, TauCeti.MetricMeasureSpace.reference_supportSpace,
    TauCeti.MetricMeasureSpace.supportMeasure_apply,
    TauCeti.MetricMeasureSpace.reference_ofFinite]
  have himg : Subtype.val '' s' = Subtype.val '' s := rfl
  rw [himg]
  exact (Measure.map_apply hu.continuous.measurable hs_val).symm.trans
    (congrFun (congrArg (fun (μ : Measure Y) (A : Set Y) ↦ μ A) hν.symm) (Subtype.val '' s))

end FullProbMMSpace

/-- Two full-support probability mm-spaces are isomorphic if there exists a measure-preserving
isometry (`PaperLib.MeasureTheory.OptimalTransport.MetricMeasureIso`) between them. -/
@[expose] def MMIso (X Y : FullProbMMSpace) : Prop :=
  Nonempty (PaperLib.MeasureTheory.OptimalTransport.MetricMeasureIso X.space Y.space)

theorem mmIso_def (X Y : FullProbMMSpace) :
    MMIso X Y ↔
      Nonempty (PaperLib.MeasureTheory.OptimalTransport.MetricMeasureIso X.space Y.space) :=
  Iff.rfl

theorem mmIso_refl (X : FullProbMMSpace) : MMIso X X :=
  ⟨PaperLib.MeasureTheory.OptimalTransport.MetricMeasureIso.refl X.space⟩

theorem mmIso_symm {X Y : FullProbMMSpace} (h : MMIso X Y) : MMIso Y X :=
  ⟨h.some.symm⟩

theorem mmIso_trans {X Y Z : FullProbMMSpace} (h₁ : MMIso X Y) (h₂ : MMIso Y Z) : MMIso X Z :=
  ⟨h₁.some.trans h₂.some⟩

/-- Setoid of full-support probability mm-spaces modulo measure-preserving isometry. -/
@[expose] def mmSetoid : Setoid FullProbMMSpace where
  r := MMIso
  iseqv := ⟨mmIso_refl, mmIso_symm, mmIso_trans⟩

@[simp]
theorem mmSetoid_r (X Y : FullProbMMSpace) : mmSetoid.r X Y ↔ MMIso X Y := Iff.rfl

/-- The space $\mathcal{X}$ of isomorphism classes of metric measure spaces. -/
@[expose] def MMClass : Type 1 :=
  Quotient mmSetoid

namespace MMClass

/-- Quotient projection sending a concrete mm-space to its isomorphism class in $\mathcal{X}$. -/
@[expose] def mk (X : FullProbMMSpace) : MMClass :=
  Quotient.mk mmSetoid X

theorem mk_def (X : FullProbMMSpace) : mk X = Quotient.mk mmSetoid X := rfl

/-- Induction principle on `MMClass` via representative `FullProbMMSpace`s. -/
@[elab_as_elim]
theorem ind {motive : MMClass → Prop} (h : ∀ X : FullProbMMSpace, motive (mk X))
    (X : MMClass) : motive X :=
  Quotient.ind h X

theorem mk_surjective : Function.Surjective mk :=
  fun X ↦ Quotient.inductionOn X fun x ↦ ⟨x, rfl⟩

/-- Isomorphism class of the support restriction of a Borel probability measure on a Polish
metric space. -/
@[expose] def ofProbMeasure {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [CompleteSpace Y]
    [SecondCountableTopology Y] [BorelSpace Y] (ν : ProbabilityMeasure Y) : MMClass :=
  mk (FullProbMMSpace.ofProbMeasure ν)

theorem ofProbMeasure_def {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [CompleteSpace Y]
    [SecondCountableTopology Y] [BorelSpace Y] (ν : ProbabilityMeasure Y) :
    ofProbMeasure ν = mk (FullProbMMSpace.ofProbMeasure ν) := rfl

/-- Soundness of the quotient: `mk X = mk Y` iff `MMIso X Y`. -/
@[simp]
theorem mk_eq_iff {X Y : FullProbMMSpace} : mk X = mk Y ↔ MMIso X Y :=
  Quotient.eq

/-- Canonical one-point mm-space class in $\mathcal{X}$. -/
@[expose] def point : MMClass :=
  ofProbMeasure (⟨Measure.dirac (0 : ℝ), inferInstance⟩ : ProbabilityMeasure ℝ)

theorem point_def :
    point = ofProbMeasure (⟨Measure.dirac (0 : ℝ), inferInstance⟩ : ProbabilityMeasure ℝ) := rfl

instance instNonempty : Nonempty MMClass :=
  ⟨point⟩

end MMClass

/-! ### Part 2: Closed-Good-Set Box Distance and Lipschitz Order -/

section BoxAndOrder

/-- Symmetric metric distortion
$\mathrm{dis}(S) = \sup_{(x,y),(x',y')\in S} |d_X(x,x') - d_Y(y,y')|$
of a subset $S \subseteq X \times Y$, with $\mathrm{dis}(\emptyset) = \infty$. -/
@[expose] def setDistortion {X Y : FullProbMMSpace} (S : Set (X.carrier × Y.carrier)) : ℝ≥0∞ :=
  if S = ∅ then ∞ else
    ⨆ (p : S) (q : S), ENNReal.ofReal |dist p.val.1 q.val.1 - dist p.val.2 q.val.2|

theorem setDistortion_def {X Y : FullProbMMSpace} (S : Set (X.carrier × Y.carrier)) :
    setDistortion S = if S = ∅ then ∞ else
      ⨆ (p : S) (q : S), ENNReal.ofReal |dist p.val.1 q.val.1 - dist p.val.2 q.val.2| := rfl

@[simp]
theorem setDistortion_empty {X Y : FullProbMMSpace} :
    setDistortion (∅ : Set (X.carrier × Y.carrier)) = ∞ := by
  simp [setDistortion_def]

/-- One-sided Lipschitz distortion
$\mathrm{dis}_\succ(S) = \sup_{(x,y),(x',y')\in S} (d_Y(y,y') - d_X(x,x'))$
of a subset $S \subseteq X \times Y$, with $\mathrm{dis}_\succ(\emptyset) = 0$. -/
@[expose] def orientedSetDistortion {X Y : FullProbMMSpace}
    (S : Set (X.carrier × Y.carrier)) : ℝ≥0∞ :=
  ⨆ (p : S) (q : S), ENNReal.ofReal (dist p.val.2 q.val.2 - dist p.val.1 q.val.1)

theorem orientedSetDistortion_def {X Y : FullProbMMSpace} (S : Set (X.carrier × Y.carrier)) :
    orientedSetDistortion S =
      ⨆ (p : S) (q : S), ENNReal.ofReal (dist p.val.2 q.val.2 - dist p.val.1 q.val.1) := rfl

@[simp]
theorem orientedSetDistortion_empty {X Y : FullProbMMSpace} :
    orientedSetDistortion (∅ : Set (X.carrier × Y.carrier)) = 0 := by
  simp [orientedSetDistortion_def]

/-- Extended Box distance $\Box(X, Y)$ via closed good sets in couplings. -/
@[expose] def boxEDist (X Y : FullProbMMSpace) : ℝ≥0∞ :=
  ⨅ (π : TauCeti.Coupling X.probMeasure Y.probMeasure)
    (S : Set (X.carrier × Y.carrier)) (_ : IsClosed S),
    max (setDistortion S) (1 - (π : Measure (X.carrier × Y.carrier)) S)

theorem boxEDist_def (X Y : FullProbMMSpace) :
    boxEDist X Y =
      ⨅ (π : TauCeti.Coupling X.probMeasure Y.probMeasure)
        (S : Set (X.carrier × Y.carrier)) (_ : IsClosed S),
        max (setDistortion S) (1 - (π : Measure (X.carrier × Y.carrier)) S) := rfl

/-- Real-valued Box distance $\Box(X, Y) \in [0, 1]$ between two concrete mm-spaces. -/
@[expose] def boxDist (X Y : FullProbMMSpace) : ℝ :=
  (boxEDist X Y).toReal

theorem boxDist_def (X Y : FullProbMMSpace) : boxDist X Y = (boxEDist X Y).toReal := rfl

/-- Extended additive-error Lipschitz-order distance $\Box_\succ(X, Y)$. -/
@[expose] def orientedBoxEDist (X Y : FullProbMMSpace) : ℝ≥0∞ :=
  ⨅ (π : TauCeti.Coupling X.probMeasure Y.probMeasure)
    (S : Set (X.carrier × Y.carrier)) (_ : IsClosed S),
    max (orientedSetDistortion S) (1 - (π : Measure (X.carrier × Y.carrier)) S)

theorem orientedBoxEDist_def (X Y : FullProbMMSpace) :
    orientedBoxEDist X Y =
      ⨅ (π : TauCeti.Coupling X.probMeasure Y.probMeasure)
        (S : Set (X.carrier × Y.carrier)) (_ : IsClosed S),
        max (orientedSetDistortion S) (1 - (π : Measure (X.carrier × Y.carrier)) S) := rfl

/-- Real-valued additive-error Lipschitz-order distance $\Box_\succ(X, Y) \in [0, 1]$. -/
@[expose] def orientedBoxDist (X Y : FullProbMMSpace) : ℝ :=
  (orientedBoxEDist X Y).toReal

theorem orientedBoxDist_def (X Y : FullProbMMSpace) :
    orientedBoxDist X Y = (orientedBoxEDist X Y).toReal := rfl

/-- Gromov's Lipschitz order $Y \prec X$: there exists a measure-preserving $1$-Lipschitz map
from $X$ to $Y$. -/
@[expose] def LipschitzLe (Y X : FullProbMMSpace) : Prop :=
  ∃ f : X.carrier → Y.carrier,
    LipschitzWith 1 f ∧ MeasurePreserving f X.space.reference Y.space.reference

theorem lipschitzLe_def (Y X : FullProbMMSpace) :
    LipschitzLe Y X ↔ ∃ f : X.carrier → Y.carrier,
      LipschitzWith 1 f ∧ MeasurePreserving f X.space.reference Y.space.reference := Iff.rfl

/-- Product coupling of two probability measures bundled as a `TauCeti.Coupling`. -/
@[expose] def prodCoupling (X Y : FullProbMMSpace) :
    TauCeti.Coupling X.probMeasure Y.probMeasure :=
  ⟨⟨X.space.reference.prod Y.space.reference, inferInstance⟩,
    ⟨Measure.fst_prod, Measure.snd_prod⟩⟩

theorem prodCoupling_def (X Y : FullProbMMSpace) :
    prodCoupling X Y =
      ⟨⟨X.space.reference.prod Y.space.reference, inferInstance⟩,
        ⟨Measure.fst_prod, Measure.snd_prod⟩⟩ := rfl

/-- For any closed set $S$ and coupling $\pi$, $\Box(X, Y)$ is bounded by
$\max\{\mathrm{dis}(S), 1 - \pi(S)\}$. -/
theorem boxEDist_le_of_isClosed {X Y : FullProbMMSpace}
    (π : TauCeti.Coupling X.probMeasure Y.probMeasure)
    {S : Set (X.carrier × Y.carrier)} (hS : IsClosed S) :
    boxEDist X Y ≤ max (setDistortion S) (1 - (π : Measure (X.carrier × Y.carrier)) S) := by
  rw [boxEDist_def]
  exact iInf₂_le π S |>.trans (iInf_le _ hS)

/-- For any closed set $S$ and coupling $\pi$, $\Box_\succ(X, Y)$ is bounded by
$\max\{\mathrm{dis}_\succ(S), 1 - \pi(S)\}$. -/
theorem orientedBoxEDist_le_of_isClosed {X Y : FullProbMMSpace}
    (π : TauCeti.Coupling X.probMeasure Y.probMeasure)
    {S : Set (X.carrier × Y.carrier)} (hS : IsClosed S) :
    orientedBoxEDist X Y ≤
      max (orientedSetDistortion S) (1 - (π : Measure (X.carrier × Y.carrier)) S) := by
  rw [orientedBoxEDist_def]
  exact iInf₂_le π S |>.trans (iInf_le _ hS)

/-- Extended Box distance is always at most `1`. -/
theorem boxEDist_le_one (X Y : FullProbMMSpace) : boxEDist X Y ≤ 1 := by
  let x₀ : X.carrier := Classical.arbitrary X.carrier
  let y₀ : Y.carrier := Classical.arbitrary Y.carrier
  have hS : IsClosed ({(x₀, y₀)} : Set (X.carrier × Y.carrier)) := isClosed_singleton
  refine (boxEDist_le_of_isClosed (prodCoupling X Y) hS).trans (max_le ?_ tsub_le_self)
  have hne : ({(x₀, y₀)} : Set (X.carrier × Y.carrier)) ≠ ∅ := (Set.singleton_nonempty _).ne_empty
  simp [setDistortion_def, hne]

theorem boxEDist_ne_top (X Y : FullProbMMSpace) : boxEDist X Y ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (boxEDist_le_one X Y)

theorem boxDist_nonneg (X Y : FullProbMMSpace) : 0 ≤ boxDist X Y :=
  ENNReal.toReal_nonneg

theorem boxDist_le_one (X Y : FullProbMMSpace) : boxDist X Y ≤ 1 := by
  rw [boxDist_def]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (boxEDist_le_one X Y)

/-- Extended oriented Box distance is always at most `1`. -/
theorem orientedBoxEDist_le_one (X Y : FullProbMMSpace) : orientedBoxEDist X Y ≤ 1 := by
  refine (orientedBoxEDist_le_of_isClosed (prodCoupling X Y) isClosed_empty).trans
    (max_le ?_ tsub_le_self)
  simp

theorem orientedBoxEDist_ne_top (X Y : FullProbMMSpace) : orientedBoxEDist X Y ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (orientedBoxEDist_le_one X Y)

theorem orientedBoxDist_nonneg (X Y : FullProbMMSpace) : 0 ≤ orientedBoxDist X Y :=
  ENNReal.toReal_nonneg

theorem orientedBoxDist_le_one (X Y : FullProbMMSpace) : orientedBoxDist X Y ≤ 1 := by
  rw [orientedBoxDist_def]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (orientedBoxEDist_le_one X Y)

/-- Oriented Box distance is always bounded above by Box distance:
$\Box_\succ(X, Y) \le \Box(X, Y)$. -/
theorem orientedBoxEDist_le_boxEDist (X Y : FullProbMMSpace) :
    orientedBoxEDist X Y ≤ boxEDist X Y := by
  rw [boxEDist_def]
  refine le_iInf fun π ↦ le_iInf fun S ↦ le_iInf fun hS ↦ ?_
  refine (orientedBoxEDist_le_of_isClosed π hS).trans (max_le_max_right _ ?_)
  by_cases hSne : S = ∅
  · simp [hSne]
  · simp only [setDistortion_def, hSne, ↓reduceIte, orientedSetDistortion_def]
    refine iSup_mono fun p ↦ iSup_mono fun q ↦ ENNReal.ofReal_le_ofReal ?_
    exact (le_abs_self _).trans_eq (abs_sub_comm _ _)

theorem orientedBoxDist_le_boxDist (X Y : FullProbMMSpace) :
    orientedBoxDist X Y ≤ boxDist X Y := by
  rw [orientedBoxDist_def, boxDist_def]
  exact ENNReal.toReal_mono (boxEDist_ne_top X Y) (orientedBoxEDist_le_boxEDist X Y)

/-- Self Box distance vanishes: $\Box(X, X) = 0$. -/
@[simp]
theorem boxEDist_self (X : FullProbMMSpace) : boxEDist X X = 0 := by
  rw [← nonpos_iff_eq_zero]
  let π : TauCeti.Coupling X.probMeasure X.probMeasure :=
    ⟨⟨X.space.reference.diagonalCoupling, inferInstance⟩,
      X.space.reference.isCoupling_diagonalCoupling⟩
  let S : Set (X.carrier × X.carrier) := {p | p.1 = p.2}
  have hS : IsClosed S := isClosed_diagonal
  refine (boxEDist_le_of_isClosed π hS).trans ?_
  have hdist : setDistortion S = 0 := by
    have hSne : S ≠ ∅ :=
      Set.Nonempty.ne_empty ⟨(Classical.arbitrary X.carrier, Classical.arbitrary X.carrier), rfl⟩
    simp only [setDistortion_def, hSne, ↓reduceIte, ENNReal.iSup_eq_zero, ENNReal.ofReal_eq_zero]
    rintro ⟨⟨x₁, x₂⟩, hx⟩ ⟨⟨y₁, y₂⟩, hy⟩
    change x₁ = x₂ at hx; change y₁ = y₂ at hy; subst hx hy; simp
  have hmass : (π : Measure (X.carrier × X.carrier)) S = 1 := by
    change X.space.reference.diagonalCoupling S = 1
    rw [Measure.diagonalCoupling_apply _ hS.measurableSet]
    simp [S]
  simp [hdist, hmass]

@[simp]
theorem boxDist_self (X : FullProbMMSpace) : boxDist X X = 0 := by
  simp [boxDist_def]

@[simp]
theorem orientedBoxEDist_self (X : FullProbMMSpace) : orientedBoxEDist X X = 0 :=
  nonpos_iff_eq_zero.mp ((orientedBoxEDist_le_boxEDist X X).trans_eq (boxEDist_self X))

@[simp]
theorem orientedBoxDist_self (X : FullProbMMSpace) : orientedBoxDist X X = 0 := by
  simp [orientedBoxDist_def]

/-- Symmetry of Box distance: $\Box(X, Y) = \Box(Y, X)$. -/
theorem boxEDist_comm (X Y : FullProbMMSpace) : boxEDist X Y = boxEDist Y X := by
  suffices h : ∀ A B : FullProbMMSpace, boxEDist A B ≤ boxEDist B A from
    le_antisymm (h X Y) (h Y X)
  intro A B
  rw [boxEDist_def]
  refine le_iInf fun π ↦ le_iInf fun S ↦ le_iInf fun hS ↦ ?_
  let mπ : Measure (B.carrier × A.carrier) := (π : Measure (B.carrier × A.carrier))
  let π' : TauCeti.Coupling A.probMeasure B.probMeasure :=
    ⟨⟨mπ.map Prod.swap,
      ⟨by rw [Measure.map_apply continuous_swap.measurable MeasurableSet.univ, Set.preimage_univ]
          exact measure_univ⟩⟩,
      ⟨by change (mπ.map Prod.swap).fst = A.space.reference
          rw [Measure.fst_map_swap]; exact π.property.snd_eq,
       by change (mπ.map Prod.swap).snd = B.space.reference
          rw [Measure.snd_map_swap]; exact π.property.fst_eq⟩⟩
  let S' : Set (A.carrier × B.carrier) := Prod.swap ⁻¹' S
  have hS' : IsClosed S' := hS.preimage continuous_swap
  refine (boxEDist_le_of_isClosed π' hS').trans ?_
  have hdist : setDistortion S' ≤ setDistortion S := by
    by_cases hSne : S = ∅
    · subst hSne; simp [S']
    · have hS'ne : S' ≠ ∅ := by
        obtain ⟨⟨b, a⟩, hba⟩ := Set.ne_empty_iff_nonempty.mp hSne
        exact Set.Nonempty.ne_empty ⟨(a, b), hba⟩
      simp only [setDistortion_def, hSne, hS'ne, ↓reduceIte, iSup_le_iff]
      rintro ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩
      simpa [abs_sub_comm] using le_iSup₂ (f := fun (p : S) (q : S) ↦
        ENNReal.ofReal |dist p.val.1 q.val.1 - dist p.val.2 q.val.2|) ⟨(b₁, a₁), h₁⟩ ⟨(b₂, a₂), h₂⟩
  have hmass : (π' : Measure (A.carrier × B.carrier)) S' =
      (π : Measure (B.carrier × A.carrier)) S := by
    change (mπ.map Prod.swap) S' = mπ S
    exact Measure.map_apply continuous_swap.measurable hS'.measurableSet
  exact max_le_max hdist (by rw [hmass])

theorem boxDist_comm (X Y : FullProbMMSpace) : boxDist X Y = boxDist Y X := by
  simp [boxDist_def, boxEDist_comm]

/-! ### Part 3: Compact Gluing and Triangle Inequalities -/

private theorem exists_glue_compact_prod {X Y Z : FullProbMMSpace}
    (π₁₂ : TauCeti.Coupling X.probMeasure Y.probMeasure)
    (π₂₃ : TauCeti.Coupling Y.probMeasure Z.probMeasure)
    {S₁₂ : Set (X.carrier × Y.carrier)} (hS₁₂ : IsClosed S₁₂)
    {S₂₃ : Set (Y.carrier × Z.carrier)} (hS₂₃ : IsClosed S₂₃)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ (π₁₃ : TauCeti.Coupling X.probMeasure Z.probMeasure)
      (K₁₃ : Set (X.carrier × Z.carrier)),
      IsClosed K₁₃ ∧
      (∀ p ∈ K₁₃, ∃ y : Y.carrier, (p.1, y) ∈ S₁₂ ∧ (y, p.2) ∈ S₂₃) ∧
      1 - (π₁₃ : Measure (X.carrier × Z.carrier)) K₁₃ ≤
        (1 - (π₁₂ : Measure (X.carrier × Y.carrier)) S₁₂) +
          (1 - (π₂₃ : Measure (Y.carrier × Z.carrier)) S₂₃) + δ := by
  have hδ2 : δ / 2 ≠ 0 := (ENNReal.half_pos hδ.ne').ne'
  obtain ⟨K₁₂, hK₁₂_sub, hK₁₂_comp, hK₁₂_lt⟩ :=
    hS₁₂.measurableSet.exists_isCompact_lt_add
      (measure_ne_top (π₁₂ : Measure (X.carrier × Y.carrier)) S₁₂) hδ2
  obtain ⟨K₂₃, hK₂₃_sub, hK₂₃_comp, hK₂₃_lt⟩ :=
    hS₂₃.measurableSet.exists_isCompact_lt_add
      (measure_ne_top (π₂₃ : Measure (Y.carrier × Z.carrier)) S₂₃) hδ2
  have hmarg : (π₁₂ : Measure (X.carrier × Y.carrier)).snd =
      (π₂₃ : Measure (Y.carrier × Z.carrier)).fst :=
    π₁₂.property.snd_eq.trans π₂₃.property.fst_eq.symm
  obtain ⟨γ, hγ₁₂, hγ₂₃⟩ :=
    MeasureTheory.Measure.exists_glue_of_standardBorel_right
      (π₁₂ : Measure (X.carrier × Y.carrier))
      (π₂₃ : Measure (Y.carrier × Z.carrier)) hmarg
  have hγ_univ : γ Set.univ = 1 := by
    have hsnd : γ.snd Set.univ = 1 := by rw [hγ₂₃]; exact measure_univ
    rwa [Measure.snd, Measure.map_apply measurable_snd MeasurableSet.univ,
      Set.preimage_univ] at hsnd
  have : IsProbabilityMeasure γ := ⟨hγ_univ⟩
  let p₁₃ : X.carrier × Y.carrier × Z.carrier → X.carrier × Z.carrier := Prod.map id Prod.snd
  have hp₁₃_cont : Continuous p₁₃ := continuous_id.prodMap continuous_snd
  have hπ₁₃_prob : IsProbabilityMeasure (γ.map p₁₃) :=
    ⟨by rw [Measure.map_apply hp₁₃_cont.measurable MeasurableSet.univ, Set.preimage_univ]
        exact measure_univ⟩
  let π₁₃ : TauCeti.Coupling X.probMeasure Z.probMeasure :=
    ⟨⟨γ.map p₁₃, hπ₁₃_prob⟩,
      ⟨(MeasureTheory.Measure.fst_map_prodMap_id_snd hγ₁₂).trans π₁₂.property.fst_eq,
       (MeasureTheory.Measure.snd_map_prodMap_id_snd hγ₂₃).trans π₂₃.property.snd_eq⟩⟩
  let W : Set (X.carrier × Y.carrier × Z.carrier) :=
    (Prod.map id Prod.fst ⁻¹' K₁₂) ∩ (Prod.snd ⁻¹' K₂₃)
  have hW_closed : IsClosed W :=
    (hK₁₂_comp.isClosed.preimage (continuous_id.prodMap continuous_fst)).inter
      (hK₂₃_comp.isClosed.preimage continuous_snd)
  have hW_sub : W ⊆ (Prod.fst '' K₁₂) ×ˢ ((Prod.snd '' K₁₂) ×ˢ (Prod.snd '' K₂₃)) := by
    rintro ⟨x, y, z⟩ ⟨hxy, hyz⟩
    exact ⟨⟨(x, y), hxy, rfl⟩, ⟨(x, y), hxy, rfl⟩, ⟨(y, z), hyz, rfl⟩⟩
  have hW_comp : IsCompact W :=
    ((hK₁₂_comp.image continuous_fst).prod
      ((hK₁₂_comp.image continuous_snd).prod (hK₂₃_comp.image continuous_snd))).of_isClosed_subset
      hW_closed hW_sub
  let K₁₃ : Set (X.carrier × Z.carrier) := p₁₃ '' W
  have hK₁₃_comp : IsCompact K₁₃ := hW_comp.image hp₁₃_cont
  refine ⟨π₁₃, K₁₃, hK₁₃_comp.isClosed, ?_, ?_⟩
  · rintro ⟨x, z⟩ ⟨⟨x', y, z'⟩, ⟨hxy, hyz⟩, hxz⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxz
    exact ⟨y, hK₁₂_sub hxy, hK₂₃_sub hyz⟩
  · have h12 : 1 - (π₁₂ : Measure _) K₁₂ ≤ (1 - (π₁₂ : Measure _) S₁₂) + δ / 2 := by
      rw [tsub_le_iff_right]
      calc (1 : ℝ≥0∞) ≤ (1 - (π₁₂ : Measure _) S₁₂) + (π₁₂ : Measure _) S₁₂ := le_tsub_add
        _ ≤ (1 - (π₁₂ : Measure _) S₁₂) + ((π₁₂ : Measure _) K₁₂ + δ / 2) :=
            add_le_add_right hK₁₂_lt.le _
        _ = (1 - (π₁₂ : Measure _) S₁₂) + δ / 2 + (π₁₂ : Measure _) K₁₂ := by ac_rfl
    have h23 : 1 - (π₂₃ : Measure _) K₂₃ ≤ (1 - (π₂₃ : Measure _) S₂₃) + δ / 2 := by
      rw [tsub_le_iff_right]
      calc (1 : ℝ≥0∞) ≤ (1 - (π₂₃ : Measure _) S₂₃) + (π₂₃ : Measure _) S₂₃ := le_tsub_add
        _ ≤ (1 - (π₂₃ : Measure _) S₂₃) + ((π₂₃ : Measure _) K₂₃ + δ / 2) :=
            add_le_add_right hK₂₃_lt.le _
        _ = (1 - (π₂₃ : Measure _) S₂₃) + δ / 2 + (π₂₃ : Measure _) K₂₃ := by ac_rfl
    have hK₁₂_meas : (π₁₂ : Measure _) K₁₂ᶜ = 1 - (π₁₂ : Measure _) K₁₂ :=
      prob_compl_eq_one_sub hK₁₂_comp.isClosed.measurableSet
    have hK₂₃_meas : (π₂₃ : Measure _) K₂₃ᶜ = 1 - (π₂₃ : Measure _) K₂₃ :=
      prob_compl_eq_one_sub hK₂₃_comp.isClosed.measurableSet
    have hK₁₃_meas : (π₁₃ : Measure _) K₁₃ᶜ = 1 - (π₁₃ : Measure _) K₁₃ :=
      prob_compl_eq_one_sub hK₁₃_comp.isClosed.measurableSet
    rw [← hK₁₃_meas]
    calc (π₁₃ : Measure _) K₁₃ᶜ
        = γ (p₁₃ ⁻¹' K₁₃ᶜ) :=
          Measure.map_apply hp₁₃_cont.measurable hK₁₃_comp.isClosed.measurableSet.compl
      _ ≤ γ Wᶜ := measure_mono fun w hw hmem ↦ hw (mem_image_of_mem p₁₃ hmem)
      _ ≤ γ (Prod.map id Prod.fst ⁻¹' K₁₂ᶜ) + γ (Prod.snd ⁻¹' K₂₃ᶜ) := by
          rw [show Wᶜ = (Prod.map id Prod.fst ⁻¹' K₁₂ᶜ) ∪ (Prod.snd ⁻¹' K₂₃ᶜ) by ext; simp [W]]
          exact measure_union_le _ _
      _ = (π₁₂ : Measure _) K₁₂ᶜ + (π₂₃ : Measure _) K₂₃ᶜ := by
          rw [← hγ₁₂, ← hγ₂₃, Measure.snd,
            Measure.map_apply (continuous_id.prodMap continuous_fst).measurable
              hK₁₂_comp.isClosed.measurableSet.compl,
            Measure.map_apply continuous_snd.measurable hK₂₃_comp.isClosed.measurableSet.compl]
      _ = (1 - (π₁₂ : Measure _) K₁₂) + (1 - (π₂₃ : Measure _) K₂₃) := by
          rw [hK₁₂_meas, hK₂₃_meas]
      _ ≤ ((1 - (π₁₂ : Measure _) S₁₂) + δ / 2) + ((1 - (π₂₃ : Measure _) S₂₃) + δ / 2) :=
          add_le_add h12 h23
      _ = (1 - (π₁₂ : Measure _) S₁₂) + (1 - (π₂₃ : Measure _) S₂₃) + (δ / 2 + δ / 2) := by
          ac_rfl
      _ = (1 - (π₁₂ : Measure _) S₁₂) + (1 - (π₂₃ : Measure _) S₂₃) + δ := by
          rw [ENNReal.add_halves]

private lemma thirds_sum_eq (a : ℝ≥0∞) : a / 3 + a / 3 + a / 3 = a := by
  calc a / 3 + a / 3 + a / 3 = (a / 3) * 3 := by ring
    _ = a := ENNReal.div_mul_cancel (by norm_num) (by norm_num)

/-- Triangle inequality for the extended Box distance:
$\Box(X, Z) \le \Box(X, Y) + \Box(Y, Z)$. -/
theorem boxEDist_triangle (X Y Z : FullProbMMSpace) :
    boxEDist X Z ≤ boxEDist X Y + boxEDist Y Z := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε3 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 3 := ENNReal.div_pos (ENNReal.coe_ne_zero.mpr hε.ne')
    (by norm_num)
  have hlt1 : boxEDist X Y < boxEDist X Y + (ε : ℝ≥0∞) / 3 :=
    ENNReal.lt_add_right (boxEDist_ne_top X Y) hε3.ne'
  have hlt2 : boxEDist Y Z < boxEDist Y Z + (ε : ℝ≥0∞) / 3 :=
    ENNReal.lt_add_right (boxEDist_ne_top Y Z) hε3.ne'
  rw [boxEDist_def] at hlt1 hlt2
  obtain ⟨π₁₂, S₁₂, hS₁₂, hbd₁₂⟩ := by simpa only [iInf_lt_iff] using hlt1
  obtain ⟨π₂₃, S₂₃, hS₂₃, hbd₂₃⟩ := by simpa only [iInf_lt_iff] using hlt2
  by_cases h12_empty : S₁₂ = ∅
  · simp [h12_empty] at hbd₁₂
  by_cases h23_empty : S₂₃ = ∅
  · simp [h23_empty] at hbd₂₃
  obtain ⟨π₁₃, K₁₃, hK₁₃, hK₁₃_sub, hK₁₃_mass⟩ :=
    exists_glue_compact_prod π₁₂ π₂₃ hS₁₂ hS₂₃ hε3
  have hbd₁₂' : max (setDistortion S₁₂) (1 - (π₁₂ : Measure _) S₁₂) ≤
      boxEDist X Y + (ε : ℝ≥0∞) / 3 := by
    simpa only [← boxEDist_def] using hbd₁₂.le
  have hbd₂₃' : max (setDistortion S₂₃) (1 - (π₂₃ : Measure _) S₂₃) ≤
      boxEDist Y Z + (ε : ℝ≥0∞) / 3 := by
    simpa only [← boxEDist_def] using hbd₂₃.le
  have hmass_bd : (1 - (π₁₂ : Measure _) S₁₂) + (1 - (π₂₃ : Measure _) S₂₃) + (ε : ℝ≥0∞) / 3 ≤
      boxEDist X Y + boxEDist Y Z + ε := by
    calc (1 - (π₁₂ : Measure _) S₁₂) + (1 - (π₂₃ : Measure _) S₂₃) + (ε : ℝ≥0∞) / 3
        ≤ (boxEDist X Y + (ε : ℝ≥0∞) / 3) + (boxEDist Y Z + (ε : ℝ≥0∞) / 3) +
            (ε : ℝ≥0∞) / 3 :=
          add_le_add
            (add_le_add ((le_max_right _ _).trans hbd₁₂') ((le_max_right _ _).trans hbd₂₃'))
            le_rfl
      _ = boxEDist X Y + boxEDist Y Z + ((ε : ℝ≥0∞) / 3 + (ε : ℝ≥0∞) / 3 + (ε : ℝ≥0∞) / 3) := by
          ac_rfl
      _ = boxEDist X Y + boxEDist Y Z + ε := by rw [thirds_sum_eq]
  by_cases hK₁₃_empty : K₁₃ = ∅
  · have hmass1 : (1 : ℝ≥0∞) ≤ (1 - (π₁₂ : Measure _) S₁₂) + (1 - (π₂₃ : Measure _) S₂₃) +
        (ε : ℝ≥0∞) / 3 := by simpa [hK₁₃_empty] using hK₁₃_mass
    exact (boxEDist_le_one X Z).trans (hmass1.trans hmass_bd)
  · refine (boxEDist_le_of_isClosed π₁₃ hK₁₃).trans (max_le ?_ (hK₁₃_mass.trans hmass_bd))
    simp only [setDistortion_def, hK₁₃_empty, ↓reduceIte, iSup_le_iff]
    rintro ⟨⟨x₁, z₁⟩, h₁⟩ ⟨⟨x₂, z₂⟩, h₂⟩
    obtain ⟨y₁, hy₁_12, hy₁_23⟩ := hK₁₃_sub _ h₁
    obtain ⟨y₂, hy₂_12, hy₂_23⟩ := hK₁₃_sub _ h₂
    have hd1 : ENNReal.ofReal |dist x₁ x₂ - dist y₁ y₂| ≤ setDistortion S₁₂ := by
      simp only [setDistortion_def, h12_empty, ↓reduceIte]
      exact le_iSup₂ (f := fun (p : S₁₂) (q : S₁₂) ↦
        ENNReal.ofReal |dist p.val.1 q.val.1 -
          dist p.val.2 q.val.2|) ⟨(x₁, y₁), hy₁_12⟩ ⟨(x₂, y₂), hy₂_12⟩
    have hd2 : ENNReal.ofReal |dist y₁ y₂ - dist z₁ z₂| ≤ setDistortion S₂₃ := by
      simp only [setDistortion_def, h23_empty, ↓reduceIte]
      exact le_iSup₂ (f := fun (p : S₂₃) (q : S₂₃) ↦
        ENNReal.ofReal |dist p.val.1 q.val.1 -
          dist p.val.2 q.val.2|) ⟨(y₁, z₁), hy₁_23⟩ ⟨(y₂, z₂), hy₂_23⟩
    calc ENNReal.ofReal |dist x₁ x₂ - dist z₁ z₂|
        ≤ ENNReal.ofReal (|dist x₁ x₂ - dist y₁ y₂| + |dist y₁ y₂ - dist z₁ z₂|) :=
          ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
      _ = ENNReal.ofReal |dist x₁ x₂ - dist y₁ y₂| + ENNReal.ofReal |dist y₁ y₂ - dist z₁ z₂| :=
          ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
      _ ≤ setDistortion S₁₂ + setDistortion S₂₃ := add_le_add hd1 hd2
      _ ≤ (boxEDist X Y + (ε : ℝ≥0∞) / 3) + (boxEDist Y Z + (ε : ℝ≥0∞) / 3) :=
          add_le_add ((le_max_left _ _).trans hbd₁₂') ((le_max_left _ _).trans hbd₂₃')
      _ = boxEDist X Y + boxEDist Y Z + ((ε : ℝ≥0∞) / 3 + (ε : ℝ≥0∞) / 3) := by ac_rfl
      _ ≤ boxEDist X Y + boxEDist Y Z + ((ε : ℝ≥0∞) / 3 + (ε : ℝ≥0∞) / 3 + (ε : ℝ≥0∞) / 3) :=
          add_le_add le_rfl (by rw [add_assoc]; exact add_le_add le_rfl le_self_add)
      _ = boxEDist X Y + boxEDist Y Z + ε := by rw [thirds_sum_eq]

/-- Triangle inequality for the real-valued Box distance. -/
theorem boxDist_triangle (X Y Z : FullProbMMSpace) :
    boxDist X Z ≤ boxDist X Y + boxDist Y Z := by
  rw [boxDist_def, boxDist_def, boxDist_def,
    ← ENNReal.toReal_add (boxEDist_ne_top X Y) (boxEDist_ne_top Y Z)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨boxEDist_ne_top X Y, boxEDist_ne_top Y Z⟩)
    (boxEDist_triangle X Y Z)

/-- Triangle inequality for the extended oriented Box distance:
$\Box_\succ(X, Z) \le \Box_\succ(X, Y) + \Box_\succ(Y, Z)$. -/
theorem orientedBoxEDist_triangle (X Y Z : FullProbMMSpace) :
    orientedBoxEDist X Z ≤ orientedBoxEDist X Y + orientedBoxEDist Y Z := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε3 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 3 := ENNReal.div_pos (ENNReal.coe_ne_zero.mpr hε.ne')
    (by norm_num)
  have hlt1 : orientedBoxEDist X Y < orientedBoxEDist X Y + (ε : ℝ≥0∞) / 3 :=
    ENNReal.lt_add_right (orientedBoxEDist_ne_top X Y) hε3.ne'
  have hlt2 : orientedBoxEDist Y Z < orientedBoxEDist Y Z + (ε : ℝ≥0∞) / 3 :=
    ENNReal.lt_add_right (orientedBoxEDist_ne_top Y Z) hε3.ne'
  rw [orientedBoxEDist_def] at hlt1 hlt2
  obtain ⟨π₁₂, S₁₂, hS₁₂, hbd₁₂⟩ := by simpa only [iInf_lt_iff] using hlt1
  obtain ⟨π₂₃, S₂₃, hS₂₃, hbd₂₃⟩ := by simpa only [iInf_lt_iff] using hlt2
  obtain ⟨π₁₃, K₁₃, hK₁₃, hK₁₃_sub, hK₁₃_mass⟩ :=
    exists_glue_compact_prod π₁₂ π₂₃ hS₁₂ hS₂₃ hε3
  have hbd₁₂' : max (orientedSetDistortion S₁₂) (1 - (π₁₂ : Measure _) S₁₂) ≤
      orientedBoxEDist X Y + (ε : ℝ≥0∞) / 3 := by
    simpa only [← orientedBoxEDist_def] using hbd₁₂.le
  have hbd₂₃' : max (orientedSetDistortion S₂₃) (1 - (π₂₃ : Measure _) S₂₃) ≤
      orientedBoxEDist Y Z + (ε : ℝ≥0∞) / 3 := by
    simpa only [← orientedBoxEDist_def] using hbd₂₃.le
  have hmass_bd : (1 - (π₁₂ : Measure _) S₁₂) + (1 - (π₂₃ : Measure _) S₂₃) + (ε : ℝ≥0∞) / 3 ≤
      orientedBoxEDist X Y + orientedBoxEDist Y Z + ε := by
    calc (1 - (π₁₂ : Measure _) S₁₂) + (1 - (π₂₃ : Measure _) S₂₃) + (ε : ℝ≥0∞) / 3
        ≤ (orientedBoxEDist X Y + (ε : ℝ≥0∞) / 3) +
            (orientedBoxEDist Y Z + (ε : ℝ≥0∞) / 3) + (ε : ℝ≥0∞) / 3 :=
          add_le_add
            (add_le_add ((le_max_right _ _).trans hbd₁₂') ((le_max_right _ _).trans hbd₂₃'))
            le_rfl
      _ = orientedBoxEDist X Y + orientedBoxEDist Y Z +
            ((ε : ℝ≥0∞) / 3 + (ε : ℝ≥0∞) / 3 + (ε : ℝ≥0∞) / 3) := by ac_rfl
      _ = orientedBoxEDist X Y + orientedBoxEDist Y Z + ε := by rw [thirds_sum_eq]
  refine (orientedBoxEDist_le_of_isClosed π₁₃ hK₁₃).trans
    (max_le ?_ (hK₁₃_mass.trans hmass_bd))
  simp only [orientedSetDistortion_def, iSup_le_iff]
  rintro ⟨⟨x₁, z₁⟩, h₁⟩ ⟨⟨x₂, z₂⟩, h₂⟩
  obtain ⟨y₁, hy₁_12, hy₁_23⟩ := hK₁₃_sub _ h₁
  obtain ⟨y₂, hy₂_12, hy₂_23⟩ := hK₁₃_sub _ h₂
  have hd1 : ENNReal.ofReal (dist y₁ y₂ - dist x₁ x₂) ≤ orientedSetDistortion S₁₂ := by
    rw [orientedSetDistortion_def]
    exact le_iSup₂ (f := fun (p : S₁₂) (q : S₁₂) ↦
      ENNReal.ofReal (dist p.val.2 q.val.2 -
        dist p.val.1 q.val.1)) ⟨(x₁, y₁), hy₁_12⟩ ⟨(x₂, y₂), hy₂_12⟩
  have hd2 : ENNReal.ofReal (dist z₁ z₂ - dist y₁ y₂) ≤ orientedSetDistortion S₂₃ := by
    rw [orientedSetDistortion_def]
    exact le_iSup₂ (f := fun (p : S₂₃) (q : S₂₃) ↦
      ENNReal.ofReal (dist p.val.2 q.val.2 -
        dist p.val.1 q.val.1)) ⟨(y₁, z₁), hy₁_23⟩ ⟨(y₂, z₂), hy₂_23⟩
  calc ENNReal.ofReal (dist z₁ z₂ - dist x₁ x₂)
      = ENNReal.ofReal ((dist y₁ y₂ - dist x₁ x₂) + (dist z₁ z₂ - dist y₁ y₂)) := by
          congr 1; ring
    _ ≤ ENNReal.ofReal (dist y₁ y₂ - dist x₁ x₂) + ENNReal.ofReal (dist z₁ z₂ - dist y₁ y₂) :=
        ENNReal.ofReal_add_le
    _ ≤ orientedSetDistortion S₁₂ + orientedSetDistortion S₂₃ := add_le_add hd1 hd2
    _ ≤ (orientedBoxEDist X Y + (ε : ℝ≥0∞) / 3) + (orientedBoxEDist Y Z + (ε : ℝ≥0∞) / 3) :=
        add_le_add ((le_max_left _ _).trans hbd₁₂') ((le_max_left _ _).trans hbd₂₃')
    _ = orientedBoxEDist X Y + orientedBoxEDist Y Z + ((ε : ℝ≥0∞) / 3 + (ε : ℝ≥0∞) / 3) := by
        ac_rfl
    _ ≤ orientedBoxEDist X Y + orientedBoxEDist Y Z +
          ((ε : ℝ≥0∞) / 3 + (ε : ℝ≥0∞) / 3 + (ε : ℝ≥0∞) / 3) :=
        add_le_add le_rfl (by rw [add_assoc]; exact add_le_add le_rfl le_self_add)
    _ = orientedBoxEDist X Y + orientedBoxEDist Y Z + ε := by rw [thirds_sum_eq]

/-- Triangle inequality for the real-valued oriented Box distance. -/
theorem orientedBoxDist_triangle (X Y Z : FullProbMMSpace) :
    orientedBoxDist X Z ≤ orientedBoxDist X Y + orientedBoxDist Y Z := by
  rw [orientedBoxDist_def, orientedBoxDist_def, orientedBoxDist_def,
    ← ENNReal.toReal_add (orientedBoxEDist_ne_top X Y) (orientedBoxEDist_ne_top Y Z)]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨orientedBoxEDist_ne_top X Y, orientedBoxEDist_ne_top Y Z⟩)
    (orientedBoxEDist_triangle X Y Z)

end BoxAndOrder

end MetricMeasure

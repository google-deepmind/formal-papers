/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.ContinuousMap

import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Jointly Measurable Continuous Versions of Conditional Expectations

Let $(\Omega, \mathcal{F}, P)$ be a measure space, let $\mathcal{G} \subseteq \mathcal{F}$ be
a sub-$\sigma$-algebra, and let $L : \Omega \times \mathcal{K} \to \mathbb{R}$ be a random field
whose sample paths $k \mapsto L(\omega, k)$ are continuous $P$-almost surely and satisfy an
integrable envelope condition. Taking conditional expectations pointwise for each fixed parameter
$k \in \mathcal{K}$ yields a separate $P$-a.s. equivalence class for each $k$, whose null sets may
depend on $k$ and whose unbundled dependence need not be continuous in $k$ or jointly measurable.

Following Rásonyi and Stettner (2005, Lemma A.3) and Neveu (1975, Proposition V.2.5), this
module embeds $L$ into the separable Banach space $C(\mathcal{K}, \mathbb{R})$ of continuous
real-valued functions on a compact metrizable space $\mathcal{K}$, constructs a Bochner-integrable
$C(\mathcal{K}, \mathbb{R})$-valued random element via `ContinuousMap.mkD`, extracts its
Bochner conditional expectation $P[L \mid \mathcal{G}]$ in $C(\mathcal{K}, \mathbb{R})$, and
glues compact cube versions over $\mathbb{R}^d$ (`Fin d → ℝ`) into an everywhere-continuous,
jointly $(\mathcal{G} \otimes \mathcal{B}(\mathbb{R}^d))$-measurable conditional expectation.
All results are proved under standard Lean axioms.

## Main definitions

* `MeasureTheory.unitIntervalCondExpField`, `MeasureTheory.unitIntervalCondExpTarget`: explicit
  compact-domain test field `(ω, k) ↦ (ω : ℝ) * (k : ℝ)` on `unitInterval × unitInterval` and its
  conditional expectation `(1 / 2) * (k : ℝ)` given `⊥`.
* `MeasureTheory.unitIntervalPiRealCondExpField`, `MeasureTheory.unitIntervalPiRealCondExpTarget`:
  explicit Euclidean-domain test field `(ω, x) ↦ (ω : ℝ) * x 0` on
  `unitInterval × (Fin 1 → ℝ)` and its conditional expectation `(1 / 2) * x 0` given `⊥`.

## Main results

* `MeasureTheory.aestronglyMeasurable_continuousMap_mkD`,
  `MeasureTheory.integrable_continuousMap_mkD_of_bound`,
  `MeasureTheory.integrable_continuousMap_mkD_iff_integrable_iSup`: strong $P$-a.e. measurability
  and Bochner integrability criteria in $C(\mathcal{K}, \mathbb{R})$.
* `MeasureTheory.ae_forall_eq_of_ae_eq_continuous`,
  `MeasureTheory.ae_forall_le_of_ae_le_continuous`: simultaneous almost-sure equality and
  inequality upgrades on separable topological parameter spaces.
* `MeasureTheory.exists_continuous_condExp_of_compact`,
  `MeasureTheory.exists_continuous_condExp_of_integrable_iSup`,
  `MeasureTheory.exists_continuous_condExp_of_compact_of_bound_const`,
  `MeasureTheory.exists_continuous_condExp_of_compact_setIntegral`: Rásonyi–Stettner Lemma A.3
  producing an everywhere-continuous, jointly $(\mathcal{G} \otimes \mathcal{B}(\mathcal{K}))$-
  measurable conditional expectation version and its set-integral characterization.
* `MeasureTheory.ae_forall_le_of_ae_le_continuous_condExp`,
  `MeasureTheory.ae_forall_abs_le_condExp_of_continuous`: simultaneous monotonicity and conditional
  envelope bounds for continuous conditional expectation versions.
* `MeasureTheory.exists_continuous_condExp_piReal`: Euclidean cube-gluing theorem on
  `Fin d → ℝ` under local integrable bounds without assuming measure completeness.
* `MeasureTheory.exists_continuous_condExp_unitInterval_witness`,
  `MeasureTheory.exists_continuous_condExp_piReal_unitInterval_witness`: concrete realizations on
  `unitInterval` with trivial conditioning $\sigma$-algebra `⊥`.

## References

* M. Rásonyi and Ł. Stettner, *On utility maximization in discrete-time financial market models*,
  Annals of Applied Probability 15 (2005), 1367–1395, Lemma A.3, `doi:10.1214/105051605000000089`,
  `arXiv:math/0505243`.
* J. Neveu, *Discrete-Parameter Martingales*, North-Holland, Amsterdam, 1975, Proposition V.2.5,
  `doi:10.1016/s0924-6509(09)x7006-6`.
* Lóránt Nagy, Miklós Rásonyi, *On the utility problem in a market where price impact is
  transient*, arXiv:2511.12093 (2025) (source licensed under CC BY 4.0).

## Tags

conditional expectation, continuous version, joint measurability, cube gluing
-/

public section

open Filter Set TopologicalSpace
open scoped MeasureTheory Topology

namespace MeasureTheory

section ContinuousMapMeasurability

private lemma abs_le_iSup_of_continuous
    {𝒦 : Type*} [TopologicalSpace 𝒦] [CompactSpace 𝒦]
    {f : 𝒦 → ℝ} (hf : Continuous f) (k : 𝒦) :
    |f k| ≤ ⨆ y : 𝒦, |f y| := by
  have h_bdd : BddAbove (Set.range fun y : 𝒦 ↦ |f y|) := by
    rw [← Set.image_univ]
    exact (isCompact_univ.image hf.abs).bddAbove
  exact le_ciSup h_bdd k

/-- If a real-valued random field `L : Ω → 𝒦 → ℝ` on a compact metrizable parameter space `𝒦`
has `P`-almost surely continuous sample paths and each marginal `ω ↦ L ω k` is `P`-a.e.
measurable, then `ω ↦ ContinuousMap.mkD (L ω) g` is `P`-a.e. strongly measurable into the
Banach space `C(𝒦, ℝ)`. -/
theorem aestronglyMeasurable_continuousMap_mkD
    {Ω 𝒦 : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    [TopologicalSpace 𝒦] [CompactSpace 𝒦] [T2Space 𝒦] [SecondCountableTopology 𝒦]
    {L : Ω → 𝒦 → ℝ} (hcont : ∀ᵐ ω ∂P, Continuous (L ω))
    (hmeas : ∀ k : 𝒦, AEMeasurable (fun ω ↦ L ω k) P) (g : C(𝒦, ℝ)) :
    AEStronglyMeasurable (fun ω ↦ ContinuousMap.mkD (L ω) g) P := by
  have h_eval_null : ∀ k : 𝒦,
      NullMeasurable (fun ω ↦ ContinuousMap.mkD (L ω) g k) P := by
    intro k
    have h_ae_eq :
        (fun ω ↦ L ω k) =ᵐ[P] fun ω ↦ ContinuousMap.mkD (L ω) g k := by
      filter_upwards [hcont] with ω hω
      simp [ContinuousMap.mkD_apply_of_continuous hω]
    exact ((hmeas k).congr h_ae_eq).nullMeasurable
  have h_null : NullMeasurable (fun ω ↦ ContinuousMap.mkD (L ω) g) P :=
    ContinuousMap.measurable_iff_eval.mpr h_eval_null
  have h_sep : IsSeparable (Set.univ : Set C(𝒦, ℝ)) :=
    TopologicalSpace.isSeparable_univ_iff.mpr inferInstance
  exact aestronglyMeasurable_iff_nullMeasurable_separable.mpr
    ⟨h_null, Set.univ, h_sep, ae_of_all P fun _ ↦ Set.mem_univ _⟩

/-- If `L : Ω → 𝒦 → ℝ` has `P`-a.s. continuous sample paths on a compact metrizable space `𝒦`,
`P`-a.e. measurable marginals, and is dominated `P`-a.s. uniformly in `k` by a `P`-integrable
function `M`, then `ω ↦ ContinuousMap.mkD (L ω) g` is Bochner integrable in `C(𝒦, ℝ)`. -/
theorem integrable_continuousMap_mkD_of_bound
    {Ω 𝒦 : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    [TopologicalSpace 𝒦] [CompactSpace 𝒦] [T2Space 𝒦] [SecondCountableTopology 𝒦]
    {L : Ω → 𝒦 → ℝ} (hcont : ∀ᵐ ω ∂P, Continuous (L ω))
    (hmeas : ∀ k : 𝒦, AEMeasurable (fun ω ↦ L ω k) P)
    {M : Ω → ℝ} (hM : Integrable M P)
    (hbound : ∀ᵐ ω ∂P, ∀ k : 𝒦, |L ω k| ≤ M ω) (g : C(𝒦, ℝ)) :
    Integrable (fun ω ↦ ContinuousMap.mkD (L ω) g) P := by
  refine ⟨aestronglyMeasurable_continuousMap_mkD hcont hmeas g, ?_⟩
  refine ContinuousMap.hasFiniteIntegral_mkD_of_bound L g hcont M hM.hasFiniteIntegral ?_
  filter_upwards [hbound] with ω hω k
  simpa [Real.norm_eq_abs] using hω k

/-- Under `P`-a.s. continuity on a compact metrizable space `𝒦` and `P`-a.e. measurability of
all marginals, Bochner integrability of `ω ↦ ContinuousMap.mkD (L ω) g` in `C(𝒦, ℝ)` is
equivalent to integrability of the pathwise supremum `ω ↦ ⨆ k : 𝒦, |L ω k|`. -/
theorem integrable_continuousMap_mkD_iff_integrable_iSup
    {Ω 𝒦 : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    [TopologicalSpace 𝒦] [CompactSpace 𝒦] [T2Space 𝒦] [SecondCountableTopology 𝒦]
    {L : Ω → 𝒦 → ℝ} (hcont : ∀ᵐ ω ∂P, Continuous (L ω))
    (hmeas : ∀ k : 𝒦, AEMeasurable (fun ω ↦ L ω k) P) (g : C(𝒦, ℝ)) :
    Integrable (fun ω ↦ ContinuousMap.mkD (L ω) g) P ↔
      Integrable (fun ω ↦ ⨆ k : 𝒦, |L ω k|) P := by
  constructor
  · intro hInt
    refine hInt.norm.congr ?_
    filter_upwards [hcont] with ω hω
    rw [ContinuousMap.norm_eq_iSup_norm]
    refine iSup_congr fun k ↦ ?_
    simp [ContinuousMap.mkD_apply_of_continuous hω, Real.norm_eq_abs]
  · intro hSup
    refine integrable_continuousMap_mkD_of_bound hcont hmeas hSup ?_ g
    filter_upwards [hcont] with ω hω k
    exact abs_le_iSup_of_continuous hω k

end ContinuousMapMeasurability

section SimultaneousAE

/-- Two `P`-a.s. continuous random fields on a separable topological space that agree `P`-a.s. at
each fixed parameter agree `P`-a.s. simultaneously for all parameters. -/
theorem ae_forall_eq_of_ae_eq_continuous
    {Ω 𝒦 : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    [TopologicalSpace 𝒦] [SeparableSpace 𝒦]
    {f g : Ω → 𝒦 → ℝ}
    (hf : ∀ᵐ ω ∂P, Continuous (f ω)) (hg : ∀ᵐ ω ∂P, Continuous (g ω))
    (heq : ∀ k : 𝒦, (fun ω ↦ f ω k) =ᵐ[P] fun ω ↦ g ω k) :
    ∀ᵐ ω ∂P, ∀ k : 𝒦, f ω k = g ω k := by
  obtain ⟨s, hs_count, hs_dense⟩ := TopologicalSpace.exists_countable_dense 𝒦
  have : Countable s := hs_count.to_subtype
  have h_dense_ae : ∀ᵐ ω ∂P, ∀ q : s, f ω q.val = g ω q.val :=
    ae_all_iff.mpr fun q ↦ heq q.val
  filter_upwards [hf, hg, h_dense_ae] with ω hfω hgω hω k
  exact congrFun (Continuous.ext_on hs_dense hfω hgω (fun q hq ↦ hω ⟨q, hq⟩)) k

/-- Two `P`-a.s. continuous random fields on a separable topological space satisfying
`f · k ≤ g · k` `P`-a.s. at each fixed parameter satisfy `f ω k ≤ g ω k` simultaneously for all
parameters `k` `P`-a.s. -/
theorem ae_forall_le_of_ae_le_continuous
    {Ω 𝒦 : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    [TopologicalSpace 𝒦] [SeparableSpace 𝒦]
    {f g : Ω → 𝒦 → ℝ}
    (hf : ∀ᵐ ω ∂P, Continuous (f ω)) (hg : ∀ᵐ ω ∂P, Continuous (g ω))
    (hle : ∀ k : 𝒦, (fun ω ↦ f ω k) ≤ᵐ[P] fun ω ↦ g ω k) :
    ∀ᵐ ω ∂P, ∀ k : 𝒦, f ω k ≤ g ω k := by
  obtain ⟨s, hs_count, hs_dense⟩ := TopologicalSpace.exists_countable_dense 𝒦
  have : Countable s := hs_count.to_subtype
  have h_dense_ae : ∀ᵐ ω ∂P, ∀ q : s, f ω q.val ≤ g ω q.val :=
    ae_all_iff.mpr fun q ↦ hle q.val
  filter_upwards [hf, hg, h_dense_ae] with ω hfω hgω hω k
  have h_closed : IsClosed {y : 𝒦 | f ω y ≤ g ω y} := isClosed_le hfω hgω
  have h_sub : s ⊆ {y : 𝒦 | f ω y ≤ g ω y} := fun q hq ↦ hω ⟨q, hq⟩
  exact h_closed.closure_subset_iff.mpr h_sub (hs_dense k)

end SimultaneousAE

section CompactContinuousCondExp

/-- **Rásonyi–Stettner Lemma A.3 (compact metrizable parameter space)**:
given a measure space `(Ω, m₀, P)`, a sub-σ-algebra `m`, a compact metrizable Borel space `𝒦`,
and a random field `L : Ω → 𝒦 → ℝ` with `P`-a.s. continuous paths, `P`-a.e. measurable marginals,
and a `P`-integrable uniform bound `M`, there exists `l : Ω → 𝒦 → ℝ` such that `l ω` is
everywhere continuous, `Function.uncurry l` is jointly `(m ⊗ ℬ(𝒦))`-measurable, and for every
`k : 𝒦`, `ω ↦ l ω k` is a `P`-a.s. version of `P[fun ω ↦ L ω k | m]`. -/
theorem exists_continuous_condExp_of_compact
    {Ω 𝒦 : Type*} {m m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    [TopologicalSpace 𝒦] [CompactSpace 𝒦] [T2Space 𝒦] [SecondCountableTopology 𝒦]
    [MeasurableSpace 𝒦] [BorelSpace 𝒦]
    {L : Ω → 𝒦 → ℝ} (hcont : ∀ᵐ ω ∂P, Continuous (L ω))
    (hmeas : ∀ k : 𝒦, AEMeasurable[m₀] (fun ω ↦ L ω k) P)
    {M : Ω → ℝ} (hM : Integrable M P)
    (hbound : ∀ᵐ ω ∂P, ∀ k : 𝒦, |L ω k| ≤ M ω) :
    ∃ l : Ω → 𝒦 → ℝ,
      (∀ ω : Ω, Continuous (l ω)) ∧
      Measurable[m.prod inferInstance] (Function.uncurry l) ∧
      (∀ k : 𝒦, P[fun ω ↦ L ω k | m] =ᵐ[P] fun ω ↦ l ω k) := by
  let Φ : Ω → C(𝒦, ℝ) := fun ω ↦ ContinuousMap.mkD (L ω) 0
  have hΦ_int : Integrable Φ P :=
    integrable_continuousMap_mkD_of_bound hcont hmeas hM hbound 0
  let G : Ω → C(𝒦, ℝ) := P[Φ | m]
  let l : Ω → 𝒦 → ℝ := fun ω k ↦ G ω k
  refine ⟨l, fun ω ↦ (G ω).continuous, ?_, ?_⟩
  · have h_meas_eval : ∀ k : 𝒦, Measurable[m] (fun ω ↦ l ω k) := by
      intro k
      have hG_meas : Measurable[m] G :=
        (stronglyMeasurable_condExp (m := m) (μ := P) (f := Φ)).measurable
      exact (ContinuousMap.evalCLM ℝ k).continuous.measurable.comp hG_meas
    have h_uncurry :
        Measurable[(inferInstance : MeasurableSpace 𝒦).prod m] (fun p : 𝒦 × Ω ↦ l p.2 p.1) :=
      measurable_uncurry_of_continuous_of_measurable (m := m)
        (fun ω ↦ (G ω).continuous) h_meas_eval
    exact h_uncurry.comp (@measurable_swap Ω 𝒦 m inferInstance)
  · intro k
    have h_comm :
        (fun ω ↦ G ω k) =ᵐ[P] P[fun ω ↦ Φ ω k | m] :=
      (ContinuousMap.evalCLM ℝ k).comp_condExp_comm hΦ_int
    have h_ae_pt : (fun ω ↦ Φ ω k) =ᵐ[P] fun ω ↦ L ω k := by
      filter_upwards [hcont] with ω hω
      simp [Φ, ContinuousMap.mkD_apply_of_continuous hω]
    exact (condExp_congr_ae h_ae_pt.symm).trans h_comm.symm

/-- Supremum-integrable variant of `MeasureTheory.exists_continuous_condExp_of_compact`: if
`ω ↦ ⨆ k : 𝒦, |L ω k|` is `P`-integrable, then `L` admits an everywhere-continuous, jointly
`(m ⊗ ℬ(𝒦))`-measurable conditional expectation version. -/
theorem exists_continuous_condExp_of_integrable_iSup
    {Ω 𝒦 : Type*} {m m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    [TopologicalSpace 𝒦] [CompactSpace 𝒦] [T2Space 𝒦] [SecondCountableTopology 𝒦]
    [MeasurableSpace 𝒦] [BorelSpace 𝒦]
    {L : Ω → 𝒦 → ℝ} (hcont : ∀ᵐ ω ∂P, Continuous (L ω))
    (hmeas : ∀ k : 𝒦, AEMeasurable[m₀] (fun ω ↦ L ω k) P)
    (hSup : Integrable (fun ω ↦ ⨆ k : 𝒦, |L ω k|) P) :
    ∃ l : Ω → 𝒦 → ℝ,
      (∀ ω : Ω, Continuous (l ω)) ∧
      Measurable[m.prod inferInstance] (Function.uncurry l) ∧
      (∀ k : 𝒦, P[fun ω ↦ L ω k | m] =ᵐ[P] fun ω ↦ l ω k) := by
  refine exists_continuous_condExp_of_compact hcont hmeas hSup ?_
  filter_upwards [hcont] with ω hω k
  exact abs_le_iSup_of_continuous hω k

/-- Uniform-constant-bound variant of `MeasureTheory.exists_continuous_condExp_of_compact` on a
finite measure space. -/
theorem exists_continuous_condExp_of_compact_of_bound_const
    {Ω 𝒦 : Type*} {m m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} [IsFiniteMeasure P]
    [TopologicalSpace 𝒦] [CompactSpace 𝒦] [T2Space 𝒦] [SecondCountableTopology 𝒦]
    [MeasurableSpace 𝒦] [BorelSpace 𝒦]
    {L : Ω → 𝒦 → ℝ} (hcont : ∀ᵐ ω ∂P, Continuous (L ω))
    (hmeas : ∀ k : 𝒦, AEMeasurable[m₀] (fun ω ↦ L ω k) P)
    (C : ℝ) (hbound : ∀ᵐ ω ∂P, ∀ k : 𝒦, |L ω k| ≤ C) :
    ∃ l : Ω → 𝒦 → ℝ,
      (∀ ω : Ω, Continuous (l ω)) ∧
      Measurable[m.prod inferInstance] (Function.uncurry l) ∧
      (∀ k : 𝒦, P[fun ω ↦ L ω k | m] =ᵐ[P] fun ω ↦ l ω k) :=
  exists_continuous_condExp_of_compact hcont hmeas (integrable_const C) hbound

/-- Set-integral strengthening of `MeasureTheory.exists_continuous_condExp_of_compact` when
`hm : m ≤ m₀` and `P.trim hm` is σ-finite: the constructed continuous version `l` satisfies
`∫ ω in s, l ω k ∂P = ∫ ω in s, L ω k ∂P` for all `k : 𝒦` and all `m`-measurable `s`. -/
theorem exists_continuous_condExp_of_compact_setIntegral
    {Ω 𝒦 : Type*} {m m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    (hm : m ≤ m₀) [SigmaFinite (P.trim hm)]
    [TopologicalSpace 𝒦] [CompactSpace 𝒦] [T2Space 𝒦] [SecondCountableTopology 𝒦]
    [MeasurableSpace 𝒦] [BorelSpace 𝒦]
    {L : Ω → 𝒦 → ℝ} (hcont : ∀ᵐ ω ∂P, Continuous (L ω))
    (hmeas : ∀ k : 𝒦, AEMeasurable[m₀] (fun ω ↦ L ω k) P)
    {M : Ω → ℝ} (hM : Integrable M P)
    (hbound : ∀ᵐ ω ∂P, ∀ k : 𝒦, |L ω k| ≤ M ω) :
    ∃ l : Ω → 𝒦 → ℝ,
      (∀ ω : Ω, Continuous (l ω)) ∧
      Measurable[m.prod inferInstance] (Function.uncurry l) ∧
      (∀ k : 𝒦, P[fun ω ↦ L ω k | m] =ᵐ[P] fun ω ↦ l ω k) ∧
      (∀ k : 𝒦, ∀ s : Set Ω, MeasurableSet[m] s →
        ∫ ω in s, l ω k ∂P = ∫ ω in s, L ω k ∂P) := by
  obtain ⟨l, hl_cont, hl_meas, hl_cond⟩ :=
    exists_continuous_condExp_of_compact (m := m) hcont hmeas hM hbound
  refine ⟨l, hl_cont, hl_meas, hl_cond, fun k s hs ↦ ?_⟩
  have hLk_int : Integrable (fun ω ↦ L ω k) P := by
    refine Integrable.mono' hM (hmeas k).aestronglyMeasurable ?_
    filter_upwards [hbound] with ω hω
    simpa [Real.norm_eq_abs] using hω k
  calc
    ∫ ω in s, l ω k ∂P = ∫ ω in s, P[fun ω' ↦ L ω' k | m] ω ∂P :=
      setIntegral_congr_ae (hm s hs) ((hl_cond k).symm.mono fun _ hω _ ↦ hω)
    _ = ∫ ω in s, L ω k ∂P := setIntegral_condExp hm hLk_int hs

end CompactContinuousCondExp

section ContinuousCondExpOrder

/-- Simultaneous monotonicity for continuous versions of conditional expectations on a separable
topological parameter space `𝒦`. -/
theorem ae_forall_le_of_ae_le_continuous_condExp
    {Ω 𝒦 : Type*} {m m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    [TopologicalSpace 𝒦] [SeparableSpace 𝒦]
    {L₁ L₂ l₁ l₂ : Ω → 𝒦 → ℝ}
    (hl₁_cont : ∀ᵐ ω ∂P, Continuous (l₁ ω)) (hl₂_cont : ∀ᵐ ω ∂P, Continuous (l₂ ω))
    (hL₁_int : ∀ k : 𝒦, Integrable (fun ω ↦ L₁ ω k) P)
    (hL₂_int : ∀ k : 𝒦, Integrable (fun ω ↦ L₂ ω k) P)
    (hL_le : ∀ k : 𝒦, (fun ω ↦ L₁ ω k) ≤ᵐ[P] fun ω ↦ L₂ ω k)
    (hl₁_eq : ∀ k : 𝒦, P[fun ω ↦ L₁ ω k | m] =ᵐ[P] fun ω ↦ l₁ ω k)
    (hl₂_eq : ∀ k : 𝒦, P[fun ω ↦ L₂ ω k | m] =ᵐ[P] fun ω ↦ l₂ ω k) :
    ∀ᵐ ω ∂P, ∀ k : 𝒦, l₁ ω k ≤ l₂ ω k := by
  refine ae_forall_le_of_ae_le_continuous hl₁_cont hl₂_cont fun k ↦ ?_
  have h_mono :
      P[fun ω ↦ L₁ ω k | m] ≤ᵐ[P] P[fun ω ↦ L₂ ω k | m] :=
    condExp_mono (hL₁_int k) (hL₂_int k) (hL_le k)
  exact (hl₁_eq k).symm.le.trans (h_mono.trans (hl₂_eq k).le)

/-- Simultaneous conditional envelope bound: if `|L ω k| ≤ M ω` `P`-a.s. for each `k` with
`M` `P`-integrable and `l` is a `P`-a.s. continuous version of `k ↦ P[L · k | m]`, then
`|l ω k| ≤ P[M | m] ω` holds simultaneously for all `k` `P`-a.s. -/
theorem ae_forall_abs_le_condExp_of_continuous
    {Ω 𝒦 : Type*} {m m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    [TopologicalSpace 𝒦] [SeparableSpace 𝒦]
    {L l : Ω → 𝒦 → ℝ} {M : Ω → ℝ}
    (hl_cont : ∀ᵐ ω ∂P, Continuous (l ω))
    (hL_int : ∀ k : 𝒦, Integrable (fun ω ↦ L ω k) P)
    (hM_int : Integrable M P)
    (hbound : ∀ k : 𝒦, (fun ω ↦ |L ω k|) ≤ᵐ[P] M)
    (hl_eq : ∀ k : 𝒦, P[fun ω ↦ L ω k | m] =ᵐ[P] fun ω ↦ l ω k) :
    ∀ᵐ ω ∂P, ∀ k : 𝒦, |l ω k| ≤ P[M | m] ω := by
  have hl_abs_cont : ∀ᵐ ω ∂P, Continuous (fun k ↦ |l ω k|) := by
    filter_upwards [hl_cont] with ω hω
    exact hω.abs
  have hM_cont : ∀ᵐ ω ∂P, Continuous (fun _ : 𝒦 ↦ P[M | m] ω) :=
    ae_of_all P fun _ ↦ continuous_const
  refine ae_forall_le_of_ae_le_continuous hl_abs_cont hM_cont fun k ↦ ?_
  have h_abs_le :
      |(P[fun ω ↦ L ω k | m])| ≤ᵐ[P] P[fun ω ↦ |L ω k| | m] :=
    abs_condExp_ae_le_condExp_abs (fun ω ↦ L ω k)
  have h_cond_le :
      P[fun ω ↦ |L ω k| | m] ≤ᵐ[P] P[M | m] :=
    condExp_mono (hL_int k).abs hM_int (hbound k)
  filter_upwards [hl_eq k, h_abs_le, h_cond_le] with ω hω₁ hω₂ hω₃
  simpa [← hω₁] using hω₂.trans hω₃

end ContinuousCondExpOrder

section EuclideanCubeGluing

private def piRealClosedCube (d N : ℕ) : Set (Fin d → ℝ) :=
  {x : Fin d → ℝ | ∀ i : Fin d, |x i| ≤ (N : ℝ) + 1}

private def piRealOpenCube (d N : ℕ) : Set (Fin d → ℝ) :=
  {x : Fin d → ℝ | ∀ i : Fin d, |x i| < (N : ℝ) + 1}

private lemma isCompact_piRealClosedCube (d N : ℕ) : IsCompact (piRealClosedCube d N) := by
  have h_eq :
      piRealClosedCube d N = Set.univ.pi (fun _ ↦ Set.Icc (-((N : ℝ) + 1)) ((N : ℝ) + 1)) := by
    ext x
    simp only [piRealClosedCube, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const,
      Set.mem_Icc, abs_le]
  rw [h_eq]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma isOpen_piRealOpenCube (d N : ℕ) : IsOpen (piRealOpenCube d N) := by
  have h_eq : piRealOpenCube d N = ⋂ i : Fin d, {x : Fin d → ℝ | |x i| < (N : ℝ) + 1} := by
    ext x
    simp [piRealOpenCube]
  rw [h_eq]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  exact isOpen_lt (continuous_abs.comp (continuous_apply i)) continuous_const

private lemma piRealOpenCube_subset_closedCube {d N : ℕ} :
    piRealOpenCube d N ⊆ piRealClosedCube d N :=
  fun _ hx i ↦ (hx i).le

private lemma piRealClosedCube_mono {d N M : ℕ} (hNM : N ≤ M) :
    piRealClosedCube d N ⊆ piRealClosedCube d M := by
  intro x hx i
  have h_cast : (N : ℝ) + 1 ≤ (M : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hNM
  exact (hx i).trans h_cast

private lemma exists_mem_piRealOpenCube {d : ℕ} (x : Fin d → ℝ) :
    ∃ N : ℕ, x ∈ piRealOpenCube d N := by
  obtain ⟨N, hN⟩ := exists_nat_gt (∑ j : Fin d, |x j|)
  refine ⟨N, fun i ↦ ?_⟩
  have h_le : |x i| ≤ ∑ j : Fin d, |x j| :=
    Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)
  linarith

private lemma iUnion_piRealOpenCube (d : ℕ) :
    (⋃ N : ℕ, piRealOpenCube d N) = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iUnion.mpr (exists_mem_piRealOpenCube x)

private lemma nonempty_piRealClosedCube (d N : ℕ) : Nonempty (piRealClosedCube d N) :=
  ⟨⟨0, fun _ ↦ by simp only [Pi.zero_apply, abs_zero]; positivity⟩⟩

/-- **Euclidean cube-gluing version theorem**: let `L : Ω → (Fin d → ℝ) → ℝ` have `P`-a.s.
continuous sample paths and `P`-a.e. measurable marginals, and suppose `L` is uniformly
integrably bounded on every closed cube `[-N, N]^d`. Then `L` admits a version
`l : Ω → (Fin d → ℝ) → ℝ` that is everywhere continuous in `x`, jointly
`(m ⊗ ℬ(Fin d → ℝ))`-measurable, and agrees `P`-a.s. with `P[fun ω ↦ L ω x | m]` at every
`x : Fin d → ℝ`. -/
theorem exists_continuous_condExp_piReal
    {Ω : Type*} (d : ℕ) {m m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    {L : Ω → (Fin d → ℝ) → ℝ}
    (hcont : ∀ᵐ ω ∂P, Continuous (L ω))
    (hmeas : ∀ x : Fin d → ℝ, AEMeasurable[m₀] (fun ω ↦ L ω x) P)
    (hloc : ∀ N : ℕ, ∃ M : Ω → ℝ, Integrable M P ∧
      ∀ᵐ ω ∂P, ∀ x : Fin d → ℝ, (∀ i : Fin d, |x i| ≤ (N : ℝ)) → |L ω x| ≤ M ω) :
    ∃ l : Ω → (Fin d → ℝ) → ℝ,
      (∀ ω : Ω, Continuous (l ω)) ∧
      Measurable[m.prod inferInstance] (Function.uncurry l) ∧
      (∀ x : Fin d → ℝ, P[fun ω ↦ L ω x | m] =ᵐ[P] fun ω ↦ l ω x) := by
  classical
  -- Step 1: Construct local continuous conditional expectation versions on each closed cube.
  have h_cube : ∀ N : ℕ,
      ∃ lN : Ω → piRealClosedCube d N → ℝ,
        (∀ ω : Ω, Continuous (lN ω)) ∧
        Measurable[m.prod inferInstance] (Function.uncurry lN) ∧
        (∀ y : piRealClosedCube d N, P[fun ω ↦ L ω y.val | m] =ᵐ[P] fun ω ↦ lN ω y) := by
    intro N
    have : CompactSpace (piRealClosedCube d N) :=
      isCompact_iff_compactSpace.mp (isCompact_piRealClosedCube d N)
    obtain ⟨M, hM_int, hM_bound⟩ := hloc (N + 1)
    refine exists_continuous_condExp_of_compact (m := m) (P := P)
      (L := fun ω (y : piRealClosedCube d N) ↦ L ω y.val) ?_ (fun y ↦ hmeas y.val) hM_int ?_
    · filter_upwards [hcont] with ω hω
      exact hω.comp continuous_subtypeVal
    · filter_upwards [hM_bound] with ω hω y
      refine hω y.val fun i ↦ ?_
      simpa [Nat.cast_add, Nat.cast_one] using y.property i
  choose lN hlN_cont hlN_meas hlN_cond using h_cube
  -- Step 2: Build an `m`-measurable `P`-null bad set from countable dense agreement checks.
  have h_dense : ∀ N : ℕ, ∃ q : ℕ → piRealClosedCube d N, DenseRange q := fun N ↦ by
    have : Nonempty (piRealClosedCube d N) := nonempty_piRealClosedCube d N
    exact TopologicalSpace.exists_dense_seq (piRealClosedCube d N)
  choose q hq_dense using h_dense
  let badSet : Set Ω :=
    ⋃ (N : ℕ) (j : ℕ),
      {ω : Ω | lN N ω (q N j) ≠
        lN (N + 1) ω ⟨(q N j).val, piRealClosedCube_mono (Nat.le_succ N) (q N j).property⟩}
  have hbad_meas : MeasurableSet[m] badSet := by
    refine MeasurableSet.iUnion fun N ↦ MeasurableSet.iUnion fun j ↦ ?_
    have h1 : Measurable[m] (fun ω ↦ lN N ω (q N j)) :=
      (hlN_meas N).comp (measurable_id.prodMk measurable_const)
    have h2 : Measurable[m]
        (fun ω ↦ lN (N +
          1) ω ⟨(q N j).val, piRealClosedCube_mono (Nat.le_succ N) (q N j).property⟩) :=
      (hlN_meas (N + 1)).comp (measurable_id.prodMk measurable_const)
    exact (measurableSet_eq_fun h1 h2).compl
  have hbad_null : ∀ᵐ ω ∂P, ω ∉ badSet := by
    have h_all : ∀ᵐ ω ∂P, ∀ N j : ℕ,
        lN N ω (q N j) =
          lN (N + 1) ω ⟨(q N j).val, piRealClosedCube_mono (Nat.le_succ N) (q N j).property⟩ := by
      refine ae_all_iff.mpr fun N ↦ ae_all_iff.mpr fun j ↦ ?_
      have h1 := hlN_cond N (q N j)
      have h2 := hlN_cond (N +
        1) ⟨(q N j).val, piRealClosedCube_mono (Nat.le_succ N) (q N j).property⟩
      exact h1.symm.trans h2
    filter_upwards [h_all] with ω hω
    simpa [badSet] using hω
  -- Step 3: Upgrade dense agreement to full-cube consistency outside `badSet`.
  have h_agree_succ : ∀ {ω : Ω}, ω ∉ badSet → ∀ (N : ℕ) (y : piRealClosedCube d N),
      lN N ω y = lN (N + 1) ω ⟨y.val, piRealClosedCube_mono (Nat.le_succ N) y.property⟩ := by
    intro ω hω N y
    have h_step : ∀ j : ℕ,
        lN N ω (q N j) =
          lN (N + 1) ω ⟨(q N j).val, piRealClosedCube_mono (Nat.le_succ N) (q N j).property⟩ := by
      intro j
      by_contra hne
      exact hω (Set.mem_iUnion.mpr ⟨N, Set.mem_iUnion.mpr ⟨j, hne⟩⟩)
    have h_cont_r : Continuous
        (fun z : piRealClosedCube d N ↦
          lN (N + 1) ω ⟨z.val, piRealClosedCube_mono (Nat.le_succ N) z.property⟩) :=
      (hlN_cont (N + 1) ω).comp
        (continuous_subtypeVal.subtype_mk fun z ↦ piRealClosedCube_mono (Nat.le_succ N) z.property)
    have h_ext := Continuous.ext_on (hq_dense N) (hlN_cont N ω) h_cont_r
      (by rintro _ ⟨j, rfl⟩; exact h_step j)
    exact congrFun h_ext y
  have h_agree_le : ∀ {ω : Ω}, ω ∉ badSet → ∀ {N M : ℕ} (hNM : N ≤ M)
      (y : piRealClosedCube d N),
      lN N ω y = lN M ω ⟨y.val, piRealClosedCube_mono hNM y.property⟩ := by
    intro ω hω N M hNM
    induction hNM with
    | refl => intro y; rfl
    | @step M hNM ih =>
      intro y
      exact (ih y).trans (h_agree_succ hω M ⟨y.val, piRealClosedCube_mono hNM y.property⟩)
  -- Step 4: Glue the local versions via minimal open-cube index.
  let idx : (Fin d → ℝ) → ℕ := fun x ↦ Nat.find (exists_mem_piRealOpenCube x)
  let hx_cube : ∀ x : Fin d → ℝ, x ∈ piRealClosedCube d (idx x) := fun x ↦
    piRealOpenCube_subset_closedCube (Nat.find_spec (exists_mem_piRealOpenCube x))
  let l : Ω → (Fin d → ℝ) → ℝ := fun ω x ↦
    if ω ∈ badSet then 0 else lN (idx x) ω ⟨x, hx_cube x⟩
  -- Step 5: Verify everywhere continuity, joint measurability, and a.s. conditional expectation.
  have h_cont_l : ∀ ω : Ω, Continuous (l ω) := by
    intro ω
    by_cases hω : ω ∈ badSet
    · simp [l, hω, continuous_const]
    · refine continuous_of_continuousOn_iUnion_of_isOpen (fun N ↦ ?_)
        (isOpen_piRealOpenCube d) (iUnion_piRealOpenCube d)
      rw [continuousOn_iff_continuous_domRestrict]
      have h_eq :
          (piRealOpenCube d N).domRestrict (l ω) =
            fun y : piRealOpenCube d N ↦ lN N ω ⟨y.val,
              piRealOpenCube_subset_closedCube y.property⟩ := by
        ext y
        have h_idx : idx y.val ≤ N := Nat.find_min' (exists_mem_piRealOpenCube y.val) y.property
        simpa [Set.domRestrict_apply, l, hω] using h_agree_le hω h_idx ⟨y.val, hx_cube y.val⟩
      rw [h_eq]
      exact (hlN_cont N ω).comp
        (continuous_subtypeVal.subtype_mk fun y ↦ piRealOpenCube_subset_closedCube y.property)
  refine ⟨l, h_cont_l, ?_, ?_⟩
  · have h_meas_x : ∀ x : Fin d → ℝ, Measurable[m] (fun ω ↦ l ω x) := by
      intro x
      have h_inner : Measurable[m] (fun ω ↦ lN (idx x) ω ⟨x, hx_cube x⟩) :=
        (hlN_meas (idx x)).comp (measurable_id.prodMk measurable_const)
      exact Measurable.ite (hp := hbad_meas) (hf := (measurable_const : Measurable[m] _))
        h_inner
    have h_uncurry :
        Measurable[(inferInstance : MeasurableSpace (Fin d → ℝ)).prod m]
          (fun p : (Fin d → ℝ) × Ω ↦ l p.2 p.1) :=
      measurable_uncurry_of_continuous_of_measurable (m := m) h_cont_l h_meas_x
    exact h_uncurry.comp (@measurable_swap Ω (Fin d → ℝ) m inferInstance)
  · intro x
    have h_cond := hlN_cond (idx x) ⟨x, hx_cube x⟩
    filter_upwards [h_cond, hbad_null] with ω hω_cond hω_good
    simpa [l, hω_good] using hω_cond

end EuclideanCubeGluing

section UnitIntervalWitnesses

/-- Concrete compact random field `(ω, k) ↦ (ω : ℝ) * (k : ℝ)` on `unitInterval × unitInterval`
witnessing `MeasureTheory.exists_continuous_condExp_of_compact`. -/
def unitIntervalCondExpField (ω k : unitInterval) : ℝ := (ω : ℝ) * (k : ℝ)

/-- Unfolding equality for `MeasureTheory.unitIntervalCondExpField`. -/
theorem unitIntervalCondExpField_def (ω : unitInterval) :
    unitIntervalCondExpField ω = fun k : unitInterval ↦ (ω : ℝ) * (k : ℝ) := by
  rfl

/-- Evaluation formula for `MeasureTheory.unitIntervalCondExpField`. -/
@[simp]
theorem unitIntervalCondExpField_apply (ω k : unitInterval) :
    unitIntervalCondExpField ω k = (ω : ℝ) * (k : ℝ) := by
  rfl

/-- Exact conditional expectation `(1 / 2) * (k : ℝ)` of `MeasureTheory.unitIntervalCondExpField`
with respect to the trivial sub-σ-algebra `⊥` under Lebesgue measure on `unitInterval`. -/
noncomputable def unitIntervalCondExpTarget (_ω k : unitInterval) : ℝ := (1 / 2 : ℝ) * (k : ℝ)

/-- Unfolding equality for `MeasureTheory.unitIntervalCondExpTarget`. -/
theorem unitIntervalCondExpTarget_def (ω : unitInterval) :
    unitIntervalCondExpTarget ω = fun k : unitInterval ↦ (1 / 2 : ℝ) * (k : ℝ) := by
  rfl

/-- Evaluation formula for `MeasureTheory.unitIntervalCondExpTarget`. -/
@[simp]
theorem unitIntervalCondExpTarget_apply (ω k : unitInterval) :
    unitIntervalCondExpTarget ω k = (1 / 2 : ℝ) * (k : ℝ) := by
  rfl

/-- Concrete unbounded-domain random field `(ω, x) ↦ (ω : ℝ) * x 0` on
`unitInterval × (Fin 1 → ℝ)` witnessing `MeasureTheory.exists_continuous_condExp_piReal`. -/
def unitIntervalPiRealCondExpField (ω : unitInterval) (x : Fin 1 → ℝ) : ℝ := (ω : ℝ) * x 0

/-- Unfolding equality for `MeasureTheory.unitIntervalPiRealCondExpField`. -/
theorem unitIntervalPiRealCondExpField_def (ω : unitInterval) :
    unitIntervalPiRealCondExpField ω = fun x : Fin 1 → ℝ ↦ (ω : ℝ) * x 0 := by
  rfl

/-- Evaluation formula for `MeasureTheory.unitIntervalPiRealCondExpField`. -/
@[simp]
theorem unitIntervalPiRealCondExpField_apply (ω : unitInterval) (x : Fin 1 → ℝ) :
    unitIntervalPiRealCondExpField ω x = (ω : ℝ) * x 0 := by
  rfl

/-- Exact conditional expectation `(1 / 2) * x 0` of
`MeasureTheory.unitIntervalPiRealCondExpField` with respect to `⊥` on `unitInterval`. -/
noncomputable def unitIntervalPiRealCondExpTarget (_ω : unitInterval) (x : Fin 1 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * x 0

/-- Unfolding equality for `MeasureTheory.unitIntervalPiRealCondExpTarget`. -/
theorem unitIntervalPiRealCondExpTarget_def (ω : unitInterval) :
    unitIntervalPiRealCondExpTarget ω = fun x : Fin 1 → ℝ ↦ (1 / 2 : ℝ) * x 0 := by
  rfl

/-- Evaluation formula for `MeasureTheory.unitIntervalPiRealCondExpTarget`. -/
@[simp]
theorem unitIntervalPiRealCondExpTarget_apply (ω : unitInterval) (x : Fin 1 → ℝ) :
    unitIntervalPiRealCondExpTarget ω x = (1 / 2 : ℝ) * x 0 := by
  rfl

private lemma integral_coe_unitInterval :
    ∫ ω : unitInterval, (ω : ℝ) ∂(volume : Measure unitInterval) = 1 / 2 := by
  have h_int : Integrable (fun ω : unitInterval ↦ (ω : ℝ)) (volume : Measure unitInterval) :=
    continuous_subtypeVal.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h_symm :
      ∫ ω : unitInterval, (unitInterval.symm ω : ℝ) ∂(volume : Measure unitInterval) =
        ∫ ω : unitInterval, (ω : ℝ) ∂(volume : Measure unitInterval) :=
    unitInterval.measurePreserving_symm.integral_comp
      unitInterval.symmMeasurableEquiv.measurableEmbedding (fun ω : unitInterval ↦ (ω : ℝ))
  have h_one :
      ∫ ω : unitInterval, (1 : ℝ) ∂(volume : Measure unitInterval) = 1 := by
    simp
  have h_sub :
      ∫ ω : unitInterval, (unitInterval.symm ω : ℝ) ∂(volume : Measure unitInterval) =
        (∫ ω : unitInterval, (1 : ℝ) ∂(volume : Measure unitInterval)) -
          ∫ ω : unitInterval, (ω : ℝ) ∂(volume : Measure unitInterval) := by
    have h_fn :
        (fun ω : unitInterval ↦ (unitInterval.symm ω : ℝ)) =
          fun ω : unitInterval ↦ (1 : ℝ) - (ω : ℝ) := by
      ext ω
      simp [unitInterval.coe_symm_eq]
    rw [h_fn]
    exact integral_sub (integrable_const (1 : ℝ)) h_int
  linarith

private lemma condExp_bot_coe_mul_const (c : ℝ) :
    (volume : Measure unitInterval)[fun ω : unitInterval ↦ (ω : ℝ) * c | ⊥] =
      fun _ ↦ (1 / 2 : ℝ) * c := by
  rw [condExp_bot]
  ext _
  calc
    ∫ ω : unitInterval, (ω : ℝ) * c ∂(volume : Measure unitInterval)
        = (∫ ω : unitInterval, (ω : ℝ) ∂(volume : Measure unitInterval)) * c :=
      integral_mul_const _ _
    _ = (1 / 2 : ℝ) * c := by rw [integral_coe_unitInterval]

/-- Explicit witness for `MeasureTheory.exists_continuous_condExp_of_compact` on `unitInterval`
with `m = ⊥`, showing simultaneous agreement with `MeasureTheory.unitIntervalCondExpTarget`. -/
theorem exists_continuous_condExp_unitInterval_witness :
    ∃ l : unitInterval → unitInterval → ℝ,
      (∀ ω : unitInterval, Continuous (l ω)) ∧
      Measurable[MeasurableSpace.prod ⊥ inferInstance] (Function.uncurry l) ∧
      (∀ k : unitInterval,
        (volume : Measure unitInterval)[fun ω ↦ unitIntervalCondExpField ω k | ⊥] =ᵐ[volume]
          fun ω ↦ l ω k) ∧
      (∀ᵐ ω ∂(volume : Measure unitInterval), ∀ k : unitInterval,
        l ω k = unitIntervalCondExpTarget ω k) := by
  have hcont : ∀ᵐ ω ∂(volume : Measure unitInterval),
      Continuous (unitIntervalCondExpField ω) :=
    ae_of_all _ fun ω ↦ continuous_const.mul continuous_subtypeVal
  have hmeas : ∀ k : unitInterval,
      AEMeasurable (fun ω ↦ unitIntervalCondExpField ω k) (volume : Measure unitInterval) :=
    fun k ↦ (continuous_subtypeVal.mul continuous_const).measurable.aemeasurable
  have hbound : ∀ᵐ ω ∂(volume : Measure unitInterval), ∀ k : unitInterval,
      |unitIntervalCondExpField ω k| ≤ (1 : ℝ) := by
    refine ae_of_all _ fun ω k ↦ ?_
    have h0 : 0 ≤ (ω : ℝ) * (k : ℝ) := mul_nonneg ω.property.1 k.property.1
    have h1 : (ω : ℝ) * (k : ℝ) ≤ 1 := by
      simpa using mul_le_mul ω.property.2 k.property.2 k.property.1 zero_le_one
    simpa [unitIntervalCondExpField_apply, abs_of_nonneg h0] using h1
  obtain ⟨l, hl_cont, hl_meas, hl_cond⟩ :=
    exists_continuous_condExp_of_compact (m := ⊥) (P := (volume : Measure unitInterval))
      hcont hmeas (integrable_const (1 : ℝ)) hbound
  refine ⟨l, hl_cont, hl_meas, hl_cond, ?_⟩
  have h_target_cont : ∀ᵐ ω ∂(volume : Measure unitInterval),
      Continuous (unitIntervalCondExpTarget ω) :=
    ae_of_all _ fun _ ↦ continuous_const.mul continuous_subtypeVal
  refine ae_forall_eq_of_ae_eq_continuous (ae_of_all _ hl_cont) h_target_cont fun k ↦ ?_
  have h_bot :
      (volume : Measure unitInterval)[fun ω ↦ unitIntervalCondExpField ω k | ⊥] =
        fun _ ↦ unitIntervalCondExpTarget (0 : unitInterval) k :=
    condExp_bot_coe_mul_const (k : ℝ)
  exact (hl_cond k).symm.trans (EventuallyEq.of_eq h_bot)

/-- Explicit witness for `MeasureTheory.exists_continuous_condExp_piReal` on `unitInterval`
with `m = ⊥` and `d = 1`, illustrating locally bounded integrability on an unbounded parameter
domain and simultaneous agreement with `MeasureTheory.unitIntervalPiRealCondExpTarget`. -/
theorem exists_continuous_condExp_piReal_unitInterval_witness :
    ∃ l : unitInterval → (Fin 1 → ℝ) → ℝ,
      (∀ ω : unitInterval, Continuous (l ω)) ∧
      Measurable[MeasurableSpace.prod ⊥ inferInstance] (Function.uncurry l) ∧
      (∀ x : Fin 1 → ℝ,
        (volume : Measure unitInterval)[fun ω ↦ unitIntervalPiRealCondExpField ω x | ⊥] =ᵐ[volume]
          fun ω ↦ l ω x) ∧
      (∀ᵐ ω ∂(volume : Measure unitInterval), ∀ x : Fin 1 → ℝ,
        l ω x = unitIntervalPiRealCondExpTarget ω x) := by
  have hcont : ∀ᵐ ω ∂(volume : Measure unitInterval),
      Continuous (unitIntervalPiRealCondExpField ω) :=
    ae_of_all _ fun ω ↦ continuous_const.mul (continuous_apply 0)
  have hmeas : ∀ x : Fin 1 → ℝ,
      AEMeasurable (fun ω ↦ unitIntervalPiRealCondExpField ω x) (volume : Measure unitInterval) :=
    fun x ↦ (continuous_subtypeVal.mul continuous_const).measurable.aemeasurable
  have hloc : ∀ N : ℕ, ∃ M : unitInterval → ℝ, Integrable M (volume : Measure unitInterval) ∧
      ∀ᵐ ω ∂(volume : Measure unitInterval), ∀ x : Fin 1 → ℝ,
        (∀ i : Fin 1, |x i| ≤ (N : ℝ)) → |unitIntervalPiRealCondExpField ω x| ≤ M ω := by
    intro N
    refine ⟨fun _ ↦ (N : ℝ), integrable_const (N : ℝ), ae_of_all _ fun ω x hx ↦ ?_⟩
    have hω_abs : |(ω : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg ω.property.1]
      exact ω.property.2
    calc
      |unitIntervalPiRealCondExpField ω x| = |(ω : ℝ)| * |x 0| := by
        simp [unitIntervalPiRealCondExpField_apply, abs_mul]
      _ ≤ 1 * (N : ℝ) :=
        mul_le_mul hω_abs (hx 0) (abs_nonneg (x 0)) zero_le_one
      _ = (N : ℝ) := one_mul _
  obtain ⟨l, hl_cont, hl_meas, hl_cond⟩ :=
    exists_continuous_condExp_piReal 1 (m := ⊥) (P := (volume : Measure unitInterval))
      hcont hmeas hloc
  refine ⟨l, hl_cont, hl_meas, hl_cond, ?_⟩
  have h_target_cont : ∀ᵐ ω ∂(volume : Measure unitInterval),
      Continuous (unitIntervalPiRealCondExpTarget ω) :=
    ae_of_all _ fun _ ↦ continuous_const.mul (continuous_apply 0)
  refine ae_forall_eq_of_ae_eq_continuous (ae_of_all _ hl_cont) h_target_cont fun x ↦ ?_
  have h_bot :
      (volume : Measure unitInterval)[fun ω ↦ unitIntervalPiRealCondExpField ω x | ⊥] =
        fun _ ↦ unitIntervalPiRealCondExpTarget (0 : unitInterval) x :=
    condExp_bot_coe_mul_const (x 0)
  exact (hl_cond x).symm.trans (EventuallyEq.of_eq h_bot)

end UnitIntervalWitnesses

end MeasureTheory

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.DistinguishingColoring.Basic
public import PaperLib.Dynamics.OrnsteinWeiss.BernoulliShift
public import PaperLib.SetTheory.Descriptive.AsymptoticDimension
public import PaperLib.SetTheory.Descriptive.BorelChromatic

import Mathlib.Analysis.Real.Cardinality

/-!
# Borel Distinguishing Number and Free-Part Schreier Graphs

Borel distinguishing colorings (`SimpleGraph.IsBorelDistinguishingColoring`), the Borel
distinguishing number $D_B(G)$ (`SimpleGraph.borelDistinguishingNumber`) over standard Borel
palettes, power-graph Kechris–Solecki–Todorcevic chromatic bounds
(`SimpleGraph.IsBorelGraph.borelChromaticNumber_powerGraph_le`), and Borel free parts and Schreier
graphs (`MulAction.freePart`, `MulAction.schreierGraph`, `MulAction.freePartSchreierGraph`) for
measurable group actions:

1. **Borel distinguishing colorings and `borelDistinguishingNumber`**:
   `SimpleGraph.IsBorelDistinguishingColoring`, characterization lemmas, post-composition with
   injective measurable maps, `SimpleGraph.borelDistinguishingSet` and
   `SimpleGraph.borelDistinguishingNumber : Cardinal.{0}`, universe-polymorphic standard Borel
   palette bounds (`SimpleGraph.IsBorelDistinguishingColoring.borelDistinguishingNumber_le`),
   comparisons with `PaperLib.SimpleGraph.vertexDistinguishingNumber`, characterizations of
   `≤ k`, `< ℵ₀`, and `≤ ℵ₀`, plus concrete evaluations on empty (`⊥`) and complete (`⊤`) finite
   graphs and a lower bound from nontrivial automorphisms
   (`SimpleGraph.two_le_borelDistinguishingNumber_of_exists_iso_ne_one`).
2. **Power-graph KST chromatic bound**:
   `SimpleGraph.IsBorelGraph.borelChromaticNumber_powerGraph_le` combining
   `SimpleGraph.HasBoundedDegree.powerGraph`, `SimpleGraph.IsBorelGraph.powerGraph`, and
   `SimpleGraph.IsBorelGraph.borelChromaticNumber_le_succ_of_hasBoundedDegree`.
3. **Free parts and Schreier graphs of group actions**:
   `MulAction.freePart`, `MulAction.schreierGraph`, and `MulAction.freePartSchreierGraph` with
   action invariance, Borel measurability (`MulAction.freePart_measurableSet`,
   `MulAction.freePart_standardBorelSpace`), bounded degree (`≤ (S ∪ S⁻¹).card` and
   `≤ 2 * S.card`), Borel graph structure (`MulAction.schreierGraph_isBorelGraph`,
   `MulAction.freePartSchreierGraph_isBorelGraph`,
   `MulAction.freePartSchreierGraph_isLocallyFiniteBorelGraph`), and Bernoulli-shift conullity
   of the free part (`MulAction.BernoulliShift.freePart_measure_eq_one_of_isUniformOn`,
   `MulAction.BernoulliShift.freePart_ae_eq_univ`).

All results are proved under standard Lean axioms.

## Main definitions

- `SimpleGraph.IsBorelDistinguishingColoring`, `SimpleGraph.borelDistinguishingSet`,
  `SimpleGraph.borelDistinguishingNumber`: Borel distinguishing colorings and Borel distinguishing
  number $D_B(G)$.
- `MulAction.freePart`, `MulAction.schreierGraph`, `MulAction.freePartSchreierGraph`: free parts
  and Schreier graphs of group actions.

## Main results

- `SimpleGraph.IsBorelDistinguishingColoring.borelDistinguishingNumber_le`,
  `SimpleGraph.borelDistinguishingNumber_le_cardinal_of_standardBorel`,
  `SimpleGraph.borelDistinguishingNumber_le_natCast_iff`,
  `SimpleGraph.borelDistinguishingNumber_lt_aleph0_iff`,
  `SimpleGraph.borelDistinguishingNumber_le_aleph0_iff`: finite, countable, and general standard
  Borel palette bounds for $D_B(G)$.
- `SimpleGraph.vertexDistinguishingNumber_le_borelDistinguishingNumber`,
  `SimpleGraph.two_le_borelDistinguishingNumber_of_exists_iso_ne_one`,
  `SimpleGraph.borelDistinguishingNumber_bot_of_subsingleton`,
  `SimpleGraph.borelDistinguishingNumber_top_fin`: classical comparison, automorphism lower
  bound, and exact evaluations on `⊥` and `⊤ : SimpleGraph (Fin k)`.
- `SimpleGraph.IsBorelGraph.borelChromaticNumber_powerGraph_le`: bounded-degree KST chromatic bound
  for $k$-th power graphs.
- `MulAction.freePart_measurableSet`, `MulAction.freePart_standardBorelSpace`,
  `MulAction.schreierGraph_hasBoundedDegree`, `MulAction.schreierGraph_isBorelGraph`,
  `MulAction.freePartSchreierGraph_hasBoundedDegree`,
  `MulAction.freePartSchreierGraph_isBorelGraph`,
  `MulAction.BernoulliShift.freePart_measure_eq_one_of_isUniformOn`: measurability, bounded-degree
  Borelness, and Bernoulli-shift conullity of free parts and Schreier graphs.

## References

- M. O. Albertson and K. L. Collins, *Symmetry Breaking in Graphs*, Electron. J. Combin. 3 (1996),
  Research Paper 18, `doi:10.37236/1242`.
- S. Gao, *Invariant Descriptive Set Theory*, Chapman & Hall/CRC, 2008,
  `doi:10.1201/9781584887942`.
- A. S. Kechris, *Classical Descriptive Set Theory*, Springer-Verlag, New York, 1995,
  `doi:10.1007/978-1-4612-4190-4`, `ISBN 0-387-94374-9`.
- A. S. Kechris, S. Solecki, and S. Todorčević, *Borel Chromatic Numbers*, Adv. Math. 141 (1999),
  1–44, `doi:10.1006/aima.1998.1771`.
* Junhao Chen, Jie Zou, *The Borel Distinguishing Number of Schreier Graphs*, arXiv:2609.15003
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Cardinal MeasureTheory Set
open scoped ENNReal Pointwise

namespace SimpleGraph

section BorelDistinguishingColoring

variable {X : Type*} [MeasurableSpace X]

/-- A map `c : X → K` into a measurable palette `K` is a **Borel distinguishing coloring**
(`G.IsBorelDistinguishingColoring c`) of `G : SimpleGraph X` if `c` is measurable and only the
identity graph automorphism preserves `c`. -/
@[expose] def IsBorelDistinguishingColoring (G : SimpleGraph X) {K : Type*} [MeasurableSpace K]
    (c : X → K) : Prop :=
  Measurable c ∧ PaperLib.SimpleGraph.IsDistinguishingVertexColoring G c

/-- Definitional unfolding of `SimpleGraph.IsBorelDistinguishingColoring`. -/
lemma isBorelDistinguishingColoring_def (G : SimpleGraph X) {K : Type*} [MeasurableSpace K]
    (c : X → K) :
    G.IsBorelDistinguishingColoring c =
      (Measurable c ∧ PaperLib.SimpleGraph.IsDistinguishingVertexColoring G c) := rfl

/-- Characterization of `SimpleGraph.IsBorelDistinguishingColoring`. -/
@[simp, grind =]
lemma isBorelDistinguishingColoring_iff {G : SimpleGraph X} {K : Type*} [MeasurableSpace K]
    {c : X → K} :
    G.IsBorelDistinguishingColoring c ↔
      Measurable c ∧ PaperLib.SimpleGraph.IsDistinguishingVertexColoring G c :=
  Iff.rfl

/-- Measurability projection from `SimpleGraph.IsBorelDistinguishingColoring`. -/
lemma IsBorelDistinguishingColoring.measurable {G : SimpleGraph X} {K : Type*} [MeasurableSpace K]
    {c : X → K} (hc : G.IsBorelDistinguishingColoring c) : Measurable c :=
  hc.1

/-- Distinguishability projection from `SimpleGraph.IsBorelDistinguishingColoring`. -/
lemma IsBorelDistinguishingColoring.isDistinguishing {G : SimpleGraph X} {K : Type*}
    [MeasurableSpace K] {c : X → K} (hc : G.IsBorelDistinguishingColoring c) :
    PaperLib.SimpleGraph.IsDistinguishingVertexColoring G c :=
  hc.2

/-- Alias theorem projecting `G.IsBorelDistinguishingColoring c` to
`PaperLib.SimpleGraph.IsDistinguishingVertexColoring G c`. -/
theorem IsBorelDistinguishingColoring.toDistinguishingVertexColoring {G : SimpleGraph X}
    {K : Type*} [MeasurableSpace K] {c : X → K} (hc : G.IsBorelDistinguishingColoring c) :
    PaperLib.SimpleGraph.IsDistinguishingVertexColoring G c :=
  hc.2

/-- Any graph automorphism preserving a Borel distinguishing coloring is the identity. -/
lemma IsBorelDistinguishingColoring.toDistinguishingVertexColoring_iff {G : SimpleGraph X}
    {K : Type*} [MeasurableSpace K] {c : X → K} (hc : G.IsBorelDistinguishingColoring c)
    (φ : G ≃g G) (hφ : c ∘ φ = c) : φ = 1 :=
  hc.isDistinguishing φ hφ

/-- Post-composition of a Borel distinguishing coloring with a measurable injection preserves
Borel distinguishability. -/
theorem IsBorelDistinguishingColoring.comp_of_injective {G : SimpleGraph X} {K K' : Type*}
    [MeasurableSpace K] [MeasurableSpace K'] {c : X → K} (hc : G.IsBorelDistinguishingColoring c)
    {f : K → K'} (hf_meas : Measurable f) (hf_inj : Function.Injective f) :
    G.IsBorelDistinguishingColoring (f ∘ c) :=
  ⟨hf_meas.comp hc.measurable,
    PaperLib.SimpleGraph.IsDistinguishingVertexColoring.comp_of_injective hc.isDistinguishing
      hf_inj⟩

/-- Pulling back a Borel distinguishing coloring along a graph isomorphism `e : H ≃g G` that is
measurable in the forward direction yields a Borel distinguishing coloring of `H`. -/
theorem IsBorelDistinguishingColoring.comp_iso {Y : Type*} [MeasurableSpace Y]
    {H : SimpleGraph Y} {G : SimpleGraph X} (e : H ≃g G) (he_meas : Measurable e)
    {K : Type*} [MeasurableSpace K] {c : X → K} (hc : G.IsBorelDistinguishingColoring c) :
    H.IsBorelDistinguishingColoring (c ∘ e) := by
  refine ⟨hc.measurable.comp he_meas, fun ψ hψ ↦ ?_⟩
  let φ : G ≃g G := (e.symm.trans ψ).trans e
  have hφ : c ∘ φ = c := funext fun x ↦ by
    simpa [φ, Function.comp_apply] using congrFun hψ (e.symm x)
  have h1 := hc.isDistinguishing φ hφ
  ext y
  have hy := DFunLike.congr_fun h1 (e y)
  simpa [φ] using e.injective hy

/-- Set of cardinalities `#K : Cardinal.{0}` of standard Borel palettes `K : Type 0` admitting a
Borel distinguishing coloring `c : X → K` of `G`. -/
@[expose] def borelDistinguishingSet (G : SimpleGraph X) : Set Cardinal.{0} :=
  {κ : Cardinal.{0} | ∃ (K : Type 0) (_ : MeasurableSpace K) (_ : StandardBorelSpace K)
    (c : X → K), #K = κ ∧ G.IsBorelDistinguishingColoring c}

/-- Definitional unfolding of `SimpleGraph.borelDistinguishingSet`. -/
lemma borelDistinguishingSet_def (G : SimpleGraph X) :
    G.borelDistinguishingSet =
      {κ : Cardinal.{0} |
        ∃ (K : Type 0) (_ : MeasurableSpace K) (_ : StandardBorelSpace K)
          (c : X → K), #K = κ ∧ G.IsBorelDistinguishingColoring c} :=
  rfl

/-- The **Borel distinguishing number** $D_B(G)$ of a simple graph `G : SimpleGraph X`, defined as
the least cardinality `#K` of a standard Borel palette `K` admitting a Borel distinguishing coloring
of `G` (when `G.borelDistinguishingSet` is nonempty, and `Order.succ 𝔠` otherwise). -/
@[expose] noncomputable def borelDistinguishingNumber (G : SimpleGraph X) : Cardinal.{0} :=
  by classical exact if G.borelDistinguishingSet.Nonempty then sInf G.borelDistinguishingSet
    else Order.succ 𝔠

/-- Definitional unfolding of `SimpleGraph.borelDistinguishingNumber`. -/
lemma borelDistinguishingNumber_def (G : SimpleGraph X) :
    G.borelDistinguishingNumber =
      (by classical exact if G.borelDistinguishingSet.Nonempty then sInf G.borelDistinguishingSet
        else Order.succ 𝔠) :=
  rfl

/-- When `G.borelDistinguishingSet` is nonempty, `G.borelDistinguishingNumber` equals its
infimum. -/
lemma borelDistinguishingNumber_eq_sInf {G : SimpleGraph X}
    (h : G.borelDistinguishingSet.Nonempty) :
    G.borelDistinguishingNumber = sInf G.borelDistinguishingSet := by
  classical
  rw [borelDistinguishingNumber_def]
  simp [h]

/-- When `G.borelDistinguishingSet` is empty, `G.borelDistinguishingNumber = Order.succ 𝔠`. -/
lemma borelDistinguishingNumber_eq_succ_continuum_of_not_nonempty {G : SimpleGraph X}
    (h : ¬ G.borelDistinguishingSet.Nonempty) :
    G.borelDistinguishingNumber = Order.succ 𝔠 := by
  classical
  rw [borelDistinguishingNumber_def]
  simp [h]

/-- Any Borel distinguishing coloring into a `Type 0` standard Borel palette bounds
`G.borelDistinguishingNumber` from above by `#K`. -/
theorem borelDistinguishingNumber_le_of_isBorelDistinguishingColoring {G : SimpleGraph X}
    {K : Type 0} [MeasurableSpace K] [StandardBorelSpace K] {c : X → K}
    (hc : G.IsBorelDistinguishingColoring c) :
    G.borelDistinguishingNumber ≤ #K := by
  have hmem : #K ∈ G.borelDistinguishingSet := ⟨K, ‹_›, ‹_›, c, rfl, hc⟩
  rw [borelDistinguishingNumber_eq_sInf ⟨#K, hmem⟩]
  exact csInf_le (OrderBot.bddBelow _) hmem

/-- Universe-polymorphic upper bound on `G.borelDistinguishingNumber` from any standard Borel
palette `K : Type v`: every standard Borel space is measurably equivalent to a Borel subset of
`ℝ : Type 0`, so `#K` matches a `Type 0` standard Borel cardinality up to `Cardinal.lift`. -/
theorem IsBorelDistinguishingColoring.borelDistinguishingNumber_le {G : SimpleGraph X}
    {K : Type*} [MeasurableSpace K] [StandardBorelSpace K] {c : X → K}
    (hc : G.IsBorelDistinguishingColoring c) :
    Cardinal.lift G.borelDistinguishingNumber ≤ #K := by
  obtain ⟨s, hs, ⟨e⟩⟩ := MeasureTheory.exists_subset_real_measurableEquiv K
  have : StandardBorelSpace (↥s) := hs.standardBorel
  have hce : G.IsBorelDistinguishingColoring (e ∘ c) :=
    hc.comp_of_injective e.measurable e.injective
  have hle : G.borelDistinguishingNumber ≤ #(↥s) :=
    borelDistinguishingNumber_le_of_isBorelDistinguishingColoring hce
  have hmk : Cardinal.lift (#(↥s)) = #K := by
    simpa [Cardinal.lift_umax] using Cardinal.lift_mk_eq'.mpr ⟨e.toEquiv.symm⟩
  calc Cardinal.lift G.borelDistinguishingNumber
      ≤ Cardinal.lift #(↥s) := Cardinal.lift_le.mpr hle
    _ = #K := hmk

/-- For any standard Borel graph vertex space `X : Type u`, `G.borelDistinguishingNumber` is at most
`#X` (up to `Cardinal.lift`), since the identity coloring is Borel distinguishing. -/
theorem borelDistinguishingNumber_le_cardinal_of_standardBorel [StandardBorelSpace X]
    (G : SimpleGraph X) :
    Cardinal.lift G.borelDistinguishingNumber ≤ #X := by
  have hid : G.IsBorelDistinguishingColoring (id : X → X) :=
    ⟨measurable_id, fun φ hφ ↦ by ext v; exact congrFun hφ v⟩
  exact hid.borelDistinguishingNumber_le

/-- On any standard Borel space `X`, `G.borelDistinguishingSet` is nonempty. -/
theorem borelDistinguishingSet_nonempty [StandardBorelSpace X] (G : SimpleGraph X) :
    G.borelDistinguishingSet.Nonempty := by
  obtain ⟨s, hs, ⟨e⟩⟩ := MeasureTheory.exists_subset_real_measurableEquiv X
  have : StandardBorelSpace (↥s) := hs.standardBorel
  exact ⟨#(↥s), ↥s, inferInstance, this, e, rfl,
    ⟨e.measurable, fun φ hφ ↦ by ext v; exact e.injective (congrFun hφ v)⟩⟩

private lemma le_continuum_of_mem_borelDistinguishingSet {G : SimpleGraph X}
    {κ : Cardinal.{0}} (hκ : κ ∈ G.borelDistinguishingSet) : κ ≤ 𝔠 := by
  obtain ⟨K, _, hK, _, rfl, _⟩ := hκ
  obtain ⟨s, _, ⟨e⟩⟩ := MeasureTheory.exists_subset_real_measurableEquiv K
  calc #K = #(↥s) := Cardinal.mk_congr e.toEquiv
    _ ≤ #ℝ := Cardinal.mk_set_le s
    _ = 𝔠 := Cardinal.mk_real

private lemma borelDistinguishingNumber_mem_of_le_continuum {G : SimpleGraph X}
    (hle : G.borelDistinguishingNumber ≤ 𝔠) :
    G.borelDistinguishingNumber ∈ G.borelDistinguishingSet := by
  have hne : G.borelDistinguishingSet.Nonempty := by
    by_contra hemp
    rw [borelDistinguishingNumber_eq_succ_continuum_of_not_nonempty hemp] at hle
    exact (Order.lt_succ 𝔠).not_ge hle
  rw [borelDistinguishingNumber_eq_sInf hne]
  exact csInf_mem hne

/-- Classical vertex distinguishing number never exceeds the Borel distinguishing number on a
`Type 0` vertex space. -/
theorem vertexDistinguishingNumber_le_borelDistinguishingNumber {X₀ : Type 0}
    [MeasurableSpace X₀] [StandardBorelSpace X₀] (G : SimpleGraph X₀) :
    PaperLib.SimpleGraph.vertexDistinguishingNumber G ≤ G.borelDistinguishingNumber := by
  rw [borelDistinguishingNumber_eq_sInf (borelDistinguishingSet_nonempty G)]
  refine le_csInf (borelDistinguishingSet_nonempty G) ?_
  rintro κ ⟨K, _, _, c, rfl, hc⟩
  exact csInf_le (OrderBot.bddBelow _) ⟨K, c, rfl, hc.isDistinguishing⟩

/-- For every `k : ℕ`, `G.borelDistinguishingNumber ≤ k` if and only if `G` admits a Borel
distinguishing `Fin k`-coloring `c : X → Fin k`. -/
theorem borelDistinguishingNumber_le_natCast_iff {G : SimpleGraph X} {k : ℕ} :
    G.borelDistinguishingNumber ≤ (k : Cardinal.{0}) ↔
      ∃ c : X → Fin k, G.IsBorelDistinguishingColoring c := by
  constructor
  · intro hle
    have hmem := borelDistinguishingNumber_mem_of_le_continuum
      (hle.trans ((Cardinal.natCast_lt_aleph0 (n := k)).le.trans Cardinal.aleph0_le_continuum))
    obtain ⟨K, _, _, c, hKcard, hc⟩ := hmem
    have hK_le : #K ≤ #(Fin k) := by rw [hKcard, Cardinal.mk_fin]; exact hle
    obtain ⟨⟨e, he⟩⟩ := (Cardinal.le_def K (Fin k)).mp hK_le
    have : Countable K := Cardinal.mk_le_aleph0_iff.mp
      (hKcard.symm ▸ hle.trans (Cardinal.natCast_lt_aleph0 (n := k)).le)
    exact ⟨e ∘ c, hc.comp_of_injective (measurable_of_countable e) he⟩
  · rintro ⟨c, hc⟩
    exact (borelDistinguishingNumber_le_of_isBorelDistinguishingColoring hc).trans_eq (by simp)

/-- `G.borelDistinguishingNumber < ℵ₀` if and only if `G` admits a Borel distinguishing
`Fin k`-coloring for some `k : ℕ`. -/
theorem borelDistinguishingNumber_lt_aleph0_iff {G : SimpleGraph X} :
    G.borelDistinguishingNumber < ℵ₀ ↔
      ∃ (k : ℕ) (c : X → Fin k), G.IsBorelDistinguishingColoring c := by
  rw [Cardinal.lt_aleph0]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, borelDistinguishingNumber_le_natCast_iff.mp hk.le⟩,
    fun ⟨k, c, hc⟩ ↦ Cardinal.lt_aleph0.mp
      (lt_of_le_of_lt (borelDistinguishingNumber_le_natCast_iff.mpr ⟨c, hc⟩)
        Cardinal.natCast_lt_aleph0)⟩

/-- `G.borelDistinguishingNumber ≤ ℵ₀` if and only if `G` admits a countable Borel
distinguishing coloring `c : X → ℕ`. -/
theorem borelDistinguishingNumber_le_aleph0_iff {G : SimpleGraph X} :
    G.borelDistinguishingNumber ≤ ℵ₀ ↔ ∃ c : X → ℕ, G.IsBorelDistinguishingColoring c := by
  constructor
  · intro hle
    have hmem := borelDistinguishingNumber_mem_of_le_continuum
      (hle.trans Cardinal.aleph0_le_continuum)
    obtain ⟨K, _, _, c, hKcard, hc⟩ := hmem
    have hK_le : #K ≤ #ℕ := by rw [hKcard, Cardinal.mk_nat]; exact hle
    obtain ⟨⟨e, he⟩⟩ := (Cardinal.le_def K ℕ).mp hK_le
    have hc' : G.IsBorelDistinguishingColoring (e ∘ c) := by
      have : Countable K := Cardinal.mk_le_aleph0_iff.mp (hKcard.symm ▸ hle)
      exact hc.comp_of_injective (measurable_of_countable e) he
    exact ⟨e ∘ c, hc'⟩
  · rintro ⟨c, hc⟩
    exact (borelDistinguishingNumber_le_of_isBorelDistinguishingColoring hc).trans_eq (by simp)

/-- Direct bound `G.borelDistinguishingNumber ≤ ℵ₀` from a countable Borel distinguishing coloring
`c : X → ℕ`. -/
theorem borelDistinguishingNumber_le_aleph0_of_isBorelDistinguishingColoring {G : SimpleGraph X}
    {c : X → ℕ} (hc : G.IsBorelDistinguishingColoring c) :
    G.borelDistinguishingNumber ≤ ℵ₀ :=
  borelDistinguishingNumber_le_aleph0_iff.mpr ⟨c, hc⟩

/-- Bridge between `G.borelDistinguishingNumber ≤ ℵ₀` and existence of a measurable distinguishing
`ℕ`-coloring. -/
theorem borelDistinguishingNumber_le_aleph0_iff_exists_measurable_coloring {G : SimpleGraph X} :
    G.borelDistinguishingNumber ≤ ℵ₀ ↔
      ∃ c : X → ℕ, Measurable c ∧ PaperLib.SimpleGraph.IsDistinguishingVertexColoring G c :=
  borelDistinguishingNumber_le_aleph0_iff

/-- If a graph isomorphism `e : H ≃g G` is measurable in the forward direction, then
`H.borelDistinguishingNumber ≤ G.borelDistinguishingNumber`. -/
theorem borelDistinguishingNumber_mono_iso {Y : Type*} [MeasurableSpace Y]
    {H : SimpleGraph Y} {G : SimpleGraph X} (e : H ≃g G) (he_meas : Measurable e) :
    H.borelDistinguishingNumber ≤ G.borelDistinguishingNumber := by
  by_cases hne : G.borelDistinguishingSet.Nonempty
  · rw [borelDistinguishingNumber_eq_sInf hne]
    refine le_csInf hne ?_
    rintro κ ⟨K, _, _, c, rfl, hc⟩
    exact borelDistinguishingNumber_le_of_isBorelDistinguishingColoring (hc.comp_iso e he_meas)
  · rw [borelDistinguishingNumber_eq_succ_continuum_of_not_nonempty hne]
    by_cases hneH : H.borelDistinguishingSet.Nonempty
    · obtain ⟨κ, hκ⟩ := hneH
      have hκ_le : H.borelDistinguishingNumber ≤ κ := by
        rw [borelDistinguishingNumber_eq_sInf ⟨κ, hκ⟩]
        exact csInf_le (OrderBot.bddBelow _) hκ
      exact hκ_le.trans ((le_continuum_of_mem_borelDistinguishingSet hκ).trans (Order.le_succ 𝔠))
    · rw [borelDistinguishingNumber_eq_succ_continuum_of_not_nonempty hneH]

/-- Any graph admitting a nontrivial automorphism `φ ≠ 1` requires at least `2` colors for any
Borel distinguishing coloring. -/
theorem two_le_borelDistinguishingNumber_of_exists_iso_ne_one {G : SimpleGraph X}
    (hφ : ∃ φ : G ≃g G, φ ≠ 1) :
    2 ≤ G.borelDistinguishingNumber := by
  by_contra! hlt
  have hle1 : G.borelDistinguishingNumber ≤ (1 : ℕ) := by
    rcases Cardinal.lt_aleph0.mp (hlt.trans (by norm_num : (2 : Cardinal.{0}) < ℵ₀)) with
      ⟨k, hk_eq⟩
    rw [hk_eq] at hlt ⊢
    have hk2 : k < 2 := by exact_mod_cast hlt
    have hk1 : k ≤ 1 := by omega
    exact_mod_cast hk1
  obtain ⟨c, hc⟩ := borelDistinguishingNumber_le_natCast_iff.mp hle1
  obtain ⟨φ, hne⟩ := hφ
  exact hne (hc.isDistinguishing φ (funext fun x ↦ Subsingleton.elim (c (φ x)) (c x)))

/-- On a subsingleton vertex space, every graph has Borel distinguishing number at most `1`. -/
theorem borelDistinguishingNumber_bot_of_subsingleton [Subsingleton X] :
    (⊥ : SimpleGraph X).borelDistinguishingNumber ≤ 1 := by
  simpa using borelDistinguishingNumber_le_natCast_iff.mpr
    ⟨fun _ ↦ (0 : Fin 1), measurable_const, fun φ _ ↦ by
      ext x; exact Subsingleton.elim _ _⟩

/-- The complete graph `⊤ : SimpleGraph (Fin k)` has Borel distinguishing number `k`. -/
@[simp]
theorem borelDistinguishingNumber_top_fin (k : ℕ) :
    (⊤ : SimpleGraph (Fin k)).borelDistinguishingNumber = k := by
  refine le_antisymm ?_ ?_
  · exact borelDistinguishingNumber_le_natCast_iff.mpr
      ⟨id, measurable_id, fun φ hφ ↦ by
        ext i; exact congrArg Fin.val (congrFun hφ i)⟩
  · by_contra! hlt
    have hk_lt : (⊤ : SimpleGraph (Fin k)).borelDistinguishingNumber < ℵ₀ :=
      hlt.trans Cardinal.natCast_lt_aleph0
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp hk_lt
    have hmk : m < k := by rw [hm] at hlt; exact_mod_cast hlt
    obtain ⟨c, hc⟩ := borelDistinguishingNumber_le_natCast_iff.mp hm.le
    obtain ⟨i, j, hij, hcij⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by simpa using hmk)
    let σ : (⊤ : SimpleGraph (Fin k)) ≃g (⊤ : SimpleGraph (Fin k)) :=
      { toEquiv := Equiv.swap i j
        map_rel_iff' := by simp }
    have hcσ : c ∘ σ = c := funext fun x ↦ by
      by_cases hxi : x = i
      · subst hxi; simp [σ, Equiv.swap_apply_left, hcij]
      · by_cases hxj : x = j
        · subst hxj; simp [σ, Equiv.swap_apply_right, hcij]
        · simp [σ, Equiv.swap_apply_of_ne_of_ne hxi hxj]
    have h1 := hc.isDistinguishing σ hcσ
    have hswap := DFunLike.congr_fun h1 i
    simp [σ] at hswap
    exact hij hswap.symm

end BorelDistinguishingColoring

section PowerGraphChromatic

/-- Combining `SimpleGraph.HasBoundedDegree.powerGraph`, `SimpleGraph.IsBorelGraph.powerGraph`, and
`SimpleGraph.IsBorelGraph.borelChromaticNumber_le_succ_of_hasBoundedDegree` (`[KST99, Prop. 4.6]`):
any Borel graph `G` of bounded degree `Δ` on a standard Borel space satisfies
`χ_B(G^k) ≤ (Δ + 1) ^ k + 1` for every `k : ℕ`. -/
theorem IsBorelGraph.borelChromaticNumber_powerGraph_le {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {G : SimpleGraph X} {Δ : ℕ} (hB : G.IsBorelGraph)
    (hΔ : G.HasBoundedDegree Δ) (k : ℕ) :
    (G.powerGraph k).borelChromaticNumber ≤ (((Δ + 1) ^ k + 1 : ℕ) : Cardinal.{0}) := by
  simpa using
    (hB.powerGraph hΔ k).borelChromaticNumber_le_succ_of_hasBoundedDegree (hΔ.powerGraph k)

end PowerGraphChromatic

end SimpleGraph

namespace MulAction

section FreePart

/-- The **free part** of a group action `G ↷ X`: points `x : X` with trivial stabilizer in `G`. -/
@[expose] def freePart (G X : Type*) [Group G] [MulAction G X] : Set X :=
  {x : X | ∀ g : G, g ≠ 1 → g • x ≠ x}

/-- Definitional unfolding of `MulAction.freePart`. -/
lemma freePart_def (G X : Type*) [Group G] [MulAction G X] :
    freePart G X = {x : X | ∀ g : G, g ≠ 1 → g • x ≠ x} := rfl

/-- Membership characterization for `MulAction.freePart`. -/
@[simp, grind =]
lemma mem_freePart_iff {G X : Type*} [Group G] [MulAction G X] {x : X} :
    x ∈ freePart G X ↔ ∀ g : G, g ≠ 1 → g • x ≠ x :=
  Iff.rfl

/-- Group multiplication preserves membership in `MulAction.freePart G X`. -/
lemma freePart_smul_mem {G X : Type*} [Group G] [MulAction G X] (g : G) {x : X}
    (hx : x ∈ freePart G X) : g • x ∈ freePart G X := by
  intro h hh heq
  apply hx (g⁻¹ * h * g)
  · intro h1
    apply hh
    have := congrArg (fun z ↦ g * z * g⁻¹) h1
    simpa [mul_assoc] using this
  · calc (g⁻¹ * h * g) • x
        = g⁻¹ • (h • (g • x)) := by simp [mul_smul]
      _ = g⁻¹ • (g • x) := by rw [heq]
      _ = x := inv_smul_smul g x

/-- Shifting by `g : G` preserves membership in `MulAction.freePart G X`. -/
lemma freePart_smul_mem_iff {G X : Type*} [Group G] [MulAction G X] (g : G) {x : X} :
    g • x ∈ freePart G X ↔ x ∈ freePart G X :=
  ⟨fun h ↦ by simpa [inv_smul_smul] using freePart_smul_mem g⁻¹ h, freePart_smul_mem g⟩

/-- For a countable group `G` acting measurably by const-smul on a measurable space `X` with
measurable diagonal `[MeasurableEq X]`, `MulAction.freePart G X` is a measurable subset of `X`. -/
@[measurability]
theorem freePart_measurableSet {G X : Type*} [Group G] [Countable G] [MulAction G X]
    [MeasurableSpace X] [MeasurableEq X] [MeasurableConstSMul G X] :
    MeasurableSet (freePart G X) := by
  have heq : freePart G X = (⋃ g : {g : G // g ≠ 1}, {x : X | g.val • x = x})ᶜ := by
    ext x
    simp [freePart_def]
  rw [heq]
  refine (MeasurableSet.iUnion fun g ↦ ?_).compl
  exact measurableSet_eq_fun (measurable_const_smul g.val) measurable_id

/-- The free part `↥(MulAction.freePart G X)` of a measurable countable-group action on a
standard Borel space is itself a `StandardBorelSpace`. -/
theorem freePart_standardBorelSpace {G X : Type*} [Group G] [Countable G] [MulAction G X]
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableConstSMul G X] :
    StandardBorelSpace (freePart G X) :=
  let _ : MeasurableEq X :=
    ⟨Measurable.measurableSet_eq_of_standardBorel measurable_fst measurable_snd⟩
  (freePart_measurableSet (G := G) (X := X)).standardBorel

/-- Restricting a `MulAction G X` to `↥(MulAction.freePart G X)`. -/
scoped instance instMulActionFreePart {G X : Type*} [Group G] [MulAction G X] :
    MulAction G (freePart G X) where
  smul g x := ⟨g • x.val, freePart_smul_mem g x.property⟩
  one_smul x := Subtype.ext (one_smul G x.val)
  mul_smul g₁ g₂ x := Subtype.ext (mul_smul g₁ g₂ x.val)

/-- Restricting a `MeasurableConstSMul G X` action to `↥(MulAction.freePart G X)`. -/
scoped instance instMeasurableConstSMulFreePart {G X : Type*} [Group G]
    [MulAction G X] [MeasurableSpace X] [MeasurableConstSMul G X] :
    MeasurableConstSMul G (freePart G X) where
  measurable_const_smul g :=
    ((measurable_const_smul g).comp measurable_subtypeVal).subtype_mk

end FreePart

section SchreierGraph

/-- The **Schreier graph** `MulAction.schreierGraph G S X` on `X` induced by a subset `S : Set G`
of generators: vertices `x ≠ y` are adjacent iff `∃ s ∈ S, s • x = y ∨ s • y = x`. -/
@[expose] def schreierGraph (G : Type*) (S : Set G) (X : Type*) [Group G] [MulAction G X] :
    SimpleGraph X :=
  SimpleGraph.fromRel (fun x y ↦ ∃ s ∈ S, s • x = y)

/-- Definitional unfolding of `MulAction.schreierGraph`. -/
lemma schreierGraph_def (G : Type*) (S : Set G) (X : Type*) [Group G] [MulAction G X] :
    schreierGraph G S X = SimpleGraph.fromRel (fun x y ↦ ∃ s ∈ S, s • x = y) := rfl

section SchreierGraphProps

variable {G X : Type*} [Group G] [MulAction G X]

/-- Adjacency characterization for `MulAction.schreierGraph`. -/
@[simp, grind =]
lemma schreierGraph_adj {S : Set G} {x y : X} :
    (schreierGraph G S X).Adj x y ↔ x ≠ y ∧ ∃ s ∈ S, s • x = y ∨ s • y = x := by
  simp only [schreierGraph_def, SimpleGraph.fromRel_adj]
  refine and_congr_right' ⟨?_, ?_⟩
  · rintro (⟨s, hs, h⟩ | ⟨s, hs, h⟩)
    · exact ⟨s, hs, Or.inl h⟩
    · exact ⟨s, hs, Or.inr h⟩
  · rintro ⟨s, hs, h | h⟩
    · exact Or.inl ⟨s, hs, h⟩
    · exact Or.inr ⟨s, hs, h⟩

/-- When `S` is symmetric (`S⁻¹ = S`), `x` and `y` are adjacent in `MulAction.schreierGraph G S X`
iff `x ≠ y` and `∃ s ∈ S, s • x = y`. -/
lemma schreierGraph_adj_of_symm {S : Set G} (hS : S⁻¹ = S) {x y : X} :
    (schreierGraph G S X).Adj x y ↔ x ≠ y ∧ ∃ s ∈ S, s • x = y := by
  rw [schreierGraph_adj]
  refine and_congr_right' ⟨?_, fun ⟨s, hs, h⟩ ↦ ⟨s, hs, Or.inl h⟩⟩
  rintro ⟨s, hs, h | h⟩
  · exact ⟨s, hs, h⟩
  · refine ⟨s⁻¹, ?_, by rw [← h, inv_smul_smul]⟩
    have : s⁻¹ ∈ S⁻¹ := Set.inv_mem_inv.mpr hs
    rwa [hS] at this

/-- For a finite subset `S : Finset G`, `MulAction.schreierGraph G (S : Set G) X` has bounded
degree at most `(S ∪ S⁻¹).card` (and hence at most `2 * S.card`). -/
theorem schreierGraph_hasBoundedDegree [DecidableEq G] (S : Finset G) :
    (schreierGraph G (S : Set G) X).HasBoundedDegree ((S ∪ S⁻¹).card) := by
  classical
  rw [SimpleGraph.hasBoundedDegree_iff]
  intro x
  have hsub : (schreierGraph G (S : Set G) X).neighborSet x ⊆
      (((S ∪ S⁻¹).image (fun g : G ↦ g • x) : Finset X) : Set X) := by
    intro y hy
    rw [SimpleGraph.mem_neighborSet, schreierGraph_adj] at hy
    obtain ⟨_, s, hs, h | h⟩ := hy
    · exact Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨s, Finset.mem_union_left _ hs, h⟩)
    · exact Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨s⁻¹, Finset.mem_union_right _ (Finset.mem_inv.mpr (by simpa using hs)),
          by rw [← h, inv_smul_smul]⟩)
  calc ((schreierGraph G (S : Set G) X).neighborSet x).encard
      ≤ (((S ∪ S⁻¹).image (fun g : G ↦ g • x) : Finset X) : Set X).encard :=
        Set.encard_le_encard hsub
    _ = (((S ∪ S⁻¹).image (fun g : G ↦ g • x)).card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ ((S ∪ S⁻¹).card : ℕ∞) := by exact_mod_cast Finset.card_image_le

/-- When `S : Finset G` is symmetric, `MulAction.schreierGraph G (S : Set G) X` has bounded
degree `S.card`. -/
theorem schreierGraph_hasBoundedDegree_of_symm [DecidableEq G] {S : Finset G}
    (hS : S⁻¹ = S) :
    (schreierGraph G (S : Set G) X).HasBoundedDegree S.card := by
  simpa [hS] using schreierGraph_hasBoundedDegree (X := X) S

/-- When `S` is countable and `G` acts measurably by const-smul on a standard Borel space `X`,
`MulAction.schreierGraph G S X` is a Borel graph (`SimpleGraph.IsBorelGraph`). -/
theorem schreierGraph_isBorelGraph [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableConstSMul G X] {S : Set G} (hS : S.Countable) :
    (schreierGraph G S X).IsBorelGraph := by
  rw [SimpleGraph.isBorelGraph_iff]
  have : Countable S := hS.to_subtype
  have heq : {p : X × X | (schreierGraph G S X).Adj p.1 p.2} =
      {p : X × X | p.1 = p.2}ᶜ ∩
        ⋃ s : S, ({p : X × X | s.val • p.1 = p.2} ∪ {p : X × X | s.val • p.2 = p.1}) := by
    ext ⟨x, y⟩
    simp [schreierGraph_adj]
  rw [heq]
  refine (Measurable.measurableSet_eq_of_standardBorel measurable_fst measurable_snd).compl.inter ?_
  refine MeasurableSet.iUnion fun s ↦ MeasurableSet.union ?_ ?_
  · exact Measurable.measurableSet_eq_of_standardBorel
      ((measurable_const_smul s.val).comp measurable_fst) measurable_snd
  · exact Measurable.measurableSet_eq_of_standardBorel
      ((measurable_const_smul s.val).comp measurable_snd) measurable_fst

end SchreierGraphProps

/-- The **free-part Schreier graph** `MulAction.freePartSchreierGraph G S X`, obtained by inducing
`MulAction.schreierGraph G S X` on `MulAction.freePart G X`. -/
@[expose] def freePartSchreierGraph (G : Type*) (S : Set G) (X : Type*) [Group G] [MulAction G X] :
    SimpleGraph (freePart G X) :=
  (schreierGraph G S X).induce (freePart G X)

/-- Definitional unfolding of `MulAction.freePartSchreierGraph`. -/
lemma freePartSchreierGraph_def (G : Type*) (S : Set G) (X : Type*) [Group G] [MulAction G X] :
    freePartSchreierGraph G S X = (schreierGraph G S X).induce (freePart G X) := rfl

section FreePartSchreierGraphProps

variable {G X : Type*} [Group G] [MulAction G X]

/-- Adjacency characterization for `MulAction.freePartSchreierGraph`. -/
@[simp, grind =]
lemma freePartSchreierGraph_adj {S : Set G} {x y : freePart G X} :
    (freePartSchreierGraph G S X).Adj x y ↔
      x ≠ y ∧ ∃ s ∈ S, s • x.val = y.val ∨ s • y.val = x.val := by
  simp [freePartSchreierGraph_def, Subtype.ext_iff]

/-- When `S` is symmetric (`S⁻¹ = S`), `x` and `y` are adjacent in `freePartSchreierGraph G S X`
iff `x ≠ y` and `∃ s ∈ S, s • x.1 = y.1`. -/
lemma freePartSchreierGraph_adj_of_symm {S : Set G} (hS : S⁻¹ = S) {x y : freePart G X} :
    (freePartSchreierGraph G S X).Adj x y ↔ x ≠ y ∧ ∃ s ∈ S, s • x.val = y.val := by
  simpa [freePartSchreierGraph_def, Subtype.ext_iff] using
    (schreierGraph_adj_of_symm (G := G) hS (x := x.val) (y := y.val))

/-- For a finite subset `S : Finset G`, `MulAction.freePartSchreierGraph G (S : Set G) X` has
bounded degree `(S ∪ S⁻¹).card`. -/
theorem freePartSchreierGraph_hasBoundedDegree [DecidableEq G] (S : Finset G) :
    (freePartSchreierGraph G (S : Set G) X).HasBoundedDegree ((S ∪ S⁻¹).card) := by
  rw [SimpleGraph.hasBoundedDegree_iff]
  intro x
  have hinj : Function.Injective (Subtype.val : freePart G X → X) := Subtype.coe_injective
  have himg : ((Subtype.val : freePart G X → X) ''
        (freePartSchreierGraph G (S : Set G) X).neighborSet x) ⊆
      (schreierGraph G (S : Set G) X).neighborSet x.val := by
    rintro _ ⟨y, hy, rfl⟩
    exact hy
  calc ((freePartSchreierGraph G (S : Set G) X).neighborSet x).encard
      = ((Subtype.val : freePart G X → X) ''
          (freePartSchreierGraph G (S : Set G) X).neighborSet x).encard :=
        (hinj.injOn.encard_image).symm
    _ ≤ ((schreierGraph G (S : Set G) X).neighborSet x.val).encard := Set.encard_le_encard himg
    _ ≤ ((S ∪ S⁻¹).card : ℕ∞) := (schreierGraph_hasBoundedDegree S).encard_neighborSet_le x.val

/-- When `S : Finset G` is symmetric, `MulAction.freePartSchreierGraph G (S : Set G) X` has
bounded degree `S.card`. -/
theorem freePartSchreierGraph_hasBoundedDegree_of_symm [DecidableEq G] {S : Finset G}
    (hS : S⁻¹ = S) :
    (freePartSchreierGraph G (S : Set G) X).HasBoundedDegree S.card := by
  simpa [hS] using freePartSchreierGraph_hasBoundedDegree (X := X) S

/-- When `S` is countable and `G` acts measurably by const-smul on a standard Borel space `X`,
`MulAction.freePartSchreierGraph G S X` is a Borel graph (`SimpleGraph.IsBorelGraph`). -/
theorem freePartSchreierGraph_isBorelGraph [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableConstSMul G X] {S : Set G} (hS : S.Countable) :
    (freePartSchreierGraph G S X).IsBorelGraph := by
  rw [SimpleGraph.isBorelGraph_iff]
  have hin : Measurable (fun p : (freePart G X) × (freePart G X) ↦ (p.1.val, p.2.val)) :=
    measurable_subtypeVal.prodMap measurable_subtypeVal
  exact hin (schreierGraph_isBorelGraph hS).measurableSet_adj

/-- When `S : Finset G` and `G` acts measurably by const-smul on a standard Borel space `X`,
`MulAction.freePartSchreierGraph G (S : Set G) X` is a locally finite Borel graph. -/
theorem freePartSchreierGraph_isLocallyFiniteBorelGraph [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableConstSMul G X] (S : Finset G) :
    (freePartSchreierGraph G (S : Set G) X).IsLocallyFiniteBorelGraph := by
  classical
  let hB := freePartSchreierGraph_isBorelGraph (G := G) (X := X) S.countable_toSet
  exact hB.isLocallyFiniteBorelGraph_of_hasBoundedDegree
    (freePartSchreierGraph_hasBoundedDegree S)

end FreePartSchreierGraphProps

end SchreierGraph

section BernoulliFreePart

open ProbabilityTheory

/-- For a countable group `G` and measurable space `K` with `[MeasurableEq K]`,
`MulAction.freePart G (BernoulliShift G K)` is a measurable subset of `BernoulliShift G K`. -/
@[measurability]
theorem BernoulliShift.freePart_measurableSet {G K : Type*} [Group G] [Countable G]
    [MeasurableSpace K] [MeasurableEq K] :
    MeasurableSet (freePart G (BernoulliShift G K)) := by
  have heq : freePart G (BernoulliShift G K) =
      (⋃ g : {g : G // g ≠ 1}, ⋂ h : G,
        {ω : BernoulliShift G K | ω (g.val⁻¹ * h) = ω h})ᶜ := by
    ext ω
    simp [freePart_def, BernoulliShift.ext_iff]
  rw [heq]
  refine (MeasurableSet.iUnion fun g ↦ MeasurableSet.iInter fun h ↦ ?_).compl
  exact measurableSet_eq_fun (BernoulliShift.measurable_eval (g.val⁻¹ * h))
    (BernoulliShift.measurable_eval h)

/-- For an infinite countable group `G` and finite alphabet `K` with at least `2` elements, the
free part `MulAction.freePart G (BernoulliShift G K)` has full uniform Bernoulli measure `1`. -/
theorem BernoulliShift.freePart_measure_eq_one_of_isUniformOn {G K : Type*} [Group G]
    [Countable G] [Infinite G] [Finite K] [Nontrivial K] [MeasurableSpace K]
    [MeasurableSingletonClass K] :
    BernoulliShift.measure G (uniformOn (Set.univ : Set K))
        (freePart G (BernoulliShift G K)) = 1 := by
  have : Fintype K := Fintype.ofFinite K
  have : MeasurableEq K := ⟨DiscreteMeasurableSpace.forall_measurableSet _⟩
  obtain ⟨a⟩ := (inferInstance : Nonempty K)
  have hE : MeasurableSet ({a} : Set K) := measurableSet_singleton a
  have hE0 : 0 < uniformOn (Set.univ : Set K) {a} := by
    rw [uniformOn_univ, Measure.count_singleton', one_div]
    · exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
    · exact hE
  have hE1 : uniformOn (Set.univ : Set K) {a} < 1 := by
    rw [uniformOn_univ, Measure.count_singleton', one_div]
    · have hcard : (1 : ℝ≥0∞) < (Fintype.card K : ℝ≥0∞) := by
        exact_mod_cast Fintype.one_lt_card
      exact ENNReal.inv_lt_one.mpr hcard
    · exact hE
  have hcompl_eq : (freePart G (BernoulliShift G K))ᶜ =
      ⋃ g : {g : G // g ≠ 1}, MulAction.fixedBy (BernoulliShift G K) g.val := by
    ext ω
    simp [freePart_def, MulAction.mem_fixedBy]
  have hcompl_zero :
      BernoulliShift.measure G (uniformOn (Set.univ : Set K))
          (freePart G (BernoulliShift G K))ᶜ = 0 := by
    rw [hcompl_eq]
    exact measure_iUnion_null fun g ↦
      BernoulliShift.measure_fixedBy_eq_zero_of_exists_measure_lt_one
        (uniformOn (Set.univ : Set K)) hE hE0 hE1 g.property
  have huniv :
      BernoulliShift.measure G (uniformOn (Set.univ : Set K))
          (freePart G (BernoulliShift G K)) +
        BernoulliShift.measure G (uniformOn (Set.univ : Set K))
          (freePart G (BernoulliShift G K))ᶜ = 1 := by
    rw [measure_add_measure_compl (BernoulliShift.freePart_measurableSet (G := G) (K := K)),
      measure_univ]
  simpa [hcompl_zero] using huniv

/-- Conull version of `BernoulliShift.freePart_measure_eq_one_of_isUniformOn`:
`freePart G (BernoulliShift G K) =ᵐ[μ] Set.univ`. -/
theorem BernoulliShift.freePart_ae_eq_univ {G K : Type*} [Group G]
    [Countable G] [Infinite G] [Finite K] [Nontrivial K] [MeasurableSpace K]
    [MeasurableSingletonClass K] :
    (freePart G (BernoulliShift G K) : Set (BernoulliShift G K)) =ᵐ[
      BernoulliShift.measure G (uniformOn (Set.univ : Set K))] Set.univ := by
  have : MeasurableEq K := ⟨DiscreteMeasurableSpace.forall_measurableSet _⟩
  refine ae_eq_univ.mpr ?_
  rw [measure_compl (BernoulliShift.freePart_measurableSet (G := G) (K := K)) (measure_ne_top _ _),
    BernoulliShift.freePart_measure_eq_one_of_isUniformOn, measure_univ, tsub_self]

end BernoulliFreePart

end MulAction

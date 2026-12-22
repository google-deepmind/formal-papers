module

public import PaperLib.Combinatorics.Hypergraph.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Cylinders

import PaperLib.Probability.StatisticalMechanics.DobrushinUniqueness

/-!
# Locally Finite Hypergraph Boundaries and Pre-Modification Weights

Foundational boundary sets for locally finite hypergraphs with finite edges, pre-modification
weight families `(h_e)_{e ∈ E(H)}` bounded strictly away from zero and above, logarithmic
oscillations `δ(e) = log M_e - log m_e`, finite-volume product weights `h_Λ(σ)`, and the
pre-modification consistency identity `h_{Λ₁}(σ) h_{Λ₂}(σ') = h_{Λ₁}(σ') h_{Λ₂}(σ)`.

## Main declarations

* `Hypergraph.IsLocallyFinite`, `Hypergraph.edgesTouching`, `Hypergraph.edgesWithin`,
  `Hypergraph.edgesBoundary`, `Hypergraph.vertexBoundary`, `Hypergraph.incEdgesSub`,
  `Hypergraph.incEdgesSubFinset`, `Hypergraph.edgesTouchingFinset`,
  `Hypergraph.sharedEdgesFinset`, `Hypergraph.edgeVertexFinset`,
  `Hypergraph.finite_vertexBoundary_of_finset`.
* `ProbabilityTheory.preModProdWeight`, `ProbabilityTheory.preModLogOsc`,
  `ProbabilityTheory.IsPreModWeights`, `ProbabilityTheory.preModProdWeight_consistency`.

## References

* Dorota Kepa-Maksymowicz, Yuri Kozitsky, *Uniqueness of Markov random fields with higher-order
  dependencies*, arXiv:2304.11369 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Hypergraph

/-! ### Section 1: Hypergraph finiteness and boundaries -/

namespace Hypergraph

section FinitenessAndBoundaries

variable {V : Type*}

/-- A hypergraph `H` is **locally finite** if every vertex has finitely many incident edges. -/
def IsLocallyFinite (H : Hypergraph V) : Prop := ∀ v : V, (H.incEdges v).Finite

/-- Definitional unfolding of `Hypergraph.IsLocallyFinite`. -/
lemma isLocallyFinite_def (H : Hypergraph V) :
    H.IsLocallyFinite ↔ ∀ v : V, (H.incEdges v).Finite := Iff.rfl

/-- Characterization of `Hypergraph.IsLocallyFinite`. -/
@[simp, grind =]
theorem isLocallyFinite_iff {H : Hypergraph V} :
    H.IsLocallyFinite ↔ ∀ v : V, (H.incEdges v).Finite := Iff.rfl

/-- Every vertex in a locally finite hypergraph has finitely many incident edges. -/
theorem IsLocallyFinite.finite_incEdges {H : Hypergraph V} (hH : H.IsLocallyFinite) (v : V) :
    (H.incEdges v).Finite := hH v

/-- Hyperedges of `H` intersecting `Λ` (`E_Λ`). -/
def edgesTouching (H : Hypergraph V) (Λ : Set V) : Set ↥E(H) := {e | (e.val ∩ Λ).Nonempty}

/-- Definitional unfolding of `Hypergraph.edgesTouching`. -/
lemma edgesTouching_def (H : Hypergraph V) (Λ : Set V) :
    H.edgesTouching Λ = {e : ↥E(H) | (e.val ∩ Λ).Nonempty} := rfl

/-- Membership characterization for `Hypergraph.edgesTouching`. -/
@[simp, grind =]
theorem mem_edgesTouching_iff {H : Hypergraph V} {Λ : Set V} {e : ↥E(H)} :
    e ∈ H.edgesTouching Λ ↔ (e.val ∩ Λ).Nonempty := Iff.rfl

/-- Hyperedges of `H` contained in `Λ` (`E°_Λ`). -/
def edgesWithin (H : Hypergraph V) (Λ : Set V) : Set ↥E(H) := {e | e.val ⊆ Λ}

/-- Definitional unfolding of `Hypergraph.edgesWithin`. -/
lemma edgesWithin_def (H : Hypergraph V) (Λ : Set V) :
    H.edgesWithin Λ = {e : ↥E(H) | e.val ⊆ Λ} := rfl

/-- Membership characterization for `Hypergraph.edgesWithin`. -/
@[simp, grind =]
theorem mem_edgesWithin_iff {H : Hypergraph V} {Λ : Set V} {e : ↥E(H)} :
    e ∈ H.edgesWithin Λ ↔ e.val ⊆ Λ := Iff.rfl

/-- Boundary hyperedges of `H` intersecting both `Λ` and `Λᶜ` (`∂E_Λ`). -/
def edgesBoundary (H : Hypergraph V) (Λ : Set V) : Set ↥E(H) :=
  {e | (e.val ∩ Λ).Nonempty ∧ (e.val ∩ Λᶜ).Nonempty}

/-- Definitional unfolding of `Hypergraph.edgesBoundary`. -/
lemma edgesBoundary_def (H : Hypergraph V) (Λ : Set V) :
    H.edgesBoundary Λ = {e : ↥E(H) | (e.val ∩ Λ).Nonempty ∧ (e.val ∩ Λᶜ).Nonempty} := rfl

/-- Membership characterization for `Hypergraph.edgesBoundary`. -/
@[simp, grind =]
theorem mem_edgesBoundary_iff {H : Hypergraph V} {Λ : Set V} {e : ↥E(H)} :
    e ∈ H.edgesBoundary Λ ↔ (e.val ∩ Λ).Nonempty ∧ (e.val ∩ Λᶜ).Nonempty := Iff.rfl

/-- Exterior vertex boundary `∂Δ`: vertices outside `Δ` sharing an edge with `Δ`. -/
def vertexBoundary (H : Hypergraph V) (Δ : Set V) : Set V :=
  {y ∈ Δᶜ | ∃ x ∈ Δ, ∃ e ∈ E(H), x ∈ e ∧ y ∈ e}

/-- Definitional unfolding of `Hypergraph.vertexBoundary`. -/
lemma vertexBoundary_def (H : Hypergraph V) (Δ : Set V) :
    H.vertexBoundary Δ = {y ∈ Δᶜ | ∃ x ∈ Δ, ∃ e ∈ E(H), x ∈ e ∧ y ∈ e} := rfl

/-- Membership characterization for `Hypergraph.vertexBoundary`. -/
@[simp, grind =]
theorem mem_vertexBoundary_iff {H : Hypergraph V} {Δ : Set V} {y : V} :
    y ∈ H.vertexBoundary Δ ↔ y ∈ Δᶜ ∧ ∃ x ∈ Δ, ∃ e ∈ E(H), x ∈ e ∧ y ∈ e := Iff.rfl

/-- The exterior vertex boundary `H.vertexBoundary Δ` is contained in `Δᶜ`. -/
theorem vertexBoundary_subset_compl (H : Hypergraph V) (Δ : Set V) :
    H.vertexBoundary Δ ⊆ Δᶜ := fun _ hy ↦ hy.1

/-- Union formula for `H.vertexBoundary Δ` over boundary hyperedges. -/
theorem vertexBoundary_eq_biUnion (H : Hypergraph V) (Δ : Set V) :
    H.vertexBoundary Δ = ⋃ e ∈ H.edgesBoundary Δ, e.val ∩ Δᶜ := by
  ext y
  simp only [mem_vertexBoundary_iff, mem_iUnion, mem_edgesBoundary_iff, mem_inter_iff, exists_prop]
  exact ⟨fun ⟨hy, x, hx, e, he, hxe, hye⟩ ↦ ⟨⟨e, he⟩, ⟨⟨x, hxe, hx⟩, ⟨y, hye, hy⟩⟩, hye, hy⟩,
    fun ⟨e, ⟨⟨x, hxe, hx⟩, _⟩, hye, hy⟩ ↦ ⟨hy, x, hx, e.val, e.property, hxe, hye⟩⟩

/-- Subtype-indexed incident edge set `{e : ↥E(H) | v ∈ e.1}` (`E_v`). -/
def incEdgesSub (H : Hypergraph V) (v : V) : Set ↥E(H) := {e | v ∈ e.val}

/-- Definitional unfolding of `Hypergraph.incEdgesSub`. -/
lemma incEdgesSub_def (H : Hypergraph V) (v : V) :
    H.incEdgesSub v = {e : ↥E(H) | v ∈ e.val} := rfl

/-- Membership characterization for `Hypergraph.incEdgesSub`. -/
@[simp, grind =]
theorem mem_incEdgesSub_iff {H : Hypergraph V} {v : V} {e : ↥E(H)} :
    e ∈ H.incEdgesSub v ↔ v ∈ e.val := Iff.rfl

/-- Finite set of hyperedges in `↥E(H)` incident to `v`, when `H` is locally finite. -/
noncomputable def incEdgesSubFinset (H : Hypergraph V) (hH : H.IsLocallyFinite) (v : V) :
    Finset ↥E(H) := ((hH v).preimage Subtype.val_injective.injOn).toFinset

/-- Membership characterization for `Hypergraph.incEdgesSubFinset`. -/
@[simp, grind =]
theorem mem_incEdgesSubFinset_iff {H : Hypergraph V} {hH : H.IsLocallyFinite} {v : V}
    {e : ↥E(H)} : e ∈ H.incEdgesSubFinset hH v ↔ v ∈ e.val := by
  simp [incEdgesSubFinset, mem_incEdges_iff]

/-- Coercion of `H.incEdgesSubFinset hH v` to `Set ↥E(H)` equals `H.incEdgesSub v`. -/
@[simp]
theorem coe_incEdgesSubFinset (H : Hypergraph V) (hH : H.IsLocallyFinite) (v : V) :
    (H.incEdgesSubFinset hH v : Set ↥E(H)) = H.incEdgesSub v := by ext e; simp

/-- Finite set of hyperedges of locally finite `H` intersecting `Λ : Finset V`. -/
noncomputable def edgesTouchingFinset (H : Hypergraph V) (hH : H.IsLocallyFinite) (Λ : Finset V) :
    Finset ↥E(H) := by classical exact Λ.biUnion (H.incEdgesSubFinset hH)

/-- Membership in `H.edgesTouchingFinset hH Λ` by intersecting `Λ`. -/
@[simp]
theorem mem_edgesTouchingFinset_iff {H : Hypergraph V} {hH : H.IsLocallyFinite} {Λ : Finset V}
    {e : ↥E(H)} : e ∈ H.edgesTouchingFinset hH Λ ↔ (e.val ∩ (Λ : Set V)).Nonempty := by
  classical simp [edgesTouchingFinset, Set.Nonempty, and_comm]

/-- Membership in `H.edgesTouchingFinset hH Λ` as an existential over `v ∈ Λ`. -/
theorem mem_edgesTouchingFinset_iff_exists {H : Hypergraph V} {hH : H.IsLocallyFinite}
    {Λ : Finset V} {e : ↥E(H)} : e ∈ H.edgesTouchingFinset hH Λ ↔ ∃ v ∈ Λ, v ∈ e.val := by
  rw [mem_edgesTouchingFinset_iff]
  exact ⟨fun ⟨v, h1, h2⟩ ↦ ⟨v, h2, h1⟩, fun ⟨v, h1, h2⟩ ↦ ⟨v, h2, h1⟩⟩

/-- Coercion of `H.edgesTouchingFinset hH Λ` to `Set ↥E(H)` equals `H.edgesTouching Λ`. -/
@[simp]
theorem coe_edgesTouchingFinset (H : Hypergraph V) (hH : H.IsLocallyFinite) (Λ : Finset V) :
    (H.edgesTouchingFinset hH Λ : Set ↥E(H)) = H.edgesTouching (Λ : Set V) := by ext e; simp

/-- No hyperedges touch the empty finset. -/
@[simp]
theorem edgesTouchingFinset_empty (H : Hypergraph V) (hH : H.IsLocallyFinite) :
    H.edgesTouchingFinset hH ∅ = ∅ := by ext e; simp

/-- Hyperedges touching `{v}` are exactly the incident hyperedges at `v`. -/
@[simp]
theorem edgesTouchingFinset_singleton (H : Hypergraph V) (hH : H.IsLocallyFinite) (v : V) :
    H.edgesTouchingFinset hH {v} = H.incEdgesSubFinset hH v := by ext e; simp

/-- Monotonicity of `H.edgesTouchingFinset hH` with respect to `Finset` inclusion. -/
theorem edgesTouchingFinset_mono {H : Hypergraph V} (hH : H.IsLocallyFinite)
    {Λ₁ Λ₂ : Finset V} (hΛ : Λ₁ ⊆ Λ₂) :
    H.edgesTouchingFinset hH Λ₁ ⊆ H.edgesTouchingFinset hH Λ₂ := fun _ he ↦
  let ⟨v, hv, hve⟩ := mem_edgesTouchingFinset_iff_exists.mp he
  mem_edgesTouchingFinset_iff_exists.mpr ⟨v, hΛ hv, hve⟩

/-- Any hyperedge touching `Λ` is contained in `Λ ∪ H.vertexBoundary Λ`. -/
theorem subset_union_vertexBoundary_of_mem_edgesTouchingFinset {H : Hypergraph V}
    {hH : H.IsLocallyFinite} {Λ : Finset V} {e : ↥E(H)}
    (he : e ∈ H.edgesTouchingFinset hH Λ) :
    e.val ⊆ (Λ : Set V) ∪ H.vertexBoundary (Λ : Set V) := by
  obtain ⟨x, hxΛ, hxe⟩ := mem_edgesTouchingFinset_iff_exists.mp he
  intro y hye
  by_cases hyΛ : y ∈ (Λ : Set V)
  · exact Or.inl hyΛ
  · exact Or.inr ⟨hyΛ, x, hxΛ, e.val, e.property, hxe, hye⟩

/-- Finite set of hyperedges containing both `i` and `j`, when `H` is locally finite. -/
noncomputable def sharedEdgesFinset (H : Hypergraph V) (hH : H.IsLocallyFinite) (i j : V) :
    Finset ↥E(H) := by classical exact H.incEdgesSubFinset hH i ∩ H.incEdgesSubFinset hH j

/-- Membership characterization for `Hypergraph.sharedEdgesFinset`. -/
@[simp, grind =]
theorem mem_sharedEdgesFinset_iff {H : Hypergraph V} {hH : H.IsLocallyFinite} {i j : V}
    {e : ↥E(H)} : e ∈ H.sharedEdgesFinset hH i j ↔ i ∈ e.val ∧ j ∈ e.val := by
  classical simp [sharedEdgesFinset]

/-- Under `[DecidableEq ↥E(H)]`, `sharedEdgesFinset` is the intersection of incident finsets. -/
theorem sharedEdgesFinset_eq_inter (H : Hypergraph V) [DecidableEq ↥E(H)]
    (hH : H.IsLocallyFinite) (i j : V) :
    H.sharedEdgesFinset hH i j = H.incEdgesSubFinset hH i ∩ H.incEdgesSubFinset hH j := by
  ext e; simp

/-- Finite vertex set of a hyperedge `e : ↥E(H)` when every hyperedge of `H` is finite. -/
noncomputable def edgeVertexFinset (H : Hypergraph V) (hfin : ∀ e ∈ E(H), e.Finite) (e : ↥E(H)) :
    Finset V := (hfin e.val e.property).toFinset

/-- Definitional unfolding of `Hypergraph.edgeVertexFinset`. -/
lemma edgeVertexFinset_def (H : Hypergraph V) (hfin : ∀ e ∈ E(H), e.Finite) (e : ↥E(H)) :
    H.edgeVertexFinset hfin e = (hfin e.val e.property).toFinset := rfl

/-- Membership characterization for `Hypergraph.edgeVertexFinset`. -/
@[simp, grind =]
theorem mem_edgeVertexFinset_iff {H : Hypergraph V} {hfin : ∀ e ∈ E(H), e.Finite}
    {e : ↥E(H)} {v : V} :
    v ∈ H.edgeVertexFinset hfin e ↔ v ∈ e.val := by simp [edgeVertexFinset]

/-- Coercion of `H.edgeVertexFinset hfin e` to `Set V` equals `e.1`. -/
@[simp]
theorem coe_edgeVertexFinset (H : Hypergraph V) (hfin : ∀ e ∈ E(H), e.Finite) (e : ↥E(H)) :
    (H.edgeVertexFinset hfin e : Set V) = e.val := by simp [edgeVertexFinset]

/-- The exterior vertex boundary of any finite set in a locally finite hypergraph with finite
edges is finite. -/
theorem finite_vertexBoundary_of_finset (H : Hypergraph V) (hH : H.IsLocallyFinite)
    (hfin : ∀ e ∈ E(H), e.Finite) (Λ : Finset V) :
    (H.vertexBoundary (Λ : Set V)).Finite := by
  refine ((H.edgesTouchingFinset hH Λ).finite_toSet.biUnion fun e _ ↦ hfin e.val
      e.property).subset ?_
  rintro y ⟨_, x, hxΛ, e, he, hxe, hye⟩
  exact Set.mem_iUnion₂.mpr ⟨⟨e, he⟩, mem_edgesTouchingFinset_iff_exists.mpr ⟨x, hxΛ, hxe⟩, hye⟩

end FinitenessAndBoundaries

end Hypergraph


/-! ### Section 2: Pre-modification weights, logarithmic oscillation, and consistency -/

namespace ProbabilityTheory

section PreModWeights

variable {V S : Type*}

/-- Finite-volume pre-modification product weight `h_Λ(σ) = ∏_{e ∈ E_Λ} h_e(σ)`. -/
noncomputable def preModProdWeight (H : Hypergraph V) (hH : H.IsLocallyFinite)
    (h : ↥E(H) → (V → S) → ℝ≥0) (Λ : Finset V) (σ : V → S) : ℝ≥0 :=
  ∏ e ∈ H.edgesTouchingFinset hH Λ, h e σ

/-- Definitional unfolding of `preModProdWeight`. -/
lemma preModProdWeight_def (H : Hypergraph V) (hH : H.IsLocallyFinite)
    (h : ↥E(H) → (V → S) → ℝ≥0) (Λ : Finset V) (σ : V → S) :
    preModProdWeight H hH h Λ σ = ∏ e ∈ H.edgesTouchingFinset hH Λ, h e σ := rfl

/-- Evaluation formula for `preModProdWeight`. -/
@[simp, grind =]
theorem preModProdWeight_apply (H : Hypergraph V) (hH : H.IsLocallyFinite)
    (h : ↥E(H) → (V → S) → ℝ≥0) (Λ : Finset V) (σ : V → S) :
    preModProdWeight H hH h Λ σ = ∏ e ∈ H.edgesTouchingFinset hH Λ, h e σ := rfl

/-- On the empty volume, `preModProdWeight` equals `1`. -/
theorem preModProdWeight_empty (H : Hypergraph V) (hH : H.IsLocallyFinite)
    (h : ↥E(H) → (V → S) → ℝ≥0) (σ : V → S) :
    preModProdWeight H hH h ∅ σ = 1 := by simp [preModProdWeight]

/-- Logarithmic oscillation `δ(e) = log M - log m`. -/
noncomputable def preModLogOsc (m M : ℝ≥0) : ℝ := Real.log (M : ℝ) - Real.log (m : ℝ)

/-- Definitional unfolding of `preModLogOsc`. -/
lemma preModLogOsc_def (m M : ℝ≥0) :
    preModLogOsc m M = Real.log (M : ℝ) - Real.log (m : ℝ) := rfl

/-- When `0 < m ≤ M`, `0 ≤ preModLogOsc m M`. -/
theorem preModLogOsc_nonneg {m M : ℝ≥0} (hm : 0 < m) (hmM : m ≤ M) :
    0 ≤ preModLogOsc m M :=
  sub_nonneg.mpr (Real.log_le_log (NNReal.coe_pos.mpr hm) (NNReal.coe_le_coe.mpr hmM))

/-- When `0 < m` and `0 < M`, `Real.exp (preModLogOsc m M) = (M : ℝ) / (m : ℝ)`. -/
theorem exp_preModLogOsc_eq {m M : ℝ≥0} (hm : 0 < m) (hM : 0 < M) :
    Real.exp (preModLogOsc m M) = (M : ℝ) / (m : ℝ) := by
  rw [preModLogOsc_def, Real.exp_sub, Real.exp_log (NNReal.coe_pos.mpr hM),
    Real.exp_log (NNReal.coe_pos.mpr hm)]

variable [MeasurableSpace S]

/-- A family `h` is a pre-modification weight family on `H` bounded between `m` and `M` if
`0 < m e`, `m e ≤ h e σ ≤ M e`, and each `h e` is measurable with respect to
`cylinderEvents e.1`. -/
def IsPreModWeights (H : Hypergraph V) (h : ↥E(H) → (V → S) → ℝ≥0)
    (m M : ↥E(H) → ℝ≥0) : Prop :=
  (∀ e : ↥E(H),
    Measurable[cylinderEvents (X := fun _ : V ↦ S) e.val, inferInstance] (h e)) ∧
    (∀ e : ↥E(H), 0 < m e) ∧ (∀ (e : ↥E(H)) (σ : V → S), m e ≤ h e σ ∧ h e σ ≤ M e)

/-- Definitional unfolding of `IsPreModWeights`. -/
lemma isPreModWeights_def (H : Hypergraph V) (h : ↥E(H) → (V → S) → ℝ≥0)
    (m M : ↥E(H) → ℝ≥0) :
    IsPreModWeights H h m M ↔
      (∀ e : ↥E(H),
        Measurable[cylinderEvents (X := fun _ : V ↦ S) e.val, inferInstance] (h e)) ∧
        (∀ e : ↥E(H), 0 < m e) ∧ (∀ (e : ↥E(H)) (σ : V → S), m e ≤ h e σ ∧ h e σ ≤ M e) :=
  Iff.rfl

/-- Characterization of `IsPreModWeights`. -/
@[simp, grind =]
theorem isPreModWeights_iff {H : Hypergraph V} {h : ↥E(H) → (V → S) → ℝ≥0}
    {m M : ↥E(H) → ℝ≥0} :
    IsPreModWeights H h m M ↔
      (∀ e : ↥E(H),
        Measurable[cylinderEvents (X := fun _ : V ↦ S) e.val, inferInstance] (h e)) ∧
        (∀ e : ↥E(H), 0 < m e) ∧ (∀ (e : ↥E(H)) (σ : V → S), m e ≤ h e σ ∧ h e σ ≤ M e) :=
  Iff.rfl

/-- Each weight `h e` is measurable with respect to `cylinderEvents e.1`. -/
theorem IsPreModWeights.measurable_cylinderEvents {H : Hypergraph V}
    {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0}
    (hw : IsPreModWeights H h m M) (e : ↥E(H)) :
    Measurable[cylinderEvents (X := fun _ : V ↦ S) e.val, inferInstance] (h e) := hw.1 e

/-- Each weight `h e` is measurable with respect to the product `σ`-algebra. -/
theorem IsPreModWeights.measurable {H : Hypergraph V}
    {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0}
    (hw : IsPreModWeights H h m M) (e : ↥E(H)) : Measurable (h e) :=
  (hw.1 e).mono cylinderEvents_le_pi le_rfl

/-- The lower bound `m e` is strictly positive for every hyperedge `e`. -/
theorem IsPreModWeights.m_pos {H : Hypergraph V}
    {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0}
    (hw : IsPreModWeights H h m M) (e : ↥E(H)) : 0 < m e := hw.2.1 e

/-- Pointwise lower bound `m e ≤ h e σ`. -/
theorem IsPreModWeights.m_le {H : Hypergraph V}
    {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0}
    (hw : IsPreModWeights H h m M) (e : ↥E(H)) (σ : V → S) : m e ≤ h e σ := (hw.2.2 e σ).1

/-- Pointwise upper bound `h e σ ≤ M e`. -/
theorem IsPreModWeights.le_M {H : Hypergraph V}
    {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0}
    (hw : IsPreModWeights H h m M) (e : ↥E(H)) (σ : V → S) : h e σ ≤ M e := (hw.2.2 e σ).2

/-- When `S` is nonempty, `m e ≤ M e` for every hyperedge `e`. -/
theorem IsPreModWeights.m_le_M [Nonempty S] {H : Hypergraph V}
    {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0}
    (hw : IsPreModWeights H h m M) (e : ↥E(H)) : m e ≤ M e :=
  let σ₀ : V → S := fun _ ↦ Classical.arbitrary S
  (hw.m_le e σ₀).trans (hw.le_M e σ₀)

/-- If two configurations agree on `e.1`, then `h e` evaluates identically on them. -/
theorem IsPreModWeights.eq_of_eqOn {H : Hypergraph V}
    {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0}
    (hw : IsPreModWeights H h m M) (e : ↥E(H)) {σ σ' : V → S}
    (heq : ∀ v ∈ e.val, σ v = σ' v) : h e σ = h e σ' := by
  have hm : Measurable[MeasurableSpace.comap (fun (ξ : V → S) (k : e.val) ↦ ξ k.val) inferInstance,
      inferInstance] (h e) :=
    cylinderEvents_eq_comap_restrict (Ξ := fun _ : V ↦ S) e.val ▸ hw.1 e
  rcases hm (MeasurableSet.singleton (h e σ)) with ⟨B, _, hB⟩
  have hmem : σ ∈ (fun (ξ : V → S) (k : e.val) ↦ ξ k.val) ⁻¹' B := hB.symm ▸ rfl
  have hrestr : (fun k : e.val ↦ σ k.val) = (fun k : e.val ↦ σ' k.val) :=
      funext fun k ↦ heq k.val k.property
  have hmem' : σ' ∈ h e ⁻¹' {h e σ} := by
    rw [← hB, mem_preimage, ← hrestr]; exact hmem
  exact (mem_singleton_iff.mp (mem_preimage.mp hmem')).symm

/-- Lower bound `∏_{e ∈ E_Λ} m_e ≤ preModProdWeight ... Λ σ`. -/
theorem prod_m_le_preModProdWeight {H : Hypergraph V} (hH : H.IsLocallyFinite)
    {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0}
    (hw : IsPreModWeights H h m M) (Λ : Finset V) (σ : V → S) :
    ∏ e ∈ H.edgesTouchingFinset hH Λ, m e ≤ preModProdWeight H hH h Λ σ :=
  Finset.prod_le_prod fun e _ ↦ hw.m_le e σ

/-- Upper bound `preModProdWeight ... Λ σ ≤ ∏_{e ∈ E_Λ} M_e`. -/
theorem preModProdWeight_le_prod_M {H : Hypergraph V} (hH : H.IsLocallyFinite)
    {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0}
    (hw : IsPreModWeights H h m M) (Λ : Finset V) (σ : V → S) :
    preModProdWeight H hH h Λ σ ≤ ∏ e ∈ H.edgesTouchingFinset hH Λ, M e :=
  Finset.prod_le_prod fun e _ ↦ hw.le_M e σ

/-- Strict positivity `0 < preModProdWeight ... Λ σ` under `IsPreModWeights`. -/
theorem preModProdWeight_pos {H : Hypergraph V} (hH : H.IsLocallyFinite)
    {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0}
    (hw : IsPreModWeights H h m M) (Λ : Finset V) (σ : V → S) :
    0 < preModProdWeight H hH h Λ σ :=
  Finset.prod_pos fun e _ ↦ (hw.m_pos e).trans_le (hw.m_le e σ)

/-- `preModProdWeight H hH h Λ` is measurable on `V → S` under `IsPreModWeights`. -/
theorem measurable_preModProdWeight {H : Hypergraph V} (hH : H.IsLocallyFinite)
    {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0}
    (hw : IsPreModWeights H h m M) (Λ : Finset V) :
    Measurable (preModProdWeight H hH h Λ) := by
  change Measurable fun σ ↦ ∏ e ∈ H.edgesTouchingFinset hH Λ, h e σ
  exact Finset.measurable_fun_prod _ fun e _ ↦ hw.measurable e

/-- If two configurations agree on `Λ ∪ H.vertexBoundary Λ`, `preModProdWeight` matches. -/
theorem preModProdWeight_eq_of_eqOn {H : Hypergraph V} (hH : H.IsLocallyFinite)
    {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0}
    (hw : IsPreModWeights H h m M) {Λ : Finset V} {σ σ' : V → S}
    (heq : ∀ v ∈ (Λ : Set V) ∪ H.vertexBoundary (Λ : Set V), σ v = σ' v) :
    preModProdWeight H hH h Λ σ = preModProdWeight H hH h Λ σ' :=
  Finset.prod_congr rfl fun _ he ↦ hw.eq_of_eqOn _ fun v hv ↦
    heq v (H.subset_union_vertexBoundary_of_mem_edgesTouchingFinset he hv)

/-- **Pre-modification consistency**: for `Λ₁ ⊆ Λ₂` and `σ, σ'` agreeing outside `Λ₁`,
`h_{Λ₁}(σ) h_{Λ₂}(σ') = h_{Λ₁}(σ') h_{Λ₂}(σ)`. -/
theorem preModProdWeight_consistency {H : Hypergraph V} (hH : H.IsLocallyFinite)
    {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0}
    (hw : IsPreModWeights H h m M) {Λ₁ Λ₂ : Finset V} (hΛ : Λ₁ ⊆ Λ₂)
    {σ σ' : V → S} (heq : ∀ k ∉ Λ₁, σ k = σ' k) :
    preModProdWeight H hH h Λ₁ σ * preModProdWeight H hH h Λ₂ σ' =
      preModProdWeight H hH h Λ₁ σ' * preModProdWeight H hH h Λ₂ σ := by
  classical
  have hsub := H.edgesTouchingFinset_mono hH hΛ
  have hsdiff :
      ∏ e ∈ H.edgesTouchingFinset hH Λ₂ \ H.edgesTouchingFinset hH Λ₁, h e σ =
        ∏ e ∈ H.edgesTouchingFinset hH Λ₂ \ H.edgesTouchingFinset hH Λ₁, h e σ' :=
    Finset.prod_congr rfl fun e he ↦ hw.eq_of_eqOn e fun k hk ↦
      heq k fun hk1 ↦ (Finset.mem_sdiff.mp he).2
        (H.mem_edgesTouchingFinset_iff_exists.mpr ⟨k, hk1, hk⟩)
  simp only [preModProdWeight_def]
  rw [← Finset.prod_sdiff hsub (f := fun e ↦ h e σ'),
    ← Finset.prod_sdiff hsub (f := fun e ↦ h e σ), hsdiff]
  ring

end PreModWeights


end ProbabilityTheory

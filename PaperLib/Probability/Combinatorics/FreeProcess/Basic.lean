module

public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Constructions.SimpleGraph
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.UniformOn

import Mathlib.Combinatorics.SimpleGraph.Finite
import TauCeti.Combinatorics.SimpleGraph.Measurable.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable.Realize

/-!
# The $(H, F)$-Free Graph Process and Host Graph Saturation

This module develops deterministic host-graph saturation and the discrete-time Markov $(H, F)$-free
random graph process on `SimpleGraph V`:

1. **Open edges and host saturation**: Given a host graph `H : SimpleGraph V`, forbidden graph
   `F : SimpleGraph W`, and graph `G : SimpleGraph V`, `H.openEdgeSet F G` is the set of host edges
   `e ∈ H.edgeSet \ G.edgeSet` whose addition `G ⊔ fromEdgeSet {e}` remains `F`-free. A graph `G`
   is `(H, F)`-saturated (`H.IsHostSaturated F G`) when `G ≤ H`, `F.Free G`, and
   `H.openEdgeSet F G = ∅`, specializing at `H = ⊤` to `SimpleGraph.IsSaturated`. On finite vertex
   types, every `F`-free subgraph of `H` extends to an `(H, F)`-saturated subgraph
   (`SimpleGraph.exists_isHostSaturated_ge`), yielding `H.hostExtremalNumber F`,
   `H.hostSaturationNumber F`, and `SimpleGraph.saturationNumber` matching
   `SimpleGraph.extremalNumber` at `H = ⊤`.
2. **Markov $(H, F)$-free process**: `H.freeProcessStepMeasure F G` transitions uniformly over
   `H.freeProcessNextGraphs F G` when `(H.openEdgeSet F G).Nonempty` and absorbs at
   `Measure.dirac G` otherwise. Iterating via `Measure.bind` yields the $k$-step law
   `H.freeProcessStepLawFrom F G₀ k` and absorbed terminal law `H.freeProcessLawFrom F G₀` (with
   `H.freeProcessStepLaw F k` and `H.freeProcessLaw F` started at `⊥`), satisfying backward
   Chapman–Kolmogorov decomposition, finite-time stabilization, the one-step harmonic
   characterization `SimpleGraph.freeProcessLawFrom_eq_bind_step` and
   `SimpleGraph.eq_freeProcessLawFrom_of_bind_step`, probability-`1` concentration on
   `(H, F)`-saturated extensions, boundary Dirac collapses, and functoriality under vertex
   equivalences and forbidden-graph isomorphisms.

## Main declarations

- `SimpleGraph.openEdgeSet`, `SimpleGraph.IsHostSaturated`, `SimpleGraph.IsSaturated`,
  `SimpleGraph.isHostSaturated_top_iff`, `SimpleGraph.exists_isHostSaturated_ge`,
  `SimpleGraph.nonempty_setOf_isHostSaturated_iff`, `SimpleGraph.hostExtremalNumber`,
  `SimpleGraph.hostSaturationNumber`, `SimpleGraph.saturationNumber`,
  `SimpleGraph.hostExtremalNumber_top_eq_extremalNumber`.
- `SimpleGraph.freeProcessNextGraphs`, `SimpleGraph.injOn_sup_fromEdgeSet_singleton_diff`,
  `SimpleGraph.ncard_freeProcessNextGraphs`, `SimpleGraph.freeProcessStepMeasure`,
  `SimpleGraph.freeProcessStepMeasure_singleton_sup`, `SimpleGraph.freeProcessStepLawFrom`,
  `SimpleGraph.freeProcessStepLawFrom_succ_eq_bind`, `SimpleGraph.freeProcessLawFrom`,
  `SimpleGraph.freeProcessStepLaw`, `SimpleGraph.freeProcessLaw`,
  `SimpleGraph.freeProcessStepLawFrom_eq_freeProcessLawFrom_of_le`,
  `SimpleGraph.freeProcessLawFrom_eq_bind_step`, `SimpleGraph.eq_freeProcessLawFrom_of_bind_step`,
  `SimpleGraph.freeProcessLaw_setOf_isHostSaturated`,
  `SimpleGraph.freeProcessLaw_real_setOf_isHostSaturated`,
  `SimpleGraph.isHostSaturated_of_freeProcessLaw_singleton_ne_zero`,
  `SimpleGraph.freeProcessLaw_of_not_free_bot`, `SimpleGraph.freeProcessLaw_of_free_host`,
  `SimpleGraph.freeProcessLaw_completeGraph_two`, `SimpleGraph.freeProcessLaw_congr_forbidden`,
  `SimpleGraph.freeProcessLaw_comap`, `SimpleGraph.freeProcessLaw_map`.

## References

* J. Robert Johnson, Trevor Pinto, *The $Q_2$-free process in the hypercube*, arXiv:1804.09029
  (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

open MeasureTheory Measure ProbabilityTheory
open scoped ENNReal Finset

/-! ### 1. Open edges, host saturation, and extremal / saturation numbers -/

section OpenEdges

variable {V W : Type*}

private lemma free_anti_of_le {F : SimpleGraph W} {G₁ G₂ : SimpleGraph V}
    (hle : G₁ ≤ G₂) (hFree : F.Free G₂) : F.Free G₁ :=
  fun hc ↦ hFree (hc.mono_right hle)

private lemma sup_fromEdgeSet_singleton_le {H G : SimpleGraph V} {e : Sym2 V}
    (hGH : G ≤ H) (he : e ∈ H.edgeSet) : G ⊔ fromEdgeSet {e} ≤ H := by
  refine sup_le hGH fun u v huv ↦ ?_
  rw [fromEdgeSet_adj, Set.mem_singleton_iff] at huv
  rw [← mem_edgeSet, huv.1]; exact he

/-- The set of open candidate edges of `H` relative to a forbidden graph `F` and current graph `G`:
host edges `e ∈ H.edgeSet \ G.edgeSet` whose addition `G ⊔ fromEdgeSet {e}` remains `F`-free. -/
def openEdgeSet (H : SimpleGraph V) (F : SimpleGraph W) (G : SimpleGraph V) : Set (Sym2 V) :=
  {e ∈ H.edgeSet \ G.edgeSet | F.Free (G ⊔ fromEdgeSet {e})}

/-- Definitional unfolding of `SimpleGraph.openEdgeSet`. -/
theorem openEdgeSet_def (H : SimpleGraph V) (F : SimpleGraph W) (G : SimpleGraph V) :
    H.openEdgeSet F G = {e ∈ H.edgeSet \ G.edgeSet | F.Free (G ⊔ fromEdgeSet {e})} := rfl

@[simp, grind =]
theorem mem_openEdgeSet {H : SimpleGraph V} {F : SimpleGraph W} {G : SimpleGraph V} {e : Sym2 V} :
    e ∈ H.openEdgeSet F G ↔ e ∈ H.edgeSet ∧ e ∉ G.edgeSet ∧ F.Free (G ⊔ fromEdgeSet {e}) := by
  simp only [openEdgeSet_def, Set.mem_sep_iff, Set.mem_sdiff, and_assoc]

/-- Every open edge lies in `H.edgeSet \ G.edgeSet`. -/
theorem openEdgeSet_subset_diff_edgeSet (H : SimpleGraph V) (F : SimpleGraph W)
    (G : SimpleGraph V) : H.openEdgeSet F G ⊆ H.edgeSet \ G.edgeSet := fun _ he ↦ he.1

/-- Every open edge is an edge of the host graph `H`. -/
theorem openEdgeSet_subset_edgeSet (H : SimpleGraph V) (F : SimpleGraph W) (G : SimpleGraph V) :
    H.openEdgeSet F G ⊆ H.edgeSet := fun _ he ↦ he.1.1

/-- `H.openEdgeSet F G` is disjoint from `G.edgeSet`. -/
theorem disjoint_openEdgeSet_edgeSet (H : SimpleGraph V) (F : SimpleGraph W) (G : SimpleGraph V) :
    Disjoint (H.openEdgeSet F G) G.edgeSet :=
  Set.disjoint_left.mpr fun _ he ↦ (mem_openEdgeSet.mp he).2.1

/-- No open edge of `H` is a diagonal pair in `Sym2 V`. -/
theorem not_isDiag_of_mem_openEdgeSet {H : SimpleGraph V} {F : SimpleGraph W} {G : SimpleGraph V}
    {e : Sym2 V} (he : e ∈ H.openEdgeSet F G) : ¬ e.IsDiag :=
  H.not_isDiag_of_mem_edgeSet (H.openEdgeSet_subset_edgeSet F G he)

/-- Monotone edge additions shrink the open-edge set: if `G₁ ≤ G₂`, every `(H, F)`-open edge over
`G₂` was already `(H, F)`-open over `G₁` and outside `G₂.edgeSet`. -/
theorem openEdgeSet_anti_of_le {H : SimpleGraph V} {F : SimpleGraph W} {G₁ G₂ : SimpleGraph V}
    (h : G₁ ≤ G₂) : H.openEdgeSet F G₂ ⊆ H.openEdgeSet F G₁ \ G₂.edgeSet := fun _ he ↦
  have ⟨heH, heG₂, hF⟩ := mem_openEdgeSet.mp he
  ⟨mem_openEdgeSet.mpr ⟨heH, fun he₁ ↦ heG₂ (edgeSet_mono h he₁),
    free_anti_of_le (sup_le_sup_right h _) hF⟩, heG₂⟩

/-- If `G` already contains a copy of `F`, then `H.openEdgeSet F G` is empty. -/
theorem openEdgeSet_eq_empty_of_not_free {H : SimpleGraph V} {F : SimpleGraph W}
    {G : SimpleGraph V} (h : ¬ F.Free G) : H.openEdgeSet F G = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ he ↦
    h (free_anti_of_le le_sup_left (mem_openEdgeSet.mp he).2.2)

/-- If `(H.openEdgeSet F G).Nonempty`, then `G` is `F`-free. -/
theorem free_of_openEdgeSet_nonempty {H : SimpleGraph V} {F : SimpleGraph W} {G : SimpleGraph V}
    (h : (H.openEdgeSet F G).Nonempty) : F.Free G :=
  let ⟨_, he⟩ := h; free_anti_of_le le_sup_left (mem_openEdgeSet.mp he).2.2

@[simp, grind =]
theorem openEdgeSet_self (H : SimpleGraph V) (F : SimpleGraph W) : H.openEdgeSet F H = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ he ↦ he.1.2 he.1.1

@[simp, grind =]
theorem openEdgeSet_bot_left (F : SimpleGraph W) (G : SimpleGraph V) :
    (⊥ : SimpleGraph V).openEdgeSet F G = ∅ := by ext; simp

/-- A graph `G` is `(H, F)`-saturated (`H.IsHostSaturated F G`) if `G ≤ H`, `F.Free G`, and
`H.openEdgeSet F G = ∅`. -/
def IsHostSaturated (H : SimpleGraph V) (F : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  G ≤ H ∧ F.Free G ∧ H.openEdgeSet F G = ∅

/-- Definitional unfolding of `SimpleGraph.IsHostSaturated`. -/
theorem isHostSaturated_def (H : SimpleGraph V) (F : SimpleGraph W) (G : SimpleGraph V) :
    H.IsHostSaturated F G = (G ≤ H ∧ F.Free G ∧ H.openEdgeSet F G = ∅) := rfl

@[simp, grind =]
theorem isHostSaturated_iff {H : SimpleGraph V} {F : SimpleGraph W} {G : SimpleGraph V} :
    H.IsHostSaturated F G ↔ G ≤ H ∧ F.Free G ∧ H.openEdgeSet F G = ∅ := Iff.rfl

/-- A graph `G` on `V` is `F`-saturated (`F.IsSaturated G`) if `G` is `F`-free and
`(⊤ : SimpleGraph V).openEdgeSet F G = ∅`. -/
def IsSaturated (F : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  F.Free G ∧ (⊤ : SimpleGraph V).openEdgeSet F G = ∅

/-- Definitional unfolding of `SimpleGraph.IsSaturated`. -/
theorem isSaturated_def (F : SimpleGraph W) (G : SimpleGraph V) :
    F.IsSaturated G = (F.Free G ∧ (⊤ : SimpleGraph V).openEdgeSet F G = ∅) := rfl

@[simp, grind =]
theorem isSaturated_iff {F : SimpleGraph W} {G : SimpleGraph V} :
    F.IsSaturated G ↔ F.Free G ∧ (⊤ : SimpleGraph V).openEdgeSet F G = ∅ := Iff.rfl

/-- Host saturation in `⊤ : SimpleGraph V` coincides with ordinary `F`-saturation. -/
@[simp high, grind =]
theorem isHostSaturated_top_iff {F : SimpleGraph W} {G : SimpleGraph V} :
    (⊤ : SimpleGraph V).IsHostSaturated F G ↔ F.IsSaturated G := by simp

/-- Adding a single non-diagonal pair `e` enlarges `G.edgeSet` to `insert e G.edgeSet`. -/
theorem edgeSet_sup_fromEdgeSet_singleton_of_not_isDiag (G : SimpleGraph V) {e : Sym2 V}
    (he : ¬ e.IsDiag) : (G ⊔ fromEdgeSet {e}).edgeSet = insert e G.edgeSet := by
  rw [edgeSet_sup, edgeSet_fromEdgeSet, (Set.disjoint_singleton_left.mpr he).sdiff_eq_left,
    Set.union_singleton]

/-- Adding a candidate edge `e ∈ H.edgeSet \ G.edgeSet` inserts `e` into `G.edgeSet`. -/
theorem edgeSet_sup_fromEdgeSet_of_mem_diff {H G : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ H.edgeSet \ G.edgeSet) : (G ⊔ fromEdgeSet {e}).edgeSet = insert e G.edgeSet :=
  edgeSet_sup_fromEdgeSet_singleton_of_not_isDiag G (H.not_isDiag_of_mem_edgeSet he.1)

/-- The host extremal number `ex(H, F)`: the supremum of `G.edgeSet.ncard` over `(H, F)`-saturated
graphs `G`, or `0` if none exist. -/
noncomputable def hostExtremalNumber (H : SimpleGraph V) (F : SimpleGraph W) : ℕ :=
  sSup ((fun G : SimpleGraph V ↦ G.edgeSet.ncard) '' {G | H.IsHostSaturated F G})

/-- Definitional unfolding of `SimpleGraph.hostExtremalNumber`. -/
theorem hostExtremalNumber_def (H : SimpleGraph V) (F : SimpleGraph W) :
    H.hostExtremalNumber F =
      sSup ((fun G : SimpleGraph V ↦ G.edgeSet.ncard) '' {G | H.IsHostSaturated F G}) := rfl

/-- The host saturation number `sat(H, F)`: the infimum of `G.edgeSet.ncard` over
`(H, F)`-saturated graphs `G`, or `0` if none exist. -/
noncomputable def hostSaturationNumber (H : SimpleGraph V) (F : SimpleGraph W) : ℕ :=
  sInf ((fun G : SimpleGraph V ↦ G.edgeSet.ncard) '' {G | H.IsHostSaturated F G})

/-- Definitional unfolding of `SimpleGraph.hostSaturationNumber`. -/
theorem hostSaturationNumber_def (H : SimpleGraph V) (F : SimpleGraph W) :
    H.hostSaturationNumber F =
      sInf ((fun G : SimpleGraph V ↦ G.edgeSet.ncard) '' {G | H.IsHostSaturated F G}) := rfl

/-- Every `(H, F)`-saturated graph `G` has at least `H.hostSaturationNumber F` edges. -/
theorem hostSaturationNumber_le_ncard_edgeSet {H : SimpleGraph V} {F : SimpleGraph W}
    {G : SimpleGraph V} (hG : H.IsHostSaturated F G) :
    H.hostSaturationNumber F ≤ G.edgeSet.ncard :=
  Nat.sInf_le ⟨G, hG, rfl⟩

end OpenEdges

/-- The classical saturation number `sat(n, F)` on `Fin n`. -/
noncomputable def saturationNumber (n : ℕ) {W : Type*} (F : SimpleGraph W) : ℕ :=
  (⊤ : SimpleGraph (Fin n)).hostSaturationNumber F

/-- Definitional unfolding of `SimpleGraph.saturationNumber`. -/
theorem saturationNumber_def (n : ℕ) {W : Type*} (F : SimpleGraph W) :
    saturationNumber n F = (⊤ : SimpleGraph (Fin n)).hostSaturationNumber F := rfl

section FiniteSaturation

variable {V W : Type*} [Finite V]

/-- On a finite vertex type `V`, adding `e ∈ H.edgeSet \ G.edgeSet` increases `G.edgeSet.ncard`
by `1`. -/
theorem ncard_edgeSet_sup_fromEdgeSet_of_mem_diff {H G : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ H.edgeSet \ G.edgeSet) :
    (G ⊔ fromEdgeSet {e}).edgeSet.ncard = G.edgeSet.ncard + 1 := by
  rw [edgeSet_sup_fromEdgeSet_of_mem_diff he,
    Set.ncard_insert_of_notMem he.2 (Set.toFinite G.edgeSet)]

/-- On a finite vertex type `V`, adding `e ∈ H.edgeSet \ G.edgeSet` decreases
`(H.edgeSet \ G.edgeSet).ncard` by `1`. -/
theorem ncard_diff_edgeSet_sup_fromEdgeSet_add_one {H G : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ H.edgeSet \ G.edgeSet) :
    (H.edgeSet \ (G ⊔ fromEdgeSet {e}).edgeSet).ncard + 1 = (H.edgeSet \ G.edgeSet).ncard := by
  rw [edgeSet_sup_fromEdgeSet_of_mem_diff he]
  have hins : insert e (H.edgeSet \ insert e G.edgeSet) = H.edgeSet \ G.edgeSet := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_sdiff]
    refine ⟨fun h ↦ h.elim (fun hxe ↦ hxe ▸ he) fun hx ↦ ⟨hx.1, fun hxG ↦ hx.2 (Or.inr hxG)⟩,
      fun hx ↦ ?_⟩
    rcases eq_or_ne x e with rfl | hxe
    · exact Or.inl rfl
    · exact Or.inr ⟨hx.1, fun h' ↦ h'.elim hxe hx.2⟩
  have hnotMem : e ∉ H.edgeSet \ insert e G.edgeSet := fun h ↦ h.2 (Set.mem_insert e G.edgeSet)
  rw [← hins, Set.ncard_insert_of_notMem hnotMem (Set.toFinite _)]

private lemma exists_isHostSaturated_ge_aux (H : SimpleGraph V) (F : SimpleGraph W) :
    ∀ (n : ℕ) {G : SimpleGraph V}, (H.edgeSet \ G.edgeSet).ncard = n → G ≤ H → F.Free G →
      ∃ G', G ≤ G' ∧ H.IsHostSaturated F G'
  | 0, G, hn, hGH, hFree =>
    ⟨G, le_rfl, hGH, hFree, Set.eq_empty_of_subset (H.openEdgeSet_subset_diff_edgeSet F G)
      ((Set.ncard_eq_zero (Set.toFinite _)).mp hn)⟩
  | n + 1, G, hn, hGH, hFree => by
    by_cases hne : (H.openEdgeSet F G).Nonempty
    · obtain ⟨e, he⟩ := hne
      have he_diff : e ∈ H.edgeSet \ G.edgeSet := H.openEdgeSet_subset_diff_edgeSet F G he
      have hcard : (H.edgeSet \ (G ⊔ fromEdgeSet {e}).edgeSet).ncard = n := by
        have := ncard_diff_edgeSet_sup_fromEdgeSet_add_one he_diff; omega
      obtain ⟨G', hle, hSat⟩ := exists_isHostSaturated_ge_aux H F n hcard
        (sup_fromEdgeSet_singleton_le hGH he_diff.1) (mem_openEdgeSet.mp he).2.2
      exact ⟨G', le_sup_left.trans hle, hSat⟩
    · exact ⟨G, le_rfl, hGH, hFree, Set.not_nonempty_iff_eq_empty.mp hne⟩

/-- Every `F`-free subgraph `G ≤ H` on a finite vertex type `V` extends to an `(H, F)`-saturated
graph `G'` with `G ≤ G'`. -/
theorem exists_isHostSaturated_ge {H : SimpleGraph V} {F : SimpleGraph W} {G : SimpleGraph V}
    (hGH : G ≤ H) (hFree : F.Free G) : ∃ G', G ≤ G' ∧ H.IsHostSaturated F G' :=
  exists_isHostSaturated_ge_aux H F (H.edgeSet \ G.edgeSet).ncard rfl hGH hFree

/-- On a finite vertex type `V`, `{G | H.IsHostSaturated F G}` is nonempty iff `⊥` is `F`-free. -/
theorem nonempty_setOf_isHostSaturated_iff (H : SimpleGraph V) (F : SimpleGraph W) :
    {G : SimpleGraph V | H.IsHostSaturated F G}.Nonempty ↔ F.Free (⊥ : SimpleGraph V) :=
  ⟨fun ⟨_, hG⟩ ↦ free_anti_of_le bot_le hG.2.1,
    fun hFree ↦ let ⟨G', _, hSat⟩ := exists_isHostSaturated_ge (H := H) bot_le hFree; ⟨G', hSat⟩⟩

private lemma bddAbove_image_ncard_isHostSaturated (H : SimpleGraph V) (F : SimpleGraph W) :
    BddAbove ((fun G : SimpleGraph V ↦ G.edgeSet.ncard) '' {G | H.IsHostSaturated F G}) :=
  ⟨H.edgeSet.ncard, fun _ ⟨_, hG, hEq⟩ ↦
    hEq ▸ Set.ncard_le_ncard (edgeSet_mono hG.1) (Set.toFinite H.edgeSet)⟩

/-- Every `(H, F)`-saturated graph `G` on a finite vertex type has at most `H.hostExtremalNumber F`
edges. -/
theorem ncard_edgeSet_le_hostExtremalNumber {H : SimpleGraph V} {F : SimpleGraph W}
    {G : SimpleGraph V} (hG : H.IsHostSaturated F G) :
    G.edgeSet.ncard ≤ H.hostExtremalNumber F :=
  le_csSup (bddAbove_image_ncard_isHostSaturated H F) ⟨G, hG, rfl⟩

/-- Every `F`-free subgraph `G ≤ H` on a finite vertex type has at most `H.hostExtremalNumber F`
edges. -/
theorem ncard_edgeSet_le_hostExtremalNumber_of_free {H : SimpleGraph V} {F : SimpleGraph W}
    {G : SimpleGraph V} (hGH : G ≤ H) (hFree : F.Free G) :
    G.edgeSet.ncard ≤ H.hostExtremalNumber F :=
  let ⟨G', hGG', hSat⟩ := exists_isHostSaturated_ge hGH hFree
  (Set.ncard_le_ncard (edgeSet_mono hGG') (Set.toFinite G'.edgeSet)).trans
    (ncard_edgeSet_le_hostExtremalNumber hSat)

/-- On a finite vertex type, `H.hostSaturationNumber F ≤ H.hostExtremalNumber F`. -/
theorem hostSaturationNumber_le_hostExtremalNumber (H : SimpleGraph V) (F : SimpleGraph W) :
    H.hostSaturationNumber F ≤ H.hostExtremalNumber F := by
  by_cases hFree : F.Free (⊥ : SimpleGraph V)
  · obtain ⟨G, hG⟩ := (nonempty_setOf_isHostSaturated_iff H F).mpr hFree
    exact (hostSaturationNumber_le_ncard_edgeSet hG).trans (ncard_edgeSet_le_hostExtremalNumber hG)
  · have hempty : {G : SimpleGraph V | H.IsHostSaturated F G} = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp (mt (nonempty_setOf_isHostSaturated_iff H F).mp hFree)
    rw [hostSaturationNumber_def, hostExtremalNumber_def, hempty]; simp

/-- On a finite vertex type, `H.hostExtremalNumber F ≤ H.edgeSet.ncard`. -/
theorem hostExtremalNumber_le_ncard_edgeSet (H : SimpleGraph V) (F : SimpleGraph W) :
    H.hostExtremalNumber F ≤ H.edgeSet.ncard :=
  csSup_le' fun _ ⟨_, hG, hEq⟩ ↦
    hEq ▸ Set.ncard_le_ncard (edgeSet_mono hG.1) (Set.toFinite H.edgeSet)

end FiniteSaturation

/-- When `⊥ : SimpleGraph V` is `F`-free, `(⊤ : SimpleGraph V).hostExtremalNumber F` coincides
with `extremalNumber (Fintype.card V) F`. -/
theorem hostExtremalNumber_top_eq_extremalNumber {V W : Type*} [Fintype V] {F : SimpleGraph W}
    (hFree : F.Free (⊥ : SimpleGraph V)) :
    (⊤ : SimpleGraph V).hostExtremalNumber F = extremalNumber (Fintype.card V) F := by
  classical
  have hne := ((nonempty_setOf_isHostSaturated_iff (⊤ : SimpleGraph V) F).mpr hFree).image
    (fun G : SimpleGraph V ↦ G.edgeSet.ncard)
  refine le_antisymm (csSup_le hne ?_) ?_
  · rintro _ ⟨G, hG, rfl⟩; dsimp only
    rw [← coe_edgeFinset G, Set.ncard_coe_finset]
    exact card_edgeFinset_le_extremalNumber (isHostSaturated_top_iff.mp hG).1
  · rw [extremalNumber_le_iff]
    intro G _ hFG
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
    exact ncard_edgeSet_le_hostExtremalNumber_of_free le_top hFG

/-! ### 2. Step-by-step Markov $(H, F)$-free process -/

section MarkovDefs

variable {V W : Type*}

/-- The set of one-step successor graphs reachable from `G` by adding a single open edge from
`H.openEdgeSet F G`. -/
def freeProcessNextGraphs (H : SimpleGraph V) (F : SimpleGraph W) (G : SimpleGraph V) :
    Set (SimpleGraph V) :=
  (fun e ↦ G ⊔ fromEdgeSet {e}) '' H.openEdgeSet F G

/-- Definitional unfolding of `SimpleGraph.freeProcessNextGraphs`. -/
theorem freeProcessNextGraphs_def (H : SimpleGraph V) (F : SimpleGraph W) (G : SimpleGraph V) :
    H.freeProcessNextGraphs F G = (fun e ↦ G ⊔ fromEdgeSet {e}) '' H.openEdgeSet F G := rfl

@[simp, grind =]
theorem mem_freeProcessNextGraphs {H : SimpleGraph V} {F : SimpleGraph W} {G G' : SimpleGraph V} :
    G' ∈ H.freeProcessNextGraphs F G ↔
      ∃ e ∈ H.openEdgeSet F G, G ⊔ fromEdgeSet {e} = G' := Iff.rfl

/-- Distinct candidate host edges `e ∈ H.edgeSet \ G.edgeSet` yield distinct supergraphs
`G ⊔ fromEdgeSet {e}`. -/
theorem injOn_sup_fromEdgeSet_singleton_diff (H G : SimpleGraph V) :
    Set.InjOn (fun e ↦ G ⊔ fromEdgeSet {e}) (H.edgeSet \ G.edgeSet) := by
  intro e₁ he₁ e₂ he₂ hEq
  have hedge := congrArg edgeSet hEq
  rw [edgeSet_sup_fromEdgeSet_of_mem_diff he₁, edgeSet_sup_fromEdgeSet_of_mem_diff he₂] at hedge
  exact (Set.mem_insert_iff.mp (hedge ▸ Set.mem_insert e₁ G.edgeSet)).resolve_right he₁.2

/-- Distinct open edges `e ∈ H.openEdgeSet F G` yield distinct one-step successor graphs
`G ⊔ fromEdgeSet {e}`. -/
theorem injOn_sup_fromEdgeSet_openEdgeSet (H : SimpleGraph V) (F : SimpleGraph W)
    (G : SimpleGraph V) : Set.InjOn (fun e ↦ G ⊔ fromEdgeSet {e}) (H.openEdgeSet F G) :=
  (injOn_sup_fromEdgeSet_singleton_diff H G).mono (H.openEdgeSet_subset_diff_edgeSet F G)

/-- The number of one-step successor graphs equals the number of open edges. -/
@[simp, grind =]
theorem ncard_freeProcessNextGraphs (H : SimpleGraph V) (F : SimpleGraph W) (G : SimpleGraph V) :
    (H.freeProcessNextGraphs F G).ncard = (H.openEdgeSet F G).ncard :=
  (injOn_sup_fromEdgeSet_openEdgeSet H F G).ncard_image

/-- One-step Markov transition kernel of the $(H, F)$-free process: uniform over
`H.freeProcessNextGraphs F G` while `(H.openEdgeSet F G).Nonempty`, and absorbing at
`Measure.dirac G` once `H.openEdgeSet F G = ∅`. -/
noncomputable def freeProcessStepMeasure (H : SimpleGraph V) (F : SimpleGraph W)
    (G : SimpleGraph V) : Measure (SimpleGraph V) :=
  by classical exact if (H.openEdgeSet F G).Nonempty then
    ProbabilityTheory.uniformOn (H.freeProcessNextGraphs F G) else Measure.dirac G

/-- Definitional unfolding of `SimpleGraph.freeProcessStepMeasure`. -/
theorem freeProcessStepMeasure_def (H : SimpleGraph V) (F : SimpleGraph W) (G : SimpleGraph V) :
    H.freeProcessStepMeasure F G =
      @ite _ (H.openEdgeSet F G).Nonempty (Classical.propDecidable _)
        (ProbabilityTheory.uniformOn (H.freeProcessNextGraphs F G)) (Measure.dirac G) := rfl

/-- When `H.openEdgeSet F G` is nonempty, `H.freeProcessStepMeasure F G` is the uniform measure on
`H.freeProcessNextGraphs F G`. -/
theorem freeProcessStepMeasure_of_nonempty {H : SimpleGraph V} {F : SimpleGraph W}
    {G : SimpleGraph V} (h : (H.openEdgeSet F G).Nonempty) :
    H.freeProcessStepMeasure F G = ProbabilityTheory.uniformOn (H.freeProcessNextGraphs F G) := by
  rw [freeProcessStepMeasure_def]; split_ifs; rfl

/-- When `H.openEdgeSet F G = ∅`, `H.freeProcessStepMeasure F G` absorbs at `Measure.dirac G`. -/
theorem freeProcessStepMeasure_of_eq_empty {H : SimpleGraph V} {F : SimpleGraph W}
    {G : SimpleGraph V} (h : H.openEdgeSet F G = ∅) :
    H.freeProcessStepMeasure F G = Measure.dirac G := by
  rw [freeProcessStepMeasure_def]; split_ifs with hne
  · simp [h] at hne
  · rfl

/-- Iterated $k$-step distribution of the $(H, F)$-free process starting from `G₀`. -/
noncomputable def freeProcessStepLawFrom (H : SimpleGraph V) (F : SimpleGraph W)
    (G₀ : SimpleGraph V) : ℕ → Measure (SimpleGraph V)
  | 0 => Measure.dirac G₀
  | k + 1 => (freeProcessStepLawFrom H F G₀ k).bind (H.freeProcessStepMeasure F)

@[simp, grind =]
theorem freeProcessStepLawFrom_zero (H : SimpleGraph V) (F : SimpleGraph W) (G₀ : SimpleGraph V) :
    H.freeProcessStepLawFrom F G₀ 0 = Measure.dirac G₀ := rfl

@[simp, grind =]
theorem freeProcessStepLawFrom_succ (H : SimpleGraph V) (F : SimpleGraph W) (G₀ : SimpleGraph V)
    (k : ℕ) :
    H.freeProcessStepLawFrom F G₀ (k + 1) =
      (H.freeProcessStepLawFrom F G₀ k).bind (H.freeProcessStepMeasure F) := rfl

/-- Absorbed terminal distribution of the $(H, F)$-free process started at `G₀`, obtained after
`(H.edgeSet \ G₀.edgeSet).ncard` steps. -/
noncomputable def freeProcessLawFrom (H : SimpleGraph V) (F : SimpleGraph W)
    (G₀ : SimpleGraph V) : Measure (SimpleGraph V) :=
  H.freeProcessStepLawFrom F G₀ (H.edgeSet \ G₀.edgeSet).ncard

/-- Definitional unfolding of `SimpleGraph.freeProcessLawFrom`. -/
theorem freeProcessLawFrom_def (H : SimpleGraph V) (F : SimpleGraph W) (G₀ : SimpleGraph V) :
    H.freeProcessLawFrom F G₀ =
      H.freeProcessStepLawFrom F G₀ (H.edgeSet \ G₀.edgeSet).ncard := rfl

/-- Iterated $k$-step distribution of the $(H, F)$-free process started at `⊥`. -/
noncomputable def freeProcessStepLaw (H : SimpleGraph V) (F : SimpleGraph W) (k : ℕ) :
    Measure (SimpleGraph V) :=
  H.freeProcessStepLawFrom F ⊥ k

/-- Definitional unfolding of `SimpleGraph.freeProcessStepLaw`. -/
theorem freeProcessStepLaw_def (H : SimpleGraph V) (F : SimpleGraph W) (k : ℕ) :
    H.freeProcessStepLaw F k = H.freeProcessStepLawFrom F ⊥ k := rfl

@[simp, grind =]
theorem freeProcessStepLaw_zero (H : SimpleGraph V) (F : SimpleGraph W) :
    H.freeProcessStepLaw F 0 = Measure.dirac ⊥ := rfl

@[simp, grind =]
theorem freeProcessStepLaw_succ (H : SimpleGraph V) (F : SimpleGraph W) (k : ℕ) :
    H.freeProcessStepLaw F (k + 1) =
      (H.freeProcessStepLaw F k).bind (H.freeProcessStepMeasure F) := rfl

/-- Terminal distribution of the $(H, F)$-free process started from `⊥ : SimpleGraph V`. -/
noncomputable def freeProcessLaw (H : SimpleGraph V) (F : SimpleGraph W) :
    Measure (SimpleGraph V) :=
  H.freeProcessLawFrom F ⊥

/-- Definitional unfolding of `SimpleGraph.freeProcessLaw`. -/
theorem freeProcessLaw_def (H : SimpleGraph V) (F : SimpleGraph W) :
    H.freeProcessLaw F = H.freeProcessLawFrom F ⊥ := rfl

/-- The terminal law `H.freeProcessLaw F` equals the `H.edgeSet.ncard`-step law from `⊥`. -/
theorem freeProcessLaw_eq_stepLaw_ncard (H : SimpleGraph V) (F : SimpleGraph W) :
    H.freeProcessLaw F = H.freeProcessStepLaw F H.edgeSet.ncard := by
  rw [freeProcessLaw_def, freeProcessLawFrom_def, freeProcessStepLaw_def, edgeSet_bot,
    Set.sdiff_empty]

end MarkovDefs

section FiniteMarkovProcess

variable {V W : Type*} [Finite V]

/-- Every one-step transition measure `H.freeProcessStepMeasure F G` on a finite vertex type is a
probability measure. -/
instance instIsProbabilityMeasureFreeProcessStepMeasure (H : SimpleGraph V) (F : SimpleGraph W)
    (G : SimpleGraph V) : IsProbabilityMeasure (H.freeProcessStepMeasure F G) := by
  by_cases h : (H.openEdgeSet F G).Nonempty
  · rw [freeProcessStepMeasure_of_nonempty h]
    exact ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite _) (h.image _)
  · rw [freeProcessStepMeasure_of_eq_empty (Set.not_nonempty_iff_eq_empty.mp h)]
    infer_instance

/-- Each open edge `e ∈ H.openEdgeSet F G` is selected with transition probability
`((H.openEdgeSet F G).ncard : ℝ≥0∞)⁻¹`. -/
theorem freeProcessStepMeasure_singleton_sup {H : SimpleGraph V} {F : SimpleGraph W}
    {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ H.openEdgeSet F G) :
    H.freeProcessStepMeasure F G {G ⊔ fromEdgeSet {e}} =
      ((H.openEdgeSet F G).ncard : ℝ≥0∞)⁻¹ := by
  classical
  rw [freeProcessStepMeasure_of_nonempty ⟨e, he⟩]
  let S : Set (SimpleGraph V) := H.freeProcessNextGraphs F G
  let T : Set (SimpleGraph V) := {G ⊔ fromEdgeSet {e}}
  have hfinS : S.Finite := Set.toFinite S
  have hfinT : T.Finite := Set.finite_singleton _
  have hinter : #(hfinS.toFinset ∩ hfinT.toFinset) = 1 := by
    have hST : S ∩ T = T := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr ⟨e, he, rfl⟩)
    have h1 : #(hfinS.toFinset ∩ hfinT.toFinset) = (S ∩ T).ncard := by
      rw [← Set.Finite.toFinset_inter hfinS hfinT, Set.ncard_eq_toFinset_card]
    rw [h1, hST, Set.ncard_singleton]
  have hcard : #hfinS.toFinset = (H.openEdgeSet F G).ncard := by
    rw [← Set.ncard_eq_toFinset_card S hfinS, ncard_freeProcessNextGraphs]
  change ProbabilityTheory.uniformOn S T = _
  conv_lhs => rw [← hfinS.coe_toFinset, ← hfinT.coe_toFinset]
  rw [ProbabilityTheory.uniformOn_apply_finset, hinter, hcard, Nat.cast_one, one_div]

/-- When `(H.openEdgeSet F G).Nonempty`, any graph `G' ∉ H.freeProcessNextGraphs F G` has zero
one-step transition probability. -/
theorem freeProcessStepMeasure_singleton_of_notMem {H : SimpleGraph V} {F : SimpleGraph W}
    {G G' : SimpleGraph V} (hne : (H.openEdgeSet F G).Nonempty)
    (hG' : G' ∉ H.freeProcessNextGraphs F G) : H.freeProcessStepMeasure F G {G'} = 0 := by
  rw [freeProcessStepMeasure_of_nonempty hne,
    ProbabilityTheory.uniformOn_eq_zero_iff (Set.toFinite _)]
  exact Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton_right.mpr hG')

/-- After one step from `G₀`, `freeProcessStepLawFrom` equals `H.freeProcessStepMeasure F G₀`. -/
theorem freeProcessStepLawFrom_one (H : SimpleGraph V) (F : SimpleGraph W) (G₀ : SimpleGraph V) :
    H.freeProcessStepLawFrom F G₀ 1 = H.freeProcessStepMeasure F G₀ := by
  rw [freeProcessStepLawFrom_succ, freeProcessStepLawFrom_zero,
    Measure.dirac_bind (measurable_of_countable _)]

/-- Every $k$-step law `H.freeProcessStepLawFrom F G₀ k` on a finite vertex type is a probability
measure. -/
instance instIsProbabilityMeasureFreeProcessStepLawFrom (H : SimpleGraph V) (F : SimpleGraph W)
    (G₀ : SimpleGraph V) (k : ℕ) : IsProbabilityMeasure (H.freeProcessStepLawFrom F G₀ k) := by
  induction k with
  | zero => rw [freeProcessStepLawFrom_zero]; infer_instance
  | succ k ih =>
    refine ⟨?_⟩
    rw [freeProcessStepLawFrom_succ,
      Measure.bind_apply .univ (measurable_of_countable _).aemeasurable]; simp

/-- Backward Chapman–Kolmogorov decomposition of `H.freeProcessStepLawFrom F G₀ (k + 1)` by
conditioning on the first transition from `G₀`. -/
theorem freeProcessStepLawFrom_succ_eq_bind (H : SimpleGraph V) (F : SimpleGraph W)
    (G₀ : SimpleGraph V) (k : ℕ) :
    H.freeProcessStepLawFrom F G₀ (k + 1) =
      (H.freeProcessStepMeasure F G₀).bind (fun G₁ ↦ H.freeProcessStepLawFrom F G₁ k) := by
  induction k with
  | zero => rw [freeProcessStepLawFrom_one]; simp only [freeProcessStepLawFrom_zero, bind_dirac]
  | succ k ih =>
    rw [freeProcessStepLawFrom_succ, ih,
      Measure.bind_bind (measurable_of_countable _).aemeasurable
        (measurable_of_countable _).aemeasurable]; rfl

/-- The absorbed terminal law `H.freeProcessLawFrom F G₀` on a finite vertex type is a probability
measure. -/
instance instIsProbabilityMeasureFreeProcessLawFrom (H : SimpleGraph V) (F : SimpleGraph W)
    (G₀ : SimpleGraph V) : IsProbabilityMeasure (H.freeProcessLawFrom F G₀) := by
  rw [freeProcessLawFrom_def]; infer_instance

/-- Every $k$-step law `H.freeProcessStepLaw F k` on a finite vertex type is a probability
measure. -/
instance instIsProbabilityMeasureFreeProcessStepLaw (H : SimpleGraph V) (F : SimpleGraph W)
    (k : ℕ) : IsProbabilityMeasure (H.freeProcessStepLaw F k) := by
  rw [freeProcessStepLaw_def]; infer_instance

/-- The terminal law `H.freeProcessLaw F` on a finite vertex type is a probability measure. -/
instance instIsProbabilityMeasureFreeProcessLaw (H : SimpleGraph V) (F : SimpleGraph W) :
    IsProbabilityMeasure (H.freeProcessLaw F) := by
  rw [freeProcessLaw_def]; infer_instance

end FiniteMarkovProcess

/-! ### 3. Stabilization, one-step harmonic equation, saturation support, and boundary cases -/

section StabilizationAndSupport

private lemma uniformOn_bind_congr {Ω β : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [MeasurableSpace β] {S : Set Ω} {f₁ f₂ : Ω → Measure β}
    (h : ∀ x ∈ S, f₁ x = f₂ x) :
    (ProbabilityTheory.uniformOn S).bind f₁ = (ProbabilityTheory.uniformOn S).bind f₂ := by
  refine Measure.bind_congr_right ?_
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (t := Sᶜ) (fun x hx hxS ↦ hx (h x hxS)) ?_
  rw [ProbabilityTheory.uniformOn_eq_zero_iff (Set.toFinite S)]; exact Set.inter_compl_self S

private lemma eq_dirac_of_measure_singleton_eq_one {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {x : Ω}
    (hx : μ {x} = 1) : μ = Measure.dirac x := by
  have hcompl : μ {x}ᶜ = 0 := by
    rw [measure_compl (measurableSet_singleton x) (measure_ne_top μ {x}), measure_univ, hx,
      tsub_self]
  ext A hA; rw [Measure.dirac_apply' x hA]
  by_cases hmem : x ∈ A
  · rw [Set.indicator_of_mem hmem, Pi.one_apply]
    exact le_antisymm prob_le_one (hx ▸ measure_mono (Set.singleton_subset_iff.mpr hmem))
  · rw [Set.indicator_of_notMem hmem]
    exact measure_mono_null (t := {x}ᶜ)
      (fun y hy (hyx : y ∈ ({x} : Set Ω)) ↦ hmem (hyx ▸ hy)) hcompl

/-- When the host graph `H` is itself `F`-free, `H` is the unique `(H, F)`-saturated graph. -/
theorem isHostSaturated_iff_eq_of_free_host {V W : Type*} {H : SimpleGraph V} {F : SimpleGraph W}
    {G : SimpleGraph V} (hFreeH : F.Free H) : H.IsHostSaturated F G ↔ G = H := by
  refine ⟨fun hSat ↦ le_antisymm hSat.1 fun u v huv ↦ ?_, fun hEq ↦ ?_⟩
  · by_contra hnotG
    have heH : s(u, v) ∈ H.edgeSet := by rwa [mem_edgeSet]
    have he_open : s(u, v) ∈ H.openEdgeSet F G := by
      rw [mem_openEdgeSet, mem_edgeSet]
      exact ⟨heH, hnotG, free_anti_of_le (sup_fromEdgeSet_singleton_le hSat.1 heH) hFreeH⟩
    rw [hSat.2.2] at he_open; exact he_open
  · subst hEq; exact ⟨le_rfl, hFreeH, openEdgeSet_self G F⟩

/-- For `F = ⊤ : SimpleGraph (Fin 2)` ($K_2$), no host edge is open over `⊥`. -/
@[simp]
theorem openEdgeSet_completeGraph_two_bot {V : Type*} (H : SimpleGraph V) :
    H.openEdgeSet (⊤ : SimpleGraph (Fin 2)) ⊥ = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_
  rw [mem_openEdgeSet, bot_sup_eq] at he
  induction e using Sym2.ind with | _ u v =>
  have huv : H.Adj u v := by rw [← mem_edgeSet]; exact he.1
  have hadj : (fromEdgeSet ({s(u, v)} : Set (Sym2 V))).Adj u v := by
    rw [fromEdgeSet_adj]; exact ⟨Set.mem_singleton _, huv.ne⟩
  let hfhom : (⊤ : SimpleGraph (Fin 2)) →g fromEdgeSet ({s(u, v)} : Set (Sym2 V)) :=
    { toFun := ![u, v]
      map_rel' := fun {i j} hij ↦ by
        fin_cases i <;> fin_cases j
        exacts [(hij rfl).elim, hadj, hadj.symm, (hij rfl).elim] }
  have hfinj : Function.Injective hfhom := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    exacts [rfl, (huv.ne hij).elim, (huv.ne hij.symm).elim, rfl]
  exact he.2.2 ⟨hfhom.toCopy hfinj⟩

variable {V W : Type*} [Finite V]

/-- Once `H.openEdgeSet F G₀ = ∅`, all $k$-step laws from `G₀` equal `Measure.dirac G₀`. -/
theorem freeProcessStepLawFrom_of_openEdgeSet_eq_empty {H : SimpleGraph V} {F : SimpleGraph W}
    {G₀ : SimpleGraph V} (h : H.openEdgeSet F G₀ = ∅) (k : ℕ) :
    H.freeProcessStepLawFrom F G₀ k = Measure.dirac G₀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [freeProcessStepLawFrom_succ, ih, Measure.dirac_bind (measurable_of_countable _),
      freeProcessStepMeasure_of_eq_empty h]

/-- Once `H.openEdgeSet F G₀ = ∅`, `H.freeProcessLawFrom F G₀` equals `Measure.dirac G₀`. -/
theorem freeProcessLawFrom_of_openEdgeSet_eq_empty {H : SimpleGraph V} {F : SimpleGraph W}
    {G₀ : SimpleGraph V} (h : H.openEdgeSet F G₀ = ∅) :
    H.freeProcessLawFrom F G₀ = Measure.dirac G₀ :=
  freeProcessStepLawFrom_of_openEdgeSet_eq_empty h _

private lemma freeProcessStepLawFrom_stabilize_aux (H : SimpleGraph V) (F : SimpleGraph W) :
    ∀ (n : ℕ) {G₀ : SimpleGraph V} {k : ℕ},
      (H.edgeSet \ G₀.edgeSet).ncard = n → n ≤ k →
      H.freeProcessStepLawFrom F G₀ k = H.freeProcessLawFrom F G₀
  | 0, G₀, k, hn, _ => by
    have hopen : H.openEdgeSet F G₀ = ∅ := Set.eq_empty_of_subset
      (H.openEdgeSet_subset_diff_edgeSet F G₀) ((Set.ncard_eq_zero (Set.toFinite _)).mp hn)
    rw [freeProcessStepLawFrom_of_openEdgeSet_eq_empty hopen,
      freeProcessLawFrom_of_openEdgeSet_eq_empty hopen]
  | n + 1, G₀, k, hn, hnk => by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    by_cases hne : (H.openEdgeSet F G₀).Nonempty
    · rw [freeProcessLawFrom_def, hn, freeProcessStepLawFrom_succ_eq_bind,
        freeProcessStepLawFrom_succ_eq_bind, freeProcessStepMeasure_of_nonempty hne]
      refine uniformOn_bind_congr fun G₁ hG₁ ↦ ?_
      obtain ⟨e, he, rfl⟩ := mem_freeProcessNextGraphs.mp hG₁
      have hcard : (H.edgeSet \ (G₀ ⊔ fromEdgeSet {e}).edgeSet).ncard = n := by
        have := ncard_diff_edgeSet_sup_fromEdgeSet_add_one
          (H.openEdgeSet_subset_diff_edgeSet F G₀ he); omega
      rw [freeProcessStepLawFrom_stabilize_aux H F n hcard (by omega), freeProcessLawFrom_def,
        hcard]
    · have hopen := Set.not_nonempty_iff_eq_empty.mp hne
      rw [freeProcessStepLawFrom_of_openEdgeSet_eq_empty hopen,
        freeProcessLawFrom_of_openEdgeSet_eq_empty hopen]

/-- Stabilization of the $(H, F)$-free process: for every initial graph `G₀ : SimpleGraph V` and
every `k ≥ (H.edgeSet \ G₀.edgeSet).ncard`, `H.freeProcessStepLawFrom F G₀ k` coincides with
`H.freeProcessLawFrom F G₀`. -/
theorem freeProcessStepLawFrom_eq_freeProcessLawFrom_of_le (H : SimpleGraph V) (F : SimpleGraph W)
    (G₀ : SimpleGraph V) {k : ℕ} (hk : (H.edgeSet \ G₀.edgeSet).ncard ≤ k) :
    H.freeProcessStepLawFrom F G₀ k = H.freeProcessLawFrom F G₀ :=
  freeProcessStepLawFrom_stabilize_aux H F (H.edgeSet \ G₀.edgeSet).ncard rfl hk

/-- One-step harmonic equation for `freeProcessLawFrom`: the absorbed terminal law from `G₀` equals
one transition step `H.freeProcessStepMeasure F G₀` followed by `H.freeProcessLawFrom F`. -/
theorem freeProcessLawFrom_eq_bind_step (H : SimpleGraph V) (F : SimpleGraph W)
    (G₀ : SimpleGraph V) :
    H.freeProcessLawFrom F G₀ =
      (H.freeProcessStepMeasure F G₀).bind (H.freeProcessLawFrom F) := by
  let N := (H.edgeSet \ G₀.edgeSet).ncard
  rw [← freeProcessStepLawFrom_eq_freeProcessLawFrom_of_le H F G₀ (Nat.le_succ N),
    freeProcessStepLawFrom_succ_eq_bind]
  by_cases hne : (H.openEdgeSet F G₀).Nonempty
  · rw [freeProcessStepMeasure_of_nonempty hne]
    refine uniformOn_bind_congr fun G₁ hG₁ ↦ ?_
    obtain ⟨e, he, rfl⟩ := mem_freeProcessNextGraphs.mp hG₁
    have hle : (H.edgeSet \ (G₀ ⊔ fromEdgeSet {e}).edgeSet).ncard ≤ N := by
      have := ncard_diff_edgeSet_sup_fromEdgeSet_add_one
        (H.openEdgeSet_subset_diff_edgeSet F G₀ he); omega
    exact freeProcessStepLawFrom_eq_freeProcessLawFrom_of_le H F _ hle
  · rw [freeProcessStepMeasure_of_eq_empty (Set.not_nonempty_iff_eq_empty.mp hne),
      Measure.dirac_bind (measurable_of_countable _),
      Measure.dirac_bind (measurable_of_countable _)]; rfl

private lemma eq_freeProcessLawFrom_of_bind_step_aux (H : SimpleGraph V) (F : SimpleGraph W)
    {ν : SimpleGraph V → Measure (SimpleGraph V)} :
    ∀ (n : ℕ) {G₀ : SimpleGraph V}, (H.edgeSet \ G₀.edgeSet).ncard = n → G₀ ≤ H →
      (∀ G, G₀ ≤ G → G ≤ H → H.openEdgeSet F G = ∅ → ν G = Measure.dirac G) →
      (∀ G, G₀ ≤ G → G ≤ H → (H.openEdgeSet F G).Nonempty →
        ν G = (H.freeProcessStepMeasure F G).bind ν) →
      ν G₀ = H.freeProcessLawFrom F G₀
  | 0, G₀, hn, hGH, h_empty, _ => by
    have hopen : H.openEdgeSet F G₀ = ∅ := Set.eq_empty_of_subset
      (H.openEdgeSet_subset_diff_edgeSet F G₀) ((Set.ncard_eq_zero (Set.toFinite _)).mp hn)
    rw [h_empty G₀ le_rfl hGH hopen, freeProcessLawFrom_of_openEdgeSet_eq_empty hopen]
  | n + 1, G₀, hn, hGH, h_empty, h_step => by
    by_cases hne : (H.openEdgeSet F G₀).Nonempty
    · rw [h_step G₀ le_rfl hGH hne, freeProcessLawFrom_eq_bind_step,
        freeProcessStepMeasure_of_nonempty hne]
      refine uniformOn_bind_congr fun G₁ hG₁ ↦ ?_
      obtain ⟨e, he, rfl⟩ := mem_freeProcessNextGraphs.mp hG₁
      have he_diff := H.openEdgeSet_subset_diff_edgeSet F G₀ he
      have hcard : (H.edgeSet \ (G₀ ⊔ fromEdgeSet {e}).edgeSet).ncard = n := by
        have := ncard_diff_edgeSet_sup_fromEdgeSet_add_one he_diff; omega
      exact eq_freeProcessLawFrom_of_bind_step_aux H F n hcard
        (sup_fromEdgeSet_singleton_le hGH he_diff.1)
        (fun G h₁ ↦ h_empty G (le_sup_left.trans h₁))
        (fun G h₁ ↦ h_step G (le_sup_left.trans h₁))
    · have hopen := Set.not_nonempty_iff_eq_empty.mp hne
      rw [h_empty G₀ le_rfl hGH hopen, freeProcessLawFrom_of_openEdgeSet_eq_empty hopen]

/-- Uniqueness of the harmonic extension for `freeProcessLawFrom`: any kernel `ν` on subgraphs of
`H` containing `G₀` that absorbs at `Measure.dirac G` when `H.openEdgeSet F G = ∅` and satisfies
`ν G = (H.freeProcessStepMeasure F G).bind ν` when `(H.openEdgeSet F G).Nonempty` agrees at `G₀`
with `H.freeProcessLawFrom F G₀`. -/
theorem eq_freeProcessLawFrom_of_bind_step {H : SimpleGraph V} {F : SimpleGraph W}
    {G₀ : SimpleGraph V} {ν : SimpleGraph V → Measure (SimpleGraph V)} (hGH : G₀ ≤ H)
    (h_empty : ∀ G, G₀ ≤ G → G ≤ H → H.openEdgeSet F G = ∅ → ν G = Measure.dirac G)
    (h_step : ∀ G, G₀ ≤ G → G ≤ H → (H.openEdgeSet F G).Nonempty →
      ν G = (H.freeProcessStepMeasure F G).bind ν) :
    ν G₀ = H.freeProcessLawFrom F G₀ :=
  eq_freeProcessLawFrom_of_bind_step_aux H F _ rfl hGH h_empty h_step

private lemma freeProcessLawFrom_setOf_le_and_isHostSaturated_aux (H : SimpleGraph V)
    (F : SimpleGraph W) :
    ∀ (n : ℕ) {G₀ : SimpleGraph V},
      (H.edgeSet \ G₀.edgeSet).ncard = n → G₀ ≤ H → F.Free G₀ →
      H.freeProcessLawFrom F G₀ {G | G₀ ≤ G ∧ H.IsHostSaturated F G} = 1
  | 0, G₀, hn, hGH, hFree => by
    have hopen : H.openEdgeSet F G₀ = ∅ := Set.eq_empty_of_subset
      (H.openEdgeSet_subset_diff_edgeSet F G₀) ((Set.ncard_eq_zero (Set.toFinite _)).mp hn)
    rw [freeProcessLawFrom_of_openEdgeSet_eq_empty hopen]
    exact Measure.dirac_apply_of_mem ⟨le_rfl, hGH, hFree, hopen⟩
  | n + 1, G₀, hn, hGH, hFree => by
    by_cases hne : (H.openEdgeSet F G₀).Nonempty
    · let A : Set (SimpleGraph V) := {G | G₀ ≤ G ∧ H.IsHostSaturated F G}
      rw [freeProcessLawFrom_eq_bind_step,
        Measure.bind_apply (Set.toFinite A).measurableSet (measurable_of_countable _).aemeasurable,
        freeProcessStepMeasure_of_nonempty hne]
      have hae : (fun G₁ ↦ H.freeProcessLawFrom F G₁ A) =ᵐ[
          ProbabilityTheory.uniformOn (H.freeProcessNextGraphs F G₀)] (fun _ ↦ (1 : ℝ≥0∞)) := by
        rw [Filter.EventuallyEq, ae_iff]
        refine measure_mono_null (t := (H.freeProcessNextGraphs F G₀)ᶜ)
          (fun G₁ hG₁ hmem ↦ hG₁ ?_) ?_
        · obtain ⟨e, he, rfl⟩ := mem_freeProcessNextGraphs.mp hmem
          have he_diff := H.openEdgeSet_subset_diff_edgeSet F G₀ he
          have hcard : (H.edgeSet \ (G₀ ⊔ fromEdgeSet {e}).edgeSet).ncard = n := by
            have := ncard_diff_edgeSet_sup_fromEdgeSet_add_one he_diff; omega
          have hrec := freeProcessLawFrom_setOf_le_and_isHostSaturated_aux H F n hcard
            (sup_fromEdgeSet_singleton_le hGH he_diff.1) (mem_openEdgeSet.mp he).2.2
          exact le_antisymm prob_le_one
            (hrec ▸ measure_mono fun G hG ↦ ⟨le_sup_left.trans hG.1, hG.2⟩)
        · rw [ProbabilityTheory.uniformOn_eq_zero_iff (Set.toFinite _)]
          exact Set.inter_compl_self _
      have : IsProbabilityMeasure (ProbabilityTheory.uniformOn (H.freeProcessNextGraphs F G₀)) :=
        ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite _) (hne.image _)
      rw [lintegral_congr_ae hae]; simp
    · have hopen := Set.not_nonempty_iff_eq_empty.mp hne
      rw [freeProcessLawFrom_of_openEdgeSet_eq_empty hopen]
      exact Measure.dirac_apply_of_mem ⟨le_rfl, hGH, hFree, hopen⟩

/-- Starting from any `F`-free subgraph `G₀ ≤ H`, `H.freeProcessLawFrom F G₀` concentrates with
probability `1` on `(H, F)`-saturated graphs containing `G₀`. -/
theorem freeProcessLawFrom_setOf_le_and_isHostSaturated {H : SimpleGraph V} {F : SimpleGraph W}
    {G₀ : SimpleGraph V} (hGH : G₀ ≤ H) (hFree : F.Free G₀) :
    H.freeProcessLawFrom F G₀ {G | G₀ ≤ G ∧ H.IsHostSaturated F G} = 1 :=
  freeProcessLawFrom_setOf_le_and_isHostSaturated_aux H F _ rfl hGH hFree

/-- When `⊥ : SimpleGraph V` is `F`-free, `H.freeProcessLaw F` concentrates with probability `1`
on `{G | H.IsHostSaturated F G}`. -/
theorem freeProcessLaw_setOf_isHostSaturated {H : SimpleGraph V} {F : SimpleGraph W}
    (hFree : F.Free (⊥ : SimpleGraph V)) :
    H.freeProcessLaw F {G | H.IsHostSaturated F G} = 1 := by
  have heq : {G : SimpleGraph V | (⊥ : SimpleGraph V) ≤ G ∧ H.IsHostSaturated F G} =
      {G | H.IsHostSaturated F G} := by ext G; simp only [Set.mem_ofPred_eq, bot_le, true_and]
  rw [freeProcessLaw_def, ← heq]
  exact freeProcessLawFrom_setOf_le_and_isHostSaturated bot_le hFree

/-- Real-valued probability form of `SimpleGraph.freeProcessLaw_setOf_isHostSaturated`: when `⊥` is
`F`-free, `(H.freeProcessLaw F).real {G | H.IsHostSaturated F G} = 1`. -/
theorem freeProcessLaw_real_setOf_isHostSaturated {H : SimpleGraph V} {F : SimpleGraph W}
    (hFree : F.Free (⊥ : SimpleGraph V)) :
    (H.freeProcessLaw F).real {G | H.IsHostSaturated F G} = 1 := by
  rw [measureReal_def, freeProcessLaw_setOf_isHostSaturated hFree, ENNReal.toReal_one]

/-- Every graph `G` in the support of `H.freeProcessLaw F` (with `F.Free (⊥ : SimpleGraph V)`) is
`(H, F)`-saturated. -/
theorem isHostSaturated_of_freeProcessLaw_singleton_ne_zero {H : SimpleGraph V} {F : SimpleGraph W}
    {G : SimpleGraph V} (hFree : F.Free (⊥ : SimpleGraph V)) (hG : H.freeProcessLaw F {G} ≠ 0) :
    H.IsHostSaturated F G := by
  by_contra hnsat
  let A : Set (SimpleGraph V) := {G' | H.IsHostSaturated F G'}
  have hcompl : H.freeProcessLaw F Aᶜ = 0 := by
    rw [measure_compl (Set.toFinite A).measurableSet (measure_ne_top _ A), measure_univ,
      freeProcessLaw_setOf_isHostSaturated hFree, tsub_self]
  exact hG (measure_mono_null (Set.singleton_subset_iff.mpr hnsat) hcompl)

/-- If `⊥ : SimpleGraph V` already contains a copy of `F`, then `H.freeProcessLaw F` collapses to
`Measure.dirac ⊥`. -/
theorem freeProcessLaw_of_not_free_bot {H : SimpleGraph V} {F : SimpleGraph W}
    (h : ¬ F.Free (⊥ : SimpleGraph V)) : H.freeProcessLaw F = Measure.dirac ⊥ :=
  freeProcessLawFrom_of_openEdgeSet_eq_empty (openEdgeSet_eq_empty_of_not_free h)

/-- When the host graph `H` is itself `F`-free on a finite vertex type `V`, the $(H, F)$-free
process deterministically adds every edge of `H` and terminates at `Measure.dirac H`. -/
theorem freeProcessLaw_of_free_host {H : SimpleGraph V} {F : SimpleGraph W} (hFreeH : F.Free H) :
    H.freeProcessLaw F = Measure.dirac H := by
  have hSatSet : {G : SimpleGraph V | H.IsHostSaturated F G} = {H} :=
    Set.ext fun _ ↦ isHostSaturated_iff_eq_of_free_host hFreeH
  have hmass : H.freeProcessLaw F {H} = 1 :=
    hSatSet ▸ freeProcessLaw_setOf_isHostSaturated (free_anti_of_le bot_le hFreeH)
  exact eq_dirac_of_measure_singleton_eq_one hmass

/-- Base case $F = K_2$ (`⊤ : SimpleGraph (Fin 2)`): for any host graph `H` on a finite vertex type
`V`, `H.freeProcessLaw (⊤ : SimpleGraph (Fin 2))` equals `Measure.dirac ⊥`. -/
@[simp]
theorem freeProcessLaw_completeGraph_two (H : SimpleGraph V) :
    H.freeProcessLaw (⊤ : SimpleGraph (Fin 2)) = Measure.dirac ⊥ :=
  freeProcessLawFrom_of_openEdgeSet_eq_empty (openEdgeSet_completeGraph_two_bot H)

end StabilizationAndSupport

/-! ### 4. Functoriality under forbidden-graph isomorphisms and vertex equivalences -/

section ForbiddenIso

variable {V W₁ W₂ : Type*}

/-- Isomorphic forbidden graphs induce identical open-edge sets. -/
theorem openEdgeSet_congr_forbidden (H : SimpleGraph V) {F₁ : SimpleGraph W₁} {F₂ : SimpleGraph W₂}
    (eF : F₁ ≃g F₂) (G : SimpleGraph V) : H.openEdgeSet F₁ G = H.openEdgeSet F₂ G := by
  ext e; simp [free_congr_left eF]

/-- Host saturation is invariant under isomorphism of the forbidden graph `F`. -/
theorem isHostSaturated_congr_forbidden (H : SimpleGraph V) {F₁ : SimpleGraph W₁}
    {F₂ : SimpleGraph W₂} (eF : F₁ ≃g F₂) (G : SimpleGraph V) :
    H.IsHostSaturated F₁ G ↔ H.IsHostSaturated F₂ G := by
  simp [free_congr_left eF, openEdgeSet_congr_forbidden H eF G]

/-- Ordinary saturation is invariant under isomorphism of the forbidden graph `F`. -/
theorem isSaturated_congr_forbidden {F₁ : SimpleGraph W₁} {F₂ : SimpleGraph W₂} (eF : F₁ ≃g F₂)
    (G : SimpleGraph V) : F₁.IsSaturated G ↔ F₂.IsSaturated G := by
  simp [free_congr_left eF, openEdgeSet_congr_forbidden ⊤ eF G]

/-- Host extremal numbers are invariant under isomorphism of the forbidden graph `F`. -/
theorem hostExtremalNumber_congr_forbidden (H : SimpleGraph V) {F₁ : SimpleGraph W₁}
    {F₂ : SimpleGraph W₂} (eF : F₁ ≃g F₂) :
    H.hostExtremalNumber F₁ = H.hostExtremalNumber F₂ := by
  simp only [hostExtremalNumber_def, isHostSaturated_congr_forbidden H eF]

/-- Host saturation numbers are invariant under isomorphism of the forbidden graph `F`. -/
theorem hostSaturationNumber_congr_forbidden (H : SimpleGraph V) {F₁ : SimpleGraph W₁}
    {F₂ : SimpleGraph W₂} (eF : F₁ ≃g F₂) :
    H.hostSaturationNumber F₁ = H.hostSaturationNumber F₂ := by
  simp only [hostSaturationNumber_def, isHostSaturated_congr_forbidden H eF]

/-- One-step successor sets are invariant under isomorphism of the forbidden graph `F`. -/
theorem freeProcessNextGraphs_congr_forbidden (H : SimpleGraph V) {F₁ : SimpleGraph W₁}
    {F₂ : SimpleGraph W₂} (eF : F₁ ≃g F₂) (G : SimpleGraph V) :
    H.freeProcessNextGraphs F₁ G = H.freeProcessNextGraphs F₂ G := by
  rw [freeProcessNextGraphs_def, freeProcessNextGraphs_def, openEdgeSet_congr_forbidden H eF G]

/-- The one-step transition measure is invariant under isomorphism of the forbidden graph `F`. -/
theorem freeProcessStepMeasure_congr_forbidden (H : SimpleGraph V) {F₁ : SimpleGraph W₁}
    {F₂ : SimpleGraph W₂} (eF : F₁ ≃g F₂) (G : SimpleGraph V) :
    H.freeProcessStepMeasure F₁ G = H.freeProcessStepMeasure F₂ G := by
  by_cases hne : (H.openEdgeSet F₁ G).Nonempty
  · rw [freeProcessStepMeasure_of_nonempty hne,
      freeProcessStepMeasure_of_nonempty (openEdgeSet_congr_forbidden H eF G ▸ hne),
      freeProcessNextGraphs_congr_forbidden H eF G]
  · have hemp := Set.not_nonempty_iff_eq_empty.mp hne
    rw [freeProcessStepMeasure_of_eq_empty hemp,
      freeProcessStepMeasure_of_eq_empty (openEdgeSet_congr_forbidden H eF G ▸ hemp)]

/-- The $k$-step process law from `G₀` is invariant under isomorphism of `F`. -/
theorem freeProcessStepLawFrom_congr_forbidden (H : SimpleGraph V) {F₁ : SimpleGraph W₁}
    {F₂ : SimpleGraph W₂} (eF : F₁ ≃g F₂) (G₀ : SimpleGraph V) (k : ℕ) :
    H.freeProcessStepLawFrom F₁ G₀ k = H.freeProcessStepLawFrom F₂ G₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [freeProcessStepLawFrom_succ, freeProcessStepLawFrom_succ, ih,
      funext (freeProcessStepMeasure_congr_forbidden H eF)]

/-- The terminal law from `G₀` is invariant under isomorphism of `F`. -/
theorem freeProcessLawFrom_congr_forbidden (H : SimpleGraph V) {F₁ : SimpleGraph W₁}
    {F₂ : SimpleGraph W₂} (eF : F₁ ≃g F₂) (G₀ : SimpleGraph V) :
    H.freeProcessLawFrom F₁ G₀ = H.freeProcessLawFrom F₂ G₀ :=
  freeProcessStepLawFrom_congr_forbidden H eF G₀ _

/-- The terminal $(H, F)$-free process law is invariant under isomorphism of `F`. -/
theorem freeProcessLaw_congr_forbidden (H : SimpleGraph V) {F₁ : SimpleGraph W₁}
    {F₂ : SimpleGraph W₂} (eF : F₁ ≃g F₂) :
    H.freeProcessLaw F₁ = H.freeProcessLaw F₂ :=
  freeProcessLawFrom_congr_forbidden H eF ⊥

end ForbiddenIso

section VertexEquiv

private lemma comap_symm_eq_map {V₁ V₂ : Type*} (eV : V₁ ≃ V₂) :
    SimpleGraph.comap eV.symm = SimpleGraph.map eV :=
  funext fun G ↦ G.comap_symm eV

private lemma sym2_map_symm_apply {V₁ V₂ : Type*} (eV : V₁ ≃ V₂) (e : Sym2 V₁) :
    Sym2.map eV.symm (Sym2.map eV e) = e := by
  induction e using Sym2.ind with | _ u v => simp

private lemma sym2_apply_map_symm {V₁ V₂ : Type*} (eV : V₁ ≃ V₂) (e : Sym2 V₂) :
    Sym2.map eV (Sym2.map eV.symm e) = e :=
  sym2_map_symm_apply eV.symm e

private lemma comap_sup_eq {V₁ V₂ : Type*} (f : V₁ → V₂) (G₁ G₂ : SimpleGraph V₂) :
    (G₁ ⊔ G₂).comap f = G₁.comap f ⊔ G₂.comap f := by ext; rfl

private lemma comap_fromEdgeSet_singleton {V₁ V₂ : Type*} (eV : V₁ ≃ V₂) (e : Sym2 V₁) :
    (fromEdgeSet ({Sym2.map eV e} : Set (Sym2 V₂))).comap eV = fromEdgeSet {e} := by
  ext u v; induction e using Sym2.ind with | _ a b => simp [eV.injective.eq_iff]

private lemma edgeSet_comap_equiv {V₁ V₂ : Type*} (eV : V₁ ≃ V₂) (G : SimpleGraph V₂) :
    (G.comap eV).edgeSet = Sym2.map eV.symm '' G.edgeSet := by
  ext e; induction e using Sym2.ind with | _ u v =>
  simp only [mem_edgeSet, comap_adj, Set.mem_image]
  refine ⟨fun h ↦ ⟨s(eV u, eV v), h, by simp⟩, ?_⟩
  rintro ⟨e', he', hmap⟩; induction e' using Sym2.ind with | _ a b =>
  rcases Sym2.eq_iff.mp (by simpa using hmap) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa using he'
  · simpa using he'.symm

private lemma ncard_edgeSet_comap {V₁ V₂ : Type*} (eV : V₁ ≃ V₂) (G : SimpleGraph V₂) :
    (G.comap eV).edgeSet.ncard = G.edgeSet.ncard := by
  rw [edgeSet_comap_equiv, Set.ncard_image_of_injective _ (Sym2.map.injective eV.symm.injective)]

private lemma map_uniformOn_of_injective {Ω₁ Ω₂ : Type*} [Finite Ω₁] [MeasurableSpace Ω₁]
    [MeasurableSingletonClass Ω₁] [Finite Ω₂] [MeasurableSpace Ω₂]
    [MeasurableSingletonClass Ω₂] {S : Set Ω₁} {g : Ω₁ → Ω₂} (hg : Function.Injective g) :
    (ProbabilityTheory.uniformOn S).map g = ProbabilityTheory.uniformOn (g '' S) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | _
  · simp
  ext A hA; rw [Measure.map_apply (measurable_of_countable g) hA]
  have hfinS := Set.toFinite S; have hfinIm := Set.toFinite (g '' S)
  have hfinPre := Set.toFinite (g ⁻¹' A); have hfinA := Set.toFinite A
  conv_lhs => rw [← hfinS.coe_toFinset, ← hfinPre.coe_toFinset]
  conv_rhs => rw [← hfinIm.coe_toFinset, ← hfinA.coe_toFinset]
  rw [ProbabilityTheory.uniformOn_apply_finset, ProbabilityTheory.uniformOn_apply_finset]
  have hden : #hfinS.toFinset = #hfinIm.toFinset := by
    rw [← Set.ncard_eq_toFinset_card S hfinS, ← Set.ncard_eq_toFinset_card (g '' S) hfinIm,
      Set.ncard_image_of_injective S hg]
  have hnum : #(hfinS.toFinset ∩ hfinPre.toFinset) = #(hfinIm.toFinset ∩ hfinA.toFinset) := by
    have h1 : #(hfinS.toFinset ∩ hfinPre.toFinset) = (S ∩ g ⁻¹' A).ncard := by
      rw [← Set.Finite.toFinset_inter hfinS hfinPre, Set.ncard_eq_toFinset_card]
    have h2 : #(hfinIm.toFinset ∩ hfinA.toFinset) = (g '' S ∩ A).ncard := by
      rw [← Set.Finite.toFinset_inter hfinIm hfinA, Set.ncard_eq_toFinset_card]
    rw [h1, h2, ← Set.image_inter_preimage g S A, Set.ncard_image_of_injective _ hg]
  rw [hnum, hden]

/-- Pulling back `H` and `G` along `eV : V₁ ≃ V₂` transports `openEdgeSet` via
`Sym2.map eV.symm`. -/
theorem openEdgeSet_comap {V₁ V₂ W : Type*} (eV : V₁ ≃ V₂) (H : SimpleGraph V₂)
    (F : SimpleGraph W) (G : SimpleGraph V₂) :
    (H.comap eV).openEdgeSet F (G.comap eV) = Sym2.map eV.symm '' H.openEdgeSet F G := by
  ext e; constructor
  · intro he; rw [mem_openEdgeSet] at he
    refine ⟨Sym2.map eV e, mem_openEdgeSet.mpr ⟨?_, ?_, ?_⟩, sym2_map_symm_apply eV e⟩
    · induction e using Sym2.ind with | _ u v => exact he.1
    · intro hG; refine he.2.1 ?_; induction e using Sym2.ind with | _ u v => exact hG
    · rw [← free_congr_right (Iso.comap eV (G ⊔ fromEdgeSet {Sym2.map eV e})),
        comap_sup_eq, comap_fromEdgeSet_singleton]; exact he.2.2
  · rintro ⟨e', he', rfl⟩; rw [mem_openEdgeSet] at he' ⊢
    refine ⟨?_, ?_, ?_⟩
    · induction e' using Sym2.ind with | _ a b => simpa using he'.1
    · intro hG; refine he'.2.1 ?_; induction e' using Sym2.ind with | _ a b => simpa using hG
    · have heq : G.comap eV ⊔ fromEdgeSet {Sym2.map eV.symm e'} =
          (G ⊔ fromEdgeSet {e'}).comap eV := by
        rw [comap_sup_eq, ← comap_fromEdgeSet_singleton eV (Sym2.map eV.symm e'),
          sym2_apply_map_symm]
      rw [heq, free_congr_right (Iso.comap eV (G ⊔ fromEdgeSet {e'}))]; exact he'.2.2

/-- Pushing forward `H` and `G` along `eV : V₁ ≃ V₂` transports `openEdgeSet` via `Sym2.map eV`. -/
theorem openEdgeSet_map {V₁ V₂ W : Type*} (eV : V₁ ≃ V₂) (H : SimpleGraph V₁) (F : SimpleGraph W)
    (G : SimpleGraph V₁) :
    (H.map eV).openEdgeSet F (G.map eV) = Sym2.map eV '' H.openEdgeSet F G := by
  rw [← comap_symm_eq_map eV]; simpa using openEdgeSet_comap eV.symm H F G

/-- Host saturation is preserved and reflected under `SimpleGraph.comap` along `eV : V₁ ≃ V₂`. -/
theorem isHostSaturated_comap_iff {V₁ V₂ W : Type*} (eV : V₁ ≃ V₂) {H : SimpleGraph V₂}
    {F : SimpleGraph W} {G : SimpleGraph V₂} :
    (H.comap eV).IsHostSaturated F (G.comap eV) ↔ H.IsHostSaturated F G := by
  have hle : G.comap eV ≤ H.comap eV ↔ G ≤ H :=
    ⟨fun h u v huv ↦ by simpa using @h (eV.symm u) (eV.symm v) (by simpa using huv),
      fun h _ _ huv ↦ h huv⟩
  rw [isHostSaturated_def, isHostSaturated_def, hle, free_congr_right (Iso.comap eV G),
    openEdgeSet_comap, Set.image_eq_empty]

/-- Host saturation is preserved and reflected under `SimpleGraph.map` along `eV : V₁ ≃ V₂`. -/
theorem isHostSaturated_map_iff {V₁ V₂ W : Type*} (eV : V₁ ≃ V₂) {H : SimpleGraph V₁}
    {F : SimpleGraph W} {G : SimpleGraph V₁} :
    (H.map eV).IsHostSaturated F (G.map eV) ↔ H.IsHostSaturated F G := by
  rw [← comap_symm_eq_map eV]; exact isHostSaturated_comap_iff eV.symm

private lemma image_ncard_isHostSaturated_comap {V₁ V₂ W : Type*} (eV : V₁ ≃ V₂)
    (H : SimpleGraph V₂) (F : SimpleGraph W) :
    ((fun G : SimpleGraph V₁ ↦ G.edgeSet.ncard) '' {G | (H.comap eV).IsHostSaturated F G}) =
      ((fun G : SimpleGraph V₂ ↦ G.edgeSet.ncard) '' {G | H.IsHostSaturated F G}) := by
  ext n; simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨G, hG, hn⟩ ↦ ⟨G.comap eV.symm, ?_, (ncard_edgeSet_comap eV.symm G).trans hn⟩,
    fun ⟨G, hG, hn⟩ ↦ ⟨G.comap eV, (isHostSaturated_comap_iff eV).mpr hG,
      (ncard_edgeSet_comap eV G).trans hn⟩⟩
  have hH : H = (H.comap eV).comap eV.symm := by simp
  rw [hH]; exact (isHostSaturated_comap_iff eV.symm).mpr hG

/-- `hostExtremalNumber` is invariant under `SimpleGraph.comap` along `eV : V₁ ≃ V₂`. -/
theorem hostExtremalNumber_comap {V₁ V₂ W : Type*} (eV : V₁ ≃ V₂) (H : SimpleGraph V₂)
    (F : SimpleGraph W) : (H.comap eV).hostExtremalNumber F = H.hostExtremalNumber F := by
  rw [hostExtremalNumber_def, hostExtremalNumber_def, image_ncard_isHostSaturated_comap]

/-- `hostExtremalNumber` is invariant under `SimpleGraph.map` along `eV : V₁ ≃ V₂`. -/
theorem hostExtremalNumber_map {V₁ V₂ W : Type*} (eV : V₁ ≃ V₂) (H : SimpleGraph V₁)
    (F : SimpleGraph W) : (H.map eV).hostExtremalNumber F = H.hostExtremalNumber F := by
  rw [← comap_symm_eq_map eV]; exact hostExtremalNumber_comap eV.symm H F

/-- `hostSaturationNumber` is invariant under `SimpleGraph.comap` along `eV : V₁ ≃ V₂`. -/
theorem hostSaturationNumber_comap {V₁ V₂ W : Type*} (eV : V₁ ≃ V₂) (H : SimpleGraph V₂)
    (F : SimpleGraph W) : (H.comap eV).hostSaturationNumber F = H.hostSaturationNumber F := by
  rw [hostSaturationNumber_def, hostSaturationNumber_def, image_ncard_isHostSaturated_comap]

/-- `hostSaturationNumber` is invariant under `SimpleGraph.map` along `eV : V₁ ≃ V₂`. -/
theorem hostSaturationNumber_map {V₁ V₂ W : Type*} (eV : V₁ ≃ V₂) (H : SimpleGraph V₁)
    (F : SimpleGraph W) : (H.map eV).hostSaturationNumber F = H.hostSaturationNumber F := by
  rw [← comap_symm_eq_map eV]; exact hostSaturationNumber_comap eV.symm H F

private lemma freeProcessNextGraphs_comap {V₁ V₂ W : Type*} (eV : V₁ ≃ V₂) (H : SimpleGraph V₂)
    (F : SimpleGraph W) (G : SimpleGraph V₂) :
    (H.comap eV).freeProcessNextGraphs F (G.comap eV) =
      SimpleGraph.comap eV '' H.freeProcessNextGraphs F G := by
  ext G'; simp only [mem_freeProcessNextGraphs, openEdgeSet_comap, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
    refine ⟨G ⊔ fromEdgeSet {e}, ⟨e, he, rfl⟩, ?_⟩
    rw [comap_sup_eq, ← comap_fromEdgeSet_singleton eV (Sym2.map eV.symm e), sym2_apply_map_symm]
  · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
    refine ⟨Sym2.map eV.symm e, ⟨e, he, rfl⟩, ?_⟩
    rw [comap_sup_eq, ← comap_fromEdgeSet_singleton eV (Sym2.map eV.symm e), sym2_apply_map_symm]

section FiniteEquiv

/-- Pulling back along `eV : V₁ ≃ V₂` pushes forward `freeProcessStepMeasure` via
`SimpleGraph.comap eV`. -/
theorem freeProcessStepMeasure_comap {V₁ V₂ W : Type*} [Finite V₂] (eV : V₁ ≃ V₂)
    (H : SimpleGraph V₂) (F : SimpleGraph W) (G : SimpleGraph V₂) :
    (H.comap eV).freeProcessStepMeasure F (G.comap eV) =
      (H.freeProcessStepMeasure F G).map (SimpleGraph.comap eV) := by
  have : Finite V₁ := Finite.of_equiv V₂ eV.symm
  have hinj : Function.Injective (SimpleGraph.comap eV) := eV.symm.simpleGraph.injective
  by_cases hne : (H.openEdgeSet F G).Nonempty
  · rw [freeProcessStepMeasure_of_nonempty hne,
      freeProcessStepMeasure_of_nonempty ((openEdgeSet_comap eV H F G).symm ▸ hne.image _),
      map_uniformOn_of_injective hinj, freeProcessNextGraphs_comap]
  · have hemp := Set.not_nonempty_iff_eq_empty.mp hne
    have hemp' : (H.comap eV).openEdgeSet F (G.comap eV) = ∅ := by
      rw [openEdgeSet_comap, hemp, Set.image_empty]
    rw [freeProcessStepMeasure_of_eq_empty hemp, freeProcessStepMeasure_of_eq_empty hemp',
      Measure.map_dirac' (measurable_comap eV)]

/-- Pushing forward along `eV : V₁ ≃ V₂` pushes forward `freeProcessStepMeasure` via
`SimpleGraph.map eV`. -/
theorem freeProcessStepMeasure_map {V₁ V₂ W : Type*} [Finite V₁] (eV : V₁ ≃ V₂)
    (H : SimpleGraph V₁) (F : SimpleGraph W) (G : SimpleGraph V₁) :
    (H.map eV).freeProcessStepMeasure F (G.map eV) =
      (H.freeProcessStepMeasure F G).map (SimpleGraph.map eV) := by
  rw [← comap_symm_eq_map eV]; exact freeProcessStepMeasure_comap eV.symm H F G

/-- Functoriality of `freeProcessStepLawFrom` under `SimpleGraph.comap` along `eV : V₁ ≃ V₂`. -/
theorem freeProcessStepLawFrom_comap {V₁ V₂ W : Type*} [Finite V₂] (eV : V₁ ≃ V₂)
    (H : SimpleGraph V₂) (F : SimpleGraph W) (G₀ : SimpleGraph V₂) (k : ℕ) :
    (H.comap eV).freeProcessStepLawFrom F (G₀.comap eV) k =
      (H.freeProcessStepLawFrom F G₀ k).map (SimpleGraph.comap eV) := by
  have : Finite V₁ := Finite.of_equiv V₂ eV.symm
  induction k with
  | zero =>
    rw [freeProcessStepLawFrom_zero, freeProcessStepLawFrom_zero,
      Measure.map_dirac' (measurable_comap eV)]
  | succ k ih =>
    rw [freeProcessStepLawFrom_succ, freeProcessStepLawFrom_succ, ih,
      Measure.bind_map (measurable_comap eV).aemeasurable
        (measurable_of_countable _).aemeasurable,
      Measure.map_bind (measurable_of_countable _).aemeasurable
        (measurable_comap eV).aemeasurable]
    congr 1; funext G; exact freeProcessStepMeasure_comap eV H F G

/-- Functoriality of `freeProcessStepLawFrom` under `SimpleGraph.map` along `eV : V₁ ≃ V₂`. -/
theorem freeProcessStepLawFrom_map {V₁ V₂ W : Type*} [Finite V₁] (eV : V₁ ≃ V₂)
    (H : SimpleGraph V₁) (F : SimpleGraph W) (G₀ : SimpleGraph V₁) (k : ℕ) :
    (H.map eV).freeProcessStepLawFrom F (G₀.map eV) k =
      (H.freeProcessStepLawFrom F G₀ k).map (SimpleGraph.map eV) := by
  rw [← comap_symm_eq_map eV]; exact freeProcessStepLawFrom_comap eV.symm H F G₀ k

/-- Functoriality of `freeProcessLawFrom` under `SimpleGraph.comap` along `eV : V₁ ≃ V₂`. -/
theorem freeProcessLawFrom_comap {V₁ V₂ W : Type*} [Finite V₂] (eV : V₁ ≃ V₂)
    (H : SimpleGraph V₂) (F : SimpleGraph W) (G₀ : SimpleGraph V₂) :
    (H.comap eV).freeProcessLawFrom F (G₀.comap eV) =
      (H.freeProcessLawFrom F G₀).map (SimpleGraph.comap eV) := by
  have hinj : Function.Injective (Sym2.map eV.symm) := Sym2.map.injective eV.symm.injective
  have hcard : ((H.comap eV).edgeSet \ (G₀.comap eV).edgeSet).ncard =
      (H.edgeSet \ G₀.edgeSet).ncard := by
    rw [edgeSet_comap_equiv, edgeSet_comap_equiv, ← Set.image_sdiff hinj,
      Set.ncard_image_of_injective _ hinj]
  rw [freeProcessLawFrom_def, freeProcessLawFrom_def, hcard]
  exact freeProcessStepLawFrom_comap eV H F G₀ _

/-- Functoriality of `freeProcessLawFrom` under `SimpleGraph.map` along `eV : V₁ ≃ V₂`. -/
theorem freeProcessLawFrom_map {V₁ V₂ W : Type*} [Finite V₁] (eV : V₁ ≃ V₂)
    (H : SimpleGraph V₁) (F : SimpleGraph W) (G₀ : SimpleGraph V₁) :
    (H.map eV).freeProcessLawFrom F (G₀.map eV) =
      (H.freeProcessLawFrom F G₀).map (SimpleGraph.map eV) := by
  rw [← comap_symm_eq_map eV]; exact freeProcessLawFrom_comap eV.symm H F G₀

/-- Functoriality of `freeProcessLaw` under `SimpleGraph.comap` along `eV : V₁ ≃ V₂`. -/
theorem freeProcessLaw_comap {V₁ V₂ W : Type*} [Finite V₂] (eV : V₁ ≃ V₂)
    (H : SimpleGraph V₂) (F : SimpleGraph W) :
    (H.comap eV).freeProcessLaw F = (H.freeProcessLaw F).map (SimpleGraph.comap eV) := by
  simpa [freeProcessLaw_def] using freeProcessLawFrom_comap eV H F ⊥

/-- Functoriality of `freeProcessLaw` under `SimpleGraph.map` along `eV : V₁ ≃ V₂`. -/
theorem freeProcessLaw_map {V₁ V₂ W : Type*} [Finite V₁] (eV : V₁ ≃ V₂)
    (H : SimpleGraph V₁) (F : SimpleGraph W) :
    (H.map eV).freeProcessLaw F = (H.freeProcessLaw F).map (SimpleGraph.map eV) := by
  rw [← comap_symm_eq_map eV]; exact freeProcessLaw_comap eV.symm H F

/-- Joint functoriality of `freeProcessLaw` under `eV : V₁ ≃ V₂` (`comap`) and `eF : F₁ ≃g F₂`. -/
theorem freeProcessLaw_comap_congr {V₁ V₂ W₁ W₂ : Type*} [Finite V₂] (eV : V₁ ≃ V₂)
    (H : SimpleGraph V₂) {F₁ : SimpleGraph W₁} {F₂ : SimpleGraph W₂} (eF : F₁ ≃g F₂) :
    (H.comap eV).freeProcessLaw F₂ = (H.freeProcessLaw F₁).map (SimpleGraph.comap eV) := by
  have : Finite V₁ := Finite.of_equiv V₂ eV.symm
  rw [← freeProcessLaw_congr_forbidden (H.comap eV) eF, freeProcessLaw_comap]

/-- Joint functoriality of `freeProcessLaw` under `eV : V₁ ≃ V₂` (`map`) and `eF : F₁ ≃g F₂`. -/
theorem freeProcessLaw_map_congr {V₁ V₂ W₁ W₂ : Type*} [Finite V₁] (eV : V₁ ≃ V₂)
    (H : SimpleGraph V₁) {F₁ : SimpleGraph W₁} {F₂ : SimpleGraph W₂} (eF : F₁ ≃g F₂) :
    (H.map eV).freeProcessLaw F₂ = (H.freeProcessLaw F₁).map (SimpleGraph.map eV) := by
  rw [← freeProcessLaw_congr_forbidden (H.map eV) eF, freeProcessLaw_map]

end FiniteEquiv

end VertexEquiv

end SimpleGraph

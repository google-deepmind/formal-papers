module

public import PaperLib.Combinatorics.SimpleGraph.EdgeMagic.Basic
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning

import PaperLib.Combinatorics.SimpleGraph.EdgeMagic.Intervals
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Edge-Magic Total Labelings and Super Edge-Magic Total Strength

This module develops edge-magic and super edge-magic total labelings of finite simple graphs
together with the edge-magic and super edge-magic total strengths $\mathrm{em}(G)$ and
$\mathrm{sm}(G)$ on canonical `SimpleGraph` and `V ⊕ G.edgeSet → ℕ` carriers, factored onto the
foundational theory in `PaperLib.Combinatorics.SimpleGraph.EdgeMagic.Basic`.

## Main declarations

* `SimpleGraph.IsEdgeMagicTotalWith`, `SimpleGraph.IsEdgeMagicTotalLabeling`,
  `SimpleGraph.IsEdgeMagicTotal`, `SimpleGraph.IsEdgeMagicTotalWith.eq_of_edgeSet_nonempty`,
  `SimpleGraph.Iso.isEdgeMagicTotal_iff`: edge-magic total labelings and constant uniqueness.
* `SimpleGraph.IsSuperEdgeMagicTotalWith`, `SimpleGraph.IsSuperEdgeMagicTotalLabeling`,
  `SimpleGraph.IsSuperEdgeMagicTotal`, `SimpleGraph.IsSuperEdgeMagicTotalWith.bijOn_inl`,
  `SimpleGraph.IsSuperEdgeMagicTotalWith.bijOn_inr`, `SimpleGraph.Iso.isSuperEdgeMagicTotal_iff`:
  super edge-magic total labelings (`f (Sum.inl v) ≤ Nat.card V`).
* `SimpleGraph.edgeMagicTotalStrength`, `SimpleGraph.superEdgeMagicTotalStrength`,
  `SimpleGraph.exists_isEdgeMagicTotalWith_eq`, `SimpleGraph.exists_isSuperEdgeMagicTotalWith_eq`,
  `SimpleGraph.edgeMagicTotalStrength_le_superEdgeMagicTotalStrength`,
  `SimpleGraph.Iso.edgeMagicTotalStrength_eq`, `SimpleGraph.Iso.superEdgeMagicTotalStrength_eq`.
* `SimpleGraph.isSuperEdgeMagicTotalWith_superEdgeMagicExtend`,
  `SimpleGraph.IsSuperEdgeMagicTotalWith.exists_bijOn_consecutive`,
  `SimpleGraph.isSuperEdgeMagicTotal_iff_exists_bijOn_consecutive`,
  `SimpleGraph.superEdgeMagicTotalStrength_eq_of_consecutive`: Figueroa-Centeno--Ichishima--
  Muntaner-Batle consecutive edge-sum characterization and `IsLeast` strength characterization.
* `SimpleGraph.sum_degree_mul_add_sum_edge_eq_card_mul`,
  `SimpleGraph.two_mul_card_edgeFinset_mul_eq_of_isSuperEdgeMagicTotalWith`,
  `SimpleGraph.natCard_add_ncard_add_three_le_of_isSuperEdgeMagicTotalWith`,
  `SimpleGraph.le_three_mul_natCard_of_isSuperEdgeMagicTotalWith`,
  `SimpleGraph.natCard_add_ncard_add_three_le_superEdgeMagicTotalStrength`,
  `SimpleGraph.IsSuperEdgeMagicTotal.superEdgeMagicTotalStrength_le_three_mul_natCard`.
* `SimpleGraph.IsRegularOfDegree.odd_ncard_edgeSet_of_isSuperEdgeMagicTotal`,
  `SimpleGraph.IsRegularOfDegree.two_mul_eq_of_isSuperEdgeMagicTotalWith`,
  `SimpleGraph.IsRegularOfDegree.superEdgeMagicTotalStrength_eq`,
  `SimpleGraph.cycleGraphOddLabeling`, `SimpleGraph.isSuperEdgeMagicTotal_cycleGraph_of_odd`,
  `SimpleGraph.not_isSuperEdgeMagicTotal_cycleGraph_of_even`,
  `SimpleGraph.isSuperEdgeMagicTotal_cycleGraph_iff`,
  `SimpleGraph.superEdgeMagicTotalStrength_cycleGraph_of_odd`.
* `SimpleGraph.IsSuperEdgeMagicTotalWith.attachPendants_single`.
* Concrete witnesses: `SimpleGraph.isSuperEdgeMagicTotal_completeGraph_three`,
  `SimpleGraph.superEdgeMagicTotalStrength_completeGraph_three`,
  `SimpleGraph.not_isSuperEdgeMagicTotal_cycleGraph_four`,
  `SimpleGraph.superEdgeMagicTotalStrength_cycleGraph_four`,
  `SimpleGraph.not_isSuperEdgeMagicTotal_completeGraph_four`,
  `SimpleGraph.exists_bijOn_consecutive_image_not_isSuperEdgeMagicTotal_cycleGraph_four`,
  `SimpleGraph.exists_bijOn_consecutive_image_not_extend_pathGraph_four`.

## References

* Nayana Shibu Deepthi, *Super edge-magic total strength of some unicyclic graphs*,
  arXiv:2212.05329 (2022) (source licensed under CC0 1.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Edge-Magic, Super Edge-Magic Total Labelings, and Total Strengths -/

section EdgeMagicDefs

variable {V : Type*} {G : SimpleGraph V}

/-- A total labeling `f : V ⊕ G.edgeSet → ℕ` is **edge-magic total with magic constant `c`** if it
is bijective and `f (Sum.inl u) + f (Sum.inl v) + f (Sum.inr e) = c` for every edge
`e = s(u, v)` of `G`. -/
@[expose]
def IsEdgeMagicTotalWith (G : SimpleGraph V) [Finite V] [Finite G.edgeSet]
    (f : V ⊕ G.edgeSet → ℕ) (c : ℕ) : Prop :=
  let _ := Fintype.ofFinite V
  G.IsBijectiveTotalLabeling f ∧ G.IsEdgeMagicLabeling f c

@[simp, grind =]
lemma isEdgeMagicTotalWith_iff [Finite V] [Finite G.edgeSet] {f : V ⊕ G.edgeSet → ℕ} {c : ℕ} :
    G.IsEdgeMagicTotalWith f c ↔ G.IsBijectiveTotalLabeling f ∧
      ∀ ⦃u v : V⦄ (h : G.Adj u v),
        f (Sum.inl u) + f (Sum.inl v) + f (Sum.inr ⟨s(u, v), G.mem_edgeSet.mpr h⟩) = c := by
  let _ := Fintype.ofFinite V
  change (G.IsBijectiveTotalLabeling f ∧ G.IsEdgeMagicLabeling f c) ↔ _
  rw [isEdgeMagicLabeling_iff, isBijectiveTotalLabeling_iff,
    Nat.card_eq_fintype_card, ← and_assoc, and_self]

lemma isEdgeMagicTotalWith_def (G : SimpleGraph V) [Finite V] [Finite G.edgeSet]
    (f : V ⊕ G.edgeSet → ℕ) (c : ℕ) :
    G.IsEdgeMagicTotalWith f c = (G.IsBijectiveTotalLabeling f ∧
      ∀ ⦃u v : V⦄ (h : G.Adj u v),
        f (Sum.inl u) + f (Sum.inl v) + f (Sum.inr ⟨s(u, v), G.mem_edgeSet.mpr h⟩) = c) :=
  propext isEdgeMagicTotalWith_iff

lemma IsEdgeMagicTotalWith.isBijectiveTotalLabeling [Finite V] [Finite G.edgeSet]
    {f : V ⊕ G.edgeSet → ℕ} {c : ℕ} (hf : G.IsEdgeMagicTotalWith f c) :
    G.IsBijectiveTotalLabeling f :=
  hf.1

lemma IsEdgeMagicTotalWith.edge_sum_eq [Finite V] [Finite G.edgeSet]
    {f : V ⊕ G.edgeSet → ℕ} {c : ℕ} (hf : G.IsEdgeMagicTotalWith f c) {u v : V} (h : G.Adj u v) :
    f (Sum.inl u) + f (Sum.inl v) + f (Sum.inr ⟨s(u, v), G.mem_edgeSet.mpr h⟩) = c :=
  let _ := Fintype.ofFinite V
  IsEdgeMagicLabeling.edge_sum hf.2 h

lemma IsEdgeMagicTotalWith.edgeVertexSum_add_eq [Finite V] [Finite G.edgeSet]
    {f : V ⊕ G.edgeSet → ℕ} {c : ℕ} (hf : G.IsEdgeMagicTotalWith f c) (e : G.edgeSet) :
    edgeVertexSum (fun v ↦ f (Sum.inl v)) e.val + f (Sum.inr e) = c := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ u v => exact hf.edge_sum_eq (G.mem_edgeSet.mp he)

/-- On a non-edgeless graph, the magic constant of an edge-magic total labeling is unique. -/
theorem IsEdgeMagicTotalWith.eq_of_edgeSet_nonempty [Finite V] [Finite G.edgeSet]
    {f : V ⊕ G.edgeSet → ℕ} {c₁ c₂ : ℕ} (h₁ : G.IsEdgeMagicTotalWith f c₁)
    (h₂ : G.IsEdgeMagicTotalWith f c₂) (hne : G.edgeSet.Nonempty) : c₁ = c₂ :=
  let _ := Fintype.ofFinite V
  IsEdgeMagicLabeling.valence_unique hne h₁.2 h₂.2

/-- A total labeling `f : V ⊕ G.edgeSet → ℕ` is **edge-magic total** if it is edge-magic total
with some magic constant `c`. -/
@[expose]
def IsEdgeMagicTotalLabeling (G : SimpleGraph V) [Finite V] [Finite G.edgeSet]
    (f : V ⊕ G.edgeSet → ℕ) : Prop :=
  ∃ c : ℕ, G.IsEdgeMagicTotalWith f c

lemma isEdgeMagicTotalLabeling_def (G : SimpleGraph V) [Finite V] [Finite G.edgeSet]
    (f : V ⊕ G.edgeSet → ℕ) :
    G.IsEdgeMagicTotalLabeling f = ∃ c : ℕ, G.IsEdgeMagicTotalWith f c := rfl

@[simp, grind =]
lemma isEdgeMagicTotalLabeling_iff [Finite V] [Finite G.edgeSet] {f : V ⊕ G.edgeSet → ℕ} :
    G.IsEdgeMagicTotalLabeling f ↔ ∃ c : ℕ, G.IsEdgeMagicTotalWith f c := Iff.rfl

lemma IsEdgeMagicTotalLabeling.isBijectiveTotalLabeling [Finite V] [Finite G.edgeSet]
    {f : V ⊕ G.edgeSet → ℕ} (hf : G.IsEdgeMagicTotalLabeling f) :
    G.IsBijectiveTotalLabeling f := let ⟨_, hc⟩ := hf; hc.isBijectiveTotalLabeling

/-- A finite simple graph `G` is **edge-magic total** if it admits an edge-magic total labeling. -/
@[expose]
def IsEdgeMagicTotal (G : SimpleGraph V) [Finite V] [Finite G.edgeSet] : Prop :=
  ∃ f : V ⊕ G.edgeSet → ℕ, G.IsEdgeMagicTotalLabeling f

lemma isEdgeMagicTotal_def (G : SimpleGraph V) [Finite V] [Finite G.edgeSet] :
    G.IsEdgeMagicTotal = ∃ f : V ⊕ G.edgeSet → ℕ, G.IsEdgeMagicTotalLabeling f := rfl

@[simp, grind =]
lemma isEdgeMagicTotal_iff [Finite V] [Finite G.edgeSet] :
    G.IsEdgeMagicTotal ↔ ∃ f : V ⊕ G.edgeSet → ℕ, G.IsEdgeMagicTotalLabeling f := Iff.rfl

/-- A total labeling `f : V ⊕ G.edgeSet → ℕ` is **super edge-magic total with magic constant `c`**
if it is edge-magic total with constant `c` and `f (Sum.inl v) ≤ Nat.card V` for all `v`. -/
@[expose]
def IsSuperEdgeMagicTotalWith (G : SimpleGraph V) [Finite V] [Finite G.edgeSet]
    (f : V ⊕ G.edgeSet → ℕ) (c : ℕ) : Prop :=
  let _ := Fintype.ofFinite V
  G.IsBijectiveTotalLabeling f ∧ G.IsSuperEdgeMagicLabeling f c

@[simp, grind =]
lemma isSuperEdgeMagicTotalWith_iff [Finite V] [Finite G.edgeSet]
    {f : V ⊕ G.edgeSet → ℕ} {c : ℕ} :
    G.IsSuperEdgeMagicTotalWith f c ↔
      G.IsEdgeMagicTotalWith f c ∧ ∀ v : V, f (Sum.inl v) ≤ Nat.card V := by
  let _ := Fintype.ofFinite V
  change (G.IsBijectiveTotalLabeling f ∧ G.IsSuperEdgeMagicLabeling f c) ↔
    (G.IsBijectiveTotalLabeling f ∧ G.IsEdgeMagicLabeling f c) ∧ _
  rw [isSuperEdgeMagicLabeling_iff, Nat.card_eq_fintype_card, ← and_assoc]

lemma isSuperEdgeMagicTotalWith_def (G : SimpleGraph V) [Finite V] [Finite G.edgeSet]
    (f : V ⊕ G.edgeSet → ℕ) (c : ℕ) :
    G.IsSuperEdgeMagicTotalWith f c =
      (G.IsEdgeMagicTotalWith f c ∧ ∀ v : V, f (Sum.inl v) ≤ Nat.card V) :=
  propext isSuperEdgeMagicTotalWith_iff

lemma IsSuperEdgeMagicTotalWith.isEdgeMagicTotalWith [Finite V] [Finite G.edgeSet]
    {f : V ⊕ G.edgeSet → ℕ} {c : ℕ} (hf : G.IsSuperEdgeMagicTotalWith f c) :
    G.IsEdgeMagicTotalWith f c :=
  ⟨hf.1, hf.2.1⟩

lemma IsSuperEdgeMagicTotalWith.isBijectiveTotalLabeling [Finite V] [Finite G.edgeSet]
    {f : V ⊕ G.edgeSet → ℕ} {c : ℕ} (hf : G.IsSuperEdgeMagicTotalWith f c) :
    G.IsBijectiveTotalLabeling f := hf.isEdgeMagicTotalWith.isBijectiveTotalLabeling

/-- The vertex restriction of a super edge-magic total labeling bijects `V` onto
`Set.Icc 1 (Nat.card V)`. -/
theorem IsSuperEdgeMagicTotalWith.bijOn_inl [Finite V] [Finite G.edgeSet]
    {f : V ⊕ G.edgeSet → ℕ} {c : ℕ} (hf : G.IsSuperEdgeMagicTotalWith f c) :
    Set.BijOn (fun v ↦ f (Sum.inl v)) Set.univ (Set.Icc 1 (Nat.card V)) := by
  let _ := Fintype.ofFinite V
  simpa only [Function.comp_def, Nat.card_eq_fintype_card] using
    IsSuperEdgeMagicLabeling.bijOn_vertex hf.2

/-- The edge restriction of a super edge-magic total labeling bijects `G.edgeSet` onto
`Set.Icc (Nat.card V + 1) (Nat.card V + G.edgeSet.ncard)`. -/
theorem IsSuperEdgeMagicTotalWith.bijOn_inr [Finite V] [Finite G.edgeSet]
    {f : V ⊕ G.edgeSet → ℕ} {c : ℕ} (hf : G.IsSuperEdgeMagicTotalWith f c) :
    Set.BijOn (fun e ↦ f (Sum.inr e)) Set.univ
      (Set.Icc (Nat.card V + 1) (Nat.card V + G.edgeSet.ncard)) := by
  let _ := Fintype.ofFinite V
  simpa only [Function.comp_def, Nat.card_eq_fintype_card] using
    IsSuperEdgeMagicLabeling.bijOn_edge hf.2

/-- A total labeling `f : V ⊕ G.edgeSet → ℕ` is **super edge-magic total** if it is super
edge-magic total with some magic constant `c`. -/
@[expose]
def IsSuperEdgeMagicTotalLabeling (G : SimpleGraph V) [Finite V] [Finite G.edgeSet]
    (f : V ⊕ G.edgeSet → ℕ) : Prop :=
  ∃ c : ℕ, G.IsSuperEdgeMagicTotalWith f c

lemma isSuperEdgeMagicTotalLabeling_def (G : SimpleGraph V) [Finite V] [Finite G.edgeSet]
    (f : V ⊕ G.edgeSet → ℕ) :
    G.IsSuperEdgeMagicTotalLabeling f = ∃ c : ℕ, G.IsSuperEdgeMagicTotalWith f c := rfl

@[simp, grind =]
lemma isSuperEdgeMagicTotalLabeling_iff [Finite V] [Finite G.edgeSet] {f : V ⊕ G.edgeSet → ℕ} :
    G.IsSuperEdgeMagicTotalLabeling f ↔ ∃ c : ℕ, G.IsSuperEdgeMagicTotalWith f c := Iff.rfl

lemma IsSuperEdgeMagicTotalLabeling.isEdgeMagicTotalLabeling [Finite V] [Finite G.edgeSet]
    {f : V ⊕ G.edgeSet → ℕ} (hf : G.IsSuperEdgeMagicTotalLabeling f) :
    G.IsEdgeMagicTotalLabeling f := let ⟨c, hc⟩ := hf; ⟨c, hc.isEdgeMagicTotalWith⟩

/-- A finite simple graph `G` is **super edge-magic total** if it admits a super edge-magic total
labeling. -/
@[expose]
def IsSuperEdgeMagicTotal (G : SimpleGraph V) [Finite V] [Finite G.edgeSet] : Prop :=
  ∃ f : V ⊕ G.edgeSet → ℕ, G.IsSuperEdgeMagicTotalLabeling f

lemma isSuperEdgeMagicTotal_def (G : SimpleGraph V) [Finite V] [Finite G.edgeSet] :
    G.IsSuperEdgeMagicTotal = ∃ f : V ⊕ G.edgeSet → ℕ, G.IsSuperEdgeMagicTotalLabeling f := rfl

@[simp, grind =]
lemma isSuperEdgeMagicTotal_iff [Finite V] [Finite G.edgeSet] :
    G.IsSuperEdgeMagicTotal ↔ ∃ f : V ⊕ G.edgeSet → ℕ, G.IsSuperEdgeMagicTotalLabeling f := Iff.rfl

/-- Every super edge-magic total graph is edge-magic total. -/
theorem IsSuperEdgeMagicTotal.isEdgeMagicTotal [Finite V] [Finite G.edgeSet]
    (h : G.IsSuperEdgeMagicTotal) : G.IsEdgeMagicTotal :=
  let ⟨f, hf⟩ := isSuperEdgeMagicTotal_iff.mp h
  isEdgeMagicTotal_iff.mpr ⟨f, hf.isEdgeMagicTotalLabeling⟩

/-- The **edge-magic total strength** $\mathrm{em}(G) \in \mathbb{N} \cup \{\infty\}$, equal to
`⊤` when `G` has no edges or is not edge-magic total. -/
@[expose]
noncomputable def edgeMagicTotalStrength (G : SimpleGraph V) [Finite V] [Finite G.edgeSet] : ℕ∞ :=
  ⨅ x : {c : ℕ // G.edgeSet.Nonempty ∧ ∃ f, G.IsEdgeMagicTotalWith f c}, (x.val : ℕ∞)

lemma edgeMagicTotalStrength_def (G : SimpleGraph V) [Finite V] [Finite G.edgeSet] :
    G.edgeMagicTotalStrength =
      ⨅ x : {c : ℕ // G.edgeSet.Nonempty ∧ ∃ f, G.IsEdgeMagicTotalWith f c}, (x.val : ℕ∞) := rfl

/-- The **super edge-magic total strength** $\mathrm{sm}(G) \in \mathbb{N} \cup \{\infty\}$, equal
to `⊤` when `G` has no edges or is not super edge-magic total. -/
@[expose]
noncomputable def superEdgeMagicTotalStrength (G : SimpleGraph V) [Finite V] [Finite G.edgeSet] :
    ℕ∞ :=
  ⨅ x : {c : ℕ // G.edgeSet.Nonempty ∧ ∃ f, G.IsSuperEdgeMagicTotalWith f c}, (x.val : ℕ∞)

lemma superEdgeMagicTotalStrength_def (G : SimpleGraph V) [Finite V] [Finite G.edgeSet] :
    G.superEdgeMagicTotalStrength =
      ⨅ x : {c : ℕ // G.edgeSet.Nonempty ∧ ∃ f, G.IsSuperEdgeMagicTotalWith f c}, (x.val : ℕ∞) :=
  rfl

/-- An edge-magic total labeling with constant `c` on a non-edgeless graph bounds
`G.edgeMagicTotalStrength` from above. -/
theorem edgeMagicTotalStrength_le_of_isEdgeMagicTotalWith [Finite V] [Finite G.edgeSet]
    {f : V ⊕ G.edgeSet → ℕ} {c : ℕ} (hne : G.edgeSet.Nonempty)
    (hf : G.IsEdgeMagicTotalWith f c) : G.edgeMagicTotalStrength ≤ (c : ℕ∞) :=
  iInf_le (fun x : {k : ℕ // G.edgeSet.Nonempty ∧ ∃ g, G.IsEdgeMagicTotalWith g k} ↦ (x.val : ℕ∞))
    ⟨c, hne, f, hf⟩

/-- A super edge-magic total labeling with constant `c` on a non-edgeless graph bounds
`G.superEdgeMagicTotalStrength` from above. -/
theorem superEdgeMagicTotalStrength_le_of_isSuperEdgeMagicTotalWith [Finite V] [Finite G.edgeSet]
    {f : V ⊕ G.edgeSet → ℕ} {c : ℕ} (hne : G.edgeSet.Nonempty)
    (hf : G.IsSuperEdgeMagicTotalWith f c) : G.superEdgeMagicTotalStrength ≤ (c : ℕ∞) :=
  iInf_le (fun x : {k : ℕ // G.edgeSet.Nonempty ∧ ∃ g, G.IsSuperEdgeMagicTotalWith g k} ↦
    (x.val : ℕ∞)) ⟨c, hne, f, hf⟩

/-- Lower-bound characterization of `G.edgeMagicTotalStrength`. -/
theorem le_edgeMagicTotalStrength_iff [Finite V] [Finite G.edgeSet] {k : ℕ∞} :
    k ≤ G.edgeMagicTotalStrength ↔
      G.edgeSet.Nonempty → ∀ f c, G.IsEdgeMagicTotalWith f c → k ≤ (c : ℕ∞) := by
  rw [edgeMagicTotalStrength_def, le_iInf_iff]
  exact ⟨fun h hne f c hf ↦ h ⟨c, hne, f, hf⟩, fun h ⟨c, hne, f, hf⟩ ↦ h hne f c hf⟩

/-- Lower-bound characterization of `G.superEdgeMagicTotalStrength`. -/
theorem le_superEdgeMagicTotalStrength_iff [Finite V] [Finite G.edgeSet] {k : ℕ∞} :
    k ≤ G.superEdgeMagicTotalStrength ↔
      G.edgeSet.Nonempty → ∀ f c, G.IsSuperEdgeMagicTotalWith f c → k ≤ (c : ℕ∞) := by
  rw [superEdgeMagicTotalStrength_def, le_iInf_iff]
  exact ⟨fun h hne f c hf ↦ h ⟨c, hne, f, hf⟩, fun h ⟨c, hne, f, hf⟩ ↦ h hne f c hf⟩

/-- `G.edgeMagicTotalStrength < ⊤` iff `G` has at least one edge and is edge-magic total. -/
theorem edgeMagicTotalStrength_lt_top_iff [Finite V] [Finite G.edgeSet] :
    G.edgeMagicTotalStrength < ⊤ ↔ G.edgeSet.Nonempty ∧ G.IsEdgeMagicTotal := by
  refine ⟨fun hlt ↦ ?_, fun ⟨hne, f, c, hf⟩ ↦
    lt_of_le_of_lt (edgeMagicTotalStrength_le_of_isEdgeMagicTotalWith hne hf)
      (ENat.natCast_lt_top c)⟩
  by_contra hneg
  exact hlt.ne (eq_top_iff.mpr (le_edgeMagicTotalStrength_iff.mpr
    fun hne f c hf ↦ absurd ⟨hne, f, c, hf⟩ hneg))

/-- `G.edgeMagicTotalStrength = ⊤` iff `G` has no edges or is not edge-magic total. -/
theorem edgeMagicTotalStrength_eq_top_iff [Finite V] [Finite G.edgeSet] :
    G.edgeMagicTotalStrength = ⊤ ↔ ¬(G.edgeSet.Nonempty ∧ G.IsEdgeMagicTotal) := by
  rw [← not_ne_iff, ← lt_top_iff_ne_top, edgeMagicTotalStrength_lt_top_iff]

/-- `G.superEdgeMagicTotalStrength < ⊤` iff `G` has at least one edge and is super edge-magic
total. -/
theorem superEdgeMagicTotalStrength_lt_top_iff [Finite V] [Finite G.edgeSet] :
    G.superEdgeMagicTotalStrength < ⊤ ↔ G.edgeSet.Nonempty ∧ G.IsSuperEdgeMagicTotal := by
  refine ⟨fun hlt ↦ ?_, fun ⟨hne, f, c, hf⟩ ↦
    lt_of_le_of_lt (superEdgeMagicTotalStrength_le_of_isSuperEdgeMagicTotalWith hne hf)
      (ENat.natCast_lt_top c)⟩
  by_contra hneg
  exact hlt.ne (eq_top_iff.mpr (le_superEdgeMagicTotalStrength_iff.mpr
    fun hne f c hf ↦ absurd ⟨hne, f, c, hf⟩ hneg))

/-- `G.superEdgeMagicTotalStrength = ⊤` iff `G` has no edges or is not super edge-magic total. -/
theorem superEdgeMagicTotalStrength_eq_top_iff [Finite V] [Finite G.edgeSet] :
    G.superEdgeMagicTotalStrength = ⊤ ↔ ¬(G.edgeSet.Nonempty ∧ G.IsSuperEdgeMagicTotal) := by
  rw [← not_ne_iff, ← lt_top_iff_ne_top, superEdgeMagicTotalStrength_lt_top_iff]

/-- Every non-edgeless edge-magic total graph admits an optimal labeling attaining
`G.edgeMagicTotalStrength`. -/
theorem exists_isEdgeMagicTotalWith_eq [Finite V] [Finite G.edgeSet]
    (hne : G.edgeSet.Nonempty) (h : G.IsEdgeMagicTotal) :
    ∃ f c, G.IsEdgeMagicTotalWith f c ∧ (c : ℕ∞) = G.edgeMagicTotalStrength := by
  let S : Set ℕ := {c : ℕ | ∃ f, G.IsEdgeMagicTotalWith f c}
  have hneS : S.Nonempty := let ⟨f, c, hf⟩ := h; ⟨c, f, hf⟩
  obtain ⟨f, hf⟩ := Nat.sInf_mem hneS
  refine ⟨f, sInf S, hf, le_antisymm ?_ (edgeMagicTotalStrength_le_of_isEdgeMagicTotalWith hne hf)⟩
  rw [le_edgeMagicTotalStrength_iff]
  exact fun _ g c hg ↦ Nat.cast_le.mpr (Nat.sInf_le ⟨g, hg⟩)

/-- Every non-edgeless super edge-magic total graph admits an optimal labeling attaining
`G.superEdgeMagicTotalStrength`. -/
theorem exists_isSuperEdgeMagicTotalWith_eq [Finite V] [Finite G.edgeSet]
    (hne : G.edgeSet.Nonempty) (h : G.IsSuperEdgeMagicTotal) :
    ∃ f c, G.IsSuperEdgeMagicTotalWith f c ∧ (c : ℕ∞) = G.superEdgeMagicTotalStrength := by
  let S : Set ℕ := {c : ℕ | ∃ f, G.IsSuperEdgeMagicTotalWith f c}
  have hneS : S.Nonempty := let ⟨f, c, hf⟩ := h; ⟨c, f, hf⟩
  obtain ⟨f, hf⟩ := Nat.sInf_mem hneS
  refine ⟨f, sInf S, hf,
    le_antisymm ?_ (superEdgeMagicTotalStrength_le_of_isSuperEdgeMagicTotalWith hne hf)⟩
  rw [le_superEdgeMagicTotalStrength_iff]
  exact fun _ g c hg ↦ Nat.cast_le.mpr (Nat.sInf_le ⟨g, hg⟩)

/-- Every super edge-magic total labeling is edge-magic total, so `em(G) ≤ sm(G)`. -/
theorem edgeMagicTotalStrength_le_superEdgeMagicTotalStrength [Finite V] [Finite G.edgeSet] :
    G.edgeMagicTotalStrength ≤ G.superEdgeMagicTotalStrength := by
  rw [le_superEdgeMagicTotalStrength_iff]
  exact fun hne _ _ hf ↦ edgeMagicTotalStrength_le_of_isEdgeMagicTotalWith hne
    hf.isEdgeMagicTotalWith

end EdgeMagicDefs

section IsoInvariance

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma Iso.edgeSet_nonempty_iff (φ : G ≃g H) :
    G.edgeSet.Nonempty ↔ H.edgeSet.Nonempty :=
  ⟨fun ⟨e, he⟩ ↦ ⟨(φ.mapEdgeSet ⟨e, he⟩).val, (φ.mapEdgeSet ⟨e, he⟩).property⟩,
    fun ⟨e, he⟩ ↦ ⟨(φ.mapEdgeSet.symm ⟨e, he⟩).val, (φ.mapEdgeSet.symm ⟨e, he⟩).property⟩⟩

private lemma isEdgeMagicTotal_iff_isEdgeMagic [Fintype V] [Finite G.edgeSet] :
    G.IsEdgeMagicTotal ↔ G.IsEdgeMagic := by
  rw [isEdgeMagicTotal_iff, isEdgeMagic_iff]
  refine exists_congr fun f ↦ exists_congr fun c ↦ ?_
  rw [isEdgeMagicTotalWith_iff, isEdgeMagicLabeling_iff, isBijectiveTotalLabeling_iff,
    Nat.card_eq_fintype_card]

private lemma isSuperEdgeMagicTotal_iff_isSuperEdgeMagic [Fintype V] [Finite G.edgeSet] :
    G.IsSuperEdgeMagicTotal ↔ G.IsSuperEdgeMagic := by
  rw [isSuperEdgeMagicTotal_iff, isSuperEdgeMagic_iff]
  refine exists_congr fun f ↦ exists_congr fun c ↦ ?_
  rw [isSuperEdgeMagicTotalWith_iff, isSuperEdgeMagicLabeling_iff, isEdgeMagicTotalWith_iff,
    isBijectiveTotalLabeling_iff, isEdgeMagicLabeling_iff, Nat.card_eq_fintype_card]

/-- Graph isomorphisms preserve `SimpleGraph.IsEdgeMagicTotalWith` under pullback. -/
theorem Iso.isEdgeMagicTotalWith_pullback_iff [Finite V] [Finite G.edgeSet]
    [Finite W] [Finite H.edgeSet] (φ : G ≃g H) (f : W ⊕ H.edgeSet → ℕ) (c : ℕ) :
    G.IsEdgeMagicTotalWith (f ∘ Sum.map φ φ.mapEdgeSet) c ↔ H.IsEdgeMagicTotalWith f c := by
  rw [IsEdgeMagicTotalWith, IsEdgeMagicTotalWith, φ.isBijectiveTotalLabeling_pullback_iff f]
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  exact and_congr_right fun _ ↦ φ.isEdgeMagicLabeling_iff f c

/-- Graph isomorphisms preserve `SimpleGraph.IsEdgeMagicTotalLabeling` under pullback. -/
theorem Iso.isEdgeMagicTotalLabeling_pullback_iff [Finite V] [Finite G.edgeSet]
    [Finite W] [Finite H.edgeSet] (φ : G ≃g H) (f : W ⊕ H.edgeSet → ℕ) :
    G.IsEdgeMagicTotalLabeling (f ∘ Sum.map φ φ.mapEdgeSet) ↔ H.IsEdgeMagicTotalLabeling f :=
  exists_congr fun c ↦ φ.isEdgeMagicTotalWith_pullback_iff f c

/-- Graph isomorphisms preserve `SimpleGraph.IsEdgeMagicTotal`. -/
theorem Iso.isEdgeMagicTotal_iff [Finite V] [Finite G.edgeSet]
    [Finite W] [Finite H.edgeSet] (φ : G ≃g H) : G.IsEdgeMagicTotal ↔ H.IsEdgeMagicTotal := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  rw [isEdgeMagicTotal_iff_isEdgeMagic, isEdgeMagicTotal_iff_isEdgeMagic]
  exact φ.isEdgeMagic_iff

/-- Graph isomorphisms preserve `SimpleGraph.IsSuperEdgeMagicTotalWith` under pullback. -/
theorem Iso.isSuperEdgeMagicTotalWith_pullback_iff [Finite V] [Finite G.edgeSet]
    [Finite W] [Finite H.edgeSet] (φ : G ≃g H) (f : W ⊕ H.edgeSet → ℕ) (c : ℕ) :
    G.IsSuperEdgeMagicTotalWith (f ∘ Sum.map φ φ.mapEdgeSet) c ↔
      H.IsSuperEdgeMagicTotalWith f c := by
  rw [IsSuperEdgeMagicTotalWith, IsSuperEdgeMagicTotalWith,
    φ.isBijectiveTotalLabeling_pullback_iff f]
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  exact and_congr_right fun _ ↦ φ.isSuperEdgeMagicLabeling_iff f c

/-- Graph isomorphisms preserve `SimpleGraph.IsSuperEdgeMagicTotalLabeling` under pullback. -/
theorem Iso.isSuperEdgeMagicTotalLabeling_pullback_iff [Finite V] [Finite G.edgeSet]
    [Finite W] [Finite H.edgeSet] (φ : G ≃g H) (f : W ⊕ H.edgeSet → ℕ) :
    G.IsSuperEdgeMagicTotalLabeling (f ∘ Sum.map φ φ.mapEdgeSet) ↔
      H.IsSuperEdgeMagicTotalLabeling f :=
  exists_congr fun c ↦ φ.isSuperEdgeMagicTotalWith_pullback_iff f c

/-- Graph isomorphisms preserve `SimpleGraph.IsSuperEdgeMagicTotal`. -/
theorem Iso.isSuperEdgeMagicTotal_iff [Finite V] [Finite G.edgeSet]
    [Finite W] [Finite H.edgeSet] (φ : G ≃g H) :
    G.IsSuperEdgeMagicTotal ↔ H.IsSuperEdgeMagicTotal := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  rw [isSuperEdgeMagicTotal_iff_isSuperEdgeMagic, isSuperEdgeMagicTotal_iff_isSuperEdgeMagic]
  exact φ.isSuperEdgeMagic_iff

/-- Graph isomorphisms preserve `edgeMagicTotalStrength`. -/
theorem Iso.edgeMagicTotalStrength_eq [Finite V] [Finite G.edgeSet]
    [Finite W] [Finite H.edgeSet] (φ : G ≃g H) :
    G.edgeMagicTotalStrength = H.edgeMagicTotalStrength := by
  refine le_antisymm ?_ ?_
  · rw [le_edgeMagicTotalStrength_iff]
    exact fun hneH f c hf ↦ edgeMagicTotalStrength_le_of_isEdgeMagicTotalWith
      (φ.edgeSet_nonempty_iff.mpr hneH) ((φ.isEdgeMagicTotalWith_pullback_iff f c).mpr hf)
  · rw [le_edgeMagicTotalStrength_iff]
    exact fun hneG f c hf ↦ edgeMagicTotalStrength_le_of_isEdgeMagicTotalWith
      (φ.edgeSet_nonempty_iff.mp hneG) ((φ.symm.isEdgeMagicTotalWith_pullback_iff f c).mpr hf)

/-- Graph isomorphisms preserve `superEdgeMagicTotalStrength`. -/
theorem Iso.superEdgeMagicTotalStrength_eq [Finite V] [Finite G.edgeSet]
    [Finite W] [Finite H.edgeSet] (φ : G ≃g H) :
    G.superEdgeMagicTotalStrength = H.superEdgeMagicTotalStrength := by
  refine le_antisymm ?_ ?_
  · rw [le_superEdgeMagicTotalStrength_iff]
    exact fun hneH f c hf ↦ superEdgeMagicTotalStrength_le_of_isSuperEdgeMagicTotalWith
      (φ.edgeSet_nonempty_iff.mpr hneH) ((φ.isSuperEdgeMagicTotalWith_pullback_iff f c).mpr hf)
  · rw [le_superEdgeMagicTotalStrength_iff]
    exact fun hneG f c hf ↦ superEdgeMagicTotalStrength_le_of_isSuperEdgeMagicTotalWith
      (φ.edgeSet_nonempty_iff.mp hneG) ((φ.symm.isSuperEdgeMagicTotalWith_pullback_iff f c).mpr hf)

end IsoInvariance

/-! ### 2. Consecutive Edge-Sum Characterization -/

section ConsecutiveCharacterization

variable {V : Type*} {G : SimpleGraph V}

/-- **Figueroa-Centeno--Ichishima--Muntaner-Batle extension**: if `fV` bijects `V` onto
`{1, ..., Nat.card V}` and `e ↦ edgeVertexSum fV e.1` bijects `G.edgeSet` onto
`{s, ..., s + G.edgeSet.ncard - 1}`, then `G.superEdgeMagicExtend fV s` is a super edge-magic total
labeling with magic constant `Nat.card V + G.edgeSet.ncard + s`. -/
theorem isSuperEdgeMagicTotalWith_superEdgeMagicExtend [Finite V] [Finite G.edgeSet]
    {fV : V → ℕ} {s : ℕ} (hfV : Set.BijOn fV Set.univ (Set.Icc 1 (Nat.card V)))
    (hs : Set.BijOn (fun e : G.edgeSet ↦ edgeVertexSum fV e.val) Set.univ
      (Set.Ico s (s + G.edgeSet.ncard))) :
    G.IsSuperEdgeMagicTotalWith (G.superEdgeMagicExtend fV s)
      (Nat.card V + G.edgeSet.ncard + s) := by
  let _ := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at hfV ⊢
  have h := G.isSuperEdgeMagicLabeling_superEdgeMagicExtend hfV hs
  exact ⟨h.1.isBijectiveTotalLabeling, h⟩

/-- Every super edge-magic total labeling `f` with constant `c` on a non-edgeless graph arises
via `superEdgeMagicExtend` with consecutive edge vertex sums starting at
`s = c - Nat.card V - G.edgeSet.ncard`. -/
theorem IsSuperEdgeMagicTotalWith.exists_bijOn_consecutive [Finite V] [Finite G.edgeSet]
    {f : V ⊕ G.edgeSet → ℕ} {c : ℕ} (hf : G.IsSuperEdgeMagicTotalWith f c)
    (hne : G.edgeSet.Nonempty) :
    ∃ s : ℕ, c = Nat.card V + G.edgeSet.ncard + s ∧
      Set.BijOn (fun v ↦ f (Sum.inl v)) Set.univ (Set.Icc 1 (Nat.card V)) ∧
      Set.BijOn (fun e : G.edgeSet ↦ edgeVertexSum (fun v ↦ f (Sum.inl v)) e.val) Set.univ
        (Set.Ico s (s + G.edgeSet.ncard)) := by
  let _ := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  exact IsSuperEdgeMagicLabeling.exists_bijOn_consecutive hne hf.2

/-- **Consecutive edge-sum criterion**: a finite simple graph `G` is super edge-magic total iff
there exist a bijection `fV : V → {1, ..., Nat.card V}` and `s : ℕ` such that `edgeVertexSum fV`
bijects `G.edgeSet` onto `Set.Ico s (s + G.edgeSet.ncard)`. -/
theorem isSuperEdgeMagicTotal_iff_exists_bijOn_consecutive [Finite V] [Finite G.edgeSet] :
    G.IsSuperEdgeMagicTotal ↔
      ∃ (fV : V → ℕ) (s : ℕ),
        Set.BijOn fV Set.univ (Set.Icc 1 (Nat.card V)) ∧
        Set.BijOn (fun e : G.edgeSet ↦ edgeVertexSum fV e.val) Set.univ
          (Set.Ico s (s + G.edgeSet.ncard)) := by
  constructor
  · intro h
    obtain ⟨f, hf0⟩ := isSuperEdgeMagicTotal_iff.mp h
    obtain ⟨c, hf⟩ := isSuperEdgeMagicTotalLabeling_iff.mp hf0
    by_cases hne : G.edgeSet.Nonempty
    · obtain ⟨s, _, hfV, hs⟩ := hf.exists_bijOn_consecutive hne
      exact ⟨fun v ↦ f (Sum.inl v), s, hfV, hs⟩
    · have h0 : G.edgeSet.ncard = 0 := by
        rw [Set.not_nonempty_iff_eq_empty] at hne; simp [hne]
      refine ⟨fun v ↦ f (Sum.inl v), 0, hf.bijOn_inl, ?_⟩
      have hempty : IsEmpty G.edgeSet := by
        rw [Set.not_nonempty_iff_eq_empty] at hne; rw [hne]; exact Set.isEmpty_coe_sort.mpr rfl
      rw [h0, add_zero, Set.Ico_self]
      exact ⟨fun e _ ↦ hempty.elim e, fun e₁ _ ↦ hempty.elim e₁, fun _ hx ↦ hx.elim⟩
  · rintro ⟨fV, s, hfV, hs⟩
    exact isSuperEdgeMagicTotal_iff.mpr ⟨G.superEdgeMagicExtend fV s,
      Nat.card V + G.edgeSet.ncard + s, isSuperEdgeMagicTotalWith_superEdgeMagicExtend hfV hs⟩

/-- Equivalence of `IsLeast` between magic constants and consecutive start values `s`. -/
theorem isLeast_superEdgeMagicTotalWith_iff_consecutive [Finite V] [Finite G.edgeSet]
    (hne : G.edgeSet.Nonempty) (s : ℕ) :
    IsLeast {k : ℕ | ∃ f, G.IsSuperEdgeMagicTotalWith f k}
        (Nat.card V + G.edgeSet.ncard + s) ↔
      IsLeast
        {t : ℕ | ∃ fV : V → ℕ, Set.BijOn fV Set.univ (Set.Icc 1 (Nat.card V)) ∧
          Set.BijOn (fun e : G.edgeSet ↦ edgeVertexSum fV e.val) Set.univ
            (Set.Ico t (t + G.edgeSet.ncard))} s := by
  constructor
  · rintro ⟨⟨f, hf⟩, hmin⟩
    obtain ⟨t, ht, hfV, hbt⟩ := hf.exists_bijOn_consecutive hne
    have hts : t = s := by omega
    subst hts
    refine ⟨⟨fun v ↦ f (Sum.inl v), hfV, hbt⟩, fun t' ⟨fV', hfV', hbt'⟩ ↦ ?_⟩
    have hle := hmin ⟨G.superEdgeMagicExtend fV' t',
      isSuperEdgeMagicTotalWith_superEdgeMagicExtend hfV' hbt'⟩
    omega
  · rintro ⟨⟨fV, hfV, hbs⟩, hmin⟩
    refine ⟨⟨G.superEdgeMagicExtend fV s, isSuperEdgeMagicTotalWith_superEdgeMagicExtend hfV hbs⟩,
      fun k ⟨f, hf⟩ ↦ ?_⟩
    obtain ⟨t, rfl, _, hbt⟩ := hf.exists_bijOn_consecutive hne
    have hle := hmin ⟨fun v ↦ f (Sum.inl v), hf.bijOn_inl, hbt⟩
    omega

/-- If `c` is the least magic constant of a super edge-magic total labeling of a non-edgeless
graph `G`, then `G.superEdgeMagicTotalStrength = c`. -/
theorem superEdgeMagicTotalStrength_eq_of_isLeast [Finite V] [Finite G.edgeSet]
    (hne : G.edgeSet.Nonempty) {c : ℕ}
    (hc : IsLeast {k : ℕ | ∃ f, G.IsSuperEdgeMagicTotalWith f k} c) :
    G.superEdgeMagicTotalStrength = (c : ℕ∞) := by
  obtain ⟨⟨f, hf⟩, hmin⟩ := hc
  refine le_antisymm (superEdgeMagicTotalStrength_le_of_isSuperEdgeMagicTotalWith hne hf) ?_
  rw [le_superEdgeMagicTotalStrength_iff]
  exact fun _ g k hg ↦ Nat.cast_le.mpr (hmin ⟨g, hg⟩)

/-- If `s` is the least starting integer for a consecutive edge-sum vertex bijection of a
non-edgeless graph `G`, then `G.superEdgeMagicTotalStrength = Nat.card V + G.edgeSet.ncard + s`. -/
theorem superEdgeMagicTotalStrength_eq_of_consecutive [Finite V] [Finite G.edgeSet]
    (hne : G.edgeSet.Nonempty) {s : ℕ}
    (hs : IsLeast
      {t : ℕ | ∃ fV : V → ℕ, Set.BijOn fV Set.univ (Set.Icc 1 (Nat.card V)) ∧
        Set.BijOn (fun e : G.edgeSet ↦ edgeVertexSum fV e.val) Set.univ
          (Set.Ico t (t + G.edgeSet.ncard))} s) :
    G.superEdgeMagicTotalStrength = ((Nat.card V + G.edgeSet.ncard + s : ℕ) : ℕ∞) :=
  superEdgeMagicTotalStrength_eq_of_isLeast hne
    ((isLeast_superEdgeMagicTotalWith_iff_consecutive hne s).mpr hs)

end ConsecutiveCharacterization

/-! ### 3. Degree-Sum Identity and Universal Strength Bounds -/

section DegreeSumAndBounds

variable {V : Type*} {G : SimpleGraph V}

private lemma two_mul_sum_Icc_one (n : ℕ) : 2 * ∑ k ∈ Finset.Icc 1 n, k = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]; ring

private lemma two_mul_sum_Icc_shift (p q : ℕ) :
    2 * ∑ k ∈ Finset.Icc (p + 1) (p + q), k = q * (2 * p + q + 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show p + (q + 1) = (p + q) + 1 by omega, Finset.sum_Icc_succ_top (by omega),
      mul_add, ih]; ring

/-- **Degree-sum identity** for edge-magic total labelings:
`∑ v, G.degree v * f (Sum.inl v) + ∑ e, f (Sum.inr e) = G.edgeFinset.card * c`. -/
theorem sum_degree_mul_add_sum_edge_eq_card_mul [Fintype V] [DecidableRel G.Adj]
    {f : V ⊕ G.edgeSet → ℕ} {c : ℕ} (hf : G.IsEdgeMagicTotalWith f c) :
    ∑ v : V, G.degree v * f (Sum.inl v) + ∑ e : G.edgeSet, f (Sum.inr e) =
      G.edgeFinset.card * c := by
  classical
  have hf' : G.IsEdgeMagicLabeling f c := by
    have hf2 := hf.2
    rwa [@Subsingleton.elim (Fintype V) _ (Fintype.ofFinite V) ‹Fintype V›] at hf2
  have hid := hf'.ncard_edgeSet_mul_valence_eq
  have hncard : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← G.edgeFinset_card]
  have hdeg : ∑ v : V, (G.neighborSet v).ncard * f (.inl v) =
      ∑ v : V, G.degree v * f (Sum.inl v) :=
    Finset.sum_congr rfl fun v _ ↦ by rw [G.ncard_neighborSet v]
  rw [hncard, hdeg, G.edgeLabelSum_eq_sum] at hid
  exact hid.symm

/-- **Super edge-magic degree-sum identity**:
`2 * ∑ v, G.degree v * f (Sum.inl v) + |E| * (2 * |V| + |E| + 1) = 2 * |E| * c`. -/
theorem two_mul_card_edgeFinset_mul_eq_of_isSuperEdgeMagicTotalWith [Fintype V]
    [DecidableRel G.Adj] {f : V ⊕ G.edgeSet → ℕ} {c : ℕ}
    (hf : G.IsSuperEdgeMagicTotalWith f c) :
    2 * ∑ v : V, G.degree v * f (Sum.inl v) +
        G.edgeFinset.card * (2 * Fintype.card V + G.edgeFinset.card + 1) =
      2 * G.edgeFinset.card * c := by
  have hid := sum_degree_mul_add_sum_edge_eq_card_mul hf.isEdgeMagicTotalWith
  have hinr := hf.bijOn_inr
  have hncard : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← G.edgeFinset_card]
  have hVcard : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  have hsum_e : ∑ e : G.edgeSet, f (Sum.inr e) =
      ∑ k ∈ Finset.Icc (Fintype.card V + 1) (Fintype.card V + G.edgeFinset.card), k := by
    refine Finset.sum_bij (fun e _ ↦ f (Sum.inr e)) (fun e _ ↦ ?_) (fun _ _ _ _ h ↦ ?_)
      (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
    · have he := hinr.mapsTo (Set.mem_univ e); rw [hVcard, hncard] at he
      exact Finset.mem_Icc.mpr he
    · exact hinr.injOn (Set.mem_univ _) (Set.mem_univ _) h
    · rw [Finset.mem_Icc, ← hVcard, ← hncard] at hk
      obtain ⟨e, _, he⟩ := hinr.surjOn hk; exact ⟨e, Finset.mem_univ e, he⟩
  have h2 := two_mul_sum_Icc_shift (Fintype.card V) G.edgeFinset.card
  rw [← hsum_e] at h2; linarith

/-- Universal lower bound `Nat.card V + G.edgeSet.ncard + 3 ≤ c` for any super edge-magic total
labeling on a non-edgeless graph. -/
theorem natCard_add_ncard_add_three_le_of_isSuperEdgeMagicTotalWith
    [Finite V] [Finite G.edgeSet] {f : V ⊕ G.edgeSet → ℕ} {c : ℕ}
    (hne : G.edgeSet.Nonempty) (hf : G.IsSuperEdgeMagicTotalWith f c) :
    Nat.card V + G.edgeSet.ncard + 3 ≤ c := by
  let _ := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  exact IsSuperEdgeMagicLabeling.valence_ge_card_add_ncard_add_three hne hf.2

/-- Universal upper bound `c ≤ 3 * Nat.card V` for any super edge-magic total labeling on a
non-edgeless graph. -/
theorem le_three_mul_natCard_of_isSuperEdgeMagicTotalWith
    [Finite V] [Finite G.edgeSet] {f : V ⊕ G.edgeSet → ℕ} {c : ℕ}
    (hne : G.edgeSet.Nonempty) (hf : G.IsSuperEdgeMagicTotalWith f c) :
    c ≤ 3 * Nat.card V := by
  let _ := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  exact IsSuperEdgeMagicLabeling.valence_le_three_mul_card hne hf.2

/-- Universal strength lower bound `Nat.card V + G.edgeSet.ncard + 3 ≤ sm(G)` whenever
`G.edgeSet.Nonempty`. -/
theorem natCard_add_ncard_add_three_le_superEdgeMagicTotalStrength
    [Finite V] [Finite G.edgeSet] (hne : G.edgeSet.Nonempty) :
    ((Nat.card V + G.edgeSet.ncard + 3 : ℕ) : ℕ∞) ≤ G.superEdgeMagicTotalStrength := by
  rw [le_superEdgeMagicTotalStrength_iff]
  exact fun _ _ _ hf ↦
    Nat.cast_le.mpr (natCard_add_ncard_add_three_le_of_isSuperEdgeMagicTotalWith hne hf)

/-- Universal strength upper bound `sm(G) ≤ 3 * Nat.card V` for any non-edgeless super edge-magic
total graph. -/
theorem IsSuperEdgeMagicTotal.superEdgeMagicTotalStrength_le_three_mul_natCard
    [Finite V] [Finite G.edgeSet] (h : G.IsSuperEdgeMagicTotal) (hne : G.edgeSet.Nonempty) :
    G.superEdgeMagicTotalStrength ≤ ((3 * Nat.card V : ℕ) : ℕ∞) := by
  obtain ⟨f, c, hf⟩ := h
  exact (superEdgeMagicTotalStrength_le_of_isSuperEdgeMagicTotalWith hne hf).trans
    (Nat.cast_le.mpr (le_three_mul_natCard_of_isSuperEdgeMagicTotalWith hne hf))

end DegreeSumAndBounds

/-! ### 4. Regular Graphs and Cycle Graphs -/

section RegularAndCycles

variable {V : Type*} {G : SimpleGraph V}

private lemma IsRegularOfDegree.edgeSet_nonempty [Fintype V] [DecidableRel G.Adj] [Nonempty V]
    {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 0 < r) : G.edgeSet.Nonempty := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hpos : 0 < G.degree v := by rw [hreg.degree_eq v]; exact hr
  obtain ⟨w, hvw⟩ := (G.degree_pos_iff_exists_adj v).mp hpos
  exact ⟨s(v, w), G.mem_edgeSet.mpr hvw⟩

/-- For any nonempty `r`-regular (`0 < r`) super edge-magic total graph `G`, every super
edge-magic total labeling `f` satisfies `2 * c = 4 * Nat.card V + G.edgeSet.ncard + 3`. -/
theorem IsRegularOfDegree.two_mul_eq_of_isSuperEdgeMagicTotalWith
    [Fintype V] [DecidableRel G.Adj] [Nonempty V] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (hr : 0 < r)
    {f : V ⊕ G.edgeSet → ℕ} {c : ℕ} (hf : G.IsSuperEdgeMagicTotalWith f c) :
    2 * c = 4 * Nat.card V + G.edgeSet.ncard + 3 := by
  have hne := hreg.edgeSet_nonempty hr
  have hq_pos : 0 < G.edgeFinset.card := Finset.card_pos.mpr (edgeFinset_nonempty.mpr
    (ne_bot_iff_exists_adj.mpr (by
      obtain ⟨e, he⟩ := hne
      induction e using Sym2.ind with | _ u v => exact ⟨u, v, G.mem_edgeSet.mp he⟩)))
  have hhand : Fintype.card V * r = 2 * G.edgeFinset.card := by
    have hs := G.sum_degrees_eq_twice_card_edges
    have hconst : ∑ v : V, G.degree v = Fintype.card V * r := by
      calc ∑ v : V, G.degree v = ∑ _v : V, r := Finset.sum_congr rfl fun v _ ↦ hreg.degree_eq v
        _ = Fintype.card V * r := by simp
    omega
  have hsum_v : 2 * ∑ v : V, f (Sum.inl v) = Fintype.card V * (Fintype.card V + 1) := by
    have hinl := hf.bijOn_inl
    have hV : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
    have hbij : ∑ v : V, f (Sum.inl v) = ∑ k ∈ Finset.Icc 1 (Fintype.card V), k := by
      refine Finset.sum_bij (fun v _ ↦ f (Sum.inl v)) (fun v _ ↦ ?_) (fun _ _ _ _ h ↦ ?_)
        (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
      · have hv := hinl.mapsTo (Set.mem_univ v); rw [hV] at hv; exact Finset.mem_Icc.mpr hv
      · exact hinl.injOn (Set.mem_univ _) (Set.mem_univ _) h
      · rw [Finset.mem_Icc, ← hV] at hk
        obtain ⟨v, _, hv⟩ := hinl.surjOn hk; exact ⟨v, Finset.mem_univ v, hv⟩
    rw [hbij, two_mul_sum_Icc_one]
  have hdeg_v : 2 * ∑ v : V, G.degree v * f (Sum.inl v) =
      G.edgeFinset.card * (2 * Fintype.card V + 2) := by
    calc 2 * ∑ v : V, G.degree v * f (Sum.inl v)
        = 2 * ∑ v : V, r * f (Sum.inl v) := by
          congr 1; refine Finset.sum_congr rfl fun v _ ↦ by rw [hreg.degree_eq v]
      _ = r * (2 * ∑ v : V, f (Sum.inl v)) := by rw [← Finset.mul_sum]; ring
      _ = (Fintype.card V * r) * (Fintype.card V + 1) := by rw [hsum_v]; ring
      _ = (2 * G.edgeFinset.card) * (Fintype.card V + 1) := by rw [hhand]
      _ = G.edgeFinset.card * (2 * Fintype.card V + 2) := by ring
  have hid := two_mul_card_edgeFinset_mul_eq_of_isSuperEdgeMagicTotalWith hf
  rw [hdeg_v] at hid
  have hmul : G.edgeFinset.card * (2 * c) =
      G.edgeFinset.card * (4 * Fintype.card V + G.edgeFinset.card + 3) := by linarith
  have hcancel := Nat.eq_of_mul_eq_mul_left hq_pos hmul
  have hV : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  have hE : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← G.edgeFinset_card]
  omega

/-- Every nonempty `r`-regular (`0 < r`) super edge-magic total graph has an odd number of edges. -/
theorem IsRegularOfDegree.odd_ncard_edgeSet_of_isSuperEdgeMagicTotal
    [Fintype V] [DecidableRel G.Adj] [Nonempty V] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (hr : 0 < r) (h : G.IsSuperEdgeMagicTotal) :
    Odd G.edgeSet.ncard := by
  obtain ⟨f, c, hf⟩ := h
  have h2 := hreg.two_mul_eq_of_isSuperEdgeMagicTotalWith hr hf
  refine ⟨c - 2 * Nat.card V - 2, ?_⟩
  omega

/-- Exact super edge-magic total strength of a nonempty `r`-regular (`0 < r`) super edge-magic
total graph: `(4 * Nat.card V + G.edgeSet.ncard + 3) / 2`. -/
theorem IsRegularOfDegree.superEdgeMagicTotalStrength_eq
    [Fintype V] [DecidableRel G.Adj] [Nonempty V] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (hr : 0 < r) (h : G.IsSuperEdgeMagicTotal) :
    G.superEdgeMagicTotalStrength =
      (((4 * Nat.card V + G.edgeSet.ncard + 3) / 2 : ℕ) : ℕ∞) := by
  have hne := hreg.edgeSet_nonempty hr
  obtain ⟨f, c, hf⟩ := h
  have h2 : c = (4 * Nat.card V + G.edgeSet.ncard + 3) / 2 := by
    have := hreg.two_mul_eq_of_isSuperEdgeMagicTotalWith hr hf; omega
  refine le_antisymm ?_ ?_
  · rw [← h2]; exact superEdgeMagicTotalStrength_le_of_isSuperEdgeMagicTotalWith hne hf
  · rw [le_superEdgeMagicTotalStrength_iff]
    intro _ g k hg
    have hk := hreg.two_mul_eq_of_isSuperEdgeMagicTotalWith hr hg
    exact Nat.cast_le.mpr (by omega)

private lemma cycleGraph_isRegularOfDegree_two {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsRegularOfDegree 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  intro v; exact cycleGraph_degree_three_le

private lemma cycleGraph_edgeSet_ncard {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).edgeSet.ncard = n := by
  have hhand := (cycleGraph n).sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : Fin n, (cycleGraph n).degree v = 2 * n := by
    calc ∑ v : Fin n, (cycleGraph n).degree v
        = ∑ _v : Fin n, 2 := Finset.sum_congr rfl fun v _ ↦ cycleGraph_isRegularOfDegree_two hn v
      _ = 2 * n := by simp [mul_comm]
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← (cycleGraph n).edgeFinset_card]; omega

/-- Explicit super edge-magic total labeling for odd cycles `cycleGraph n`. -/
@[expose]
noncomputable def cycleGraphOddLabeling (n : ℕ) :
    Fin n ⊕ (cycleGraph n).edgeSet → ℕ :=
  (cycleGraph n).superEdgeMagicExtend
    (fun i ↦ if i.val % 2 = 0 then i.val / 2 + 1 else n / 2 + 1 + (i.val + 1) / 2)
    (n / 2 + 2)

lemma cycleGraphOddLabeling_def (n : ℕ) :
    cycleGraphOddLabeling n =
      (cycleGraph n).superEdgeMagicExtend
        (fun i ↦ if i.val % 2 = 0 then i.val / 2 + 1 else n / 2 + 1 + (i.val + 1) / 2)
        (n / 2 + 2) := rfl

private lemma cycleGraph_edge_bijOn {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    Set.BijOn (fun i : Fin n ↦
        (⟨s(i, i + 1), (cycleGraph n).mem_edgeSet.mpr (TauCeti.cycleGraph_adj_add_one hn i)⟩ :
          (cycleGraph n).edgeSet))
      Set.univ Set.univ := by
  refine ⟨fun _ _ ↦ Set.mem_univ _, fun i _ j _ hij ↦ ?_, fun ⟨e, he⟩ _ ↦ ?_⟩
  · have hs : s(i, i + 1) = s(j, j + 1) := congrArg Subtype.val hij
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨rfl, _⟩ | ⟨h1, h2⟩
    · rfl
    · exfalso
      rw [h1] at h2
      have h11 : (1 : Fin n) + 1 = 0 := by
        calc (1 : Fin n) + 1 = j + (1 + 1) - j := (add_sub_cancel_left j _).symm
          _ = j + 1 + 1 - j := by rw [add_assoc]
          _ = j - j := by rw [h2]
          _ = 0 := sub_self j
      have hval := congrArg Fin.val h11
      simp only [Fin.val_add, Fin.val_one', Fin.val_zero] at hval
      rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : 1 + 1 < n)] at hval
      omega
  · induction e using Sym2.ind with | _ u v =>
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj
          ((cycleGraph n).mem_edgeSet.mp he) with rfl | rfl
      · exact ⟨u, Set.mem_univ _, rfl⟩
      · exact ⟨v, Set.mem_univ _, Subtype.ext Sym2.eq_swap⟩

/-- `cycleGraphOddLabeling n` is a super edge-magic total labeling of `cycleGraph n` with magic
constant `(5 * n + 3) / 2` whenever `3 ≤ n` and `Odd n`. -/
theorem isSuperEdgeMagicTotalWith_cycleGraphOddLabeling {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (cycleGraph n).IsSuperEdgeMagicTotalWith (cycleGraphOddLabeling n) ((5 * n + 3) / 2) := by
  obtain ⟨k, rfl⟩ := hodd
  have hk : 1 ≤ k := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  let fV : Fin (2 * k + 1) → ℕ :=
    fun i ↦ if i.val % 2 = 0 then i.val / 2 + 1 else k + 1 + (i.val + 1) / 2
  have hfV_eq : (fun i : Fin (2 * k + 1) ↦
      if i.val % 2 = 0 then i.val / 2 + 1 else (2 * k + 1) / 2 + 1 + (i.val + 1) / 2) = fV := by
    ext i; dsimp only [fV]; rw [hdiv]
  have hfV : Set.BijOn fV Set.univ (Set.Icc 1 (Nat.card (Fin (2 * k + 1)))) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    refine ⟨fun i _ ↦ ?_, fun i _ j _ hij ↦ ?_, fun m hm ↦ ?_⟩
    · have hi_lt := i.isLt; dsimp only [fV]; rw [Set.mem_Icc]
      split_ifs <;> exact ⟨by omega, by omega⟩
    · have hi_lt := i.isLt; have hj_lt := j.isLt; dsimp only [fV] at hij
      split_ifs at hij with hi hj <;> exact Fin.ext (by omega)
    · rw [Set.mem_Icc] at hm
      by_cases hm_le : m ≤ k + 1
      · refine ⟨⟨2 * (m - 1), by omega⟩, Set.mem_univ _, ?_⟩
        dsimp only [fV]; simp [Nat.mul_mod_right]; omega
      · refine ⟨⟨2 * (m - k - 2) + 1, by omega⟩, Set.mem_univ _, ?_⟩
        dsimp only [fV]; simp; omega
  have hsum : ∀ i : Fin (2 * k + 1), fV i + fV (i + 1) = k + 2 + (i + 1).val := by
    intro i
    have hval1 : (i + 1).val = (i.val + 1) % (2 * k + 1) := by
      simp [Fin.val_add]
    by_cases hlast : i.val = 2 * k
    · have hi1 : (i + 1).val = 0 := by rw [hval1, hlast]; simp
      dsimp only [fV]; rw [hlast, hi1]; simp
    · have hlt : i.val + 1 < 2 * k + 1 := by have := i.isLt; omega
      have hi1 : (i + 1).val = i.val + 1 := by rw [hval1, Nat.mod_eq_of_lt hlt]
      dsimp only [fV]; rw [hi1]; split_ifs <;> omega
  have hs : Set.BijOn (fun e : (cycleGraph (2 * k + 1)).edgeSet ↦ edgeVertexSum fV e.val)
      Set.univ (Set.Ico (k + 2) (k + 2 + (cycleGraph (2 * k + 1)).edgeSet.ncard)) := by
    rw [cycleGraph_edgeSet_ncard hn]
    refine ⟨fun e _ ↦ ?_, fun e₁ _ e₂ _ heq ↦ ?_, fun m hm ↦ ?_⟩
    · obtain ⟨i, _, rfl⟩ := (cycleGraph_edge_bijOn hn).surjOn (Set.mem_univ e)
      dsimp only; rw [edgeVertexSum_mk, hsum i, Set.mem_Ico]
      exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (i + 1).isLt _⟩
    · obtain ⟨i₁, _, rfl⟩ := (cycleGraph_edge_bijOn hn).surjOn (Set.mem_univ e₁)
      obtain ⟨i₂, _, rfl⟩ := (cycleGraph_edge_bijOn hn).surjOn (Set.mem_univ e₂)
      dsimp only at heq; rw [edgeVertexSum_mk, edgeVertexSum_mk, hsum i₁, hsum i₂] at heq
      have hval : (i₁ + 1).val = (i₂ + 1).val := by omega
      have hi : i₁ = i₂ := add_right_cancel (Fin.ext hval)
      subst hi; rfl
    · rw [Set.mem_Ico] at hm
      let t : Fin (2 * k + 1) := ⟨m - (k + 2), by omega⟩
      let i : Fin (2 * k + 1) := t - 1
      have hi : i + 1 = t := sub_add_cancel t 1
      refine ⟨⟨s(i, i + 1), (cycleGraph (2 * k + 1)).mem_edgeSet.mpr
        (TauCeti.cycleGraph_adj_add_one hn i)⟩, Set.mem_univ _, ?_⟩
      dsimp only; rw [edgeVertexSum_mk, hsum i, hi]; simp only [t]; omega
  have hres := isSuperEdgeMagicTotalWith_superEdgeMagicExtend hfV hs
  have hnc : Nat.card (Fin (2 * k + 1)) + (cycleGraph (2 * k + 1)).edgeSet.ncard + (k + 2) =
      (5 * (2 * k + 1) + 3) / 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, cycleGraph_edgeSet_ncard hn]; omega
  rw [hnc] at hres
  simpa only [cycleGraphOddLabeling_def, hdiv, hfV_eq] using hres

/-- Every odd cycle `cycleGraph n` (`3 ≤ n`) is super edge-magic total. -/
theorem isSuperEdgeMagicTotal_cycleGraph_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (cycleGraph n).IsSuperEdgeMagicTotal :=
  ⟨cycleGraphOddLabeling n, (5 * n + 3) / 2,
    isSuperEdgeMagicTotalWith_cycleGraphOddLabeling hn hodd⟩

/-- No even cycle `cycleGraph n` (`3 ≤ n`) is super edge-magic total. -/
theorem not_isSuperEdgeMagicTotal_cycleGraph_of_even {n : ℕ} (hn : 3 ≤ n) (heven : Even n) :
    ¬ (cycleGraph n).IsSuperEdgeMagicTotal := by
  intro h
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hodd := (cycleGraph_isRegularOfDegree_two hn).odd_ncard_edgeSet_of_isSuperEdgeMagicTotal
    (by decide) h
  rw [cycleGraph_edgeSet_ncard hn] at hodd
  exact (Nat.not_odd_iff_even.mpr heven) hodd

/-- A cycle `cycleGraph n` (`3 ≤ n`) is super edge-magic total iff `n` is odd. -/
theorem isSuperEdgeMagicTotal_cycleGraph_iff {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsSuperEdgeMagicTotal ↔ Odd n :=
  ⟨fun h ↦ by
      by_contra hnodd
      exact not_isSuperEdgeMagicTotal_cycleGraph_of_even hn (Nat.not_odd_iff_even.mp hnodd) h,
    fun hodd ↦ isSuperEdgeMagicTotal_cycleGraph_of_odd hn hodd⟩

/-- For odd `n ≥ 3`, the super edge-magic total strength of `cycleGraph n` equals
`(5 * n + 3) / 2`. -/
theorem superEdgeMagicTotalStrength_cycleGraph_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (cycleGraph n).superEdgeMagicTotalStrength = (((5 * n + 3) / 2 : ℕ) : ℕ∞) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have h := (cycleGraph_isRegularOfDegree_two hn).superEdgeMagicTotalStrength_eq (by decide)
    (isSuperEdgeMagicTotal_cycleGraph_of_odd hn hodd)
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, cycleGraph_edgeSet_ncard hn] at h
  convert h using 2; omega

end RegularAndCycles

/-! ### 5. Pendant Attachment Extension -/

section PendantExtension

variable {V : Type*} {G : SimpleGraph V}

private def attachSinglePendantLeaf [DecidableEq V] (a : V) (m : ℕ) (i : Fin m) :
    Σ v : V, Fin (if v = a then m else 0) :=
  ⟨a, Fin.cast (by simp) i⟩

private def attachSinglePendantEquiv [DecidableEq V] (a : V) (m : ℕ) :
    (Σ v : V, Fin (if v = a then m else 0)) ≃ Fin m where
  toFun p :=
    if h : p.1 = a then Fin.cast (by simp [h]) p.2
    else Fin.elim0 (Fin.cast (by simp [h]) p.2)
  invFun := attachSinglePendantLeaf a m
  left_inv := by
    rintro ⟨v, i⟩
    by_cases h : v = a
    · subst h; simp [attachSinglePendantLeaf]
    · exact Fin.elim0 (Fin.cast (by simp [h]) i)
  right_inv i := Fin.ext (by dsimp [attachSinglePendantLeaf]; simp)

private lemma attachSinglePendantEquiv_fst [DecidableEq V] (a : V) (m : ℕ)
    (p : Σ v : V, Fin (if v = a then m else 0)) : p.1 = a := by
  by_contra h; exact Fin.elim0 (Fin.cast (by simp [h]) p.2)

private lemma attachSinglePendant_edge_cases [DecidableEq V] {a : V} {m : ℕ}
    (e : (G.attachPendants (fun v ↦ if v = a then m else 0)).edgeSet) :
    (∃ g : G.edgeSet, e.val = g.val.map Sum.inl) ∨
      (∃ i : Fin m, e.val = s(Sum.inl a, Sum.inr (attachSinglePendantLeaf a m i))) := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with | _ x y =>
    have hadj : (G.attachPendants (fun v ↦ if v = a then m else 0)).Adj x y :=
      (G.attachPendants _).mem_edgeSet.mp he
    rcases x with u | p <;> rcases y with v | q
    · exact Or.inl ⟨⟨s(u, v), G.mem_edgeSet.mpr ((attachPendants_adj_inl_inl ..).mp hadj)⟩, rfl⟩
    · have hup : u = q.1 := (attachPendants_adj_inl_inr ..).mp hadj
      have hqa : q.1 = a := attachSinglePendantEquiv_fst a m q
      have hq : attachSinglePendantLeaf a m (attachSinglePendantEquiv a m q) = q :=
        (attachSinglePendantEquiv a m).left_inv q
      refine Or.inr ⟨attachSinglePendantEquiv a m q, ?_⟩
      dsimp only; rw [hup, hqa, hq]
    · have hvp : v = p.1 := (attachPendants_adj_inr_inl ..).mp hadj
      have hpa : p.1 = a := attachSinglePendantEquiv_fst a m p
      have hp : attachSinglePendantLeaf a m (attachSinglePendantEquiv a m p) = p :=
        (attachSinglePendantEquiv a m).left_inv p
      refine Or.inr ⟨attachSinglePendantEquiv a m p, ?_⟩
      dsimp only; rw [hvp, hpa, Sym2.eq_swap, hp]
    · exact absurd hadj ((attachPendants_adj_inr_inr ..).mp)

private lemma nonempty_edgeSet_of_connected_of_three_le_natCard [Finite V]
    (hConn : G.Connected) (hp : 3 ≤ Nat.card V) : G.edgeSet.Nonempty := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [← Nat.card_eq_fintype_card]; omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨p⟩ := hConn u v
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ w _ hadj _ => exact ⟨s(u, w), G.mem_edgeSet.mpr hadj⟩

/-- **Pendant-attachment extension theorem**: if `G` is a connected super edge-magic total
graph on at least `3` vertices with labeling `f` and magic constant `c`, the maximum edge vertex
sum under `f` equals `Nat.card V + t`, and `f (Sum.inl a) = t`, then attaching `m ≥ 1` pendant
vertices to `a` yields a super edge-magic total graph admitting a labeling with magic constant
`c + 2 * m`. -/
theorem IsSuperEdgeMagicTotalWith.attachPendants_single [DecidableEq V]
    [Finite V] [Finite G.edgeSet] {f : V ⊕ G.edgeSet → ℕ} {c t m : ℕ} {a : V}
    (hf : G.IsSuperEdgeMagicTotalWith f c) (hConn : G.Connected) (hp : 3 ≤ Nat.card V)
    (hmax : IsGreatest
      (Set.range fun e : G.edgeSet ↦ edgeVertexSum (fun v ↦ f (Sum.inl v)) e.val)
      (Nat.card V + t))
    (ha : f (Sum.inl a) = t) (hm : 1 ≤ m) :
    ∃ f', (G.attachPendants (fun v ↦ if v = a then m else 0)).IsSuperEdgeMagicTotalWith f'
      (c + 2 * m) := by
  classical
  let H := G.attachPendants (fun v ↦ if v = a then m else 0)
  let eNew := attachSinglePendantEquiv a m
  have hne : G.edgeSet.Nonempty := nonempty_edgeSet_of_connected_of_three_le_natCard hConn hp
  obtain ⟨s, hc_eq, hfV, hs⟩ := hf.exists_bijOn_consecutive hne
  let fV : V → ℕ := fun v ↦ f (Sum.inl v)
  have hq : 1 ≤ G.edgeSet.ncard :=
    Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite G.edgeSet)).mpr hne)
  have hsq : s + G.edgeSet.ncard = Nat.card V + t + 1 := by
    have hupper : Nat.card V + t ≤ s + G.edgeSet.ncard - 1 := by
      obtain ⟨e, he⟩ := hmax.1
      have he_mem := (hs.mapsTo (Set.mem_univ e)).2
      change edgeVertexSum fV e.val = Nat.card V + t at he
      change edgeVertexSum fV e.val < s + G.edgeSet.ncard at he_mem; omega
    have hlower : s + G.edgeSet.ncard - 1 ≤ Nat.card V + t := by
      obtain ⟨e, _, he⟩ := hs.surjOn
        (show s + G.edgeSet.ncard - 1 ∈ Set.Ico s (s + G.edgeSet.ncard) from ⟨by omega, by omega⟩)
      have hle := hmax.2 ⟨e, rfl⟩
      dsimp only at he hle; rw [he] at hle; omega
    omega
  have : Fintype V := Fintype.ofFinite V
  have hcardV_H : Nat.card (V ⊕ Σ v : V, Fin (if v = a then m else 0)) = Nat.card V + m := by
    rw [Nat.card_sum, Nat.card_congr eNew, Nat.card_fin]
  have hcardE_H : H.edgeSet.ncard = G.edgeSet.ncard + m := by
    have hfin := card_edgeFinset_attachPendants G (fun v ↦ if v = a then m else 0)
    have hsum : ∑ v : V, (if v = a then m else 0) = m := by simp
    rw [hsum] at hfin
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← H.edgeFinset_card, hfin,
      G.edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  let f'V : V ⊕ (Σ v : V, Fin (if v = a then m else 0)) → ℕ :=
    Sum.elim fV (fun p ↦ Nat.card V + 1 + (eNew p).val)
  have hf'V : Set.BijOn f'V Set.univ
      (Set.Icc 1 (Nat.card (V ⊕ Σ v : V, Fin (if v = a then m else 0)))) := by
    rw [hcardV_H]
    refine ⟨?_, ?_, ?_⟩
    · rintro (v | p) _
      · exact ⟨(hfV.mapsTo (Set.mem_univ v)).1,
          (hfV.mapsTo (Set.mem_univ v)).2.trans (Nat.le_add_right _ _)⟩
      · have hi := (eNew p).isLt; simp only [f'V, Sum.elim_inr, Set.mem_Icc]
        exact ⟨by omega, by omega⟩
    · rintro (v₁ | p₁) _ (v₂ | p₂) _ h
      · exact congrArg Sum.inl (hfV.injOn (Set.mem_univ v₁) (Set.mem_univ v₂) h)
      · have hv := (hfV.mapsTo (Set.mem_univ v₁)).2
        change fV v₁ = Nat.card V + 1 + (eNew p₂).val at h
        change fV v₁ ≤ Nat.card V at hv; omega
      · have hv := (hfV.mapsTo (Set.mem_univ v₂)).2
        change Nat.card V + 1 + (eNew p₁).val = fV v₂ at h
        change fV v₂ ≤ Nat.card V at hv; omega
      · simp only [f'V, Sum.elim_inr] at h
        exact congrArg Sum.inr (eNew.injective (Fin.ext (by omega)))
    · intro k hk; rw [Set.mem_Icc] at hk
      rcases le_or_gt k (Nat.card V) with hkp | hkp
      · obtain ⟨v, _, hv⟩ := hfV.surjOn ⟨hk.1, hkp⟩; exact ⟨Sum.inl v, Set.mem_univ _, hv⟩
      · let i : Fin m := ⟨k - (Nat.card V + 1), by omega⟩
        refine ⟨Sum.inr (eNew.symm i), Set.mem_univ _, ?_⟩
        simp only [f'V, Sum.elim_inr, Equiv.apply_symm_apply, i]; omega
  have hsum_old : ∀ g : G.edgeSet, edgeVertexSum f'V (g.val.map Sum.inl) = edgeVertexSum fV g.val :=
    fun g ↦ by rw [edgeVertexSum_map]; rfl
  have hsum_new : ∀ i : Fin m,
      edgeVertexSum f'V s(Sum.inl a, Sum.inr (attachSinglePendantLeaf a m i)) =
        s + G.edgeSet.ncard + i.val := fun i ↦ by
    simp only [edgeVertexSum_mk, f'V, Sum.elim_inl, Sum.elim_inr]
    have heq_e : eNew (attachSinglePendantLeaf a m i) = i :=
      (attachSinglePendantEquiv a m).right_inv i
    rw [heq_e]; have ha' : fV a = t := ha; omega
  have hs' : Set.BijOn (fun e : H.edgeSet ↦ edgeVertexSum f'V e.val) Set.univ
      (Set.Ico s (s + H.edgeSet.ncard)) := by
    rw [hcardE_H]
    refine ⟨fun e _ ↦ ?_, fun e₁ _ e₂ _ heq ↦ ?_, fun k hk ↦ ?_⟩
    · dsimp only
      rcases attachSinglePendant_edge_cases e with ⟨g, hg⟩ | ⟨i, hi⟩
      · have hm_mem := hs.mapsTo (Set.mem_univ g)
        rw [Set.mem_Ico] at hm_mem ⊢; rw [hg, hsum_old]
        change s ≤ edgeVertexSum fV g.val ∧ edgeVertexSum fV g.val < s + G.edgeSet.ncard at hm_mem
        omega
      · rw [hi, hsum_new, Set.mem_Ico]; have := i.isLt; omega
    · dsimp only at heq
      rcases attachSinglePendant_edge_cases e₁ with ⟨g₁, hg₁⟩ | ⟨i₁, hi₁⟩ <;>
        rcases attachSinglePendant_edge_cases e₂ with ⟨g₂, hg₂⟩ | ⟨i₂, hi₂⟩
      · rw [hg₁, hg₂, hsum_old, hsum_old] at heq
        exact Subtype.ext (by rw [hg₁, hg₂, hs.injOn (Set.mem_univ g₁) (Set.mem_univ g₂) heq])
      · have hm1 := (hs.mapsTo (Set.mem_univ g₁)).2
        rw [hg₁, hi₂, hsum_old, hsum_new] at heq
        change edgeVertexSum fV g₁.val < s + G.edgeSet.ncard at hm1; omega
      · have hm2 := (hs.mapsTo (Set.mem_univ g₂)).2
        rw [hi₁, hg₂, hsum_new, hsum_old] at heq
        change edgeVertexSum fV g₂.val < s + G.edgeSet.ncard at hm2; omega
      · rw [hi₁, hi₂, hsum_new, hsum_new] at heq
        exact Subtype.ext (by rw [hi₁, hi₂, show i₁ = i₂ from Fin.ext (by omega)])
    · rw [Set.mem_Ico] at hk
      rcases lt_or_ge k (s + G.edgeSet.ncard) with hlt | hge
      · obtain ⟨g, _, hg⟩ := hs.surjOn ⟨hk.1, hlt⟩
        have hadj : g.val.map Sum.inl ∈ H.edgeSet := by
          rcases g with ⟨e, he⟩
          induction e using Sym2.ind with | _ u v =>
            exact (attachPendants_adj_inl_inl G (fun v ↦ if v = a then m else 0) u v).mpr
              (G.mem_edgeSet.mp he)
        refine ⟨⟨g.val.map Sum.inl, hadj⟩, Set.mem_univ _, ?_⟩
        dsimp only; rw [hsum_old]; exact hg
      · let i : Fin m := ⟨k - (s + G.edgeSet.ncard), by omega⟩
        have hadj : H.Adj (Sum.inl a) (Sum.inr (attachSinglePendantLeaf a m i)) :=
          (attachPendants_adj_inl_inr G _ a _).mpr rfl
        refine ⟨⟨s(Sum.inl a, Sum.inr (attachSinglePendantLeaf a m i)),
          H.mem_edgeSet.mpr hadj⟩, Set.mem_univ _, ?_⟩
        dsimp only; rw [hsum_new i]; dsimp only [i]; omega
  refine ⟨H.superEdgeMagicExtend f'V s, ?_⟩
  have hres := isSuperEdgeMagicTotalWith_superEdgeMagicExtend hf'V hs'
  have hc_final :
      Nat.card (V ⊕ Σ v : V, Fin (if v = a then m else 0)) + H.edgeSet.ncard + s = c + 2 * m := by
    rw [hcardV_H, hcardE_H]; omega
  rwa [hc_final] at hres

end PendantExtension

/-! ### 6. Concrete `[Nontrivial]` and Sharpness Witnesses -/

section Witnesses

private def cycleGraphThreeIsoCompleteGraph : cycleGraph 3 ≃g completeGraph (Fin 3) where
  toEquiv := Equiv.refl (Fin 3)
  map_rel_iff' := by intro a b; fin_cases a <;> fin_cases b <;> decide

/-- The triangle `K_3` (`completeGraph (Fin 3)`) is super edge-magic total. -/
theorem isSuperEdgeMagicTotal_completeGraph_three :
    (completeGraph (Fin 3)).IsSuperEdgeMagicTotal :=
  (cycleGraphThreeIsoCompleteGraph.isSuperEdgeMagicTotal_iff).mp
    (isSuperEdgeMagicTotal_cycleGraph_of_odd (by decide) ⟨1, rfl⟩)

/-- The super edge-magic total strength of `K_3` is `9`. -/
theorem superEdgeMagicTotalStrength_completeGraph_three :
    (completeGraph (Fin 3)).superEdgeMagicTotalStrength = 9 := by
  have hodd : Odd 3 := ⟨1, rfl⟩
  rw [← cycleGraphThreeIsoCompleteGraph.superEdgeMagicTotalStrength_eq,
    superEdgeMagicTotalStrength_cycleGraph_of_odd (by decide) hodd]
  norm_num

/-- The 4-cycle `cycleGraph 4` is not super edge-magic total. -/
theorem not_isSuperEdgeMagicTotal_cycleGraph_four : ¬ (cycleGraph 4).IsSuperEdgeMagicTotal :=
  not_isSuperEdgeMagicTotal_cycleGraph_of_even (by decide) ⟨2, rfl⟩

/-- The super edge-magic total strength of `cycleGraph 4` is `⊤`. -/
theorem superEdgeMagicTotalStrength_cycleGraph_four :
    (cycleGraph 4).superEdgeMagicTotalStrength = ⊤ :=
  superEdgeMagicTotalStrength_eq_top_iff.mpr fun h ↦
    not_isSuperEdgeMagicTotal_cycleGraph_four h.2

/-- The complete graph `K_4` (`completeGraph (Fin 4)`) is not super edge-magic total. -/
theorem not_isSuperEdgeMagicTotal_completeGraph_four :
    ¬ (completeGraph (Fin 4)).IsSuperEdgeMagicTotal := by
  intro h
  have hreg : (completeGraph (Fin 4)).IsRegularOfDegree 3 := by
    simpa using (IsRegularOfDegree.top (V := Fin 4))
  have hodd := hreg.odd_ncard_edgeSet_of_isSuperEdgeMagicTotal (by decide) h
  have hncard : (completeGraph (Fin 4)).edgeSet.ncard = 6 := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← (completeGraph (Fin 4)).edgeFinset_card]
    change (⊤ : SimpleGraph (Fin 4)).edgeFinset.card = 6
    rw [card_edgeFinset_top_eq_card_choose_two]; decide
  rw [hncard] at hodd
  exact (by decide : ¬ Odd 6) hodd

private lemma bijOn_fin4_of_list (fV : Fin 4 → ℕ)
    (hmaps : ∀ i : Fin 4, 1 ≤ fV i ∧ fV i ≤ 4)
    (hinj : ∀ i j : Fin 4, fV i = fV j → i = j)
    (hsurj : ∀ m, 1 ≤ m → m ≤ 4 → ∃ i : Fin 4, fV i = m) :
    Set.BijOn fV Set.univ (Set.Icc 1 (Nat.card (Fin 4))) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  exact ⟨fun i _ ↦ hmaps i, fun i _ j _ ↦ hinj i j,
    fun m hm ↦ let ⟨i, hi⟩ := hsurj m hm.1 hm.2; ⟨i, Set.mem_univ i, hi⟩⟩

/-- Sharpness of edge-sum injectivity on `cycleGraph 4`: the vertex bijection `(1, 3, 2, 4)`
yields consecutive edge-sum image `{4, 5, 6}` (`Set.Ico 4 (4 + 3)`), even though `cycleGraph 4`
is not super edge-magic total. -/
theorem exists_bijOn_consecutive_image_not_isSuperEdgeMagicTotal_cycleGraph_four :
    ∃ (fV : Fin 4 → ℕ) (s k : ℕ), 1 ≤ k ∧
      Set.BijOn fV Set.univ (Set.Icc 1 (Nat.card (Fin 4))) ∧
      Set.range (fun e : (cycleGraph 4).edgeSet ↦ edgeVertexSum fV e.val) = Set.Ico s (s + k) ∧
      ¬ (cycleGraph 4).IsSuperEdgeMagicTotal := by
  let fV : Fin 4 → ℕ := ![1, 3, 2, 4]
  refine ⟨fV, 4, 3, by decide, bijOn_fin4_of_list fV (fun i ↦ by fin_cases i <;> decide)
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide))
    (fun m hm1 hm2 ↦ by
      interval_cases m
      · exact ⟨0, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨3, by decide⟩), ?_, not_isSuperEdgeMagicTotal_cycleGraph_four⟩
  ext m; simp only [Set.mem_range, Set.mem_Ico]
  constructor
  · rintro ⟨⟨e, he⟩, rfl⟩
    induction e using Sym2.ind with | _ u v =>
      have hadj : (cycleGraph 4).Adj u v := (cycleGraph 4).mem_edgeSet.mp he
      fin_cases u <;> fin_cases v <;>
        first | exact absurd hadj (by decide) | simp [edgeVertexSum_mk, fV]
  · rintro ⟨hm1, hm2⟩; interval_cases m
    · exact ⟨⟨s(0, 1), (cycleGraph 4).mem_edgeSet.mpr (by decide)⟩, by decide⟩
    · exact ⟨⟨s(1, 2), (cycleGraph 4).mem_edgeSet.mpr (by decide)⟩, by decide⟩
    · exact ⟨⟨s(2, 3), (cycleGraph 4).mem_edgeSet.mpr (by decide)⟩, by decide⟩

/-- Sharpness of edge-sum injectivity on `pathGraph 4`: the vertex bijection `(1, 4, 2, 3)` yields
consecutive edge-sum image `{5, 6}` (`Set.Ico 5 (5 + 2)`), yet `superEdgeMagicExtend` fails to be
a super edge-magic total labeling for every `s' : ℕ`. -/
theorem exists_bijOn_consecutive_image_not_extend_pathGraph_four :
    ∃ (fV : Fin 4 → ℕ) (s k : ℕ), 1 ≤ k ∧
      Set.BijOn fV Set.univ (Set.Icc 1 (Nat.card (Fin 4))) ∧
      Set.range (fun e : (pathGraph 4).edgeSet ↦ edgeVertexSum fV e.val) = Set.Ico s (s + k) ∧
      ∀ s' : ℕ, ¬ (pathGraph 4).IsSuperEdgeMagicTotalLabeling
        ((pathGraph 4).superEdgeMagicExtend fV s') := by
  let fV : Fin 4 → ℕ := ![1, 4, 2, 3]
  refine ⟨fV, 5, 2, by decide, bijOn_fin4_of_list fV (fun i ↦ by fin_cases i <;> decide)
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide))
    (fun m hm1 hm2 ↦ by
      interval_cases m
      · exact ⟨0, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨3, by decide⟩
      · exact ⟨1, by decide⟩), ?_, fun s' ⟨_, hc⟩ ↦ ?_⟩
  · ext m; simp only [Set.mem_range, Set.mem_Ico]
    constructor
    · rintro ⟨⟨e, he⟩, rfl⟩
      induction e using Sym2.ind with | _ u v =>
        have hadj : (pathGraph 4).Adj u v := (pathGraph 4).mem_edgeSet.mp he
        fin_cases u <;> fin_cases v <;>
          first | exact absurd hadj (by decide) | simp [edgeVertexSum_mk, fV]
    · rintro ⟨hm1, hm2⟩; interval_cases m
      · exact ⟨⟨s(0, 1), (pathGraph 4).mem_edgeSet.mpr (by decide)⟩, by decide⟩
      · exact ⟨⟨s(1, 2), (pathGraph 4).mem_edgeSet.mpr (by decide)⟩, by decide⟩
  · let e₁ : (pathGraph 4).edgeSet := ⟨s(0, 1), (pathGraph 4).mem_edgeSet.mpr (by decide)⟩
    let e₂ : (pathGraph 4).edgeSet := ⟨s(2, 3), (pathGraph 4).mem_edgeSet.mpr (by decide)⟩
    have hsum : edgeVertexSum fV e₁.val = edgeVertexSum fV e₂.val := by decide
    have heq : (pathGraph 4).superEdgeMagicExtend fV s' (Sum.inr e₁) =
        (pathGraph 4).superEdgeMagicExtend fV s' (Sum.inr e₂) := by
      simp only [superEdgeMagicExtend_inr, hsum]
    exact absurd (Subtype.ext_iff.mp (Sum.inr.inj (hc.isBijectiveTotalLabeling.injective heq)))
      (by decide)

end Witnesses

end SimpleGraph

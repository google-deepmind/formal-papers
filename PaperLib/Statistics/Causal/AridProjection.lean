module

public import PaperLib.Statistics.Causal.MixedGraph
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Intrinsic Closures, Arid Mixed Graphs, Densely Connected Pairs, and Maximal Arid Projections

This module develops alternating district-ancestor closures (`IsDistAncClosed`, `closure`,
`closureDistStep`, `closureAncStep`, `closureIter`, `vertexClosure`), their exact correspondence
with conditional graph fixing and intrinsic sets on finite acyclic directed mixed graphs, the
structural fixing dichotomy for non-densely-connected vertex pairs, arid mixed graphs (`IsArid`),
densely connected vertex pairs (`DenselyConnected`), maximal mixed graphs (`IsMaximal`), and the
maximal arid projection (`aridProjection`), together with a concrete five-vertex ADMG witness
(`nonAridGraphFinFive`), on arbitrary universe-polymorphic vertex types `V : Type*` under standard
Lean axioms (Shpitser, Evans, and Richardson 2018, *Proc. 34th UAI*, pp. 735–745; Richardson,
Evans, Robins, and Shpitser 2023, *Ann. Statist.* 51(1):334–361).

## Main declarations

- `ProbabilityTheory.MixedGraph.IsDistAncClosed`, `ProbabilityTheory.MixedGraph.closure`,
  `ProbabilityTheory.MixedGraph.closureDistStep`, `ProbabilityTheory.MixedGraph.closureAncStep`,
  `ProbabilityTheory.MixedGraph.closureIter`, `ProbabilityTheory.MixedGraph.vertexClosure`
- `ProbabilityTheory.MixedGraph.isDistAncClosed_closure`,
  `ProbabilityTheory.MixedGraph.closure_idem`,
  `ProbabilityTheory.MixedGraph.closure_induce_eq_preimage`,
  `ProbabilityTheory.MixedGraph.closureIter_two_mul_card_eq_closure`,
  `ProbabilityTheory.MixedGraph.iInter_closureIter`
- `ProbabilityTheory.MixedGraph.not_isFixableIn_of_isBidirectedConnected`,
  `ProbabilityTheory.MixedGraph.closure_subset_of_isReachableSet`,
  `ProbabilityTheory.MixedGraph.vertexClosure_subset_of_isReachableSet`,
  `ProbabilityTheory.MixedGraph.exists_isReachableSet_forall_not_isFixableIn`,
  `ProbabilityTheory.MixedGraph.IsADMG.isDistAncClosed_of_forall_not_isFixableIn`,
  `ProbabilityTheory.MixedGraph.IsADMG.isIntrinsicSet_closure_iff`,
  `ProbabilityTheory.MixedGraph.IsADMG.isIntrinsicSet_vertexClosure`
- `ProbabilityTheory.MixedGraph.IsArid`, `ProbabilityTheory.MixedGraph.DenselyConnected`,
  `ProbabilityTheory.MixedGraph.IsMaximal`, `ProbabilityTheory.MixedGraph.aridProjection`,
  `ProbabilityTheory.MixedGraph.IsADMG.pair_dichotomy_of_not_denselyConnected`,
  `ProbabilityTheory.MixedGraph.IsADMG.transGen_of_children_nonempty_of_not_denselyConnected`
- `ProbabilityTheory.MixedGraph.aridProjection_adj_iff_denselyConnected`,
  `ProbabilityTheory.MixedGraph.IsADMG.aridProjection`,
  `ProbabilityTheory.MixedGraph.isArid_aridProjection`,
  `ProbabilityTheory.MixedGraph.isMaximal_aridProjection`,
  `ProbabilityTheory.MixedGraph.aridProjection_eq_self_of_isArid_of_isMaximal`,
  `ProbabilityTheory.MixedGraph.aridProjection_idem`,
  `ProbabilityTheory.MixedGraph.nonAridGraphFinFive`

## References

* Robin J. Evans, *Dependency in DAG models with Hidden Variables*, arXiv:2106.07523 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Function Relation Set

namespace ProbabilityTheory

namespace MixedGraph

section Closures
variable {V : Type*}
private lemma induce_dir_adj {G : MixedGraph V} {S : Set V} {x y : S} :
    (G.induce S).dir.Adj x y ↔ G.dir.Adj x.val y.val := by
  rw [dir_induce, Digraph.induce_adj]
private lemma induce_bidir_adj {G : MixedGraph V} {S : Set V} {x y : S} :
    (G.induce S).bidir.Adj x y ↔ G.bidir.Adj x.val y.val := by
  rw [bidir_induce]; rfl
private lemma isBidirectedConnected_induce_iff {G : MixedGraph V} {S : Set V} :
    G.IsBidirectedConnected S ↔
      S.Nonempty ∧ ∀ ⦃u : V⦄ (hu : u ∈ S) ⦃v : V⦄ (hv : v ∈ S),
        (G.induce S).bidir.Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  rw [isBidirectedConnected_iff, ← bidir_induce]
private lemma induce_bidir_reachable_mono {G : MixedGraph V} {C₁ C₂ : Set V} (h : C₁ ⊆ C₂)
    {x y : C₁} (hr : (G.induce C₁).bidir.Reachable x y) :
    (G.induce C₂).bidir.Reachable ⟨x.val, h x.property⟩ ⟨y.val, h y.property⟩ := by
  let φ : (G.induce C₁).bidir →g (G.induce C₂).bidir :=
    ⟨Set.inclusion h, fun hadj ↦ by
      have h' := induce_bidir_adj.mp hadj
      exact induce_bidir_adj.mpr h'⟩
  exact SimpleGraph.Reachable.map φ hr
private lemma induce_dir_reflTransGen_mono {G : MixedGraph V} {C₁ C₂ : Set V} (h : C₁ ⊆ C₂)
    {x y : C₁} (hr : ReflTransGen (G.induce C₁).dir.Adj x y) :
    ReflTransGen (G.induce C₂).dir.Adj ⟨x.val, h x.property⟩ ⟨y.val, h y.property⟩ := by
  induction hr with
  | refl => exact .refl
  | tail _ hadj ih =>
    have h' := induce_dir_adj.mp hadj
    exact ih.tail (induce_dir_adj.mpr h')
private lemma induce_bidir_reachable_mono_graph {G₁ G₂ : MixedGraph V} (hle : G₁ ≤ G₂) {C : Set V}
    {x y : C} (hr : (G₁.induce C).bidir.Reachable x y) :
    (G₂.induce C).bidir.Reachable x y :=
  SimpleGraph.Reachable.mono
    (fun _ _ hadj ↦ induce_bidir_adj.mpr ((le_iff.mp hle).2 (induce_bidir_adj.mp hadj))) hr
private lemma induce_dir_reflTransGen_mono_graph {G₁ G₂ : MixedGraph V} (hle : G₁ ≤ G₂) {C : Set V}
    {x y : C} (hr : ReflTransGen (G₁.induce C).dir.Adj x y) :
    ReflTransGen (G₂.induce C).dir.Adj x y := by
  induction hr with
  | refl => exact .refl
  | tail _ hadj ih =>
    exact ih.tail (induce_dir_adj.mpr ((le_iff.mp hle).1 (induce_dir_adj.mp hadj)))
/-- A subset `C : Set V` is simultaneously district-closed and ancestor-closed around `B : Set V`
in `G` if `B ⊆ C` and every vertex of `C` reaches some element of `B` within `G.induce C` both via
bidirected walks and via directed walks. -/
def IsDistAncClosed (G : MixedGraph V) (B C : Set V) : Prop :=
  B ⊆ C ∧
    (∀ ⦃x : V⦄ (hx : x ∈ C), ∃ b ∈ B, ∃ hb : b ∈ C,
      (G.induce C).bidir.Reachable ⟨x, hx⟩ ⟨b, hb⟩) ∧
    (∀ ⦃x : V⦄ (hx : x ∈ C), ∃ b ∈ B, ∃ hb : b ∈ C,
      ReflTransGen (G.induce C).dir.Adj ⟨x, hx⟩ ⟨b, hb⟩)
theorem isDistAncClosed_def (G : MixedGraph V) (B C : Set V) :
    G.IsDistAncClosed B C =
      (B ⊆ C ∧
        (∀ ⦃x : V⦄ (hx : x ∈ C), ∃ b ∈ B, ∃ hb : b ∈ C,
          (G.induce C).bidir.Reachable ⟨x, hx⟩ ⟨b, hb⟩) ∧
        (∀ ⦃x : V⦄ (hx : x ∈ C), ∃ b ∈ B, ∃ hb : b ∈ C,
          ReflTransGen (G.induce C).dir.Adj ⟨x, hx⟩ ⟨b, hb⟩)) := by rfl
@[grind =] theorem isDistAncClosed_iff {G : MixedGraph V} {B C : Set V} :
    G.IsDistAncClosed B C ↔
      B ⊆ C ∧
        (∀ ⦃x : V⦄ (hx : x ∈ C), ∃ b ∈ B, ∃ hb : b ∈ C,
          (G.induce C).bidir.Reachable ⟨x, hx⟩ ⟨b, hb⟩) ∧
        (∀ ⦃x : V⦄ (hx : x ∈ C), ∃ b ∈ B, ∃ hb : b ∈ C,
          ReflTransGen (G.induce C).dir.Adj ⟨x, hx⟩ ⟨b, hb⟩) := by rfl
/-- Every set `B` is trivially district-and-ancestor closed around itself in `G`. -/
theorem isDistAncClosed_self (G : MixedGraph V) (B : Set V) : G.IsDistAncClosed B B :=
  ⟨Subset.rfl, fun x hx ↦ ⟨x, hx, hx, .refl _⟩, fun x hx ↦ ⟨x, hx, hx, .refl⟩⟩
@[simp] theorem isDistAncClosed_empty_left_iff {G : MixedGraph V} {C : Set V} :
    G.IsDistAncClosed ∅ C ↔ C = ∅ := by
  refine ⟨fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_, ?_⟩
  · obtain ⟨b, hb, _⟩ := h.2.1 hx
    exact hb
  · rintro rfl
    exact G.isDistAncClosed_self ∅
/-- The alternating district-ancestor closure `⟨B⟩_G` of `B : Set V` in `G`, defined on arbitrary
vertex types `V` as the union of all subsets `C` satisfying `G.IsDistAncClosed B C`. -/
def closure (G : MixedGraph V) (B : Set V) : Set V :=
  ⋃₀ {C : Set V | G.IsDistAncClosed B C}
theorem closure_def (G : MixedGraph V) (B : Set V) :
    G.closure B = ⋃₀ {C : Set V | G.IsDistAncClosed B C} := by rfl
/-- Any subset `C` satisfying `G.IsDistAncClosed B C` is contained in `G.closure B`. -/
theorem subset_closure_of_isDistAncClosed {G : MixedGraph V} {B C : Set V}
    (h : G.IsDistAncClosed B C) : C ⊆ G.closure B :=
  Set.subset_sUnion_of_mem h
/-- Every subset `B` is contained in its closure `G.closure B`. -/
theorem subset_closure (G : MixedGraph V) (B : Set V) : B ⊆ G.closure B :=
  subset_closure_of_isDistAncClosed (G.isDistAncClosed_self B)
/-- The closure `G.closure B` is itself district-and-ancestor closed around `B`, making it the
greatest post-fixed point of `G.IsDistAncClosed B`. -/
theorem isDistAncClosed_closure (G : MixedGraph V) (B : Set V) :
    G.IsDistAncClosed B (G.closure B) := by
  refine ⟨G.subset_closure B, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨C, hC, hxC⟩ := Set.mem_sUnion.mp hx
    obtain ⟨b, hbB, hbC, hbi⟩ := hC.2.1 hxC
    have hsub : C ⊆ G.closure B := subset_closure_of_isDistAncClosed hC
    exact ⟨b, hbB, hsub hbC, induce_bidir_reachable_mono hsub hbi⟩
  · obtain ⟨C, hC, hxC⟩ := Set.mem_sUnion.mp hx
    obtain ⟨b, hbB, hbC, hdir⟩ := hC.2.2 hxC
    have hsub : C ⊆ G.closure B := subset_closure_of_isDistAncClosed hC
    exact ⟨b, hbB, hsub hbC, induce_dir_reflTransGen_mono hsub hdir⟩
@[simp] theorem closure_empty (G : MixedGraph V) : G.closure ∅ = ∅ :=
  isDistAncClosed_empty_left_iff.mp (G.isDistAncClosed_closure ∅)
@[simp] theorem closure_univ (G : MixedGraph V) : G.closure Set.univ = Set.univ :=
  Set.eq_univ_of_univ_subset (G.subset_closure Set.univ)
theorem closure_nonempty_iff {G : MixedGraph V} {B : Set V} :
    (G.closure B).Nonempty ↔ B.Nonempty := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun h ↦ h.mono (G.subset_closure B)⟩
  obtain ⟨b, hbB, _⟩ := (G.isDistAncClosed_closure B).2.1 hx
  exact ⟨b, hbB⟩
/-- `G.closure` is monotone in its target set argument `B`. -/
@[gcongr] theorem closure_mono (G : MixedGraph V) {B₁ B₂ : Set V} (h : B₁ ⊆ B₂) :
    G.closure B₁ ⊆ G.closure B₂ := by
  have hclosed : G.IsDistAncClosed B₂ (G.closure B₁ ∪ B₂) := by
    refine ⟨Set.subset_union_right, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rcases hx with hx₁ | hx₂
      · obtain ⟨b, hb₁, hbC, hbi⟩ := (G.isDistAncClosed_closure B₁).2.1 hx₁
        exact ⟨b, h hb₁, .inl hbC, induce_bidir_reachable_mono Set.subset_union_left hbi⟩
      · exact ⟨x, hx₂, .inr hx₂, .refl _⟩
    · rcases hx with hx₁ | hx₂
      · obtain ⟨b, hb₁, hbC, hdir⟩ := (G.isDistAncClosed_closure B₁).2.2 hx₁
        exact ⟨b, h hb₁, .inl hbC, induce_dir_reflTransGen_mono Set.subset_union_left hdir⟩
      · exact ⟨x, hx₂, .inr hx₂, .refl⟩
  exact Set.subset_union_left.trans (subset_closure_of_isDistAncClosed hclosed)
/-- `G.closure B` is monotone with respect to mixed-graph inclusion `G₁ ≤ G₂`. -/
@[gcongr] theorem closure_mono_graph {G₁ G₂ : MixedGraph V} (hle : G₁ ≤ G₂) (B : Set V) :
    G₁.closure B ⊆ G₂.closure B := by
  refine subset_closure_of_isDistAncClosed ?_
  have h₁ := G₁.isDistAncClosed_closure B
  exact ⟨h₁.1,
    fun x hx ↦ let ⟨b, hbB, hbC, hbi⟩ := h₁.2.1 hx
      ⟨b, hbB, hbC, induce_bidir_reachable_mono_graph hle hbi⟩,
    fun x hx ↦ let ⟨b, hbB, hbC, hdir⟩ := h₁.2.2 hx
      ⟨b, hbB, hbC, induce_dir_reflTransGen_mono_graph hle hdir⟩⟩
/-- The closure operator `G.closure` is idempotent. -/
@[simp] theorem closure_idem (G : MixedGraph V) (B : Set V) :
    G.closure (G.closure B) = G.closure B := by
  refine Subset.antisymm (subset_closure_of_isDistAncClosed ?_) (G.subset_closure _)
  have hD := G.isDistAncClosed_closure (G.closure B)
  have hC := G.isDistAncClosed_closure B
  refine ⟨hC.1.trans hD.1, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨c, hcC, hcD, hxc⟩ := hD.2.1 hx
    obtain ⟨b, hbB, hbC, hcb⟩ := hC.2.1 hcC
    exact ⟨b, hbB, hD.1 hbC, hxc.trans (induce_bidir_reachable_mono hD.1 hcb)⟩
  · obtain ⟨c, hcC, hcD, hxc⟩ := hD.2.2 hx
    obtain ⟨b, hbB, hbC, hcb⟩ := hC.2.2 hcC
    exact ⟨b, hbB, hD.1 hbC, hxc.trans (induce_dir_reflTransGen_mono hD.1 hcb)⟩
/-- Every element of `G.closure B` belongs to the district hull `G.districtSet B`. -/
theorem closure_subset_districtSet (G : MixedGraph V) (B : Set V) :
    G.closure B ⊆ G.districtSet B := by
  intro x hx
  rw [mem_districtSet_iff]
  obtain ⟨b, hbB, _, hbi⟩ := (G.isDistAncClosed_closure B).2.1 hx
  let φ : (G.induce (G.closure B)).bidir →g G.bidir :=
    ⟨Subtype.val, fun hadj ↦ induce_bidir_adj.mp hadj⟩
  exact ⟨b, hbB, (SimpleGraph.Reachable.map φ hbi).symm⟩
/-- Every element of `G.closure B` belongs to the inclusive ancestor set `G.ancestors B`. -/
theorem closure_subset_ancestors (G : MixedGraph V) (B : Set V) :
    G.closure B ⊆ G.ancestors B := by
  intro x hx
  rw [mem_ancestors_iff]
  obtain ⟨b, hbB, _, hdir⟩ := (G.isDistAncClosed_closure B).2.2 hx
  refine ⟨b, hbB, ?_⟩
  suffices ∀ {u v : G.closure B},
      ReflTransGen (G.induce (G.closure B)).dir.Adj u v → ReflTransGen G.dir.Adj u.val v.val from
    this hdir
  intro u v h
  induction h with
  | refl => exact .refl
  | tail _ hadj ih => exact ih.tail (induce_dir_adj.mp hadj)
/-- Induced-subgraph invariance of `closure`: whenever `G.closure B ⊆ S`, computing the closure of
`Subtype.val ⁻¹' B` inside `G.induce S` recovers `Subtype.val ⁻¹' (G.closure B)`. -/
theorem closure_induce_eq_preimage {G : MixedGraph V} {B S : Set V} (hBS : G.closure B ⊆ S) :
    (G.induce S).closure (Subtype.val ⁻¹' B) = Subtype.val ⁻¹' (G.closure B) := by
  have hBsub : B ⊆ S := (G.subset_closure B).trans hBS
  refine Subset.antisymm ?_ ?_
  · let C' := (G.induce S).closure (Subtype.val ⁻¹' B)
    have hC' := (G.induce S).isDistAncClosed_closure (Subtype.val ⁻¹' B)
    suffices hclosed : G.IsDistAncClosed B (Subtype.val '' C') by
      intro x hx
      exact subset_closure_of_isDistAncClosed hclosed ⟨x, hx, rfl⟩
    refine ⟨fun b hb ↦ ⟨⟨b, hBsub hb⟩, hC'.1 hb, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨x, hxC', rfl⟩
      obtain ⟨b, hbB, hbC', hbi⟩ := hC'.2.1 hxC'
      let φ : ((G.induce S).induce C').bidir →g (G.induce (Subtype.val '' C')).bidir :=
        ⟨fun z ↦ ⟨z.val.val, z.val, z.property, rfl⟩, fun hadj ↦ by
          have h1 := induce_bidir_adj.mp hadj
          have h2 := induce_bidir_adj.mp h1
          exact induce_bidir_adj.mpr h2⟩
      exact ⟨b.val, hbB, ⟨b, hbC', rfl⟩, SimpleGraph.Reachable.map φ hbi⟩
    · rintro _ ⟨x, hxC', rfl⟩
      obtain ⟨b, hbB, hbC', hdir⟩ := hC'.2.2 hxC'
      refine ⟨b.val, hbB, ⟨b, hbC', rfl⟩, ?_⟩
      suffices ∀ {u v : C'},
          ReflTransGen ((G.induce S).induce C').dir.Adj u v →
            ReflTransGen (G.induce (Subtype.val '' C')).dir.Adj
              ⟨u.val.val, u.val, u.property, rfl⟩ ⟨v.val.val, v.val, v.property, rfl⟩ from this hdir
      intro u v h
      induction h with
      | refl => exact .refl
      | tail _ hadj ih =>
        have h1 := induce_dir_adj.mp hadj
        have h2 := induce_dir_adj.mp h1
        exact ih.tail (induce_dir_adj.mpr h2)
  · refine subset_closure_of_isDistAncClosed ?_
    have hC := G.isDistAncClosed_closure B
    refine ⟨fun x hx ↦ hC.1 hx, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨b, hbB, hbC, hbi⟩ := hC.2.1 hx
      let ψ : (G.induce (G.closure B)).bidir →g
          ((G.induce S).induce (Subtype.val ⁻¹' (G.closure B))).bidir :=
        ⟨fun z ↦ ⟨⟨z.val, hBS z.property⟩, z.property⟩, fun hadj ↦ by
          simp only [induce_bidir_adj] at hadj ⊢
          exact hadj⟩
      exact ⟨⟨b, hBS hbC⟩, hbB, hbC, SimpleGraph.Reachable.map ψ hbi⟩
    · obtain ⟨b, hbB, hbC, hdir⟩ := hC.2.2 hx
      refine ⟨⟨b, hBS hbC⟩, hbB, hbC, ?_⟩
      suffices ∀ {u v : G.closure B},
          ReflTransGen (G.induce (G.closure B)).dir.Adj u v →
            ReflTransGen ((G.induce S).induce (Subtype.val ⁻¹' (G.closure B))).dir.Adj
              ⟨⟨u.val, hBS u.property⟩, u.property⟩
              ⟨⟨v.val, hBS v.property⟩, v.property⟩ from this hdir
      intro u v h
      induction h with
      | refl => exact .refl
      | tail _ hadj ih =>
        refine ih.tail ?_
        simp only [induce_dir_adj] at hadj ⊢
        exact hadj
/-- Inducing `G` on `G.closure B` makes the closure of `Subtype.val ⁻¹' B` fill `Set.univ`. -/
@[simp] theorem closure_induce_closure_eq_univ (G : MixedGraph V) (B : Set V) :
    (G.induce (G.closure B)).closure (Subtype.val ⁻¹' B) = Set.univ := by
  rw [closure_induce_eq_preimage Subset.rfl]
  ext x
  exact ⟨fun _ ↦ trivial, fun _ ↦ x.property⟩
/-- One induced-district pruning step `\mathrm{dis}_{G[S]}(B ∩ S)` toward `G.closure B`. -/
def closureDistStep (G : MixedGraph V) (B S : Set V) : Set V :=
  {x : V | ∃ hx : x ∈ S, ∃ b ∈ B, ∃ hb : b ∈ S, (G.induce S).bidir.Reachable ⟨x, hx⟩ ⟨b, hb⟩}
theorem closureDistStep_def (G : MixedGraph V) (B S : Set V) :
    G.closureDistStep B S =
      {x : V | ∃ hx : x ∈ S, ∃ b ∈ B, ∃ hb : b ∈ S,
        (G.induce S).bidir.Reachable ⟨x, hx⟩ ⟨b, hb⟩} := by rfl
@[simp, grind =] theorem mem_closureDistStep_iff {G : MixedGraph V} {B S : Set V} {x : V} :
    x ∈ G.closureDistStep B S ↔
      ∃ hx : x ∈ S, ∃ b ∈ B, ∃ hb : b ∈ S, (G.induce S).bidir.Reachable ⟨x, hx⟩ ⟨b, hb⟩ := by rfl
theorem closureDistStep_subset (G : MixedGraph V) (B S : Set V) :
    G.closureDistStep B S ⊆ S := fun _ ⟨hx, _⟩ ↦ hx
/-- One induced-ancestor pruning step `\mathrm{an}_{G[S]}(B ∩ S)` toward `G.closure B`. -/
def closureAncStep (G : MixedGraph V) (B S : Set V) : Set V :=
  {x : V | ∃ hx : x ∈ S, ∃ b ∈ B, ∃ hb : b ∈ S,
    ReflTransGen (G.induce S).dir.Adj ⟨x, hx⟩ ⟨b, hb⟩}
theorem closureAncStep_def (G : MixedGraph V) (B S : Set V) :
    G.closureAncStep B S =
      {x : V | ∃ hx : x ∈ S, ∃ b ∈ B, ∃ hb : b ∈ S,
        ReflTransGen (G.induce S).dir.Adj ⟨x, hx⟩ ⟨b, hb⟩} := by rfl
@[simp, grind =] theorem mem_closureAncStep_iff {G : MixedGraph V} {B S : Set V} {x : V} :
    x ∈ G.closureAncStep B S ↔
      ∃ hx : x ∈ S, ∃ b ∈ B, ∃ hb : b ∈ S,
        ReflTransGen (G.induce S).dir.Adj ⟨x, hx⟩ ⟨b, hb⟩ := by rfl
theorem closureAncStep_subset (G : MixedGraph V) (B S : Set V) :
    G.closureAncStep B S ⊆ S := fun _ ⟨hx, _⟩ ↦ hx
/-- Alternating district-ancestor pruning sequence starting at `B^{(0)} = Set.univ`, setting
`B^{(2k+1)} = G.closureDistStep B B^{(2k)}` and `B^{(2k+2)} = G.closureAncStep B B^{(2k+1)}`. -/
def closureIter (G : MixedGraph V) (B : Set V) : ℕ → Set V
  | 0 => Set.univ
  | n + 1 =>
    if Even n then G.closureDistStep B (G.closureIter B n)
    else G.closureAncStep B (G.closureIter B n)
@[simp, grind =] theorem closureIter_zero (G : MixedGraph V) (B : Set V) :
    G.closureIter B 0 = Set.univ := by rfl
@[simp, grind =] theorem closureIter_two_mul_add_one (G : MixedGraph V) (B : Set V) (k : ℕ) :
    G.closureIter B (2 * k + 1) = G.closureDistStep B (G.closureIter B (2 * k)) := by
  simp [closureIter]
@[simp, grind =] theorem closureIter_two_mul_add_two (G : MixedGraph V) (B : Set V) (k : ℕ) :
    G.closureIter B (2 * k + 2) = G.closureAncStep B (G.closureIter B (2 * k + 1)) := by
  change (if Even (2 * k + 1) then _ else _) = _
  simp
/-- Each step of `G.closureIter B` shrinks or stabilizes the active vertex set. -/
theorem closureIter_succ_subset (G : MixedGraph V) (B : Set V) (n : ℕ) :
    G.closureIter B (n + 1) ⊆ G.closureIter B n := by
  simp only [closureIter]
  split_ifs
  exacts [G.closureDistStep_subset B _, G.closureAncStep_subset B _]
/-- The sequence `G.closureIter B` is antitone in the step index. -/
theorem closureIter_antitone (G : MixedGraph V) (B : Set V) : Antitone (G.closureIter B) :=
  antitone_nat_of_succ_le (G.closureIter_succ_subset B)
/-- `G.closure B` is contained in every iterate `G.closureIter B n`. -/
theorem closure_subset_closureIter (G : MixedGraph V) (B : Set V) (n : ℕ) :
    G.closure B ⊆ G.closureIter B n := by
  induction n with
  | zero => exact Set.subset_univ _
  | succ n ih =>
    have hC := G.isDistAncClosed_closure B
    simp only [closureIter]
    split_ifs
    · intro x hx
      obtain ⟨b, hbB, hbC, hbi⟩ := hC.2.1 hx
      exact ⟨ih hx, b, hbB, ih hbC, induce_bidir_reachable_mono ih hbi⟩
    · intro x hx
      obtain ⟨b, hbB, hbC, hdir⟩ := hC.2.2 hx
      exact ⟨ih hx, b, hbB, ih hbC, induce_dir_reflTransGen_mono ih hdir⟩
private lemma closureIter_eq_closure_of_two_step_eq {G : MixedGraph V} {B : Set V} {k : ℕ}
    (hst : G.closureIter B (2 * k + 2) = G.closureIter B (2 * k)) :
    G.closureIter B (2 * k) = G.closure B := by
  let S := G.closureIter B (2 * k)
  have hsub₁ : S ⊆ G.closureDistStep B S := by
    simpa [S, ← closureIter_two_mul_add_one] using
      hst.symm.subset.trans (G.closureIter_succ_subset B (2 * k + 1))
  have hS₁ : G.closureDistStep B S = S := Subset.antisymm (G.closureDistStep_subset B S) hsub₁
  have hS₂ : G.closureAncStep B S = S := by
    calc G.closureAncStep B S
      _ = G.closureAncStep B (G.closureIter B (2 * k + 1)) := by
          rw [closureIter_two_mul_add_one, hS₁]
      _ = G.closureIter B (2 * k + 2) := (G.closureIter_two_mul_add_two B k).symm
      _ = S := hst
  refine Subset.antisymm (subset_closure_of_isDistAncClosed ?_) (G.closure_subset_closureIter B _)
  refine ⟨(G.subset_closure B).trans (G.closure_subset_closureIter B (2 * k)),
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hx' : x ∈ G.closureDistStep B S := hS₁.symm ▸ hx
    obtain ⟨_, b, hbB, hbS, hbi⟩ := hx'
    exact ⟨b, hbB, hbS, hbi⟩
  · have hx' : x ∈ G.closureAncStep B S := hS₂.symm ▸ hx
    obtain ⟨_, b, hbB, hbS, hdir⟩ := hx'
    exact ⟨b, hbB, hbS, hdir⟩
/-- On any finite vertex type `V`, the alternating sequence `G.closureIter B` stabilizes at
`G.closure B` in at most `2 * Nat.card V` steps. -/
theorem closureIter_two_mul_card_eq_closure [Finite V] (G : MixedGraph V) (B : Set V) :
    G.closureIter B (2 * Nat.card V) = G.closure B := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  by_cases hB : B.Nonempty
  · let f : ℕ → Set V := fun k ↦ G.closureIter B (2 * k)
    have hcard_pos : ∀ k : ℕ, 1 ≤ (f k).toFinset.card := by
      intro k
      obtain ⟨b, hb⟩ := hB
      have hb' : b ∈ (f k).toFinset :=
        Set.mem_toFinset.mpr ((G.subset_closure B).trans (G.closure_subset_closureIter B _) hb)
      exact Finset.card_pos.mpr ⟨b, hb'⟩
    have hex : ∃ k < Nat.card V, f (k + 1) = f k := by
      by_contra! hneq
      have hbound : ∀ k ≤ Nat.card V, (f k).toFinset.card + k ≤ Nat.card V := by
        intro k hk
        induction k with
        | zero => simp [f, Nat.card_eq_fintype_card]
        | succ m ih =>
          have hsub : f (m + 1) ⊆ f m :=
            G.closureIter_antitone B (by omega : 2 * m ≤ 2 * (m + 1))
          have hssub : (f (m + 1)).toFinset ⊂ (f m).toFinset :=
            Set.toFinset_ssubset_toFinset.mpr (ssubset_of_subset_of_ne hsub (hneq m (by omega)))
          have hlt := Finset.card_lt_card hssub
          have ihm := ih (by omega)
          omega
      have h1 := hbound (Nat.card V) le_rfl
      have h2 := hcard_pos (Nat.card V)
      omega
    obtain ⟨k, hklt, hst⟩ := hex
    have hst' : G.closureIter B (2 * k + 2) = G.closureIter B (2 * k) := hst
    have heq := closureIter_eq_closure_of_two_step_eq hst'
    refine Subset.antisymm ?_ (G.closure_subset_closureIter B _)
    exact (G.closureIter_antitone B (by omega : 2 * k ≤ 2 * Nat.card V)).trans heq.subset
  · rw [Set.not_nonempty_iff_eq_empty] at hB
    subst hB
    rw [closure_empty]
    rcases Nat.eq_zero_or_pos (Nat.card V) with h0 | hpos
    · have : IsEmpty V := Finite.card_eq_zero_iff.mp h0
      exact Set.eq_empty_of_isEmpty _
    · have h1 : G.closureIter ∅ 1 = ∅ := by
        ext x
        simp [closureIter_two_mul_add_one (k := 0)]
      exact Subset.antisymm
        ((G.closureIter_antitone ∅ (by omega : 1 ≤ 2 * Nat.card V)).trans h1.subset)
        (Set.empty_subset _)
/-- On any finite vertex type `V`, `G.closure B` equals the intersection of all iterates
`G.closureIter B n`. -/
theorem iInter_closureIter [Finite V] (G : MixedGraph V) (B : Set V) :
    (⋂ n : ℕ, G.closureIter B n) = G.closure B := by
  refine Subset.antisymm ?_ (Set.subset_iInter (G.closure_subset_closureIter B))
  exact (Set.iInter_subset _ (2 * Nat.card V)).trans
    (G.closureIter_two_mul_card_eq_closure B).subset
/-- The single-vertex intrinsic closure `⟨{v}⟩_G := G.closure {v}` of a vertex `v` in `G`. -/
def vertexClosure (G : MixedGraph V) (v : V) : Set V :=
  G.closure {v}
theorem vertexClosure_def (G : MixedGraph V) (v : V) :
    G.vertexClosure v = G.closure {v} := by rfl
/-- Every vertex belongs to its own vertex closure `G.vertexClosure v`. -/
@[simp] theorem self_mem_vertexClosure (G : MixedGraph V) (v : V) : v ∈ G.vertexClosure v :=
  G.subset_closure {v} rfl
theorem vertexClosure_nonempty (G : MixedGraph V) (v : V) : (G.vertexClosure v).Nonempty :=
  ⟨v, G.self_mem_vertexClosure v⟩
@[gcongr] theorem vertexClosure_mono_graph {G₁ G₂ : MixedGraph V} (hle : G₁ ≤ G₂) (v : V) :
    G₁.vertexClosure v ⊆ G₂.vertexClosure v :=
  closure_mono_graph hle {v}
theorem vertexClosure_subset_district (G : MixedGraph V) (v : V) :
    G.vertexClosure v ⊆ G.district v := by
  rw [vertexClosure_def, ← districtSet_singleton]
  exact G.closure_subset_districtSet {v}
theorem vertexClosure_subset_ancestors (G : MixedGraph V) (v : V) :
    G.vertexClosure v ⊆ G.ancestors {v} :=
  G.closure_subset_ancestors {v}
/-- Every element `x ∈ G.vertexClosure v` reaches `v` by a directed walk inside
`G.induce (G.vertexClosure v)`. -/
theorem reflTransGen_induce_vertexClosure {G : MixedGraph V} {v x : V}
    (hx : x ∈ G.vertexClosure v) :
    ReflTransGen (G.induce (G.vertexClosure v)).dir.Adj
      ⟨x, hx⟩ ⟨v, G.self_mem_vertexClosure v⟩ := by
  obtain ⟨b, hb, _, hdir⟩ := (G.isDistAncClosed_closure {v}).2.2 hx
  rw [Set.mem_singleton_iff] at hb
  subst hb
  exact hdir
/-- For every vertex `v`, the singleton closure `G.vertexClosure v` is bidirected-connected in `G`.
-/
theorem isBidirectedConnected_vertexClosure (G : MixedGraph V) (v : V) :
    G.IsBidirectedConnected (G.vertexClosure v) := by
  rw [isBidirectedConnected_induce_iff]
  refine ⟨G.vertexClosure_nonempty v, fun x hx y hy ↦ ?_⟩
  obtain ⟨b₁, hb₁, _, hxv⟩ := (G.isDistAncClosed_closure {v}).2.1 hx
  rw [Set.mem_singleton_iff] at hb₁; subst b₁
  obtain ⟨b₂, hb₂, _, hyv⟩ := (G.isDistAncClosed_closure {v}).2.1 hy
  rw [Set.mem_singleton_iff] at hb₂; subst b₂
  exact hxv.trans hyv.symm
/-- Any directed parent `a ∈ G.parentSet (G.vertexClosure b)` admits a nonempty directed walk to
`b` in `G.dir`. -/
theorem transGen_of_mem_parentSet_vertexClosure {G : MixedGraph V} {a b : V}
    (h : a ∈ G.parentSet (G.vertexClosure b)) : TransGen G.dir.Adj a b := by
  obtain ⟨w, hw, haw⟩ := mem_parentSet_iff.mp h
  obtain ⟨u, hu, hwb⟩ := mem_ancestors_iff.mp (G.vertexClosure_subset_ancestors b hw)
  rw [Set.mem_singleton_iff] at hu; subst u
  exact TransGen.head' haw hwb

end Closures

section ReachableClosures
variable {V : Type*}
/-- No-fixable-outside criterion: if `C ⊆ U` is bidirected-connected in `G` and every element of
`C` reaches `B` by a directed walk inside `G.induce C`, then no vertex `r ∈ C \ B` is fixable
relative to `U`. -/
theorem not_isFixableIn_of_isBidirectedConnected {G : MixedGraph V} {B C U : Set V}
    (hCU : C ⊆ U) (hconn : G.IsBidirectedConnected C)
    (hanc : ∀ ⦃x : V⦄ (hx : x ∈ C), ∃ b ∈ B, ∃ hb : b ∈ C,
      ReflTransGen (G.induce C).dir.Adj ⟨x, hx⟩ ⟨b, hb⟩)
    {r : V} (hr : r ∈ C \ B) : ¬ G.IsFixableIn U r := by
  intro hfix
  obtain ⟨b, hbB, hbC, hdirC⟩ := hanc hr.1
  have hbiC : (G.induce C).bidir.Reachable ⟨r, hr.1⟩ ⟨b, hbC⟩ :=
    (isBidirectedConnected_induce_iff.mp hconn).2 hr.1 hbC
  have heq : b = r :=
    (G.isFixableIn_iff_forall_of_mem (hCU hr.1)).mp hfix b (hCU hbC)
      (induce_bidir_reachable_mono hCU hbiC) (induce_dir_reflTransGen_mono hCU hdirC)
  exact hr.2 (heq ▸ hbB)
private lemma subset_of_isFixingSeqFrom_of_isBidirectedConnected {G : MixedGraph V}
    {B C U R : Set V} {seq : List V} (hseq : G.IsFixingSeqFrom U seq R) (hCU : C ⊆ U)
    (hBR : B ⊆ R) (hconn : G.IsBidirectedConnected C)
    (hanc : ∀ ⦃x : V⦄ (hx : x ∈ C), ∃ b ∈ B, ∃ hb : b ∈ C,
      ReflTransGen (G.induce C).dir.Adj ⟨x, hx⟩ ⟨b, hb⟩) : C ⊆ R := by
  induction seq generalizing U with
  | nil => exact (isFixingSeqFrom_nil.mp hseq).symm ▸ hCU
  | cons r rs ih =>
    rcases isFixingSeqFrom_cons.mp hseq with ⟨hr, hrs⟩
    have hrnR : r ∉ R := by
      rw [hrs.eq_sdiff]
      exact fun h ↦ h.1.2 rfl
    have hrnB : r ∉ B := fun h ↦ hrnR (hBR h)
    have hrnC : r ∉ C := fun hrC ↦
      not_isFixableIn_of_isBidirectedConnected hCU hconn hanc ⟨hrC, hrnB⟩ hr
    exact ih hrs (Set.subset_sdiff_singleton hCU hrnC)
/-- Any reachable set `R` containing `B` contains `G.closure B` whenever `G.closure B` is
bidirected-connected in `G`. -/
theorem closure_subset_of_isReachableSet {G : MixedGraph V} {B R : Set V}
    (hR : G.IsReachableSet R) (hBR : B ⊆ R) (hconn : G.IsBidirectedConnected (G.closure B)) :
    G.closure B ⊆ R := by
  obtain ⟨seq, hseq⟩ := isReachableSet_iff.mp hR
  rw [isFixingSeq_def] at hseq
  exact subset_of_isFixingSeqFrom_of_isBidirectedConnected hseq (Set.subset_univ _) hBR hconn
    (G.isDistAncClosed_closure B).2.2
/-- Any reachable set `R` containing a vertex `v` contains its singleton closure
`G.vertexClosure v`. -/
theorem vertexClosure_subset_of_isReachableSet {G : MixedGraph V} {R : Set V}
    (hR : G.IsReachableSet R) {v : V} (hv : v ∈ R) : G.vertexClosure v ⊆ R :=
  closure_subset_of_isReachableSet hR (Set.singleton_subset_iff.mpr hv)
    (G.isBidirectedConnected_vertexClosure v)
/-- On any finite vertex type `V`, every set `B : Set V` is contained in a reachable set `R` in
which no element of `R \ B` remains fixable. -/
theorem exists_isReachableSet_forall_not_isFixableIn [Finite V] (G : MixedGraph V) (B : Set V) :
    ∃ R : Set V, G.IsReachableSet R ∧ B ⊆ R ∧ ∀ r ∈ R \ B, ¬ G.IsFixableIn R r := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  suffices ∀ (n : ℕ) (U : Finset V), U.card ≤ n → G.IsReachableSet (U : Set V) → B ⊆ (U : Set V) →
      ∃ R : Set V, G.IsReachableSet R ∧ B ⊆ R ∧ ∀ r ∈ R \ B, ¬ G.IsFixableIn R r from
    this (Fintype.card V) Finset.univ le_rfl (by simp) (by simp)
  intro n
  induction n with
  | zero =>
    intro U hcard hU hBU
    refine ⟨(U : Set V), hU, hBU, fun r hr ↦ ?_⟩
    exact False.elim (Finset.card_ne_zero_of_mem hr.1 (Nat.le_zero.mp hcard))
  | succ m ih =>
    intro U hcard hU hBU
    by_cases hex : ∃ r ∈ (U : Set V) \ B, G.IsFixableIn (U : Set V) r
    · obtain ⟨r, ⟨hrU, hrnB⟩, hfix⟩ := hex
      have hcard' : (U.erase r).card ≤ m := by
        have hlt := Finset.card_erase_lt_of_mem hrU
        omega
      have hcoe : ((U.erase r : Finset V) : Set V) = (U : Set V) \ {r} := Finset.coe_erase r U
      exact ih (U.erase r) hcard' (hcoe ▸ hU.sdiff_singleton hfix)
        (hcoe ▸ Set.subset_sdiff_singleton hBU hrnB)
    · push Not at hex
      exact ⟨(U : Set V), hU, hBU, hex⟩
private lemma exists_mem_forall_not_transGen {W : Type*} [Finite W] {H : MixedGraph W}
    (hH : H.IsADMG) {T : Set W} (hT : T.Nonempty) :
    ∃ u ∈ T, ∀ w ∈ T, ¬ TransGen H.dir.Adj u w := by
  let Dt : Digraph W := ⟨TransGen H.dir.Adj⟩
  have hDt : Dt.IsAcyclic := by
    rw [Digraph.isAcyclic_iff]
    intro v hvv
    have hflat : ∀ {a b : W}, TransGen Dt.Adj a b → TransGen H.dir.Adj a b := by
      intro a b h
      induction h with
      | single hs => exact hs
      | tail _ hs ih => exact ih.trans hs
    exact hH.isAcyclic_dir.not_transGen_self v (hflat hvv)
  have _ : Nonempty T := Set.nonempty_coe_sort.mpr hT
  obtain ⟨u, hu⟩ := (hDt.induce T).exists_isSink
  exact ⟨u.val, u.property, fun w hw htr ↦ hu.not_adj ⟨w, hw⟩ (Digraph.induce_adj.mpr htr)⟩
private lemma nonempty_univ_sdiff_of_ne_univ {α : Type*} {s : Set α} (h : s ≠ Set.univ) :
    (Set.univ \ s).Nonempty := by
  classical
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  refine h (Set.eq_univ_iff_forall.mpr fun x ↦ ?_)
  by_contra hx
  exact Set.eq_empty_iff_forall_notMem.mp hemp x ⟨trivial, hx⟩
/-- In a finite ADMG `G`, any subset `R` containing `B` with no fixable vertices in `R \ B`
satisfies `G.IsDistAncClosed B R` (and hence `R ⊆ G.closure B`). -/
theorem IsADMG.isDistAncClosed_of_forall_not_isFixableIn [Finite V] {G : MixedGraph V}
    (hG : G.IsADMG) {B R : Set V} (hBR : B ⊆ R) (hno : ∀ r ∈ R \ B, ¬ G.IsFixableIn R r) :
    G.IsDistAncClosed B R := by
  let H := G.induce R
  have hH : H.IsADMG := hG.induce R
  let B' : Set R := Subtype.val ⁻¹' B
  have hnoH : ∀ u : R, u ∉ B' → ¬ H.IsFixable u := fun u hu hfix ↦
    hno u.val ⟨u.property, hu⟩ (isFixableIn_iff_isFixable_induce.mpr ⟨u.property, hfix⟩)
  have hdis : H.districtSet B' = Set.univ := by
    by_contra hne
    obtain ⟨u, ⟨_, hunD⟩, humax⟩ :=
      exists_mem_forall_not_transGen hH (nonempty_univ_sdiff_of_ne_univ hne)
    have hunB : u ∉ B' := fun huB ↦ hunD (H.subset_districtSet B' huB)
    refine hnoH u hunB (isFixable_iff_forall.mpr fun w hbi hdir ↦ ?_)
    have hwnD : w ∉ H.districtSet B' := fun hw ↦ by
      obtain ⟨b, hb, hbw⟩ := mem_districtSet_iff.mp hw
      exact hunD (mem_districtSet_iff.mpr ⟨b, hb, hbw.trans hbi.symm⟩)
    rcases ReflTransGen.cases_head hdir with rfl | ⟨z, huz, hzw⟩
    · rfl
    · exact False.elim (humax w ⟨trivial, hwnD⟩ (TransGen.head' huz hzw))
  have hanc : H.ancestors B' = Set.univ := by
    by_contra hne
    obtain ⟨u, ⟨_, hunA⟩, humax⟩ :=
      exists_mem_forall_not_transGen hH (nonempty_univ_sdiff_of_ne_univ hne)
    have hunB : u ∉ B' := fun huB ↦ hunA (H.subset_ancestors B' huB)
    refine hnoH u hunB (isFixable_of_children_eq_empty ?_)
    ext w
    simp only [mem_children_iff, Set.mem_empty_iff_false, iff_false]
    intro huw
    have hwnA : w ∉ H.ancestors B' := fun hw ↦ by
      obtain ⟨b, hb, hwb⟩ := mem_ancestors_iff.mp hw
      exact hunA (mem_ancestors_iff.mpr ⟨b, hb, .head huw hwb⟩)
    exact humax w ⟨trivial, hwnA⟩ (.single huw)
  refine ⟨hBR, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hx' : (⟨x, hx⟩ : R) ∈ H.districtSet B' := hdis.symm ▸ trivial
    obtain ⟨b, hbB, hbx⟩ := mem_districtSet_iff.mp hx'
    exact ⟨b.val, hbB, b.property, hbx.symm⟩
  · have hx' : (⟨x, hx⟩ : R) ∈ H.ancestors B' := hanc.symm ▸ trivial
    obtain ⟨b, hbB, hxb⟩ := mem_ancestors_iff.mp hx'
    exact ⟨b.val, hbB, b.property, hxb⟩
private lemma isBidirectedConnected_closure_of_subset {G : MixedGraph V} {B R : Set V}
    (hBR : B ⊆ R) (hRC : R ⊆ G.closure B) (hconn : G.IsBidirectedConnected R) :
    G.IsBidirectedConnected (G.closure B) := by
  rw [isBidirectedConnected_induce_iff]
  refine ⟨hconn.nonempty.mono hRC, fun u hu v hv ↦ ?_⟩
  obtain ⟨b₁, hb₁B, _, hub₁⟩ := (G.isDistAncClosed_closure B).2.1 hu
  obtain ⟨b₂, hb₂B, _, hvb₂⟩ := (G.isDistAncClosed_closure B).2.1 hv
  have hb₁₂ : (G.induce R).bidir.Reachable ⟨b₁, hBR hb₁B⟩ ⟨b₂, hBR hb₂B⟩ :=
    (isBidirectedConnected_induce_iff.mp hconn).2 (hBR hb₁B) (hBR hb₂B)
  exact (hub₁.trans (induce_bidir_reachable_mono hRC hb₁₂)).trans hvb₂.symm
/-- For any reachable set `R` containing `B` in a finite ADMG `G` with no fixable vertices in
`R \ B`, bidirected connectivity of `R` is equivalent to bidirected connectivity of `G.closure B`.
-/
theorem IsADMG.isBidirectedConnected_iff_closure [Finite V] {G : MixedGraph V} (hG : G.IsADMG)
    {B R : Set V} (hR : G.IsReachableSet R) (hBR : B ⊆ R)
    (hno : ∀ r ∈ R \ B, ¬ G.IsFixableIn R r) :
    G.IsBidirectedConnected R ↔ G.IsBidirectedConnected (G.closure B) := by
  have hRC : R ⊆ G.closure B :=
    subset_closure_of_isDistAncClosed (hG.isDistAncClosed_of_forall_not_isFixableIn hBR hno)
  refine ⟨isBidirectedConnected_closure_of_subset hBR hRC, fun hconn ↦ ?_⟩
  have heq : R = G.closure B := Subset.antisymm hRC (closure_subset_of_isReachableSet hR hBR hconn)
  exact heq ▸ hconn
/-- When either `R` or `G.closure B` is bidirected-connected, any reachable set `R` containing `B`
with no fixable vertices in `R \ B` coincides with `G.closure B`. -/
theorem IsADMG.eq_closure_of_isBidirectedConnected [Finite V] {G : MixedGraph V} (hG : G.IsADMG)
    {B R : Set V} (hR : G.IsReachableSet R) (hBR : B ⊆ R)
    (hno : ∀ r ∈ R \ B, ¬ G.IsFixableIn R r) (hconn : G.IsBidirectedConnected (G.closure B)) :
    R = G.closure B :=
  Subset.antisymm
    (subset_closure_of_isDistAncClosed (hG.isDistAncClosed_of_forall_not_isFixableIn hBR hno))
    (closure_subset_of_isReachableSet hR hBR hconn)
/-- Fundamental intrinsic-closure equivalence in finite ADMGs: `G.closure B` is an intrinsic set in
`G` if and only if `G.closure B` is bidirected-connected in `G`. -/
theorem IsADMG.isIntrinsicSet_closure_iff [Finite V] {G : MixedGraph V} (hG : G.IsADMG)
    {B : Set V} : G.IsIntrinsicSet (G.closure B) ↔ G.IsBidirectedConnected (G.closure B) := by
  refine ⟨IsIntrinsicSet.isBidirectedConnected, fun hconn ↦ isIntrinsicSet_iff.mpr ⟨?_, hconn⟩⟩
  obtain ⟨R, hR, hBR, hno⟩ := G.exists_isReachableSet_forall_not_isFixableIn B
  exact hG.eq_closure_of_isBidirectedConnected hR hBR hno hconn ▸ hR
/-- In every finite ADMG `G`, the singleton closure `G.vertexClosure v` of every vertex `v` is an
intrinsic set, equal to every reachable set `R` containing `v` with no fixable elements outside
`{v}`. -/
theorem IsADMG.isIntrinsicSet_vertexClosure [Finite V] {G : MixedGraph V} (hG : G.IsADMG)
    (v : V) : G.IsIntrinsicSet (G.vertexClosure v) :=
  hG.isIntrinsicSet_closure_iff.mpr (G.isBidirectedConnected_vertexClosure v)
/-- Uniqueness of the singleton reachable closure: in a finite ADMG `G`, any reachable set `R`
containing `v` with no fixable vertices in `R \ {v}` equals `G.vertexClosure v`. -/
theorem IsADMG.eq_vertexClosure_of_forall_not_isFixableIn [Finite V] {G : MixedGraph V}
    (hG : G.IsADMG) {v : V} {R : Set V} (hR : G.IsReachableSet R) (hv : v ∈ R)
    (hno : ∀ r ∈ R \ {v}, ¬ G.IsFixableIn R r) : R = G.vertexClosure v :=
  hG.eq_closure_of_isBidirectedConnected hR (Set.singleton_subset_iff.mpr hv) hno
    (G.isBidirectedConnected_vertexClosure v)

end ReachableClosures

section AridAndMaximal
variable {V : Type*}
/-- A mixed graph `G` is arid if every vertex `v` has singleton closure
`G.vertexClosure v = {v}`. -/
def IsArid (G : MixedGraph V) : Prop :=
  ∀ v : V, G.vertexClosure v = {v}
theorem isArid_def (G : MixedGraph V) : G.IsArid = ∀ v : V, G.vertexClosure v = {v} := by rfl
@[simp, grind =] theorem isArid_iff {G : MixedGraph V} :
    G.IsArid ↔ ∀ v : V, G.vertexClosure v = {v} := by rfl
theorem IsArid.vertexClosure_eq {G : MixedGraph V} (h : G.IsArid) (v : V) :
    G.vertexClosure v = {v} := h v
/-- Every purely directed mixed graph `ofDigraph D` is arid. -/
theorem isArid_ofDigraph (D : Digraph V) : (ofDigraph D).IsArid := by
  intro v
  refine Subset.antisymm (fun x hx ↦ ?_) (Set.singleton_subset_iff.mpr (self_mem_vertexClosure _ v))
  have hdis := mem_district_iff.mp ((ofDigraph D).vertexClosure_subset_district v hx)
  rcases hdis with ⟨p⟩
  cases p with
  | nil => rfl
  | @cons _ _ _ hadj _ =>
    rw [bidir_ofDigraph] at hadj
    exact False.elim hadj
/-- Every purely bidirected mixed graph `ofSimpleGraph B` is arid. -/
theorem isArid_ofSimpleGraph (B : SimpleGraph V) : (ofSimpleGraph B).IsArid := by
  intro v
  refine Subset.antisymm (fun x hx ↦ ?_) (Set.singleton_subset_iff.mpr (self_mem_vertexClosure _ v))
  obtain ⟨u, hu, hdir⟩ :=
    mem_ancestors_iff.mp ((ofSimpleGraph B).vertexClosure_subset_ancestors v hx)
  rw [Set.mem_singleton_iff] at hu; subst u
  rcases ReflTransGen.cases_head hdir with rfl | ⟨_, hadj, _⟩
  · rfl
  · rw [dir_ofSimpleGraph] at hadj
    exact False.elim hadj
/-- The empty mixed graph `⊥` is arid. -/
theorem isArid_bot : (⊥ : MixedGraph V).IsArid := by
  rw [← ofDigraph_bot]
  exact isArid_ofDigraph ⊥
@[simp] theorem vertexClosure_bot (v : V) : (⊥ : MixedGraph V).vertexClosure v = {v} :=
  isArid_bot v
/-- Aridity is downward closed with respect to mixed-graph inclusion. -/
theorem IsArid.anti {G₁ G₂ : MixedGraph V} (hle : G₁ ≤ G₂) (h₂ : G₂.IsArid) : G₁.IsArid := by
  intro v
  refine Subset.antisymm ?_ (Set.singleton_subset_iff.mpr (G₁.self_mem_vertexClosure v))
  exact (vertexClosure_mono_graph hle v).trans (h₂ v).subset
private lemma mem_vertexClosure_of_dir_adj_of_bidir_adj {G : MixedGraph V} {u v : V}
    (hdir : G.dir.Adj u v) (hbi : G.bidir.Adj u v) : u ∈ G.vertexClosure v := by
  have hclosed : G.IsDistAncClosed {v} {u, v} := by
    refine ⟨Set.subset_insert u {v}, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · refine ⟨v, rfl, .inr rfl, ?_⟩
      rcases Set.mem_insert_iff.mp hx with rfl | hxv
      · exact SimpleGraph.Adj.reachable (induce_bidir_adj.mpr hbi)
      · have hxv' := Set.mem_singleton_iff.mp hxv; subst hxv'
        exact .refl _
    · refine ⟨v, rfl, .inr rfl, ?_⟩
      rcases Set.mem_insert_iff.mp hx with rfl | hxv
      · exact .single (induce_dir_adj.mpr hdir)
      · have hxv' := Set.mem_singleton_iff.mp hxv; subst hxv'
        exact .refl
  exact subset_closure_of_isDistAncClosed hclosed (.inl rfl)
/-- No arid mixed graph contains a bow (`u → v` or `v → u` simultaneously with `u ↔ v`). -/
theorem IsArid.not_hasBow {G : MixedGraph V} (h : G.IsArid) (u v : V) : ¬ G.HasBow u v := by
  rw [hasBow_iff]
  rintro ⟨hdir | hrev, hbi⟩
  · have hu : u ∈ G.vertexClosure v := mem_vertexClosure_of_dir_adj_of_bidir_adj hdir hbi
    rw [h v, Set.mem_singleton_iff] at hu
    exact hbi.ne hu
  · have hv : v ∈ G.vertexClosure u := mem_vertexClosure_of_dir_adj_of_bidir_adj hrev hbi.symm
    rw [h u, Set.mem_singleton_iff] at hv
    exact hbi.ne hv.symm
/-- Two distinct vertices `a` and `b` are densely connected in `G` if
`a ∈ G.parentSet (G.vertexClosure b)`, `b ∈ G.parentSet (G.vertexClosure a)`, or
`G.closure {a, b}` is bidirected-connected in `G`. -/
def DenselyConnected (G : MixedGraph V) (a b : V) : Prop :=
  a ≠ b ∧
    (a ∈ G.parentSet (G.vertexClosure b) ∨
      b ∈ G.parentSet (G.vertexClosure a) ∨
      G.IsBidirectedConnected (G.closure {a, b}))
theorem denselyConnected_def (G : MixedGraph V) (a b : V) :
    G.DenselyConnected a b =
      (a ≠ b ∧
        (a ∈ G.parentSet (G.vertexClosure b) ∨
          b ∈ G.parentSet (G.vertexClosure a) ∨
          G.IsBidirectedConnected (G.closure {a, b}))) := by rfl
@[grind =] theorem denselyConnected_iff {G : MixedGraph V} {a b : V} :
    G.DenselyConnected a b ↔
      a ≠ b ∧
        (a ∈ G.parentSet (G.vertexClosure b) ∨
          b ∈ G.parentSet (G.vertexClosure a) ∨
          G.IsBidirectedConnected (G.closure {a, b})) := by rfl
theorem DenselyConnected.ne {G : MixedGraph V} {a b : V} (h : G.DenselyConnected a b) : a ≠ b :=
  h.1
@[simp] theorem not_denselyConnected_self (G : MixedGraph V) (v : V) :
    ¬ G.DenselyConnected v v := fun h ↦ h.1 rfl
/-- Dense connectivity is symmetric in its two vertex arguments. -/
@[symm] theorem DenselyConnected.symm {G : MixedGraph V} {a b : V} (h : G.DenselyConnected a b) :
    G.DenselyConnected b a := by
  rcases h with ⟨hne, h1 | h2 | h3⟩
  · exact ⟨hne.symm, .inr (.inl h1)⟩
  · exact ⟨hne.symm, .inl h2⟩
  · exact ⟨hne.symm, .inr (.inr (Set.pair_comm a b ▸ h3))⟩
theorem denselyConnected_comm {G : MixedGraph V} {a b : V} :
    G.DenselyConnected a b ↔ G.DenselyConnected b a :=
  ⟨DenselyConnected.symm, DenselyConnected.symm⟩
private lemma isBidirectedConnected_closure_pair_iff {G : MixedGraph V} {a b : V} :
    G.IsBidirectedConnected (G.closure {a, b}) ↔
      (G.induce (G.closure {a, b})).bidir.Reachable
        ⟨a, G.subset_closure {a, b} (.inl rfl)⟩
        ⟨b, G.subset_closure {a, b} (.inr rfl)⟩ := by
  rw [isBidirectedConnected_induce_iff]
  refine ⟨fun h ↦ h.2 _ _, fun hab ↦ ⟨⟨a, G.subset_closure {a, b} (.inl rfl)⟩, fun u hu v hv ↦ ?_⟩⟩
  obtain ⟨c₁, hc₁, hc₁C, huc₁⟩ := (G.isDistAncClosed_closure {a, b}).2.1 hu
  obtain ⟨c₂, hc₂, hc₂C, hvc₂⟩ := (G.isDistAncClosed_closure {a, b}).2.1 hv
  have hc₁₂ : (G.induce (G.closure {a, b})).bidir.Reachable ⟨c₁, hc₁C⟩ ⟨c₂, hc₂C⟩ := by
    rcases Set.mem_insert_iff.mp hc₁ with rfl | hc₁b
    · rcases Set.mem_insert_iff.mp hc₂ with rfl | hc₂b
      · exact .refl _
      · have h₂ := Set.mem_singleton_iff.mp hc₂b; subst h₂; exact hab
    · have h₁ := Set.mem_singleton_iff.mp hc₁b; subst h₁
      rcases Set.mem_insert_iff.mp hc₂ with rfl | hc₂b
      · exact hab.symm
      · have h₂ := Set.mem_singleton_iff.mp hc₂b; subst h₂; exact .refl _
  exact (huc₁.trans hc₁₂).trans hvc₂.symm
/-- Every adjacent vertex pair in `G` is densely connected in `G`. -/
theorem Adj.denselyConnected {G : MixedGraph V} {a b : V} (h : G.Adj a b) :
    G.DenselyConnected a b := by
  rcases adj_iff.mp h with ⟨hne, hdir | hrev | hbi⟩
  · exact ⟨hne, .inl (mem_parentSet_iff.mpr ⟨b, G.self_mem_vertexClosure b, hdir⟩)⟩
  · exact ⟨hne, .inr (.inl (mem_parentSet_iff.mpr ⟨a, G.self_mem_vertexClosure a, hrev⟩))⟩
  · refine ⟨hne, .inr (.inr (isBidirectedConnected_closure_pair_iff.mpr ?_))⟩
    exact SimpleGraph.Adj.reachable (induce_bidir_adj.mpr hbi)
/-- Dense connectivity is monotone with respect to mixed-graph inclusion `G₁ ≤ G₂`. -/
theorem DenselyConnected.mono {G₁ G₂ : MixedGraph V} (hle : G₁ ≤ G₂) {a b : V}
    (h : G₁.DenselyConnected a b) : G₂.DenselyConnected a b := by
  rcases h with ⟨hne, hpa₁ | hpa₂ | hconn⟩
  · obtain ⟨w, hw, haw⟩ := mem_parentSet_iff.mp hpa₁
    exact ⟨hne, .inl (mem_parentSet_iff.mpr
      ⟨w, vertexClosure_mono_graph hle b hw, (le_iff.mp hle).1 haw⟩)⟩
  · obtain ⟨w, hw, hbw⟩ := mem_parentSet_iff.mp hpa₂
    exact ⟨hne, .inr (.inl (mem_parentSet_iff.mpr
      ⟨w, vertexClosure_mono_graph hle a hw, (le_iff.mp hle).1 hbw⟩))⟩
  · refine ⟨hne, .inr (.inr (isBidirectedConnected_closure_pair_iff.mpr ?_))⟩
    have hab := isBidirectedConnected_closure_pair_iff.mp hconn
    exact induce_bidir_reachable_mono (closure_mono_graph hle {a, b})
      (induce_bidir_reachable_mono_graph hle hab)
/-- Structural dichotomy for a reachable set `R` terminally fixed outside a non-densely-connected
pair `{v, w}` in a finite ADMG `G`: on `H := G.induce R`, `R` is not bidirected-connected, the
districts of `v` and `w` partition `H` into disjoint ancestral districts of `v` and `w`, at least
one of `v` or `w` is a directed sink of `H`, both `v` and `w` are fixable in `R`, and
`G.vertexClosure v ⊆ R \ {w}` with `w ∉ G.parentSet (G.vertexClosure v)`. -/
theorem IsADMG.pair_dichotomy_of_not_denselyConnected [Finite V] {G : MixedGraph V} (hG : G.IsADMG)
    {v w : V} (hne : v ≠ w) (hnd : ¬ G.DenselyConnected v w) {R : Set V}
    (hR : G.IsReachableSet R) (hvw : ({v, w} : Set V) ⊆ R)
    (hno : ∀ r ∈ R \ {v, w}, ¬ G.IsFixableIn R r) :
    let hvR : v ∈ R := hvw (.inl rfl)
    let hwR : w ∈ R := hvw (.inr rfl)
    let H := G.induce R
    ¬ G.IsBidirectedConnected R ∧
      Disjoint (H.district ⟨v, hvR⟩) (H.district ⟨w, hwR⟩) ∧
      H.district ⟨v, hvR⟩ ∪ H.district ⟨w, hwR⟩ = Set.univ ∧
      H.district ⟨v, hvR⟩ ⊆ H.ancestors {⟨v, hvR⟩} ∧
      H.district ⟨w, hwR⟩ ⊆ H.ancestors {⟨w, hwR⟩} ∧
      (H.children ⟨v, hvR⟩ = ∅ ∨ H.children ⟨w, hwR⟩ = ∅) ∧
      G.IsFixableIn R v ∧ G.IsFixableIn R w ∧
      G.vertexClosure v ⊆ R \ {w} ∧
      w ∉ G.parentSet (G.vertexClosure v) := by
  intro hvR hwR H
  have hH : H.IsADMG := hG.induce R
  have hnconnC : ¬ G.IsBidirectedConnected (G.closure {v, w}) :=
    fun hc ↦ hnd ⟨hne, .inr (.inr hc)⟩
  have hnconnR : ¬ G.IsBidirectedConnected R :=
    fun hc ↦ hnconnC ((hG.isBidirectedConnected_iff_closure hR hvw hno).mp hc)
  have hclosed := hG.isDistAncClosed_of_forall_not_isFixableIn hvw hno
  have hcover : H.district ⟨v, hvR⟩ ∪ H.district ⟨w, hwR⟩ = Set.univ := by
    ext u
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    obtain ⟨b, hb, hbR, hub⟩ := hclosed.2.1 u.property
    rcases Set.mem_insert_iff.mp hb with rfl | hbw
    · exact .inl (mem_district_iff.mpr hub.symm)
    · have hbw' := Set.mem_singleton_iff.mp hbw; subst hbw'
      exact .inr (mem_district_iff.mpr hub.symm)
  have hdisj : Disjoint (H.district ⟨v, hvR⟩) (H.district ⟨w, hwR⟩) := by
    rcases H.district_eq_or_disjoint ⟨v, hvR⟩ ⟨w, hwR⟩ with heq | hdis
    · exfalso
      apply hnconnR
      rw [isBidirectedConnected_induce_iff]
      refine ⟨⟨v, hvR⟩, fun x hx y hy ↦ ?_⟩
      have hall : H.district ⟨v, hvR⟩ = Set.univ := by simpa [heq] using hcover
      have hxv := mem_district_iff.mp ((hall.symm ▸ trivial : (⟨x, hx⟩ : R) ∈ H.district ⟨v, hvR⟩))
      have hyv := mem_district_iff.mp ((hall.symm ▸ trivial : (⟨y, hy⟩ : R) ∈ H.district ⟨v, hvR⟩))
      exact hxv.symm.trans hyv
    · exact hdis
  have hnoH : ∀ u : R, u ≠ ⟨v, hvR⟩ → u ≠ ⟨w, hwR⟩ → ¬ H.IsFixable u := by
    intro u huv huw hfix
    have hun : u.val ∉ ({v, w} : Set V) := by
      intro hm
      rcases Set.mem_insert_iff.mp hm with h1 | h2
      · exact huv (Subtype.ext h1)
      · exact huw (Subtype.ext (Set.mem_singleton_iff.mp h2))
    exact hno u.val ⟨u.property, hun⟩
      (isFixableIn_iff_isFixable_induce.mpr ⟨u.property, hfix⟩)
  have hanc_sub : ∀ (a b : R), a ≠ b → Disjoint (H.district a) (H.district b) →
      (∀ u : R, u ≠ a → u ≠ b → ¬ H.IsFixable u) → H.district a ⊆ H.ancestors {a} := by
    intro a b hab hdisab hnoab
    by_contra hnsub
    have hT : (H.district a \ H.ancestors {a}).Nonempty := Set.nonempty_of_not_subset hnsub
    obtain ⟨u, ⟨huD, hunA⟩, humax⟩ := exists_mem_forall_not_transGen hH hT
    have hua : u ≠ a := fun h ↦ hunA (h ▸ H.subset_ancestors {a} rfl)
    have hub : u ≠ b := fun h ↦ Set.disjoint_left.mp hdisab huD (h ▸ H.self_mem_district b)
    refine hnoab u hua hub (isFixable_iff_forall.mpr fun z hbi hdir ↦ ?_)
    have hzD : z ∈ H.district a := mem_district_iff.mpr ((mem_district_iff.mp huD).trans hbi)
    have hznA : z ∉ H.ancestors {a} := fun hzA ↦ by
      obtain ⟨c, hc, hza⟩ := mem_ancestors_iff.mp hzA
      exact hunA (mem_ancestors_iff.mpr ⟨c, hc, hdir.trans hza⟩)
    rcases ReflTransGen.cases_head hdir with rfl | ⟨y, huy, hyz⟩
    · rfl
    · exact False.elim (humax z ⟨hzD, hznA⟩ (TransGen.head' huy hyz))
  have hvne : (⟨v, hvR⟩ : R) ≠ ⟨w, hwR⟩ := fun h ↦ hne (congrArg Subtype.val h)
  have hanc_v : H.district ⟨v, hvR⟩ ⊆ H.ancestors {⟨v, hvR⟩} :=
    hanc_sub ⟨v, hvR⟩ ⟨w, hwR⟩ hvne hdisj hnoH
  have hanc_w : H.district ⟨w, hwR⟩ ⊆ H.ancestors {⟨w, hwR⟩} :=
    hanc_sub ⟨w, hwR⟩ ⟨v, hvR⟩ hvne.symm hdisj.symm (fun u uw uv ↦ hnoH u uv uw)
  have hsink : H.children ⟨v, hvR⟩ = ∅ ∨ H.children ⟨w, hwR⟩ = ∅ := by
    have _ : Nonempty R := ⟨⟨v, hvR⟩⟩
    obtain ⟨s, hs⟩ := hH.isAcyclic_dir.exists_isSink
    have hch : H.children s = ∅ := children_eq_empty_iff_isSink.mpr hs
    have hfixs : H.IsFixable s := isFixable_of_children_eq_empty hch
    by_cases hsv : s = ⟨v, hvR⟩
    · exact .inl (hsv ▸ hch)
    · by_cases hsw : s = ⟨w, hwR⟩
      · exact .inr (hsw ▸ hch)
      · exact False.elim (hnoH s hsv hsw hfixs)
  have hfix_v : G.IsFixableIn R v := by
    rw [isFixableIn_iff_isFixable_induce]
    refine ⟨hvR, isFixable_iff_forall.mpr fun u hbi hdir ↦ ?_⟩
    obtain ⟨c, hc, huv⟩ := mem_ancestors_iff.mp (hanc_v (mem_district_iff.mpr hbi))
    rw [Set.mem_singleton_iff] at hc; subst hc
    exact (hH.isAcyclic_dir.eq_of_reflTransGen hdir huv).symm
  have hfix_w : G.IsFixableIn R w := by
    rw [isFixableIn_iff_isFixable_induce]
    refine ⟨hwR, isFixable_iff_forall.mpr fun u hbi hdir ↦ ?_⟩
    obtain ⟨c, hc, huw⟩ := mem_ancestors_iff.mp (hanc_w (mem_district_iff.mpr hbi))
    rw [Set.mem_singleton_iff] at hc; subst hc
    exact (hH.isAcyclic_dir.eq_of_reflTransGen hdir huw).symm
  have hvcl : G.vertexClosure v ⊆ R \ {w} :=
    vertexClosure_subset_of_isReachableSet (hR.sdiff_singleton hfix_w) ⟨hvR, hne⟩
  have hnwpa : w ∉ G.parentSet (G.vertexClosure v) :=
    fun hwpa ↦ hnd ⟨hne, .inr (.inl hwpa)⟩
  exact ⟨hnconnR, hdisj, hcover, hanc_v, hanc_w, hsink, hfix_v, hfix_w, hvcl, hnwpa⟩
/-- Under the hypotheses of `pair_dichotomy_of_not_denselyConnected`, if `w` has at least one child
in `H := G.induce R`, every child of `w` in `H` lies in the district (and ancestor set) of `v`, so
`v` is a strict directed descendant of `w` in `H` and `G.vertexClosure v ⊂ R \ {w}`. -/
theorem IsADMG.transGen_of_children_nonempty_of_not_denselyConnected [Finite V] {G : MixedGraph V}
    (hG : G.IsADMG) {v w : V} (hne : v ≠ w) (hnd : ¬ G.DenselyConnected v w) {R : Set V}
    (hR : G.IsReachableSet R) (hvw : ({v, w} : Set V) ⊆ R)
    (hno : ∀ r ∈ R \ {v, w}, ¬ G.IsFixableIn R r)
    (hchw : (G.induce R).children ⟨w, hvw (.inr rfl)⟩ ≠ ∅) :
    let hvR : v ∈ R := hvw (.inl rfl)
    let hwR : w ∈ R := hvw (.inr rfl)
    let H := G.induce R
    ⟨v, hvR⟩ ∈ H.descendants {⟨w, hwR⟩} \ {⟨w, hwR⟩} ∧ G.vertexClosure v ⊂ R \ {w} := by
  intro hvR hwR H
  obtain ⟨_, _, hcover, hanc_v, hanc_w, _, _, _, hvcl, hnwpa⟩ :=
    hG.pair_dichotomy_of_not_denselyConnected hne hnd hR hvw hno
  obtain ⟨c, hc⟩ := Set.ne_empty_iff_nonempty.mp hchw
  have hc_adj : H.dir.Adj ⟨w, hwR⟩ c := mem_children_iff.mp hc
  have hc_mem : c ∈ H.district ⟨v, hvR⟩ ∪ H.district ⟨w, hwR⟩ := hcover.symm ▸ trivial
  have hc_dv : c ∈ H.district ⟨v, hvR⟩ := by
    rcases hc_mem with hdv | hdw
    · exact hdv
    · obtain ⟨u, hu, hcw⟩ := mem_ancestors_iff.mp (hanc_w hdw)
      rw [Set.mem_singleton_iff] at hu; subst hu
      exact False.elim ((hG.induce R).isAcyclic_dir.not_transGen_self _ (TransGen.head' hc_adj hcw))
  obtain ⟨u, hu, hcv⟩ := mem_ancestors_iff.mp (hanc_v hc_dv)
  rw [Set.mem_singleton_iff] at hu; subst hu
  have hvne : (⟨v, hvR⟩ : R) ≠ ⟨w, hwR⟩ := fun h ↦ hne (congrArg Subtype.val h)
  have hdesc : ⟨v, hvR⟩ ∈ H.descendants {⟨w, hwR⟩} \ {⟨w, hwR⟩} :=
    ⟨mem_descendants_iff.mpr ⟨⟨w, hwR⟩, rfl, .head hc_adj hcv⟩, hvne⟩
  have hcw_ne : c.val ≠ w := fun h ↦
    (hG.induce R).isLoopless_dir.ne_of_adj hc_adj (Subtype.ext h.symm)
  have hcncl : c.val ∉ G.vertexClosure v :=
    fun hcl ↦ hnwpa (mem_parentSet_iff.mpr ⟨c.val, hcl, induce_dir_adj.mp hc_adj⟩)
  exact ⟨hdesc, ssubset_iff_subset_not_subset.mpr
    ⟨hvcl, fun hsub ↦ hcncl (hsub ⟨c.property, hcw_ne⟩)⟩⟩
/-- A mixed graph `G` is maximal if every densely connected pair of vertices is adjacent in `G`. -/
def IsMaximal (G : MixedGraph V) : Prop :=
  ∀ ⦃a b : V⦄, G.DenselyConnected a b → G.Adj a b
theorem isMaximal_def (G : MixedGraph V) :
    G.IsMaximal = ∀ ⦃a b : V⦄, G.DenselyConnected a b → G.Adj a b := by rfl
@[grind =] theorem isMaximal_iff {G : MixedGraph V} :
    G.IsMaximal ↔ ∀ ⦃a b : V⦄, G.DenselyConnected a b → G.Adj a b := by rfl
/-- In a maximal mixed graph, adjacency coincides with dense connectivity. -/
theorem IsMaximal.adj_iff_denselyConnected {G : MixedGraph V} (h : G.IsMaximal) {a b : V} :
    G.Adj a b ↔ G.DenselyConnected a b :=
  ⟨Adj.denselyConnected, fun hd ↦ h hd⟩
/-- The maximal arid projection `G†` of a mixed graph `G`, with directed arcs
`a ∈ G.parentSet (G.vertexClosure b)` and bow-free bidirected edges on remaining pairs whose
two-vertex closure `G.closure {a, b}` is bidirected-connected in `G`. -/
def aridProjection (G : MixedGraph V) : MixedGraph V where
  directed := ⟨fun a b ↦ a ∈ G.parentSet (G.vertexClosure b)⟩
  bidirected :=
    { Adj := fun a b ↦
        a ≠ b ∧ G.IsBidirectedConnected (G.closure {a, b}) ∧
          a ∉ G.parentSet (G.vertexClosure b) ∧ b ∉ G.parentSet (G.vertexClosure a)
      symm := ⟨fun a b ⟨hne, hc, h1, h2⟩ ↦ ⟨hne.symm, Set.pair_comm a b ▸ hc, h2, h1⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
@[simp, grind =] theorem aridProjection_dir_adj (G : MixedGraph V) (a b : V) :
    G.aridProjection.dir.Adj a b ↔ a ∈ G.parentSet (G.vertexClosure b) := by rfl
@[simp, grind =] theorem aridProjection_bidir_adj (G : MixedGraph V) (a b : V) :
    G.aridProjection.bidir.Adj a b ↔
      a ≠ b ∧ G.IsBidirectedConnected (G.closure {a, b}) ∧
        a ∉ G.parentSet (G.vertexClosure b) ∧ b ∉ G.parentSet (G.vertexClosure a) := by rfl
/-- Every directed arc of `G` persists in `G.aridProjection`. -/
theorem le_dir_aridProjection (G : MixedGraph V) : G.dir ≤ G.aridProjection.dir :=
  fun _ b hadj ↦ mem_parentSet_iff.mpr ⟨b, G.self_mem_vertexClosure b, hadj⟩
/-- The maximal arid projection `G.aridProjection` never contains a bow. -/
theorem not_hasBow_aridProjection (G : MixedGraph V) (a b : V) :
    ¬ G.aridProjection.HasBow a b := by
  rw [hasBow_iff, aridProjection_dir_adj, aridProjection_dir_adj, aridProjection_bidir_adj]
  rintro ⟨hdir | hrev, _, _, hn1, hn2⟩
  exacts [hn1 hdir, hn2 hrev]
/-- Nonempty directed reachability in `G.aridProjection` coincides with that in `G`. -/
@[simp] theorem transGen_aridProjection_dir_iff (G : MixedGraph V) {a b : V} :
    TransGen G.aridProjection.dir.Adj a b ↔ TransGen G.dir.Adj a b := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | single hadj => exact transGen_of_mem_parentSet_vertexClosure hadj
    | tail _ hadj ih => exact ih.trans (transGen_of_mem_parentSet_vertexClosure hadj)
  · induction h with
    | single hadj => exact .single (G.le_dir_aridProjection hadj)
    | tail _ hadj ih => exact ih.tail (G.le_dir_aridProjection hadj)
/-- Inclusive directed reachability in `G.aridProjection` coincides with that in `G`. -/
@[simp] theorem reflTransGen_aridProjection_dir_iff (G : MixedGraph V) {a b : V} :
    ReflTransGen G.aridProjection.dir.Adj a b ↔ ReflTransGen G.dir.Adj a b := by
  rw [reflTransGen_iff_eq_or_transGen, reflTransGen_iff_eq_or_transGen,
    transGen_aridProjection_dir_iff]
@[simp] theorem ancestors_aridProjection (G : MixedGraph V) (S : Set V) :
    G.aridProjection.ancestors S = G.ancestors S := by
  ext u
  simp only [mem_ancestors_iff, reflTransGen_aridProjection_dir_iff]
@[simp] theorem descendants_aridProjection (G : MixedGraph V) (S : Set V) :
    G.aridProjection.descendants S = G.descendants S := by
  ext w
  simp only [mem_descendants_iff, reflTransGen_aridProjection_dir_iff]
@[simp] theorem isAcyclic_aridProjection_dir_iff {G : MixedGraph V} :
    G.aridProjection.dir.IsAcyclic ↔ G.dir.IsAcyclic := by
  simp [Digraph.isAcyclic_iff]
/-- `G.aridProjection` is an ADMG if and only if `G` is an ADMG. -/
theorem isADMG_aridProjection_iff {G : MixedGraph V} :
    G.aridProjection.IsADMG ↔ G.IsADMG := by
  simp [isADMG_iff]
/-- If `G` is an ADMG, then its maximal arid projection `G.aridProjection` is an ADMG. -/
theorem IsADMG.aridProjection {G : MixedGraph V} (hG : G.IsADMG) : G.aridProjection.IsADMG :=
  isADMG_aridProjection_iff.mpr hG
/-- In an ADMG `G`, every directed arc of `G.aridProjection` connects distinct vertices. -/
theorem IsADMG.ne_of_aridProjection_dir_adj {G : MixedGraph V} (hG : G.IsADMG) {a b : V}
    (h : G.aridProjection.dir.Adj a b) : a ≠ b :=
  hG.isAcyclic_dir.ne_of_transGen (transGen_of_mem_parentSet_vertexClosure h)
/-- Total adjacency in `G.aridProjection` coincides with dense connectivity in `G`. -/
theorem aridProjection_adj_iff_denselyConnected (G : MixedGraph V) {a b : V} :
    G.aridProjection.Adj a b ↔ G.DenselyConnected a b := by
  simp only [adj_iff, aridProjection_dir_adj, aridProjection_bidir_adj, denselyConnected_iff]
  refine ⟨fun ⟨hne, h⟩ ↦ ⟨hne, ?_⟩, fun ⟨hne, h⟩ ↦ ⟨hne, ?_⟩⟩
  · rcases h with h1 | h2 | ⟨_, h3, _⟩
    exacts [.inl h1, .inr (.inl h2), .inr (.inr h3)]
  · by_cases h1 : a ∈ G.parentSet (G.vertexClosure b)
    · exact .inl h1
    · by_cases h2 : b ∈ G.parentSet (G.vertexClosure a)
      · exact .inr (.inl h2)
      · rcases h with h1' | h2' | h3
        exacts [absurd h1' h1, absurd h2' h2, .inr (.inr ⟨hne, h3, h1, h2⟩)]
private def aridLiftSet (G : MixedGraph V) (C' : Set V) : Set V :=
  (⋃ u ∈ C', G.vertexClosure u) ∪
    (⋃ (x ∈ C') (y ∈ C') (_ : G.aridProjection.bidir.Adj x y), G.closure {x, y})
private lemma subset_aridLiftSet_vertexClosure {G : MixedGraph V} {C' : Set V} {u : V}
    (hu : u ∈ C') : G.vertexClosure u ⊆ aridLiftSet G C' :=
  (Set.subset_biUnion_of_mem hu).trans Set.subset_union_left
private lemma mem_aridLiftSet_of_mem {G : MixedGraph V} {C' : Set V} {u : V} (hu : u ∈ C') :
    u ∈ aridLiftSet G C' :=
  subset_aridLiftSet_vertexClosure hu (G.self_mem_vertexClosure u)
private lemma subset_aridLiftSet_closure_pair {G : MixedGraph V} {C' : Set V} {x y : V}
    (hx : x ∈ C') (hy : y ∈ C') (hadj : G.aridProjection.bidir.Adj x y) :
    G.closure {x, y} ⊆ aridLiftSet G C' := by
  intro z hz
  exact .inr (Set.mem_iUnion₂.mpr ⟨x, hx, Set.mem_iUnion₂.mpr ⟨y, hy,
    Set.mem_iUnion.mpr ⟨hadj, hz⟩⟩⟩)
private lemma aridLiftSet_bidir_reachable {G : MixedGraph V} {C' : Set V} {u v : C'}
    (hr : (G.aridProjection.induce C').bidir.Reachable u v) :
    (G.induce (aridLiftSet G C')).bidir.Reachable
      ⟨u.val, mem_aridLiftSet_of_mem u.property⟩ ⟨v.val, mem_aridLiftSet_of_mem v.property⟩ := by
  rcases hr with ⟨p⟩
  induction p with
  | nil => exact .refl _
  | @cons x y _ hadj _ ih =>
    have hxy : G.aridProjection.bidir.Adj x.val y.val := induce_bidir_adj.mp hadj
    have hsub := subset_aridLiftSet_closure_pair x.property y.property hxy
    have hconn := (isBidirectedConnected_induce_iff.mp hxy.2.1).2
      (G.subset_closure {x.val, y.val} (.inl rfl)) (G.subset_closure {x.val, y.val} (.inr rfl))
    exact (induce_bidir_reachable_mono hsub hconn).trans ih
private lemma aridLiftSet_dir_reflTransGen {G : MixedGraph V} {C' : Set V} {u v : C'}
    (hr : ReflTransGen (G.aridProjection.induce C').dir.Adj u v) :
    ReflTransGen (G.induce (aridLiftSet G C')).dir.Adj
      ⟨u.val, mem_aridLiftSet_of_mem u.property⟩ ⟨v.val, mem_aridLiftSet_of_mem v.property⟩ := by
  induction hr with
  | refl => exact .refl
  | @tail x y _ hadj ih =>
    have hadj' : G.aridProjection.dir.Adj x.val y.val := induce_dir_adj.mp hadj
    obtain ⟨z, hzy, hxz⟩ := mem_parentSet_iff.mp hadj'
    have hsub := subset_aridLiftSet_vertexClosure (G := G) y.property
    have hzW : z ∈ aridLiftSet G C' := hsub hzy
    have hstep : (G.induce (aridLiftSet G C')).dir.Adj
        ⟨x.val, mem_aridLiftSet_of_mem x.property⟩ ⟨z, hzW⟩ := induce_dir_adj.mpr hxz
    have hrest := induce_dir_reflTransGen_mono hsub (reflTransGen_induce_vertexClosure hzy)
    exact ih.trans (.head hstep hrest)
private lemma isDistAncClosed_aridLiftSet {G : MixedGraph V} {B C' : Set V}
    (hC' : G.aridProjection.IsDistAncClosed B C') :
    G.IsDistAncClosed B (aridLiftSet G C') := by
  have hsubC' : C' ⊆ aridLiftSet G C' := fun _ hu ↦ mem_aridLiftSet_of_mem hu
  refine ⟨hC'.1.trans hsubC', fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · rcases hw with hwu | hwxy
    · obtain ⟨u, huC', hwu⟩ := Set.mem_iUnion₂.mp hwu
      obtain ⟨b₁, hb₁, _, hbi₁⟩ := (G.isDistAncClosed_closure {u}).2.1 hwu
      rw [Set.mem_singleton_iff] at hb₁; subst hb₁
      obtain ⟨b, hbB, hbC', hbi₂⟩ := hC'.2.1 huC'
      exact ⟨b, hbB, hsubC' hbC',
        (induce_bidir_reachable_mono (subset_aridLiftSet_vertexClosure huC') hbi₁).trans
          (aridLiftSet_bidir_reachable hbi₂)⟩
    · obtain ⟨x, hxC', hwxy⟩ := Set.mem_iUnion₂.mp hwxy
      obtain ⟨y, hyC', hwxy⟩ := Set.mem_iUnion₂.mp hwxy
      obtain ⟨hadj, hwxy⟩ := Set.mem_iUnion.mp hwxy
      obtain ⟨u, hu, _, hbi₁⟩ := (G.isDistAncClosed_closure {x, y}).2.1 hwxy
      have huC' : u ∈ C' := by
        rcases Set.mem_insert_iff.mp hu with rfl | huy
        · exact hxC'
        · exact Set.mem_singleton_iff.mp huy ▸ hyC'
      obtain ⟨b, hbB, hbC', hbi₂⟩ := hC'.2.1 huC'
      exact ⟨b, hbB, hsubC' hbC',
        (induce_bidir_reachable_mono (subset_aridLiftSet_closure_pair hxC' hyC' hadj) hbi₁).trans
          (aridLiftSet_bidir_reachable hbi₂)⟩
  · rcases hw with hwu | hwxy
    · obtain ⟨u, huC', hwu⟩ := Set.mem_iUnion₂.mp hwu
      have hdir₁ := reflTransGen_induce_vertexClosure hwu
      obtain ⟨b, hbB, hbC', hdir₂⟩ := hC'.2.2 huC'
      exact ⟨b, hbB, hsubC' hbC',
        (induce_dir_reflTransGen_mono (subset_aridLiftSet_vertexClosure huC') hdir₁).trans
          (aridLiftSet_dir_reflTransGen hdir₂)⟩
    · obtain ⟨x, hxC', hwxy⟩ := Set.mem_iUnion₂.mp hwxy
      obtain ⟨y, hyC', hwxy⟩ := Set.mem_iUnion₂.mp hwxy
      obtain ⟨hadj, hwxy⟩ := Set.mem_iUnion.mp hwxy
      obtain ⟨u, hu, _, hdir₁⟩ := (G.isDistAncClosed_closure {x, y}).2.2 hwxy
      have huC' : u ∈ C' := by
        rcases Set.mem_insert_iff.mp hu with rfl | huy
        · exact hxC'
        · exact Set.mem_singleton_iff.mp huy ▸ hyC'
      obtain ⟨b, hbB, hbC', hdir₂⟩ := hC'.2.2 huC'
      exact ⟨b, hbB, hsubC' hbC',
        (induce_dir_reflTransGen_mono (subset_aridLiftSet_closure_pair hxC' hyC' hadj) hdir₁).trans
          (aridLiftSet_dir_reflTransGen hdir₂)⟩
/-- Every closure in `G.aridProjection` is contained in the corresponding closure in `G`. -/
theorem aridProjection_closure_subset_closure (G : MixedGraph V) (B : Set V) :
    G.aridProjection.closure B ⊆ G.closure B := by
  have hclosed := isDistAncClosed_aridLiftSet (G.aridProjection.isDistAncClosed_closure B)
  exact Subset.trans (fun _ hu ↦ mem_aridLiftSet_of_mem hu)
    (subset_closure_of_isDistAncClosed hclosed)
/-- The maximal arid projection `G.aridProjection` of any mixed graph `G` is arid. -/
theorem isArid_aridProjection (G : MixedGraph V) : G.aridProjection.IsArid := by
  intro v
  let C' := G.aridProjection.vertexClosure v
  have hsub : C' ⊆ G.vertexClosure v := G.aridProjection_closure_subset_closure {v}
  have hnobidir : ∀ u ∈ C', ¬ G.aridProjection.bidir.Adj v u := by
    intro u huC' hvu
    have huv := hvu.symm
    have hu_mem : u ∈ G.vertexClosure v := hsub huC'
    have hdir := reflTransGen_induce_vertexClosure hu_mem
    rcases ReflTransGen.cases_head hdir with heq | ⟨z, huz, _⟩
    · exact huv.1 (congrArg Subtype.val heq)
    · exact huv.2.2.1 (mem_parentSet_iff.mpr ⟨z.val, z.property, induce_dir_adj.mp huz⟩)
  refine Subset.antisymm (fun x hx ↦ ?_)
    (Set.singleton_subset_iff.mpr (G.aridProjection.self_mem_vertexClosure v))
  have hconn := (isBidirectedConnected_induce_iff.mp
    (G.aridProjection.isBidirectedConnected_vertexClosure v)).2
    (G.aridProjection.self_mem_vertexClosure v) hx
  rcases hconn with ⟨p⟩
  cases p with
  | nil => rfl
  | @cons _ w _ hadj _ =>
    exact False.elim (hnobidir w.val w.property (induce_bidir_adj.mp hadj))
/-- The maximal arid projection `G.aridProjection` of any mixed graph `G` is maximal. -/
theorem isMaximal_aridProjection (G : MixedGraph V) : G.aridProjection.IsMaximal := by
  intro a b hd
  have harid := G.isArid_aridProjection
  rcases hd with ⟨hne, hpa₁ | hpa₂ | hconn'⟩
  · rw [harid b, parentSet_singleton, mem_parents_iff] at hpa₁
    exact adj_iff.mpr ⟨hne, .inl hpa₁⟩
  · rw [harid a, parentSet_singleton, mem_parents_iff] at hpa₂
    exact adj_iff.mpr ⟨hne, .inr (.inl hpa₂)⟩
  · rw [aridProjection_adj_iff_denselyConnected]
    refine ⟨hne, .inr (.inr (isBidirectedConnected_closure_pair_iff.mpr ?_))⟩
    let C' := G.aridProjection.closure {a, b}
    have hab' := isBidirectedConnected_closure_pair_iff.mp hconn'
    have hlift := aridLiftSet_bidir_reachable hab'
    have hWsub : aridLiftSet G C' ⊆ G.closure {a, b} :=
      subset_closure_of_isDistAncClosed
        (isDistAncClosed_aridLiftSet (G.aridProjection.isDistAncClosed_closure {a, b}))
    exact induce_bidir_reachable_mono hWsub hlift
/-- Dense connectivity is invariant under passing to `G.aridProjection`. -/
@[simp] theorem denselyConnected_aridProjection_iff (G : MixedGraph V) {a b : V} :
    G.aridProjection.DenselyConnected a b ↔ G.DenselyConnected a b :=
  G.isMaximal_aridProjection.adj_iff_denselyConnected.symm.trans
    G.aridProjection_adj_iff_denselyConnected
/-- Every arid and maximal mixed graph is a fixed point of `aridProjection`. -/
theorem aridProjection_eq_self_of_isArid_of_isMaximal {G : MixedGraph V} (harid : G.IsArid)
    (hmax : G.IsMaximal) : G.aridProjection = G := by
  ext a b
  · simp [harid b]
  · simp only [aridProjection_bidir_adj, harid a, harid b, parentSet_singleton, mem_parents_iff]
    refine ⟨fun ⟨hne, hconn, hna, hnb⟩ ↦ ?_, fun hbi ↦ ?_⟩
    · rcases adj_iff.mp (hmax ⟨hne, .inr (.inr hconn)⟩) with ⟨_, h1 | h2 | h3⟩
      exacts [absurd h1 hna, absurd h2 hnb, h3]
    · refine ⟨hbi.ne,
        isBidirectedConnected_closure_pair_iff.mpr
          (SimpleGraph.Adj.reachable (induce_bidir_adj.mpr hbi)),
        fun hd ↦ harid.not_hasBow a b (hasBow_iff.mpr ⟨.inl hd, hbi⟩),
        fun hd ↦ harid.not_hasBow a b (hasBow_iff.mpr ⟨.inr hd, hbi⟩)⟩
/-- The maximal arid projection operator `aridProjection` is idempotent. -/
@[simp] theorem aridProjection_idem (G : MixedGraph V) :
    G.aridProjection.aridProjection = G.aridProjection :=
  aridProjection_eq_self_of_isArid_of_isMaximal G.isArid_aridProjection G.isMaximal_aridProjection
/-- Combined package for ADMGs: `G.aridProjection` is simultaneously an ADMG, arid, and maximal. -/
theorem IsADMG.aridProjection_isADMG_isArid_isMaximal {G : MixedGraph V} (hG : G.IsADMG) :
    G.aridProjection.IsADMG ∧ G.aridProjection.IsArid ∧ G.aridProjection.IsMaximal :=
  ⟨hG.aridProjection, G.isArid_aridProjection, G.isMaximal_aridProjection⟩

end AridAndMaximal

section FiniteWitnesses

/-- Five-vertex ADMG on `Fin 5` with directed arcs `0 → 1`, `1 → 3`, `1 → 4`, `2 → 3` and
bidirected edges `1 ↔ 2`, `2 ↔ 4`, `1 ↔ 3`, which is neither arid nor maximal and whose maximal
arid projection adds `0 → 3` and `3 ↔ 4` while deleting the bow edge `1 ↔ 3`. -/
def nonAridGraphFinFive : MixedGraph (Fin 5) where
  directed :=
    ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 3) ∨ (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 3)⟩
  bidirected :=
    { Adj := fun u v ↦
        (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
        (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨
        (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1)
      symm := ⟨fun _ _ h ↦ by
        rcases h with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
      loopless := ⟨fun _ h ↦ by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact absurd (h1.symm.trans h2) (by decide)⟩ }
private lemma nonAridGraphFinFive_dir_lt {u v : Fin 5}
    (h : nonAridGraphFinFive.dir.Adj u v) : u < v := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
private lemma transGen_lt_of_adj_lt {n : ℕ} {D : Digraph (Fin n)}
    (hlt : ∀ ⦃u v : Fin n⦄, D.Adj u v → u < v) {u v : Fin n} (h : TransGen D.Adj u v) :
    u < v := by
  induction h with
  | single hadj => exact hlt hadj
  | tail _ hadj ih => exact ih.trans (hlt hadj)
/-- Comprehensive verification of `nonAridGraphFinFive`: it is an ADMG with
`vertexClosure 3 = {1, 2, 3}`, is neither arid nor maximal, and its maximal arid projection adds
the directed arc `0 → 3` and the bidirected edge `3 ↔ 4` while removing `1 ↔ 3`. -/
theorem nonAridGraphFinFive_properties :
    nonAridGraphFinFive.IsADMG ∧
      nonAridGraphFinFive.vertexClosure 3 = ({1, 2, 3} : Set (Fin 5)) ∧
      ¬ nonAridGraphFinFive.IsArid ∧
      ¬ nonAridGraphFinFive.IsMaximal ∧
      ¬ nonAridGraphFinFive.Adj 0 3 ∧
      nonAridGraphFinFive.aridProjection.dir.Adj 0 3 ∧
      ¬ nonAridGraphFinFive.Adj 3 4 ∧
      nonAridGraphFinFive.aridProjection.bidir.Adj 3 4 ∧
      nonAridGraphFinFive.bidir.Adj 1 3 ∧
      ¬ nonAridGraphFinFive.aridProjection.bidir.Adj 1 3 ∧
      nonAridGraphFinFive.aridProjection.IsADMG ∧
      nonAridGraphFinFive.aridProjection.IsArid ∧
      nonAridGraphFinFive.aridProjection.IsMaximal := by
  let G := nonAridGraphFinFive
  have hadmg : G.IsADMG := by
    rw [isADMG_iff, Digraph.isAcyclic_iff]
    exact fun v hvv ↦
      lt_irrefl v (transGen_lt_of_adj_lt (fun _ _ ↦ nonAridGraphFinFive_dir_lt) hvv)
  let C₃ : Set (Fin 5) := {1, 2, 3}
  have h13_bi : (G.induce C₃).bidir.Adj ⟨1, by simp [C₃]⟩ ⟨3, by simp [C₃]⟩ :=
    induce_bidir_adj.mpr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))
  have h21_bi : (G.induce C₃).bidir.Adj ⟨2, by simp [C₃]⟩ ⟨1, by simp [C₃]⟩ :=
    induce_bidir_adj.mpr (.inr (.inl ⟨rfl, rfl⟩))
  have h13_dir : (G.induce C₃).dir.Adj ⟨1, by simp [C₃]⟩ ⟨3, by simp [C₃]⟩ :=
    induce_dir_adj.mpr (.inr (.inl ⟨rfl, rfl⟩))
  have h23_dir : (G.induce C₃).dir.Adj ⟨2, by simp [C₃]⟩ ⟨3, by simp [C₃]⟩ :=
    induce_dir_adj.mpr (.inr (.inr (.inr ⟨rfl, rfl⟩)))
  have hC₃_closed : G.IsDistAncClosed {3} C₃ := by
    refine ⟨by simp [C₃], fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · refine ⟨3, rfl, by simp [C₃], ?_⟩
      rcases hx with rfl | rfl | (rfl : x = 3)
      exacts [h13_bi.reachable, h21_bi.reachable.trans h13_bi.reachable, .refl _]
    · refine ⟨3, rfl, by simp [C₃], ?_⟩
      rcases hx with rfl | rfl | (rfl : x = 3)
      exacts [.single h13_dir, .single h23_dir, .refl]
  have hsubC₃ : C₃ ⊆ G.vertexClosure 3 := subset_closure_of_isDistAncClosed hC₃_closed
  have hn0_cl3 : (0 : Fin 5) ∉ G.vertexClosure 3 := by
    intro h0
    rcases (mem_district_iff.mp (G.vertexClosure_subset_district 3 h0)).symm with ⟨p⟩
    cases p with
    | @cons _ w _ hadj _ =>
      rcases hadj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
        exact absurd h (by decide)
  have hn4_cl3 : (4 : Fin 5) ∉ G.vertexClosure 3 := by
    intro h4
    obtain ⟨u, hu, hdir⟩ := mem_ancestors_iff.mp (G.vertexClosure_subset_ancestors 3 h4)
    rw [Set.mem_singleton_iff] at hu; subst u
    rcases ReflTransGen.cases_head hdir with h | ⟨_, hadj, _⟩
    · exact absurd h (by decide)
    · rcases hadj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
  have hvcl3 : G.vertexClosure 3 = C₃ := by
    refine Subset.antisymm (fun x hx ↦ ?_) hsubC₃
    fin_cases x
    · exact False.elim (hn0_cl3 hx)
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
    · exact False.elim (hn4_cl3 hx)
  have hnarid : ¬ G.IsArid := by
    intro harid
    have h1mem : (1 : Fin 5) ∈ G.vertexClosure 3 := hvcl3 ▸ .inl rfl
    rw [harid 3, Set.mem_singleton_iff] at h1mem
    exact absurd h1mem (by decide)
  have hproj_dir03 : G.aridProjection.dir.Adj 0 3 :=
    mem_parentSet_iff.mpr ⟨1, hsubC₃ (.inl rfl), .inl ⟨rfl, rfl⟩⟩
  have hnadj03 : ¬ G.Adj 0 3 := by
    rw [adj_iff]
    rintro ⟨_, hdir | hrev | hbi⟩
    · rcases hdir with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
    · rcases hrev with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
    · rcases hbi with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
        exact absurd h (by decide)
  have hnmax : ¬ G.IsMaximal := fun hmax ↦
    hnadj03 (hmax (G.aridProjection_adj_iff_denselyConnected.mp
      (adj_iff.mpr ⟨by decide, .inl hproj_dir03⟩)))
  have hnadj34 : ¬ G.Adj 3 4 := by
    rw [adj_iff]
    rintro ⟨_, hdir | hrev | hbi⟩
    · rcases hdir with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
    · rcases hrev with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
    · rcases hbi with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
        exact absurd h (by decide)
  let C₃₄ : Set (Fin 5) := {1, 2, 3, 4}
  have hb31 : (G.induce C₃₄).bidir.Adj ⟨3, by simp [C₃₄]⟩ ⟨1, by simp [C₃₄]⟩ :=
    induce_bidir_adj.mpr (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))))
  have hb12 : (G.induce C₃₄).bidir.Adj ⟨1, by simp [C₃₄]⟩ ⟨2, by simp [C₃₄]⟩ :=
    induce_bidir_adj.mpr (.inl ⟨rfl, rfl⟩)
  have hb24 : (G.induce C₃₄).bidir.Adj ⟨2, by simp [C₃₄]⟩ ⟨4, by simp [C₃₄]⟩ :=
    induce_bidir_adj.mpr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
  have hd14 : (G.induce C₃₄).dir.Adj ⟨1, by simp [C₃₄]⟩ ⟨4, by simp [C₃₄]⟩ :=
    induce_dir_adj.mpr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
  have hd23 : (G.induce C₃₄).dir.Adj ⟨2, by simp [C₃₄]⟩ ⟨3, by simp [C₃₄]⟩ :=
    induce_dir_adj.mpr (.inr (.inr (.inr ⟨rfl, rfl⟩)))
  have hC₃₄_closed : G.IsDistAncClosed {3, 4} C₃₄ := by
    refine ⟨by intro x hx; rcases hx with rfl | (rfl : x = 4) <;> simp [C₃₄],
      fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rcases hx with rfl | rfl | rfl | (rfl : x = 4)
      · exact ⟨3, .inl rfl, by simp [C₃₄], hb31.symm.reachable⟩
      · exact ⟨4, .inr rfl, by simp [C₃₄], hb24.reachable⟩
      · exact ⟨3, .inl rfl, by simp [C₃₄], .refl _⟩
      · exact ⟨4, .inr rfl, by simp [C₃₄], .refl _⟩
    · rcases hx with rfl | rfl | rfl | (rfl : x = 4)
      · exact ⟨4, .inr rfl, by simp [C₃₄], .single hd14⟩
      · exact ⟨3, .inl rfl, by simp [C₃₄], .single hd23⟩
      · exact ⟨3, .inl rfl, by simp [C₃₄], .refl⟩
      · exact ⟨4, .inr rfl, by simp [C₃₄], .refl⟩
  have hconn34 : G.IsBidirectedConnected (G.closure {3, 4}) := by
    refine isBidirectedConnected_closure_pair_iff.mpr ?_
    have hsub34 : C₃₄ ⊆ G.closure {3, 4} := subset_closure_of_isDistAncClosed hC₃₄_closed
    have hreach : (G.induce C₃₄).bidir.Reachable ⟨3, by simp [C₃₄]⟩ ⟨4, by simp [C₃₄]⟩ :=
      (hb31.reachable.trans hb12.reachable).trans hb24.reachable
    exact induce_bidir_reachable_mono hsub34 hreach
  have hnpa3 : ∀ S : Set (Fin 5), (3 : Fin 5) ∉ G.parentSet S := by
    intro S hS
    rcases mem_parentSet_iff.mp hS with ⟨_, _, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩ <;>
      exact absurd h (by decide)
  have hnpa4 : ∀ S : Set (Fin 5), (4 : Fin 5) ∉ G.parentSet S := by
    intro S hS
    rcases mem_parentSet_iff.mp hS with ⟨_, _, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩ <;>
      exact absurd h (by decide)
  have hproj_bi34 : G.aridProjection.bidir.Adj 3 4 :=
    ⟨by decide, hconn34, hnpa3 _, hnpa4 _⟩
  have hbi13 : G.bidir.Adj 1 3 := .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
  have hnproj_bi13 : ¬ G.aridProjection.bidir.Adj 1 3 :=
    fun h ↦ h.2.2.1 (mem_parentSet_iff.mpr ⟨3, G.self_mem_vertexClosure 3, .inr (.inl ⟨rfl, rfl⟩)⟩)
  exact ⟨hadmg, hvcl3, hnarid, hnmax, hnadj03, hproj_dir03, hnadj34, hproj_bi34, hbi13,
    hnproj_bi13, hadmg.aridProjection, G.isArid_aridProjection, G.isMaximal_aridProjection⟩
/-- Non-vacuity witness on `Fin 5`: there exists an ADMG that is neither arid nor maximal whose
maximal arid projection adds both a new directed arc and a new bidirected edge while deleting a
bow's bidirected edge, yielding a maximal arid ADMG. -/
theorem exists_fin_five_admg_not_isArid_not_isMaximal_aridProjection :
    ∃ G : MixedGraph (Fin 5),
      G.IsADMG ∧ ¬ G.IsArid ∧ ¬ G.IsMaximal ∧
        ¬ G.Adj 0 3 ∧ G.aridProjection.dir.Adj 0 3 ∧
        ¬ G.Adj 3 4 ∧ G.aridProjection.bidir.Adj 3 4 ∧
        G.bidir.Adj 1 3 ∧ ¬ G.aridProjection.bidir.Adj 1 3 ∧
        G.aridProjection.IsADMG ∧ G.aridProjection.IsArid ∧ G.aridProjection.IsMaximal := by
  obtain ⟨h1, _, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
    nonAridGraphFinFive_properties
  exact ⟨nonAridGraphFinFive, h1, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

end FiniteWitnesses

end MixedGraph

end ProbabilityTheory

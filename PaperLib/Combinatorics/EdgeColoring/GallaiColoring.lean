module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Order.Setoid.Partition
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Card

/-!
# Gallai Colorings and Gallai Partitions

Foundations for rainbow-triangle-free edge colorings of complete graphs (`TopEdgeLabeling V K`),
commonly called Gallai colorings, including Gallai's 1967 decomposition theorem.

## Main declarations

- `SimpleGraph.TopEdgeLabeling.IsGallaiColoring`,
  `SimpleGraph.TopEdgeLabeling.isGallaiColoring_iff`,
  `SimpleGraph.TopEdgeLabeling.isGallaiColoring_iff_not_rainbow`,
  `SimpleGraph.TopEdgeLabeling.IsGallaiColoring.pullback`,
  `SimpleGraph.TopEdgeLabeling.IsGallaiColoring.compRight`,
  `SimpleGraph.TopEdgeLabeling.isGallaiColoring_of_two_colors`,
  `SimpleGraph.TopEdgeLabeling.isGallaiColoring_const`
- `SimpleGraph.TopEdgeLabeling.colorSet`,
  `SimpleGraph.TopEdgeLabeling.mem_colorSet_iff`,
  `SimpleGraph.TopEdgeLabeling.finite_colorSet`,
  `SimpleGraph.TopEdgeLabeling.colorSet_pullback_subset`,
  `SimpleGraph.TopEdgeLabeling.colorSet_compRight`
- `SimpleGraph.TopEdgeLabeling.IsGallaiPartition`,
  `SimpleGraph.TopEdgeLabeling.isGallaiPartition_iff`,
  `SimpleGraph.TopEdgeLabeling.IsGallaiPartition.isPartition`,
  `SimpleGraph.TopEdgeLabeling.IsGallaiPartition.nontrivial`,
  `SimpleGraph.TopEdgeLabeling.IsGallaiPartition.get_eq`,
  `SimpleGraph.TopEdgeLabeling.IsGallaiPartition.exists_two_colors`
- `SimpleGraph.TopEdgeLabeling.IsGallaiColoring.exists_isGallaiPartition`
- `SimpleGraph.TopEdgeLabeling.exists_not_isGallaiColoring_fin_three`,
  `SimpleGraph.TopEdgeLabeling.exists_isGallaiColoring_three_colors_fin_four`

## References

* Anton Trygub, *Full Characterization of Color Degree Sequences in Complete Graphs Without
  Tricolored Triangles*, arXiv:2304.14579 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

namespace TopEdgeLabeling

section Definitions

variable {V V' K K' : Type*}

/-- An edge coloring `C` of the complete graph on `V` is a **Gallai coloring** if it contains no
rainbow (tricolored) triangle: for any three pairwise distinct vertices `u, v, w`, at least two of
the three edges `{u, v}`, `{v, w}`, `{w, u}` receive the same color. -/
def IsGallaiColoring (C : TopEdgeLabeling V K) : Prop :=
  ∀ ⦃u v w : V⦄ (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u),
    C.get u v huv = C.get v w hvw ∨
    C.get v w hvw = C.get w u hwu ∨
    C.get w u hwu = C.get u v huv

/-- Definitional expansion of `TopEdgeLabeling.IsGallaiColoring`. -/
lemma isGallaiColoring_def (C : TopEdgeLabeling V K) :
    C.IsGallaiColoring =
      (∀ ⦃u v w : V⦄ (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u),
        C.get u v huv = C.get v w hvw ∨
        C.get v w hvw = C.get w u hwu ∨
        C.get w u hwu = C.get u v huv) := by rfl

/-- Characterization of `TopEdgeLabeling.IsGallaiColoring`. -/
@[simp, grind =]
lemma isGallaiColoring_iff {C : TopEdgeLabeling V K} :
    C.IsGallaiColoring ↔
      ∀ ⦃u v w : V⦄ (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u),
        C.get u v huv = C.get v w hvw ∨
        C.get v w hvw = C.get w u hwu ∨
        C.get w u hwu = C.get u v huv := by rfl

/-- An edge coloring of a complete graph is a Gallai coloring iff no triangle has three pairwise
distinct edge colors. -/
lemma isGallaiColoring_iff_not_rainbow {C : TopEdgeLabeling V K} :
    C.IsGallaiColoring ↔
      ∀ ⦃u v w : V⦄ (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u),
        ¬ (C.get u v huv ≠ C.get v w hvw ∧
           C.get v w hvw ≠ C.get w u hwu ∧
           C.get w u hwu ≠ C.get u v huv) := by
  simp only [isGallaiColoring_iff]
  constructor
  · intro h u v w huv hvw hwu ⟨h1, h2, h3⟩
    rcases h huv hvw hwu with heq | heq | heq
    · exact h1 heq
    · exact h2 heq
    · exact h3 heq
  · intro h u v w huv hvw hwu
    by_contra hnot
    push Not at hnot
    exact h huv hvw hwu hnot

/-- Pulling back a Gallai coloring along an injection of vertex types yields a Gallai coloring. -/
lemma IsGallaiColoring.pullback {C : TopEdgeLabeling V K} (hC : C.IsGallaiColoring)
    (f : V' ↪ V) : (C.pullback f).IsGallaiColoring := by
  intro u v w huv hvw hwu
  exact hC (f.injective.ne huv) (f.injective.ne hvw) (f.injective.ne hwu)

/-- Post-composing a Gallai coloring with any function on colors preserves the Gallai property. -/
lemma IsGallaiColoring.compRight {C : TopEdgeLabeling V K} (hC : C.IsGallaiColoring)
    (g : K → K') : IsGallaiColoring (C.compRight g) := by
  intro u v w huv hvw hwu
  rcases hC huv hvw hwu with h | h | h
  · exact Or.inl (by simp [h])
  · exact Or.inr (Or.inl (by simp [h]))
  · exact Or.inr (Or.inr (by simp [h]))

/-- Any coloring of a complete graph using at most two colors is a Gallai coloring. -/
lemma isGallaiColoring_of_two_colors {C : TopEdgeLabeling V K}
    (h2 : ∃ c₁ c₂ : K, ∀ ⦃u v : V⦄ (huv : u ≠ v), C.get u v huv = c₁ ∨ C.get u v huv = c₂) :
    C.IsGallaiColoring := by
  rcases h2 with ⟨c₁, c₂, h2⟩
  intro u v w huv hvw hwu
  rcases h2 huv with h1 | h1 <;> rcases h2 hvw with h2' | h2' <;> rcases h2 hwu with h3 | h3
  all_goals simp [h1, h2', h3]

/-- Any monochromatic coloring of a complete graph is a Gallai coloring. -/
lemma isGallaiColoring_const {C : TopEdgeLabeling V K} {c : K}
    (hc : ∀ ⦃u v : V⦄ (huv : u ≠ v), C.get u v huv = c) : C.IsGallaiColoring :=
  isGallaiColoring_of_two_colors ⟨c, c, fun _ _ huv ↦ Or.inl (hc huv)⟩

/-- The set of colors appearing on at least one edge of the complete graph under `C`. -/
def colorSet (C : TopEdgeLabeling V K) : Set K :=
  {c : K | ∃ (u v : V) (huv : u ≠ v), C.get u v huv = c}

/-- Definitional expansion of `TopEdgeLabeling.colorSet`. -/
lemma colorSet_def (C : TopEdgeLabeling V K) :
    C.colorSet = {c : K | ∃ (u v : V) (huv : u ≠ v), C.get u v huv = c} := by rfl

/-- Membership characterization of `TopEdgeLabeling.colorSet`. -/
@[simp, grind =]
lemma mem_colorSet_iff {C : TopEdgeLabeling V K} {c : K} :
    c ∈ C.colorSet ↔ ∃ (u v : V) (huv : u ≠ v), C.get u v huv = c := by rfl

/-- The color of any edge `{u, v}` belongs to `C.colorSet`. -/
lemma mem_colorSet_of_ne {C : TopEdgeLabeling V K} {u v : V} (huv : u ≠ v) :
    C.get u v huv ∈ C.colorSet :=
  ⟨u, v, huv, rfl⟩

/-- On a finite vertex type, the set of colors appearing under `C` is finite. -/
lemma finite_colorSet (C : TopEdgeLabeling V K) [Finite V] : C.colorSet.Finite := by
  have hsub : C.colorSet ⊆ C '' Set.univ := by
    rintro c ⟨u, v, huv, rfl⟩
    exact ⟨⟨s(u, v), huv⟩, Set.mem_univ _, rfl⟩
  exact ((Set.toFinite (Set.univ : Set (⊤ : SimpleGraph V).edgeSet)).image C).subset hsub

/-- Pulling back a complete-graph coloring shrinks its set of appearing colors. -/
lemma colorSet_pullback_subset (C : TopEdgeLabeling V K) (f : V' ↪ V) :
    (C.pullback f).colorSet ⊆ C.colorSet := by
  rintro c ⟨u, v, huv, rfl⟩
  exact ⟨f u, f v, f.injective.ne huv, rfl⟩

/-- Post-composing a complete-graph coloring maps its set of appearing colors by `g`. -/
@[simp]
lemma colorSet_compRight (C : TopEdgeLabeling V K) (g : K → K') :
    colorSet (C.compRight g) = g '' C.colorSet := by
  ext c'
  constructor
  · rintro ⟨u, v, huv, rfl⟩
    exact ⟨C.get u v huv, ⟨u, v, huv, rfl⟩, rfl⟩
  · rintro ⟨c, ⟨u, v, huv, rfl⟩, rfl⟩
    exact ⟨u, v, huv, rfl⟩

/-- A **Gallai partition** of a complete-graph coloring `C` is a nontrivial partition `P` of the
vertex set `V` (at least two nonempty parts) such that:
1. between every pair of distinct parts `A, B ∈ P`, all edges have the same color; and
2. across all pairs of distinct parts, at most two colors appear in total. -/
def IsGallaiPartition (C : TopEdgeLabeling V K) (P : Set (Set V)) : Prop :=
  Setoid.IsPartition P ∧
  P.Nontrivial ∧
  (∀ ⦃A B : Set V⦄, A ∈ P → B ∈ P → A ≠ B →
    ∀ ⦃u u' v v' : V⦄, u ∈ A → u' ∈ A → v ∈ B → v' ∈ B →
      ∀ (huv : u ≠ v) (huv' : u' ≠ v'), C.get u v huv = C.get u' v' huv') ∧
  ∃ c₁ c₂ : K, ∀ ⦃A B : Set V⦄, A ∈ P → B ∈ P → A ≠ B →
    ∀ ⦃u v : V⦄, u ∈ A → v ∈ B → ∀ (huv : u ≠ v),
      C.get u v huv = c₁ ∨ C.get u v huv = c₂

/-- Definitional expansion of `TopEdgeLabeling.IsGallaiPartition`. -/
lemma isGallaiPartition_def (C : TopEdgeLabeling V K) (P : Set (Set V)) :
    C.IsGallaiPartition P =
      (Setoid.IsPartition P ∧
      P.Nontrivial ∧
      (∀ ⦃A B : Set V⦄, A ∈ P → B ∈ P → A ≠ B →
        ∀ ⦃u u' v v' : V⦄, u ∈ A → u' ∈ A → v ∈ B → v' ∈ B →
          ∀ (huv : u ≠ v) (huv' : u' ≠ v'), C.get u v huv = C.get u' v' huv') ∧
      ∃ c₁ c₂ : K, ∀ ⦃A B : Set V⦄, A ∈ P → B ∈ P → A ≠ B →
        ∀ ⦃u v : V⦄, u ∈ A → v ∈ B → ∀ (huv : u ≠ v),
          C.get u v huv = c₁ ∨ C.get u v huv = c₂) := by rfl

/-- Characterization of `TopEdgeLabeling.IsGallaiPartition`. -/
@[simp, grind =]
lemma isGallaiPartition_iff {C : TopEdgeLabeling V K} {P : Set (Set V)} :
    C.IsGallaiPartition P ↔
      Setoid.IsPartition P ∧
      P.Nontrivial ∧
      (∀ ⦃A B : Set V⦄, A ∈ P → B ∈ P → A ≠ B →
        ∀ ⦃u u' v v' : V⦄, u ∈ A → u' ∈ A → v ∈ B → v' ∈ B →
          ∀ (huv : u ≠ v) (huv' : u' ≠ v'), C.get u v huv = C.get u' v' huv') ∧
      ∃ c₁ c₂ : K, ∀ ⦃A B : Set V⦄, A ∈ P → B ∈ P → A ≠ B →
        ∀ ⦃u v : V⦄, u ∈ A → v ∈ B → ∀ (huv : u ≠ v),
          C.get u v huv = c₁ ∨ C.get u v huv = c₂ := by rfl

/-- A Gallai partition is a set partition of `V`. -/
lemma IsGallaiPartition.isPartition {C : TopEdgeLabeling V K} {P : Set (Set V)}
    (hP : C.IsGallaiPartition P) : Setoid.IsPartition P := hP.1

/-- A Gallai partition has at least two distinct parts. -/
lemma IsGallaiPartition.nontrivial {C : TopEdgeLabeling V K} {P : Set (Set V)}
    (hP : C.IsGallaiPartition P) : P.Nontrivial := hP.2.1

/-- In a Gallai partition, all edges between two distinct parts share the same color. -/
lemma IsGallaiPartition.get_eq {C : TopEdgeLabeling V K} {P : Set (Set V)}
    (hP : C.IsGallaiPartition P) {A B : Set V} (hA : A ∈ P) (hB : B ∈ P) (hAB : A ≠ B)
    {u u' v v' : V} (hu : u ∈ A) (hu' : u' ∈ A) (hv : v ∈ B) (hv' : v' ∈ B)
    (huv : u ≠ v) (huv' : u' ≠ v') : C.get u v huv = C.get u' v' huv' :=
  hP.2.2.1 hA hB hAB hu hu' hv hv' huv huv'

/-- In a Gallai partition, at most two colors appear on edges between distinct parts. -/
lemma IsGallaiPartition.exists_two_colors {C : TopEdgeLabeling V K} {P : Set (Set V)}
    (hP : C.IsGallaiPartition P) :
    ∃ c₁ c₂ : K, ∀ ⦃A B : Set V⦄, A ∈ P → B ∈ P → A ≠ B →
      ∀ ⦃u v : V⦄, u ∈ A → v ∈ B → ∀ (huv : u ≠ v),
        C.get u v huv = c₁ ∨ C.get u v huv = c₂ :=
  hP.2.2.2

end Definitions

section GallaiTheorem

private def IsGallaiSurj {V K : Type*} (C : TopEdgeLabeling V K) {m : ℕ}
    (π : V → Fin m) : Prop :=
  2 ≤ m ∧
  Function.Surjective π ∧
  (∀ ⦃u u' v v' : V⦄ (huv : u ≠ v) (huv' : u' ≠ v'),
    π u = π u' → π v = π v' → π u ≠ π v → C.get u v huv = C.get u' v' huv') ∧
  ∃ c₁ c₂ : K, ∀ ⦃u v : V⦄ (huv : u ≠ v),
    π u ≠ π v → C.get u v huv = c₁ ∨ C.get u v huv = c₂

private lemma isGallaiPartition_of_isGallaiSurj {V K : Type*} {C : TopEdgeLabeling V K}
    {m : ℕ} {π : V → Fin m} (hπ : IsGallaiSurj C π) :
    C.IsGallaiPartition (Set.range fun i : Fin m ↦ π ⁻¹' {i}) := by
  rcases hπ with ⟨hm, hsurj, hconst, c₁, c₂, htwo⟩
  refine ⟨?_, ?_, ?_, c₁, c₂, ?_⟩
  · refine ⟨?_, ?_⟩
    · rintro ⟨i, hi⟩
      obtain ⟨v, hv⟩ := hsurj i
      have hv' : v ∈ (∅ : Set V) := hi ▸ hv
      exact hv'
    · intro v
      refine ⟨π ⁻¹' {π v}, ⟨⟨π v, rfl⟩, rfl⟩, ?_⟩
      rintro A ⟨⟨j, rfl⟩, hv⟩
      have hjeq : π v = j := hv
      rw [hjeq]
  · refine ⟨π ⁻¹' {⟨0, by omega⟩}, ⟨⟨0, by omega⟩, rfl⟩,
      π ⁻¹' {⟨1, by omega⟩}, ⟨⟨1, by omega⟩, rfl⟩, ?_⟩
    intro heq
    obtain ⟨v, hv⟩ := hsurj ⟨0, by omega⟩
    have hv1 : v ∈ π ⁻¹' {⟨1, by omega⟩} := heq ▸ hv
    have h01 : (⟨0, by omega⟩ : Fin m) = ⟨1, by omega⟩ := hv.symm.trans hv1
    simp at h01
  · rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ hij u u' v v' hu hu' hv hv' huv huv'
    have hne : i ≠ j := fun h ↦ hij (by rw [h])
    have hu_eq : π u = i := hu
    have hu'_eq : π u' = i := hu'
    have hv_eq : π v = j := hv
    have hv'_eq : π v' = j := hv'
    exact hconst huv huv' (hu_eq.trans hu'_eq.symm) (hv_eq.trans hv'_eq.symm)
      (by rw [hu_eq, hv_eq]; exact hne)
  · rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ hij u v hu hv huv
    have hne : i ≠ j := fun h ↦ hij (by rw [h])
    have hu_eq : π u = i := hu
    have hv_eq : π v = j := hv
    exact htwo huv (by rw [hu_eq, hv_eq]; exact hne)

private lemma get_eq_of_walk_not_reachable {V K : Type*} {C : TopEdgeLabeling V K}
    (hC : C.IsGallaiColoring) {c : K} {u v w : V}
    (p : (C.labelGraph c).Walk u v) (hnot : ¬ (C.labelGraph c).Reachable u w)
    (huw : u ≠ w) (hvw : v ≠ w) : C.get u w huw = C.get v w hvw := by
  induction p with
  | nil => rfl
  | @cons a b d hadj q ih =>
    have hbnot : ¬ (C.labelGraph c).Reachable b w := fun h ↦
      hnot ((SimpleGraph.Adj.reachable hadj).trans h)
    have hbw : b ≠ w := fun h ↦ hbnot (h ▸ SimpleGraph.Reachable.refl b)
    have hab : a ≠ b := hadj.ne
    have hcab : C.get a b hab = c := by
      rcases (TopEdgeLabeling.labelGraph_adj a b).mp hadj with ⟨_, hc'⟩
      exact hc'
    have hcaw : C.get a w huw ≠ c := fun hc ↦
      hnot (SimpleGraph.Adj.reachable ((TopEdgeLabeling.labelGraph_adj a w).mpr ⟨huw, hc⟩))
    have hcbw : C.get b w hbw ≠ c := fun hc ↦
      hbnot (SimpleGraph.Adj.reachable ((TopEdgeLabeling.labelGraph_adj b w).mpr ⟨hbw, hc⟩))
    have hstep : C.get a w huw = C.get b w hbw := by
      rcases hC hab hbw huw.symm with h1 | h2 | h3
      · exact absurd (hcab.symm.trans h1) hcbw.symm
      · rw [EdgeLabeling.get_comm a w huw.symm] at h2
        exact h2.symm
      · rw [EdgeLabeling.get_comm a w huw.symm] at h3
        exact absurd (h3.trans hcab) hcaw
    exact hstep.trans (ih hbnot hbw hvw)

private lemma get_eq_of_connectedComponent {V K : Type*} {C : TopEdgeLabeling V K}
    (hC : C.IsGallaiColoring) {c : K} {u v w : V}
    (huv : (C.labelGraph c).connectedComponentMk u = (C.labelGraph c).connectedComponentMk v)
    (huw : (C.labelGraph c).connectedComponentMk u ≠ (C.labelGraph c).connectedComponentMk w)
    (hne_uw : u ≠ w) (hne_vw : v ≠ w) :
    C.get u w hne_uw = C.get v w hne_vw := by
  have hreach : (C.labelGraph c).Reachable u v :=
    SimpleGraph.ConnectedComponent.exact huv
  have hnot : ¬ (C.labelGraph c).Reachable u w := fun h ↦
    huw (SimpleGraph.ConnectedComponent.sound h)
  exact hreach.elim fun p ↦ get_eq_of_walk_not_reachable hC p hnot hne_uw hne_vw

private lemma exists_two_colors_of_ncard_le_two {K : Type*} {S : Set K}
    (hfin : S.Finite) (hne : S.Nonempty) (hcard : S.ncard ≤ 2) :
    ∃ c₁ c₂ : K, ∀ c ∈ S, c = c₁ ∨ c = c₂ := by
  classical
  have hfc : hfin.toFinset.card ≤ 2 := by
    rwa [← Set.ncard_coe_finset, hfin.coe_toFinset]
  obtain ⟨c₁, hc₁⟩ := hne
  have hc₁' : c₁ ∈ hfin.toFinset := hfin.mem_toFinset.mpr hc₁
  by_cases hsub : (hfin.toFinset.erase c₁).Nonempty
  · obtain ⟨c₂, hc₂⟩ := hsub
    refine ⟨c₁, c₂, fun c hc ↦ ?_⟩
    have hc' : c ∈ hfin.toFinset := hfin.mem_toFinset.mpr hc
    by_cases h1 : c = c₁
    · exact Or.inl h1
    · right
      have hc_er : c ∈ hfin.toFinset.erase c₁ := Finset.mem_erase.mpr ⟨h1, hc'⟩
      have hcard_er : (hfin.toFinset.erase c₁).card ≤ 1 := by
        have := Finset.card_erase_of_mem hc₁'
        omega
      have hsing : (hfin.toFinset.erase c₁).card = 1 :=
        le_antisymm hcard_er (Finset.card_pos.mpr ⟨c₂, hc₂⟩)
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hsing
      rw [ha] at hc_er hc₂
      exact (Finset.mem_singleton.mp hc_er).trans (Finset.mem_singleton.mp hc₂).symm
  · refine ⟨c₁, c₁, fun c hc ↦ Or.inl ?_⟩
    by_contra h1
    exact hsub ⟨c, Finset.mem_erase.mpr ⟨h1, hfin.mem_toFinset.mpr hc⟩⟩

private lemma exists_mem_ne_of_ncard_ge_three {K : Type*} {S : Set K}
    (hcard : 3 ≤ S.ncard) (a b : K) :
    ∃ c ∈ S, c ≠ a ∧ c ≠ b := by
  classical
  by_contra h
  push Not at h
  have hsub : S ⊆ ({a, b} : Finset K) := by
    intro c hc
    by_cases hca : c = a
    · simp [hca]
    · simp [h c hc hca]
  have hle : S.ncard ≤ (({a, b} : Finset K) : Set K).ncard :=
    Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  have h2 : (({a, b} : Finset K) : Set K).ncard ≤ 2 := by
    rw [Set.ncard_coe_finset]
    exact Finset.card_le_two
  omega

private lemma exists_two_ne_of_ncard_ge_three {K : Type*} {S : Set K}
    (hcard : 3 ≤ S.ncard) (a : K) :
    ∃ b₁ b₂, b₁ ∈ S ∧ b₂ ∈ S ∧ b₁ ≠ a ∧ b₂ ≠ a ∧ b₁ ≠ b₂ := by
  obtain ⟨b₁, hb₁S, hb₁a, _⟩ := exists_mem_ne_of_ncard_ge_three hcard a a
  obtain ⟨b₂, hb₂S, hb₂a, hb₂b₁⟩ := exists_mem_ne_of_ncard_ge_three hcard a b₁
  exact ⟨b₁, b₂, hb₁S, hb₂S, hb₁a, hb₂a, hb₂b₁.symm⟩

private lemma exists_fiber_adj_v0_of_walk {V K : Type*} {C : TopEdgeLabeling V K}
    {v₀ : V} {m : ℕ} {π : {x : V // x ≠ v₀} → Fin m} {c : K}
    (hno_cross : ∀ (x y : {x : V // x ≠ v₀}) (hxy : x.val ≠ y.val),
      π x ≠ π y → C.get x.val y.val hxy ≠ c)
    {a b : V} (p : (C.labelGraph c).Walk a b) (hb_eq : b = v₀) (ha : a ≠ v₀) {i : Fin m}
    (hπa : π ⟨a, ha⟩ = i) :
    ∃ x : {x : V // x ≠ v₀}, π x = i ∧ C.get x.val v₀ x.property = c := by
  induction p with
  | nil => exact absurd hb_eq ha
  | @cons a d e hadj q ih =>
    by_cases hd : d = v₀
    · subst hd
      rcases (TopEdgeLabeling.labelGraph_adj a d).mp hadj with ⟨_, hcol⟩
      exact ⟨⟨a, ha⟩, hπa, hcol⟩
    · rcases (TopEdgeLabeling.labelGraph_adj a d).mp hadj with ⟨had, hcol⟩
      have hsame : π ⟨a, ha⟩ = π ⟨d, hd⟩ := by
        by_contra hne
        exact hno_cross ⟨a, ha⟩ ⟨d, hd⟩ had hne hcol
      exact ih hb_eq hd (hsame.symm.trans hπa)

private lemma exists_fiber_adj_v0 {V K : Type*} {C : TopEdgeLabeling V K}
    {v₀ : V} {m : ℕ} {π : {x : V // x ≠ v₀} → Fin m} (hsurj : Function.Surjective π)
    {c : K} (hconn : (C.labelGraph c).Connected)
    (hno_cross : ∀ (x y : {x : V // x ≠ v₀}) (hxy : x.val ≠ y.val),
      π x ≠ π y → C.get x.val y.val hxy ≠ c)
    (i : Fin m) :
    ∃ x : {x : V // x ≠ v₀}, π x = i ∧ C.get x.val v₀ x.property = c := by
  obtain ⟨z, hz⟩ := hsurj i
  exact (hconn z.val v₀).elim fun p ↦ exists_fiber_adj_v0_of_walk hno_cross p rfl z.property hz

private lemma exists_fin_ne {m : ℕ} (hm : 2 ≤ m) (k : Fin m) : ∃ i : Fin m, i ≠ k := by
  by_cases h0 : k = ⟨0, by omega⟩
  · refine ⟨⟨1, by omega⟩, ?_⟩
    rw [h0]
    intro h
    simp at h
  · exact ⟨⟨0, by omega⟩, fun h ↦ h0 h.symm⟩

private lemma false_of_one_cross_color_all_connected {V K : Type*}
    {C : TopEdgeLabeling V K} (hC : C.IsGallaiColoring)
    (h3 : 3 ≤ C.colorSet.ncard)
    (hall_conn : ∀ c ∈ C.colorSet, (C.labelGraph c).Connected)
    {v₀ : V} {m : ℕ} (hm : 2 ≤ m) {π : {x : V // x ≠ v₀} → Fin m}
    (hsurj : Function.Surjective π) {a : K}
    (hone : ∀ (x y : {x : V // x ≠ v₀}) (hxy : x.val ≠ y.val),
      π x ≠ π y → C.get x.val y.val hxy = a) : False := by
  obtain ⟨b₁, b₂, hb₁S, hb₂S, hb₁a, hb₂a, hb₁b₂⟩ :=
    exists_two_ne_of_ncard_ge_three h3 a
  have hno₁ : ∀ (x y : {x : V // x ≠ v₀}) (hxy : x.val ≠ y.val),
      π x ≠ π y → C.get x.val y.val hxy ≠ b₁ := fun x y hxy hne hcol ↦
    hb₁a (hcol.symm.trans (hone x y hxy hne))
  have hno₂ : ∀ (x y : {x : V // x ≠ v₀}) (hxy : x.val ≠ y.val),
      π x ≠ π y → C.get x.val y.val hxy ≠ b₂ := fun x y hxy hne hcol ↦
    hb₂a (hcol.symm.trans (hone x y hxy hne))
  obtain ⟨y, _, hycol⟩ := exists_fiber_adj_v0 hsurj (hall_conn b₂ hb₂S) hno₂ ⟨0, by omega⟩
  obtain ⟨i, hi⟩ := exists_fin_ne hm (π y)
  obtain ⟨x, hxπ, hxcol⟩ := exists_fiber_adj_v0 hsurj (hall_conn b₁ hb₁S) hno₁ i
  have hxy : x.val ≠ y.val := fun h ↦ hi (hxπ.symm.trans (by rw [show x = y from Subtype.ext h]))
  have hcxy : C.get x.val y.val hxy = a := hone x y hxy (hxπ.symm ▸ hi)
  have htri := hC x.property y.property.symm hxy.symm
  rw [hxcol, EdgeLabeling.get_comm y.val v₀ y.property.symm, hycol,
    EdgeLabeling.get_comm x.val y.val hxy.symm, hcxy] at htri
  rcases htri with h | h | h
  · exact hb₁b₂ h
  · exact hb₂a h
  · exact hb₁a h.symm

private lemma false_of_all_connected {V K : Type*}
    {C : TopEdgeLabeling V K} (hC : C.IsGallaiColoring)
    (h3 : 3 ≤ C.colorSet.ncard)
    (hall_conn : ∀ c ∈ C.colorSet, (C.labelGraph c).Connected)
    {v₀ : V} {m : ℕ} {π : {x : V // x ≠ v₀} → Fin m}
    (hπ : IsGallaiSurj (C.pullback (Function.Embedding.subtype _)) π) : False := by
  classical
  rcases hπ with ⟨hm, hsurj, hconst, c₁, c₂, htwo⟩
  have htwo' : ∀ (x y : {x : V // x ≠ v₀}) (hxy : x.val ≠ y.val),
      π x ≠ π y → C.get x.val y.val hxy = c₁ ∨ C.get x.val y.val hxy = c₂ := fun x y hxy hne ↦
    htwo (Subtype.coe_ne_coe.mp hxy) hne
  have hconst' : ∀ (x x' y y' : {x : V // x ≠ v₀}) (hxy : x.val ≠ y.val) (hxy' : x'.val ≠ y'.val),
      π x = π x' → π y = π y' → π x ≠ π y → C.get x.val y.val hxy = C.get x'.val y'.val hxy' :=
    fun x x' y y' hxy hxy' hx hy hne ↦
      hconst (Subtype.coe_ne_coe.mp hxy) (Subtype.coe_ne_coe.mp hxy') hx hy hne
  by_cases hc12 : c₁ = c₂
  · subst hc12
    exact false_of_one_cross_color_all_connected hC h3 hall_conn hm hsurj (fun x y hxy hne ↦
      (htwo' x y hxy hne).elim id id)
  by_cases hmono_part : ∃ (i₀ : Fin m) (a : K), ∀ (x y : {x : V // x ≠ v₀}) (hxy : x.val ≠ y.val),
      π x = i₀ → π y ≠ i₀ → C.get x.val y.val hxy = a
  · obtain ⟨i₀, a, ha⟩ := hmono_part
    let π' : {x : V // x ≠ v₀} → Fin 2 := fun x ↦ if π x = i₀ then 0 else 1
    have hsurj' : Function.Surjective π' := by
      intro k
      fin_cases k
      · obtain ⟨x, hx⟩ := hsurj i₀
        exact ⟨x, by simp [π', hx]⟩
      · obtain ⟨j, hj⟩ := exists_fin_ne hm i₀
        obtain ⟨x, hx⟩ := hsurj j
        exact ⟨x, by simp [π', hx, hj]⟩
    refine false_of_one_cross_color_all_connected hC h3 hall_conn (le_refl 2) hsurj' (a := a) ?_
    intro x y hxy hne
    by_cases hx : π x = i₀
    · have hy : π y ≠ i₀ := by
        intro hy
        exact hne (by simp [π', hx, hy])
      exact ha x y hxy hx hy
    · have hy : π y = i₀ := by
        by_contra hy
        exact hne (by simp [π', hx, hy])
      rw [EdgeLabeling.get_comm y.val x.val hxy]
      exact ha y x hxy.symm hy hx
  · push Not at hmono_part
    obtain ⟨c₃, hc₃S, hc₃1, hc₃2⟩ := exists_mem_ne_of_ncard_ge_three h3 c₁ c₂
    have hno₃ : ∀ (x y : {x : V // x ≠ v₀}) (hxy : x.val ≠ y.val),
        π x ≠ π y → C.get x.val y.val hxy ≠ c₃ := by
      intro x y hxy hne hcol
      rcases htwo' x y hxy hne with h1 | h2
      · exact hc₃1 (hcol.symm.trans h1)
      · exact hc₃2 (hcol.symm.trans h2)
    have hall_c3 : ∀ y : {x : V // x ≠ v₀}, C.get y.val v₀ y.property = c₃ := by
      intro y
      obtain ⟨x₁, z₁, hxz₁, hx₁π, hz₁π, hcol₁⟩ := hmono_part (π y) c₂
      have hcol₁_eq : C.get x₁.val z₁.val hxz₁ = c₁ :=
        (htwo' x₁ z₁ hxz₁ (hx₁π.symm ▸ hz₁π.symm)).resolve_right hcol₁
      obtain ⟨w₁, hw₁π, hw₁col⟩ := exists_fiber_adj_v0 hsurj (hall_conn c₃ hc₃S) hno₃ (π z₁)
      have hyw₁ : y.val ≠ w₁.val := fun h ↦
        hz₁π (hw₁π.symm.trans (by rw [show w₁ = y from Subtype.ext h.symm]))
      have hcyw₁ : C.get y.val w₁.val hyw₁ = c₁ := by
        have := hconst' y x₁ w₁ z₁ hyw₁ hxz₁ hx₁π.symm hw₁π (by rw [hw₁π]; exact hz₁π.symm)
        exact this.trans hcol₁_eq
      obtain ⟨x₂, z₂, hxz₂, hx₂π, hz₂π, hcol₂⟩ := hmono_part (π y) c₁
      have hcol₂_eq : C.get x₂.val z₂.val hxz₂ = c₂ :=
        (htwo' x₂ z₂ hxz₂ (hx₂π.symm ▸ hz₂π.symm)).resolve_left hcol₂
      obtain ⟨w₂, hw₂π, hw₂col⟩ := exists_fiber_adj_v0 hsurj (hall_conn c₃ hc₃S) hno₃ (π z₂)
      have hyw₂ : y.val ≠ w₂.val := fun h ↦
        hz₂π (hw₂π.symm.trans (by rw [show w₂ = y from Subtype.ext h.symm]))
      have hcyw₂ : C.get y.val w₂.val hyw₂ = c₂ := by
        have := hconst' y x₂ w₂ z₂ hyw₂ hxz₂ hx₂π.symm hw₂π (by rw [hw₂π]; exact hz₂π.symm)
        exact this.trans hcol₂_eq
      have htri₁ := hC y.property w₁.property.symm hyw₁.symm
      rw [EdgeLabeling.get_comm w₁.val v₀ w₁.property.symm, hw₁col,
        EdgeLabeling.get_comm y.val w₁.val hyw₁.symm, hcyw₁] at htri₁
      have htri₂ := hC y.property w₂.property.symm hyw₂.symm
      rw [EdgeLabeling.get_comm w₂.val v₀ w₂.property.symm, hw₂col,
        EdgeLabeling.get_comm y.val w₂.val hyw₂.symm, hcyw₂] at htri₂
      rcases htri₁ with h1 | h1 | h1
      · exact h1
      · exact absurd h1 hc₃1
      · rcases htri₂ with h2 | h2 | h2
        · exact h2
        · exact absurd h2 hc₃2
        · exact absurd (h1.trans h2.symm) hc12
    obtain ⟨x₁, z₁, hxz₁, hx₁π, hz₁π, hcol₁⟩ := hmono_part ⟨0, by omega⟩ c₂
    have hc1_mem : c₁ ∈ C.colorSet := by
      have hcol₁_eq : C.get x₁.val z₁.val hxz₁ = c₁ :=
        (htwo' x₁ z₁ hxz₁ (hx₁π.symm ▸ hz₁π.symm)).resolve_right hcol₁
      exact ⟨x₁.val, z₁.val, hxz₁, hcol₁_eq⟩
    have hreach := (hall_conn c₁ hc1_mem) v₀ x₁.val
    have hadj_v0 : ∃ b : V, (C.labelGraph c₁).Adj v₀ b := by
      refine hreach.elim fun p ↦ ?_
      have haux : ∀ {a d : V}, (C.labelGraph c₁).Walk a d → a ≠ d →
          ∃ b : V, (C.labelGraph c₁).Adj a b := by
        intro a d q hne
        cases q with
        | nil => exact absurd rfl hne
        | cons h _ => exact ⟨_, h⟩
      exact haux p x₁.property.symm
    obtain ⟨b, hadj⟩ := hadj_v0
    rcases (TopEdgeLabeling.labelGraph_adj v₀ b).mp hadj with ⟨hb, hcol⟩
    have hbv0 : b ≠ v₀ := hb.symm
    have hEq := hall_c3 ⟨b, hbv0⟩
    rw [EdgeLabeling.get_comm v₀ b hbv0] at hEq
    exact hc₃1 (hEq.symm.trans hcol)

private lemma exists_isGallaiSurj_aux :
    ∀ n : ℕ, 2 ≤ n →
      ∀ {V K : Type*} [Fintype V], Fintype.card V = n →
        ∀ {C : TopEdgeLabeling V K}, C.IsGallaiColoring →
          ∃ (m : ℕ) (π : V → Fin m), IsGallaiSurj C π := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn V K _ hcard C hC
    classical
    by_cases h2 : C.colorSet.ncard ≤ 2
    · have hne : C.colorSet.Nonempty := by
        have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨u, v, huv⟩ := hnt
        exact ⟨C.get u v huv, mem_colorSet_of_ne huv⟩
      obtain ⟨c₁, c₂, htwo⟩ := exists_two_colors_of_ncard_le_two C.finite_colorSet hne h2
      let e : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
      refine ⟨n, e, hn, e.surjective, ?_, c₁, c₂, fun u v huv _ ↦ htwo _ (mem_colorSet_of_ne huv)⟩
      intro u u' v v' huv huv' hu hv _
      have hu' : u = u' := e.injective hu
      have hv' : v = v' := e.injective hv
      subst hu' hv'
      rfl
    · have h3 : 3 ≤ C.colorSet.ncard := by omega
      by_cases hdisc : ∃ c ∈ C.colorSet, ¬ (C.labelGraph c).Connected
      · obtain ⟨c, hc_mem, hnot_conn⟩ := hdisc
        let Q := (C.labelGraph c).ConnectedComponent
        have hsurj_mk : Function.Surjective (C.labelGraph c).connectedComponentMk :=
          Quot.mk_surjective
        have hfinQ : Finite Q := Finite.of_surjective _ hsurj_mk
        let _ : Fintype Q := Fintype.ofFinite Q
        have hntQ : Nontrivial Q := by
          have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
          by_contra hsub
          rw [not_nontrivial_iff_subsingleton] at hsub
          apply hnot_conn
          refine ⟨fun u v ↦ SimpleGraph.ConnectedComponent.exact (Subsingleton.elim _ _)⟩
        have hcardQ_ge : 2 ≤ Fintype.card Q :=
          Fintype.one_lt_card_iff_nontrivial.mpr hntQ
        have hnot_inj : ¬ Function.Injective (C.labelGraph c).connectedComponentMk := by
          intro hinj
          rcases hc_mem with ⟨u, v, huv, hcol⟩
          have hadj : (C.labelGraph c).Adj u v :=
            (TopEdgeLabeling.labelGraph_adj u v).mpr ⟨huv, hcol⟩
          exact huv (hinj (SimpleGraph.ConnectedComponent.sound hadj.reachable))
        have hcardQ_lt : Fintype.card Q < n := by
          rw [← hcard]
          by_contra hge
          have hle : Fintype.card V ≤ Fintype.card Q := Nat.le_of_not_lt hge
          have hbij : Function.Bijective (C.labelGraph c).connectedComponentMk :=
            (Fintype.bijective_iff_surjective_and_card _).mpr
              ⟨hsurj_mk, le_antisymm hle (Fintype.card_le_of_surjective _ hsurj_mk)⟩
          exact hnot_inj hbij.1
        let C' : TopEdgeLabeling Q K :=
          EdgeLabeling.mk
            (fun A B hAB ↦ C.get A.out B.out (fun h ↦
              hAB (by rw [← A.out_eq, ← B.out_eq, h])))
            (fun A B hAB ↦ EdgeLabeling.get_comm A.out B.out _)
        have hC'_eq : ∀ (u v : V) (huv : u ≠ v)
            (hmk : (C.labelGraph c).connectedComponentMk u ≠
              (C.labelGraph c).connectedComponentMk v),
            C'.get ((C.labelGraph c).connectedComponentMk u)
              ((C.labelGraph c).connectedComponentMk v) hmk = C.get u v huv := by
          intro u v huv hmk
          change C.get ((C.labelGraph c).connectedComponentMk u).out
            ((C.labelGraph c).connectedComponentMk v).out _ = C.get u v huv
          have hu_eq : (C.labelGraph c).connectedComponentMk
              ((C.labelGraph c).connectedComponentMk u).out =
              (C.labelGraph c).connectedComponentMk u := Quot.out_eq _
          have hv_eq : (C.labelGraph c).connectedComponentMk
              ((C.labelGraph c).connectedComponentMk v).out =
              (C.labelGraph c).connectedComponentMk v := Quot.out_eq _
          have h1 : ((C.labelGraph c).connectedComponentMk u).out ≠
              ((C.labelGraph c).connectedComponentMk v).out :=
            fun h ↦ hmk (by rw [← hu_eq, ← hv_eq, h])
          have h2 : u ≠ ((C.labelGraph c).connectedComponentMk v).out :=
            fun h ↦ hmk (by rw [← hv_eq, ← h])
          calc C.get ((C.labelGraph c).connectedComponentMk u).out
                ((C.labelGraph c).connectedComponentMk v).out h1
              = C.get u ((C.labelGraph c).connectedComponentMk v).out h2 :=
                get_eq_of_connectedComponent hC hu_eq (by rw [hu_eq, hv_eq]; exact hmk) h1 h2
            _ = C.get ((C.labelGraph c).connectedComponentMk v).out u h2.symm :=
                EdgeLabeling.get_comm _ _ _
            _ = C.get v u huv.symm :=
                get_eq_of_connectedComponent hC hv_eq (by rw [hv_eq]; exact hmk.symm)
                  h2.symm huv.symm
            _ = C.get u v huv := EdgeLabeling.get_comm _ _ _
        have hC' : C'.IsGallaiColoring := by
          intro A B D hAB hBD hDA
          have h1 : A.out ≠ B.out := fun h ↦ hAB (by rw [← A.out_eq, ← B.out_eq, h])
          have h2 : B.out ≠ D.out := fun h ↦ hBD (by rw [← B.out_eq, ← D.out_eq, h])
          have h3' : D.out ≠ A.out := fun h ↦ hDA (by rw [← D.out_eq, ← A.out_eq, h])
          exact hC h1 h2 h3'
        obtain ⟨m, π', hm, hsurj', hconst', c₁, c₂, htwo'⟩ :=
          ih (Fintype.card Q) hcardQ_lt hcardQ_ge rfl hC'
        refine ⟨m, π' ∘ (C.labelGraph c).connectedComponentMk, hm, hsurj'.comp hsurj_mk, ?_,
          c₁, c₂, ?_⟩
        · intro u u' v v' huv huv' hu hv hne
          have hmk : (C.labelGraph c).connectedComponentMk u ≠
              (C.labelGraph c).connectedComponentMk v := fun h ↦ hne (congrArg π' h)
          have hmk' : (C.labelGraph c).connectedComponentMk u' ≠
              (C.labelGraph c).connectedComponentMk v' := fun h ↦
            hne (hu.trans ((congrArg π' h).trans hv.symm))
          rw [← hC'_eq u v huv hmk, ← hC'_eq u' v' huv' hmk']
          exact hconst' hmk hmk' hu hv hne
        · intro u v huv hne
          have hmk : (C.labelGraph c).connectedComponentMk u ≠
              (C.labelGraph c).connectedComponentMk v := fun h ↦ hne (congrArg π' h)
          rw [← hC'_eq u v huv hmk]
          exact htwo' hmk hne
      · push Not at hdisc
        have hcard_ge3 : 3 ≤ n := by
          by_contra hlt
          have hne2 : Fintype.card V = 2 := by omega
          obtain ⟨u, v, huv, huniv⟩ : ∃ u v : V, u ≠ v ∧ ∀ w : V, w = u ∨ w = v := by
            let e : V ≃ Fin 2 := Fintype.equivFinOfCardEq hne2
            refine ⟨e.symm 0, e.symm 1, e.symm.injective.ne (by decide), fun w ↦ ?_⟩
            have hw : e w = 0 ∨ e w = 1 := by
              generalize hk : e w = k
              fin_cases k <;> simp
            rcases hw with h0 | h1
            · exact Or.inl (by simpa using congrArg e.symm h0)
            · exact Or.inr (by simpa using congrArg e.symm h1)
          have hsub : C.colorSet ⊆ {C.get u v huv} := by
            rintro c ⟨x, y, hxy, rfl⟩
            simp only [Set.mem_singleton_iff]
            rcases huniv x with rfl | rfl <;> rcases huniv y with rfl | rfl
            · exact absurd rfl hxy
            · rfl
            · exact EdgeLabeling.get_comm _ _ hxy
            · exact absurd rfl hxy
          have hle1 : C.colorSet.ncard ≤ 1 := by
            calc C.colorSet.ncard ≤ ({C.get u v huv} : Set K).ncard :=
                  Set.ncard_le_ncard hsub (Set.finite_singleton _)
              _ = 1 := Set.ncard_singleton _
          omega
        obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
        let V' := {x : V // x ≠ v₀}
        have hcardV' : Fintype.card V' = n - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
        have hπ' := ih (n - 1) (by omega) (by omega) hcardV'
          (hC.pullback (Function.Embedding.subtype _))
        obtain ⟨m, π', hπ'⟩ := hπ'
        exact absurd (false_of_all_connected hC h3 hdisc hπ') id

/-- **Gallai's Partition Theorem** (Gallai 1967): in any Gallai coloring of the complete graph on a
finite vertex set with at least two vertices, there exists a nontrivial Gallai partition of the
vertex set. -/
theorem IsGallaiColoring.exists_isGallaiPartition {V K : Type*} [Finite V] [Nontrivial V]
    {C : TopEdgeLabeling V K} (hC : C.IsGallaiColoring) :
    ∃ P : Set (Set V), C.IsGallaiPartition P := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hge2 : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff_nontrivial.mpr ‹Nontrivial V›
  obtain ⟨m, π, hπ⟩ := exists_isGallaiSurj_aux (Fintype.card V) hge2 rfl hC
  exact ⟨_, isGallaiPartition_of_isGallaiSurj hπ⟩

end GallaiTheorem

section Witnesses

/-- A rainbow 3-coloring of `K₃` is not a Gallai coloring. -/
theorem exists_not_isGallaiColoring_fin_three :
    ∃ C : TopEdgeLabeling (Fin 3) (Fin 3), ¬ C.IsGallaiColoring := by
  let C : TopEdgeLabeling (Fin 3) (Fin 3) :=
    EdgeLabeling.mk (fun i j _ ↦ i + j) (fun i j _ ↦ add_comm j i)
  refine ⟨C, fun hC ↦ ?_⟩
  have h := hC (u := (0 : Fin 3)) (v := 1) (w := 2) (by decide) (by decide) (by decide)
  simp [C, EdgeLabeling.get_mk] at h

/-- There exists a genuine 3-color Gallai coloring of `K₄`, witnessing non-degeneracy of
`IsGallaiColoring` and `IsGallaiPartition` beyond 2-colorings. -/
theorem exists_isGallaiColoring_three_colors_fin_four :
    ∃ C : TopEdgeLabeling (Fin 4) (Fin 3),
      C.IsGallaiColoring ∧
      C.colorSet.ncard = 3 ∧
      ∃ P : Set (Set (Fin 4)), C.IsGallaiPartition P := by
  let C : TopEdgeLabeling (Fin 4) (Fin 3) :=
    EdgeLabeling.mk
      (fun i j hij ↦ ⟨min i.val j.val, by have := Fin.val_ne_of_ne hij; omega⟩)
      (fun i j _ ↦ by ext; exact min_comm j.val i.val)
  have hC : C.IsGallaiColoring := by
    intro u v w huv hvw hwu
    simp only [C, EdgeLabeling.get_mk, Fin.mk.injEq]
    omega
  have hcs : C.colorSet = Set.univ := by
    ext c
    simp only [mem_colorSet_iff, Set.mem_univ, iff_true]
    fin_cases c
    · exact ⟨0, 1, by decide, by simp [C, EdgeLabeling.get_mk]⟩
    · exact ⟨1, 2, by decide, by simp [C, EdgeLabeling.get_mk]⟩
    · exact ⟨2, 3, by decide, by simp [C, EdgeLabeling.get_mk]⟩
  have hcard : C.colorSet.ncard = 3 := by
    rw [hcs, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  exact ⟨C, hC, hcard, hC.exists_isGallaiPartition⟩

end Witnesses

end TopEdgeLabeling

end SimpleGraph

module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import PaperLib.Combinatorics.SimpleGraph.DisjointCliques

/-!
# Graph Homomorphic Equivalence and Product Clique Numbers

This module develops basic properties of homomorphic equivalence between simple graphs together with
monotone invariants and exact clique numbers of Cartesian products, complete equipartite graphs,
and uniform disjoint unions of cliques.

## Main Definitions

* `SimpleGraph.HomEquiv`: homomorphic equivalence `G.HomEquiv H` between simple graphs `G` and `H`,
  defined as the mutual existence of graph homomorphisms `G →g H` and `H →g G`.

## Main Results

* `SimpleGraph.HomEquiv.refl`, `SimpleGraph.HomEquiv.symm`, `SimpleGraph.HomEquiv.trans`:
  homomorphic equivalence is reflexive, symmetric, and transitive.
* `SimpleGraph.Iso.homEquiv`: isomorphic simple graphs are homomorphically equivalent.
* `SimpleGraph.cliqueNum_mono_of_hom`, `SimpleGraph.HomEquiv.cliqueNum_eq`,
  `SimpleGraph.not_homEquiv_of_cliqueNum_ne`: clique number monotonicity under graph homomorphisms
  and invariance under homomorphic equivalence.
* `SimpleGraph.HomEquiv.chromaticNumber_eq`, `SimpleGraph.HomEquiv.colorable_iff`: invariance of
  chromatic number and `n`-colorability under homomorphic equivalence.
* `SimpleGraph.cliqueNum_boxProd`: the clique number of a Cartesian product `G □ H` of nonempty
  finite graphs equals `max G.cliqueNum H.cliqueNum`.
* `SimpleGraph.cliqueNum_completeEquipartiteGraph_of_pos`,
  `SimpleGraph.cliqueNum_uniformDisjointCliques`: exact clique numbers of complete equipartite
  graphs and uniform disjoint unions of cliques.

## Implementation Notes

All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* Saeed Shaebani, *Concerning FAT Colorings of Graphs*, arXiv:2512.11153 (2025) (source licensed
  under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-- Two simple graphs `G` and `H` are homomorphically equivalent (`G.HomEquiv H`) if there exist
graph homomorphisms in both directions, `G →g H` and `H →g G`. -/
@[expose]
def HomEquiv {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  Nonempty (G →g H) ∧ Nonempty (H →g G)

/-- Definitional unfolding of `SimpleGraph.HomEquiv`. -/
theorem homEquiv_def {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    G.HomEquiv H = (Nonempty (G →g H) ∧ Nonempty (H →g G)) :=
  rfl

/-- Characterization of `SimpleGraph.HomEquiv` in terms of mutual graph homomorphisms. -/
@[simp, grind =]
theorem homEquiv_iff {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    G.HomEquiv H ↔ Nonempty (G →g H) ∧ Nonempty (H →g G) :=
  Iff.rfl

/-- Every simple graph is homomorphically equivalent to itself. -/
@[refl]
theorem HomEquiv.refl {V : Type*} (G : SimpleGraph V) : G.HomEquiv G :=
  ⟨⟨Hom.id⟩, ⟨Hom.id⟩⟩

/-- Homomorphic equivalence of simple graphs is symmetric. -/
@[symm]
theorem HomEquiv.symm {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : G.HomEquiv H) : H.HomEquiv G :=
  ⟨h.2, h.1⟩

/-- Homomorphic equivalence of simple graphs is transitive. -/
@[trans]
theorem HomEquiv.trans {U V W : Type*} {G : SimpleGraph U} {H : SimpleGraph V}
    {K : SimpleGraph W} (h₁ : G.HomEquiv H) (h₂ : H.HomEquiv K) : G.HomEquiv K :=
  let ⟨f₁⟩ := h₁.1
  let ⟨f₂⟩ := h₂.1
  let ⟨g₁⟩ := h₁.2
  let ⟨g₂⟩ := h₂.2
  ⟨⟨f₂.comp f₁⟩, ⟨g₁.comp g₂⟩⟩

/-- Isomorphic simple graphs are homomorphically equivalent. -/
theorem Iso.homEquiv {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.HomEquiv H :=
  ⟨⟨e.toHom⟩, ⟨e.symm.toHom⟩⟩

/-- A graph homomorphism `G →g H` into a finite graph `H` cannot decrease the clique number. -/
theorem cliqueNum_mono_of_hom {V W : Type*} [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) : G.cliqueNum ≤ H.cliqueNum := by
  classical
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  have hinj : Set.InjOn f (s : Set V) := by
    intro a ha b hb hfab
    by_contra hab
    exact (f.map_adj (hs.isClique ha hb hab)).ne hfab
  have hclq : H.IsClique (s.image f : Set W) := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun h ↦ hxy (congrArg f h)
    exact f.map_adj (hs.isClique ha hb hab)
  calc
    G.cliqueNum = s.card := hs.card_eq.symm
    _ = (s.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ H.cliqueNum := hclq.card_le_cliqueNum

/-- Homomorphically equivalent finite simple graphs have the same clique number. -/
theorem HomEquiv.cliqueNum_eq {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (h : G.HomEquiv H) : G.cliqueNum = H.cliqueNum := by
  obtain ⟨⟨f⟩, ⟨g⟩⟩ := h
  exact le_antisymm (cliqueNum_mono_of_hom f) (cliqueNum_mono_of_hom g)

/-- Finite simple graphs with distinct clique numbers cannot be homomorphically equivalent. -/
theorem not_homEquiv_of_cliqueNum_ne {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (hne : G.cliqueNum ≠ H.cliqueNum) : ¬ G.HomEquiv H :=
  fun h ↦ hne h.cliqueNum_eq

/-- Homomorphically equivalent simple graphs have the same chromatic number. -/
theorem HomEquiv.chromaticNumber_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : G.HomEquiv H) : G.chromaticNumber = H.chromaticNumber := by
  obtain ⟨⟨f⟩, ⟨g⟩⟩ := h
  exact le_antisymm (chromaticNumber_mono_of_hom f) (chromaticNumber_mono_of_hom g)

/-- Homomorphically equivalent simple graphs are `n`-colorable for the exact same `n`. -/
theorem HomEquiv.colorable_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : G.HomEquiv H) (n : ℕ) : G.Colorable n ↔ H.Colorable n := by
  obtain ⟨⟨f⟩, ⟨g⟩⟩ := h
  exact ⟨fun hc ↦ hc.of_hom g, fun hc ↦ hc.of_hom f⟩

private lemma isClique_boxProd_coord_const {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {s : Finset (V × W)} (hs : (G □ H).IsClique (s : Set (V × W))) :
    (∀ y ∈ s, ∀ z ∈ s, y.2 = z.2) ∨ (∀ y ∈ s, ∀ z ∈ s, y.1 = z.1) := by
  by_cases h1 : ∀ y ∈ s, ∀ z ∈ s, y.1 = z.1
  · exact Or.inr h1
  · left
    push Not at h1
    obtain ⟨x₀, hx₀, x₁, hx₁, hxne⟩ := h1
    have hx_snd : x₀.2 = x₁.2 := by
      have hadj := hs hx₀ hx₁ (fun h ↦ hxne (congrArg Prod.fst h))
      rcases boxProd_adj.mp hadj with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact False.elim (hxne h)
    suffices hconst : ∀ y ∈ s, y.2 = x₀.2 from
      fun y hy z hz ↦ (hconst y hy).trans (hconst z hz).symm
    intro y hy
    by_cases hy₀ : y = x₀
    · exact congrArg Prod.snd hy₀
    · by_cases hy₁ : y = x₁
      · exact (congrArg Prod.snd hy₁).trans hx_snd.symm
      · rcases boxProd_adj.mp (hs hy hx₀ hy₀) with ⟨_, h⟩ | ⟨hadj₀, hfst₀⟩
        · exact h
        · rcases boxProd_adj.mp (hs hy hx₁ hy₁) with ⟨_, h⟩ | ⟨_, hfst₁⟩
          · exact h.trans hx_snd.symm
          · exact False.elim (hxne (hfst₀.symm.trans hfst₁))

/-- The clique number of the Cartesian product `G □ H` of nonempty finite simple graphs equals the
maximum of the clique numbers of `G` and `H`. -/
theorem cliqueNum_boxProd {V W : Type*} [Finite V] [Finite W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G □ H).cliqueNum = max G.cliqueNum H.cliqueNum := by
  classical
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (G □ H).exists_isNClique_cliqueNum
    rw [← hs.card_eq]
    rcases isClique_boxProd_coord_const hs.isClique with h2 | h1
    · have hinj : Set.InjOn Prod.fst (s : Set (V × W)) := by
        intro y hy z hz hfst
        exact Prod.ext hfst (h2 y hy z hz)
      have hclq : G.IsClique (s.image Prod.fst : Set V) := by
        intro a ha b hb hab
        rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨y, hy, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hb) with ⟨z, hz, rfl⟩
        have hyz : y ≠ z := fun h ↦ hab (congrArg Prod.fst h)
        rcases boxProd_adj.mp (hs.isClique hy hz hyz) with ⟨hadj, _⟩ | ⟨hadj, _⟩
        · exact hadj
        · exact False.elim (hadj.ne (h2 y hy z hz))
      calc
        s.card = (s.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ G.cliqueNum := hclq.card_le_cliqueNum
        _ ≤ max G.cliqueNum H.cliqueNum := le_max_left _ _
    · have hinj : Set.InjOn Prod.snd (s : Set (V × W)) := by
        intro y hy z hz hsnd
        exact Prod.ext (h1 y hy z hz) hsnd
      have hclq : H.IsClique (s.image Prod.snd : Set W) := by
        intro a ha b hb hab
        rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨y, hy, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hb) with ⟨z, hz, rfl⟩
        have hyz : y ≠ z := fun h ↦ hab (congrArg Prod.snd h)
        rcases boxProd_adj.mp (hs.isClique hy hz hyz) with ⟨hadj, _⟩ | ⟨hadj, _⟩
        · exact False.elim (hadj.ne (h1 y hy z hz))
        · exact hadj
      calc
        s.card = (s.image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ H.cliqueNum := hclq.card_le_cliqueNum
        _ ≤ max G.cliqueNum H.cliqueNum := le_max_right _ _
  · refine max_le ?_ ?_
    · exact cliqueNum_mono_of_hom (boxProdLeft (G := G) (H := H) (Classical.arbitrary W)).toHom
    · exact cliqueNum_mono_of_hom (boxProdRight (G := G) (H := H) (Classical.arbitrary V)).toHom

/-- For `a > 0`, the complete `k`-partite graph with parts of equal size `a` has clique number
equal to `k`. -/
theorem cliqueNum_completeEquipartiteGraph_of_pos (k : ℕ) {a : ℕ} (ha : 0 < a) :
    (completeEquipartiteGraph k a).cliqueNum = k := by
  classical
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (completeEquipartiteGraph k a).exists_isNClique_cliqueNum
    have hinj : Set.InjOn Prod.fst (s : Set (Fin k × Fin a)) := by
      intro x hx y hy hfst
      by_contra hxy
      exact (completeEquipartiteGraph_adj.mp (hs.isClique hx hy hxy)) hfst
    calc
      (completeEquipartiteGraph k a).cliqueNum = s.card := hs.card_eq.symm
      _ = (s.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card (Fin k) := Finset.card_le_univ _
      _ = k := Fintype.card_fin k
  · let y₀ : Fin a := ⟨0, ha⟩
    let t : Finset (Fin k × Fin a) := Finset.univ.image (fun i : Fin k ↦ (i, y₀))
    have hinj : Function.Injective (fun i : Fin k ↦ (i, y₀)) :=
      fun _ _ h ↦ congrArg Prod.fst h
    have hclq : (completeEquipartiteGraph k a).IsClique (t : Set (Fin k × Fin a)) := by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨j, _, rfl⟩
      exact completeEquipartiteGraph_adj.mpr (fun hij ↦ hxy (congrArg (fun r ↦ (r, y₀)) hij))
    calc
      k = (Finset.univ : Finset (Fin k)).card := (Finset.card_fin k).symm
      _ = t.card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (completeEquipartiteGraph k a).cliqueNum := hclq.card_le_cliqueNum

/-- For `m > 0`, the disjoint union `uniformDisjointCliques m k` of `m` cliques of size `k`
has clique number equal to `k`. -/
theorem cliqueNum_uniformDisjointCliques {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (uniformDisjointCliques m k).cliqueNum = k := by
  classical
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (uniformDisjointCliques m k).exists_isNClique_cliqueNum
    have hinj : Set.InjOn Prod.snd (s : Set (Fin m × Fin k)) := by
      intro x hx y hy hsnd
      by_contra hxy
      exact ((uniformDisjointCliques_adj x y).mp (hs.isClique hx hy hxy)).2 hsnd
    calc
      (uniformDisjointCliques m k).cliqueNum = s.card := hs.card_eq.symm
      _ = (s.image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card (Fin k) := Finset.card_le_univ _
      _ = k := Fintype.card_fin k
  · let i₀ : Fin m := ⟨0, hm⟩
    let t : Finset (Fin m × Fin k) := Finset.univ.image (fun j : Fin k ↦ (i₀, j))
    have hinj : Function.Injective (fun j : Fin k ↦ (i₀, j)) :=
      fun _ _ h ↦ congrArg Prod.snd h
    have hclq : (uniformDisjointCliques m k).IsClique (t : Set (Fin m × Fin k)) := by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨j₂, _, rfl⟩
      refine (uniformDisjointCliques_adj _ _).mpr ⟨rfl, fun hj ↦ hxy ?_⟩
      exact congrArg (fun r ↦ (i₀, r)) hj
    calc
      k = (Finset.univ : Finset (Fin k)).card := (Finset.card_fin k).symm
      _ = t.card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (uniformDisjointCliques m k).cliqueNum := hclq.card_le_cliqueNum

end SimpleGraph

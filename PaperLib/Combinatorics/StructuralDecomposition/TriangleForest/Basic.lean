/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Combinatorics.Compactness

/-!
# Triangle-Forests: Definition, Permanence, Compactness, Base Cases

This module defines the canonical **triangle-forest** predicate `SimpleGraph.IsTriangleForest` on
arbitrary simple graphs (every simple cycle has length `3`, equivalently every biconnected block
is an isolated vertex, an edge, or a triangle), develops its permanence and compactness properties,
and proves base cases and hypothesis-sharpness counterexamples, all under standard Lean axioms:

1. **Canonical triangle-forest carrier and permanence API (`def:ptf_triangle_forest`,
   `prop:ptf_permanence_compactness`)**:
   - `SimpleGraph.IsTriangleForest`: every cycle `c : G.Walk u u` satisfies `c.length = 3`, with
     unfolding lemmas `SimpleGraph.isTriangleForest_def` and `SimpleGraph.isTriangleForest_iff`.
   - Permanence under acyclic graphs (`SimpleGraph.IsAcyclic.isTriangleForest`), spanning
     subgraphs (`SimpleGraph.IsTriangleForest.mono`), injective graph copies
     (`SimpleGraph.Copy.isTriangleForest`), induced subgraphs
     (`SimpleGraph.IsTriangleForest.induce`), and graph isomorphisms
     (`SimpleGraph.Iso.isTriangleForest_iff`).
   - Cardinality base cases (`SimpleGraph.isTriangleForest_of_card_le_three`,
     `SimpleGraph.isTriangleForest_completeGraph_fin3`), finite-subgraph local character
     (`SimpleGraph.isTriangleForest_of_forall_finite_induce`), and Rado-selection compactness for
     binary vertex partitions into induced triangle-forests
     (`SimpleGraph.exists_partition_isTriangleForest_of_forall_finite_induce`).
2. **Base cases and sharpness witnesses (`prop:ptf_base_and_sharpness`)**:
   - Every bipartite simple graph admits a binary vertex partition into two edgeless (hence
     triangle-forest) induced subgraphs
     (`SimpleGraph.IsBipartite.exists_partition_isTriangleForest`).
   - $K_4$ on `Fin 4` is not a triangle-forest
     (`SimpleGraph.not_isTriangleForest_completeGraph_fin4`).
   - $K_6$ on `Fin 6` partitions into two induced copies of $K_3$
     (`SimpleGraph.exists_partition_isTriangleForest_completeGraph_fin6`).
   - $K_7$ on `Fin 7` admits no binary vertex partition into two induced triangle-forests
     (`SimpleGraph.not_exists_partition_isTriangleForest_completeGraph_fin7`).

The planar vertex-partition theorem itself is in
`PaperLib.Combinatorics.StructuralDecomposition.PlanarTriangleForest`.

## References

* Marc Distel, Kevin Hendrey, Nikolai Karol, David R. Wood, Jung Hon Yip, *Treewidth 2 in the
  Planar Graph Product Structure Theorem*, arXiv:2411.00343 (2024) (source licensed under CC BY
  4.0).
-/

public section

namespace SimpleGraph

section TriangleForestAPI

/-- A simple graph `G` is a **triangle-forest** if every simple cycle in `G` has length `3`
(equivalently, every cycle in `G` is a triangle, so `G` contains no simple cycle of length `4` or
greater). -/
def IsTriangleForest {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ ⦃u : V⦄ (c : G.Walk u u), c.IsCycle → c.length = 3

lemma isTriangleForest_def {V : Type*} (G : SimpleGraph V) :
    G.IsTriangleForest = ∀ ⦃u : V⦄ (c : G.Walk u u), c.IsCycle → c.length = 3 :=
  propext Iff.rfl

@[simp, grind =]
lemma isTriangleForest_iff {V : Type*} {G : SimpleGraph V} :
    G.IsTriangleForest ↔ ∀ ⦃u : V⦄ (c : G.Walk u u), c.IsCycle → c.length = 3 :=
  Iff.rfl

/-- Every acyclic simple graph (forest) on an arbitrary vertex type `V` is vacuously a
triangle-forest. -/
theorem IsAcyclic.isTriangleForest {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic) :
    G.IsTriangleForest :=
  fun _ c hc ↦ False.elim (hG c hc)

/-- Triangle-forests are closed downward under spanning subgraphs. -/
theorem IsTriangleForest.mono {V : Type*} {G H : SimpleGraph V} (hle : G ≤ H)
    (hH : H.IsTriangleForest) : G.IsTriangleForest := by
  intro u c hc
  simpa using hH (c.mapLe hle) (hc.mapLe hle)

/-- Pulling back along an injective graph homomorphism (`SimpleGraph.Copy`) preserves the
triangle-forest property. -/
theorem Copy.isTriangleForest {V W : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (f : Copy H G) (hG : G.IsTriangleForest) : H.IsTriangleForest := by
  intro u c hc
  simpa using hG (c.map f.toHom) (hc.map f.injective)

/-- Every induced subgraph of a triangle-forest is a triangle-forest. -/
theorem IsTriangleForest.induce {V : Type*} {G : SimpleGraph V} (hG : G.IsTriangleForest)
    (s : Set V) : (G.induce s).IsTriangleForest :=
  (Embedding.induce s).toCopy.isTriangleForest hG

/-- Graph isomorphisms preserve the triangle-forest property. -/
theorem Iso.isTriangleForest_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.IsTriangleForest ↔ H.IsTriangleForest :=
  ⟨e.symm.toCopy.isTriangleForest, e.toCopy.isTriangleForest⟩

/-- Every simple graph on at most `3` vertices is a triangle-forest, since every simple cycle has
length at least `3` and visits `c.length` pairwise distinct vertices in `c.support.tail`. -/
theorem isTriangleForest_of_card_le_three {V : Type*} [Finite V] (G : SimpleGraph V)
    (hV : Nat.card V ≤ 3) : G.IsTriangleForest := by
  have := Fintype.ofFinite V
  intro u c hc
  have hge : 3 ≤ c.length := hc.three_le_length
  have hnodup : c.support.tail.Nodup := hc.support_nodup
  have hlen_tail : c.support.tail.length = c.length := by
    have hsup : c.support.length = c.length + 1 := c.length_support
    simp [hsup]
  have hle_card : c.support.tail.length ≤ Fintype.card V := hnodup.length_le_card
  have hcard_eq : Fintype.card V = Nat.card V := (Nat.card_eq_fintype_card (α := V)).symm
  omega

/-- The complete graph $K_3$ on `Fin 3` is a triangle-forest. -/
theorem isTriangleForest_completeGraph_fin3 : (completeGraph (Fin 3)).IsTriangleForest :=
  isTriangleForest_of_card_le_three (completeGraph (Fin 3)) (by simp)

/-- Local character of triangle-forests: a simple graph `G` on an arbitrary vertex type `V` is a
triangle-forest whenever every finite induced subgraph `G.induce (S : Set V)` is a
triangle-forest. -/
theorem isTriangleForest_of_forall_finite_induce {V : Type*} {G : SimpleGraph V}
    (h : ∀ S : Finset V, (G.induce (S : Set V)).IsTriangleForest) : G.IsTriangleForest := by
  classical
  intro u c hc
  let S : Finset V := c.support.toFinset
  have hmem : ∀ x ∈ c.support, x ∈ (S : Set V) := fun x hx ↦
    Finset.mem_coe.mpr (List.mem_toFinset.mpr hx)
  let c' := c.induce (S : Set V) hmem
  have hmap : c'.map (Embedding.induce (S : Set V)).toHom = c := Walk.map_induce c hmem
  have hc' : c'.IsCycle := Walk.IsCycle.of_map (hmap.symm ▸ hc)
  have hlen : c'.length = c.length :=
    (c'.length_map (Embedding.induce (S : Set V)).toHom).symm.trans (congrArg Walk.length hmap)
  exact hlen.symm.trans (h S c' hc')

private lemma isTriangleForest_induce_fiber_of_rado {V : Type*} {G : SimpleGraph V}
    {V₁S V₂S : (S : Finset V) → Set S}
    (huniv : ∀ S : Finset V, V₁S S ∪ V₂S S = Set.univ)
    (h₁ : ∀ S : Finset V, ((G.induce (S : Set V)).induce (V₁S S)).IsTriangleForest)
    (h₂ : ∀ S : Finset V, ((G.induce (S : Set V)).induce (V₂S S)).IsTriangleForest)
    {g : (S : Finset V) → (x : S) → Bool}
    (hg : ∀ (S : Finset V) (x : S), (g S x = true ↔ x ∈ V₁S S))
    {χ : V → Bool}
    (hχ : ∀ S : Finset V, ∃ (T : Finset V) (hST : S ⊆ T),
      ∀ x : S, χ x.val = g T (Set.inclusion hST x))
    (b : Bool) :
    (G.induce {v : V | χ v = b}).IsTriangleForest := by
  classical
  apply isTriangleForest_of_forall_finite_induce
  intro A
  let S : Finset V := A.image (fun x ↦ x.val)
  obtain ⟨T, hST, hagree⟩ := hχ S
  have memS : ∀ x : A, x.val.val ∈ S := fun x ↦ Finset.mem_image_of_mem (fun y ↦ y.val) x.property
  cases b with
  | true =>
    have hmem₁ : ∀ x : A, (⟨x.val.val, hST (memS x)⟩ : T) ∈ V₁S T := by
      intro x
      rw [← hg T]
      exact (hagree ⟨x.val.val, memS x⟩).symm.trans x.val.property
    let f : ((G.induce {v : V | χ v = true}).induce (A : Set {v : V | χ v = true})) →g
        ((G.induce (T : Set V)).induce (V₁S T)) :=
      { toFun := fun x ↦ ⟨⟨x.val.val, hST (memS x)⟩, hmem₁ x⟩
        map_rel' := fun hadj ↦ hadj }
    have hinj : Function.Injective f := fun x y hxy ↦
      Subtype.ext (Subtype.ext (congrArg (fun z ↦ z.val.val) hxy))
    exact (Copy.mk f hinj).isTriangleForest (h₁ T)
  | false =>
    have hmem₂ : ∀ x : A, (⟨x.val.val, hST (memS x)⟩ : T) ∈ V₂S T := by
      intro x
      have hfalse : g T ⟨x.val.val, hST (memS x)⟩ = false :=
        (hagree ⟨x.val.val, memS x⟩).symm.trans x.val.property
      have hnot₁ : (⟨x.val.val, hST (memS x)⟩ : T) ∉ V₁S T := by
        rw [← hg T, hfalse]
        decide
      have hunivx : (⟨x.val.val, hST (memS x)⟩ : T) ∈ V₁S T ∪ V₂S T := by
        rw [huniv T]
        trivial
      exact hunivx.resolve_left hnot₁
    let f : ((G.induce {v : V | χ v = false}).induce (A : Set {v : V | χ v = false})) →g
        ((G.induce (T : Set V)).induce (V₂S T)) :=
      { toFun := fun x ↦ ⟨⟨x.val.val, hST (memS x)⟩, hmem₂ x⟩
        map_rel' := fun hadj ↦ hadj }
    have hinj : Function.Injective f := fun x y hxy ↦
      Subtype.ext (Subtype.ext (congrArg (fun z ↦ z.val.val) hxy))
    exact (Copy.mk f hinj).isTriangleForest (h₂ T)

/-- **Compactness for binary triangle-forest partitions**: if every finite induced subgraph of `G`
admits a binary vertex partition into two induced triangle-forests, then `G` itself admits a
binary vertex partition into two induced triangle-forests. Proved via Rado's selection lemma on
`Bool`. -/
theorem exists_partition_isTriangleForest_of_forall_finite_induce {V : Type*} {G : SimpleGraph V}
    (h : ∀ S : Finset V, ∃ V₁ V₂ : Set S, Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Set.univ ∧
      ((G.induce (S : Set V)).induce V₁).IsTriangleForest ∧
      ((G.induce (S : Set V)).induce V₂).IsTriangleForest) :
    ∃ V₁ V₂ : Set V, Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Set.univ ∧
      (G.induce V₁).IsTriangleForest ∧ (G.induce V₂).IsTriangleForest := by
  classical
  let V₁S : (S : Finset V) → Set S := fun S ↦ (h S).choose
  let V₂S : (S : Finset V) → Set S := fun S ↦ (h S).choose_spec.choose
  have hspec : ∀ S : Finset V, Disjoint (V₁S S) (V₂S S) ∧ V₁S S ∪ V₂S S = Set.univ ∧
      ((G.induce (S : Set V)).induce (V₁S S)).IsTriangleForest ∧
      ((G.induce (S : Set V)).induce (V₂S S)).IsTriangleForest :=
    fun S ↦ (h S).choose_spec.choose_spec
  let g : (S : Finset V) → (x : S) → Bool := fun S x ↦ decide (x ∈ V₁S S)
  obtain ⟨χ, hχ⟩ := Finset.rado_selection_subtype (β := fun _ : V ↦ Bool) g
  refine ⟨{v | χ v = true}, {v | χ v = false}, ?_, ?_, ?_, ?_⟩
  · refine Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    simp only [Set.mem_ofPred_eq] at hv₁ hv₂
    rw [hv₁] at hv₂
    exact Bool.noConfusion hv₂
  · ext v
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    cases χ v <;> simp
  · exact isTriangleForest_induce_fiber_of_rado
      (fun S ↦ (hspec S).2.1) (fun S ↦ (hspec S).2.2.1) (fun S ↦ (hspec S).2.2.2)
      (fun _ _ ↦ decide_eq_true_iff) hχ true
  · exact isTriangleForest_induce_fiber_of_rado
      (fun S ↦ (hspec S).2.1) (fun S ↦ (hspec S).2.2.1) (fun S ↦ (hspec S).2.2.2)
      (fun _ _ ↦ decide_eq_true_iff) hχ false

end TriangleForestAPI

section StandardAxiomsBaseAndSharpness

/-- Unconditional base case under standard Lean axioms: every bipartite simple graph on an
arbitrary vertex type `V` admits a partition into two edgeless (hence acyclic and triangle-forest)
induced subgraphs. -/
theorem IsBipartite.exists_partition_isTriangleForest {V : Type*} {G : SimpleGraph V}
    (hG : G.IsBipartite) :
    ∃ V₁ V₂ : Set V, Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Set.univ ∧
      (G.induce V₁).IsTriangleForest ∧ (G.induce V₂).IsTriangleForest := by
  obtain ⟨c⟩ := hG
  refine ⟨{v | c v = 0}, {v | c v = 1}, ?_, ?_, ?_, ?_⟩
  · refine Set.disjoint_left.mpr fun v hv₀ hv₁ ↦ ?_
    simp only [Set.mem_ofPred_eq] at hv₀ hv₁
    exact absurd (hv₀.symm.trans hv₁) (by decide)
  · ext v
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, Fin.ext_iff]
    have hv := (c v).isLt
    simp only [Fin.val_zero, Fin.val_one]
    omega
  · refine IsTriangleForest.mono (H := ⊥) (fun x y hadj ↦ ?_) isAcyclic_bot.isTriangleForest
    exact c.valid hadj (x.property.trans y.property.symm)
  · refine IsTriangleForest.mono (H := ⊥) (fun x y hadj ↦ ?_) isAcyclic_bot.isTriangleForest
    exact c.valid hadj (x.property.trans y.property.symm)

/-- A Wagner-planar graph need not be a single triangle-forest: the complete graph $K_4$ on
`Fin 4` contains the $4$-cycle `0 - 1 - 2 - 3 - 0` and is therefore not a triangle-forest. -/
theorem not_isTriangleForest_completeGraph_fin4 : ¬ (completeGraph (Fin 4)).IsTriangleForest := by
  intro h
  let p : (completeGraph (Fin 4)).Walk 1 0 :=
    .cons (v := 2) (by decide) (.cons (v := 3) (by decide) (.cons (by decide) .nil))
  have hp : p.IsPath := by
    refine Walk.IsPath.mk' ?_
    dsimp [p]
    decide
  have hnot_mem : s((0 : Fin 4), 1) ∉ p.edges := by
    dsimp [p]
    decide
  let c : (completeGraph (Fin 4)).Walk 0 0 := .cons (by decide) p
  have hc : c.IsCycle := (Walk.cons_isCycle_iff p (by decide)).mpr ⟨hp, hnot_mem⟩
  have hlen : c.length = 3 := h c hc
  have hlen4 : c.length = 4 := rfl
  omega

/-- Non-converse witness to Wagner planarity: the non-planar complete graph $K_6$ on `Fin 6`
partitions into two vertex subsets of size `3`, each inducing a copy of $K_3$ and hence a
triangle-forest. -/
theorem exists_partition_isTriangleForest_completeGraph_fin6 :
    ∃ V₁ V₂ : Set (Fin 6), Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Set.univ ∧
      ((completeGraph (Fin 6)).induce V₁).IsTriangleForest ∧
      ((completeGraph (Fin 6)).induce V₂).IsTriangleForest := by
  let V₁ : Set (Fin 6) := {i | i.val < 3}
  let V₂ : Set (Fin 6) := {i | 3 ≤ i.val}
  refine ⟨V₁, V₂, ?_, ?_, ?_, ?_⟩
  · refine Set.disjoint_left.mpr fun i h₁ h₂ ↦ ?_
    simp only [Set.mem_ofPred_eq, V₁, V₂] at h₁ h₂
    omega
  · ext i
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, V₁, V₂]
    omega
  · refine isTriangleForest_of_card_le_three _ ?_
    let f : V₁ → Fin 3 := fun x ↦ ⟨x.val.val, x.property⟩
    have hinj : Function.Injective f := fun x y h ↦ by
      have hval : (f x).val = (f y).val := congrArg Fin.val h
      exact Subtype.ext (Fin.ext hval)
    simpa using Nat.card_le_card_of_injective f hinj
  · refine isTriangleForest_of_card_le_three _ ?_
    let f : V₂ → Fin 3 := fun x ↦ ⟨x.val.val - 3, by have := x.val.isLt; omega⟩
    have hinj : Function.Injective f := by
      intro x y h
      apply Subtype.ext
      apply Fin.ext
      have hx : 3 ≤ x.val.val := x.property
      have hy : 3 ≤ y.val.val := y.property
      have hval : (f x).val = (f y).val := congrArg Fin.val h
      dsimp [f] at hval
      omega
    simpa using Nat.card_le_card_of_injective f hinj

private lemma not_isTriangleForest_induce_completeGraph_of_four_le {n : ℕ} {s : Set (Fin n)}
    [Fintype s] (h4 : 4 ≤ Fintype.card s) :
    ¬ ((completeGraph (Fin n)).induce s).IsTriangleForest := by
  have hcard : Fintype.card (Fin 4) ≤ Fintype.card s := by simpa using h4
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  let φ : Copy (completeGraph (Fin 4)) ((completeGraph (Fin n)).induce s) :=
    { toHom :=
        { toFun := f
          map_rel' := fun {i j} hij ↦ (Subtype.val_injective.comp f.injective).ne hij }
      injective' := f.injective }
  exact fun hs ↦ not_isTriangleForest_completeGraph_fin4 (φ.isTriangleForest hs)

/-- Hypothesis-sharpness counterexample when Wagner planarity is dropped: the complete graph $K_7$
on `Fin 7` admits no binary vertex partition into two induced triangle-forests, since by
pigeonhole one part has cardinality at least `4` and therefore contains an induced copy of
$K_4$. -/
theorem not_exists_partition_isTriangleForest_completeGraph_fin7 :
    ¬ ∃ V₁ V₂ : Set (Fin 7), Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Set.univ ∧
      ((completeGraph (Fin 7)).induce V₁).IsTriangleForest ∧
      ((completeGraph (Fin 7)).induce V₂).IsTriangleForest := by
  classical
  rintro ⟨V₁, V₂, hdisj, huniv, h₁, h₂⟩
  have hdisj_fin : Disjoint V₁.toFinset V₂.toFinset := Set.disjoint_toFinset.mpr hdisj
  have huniv_fin : V₁.toFinset ∪ V₂.toFinset = Finset.univ := by
    ext x
    simpa using Set.ext_iff.mp huniv x
  have hsum : V₁.toFinset.card + V₂.toFinset.card = 7 := by
    have hcard := congrArg Finset.card huniv_fin
    rw [Finset.card_union_of_disjoint hdisj_fin, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  rcases (by omega : 4 ≤ V₁.toFinset.card ∨ 4 ≤ V₂.toFinset.card) with h4 | h4
  · rw [Set.toFinset_card] at h4
    exact not_isTriangleForest_induce_completeGraph_of_four_le h4 h₁
  · rw [Set.toFinset_card] at h4
    exact not_isTriangleForest_induce_completeGraph_of_four_le h4 h₂

end StandardAxiomsBaseAndSharpness

end SimpleGraph

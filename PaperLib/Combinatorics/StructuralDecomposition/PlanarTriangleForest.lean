module

public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import PaperLib.Meta.Megatheorem
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import PaperLib.Combinatorics.GraphMinor.Contraction
import PaperLib.Combinatorics.GraphMinor.GridForcing.MinorPacking
import Mathlib.Combinatorics.Compactness

/-!
# Triangle-Forests and Planar Triangle-Forest Vertex Partitions

This module defines the canonical **triangle-forest** predicate `SimpleGraph.IsTriangleForest` on
arbitrary simple graphs (every simple cycle has length `3`, equivalently every biconnected block
is an isolated vertex, an edge, or a triangle), develops its permanence and compactness properties
under standard Lean axioms, proves unconditional base cases and hypothesis-sharpness
counterexamples under standard Lean axioms, and states the **planar triangle-forest
vertex-partition theorem** (Thomassen 1995, Theorem 4.1, via separating-triangle decomposition
and Tutte cycles in cubic planar duals after Tutte 1956 and Thomas–Yu 1994) as a canonical
`megatheorem` together with its infinite, topologically planar, and graph-minor
`@[megatheorem_corollary]` consequences:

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
2. **Unmarked base cases and sharpness witnesses under standard Lean axioms
   (`prop:ptf_base_and_sharpness`)**:
   - Every bipartite simple graph on an arbitrary vertex type admits a binary vertex partition
     into two edgeless (hence triangle-forest) induced subgraphs
     (`SimpleGraph.IsBipartite.exists_partition_isTriangleForest`).
   - A planar graph need not be a single triangle-forest: $K_4$ on `Fin 4` contains a $4$-cycle
     and is not a triangle-forest (`SimpleGraph.not_isTriangleForest_completeGraph_fin4`).
   - Non-converse to planarity: the non-planar complete graph $K_6$ on `Fin 6` partitions into two
     induced copies of $K_3$, each a triangle-forest
     (`SimpleGraph.exists_partition_isTriangleForest_completeGraph_fin6`).
   - Sharpness when Wagner planarity is dropped: the complete graph $K_7$ on `Fin 7` admits no
     binary vertex partition into two induced triangle-forests
     (`SimpleGraph.not_exists_partition_isTriangleForest_completeGraph_fin7`).
3. **Planar triangle-forest vertex-partition theorem and consequences
   (`thm:ptf_partition`, `cor:ptf_partition_consequences`)**:
   - `SimpleGraph.IsWagnerPlanar.exists_partition_isTriangleForest`: every finite Wagner-planar
     simple graph admits a partition $V = V_1 \sqcup V_2$ into two induced triangle-forests
     (Thomassen 1995, *J. Combin. Theory Ser. B* 65, Theorem 4.1; see also Knauer, Rambaud, and
     Ueckerdt, arXiv:2401.15394).
   - `SimpleGraph.IsWagnerPlanar.exists_partition_isTriangleForest_general`: arbitrary (possibly
     infinite) Wagner-planar vertex types via compactness.
   - `SimpleGraph.IsTopologicallyPlanar.exists_partition_isTriangleForest`: arbitrary
     topologically planar simple graphs in `ℂ`.
   - `SimpleGraph.IsWagnerPlanar.exists_partition_isTriangleForest_of_isMinor`: every minor of a
     Wagner-planar simple graph.

## Main declarations

* `SimpleGraph.IsTriangleForest`, `SimpleGraph.isTriangleForest_def`,
  `SimpleGraph.isTriangleForest_iff`
* `SimpleGraph.IsAcyclic.isTriangleForest`, `SimpleGraph.IsTriangleForest.mono`,
  `SimpleGraph.Copy.isTriangleForest`, `SimpleGraph.IsTriangleForest.induce`,
  `SimpleGraph.Iso.isTriangleForest_iff`
* `SimpleGraph.isTriangleForest_of_card_le_three`,
  `SimpleGraph.isTriangleForest_completeGraph_fin3`,
  `SimpleGraph.isTriangleForest_of_forall_finite_induce`,
  `SimpleGraph.exists_partition_isTriangleForest_of_forall_finite_induce`
* `SimpleGraph.IsBipartite.exists_partition_isTriangleForest`,
  `SimpleGraph.not_isTriangleForest_completeGraph_fin4`,
  `SimpleGraph.exists_partition_isTriangleForest_completeGraph_fin6`,
  `SimpleGraph.not_exists_partition_isTriangleForest_completeGraph_fin7`
* `SimpleGraph.IsWagnerPlanar.exists_partition_isTriangleForest`
* `SimpleGraph.IsWagnerPlanar.exists_partition_isTriangleForest_general`,
  `SimpleGraph.IsTopologicallyPlanar.exists_partition_isTriangleForest`,
  `SimpleGraph.IsWagnerPlanar.exists_partition_isTriangleForest_of_isMinor`

## References

* Marc Distel, Kevin Hendrey, Nikolai Karol, David R. Wood, Jung Hon Yip, *Treewidth 2 in the
  Planar Graph Product Structure Theorem*, arXiv:2411.00343 (2024) (source licensed under CC BY
  4.0).
* C. Thomassen, “Decomposing a planar graph into degenerate graphs,” *Journal of
  Combinatorial Theory, Series B* **65** (1995), no. 2, 305–314.
  [doi:10.1006/jctb.1995.1057](https://doi.org/10.1006/jctb.1995.1057).
* K. Knauer, C. Rambaud, and T. Ueckerdt, “Partitioning a Planar Graph into two
  Triangle-Forests,” arXiv:2401.15394 (2024).
* W. T. Tutte, “A theorem on planar graphs,” *Transactions of the American
  Mathematical Society* **82** (1956), no. 1, 99–116.
  [doi:10.1090/S0002-9947-1956-0081471-8](https://doi.org/10.1090/S0002-9947-1956-0081471-8).
* C. Thomassen, “A theorem on paths in planar graphs,” *Journal of Graph Theory*
  **7** (1983), no. 2, 169–176.
  [doi:10.1002/jgt.3190070205](https://doi.org/10.1002/jgt.3190070205).
* R. Thomas and X. Yu, “4-connected projective-planar graphs are Hamiltonian,”
  *Journal of Combinatorial Theory, Series B* **62** (1994), no. 1, 114–132.
  [doi:10.1006/jctb.1994.1058](https://doi.org/10.1006/jctb.1994.1058).
* K. Wagner, “Über eine Eigenschaft der ebenen Komplexe,” *Mathematische Annalen*
  **114** (1937), no. 1, 570–590. [doi:10.1007/BF01594196](https://doi.org/10.1007/BF01594196).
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

section PlanarTriangleForestPartition

/-- **Planar triangle-forest vertex-partition theorem**: the vertex set of every finite
Wagner-planar simple graph (excluding $K_5$ and $K_{3,3}$ as connected branch-set minors)
partitions into two disjoint subsets whose induced subgraphs are triangle-forests (every simple
cycle has length `3`, equivalently every biconnected block has order at most `3`).

Reference: C. Thomassen, *Decomposing a planar graph into degenerate graphs*, J. Combin. Theory Ser.
B **65** (1995), 305–314, Theorem 4.1, doi:10.1006/jctb.1995.1057, which proves the stronger
statement that every $2$-coloring of the outer triangle of a plane triangulation extends to a
$2$-coloring with no monochromatic cycle of length $> 3$. The proof inducts over separating
triangles and, for triangulations without separating triangles, takes the two color classes to be
the faces inside and outside a Tutte cycle of the cubic planar dual (Tutte 1956; Thomassen 1983;
Thomas–Yu 1994). Finite planar graphs reduce to triangulations via Wagner 1937. See also K. Knauer,
C. Rambaud, and T. Ueckerdt (2024), *Partitioning a planar graph into two triangle-forests*,
arXiv:2401.15394. -/
megatheorem IsWagnerPlanar.exists_partition_isTriangleForest {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsWagnerPlanar) :
    ∃ V₁ V₂ : Set V, Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Set.univ ∧
      (G.induce V₁).IsTriangleForest ∧ (G.induce V₂).IsTriangleForest

/-- Every Wagner-planar simple graph on an arbitrary (possibly infinite) vertex type `V` admits a
binary vertex partition into two induced triangle-forests, combining the finite planar
triangle-forest vertex-partition theorem with Rado-selection compactness. -/
@[megatheorem_corollary]
theorem IsWagnerPlanar.exists_partition_isTriangleForest_general {V : Type*} {G : SimpleGraph V}
    (hG : G.IsWagnerPlanar) :
    ∃ V₁ V₂ : Set V, Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Set.univ ∧
      (G.induce V₁).IsTriangleForest ∧ (G.induce V₂).IsTriangleForest :=
  exists_partition_isTriangleForest_of_forall_finite_induce fun S ↦
    (hG.of_isMinor (isMinor_induce G (S : Set V))).exists_partition_isTriangleForest

/-- Every topologically planar simple graph on an arbitrary (possibly infinite) vertex type `V`
admits a binary vertex partition into two induced triangle-forests. -/
@[megatheorem_corollary]
theorem IsTopologicallyPlanar.exists_partition_isTriangleForest {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) :
    ∃ V₁ V₂ : Set V, Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Set.univ ∧
      (G.induce V₁).IsTriangleForest ∧ (G.induce V₂).IsTriangleForest :=
  hG.isWagnerPlanar.exists_partition_isTriangleForest_general

/-- Every minor of a Wagner-planar simple graph on an arbitrary vertex type admits a binary vertex
partition into two induced triangle-forests. -/
@[megatheorem_corollary]
theorem IsWagnerPlanar.exists_partition_isTriangleForest_of_isMinor {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.IsWagnerPlanar) (hHG : IsMinor H G) :
    ∃ V₁ V₂ : Set W, Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Set.univ ∧
      (H.induce V₁).IsTriangleForest ∧ (H.induce V₂).IsTriangleForest :=
  (hG.of_isMinor hHG).exists_partition_isTriangleForest_general

end PlanarTriangleForestPartition

end SimpleGraph

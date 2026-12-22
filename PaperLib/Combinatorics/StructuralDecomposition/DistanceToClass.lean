module

public import PaperLib.NumberTheory.PseudoCographsPolar.PolarGraph
public import PaperLib.Combinatorics.ExtremalGraphTheory.HamiltonianExtremal

/-!
# Vertex Deletion Distance to Hereditary Graph Classes

This module develops vertex deletion distance (modulator size) to hereditary classes of simple
graphs, specializes it to the cluster vertex deletion number
`SimpleGraph.clusterVertexDeletionNumber`, characterizes connected and traceable cluster graphs as
complete graphs, and establishes exact distance witnesses on small paths and complete graphs.

## Main declarations

* `SimpleGraph.iso_iff_of_embedding_closed`, `SimpleGraph.isClusterGraph_of_embedding`,
  `SimpleGraph.isCograph_of_embedding`: hereditary closure of cluster graphs (`P₃`-free graphs)
  and cographs (`P₄`-free graphs), and isomorphism invariance of embedding-closed classes.
* `SimpleGraph.IsModulator`, `SimpleGraph.isModulator_def`, `SimpleGraph.isModulator_iff`,
  `SimpleGraph.isModulator_empty_iff`, `SimpleGraph.IsModulator.subset_superset`,
  `SimpleGraph.IsModulator.induce`, `SimpleGraph.IsModulator.comap`: modulators into a class `ℋ`.
* `SimpleGraph.distanceToClass`, `SimpleGraph.distanceToClass_def`,
  `SimpleGraph.IsModulator.distanceToClass_le`, `SimpleGraph.exists_finset_isModulator_card_eq`,
  `SimpleGraph.distanceToClass_le_card`, `SimpleGraph.distanceToClass_le_iff`,
  `SimpleGraph.distanceToClass_eq_zero_iff`, `SimpleGraph.Iso.distanceToClass_eq`,
  `SimpleGraph.distanceToClass_induce_le`: minimum finite modulator size `d_ℋ(G)`.
* `SimpleGraph.clusterVertexDeletionNumber`, `SimpleGraph.clusterVertexDeletionNumber_def`,
  `SimpleGraph.exists_finset_isModulator_isClusterGraph`,
  `SimpleGraph.IsClusterGraph.clusterVertexDeletionNumber_eq_zero`,
  `SimpleGraph.clusterVertexDeletionNumber_eq_zero_iff`,
  `SimpleGraph.clusterVertexDeletionNumber_induce_le`: cluster vertex deletion number `cvd(G)`.
* `SimpleGraph.HasHamiltonianPath.connected`, `SimpleGraph.IsClusterGraph.eq_top_of_connected`,
  `SimpleGraph.IsClusterGraph.eq_top_of_hasHamiltonianPath`,
  `SimpleGraph.IsClusterGraph.card_edgeFinset_of_hasHamiltonianPath`: rigidity of connected and
  traceable cluster graphs.
* `SimpleGraph.clusterVertexDeletionNumber_top`, `SimpleGraph.clusterVertexDeletionNumber_bot`,
  `SimpleGraph.clusterVertexDeletionNumber_pathGraph_three`,
  `SimpleGraph.distanceToClass_isCograph_pathGraph_four`,
  `SimpleGraph.pathGraph_three_hasHamiltonianPath`: exact distance and traceability witnesses.

## References

* Michal Dvořák, Dušan Knop, Michal Opler, Jan Pokorný, Ondřej Suchý, et al., *Density of
  Traceable Graphs*, arXiv:2506.22269 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

universe u

/-! ### 1. Hereditary Closure of Cluster Graphs and Cographs -/

section HereditaryClasses

/-- A class `ℋ` of simple graphs closed under induced subgraph embeddings is invariant under
graph isomorphisms within `Type u`. -/
theorem iso_iff_of_embedding_closed {ℋ : ∀ {V : Type u}, SimpleGraph V → Prop}
    (hℋ : ∀ {W₁ W₂ : Type u} {K₁ : SimpleGraph W₁} {K₂ : SimpleGraph W₂},
      ℋ K₁ → Nonempty (K₂ ↪g K₁) → ℋ K₂)
    {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : ℋ G ↔ ℋ H :=
  ⟨fun hG ↦ hℋ hG ⟨e.symm.toEmbedding⟩, fun hH ↦ hℋ hH ⟨e.toEmbedding⟩⟩

/-- The class of cluster graphs (`P₃`-free graphs) is closed under induced subgraph embeddings. -/
theorem isClusterGraph_of_embedding {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsClusterGraph) : Nonempty (H ↪g G) → H.IsClusterGraph :=
  fun ⟨f⟩ ↦ hG.comap f

/-- The class of cographs (`P₄`-free graphs) is closed under induced subgraph embeddings. -/
theorem isCograph_of_embedding {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsCograph) : Nonempty (H ↪g G) → H.IsCograph :=
  fun ⟨f⟩ ↦ f.isCograph hG

end HereditaryClasses

/-! ### 2. Vertex Deletion Modulators -/

section Modulators

private def isoInduceComplEmpty {V : Type u} (G : SimpleGraph V) :
    G.induce (∅ : Set V)ᶜ ≃g G where
  toFun x := x.val
  invFun x := ⟨x, Set.notMem_empty x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private def embInduceComplOfSubset {V : Type u} (G : SimpleGraph V) {S₁ S₂ : Set V}
    (hsub : S₁ ⊆ S₂) : G.induce S₂ᶜ ↪g G.induce S₁ᶜ where
  toFun x := ⟨x.val, fun h1 ↦ x.property (hsub h1)⟩
  inj' _ _ h := Subtype.ext (Subtype.mk.inj h)
  map_rel_iff' := Iff.rfl

private def embInduceComplPreimage {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : H ↪g G) (S : Set V) : H.induce (f ⁻¹' S)ᶜ ↪g G.induce Sᶜ where
  toFun x := ⟨f x.val, x.property⟩
  inj' _ _ h := Subtype.ext (f.injective (Subtype.mk.inj h))
  map_rel_iff' := f.map_rel_iff

/-- A vertex subset `S : Set V` is a *modulator* of `G` into a graph class `ℋ` if deleting `S`
yields an induced subgraph `G.induce Sᶜ` belonging to `ℋ`. -/
def IsModulator (ℋ : ∀ {W : Type u}, SimpleGraph W → Prop) {V : Type u}
    (G : SimpleGraph V) (S : Set V) : Prop :=
  ℋ (G.induce Sᶜ)

/-- Definitional expansion of `SimpleGraph.IsModulator`. -/
theorem isModulator_def (ℋ : ∀ {W : Type u}, SimpleGraph W → Prop) {V : Type u}
    (G : SimpleGraph V) (S : Set V) : G.IsModulator ℋ S = ℋ (G.induce Sᶜ) := by rfl

/-- Logical characterization of `SimpleGraph.IsModulator`. -/
@[simp, grind =]
theorem isModulator_iff {ℋ : ∀ {W : Type u}, SimpleGraph W → Prop} {V : Type u}
    {G : SimpleGraph V} {S : Set V} : G.IsModulator ℋ S ↔ ℋ (G.induce Sᶜ) := by rfl

/-- For an isomorphism-closed graph class `ℋ`, the empty set is a modulator of `G` into `ℋ` if
and only if `G` itself belongs to `ℋ`. -/
theorem isModulator_empty_iff {ℋ : ∀ {W : Type u}, SimpleGraph W → Prop}
    (hiso : ∀ {W₁ W₂ : Type u} {K₁ : SimpleGraph W₁} {K₂ : SimpleGraph W₂},
      (K₁ ≃g K₂) → ℋ K₁ → ℋ K₂)
    {V : Type u} (G : SimpleGraph V) :
    G.IsModulator ℋ ∅ ↔ ℋ G :=
  ⟨fun h ↦ hiso (isoInduceComplEmpty G) (isModulator_iff.mp h),
   fun h ↦ isModulator_iff.mpr (hiso (isoInduceComplEmpty G).symm h)⟩

/-- Deleting all vertices (`S = Set.univ`) is a modulator into `ℋ` iff the empty induced subgraph
belongs to `ℋ`. -/
theorem isModulator_univ_iff {ℋ : ∀ {W : Type u}, SimpleGraph W → Prop} {V : Type u}
    (G : SimpleGraph V) :
    G.IsModulator ℋ Set.univ ↔ ℋ (G.induce (∅ : Set V)) := by
  rw [isModulator_iff, Set.compl_univ]

/-- Any superset of a modulator into a hereditary graph class `ℋ` is again a modulator into `ℋ`. -/
theorem IsModulator.subset_superset {ℋ : ∀ {W : Type u}, SimpleGraph W → Prop}
    (hℋ : ∀ {W₁ W₂ : Type u} {K₁ : SimpleGraph W₁} {K₂ : SimpleGraph W₂},
      ℋ K₁ → Nonempty (K₂ ↪g K₁) → ℋ K₂)
    {V : Type u} {G : SimpleGraph V} {S₁ S₂ : Set V}
    (hS₁ : G.IsModulator ℋ S₁) (hsub : S₁ ⊆ S₂) :
    G.IsModulator ℋ S₂ :=
  isModulator_iff.mpr (hℋ (isModulator_iff.mp hS₁) ⟨embInduceComplOfSubset G hsub⟩)

/-- Pulling back a modulator along an induced embedding `f : H ↪g G` yields a modulator of `H`
for any hereditary class `ℋ`. -/
theorem IsModulator.comap {ℋ : ∀ {W : Type u}, SimpleGraph W → Prop}
    (hℋ : ∀ {W₁ W₂ : Type u} {K₁ : SimpleGraph W₁} {K₂ : SimpleGraph W₂},
      ℋ K₁ → Nonempty (K₂ ↪g K₁) → ℋ K₂)
    {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : H ↪g G) {S : Set V} (hS : G.IsModulator ℋ S) :
    H.IsModulator ℋ (f ⁻¹' S) :=
  isModulator_iff.mpr (hℋ (isModulator_iff.mp hS) ⟨embInduceComplPreimage f S⟩)

/-- Restricting a modulator `S` of `G` to a subset `A : Set V` gives a modulator of `G.induce A`
for any hereditary class `ℋ`. -/
theorem IsModulator.induce {ℋ : ∀ {W : Type u}, SimpleGraph W → Prop}
    (hℋ : ∀ {W₁ W₂ : Type u} {K₁ : SimpleGraph W₁} {K₂ : SimpleGraph W₂},
      ℋ K₁ → Nonempty (K₂ ↪g K₁) → ℋ K₂)
    {V : Type u} {G : SimpleGraph V} {S : Set V}
    (hS : G.IsModulator ℋ S) (A : Set V) :
    (G.induce A).IsModulator ℋ ((Subtype.val : A → V) ⁻¹' S) :=
  hS.comap hℋ (Embedding.induce A)

end Modulators

/-! ### 3. Vertex Deletion Distance to a Graph Class -/

section DistanceToClass

private def isoInduceComplFinsetMap {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Finset V) :
    G.induce (S : Set V)ᶜ ≃g H.induce ((S.map e.toEquiv.toEmbedding : Finset W) : Set W)ᶜ where
  toFun x := ⟨e x.val, fun hx ↦ by
    rw [Finset.mem_coe, Finset.mem_map] at hx
    rcases hx with ⟨v, hv, hve⟩
    exact x.property (Finset.mem_coe.mpr (e.injective hve ▸ hv))⟩
  invFun y := ⟨e.symm y.val, fun hy ↦ y.property (by
    rw [Finset.mem_coe, Finset.mem_map]
    exact ⟨e.symm y.val, Finset.mem_coe.mp hy, e.apply_symm_apply y.val⟩)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_rel_iff' := e.map_rel_iff

private def embInduceEmpty {V W : Type u} (G : SimpleGraph V) (H : SimpleGraph W) :
    G.induce (∅ : Set V) ↪g H where
  toFun x := False.elim x.property
  inj' x := False.elim x.property
  map_rel_iff' {x} := False.elim x.property

private def embInduceComplSubtype {V : Type u} (G : SimpleGraph V) (A : Set V)
    (S : Finset V) [DecidablePred (· ∈ A)] :
    (G.induce A).induce ((S.subtype (· ∈ A) : Finset A) : Set A)ᶜ ↪g G.induce (S : Set V)ᶜ where
  toFun x := ⟨x.val.val, fun hxS ↦ x.property (Finset.mem_coe.mpr (Finset.mem_subtype.mpr hxS))⟩
  inj' _ _ h := Subtype.ext (Subtype.ext (Subtype.mk.inj h))
  map_rel_iff' := Iff.rfl

/-- The *vertex deletion distance* `G.distanceToClass ℋ` of `G` to a graph class `ℋ` is the
minimum cardinality of a finite modulator `S : Finset V` into `ℋ` (defaulting to `0` by `sInf ∅`
when no finite modulator exists). -/
noncomputable def distanceToClass (ℋ : ∀ {W : Type u}, SimpleGraph W → Prop)
    {V : Type u} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ G.IsModulator ℋ (S : Set V)}

/-- Definitional expansion of `SimpleGraph.distanceToClass`. -/
theorem distanceToClass_def (ℋ : ∀ {W : Type u}, SimpleGraph W → Prop)
    {V : Type u} (G : SimpleGraph V) :
    G.distanceToClass ℋ =
      sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ G.IsModulator ℋ (S : Set V)} := by rfl

/-- Any finite modulator `S` of `G` into `ℋ` witnesses `G.distanceToClass ℋ ≤ S.card`. -/
theorem IsModulator.distanceToClass_le {ℋ : ∀ {W : Type u}, SimpleGraph W → Prop}
    {V : Type u} {G : SimpleGraph V} {S : Finset V} (hS : G.IsModulator ℋ (S : Set V)) :
    G.distanceToClass ℋ ≤ S.card := by
  rw [distanceToClass_def]
  exact Nat.sInf_le ⟨S, rfl, hS⟩

/-- Whenever at least one finite modulator exists, there exists a finite modulator of cardinality
exactly `G.distanceToClass ℋ`. -/
theorem IsModulator.exists_finset_card_eq_distanceToClass
    {ℋ : ∀ {W : Type u}, SimpleGraph W → Prop} {V : Type u} {G : SimpleGraph V}
    {S₀ : Finset V} (hS₀ : G.IsModulator ℋ (S₀ : Set V)) :
    ∃ S : Finset V, S.card = G.distanceToClass ℋ ∧ G.IsModulator ℋ (S : Set V) := by
  rw [distanceToClass_def]
  exact Nat.sInf_mem
    (s := {k : ℕ | ∃ S : Finset V, S.card = k ∧ G.IsModulator ℋ (S : Set V)})
    ⟨S₀.card, S₀, rfl, hS₀⟩

/-- On a finite vertex type, if the empty induced subgraph belongs to `ℋ`, then `G` admits a
finite modulator of cardinality `G.distanceToClass ℋ`. -/
theorem exists_finset_isModulator_card_eq {ℋ : ∀ {W : Type u}, SimpleGraph W → Prop}
    {V : Type u} [Finite V] (G : SimpleGraph V) (h0 : ℋ (G.induce (∅ : Set V))) :
    ∃ S : Finset V, S.card = G.distanceToClass ℋ ∧ G.IsModulator ℋ (S : Set V) := by
  have := Fintype.ofFinite V
  have huniv : G.IsModulator ℋ ((Finset.univ : Finset V) : Set V) := by
    rw [Finset.coe_univ, isModulator_univ_iff]; exact h0
  exact huniv.exists_finset_card_eq_distanceToClass

/-- On a finite graph, the vertex deletion distance to any class `ℋ` is at most
`Fintype.card V`. -/
theorem distanceToClass_le_card {ℋ : ∀ {W : Type u}, SimpleGraph W → Prop}
    {V : Type u} [Fintype V] (G : SimpleGraph V) :
    G.distanceToClass ℋ ≤ Fintype.card V := by
  rw [distanceToClass_def]
  let s : Set ℕ := {k : ℕ | ∃ S : Finset V, S.card = k ∧ G.IsModulator ℋ (S : Set V)}
  change sInf s ≤ Fintype.card V
  by_cases hne : s.Nonempty
  · obtain ⟨k, S, rfl, hS⟩ := hne
    exact (Nat.sInf_le (s := s) ⟨S, rfl, hS⟩).trans (Finset.card_le_univ S)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Nat.sInf_empty]
    exact Nat.zero_le _

/-- On a finite vertex type where `ℋ (G.induce ∅)` holds, `G.distanceToClass ℋ ≤ k` iff `G`
admits a modulator of cardinality at most `k`. -/
theorem distanceToClass_le_iff {ℋ : ∀ {W : Type u}, SimpleGraph W → Prop}
    {V : Type u} [Finite V] {G : SimpleGraph V} (h0 : ℋ (G.induce (∅ : Set V))) {k : ℕ} :
    G.distanceToClass ℋ ≤ k ↔ ∃ S : Finset V, S.card ≤ k ∧ G.IsModulator ℋ (S : Set V) := by
  constructor
  · intro hk
    obtain ⟨S, hScard, hS⟩ := exists_finset_isModulator_card_eq G h0
    exact ⟨S, hScard ▸ hk, hS⟩
  · rintro ⟨S, hSk, hS⟩
    exact hS.distanceToClass_le.trans hSk

/-- Any graph belonging to an isomorphism-closed class `ℋ` has vertex deletion distance `0` to
`ℋ`. -/
theorem distanceToClass_eq_zero_of_closed {ℋ : ∀ {W : Type u}, SimpleGraph W → Prop}
    (hiso : ∀ {W₁ W₂ : Type u} {K₁ : SimpleGraph W₁} {K₂ : SimpleGraph W₂},
      (K₁ ≃g K₂) → ℋ K₁ → ℋ K₂)
    {V : Type u} {G : SimpleGraph V} (hG : ℋ G) :
    G.distanceToClass ℋ = 0 := by
  have hempty : G.IsModulator ℋ ((∅ : Finset V) : Set V) := by
    rw [Finset.coe_empty, isModulator_empty_iff hiso]; exact hG
  exact Nat.eq_zero_of_le_zero (by simpa using hempty.distanceToClass_le)

/-- On a finite vertex type, for an isomorphism-closed class `ℋ` containing `G.induce ∅`, the
vertex deletion distance `G.distanceToClass ℋ` vanishes if and only if `ℋ G`. -/
theorem distanceToClass_eq_zero_iff {ℋ : ∀ {W : Type u}, SimpleGraph W → Prop}
    (hiso : ∀ {W₁ W₂ : Type u} {K₁ : SimpleGraph W₁} {K₂ : SimpleGraph W₂},
      (K₁ ≃g K₂) → ℋ K₁ → ℋ K₂)
    {V : Type u} [Finite V] {G : SimpleGraph V} (h0 : ℋ (G.induce (∅ : Set V))) :
    G.distanceToClass ℋ = 0 ↔ ℋ G := by
  refine ⟨fun hdist ↦ ?_, distanceToClass_eq_zero_of_closed hiso⟩
  obtain ⟨S, hScard, hS⟩ := exists_finset_isModulator_card_eq G h0
  rw [hdist, Finset.card_eq_zero] at hScard
  subst hScard
  rwa [Finset.coe_empty, isModulator_empty_iff hiso] at hS

/-- Graph isomorphisms preserve `SimpleGraph.distanceToClass` for any isomorphism-closed graph
class `ℋ`. -/
theorem Iso.distanceToClass_eq {ℋ : ∀ {W : Type u}, SimpleGraph W → Prop}
    (hiso : ∀ {W₁ W₂ : Type u} {K₁ : SimpleGraph W₁} {K₂ : SimpleGraph W₂},
      (K₁ ≃g K₂) → ℋ K₁ → ℋ K₂)
    {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.distanceToClass ℋ = H.distanceToClass ℋ := by
  simp only [distanceToClass_def]
  congr 1; ext k
  constructor
  · rintro ⟨S, rfl, hS⟩
    refine ⟨S.map e.toEquiv.toEmbedding, Finset.card_map _, ?_⟩
    rw [isModulator_iff] at hS ⊢
    exact hiso (isoInduceComplFinsetMap e S) hS
  · rintro ⟨T, rfl, hT⟩
    refine ⟨T.map e.symm.toEquiv.toEmbedding, Finset.card_map _, ?_⟩
    rw [isModulator_iff] at hT ⊢
    exact hiso (isoInduceComplFinsetMap e.symm T) hT

/-- On a finite graph, the vertex deletion distance to a hereditary class `ℋ` is monotone under
induced subgraphs: `(G.induce A).distanceToClass ℋ ≤ G.distanceToClass ℋ`. -/
theorem distanceToClass_induce_le {ℋ : ∀ {W : Type u}, SimpleGraph W → Prop}
    (hℋ : ∀ {W₁ W₂ : Type u} {K₁ : SimpleGraph W₁} {K₂ : SimpleGraph W₂},
      ℋ K₁ → Nonempty (K₂ ↪g K₁) → ℋ K₂)
    {V : Type u} [Finite V] (G : SimpleGraph V) (A : Set V) :
    (G.induce A).distanceToClass ℋ ≤ G.distanceToClass ℋ := by
  classical
  let sA : Set ℕ :=
    {k : ℕ | ∃ T : Finset A, T.card = k ∧ (G.induce A).IsModulator ℋ (T : Set A)}
  by_cases hne : sA.Nonempty
  · obtain ⟨_, T₀, rfl, hT₀⟩ := hne
    have h0 : ℋ (G.induce (∅ : Set V)) :=
      hℋ (isModulator_iff.mp hT₀) ⟨embInduceEmpty G ((G.induce A).induce (T₀ : Set A)ᶜ)⟩
    obtain ⟨S, hScard, hS⟩ := exists_finset_isModulator_card_eq G h0
    let T : Finset A := S.subtype (· ∈ A)
    have hT : (G.induce A).IsModulator ℋ (T : Set A) :=
      isModulator_iff.mpr (hℋ (isModulator_iff.mp hS) ⟨embInduceComplSubtype G A S⟩)
    have hcard : T.card ≤ S.card := by
      dsimp only [T]
      rw [Finset.card_subtype]
      exact Finset.card_filter_le S _
    exact hT.distanceToClass_le.trans (hcard.trans hScard.le)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [distanceToClass_def]
    change sInf sA ≤ G.distanceToClass ℋ
    rw [hne, Nat.sInf_empty]
    exact Nat.zero_le _

end DistanceToClass

/-! ### 4. Cluster Vertex Deletion Number -/

section ClusterVertexDeletion

/-- The *cluster vertex deletion number* `G.clusterVertexDeletionNumber` is the minimum number of
vertices whose deletion turns `G` into a cluster graph (`P₃`-free graph). -/
noncomputable def clusterVertexDeletionNumber {V : Type u} (G : SimpleGraph V) : ℕ :=
  G.distanceToClass IsClusterGraph

/-- Definitional expansion of `SimpleGraph.clusterVertexDeletionNumber`. -/
theorem clusterVertexDeletionNumber_def {V : Type u} (G : SimpleGraph V) :
    G.clusterVertexDeletionNumber = G.distanceToClass IsClusterGraph := by rfl

private lemma isClusterGraph_induce_empty {V : Type u} (G : SimpleGraph V) :
    (G.induce (∅ : Set V)).IsClusterGraph := by
  have : Subsingleton ↥(∅ : Set V) := ⟨fun x ↦ False.elim x.property⟩
  exact isClusterGraph_of_subsingleton _

/-- Every finite graph admits a cluster-graph modulator of cardinality
`G.clusterVertexDeletionNumber`. -/
theorem exists_finset_isModulator_isClusterGraph {V : Type u} [Finite V] (G : SimpleGraph V) :
    ∃ S : Finset V,
      S.card = G.clusterVertexDeletionNumber ∧ G.IsModulator IsClusterGraph (S : Set V) := by
  rw [clusterVertexDeletionNumber_def]
  exact exists_finset_isModulator_card_eq G (isClusterGraph_induce_empty G)

/-- Every cluster graph has cluster vertex deletion number `0`. -/
theorem IsClusterGraph.clusterVertexDeletionNumber_eq_zero {V : Type u} {G : SimpleGraph V}
    (hG : G.IsClusterGraph) :
    G.clusterVertexDeletionNumber = 0 := by
  rw [clusterVertexDeletionNumber_def]
  exact distanceToClass_eq_zero_of_closed (fun e h ↦ (Iso.isClusterGraph_iff e).mp h) hG

/-- A finite graph has cluster vertex deletion number `0` if and only if it is a cluster graph. -/
@[simp]
theorem clusterVertexDeletionNumber_eq_zero_iff {V : Type u} [Finite V] {G : SimpleGraph V} :
    G.clusterVertexDeletionNumber = 0 ↔ G.IsClusterGraph := by
  rw [clusterVertexDeletionNumber_def]
  exact distanceToClass_eq_zero_iff (fun e h ↦ (Iso.isClusterGraph_iff e).mp h)
    (isClusterGraph_induce_empty G)

/-- The cluster vertex deletion number of a finite graph is monotone under induced subgraphs. -/
theorem clusterVertexDeletionNumber_induce_le {V : Type u} [Finite V] (G : SimpleGraph V)
    (A : Set V) :
    (G.induce A).clusterVertexDeletionNumber ≤ G.clusterVertexDeletionNumber := by
  simp only [clusterVertexDeletionNumber_def]
  exact distanceToClass_induce_le (fun hG ⟨f⟩ ↦ hG.comap f) G A

/-- Graph isomorphisms preserve `SimpleGraph.clusterVertexDeletionNumber`. -/
theorem Iso.clusterVertexDeletionNumber_eq {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    G.clusterVertexDeletionNumber = H.clusterVertexDeletionNumber := by
  simp only [clusterVertexDeletionNumber_def]
  exact e.distanceToClass_eq (fun e' h ↦ (Iso.isClusterGraph_iff e').mp h)

/-- On a finite graph, the cluster vertex deletion number is at most `Fintype.card V`. -/
theorem clusterVertexDeletionNumber_le_card {V : Type u} [Fintype V] (G : SimpleGraph V) :
    G.clusterVertexDeletionNumber ≤ Fintype.card V := by
  rw [clusterVertexDeletionNumber_def]
  exact distanceToClass_le_card G

end ClusterVertexDeletion

/-! ### 5. Connected and Traceable Cluster Graphs -/

section ClusterTraceable

/-- Any graph admitting a Hamiltonian path is preconnected. -/
theorem HasHamiltonianPath.preconnected {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hham : G.HasHamiltonianPath) : G.Preconnected := by
  obtain ⟨_, _, p, hp⟩ := (hasHamiltonianPath_def G).mp hham
  exact fun x y ↦ p.reachable_of_mem_support (hp.mem_support x) (hp.mem_support y)

/-- Any graph admitting a Hamiltonian path is connected. -/
theorem HasHamiltonianPath.connected {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hham : G.HasHamiltonianPath) : G.Connected := by
  obtain ⟨u, _, _⟩ := (hasHamiltonianPath_def G).mp hham
  have : Nonempty V := ⟨u⟩
  exact ⟨hham.preconnected⟩

/-- In a cluster graph, any two distinct reachable vertices are adjacent. -/
theorem IsClusterGraph.adj_of_reachable {V : Type*} {G : SimpleGraph V}
    (hG : G.IsClusterGraph) {u v : V} (hr : G.Reachable u v) (hne : u ≠ v) :
    G.Adj u v := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact (hne rfl).elim
  | @cons u w v huw _ ih =>
    by_cases hwv : w = v
    · subst hwv; exact huw
    · exact hG huw (ih hwv) hne

/-- Every preconnected cluster graph is complete (`G = ⊤`). -/
theorem IsClusterGraph.eq_top_of_preconnected {V : Type*} {G : SimpleGraph V}
    (hconn : G.Preconnected) (hG : G.IsClusterGraph) : G = ⊤ := by
  ext u v
  simp only [top_adj]
  exact ⟨G.ne_of_adj, fun hne ↦ hG.adj_of_reachable (hconn u v) hne⟩

/-- Every connected cluster graph is complete (`G = ⊤`). -/
theorem IsClusterGraph.eq_top_of_connected {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (hG : G.IsClusterGraph) : G = ⊤ :=
  hG.eq_top_of_preconnected hconn.preconnected

/-- Every cluster graph admitting a Hamiltonian path is complete (`G = ⊤`). -/
theorem IsClusterGraph.eq_top_of_hasHamiltonianPath {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hham : G.HasHamiltonianPath) (hG : G.IsClusterGraph) : G = ⊤ :=
  hG.eq_top_of_connected hham.connected

/-- Every finite cluster graph admitting a Hamiltonian path has exactly `(Fintype.card V).choose 2`
edges. -/
theorem IsClusterGraph.card_edgeFinset_of_hasHamiltonianPath {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hham : G.HasHamiltonianPath)
    (hG : G.IsClusterGraph) :
    G.edgeFinset.card = (Fintype.card V).choose 2 := by
  have htop : G = ⊤ := hG.eq_top_of_hasHamiltonianPath hham
  have heq : G.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by ext e; simp [htop]
  rw [heq, card_edgeFinset_top_eq_card_choose_two]

end ClusterTraceable

/-! ### 6. Concrete Exact Distance Witnesses -/

section Witnesses

/-- Every complete graph `⊤ : SimpleGraph (Fin n)` has cluster vertex deletion number `0`. -/
@[simp]
theorem clusterVertexDeletionNumber_top (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).clusterVertexDeletionNumber = 0 :=
  isClusterGraph_top.clusterVertexDeletionNumber_eq_zero

/-- Every edgeless graph `⊥ : SimpleGraph (Fin n)` has cluster vertex deletion number `0`. -/
@[simp]
theorem clusterVertexDeletionNumber_bot (n : ℕ) :
    (⊥ : SimpleGraph (Fin n)).clusterVertexDeletionNumber = 0 :=
  isClusterGraph_bot.clusterVertexDeletionNumber_eq_zero

/-- The `3`-vertex path `pathGraph 3` has cluster vertex deletion number `1`: deleting its center
vertex `{1}` leaves a `2`-vertex cluster graph, while `pathGraph 3` itself is not a cluster
graph. -/
theorem clusterVertexDeletionNumber_pathGraph_three :
    (pathGraph 3).clusterVertexDeletionNumber = 1 := by
  have hmod : (pathGraph 3).IsModulator IsClusterGraph (({1} : Finset (Fin 3)) : Set (Fin 3)) := by
    classical
    refine isClusterGraph_of_card_le_two ?_ _
    rw [Fintype.card_compl_set, Fintype.card_fin]
    have h1 : Fintype.card ↥(({1} : Finset (Fin 3)) : Set (Fin 3)) = 1 := by simp
    omega
  have hle : (pathGraph 3).clusterVertexDeletionNumber ≤ 1 := by
    rw [clusterVertexDeletionNumber_def]
    simpa using hmod.distanceToClass_le
  have hne : (pathGraph 3).clusterVertexDeletionNumber ≠ 0 := by
    rw [ne_eq, clusterVertexDeletionNumber_eq_zero_iff]
    exact not_pathGraph_three_isClusterGraph
  omega

/-- The `4`-vertex path `pathGraph 4` has vertex deletion distance `1` to the class of cographs:
deleting an endpoint leaves a `3`-vertex induced subgraph (hence a cograph), while `pathGraph 4`
itself is not a cograph. -/
theorem distanceToClass_isCograph_pathGraph_four :
    (pathGraph 4).distanceToClass IsCograph = 1 := by
  have hmod : (pathGraph 4).IsModulator IsCograph (({0} : Finset (Fin 4)) : Set (Fin 4)) := by
    classical
    refine isCograph_of_ncard_le_three ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_compl_set, Fintype.card_fin]
    have h1 : Fintype.card ↥(({0} : Finset (Fin 4)) : Set (Fin 4)) = 1 := by simp
    omega
  have hle : (pathGraph 4).distanceToClass IsCograph ≤ 1 := by
    simpa using hmod.distanceToClass_le
  have h0 : IsCograph ((pathGraph 4).induce (∅ : Set (Fin 4))) := by
    have : Subsingleton ↥(∅ : Set (Fin 4)) := ⟨fun x ↦ False.elim x.property⟩
    exact isCograph_of_subsingleton
  have hne : (pathGraph 4).distanceToClass IsCograph ≠ 0 := by
    rw [ne_eq, distanceToClass_eq_zero_iff (fun e h ↦ (Iso.isCograph_iff e).mp h) h0]
    exact not_isCograph_pathGraph_four
  omega

/-- The `3`-vertex path `pathGraph 3` admits a Hamiltonian path `0 - 1 - 2` while failing to be a
cluster graph (`not_pathGraph_three_isClusterGraph`). -/
theorem pathGraph_three_hasHamiltonianPath : (pathGraph 3).HasHamiltonianPath := by
  let p : (pathGraph 3).Walk 0 2 :=
    Walk.cons (v := (1 : Fin 3)) (by decide) (Walk.cons (v := (2 : Fin 3)) (by decide) Walk.nil)
  exact (hasHamiltonianPath_def (pathGraph 3)).mpr ⟨0, 2, p, fun x ↦ by fin_cases x <;> decide⟩

end Witnesses

end SimpleGraph

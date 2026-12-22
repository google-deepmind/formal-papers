module

public import PaperLib.Combinatorics.SimpleGraph.DistinguishingColoring.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.UniversalVerts

import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import TauCeti.Combinatorics.SimpleGraph.Maps

/-!
# Vertex Similarity and Pseudosimilarity in Simple Graphs

This module develops foundational simple-graph theory for vertex-deleted induced subgraphs,
vertex similarity (`SimpleGraph.IsSimilar`), removal-similarity
(`SimpleGraph.IsRemovalSimilar`), pseudosimilarity (`SimpleGraph.IsPseudosimilar`), existence of
pseudosimilar mates (`SimpleGraph.HasPseudosimilarMate`), and graph asymmetry
(`PaperLib.SimpleGraph.IsAsymmetric`, reused from
`PaperLib.Combinatorics.SimpleGraph.DistinguishingColoring.Basic`),
following Harary and Palmer (1966) and Lauri and Scapellato (*Topics in Graph Automorphisms and
Reconstruction*, Cambridge University Press, 2nd ed., 2016). All results are proved under standard
Lean axioms.

## Main declarations

- **Induced-complement isomorphism API**: `SimpleGraph.Iso.induceComplOfBij`,
  `SimpleGraph.Iso.induceComplOfBij_apply`, `SimpleGraph.Iso.induceComplOfBij_symm_apply`,
  `SimpleGraph.Iso.induceComplInsert`, `SimpleGraph.Iso.induceComplInsert_apply`,
  `SimpleGraph.Iso.induceComplInsert_symm_apply`, `SimpleGraph.Iso.induceComplSingleton`,
  `SimpleGraph.Iso.induceComplSingleton_apply`, `SimpleGraph.Iso.induceComplSingleton_symm_apply`.
- **Vertex similarity & removal-similarity**: `SimpleGraph.IsSimilar`, `SimpleGraph.isSimilar_def`,
  `SimpleGraph.isSimilar_iff`, `SimpleGraph.IsSimilar.mk`, `SimpleGraph.isSimilar_refl`,
  `SimpleGraph.isSimilar_symm`, `SimpleGraph.isSimilar_trans`, `SimpleGraph.Iso.isSimilar_iff`,
  `SimpleGraph.isSimilar_compl_iff`, `SimpleGraph.IsSimilar.degree_eq`,
  `SimpleGraph.IsSimilar.isUniversal_iff`, `SimpleGraph.IsSimilar.isRemovalSimilar`,
  `SimpleGraph.IsRemovalSimilar`, `SimpleGraph.isRemovalSimilar_def`,
  `SimpleGraph.isRemovalSimilar_iff`, `SimpleGraph.IsRemovalSimilar.mk`,
  `SimpleGraph.isRemovalSimilar_refl`, `SimpleGraph.isRemovalSimilar_symm`,
  `SimpleGraph.isRemovalSimilar_trans`, `SimpleGraph.Iso.isRemovalSimilar_iff`,
  `SimpleGraph.isRemovalSimilar_compl_iff`, `SimpleGraph.IsRemovalSimilar.degree_eq`.
- **Pseudosimilarity, mates & asymmetry**: `SimpleGraph.IsPseudosimilar`,
  `SimpleGraph.isPseudosimilar_def`, `SimpleGraph.isPseudosimilar_iff`,
  `SimpleGraph.IsPseudosimilar.mk`, `SimpleGraph.IsPseudosimilar.isRemovalSimilar`,
  `SimpleGraph.IsPseudosimilar.not_isSimilar`, `SimpleGraph.IsPseudosimilar.symm`,
  `SimpleGraph.IsPseudosimilar.irrefl`, `SimpleGraph.IsPseudosimilar.ne`,
  `SimpleGraph.IsPseudosimilar.degree_eq`, `SimpleGraph.Iso.isPseudosimilar_iff`,
  `SimpleGraph.isPseudosimilar_compl_iff`, `SimpleGraph.HasPseudosimilarMate`,
  `SimpleGraph.hasPseudosimilarMate_def`, `SimpleGraph.hasPseudosimilarMate_iff`,
  `SimpleGraph.HasPseudosimilarMate.mk`, `SimpleGraph.Iso.hasPseudosimilarMate_iff`,
  `SimpleGraph.hasPseudosimilarMate_compl_iff`, `SimpleGraph.isAsymmetric_iff`,
  `SimpleGraph.isAsymmetric_compl_iff`, `PaperLib.SimpleGraph.IsAsymmetric.not_isSimilar`,
  `PaperLib.SimpleGraph.IsAsymmetric.isPseudosimilar`.
- **Complete & empty graph benchmarks**: `SimpleGraph.not_isPseudosimilar_top`,
  `SimpleGraph.not_isPseudosimilar_bot`, `SimpleGraph.not_hasPseudosimilarMate_top`,
  `SimpleGraph.not_hasPseudosimilarMate_bot`.

## References

* Sergey Ivanov, *Graphs with Long Pseudosimilarity Chains under Consecutive Vertex Deletions*,
  arXiv:2609.00394 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Induced-Complement Isomorphisms -/

section InducedComplement

/-- A graph isomorphism `φ : G ≃g H` mapping `S₁` bijectively onto `S₂` restricts to an
isomorphism `G.induce S₁ᶜ ≃g H.induce S₂ᶜ` between the complement-induced subgraphs. -/
def Iso.induceComplOfBij {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {S₁ : Set V} {S₂ : Set W} (hbij : ∀ v, v ∈ S₁ ↔ φ v ∈ S₂) :
    G.induce S₁ᶜ ≃g H.induce S₂ᶜ :=
  φ.induce
    ⟨fun v hv hmem ↦ hv ((hbij v).mpr hmem), φ.injective.injOn, fun w hw ↦
      ⟨φ.symm w, fun hmem ↦ hw (by simpa using (hbij (φ.symm w)).mp hmem),
        φ.apply_symm_apply w⟩⟩

/-- Forward evaluation of `SimpleGraph.Iso.induceComplOfBij` on underlying vertices. -/
@[simp]
theorem Iso.induceComplOfBij_apply {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {S₁ : Set V} {S₂ : Set W} (hbij : ∀ v, v ∈ S₁ ↔ φ v ∈ S₂)
    (v : (S₁ᶜ : Set V)) :
    (φ.induceComplOfBij hbij v : W) = φ v := by rfl

/-- Inverse evaluation of `SimpleGraph.Iso.induceComplOfBij` on underlying vertices. -/
@[simp]
theorem Iso.induceComplOfBij_symm_apply {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {S₁ : Set V} {S₂ : Set W} (hbij : ∀ v, v ∈ S₁ ↔ φ v ∈ S₂)
    (w : (S₂ᶜ : Set W)) :
    ((φ.induceComplOfBij hbij).symm w : V) = φ.symm w := by rfl

/-- Deleting a single vertex `⟨x, hx⟩` from `H.induce Sᶜ` is canonically isomorphic to
`H.induce (insert x S)ᶜ`. -/
def Iso.induceComplInsert {V : Type*} (H : SimpleGraph V) (S : Set V) (x : V) (hx : x ∉ S) :
    (H.induce Sᶜ).induce ({⟨x, hx⟩}ᶜ : Set (Sᶜ : Set V)) ≃g H.induce (insert x S)ᶜ where
  toFun v := ⟨v.val.val, fun h ↦ by
    rcases Set.mem_insert_iff.mp h with hvx | hv
    · exact v.property (Subtype.ext hvx)
    · exact v.val.property hv⟩
  invFun v := ⟨⟨v.val, fun hv ↦ v.property (Set.mem_insert_of_mem x hv)⟩, fun h ↦
    v.property (congrArg Subtype.val h ▸ Set.mem_insert x S)⟩
  left_inv v := by ext; rfl
  right_inv v := by ext; rfl
  map_rel_iff' := Iff.rfl

/-- Forward evaluation of `SimpleGraph.Iso.induceComplInsert` on underlying vertices. -/
@[simp]
theorem Iso.induceComplInsert_apply {V : Type*} (H : SimpleGraph V) (S : Set V) (x : V)
    (hx : x ∉ S) (v : ({⟨x, hx⟩}ᶜ : Set (Sᶜ : Set V))) :
    (Iso.induceComplInsert H S x hx v : V) = v.val.val := by rfl

/-- Inverse evaluation of `SimpleGraph.Iso.induceComplInsert` on underlying vertices. -/
@[simp]
theorem Iso.induceComplInsert_symm_apply {V : Type*} (H : SimpleGraph V) (S : Set V) (x : V)
    (hx : x ∉ S) (v : ((insert x S)ᶜ : Set V)) :
    ((Iso.induceComplInsert H S x hx).symm v : V) = v.val := by rfl

/-- Deleting `⟨x, Set.notMem_empty x⟩` from `H.induce (∅ : Set V)ᶜ` is canonically isomorphic to
`H.induce ({x}ᶜ : Set V)`. -/
def Iso.induceComplSingleton {V : Type*} (H : SimpleGraph V) (x : V) :
    (H.induce (∅ : Set V)ᶜ).induce ({⟨x, Set.notMem_empty x⟩}ᶜ) ≃g H.induce ({x}ᶜ : Set V) where
  toFun v := ⟨v.val.val, fun h ↦ v.property (Subtype.ext h)⟩
  invFun v := ⟨⟨v.val, Set.notMem_empty v.val⟩, fun h ↦ v.property (congrArg Subtype.val h)⟩
  left_inv v := by ext; rfl
  right_inv v := by ext; rfl
  map_rel_iff' := Iff.rfl

/-- Forward evaluation of `SimpleGraph.Iso.induceComplSingleton` on underlying vertices. -/
@[simp]
theorem Iso.induceComplSingleton_apply {V : Type*} (H : SimpleGraph V) (x : V)
    (v : ({⟨x, Set.notMem_empty x⟩}ᶜ : Set ((∅ : Set V)ᶜ : Set V))) :
    (Iso.induceComplSingleton H x v : V) = v.val.val := by rfl

/-- Inverse evaluation of `SimpleGraph.Iso.induceComplSingleton` on underlying vertices. -/
@[simp]
theorem Iso.induceComplSingleton_symm_apply {V : Type*} (H : SimpleGraph V) (x : V)
    (v : ({x}ᶜ : Set V)) :
    ((Iso.induceComplSingleton H x).symm v : V) = v.val := by rfl

end InducedComplement

section SimilarityAndPseudosimilarity

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-! ### 2. Vertex Similarity -/

/-- Two vertices `u` and `v` in a simple graph `G` are *similar* if some automorphism of `G` maps
`u` to `v`. -/
def IsSimilar (G : SimpleGraph V) (u v : V) : Prop :=
  ∃ φ : G ≃g G, φ u = v

/-- Definitional unfolding of `SimpleGraph.IsSimilar`. -/
lemma isSimilar_def (G : SimpleGraph V) (u v : V) :
    G.IsSimilar u v = (∃ φ : G ≃g G, φ u = v) := by rfl

/-- Characterization of `SimpleGraph.IsSimilar` in terms of graph automorphisms. -/
@[grind =]
theorem isSimilar_iff {G : SimpleGraph V} {u v : V} :
    G.IsSimilar u v ↔ ∃ φ : G ≃g G, φ u = v := by
  rw [isSimilar_def]

/-- Constructor for `SimpleGraph.IsSimilar` from an automorphism mapping `u` to `v`. -/
theorem IsSimilar.mk {G : SimpleGraph V} {u v : V} (φ : G ≃g G) (hφ : φ u = v) :
    G.IsSimilar u v :=
  ⟨φ, hφ⟩

/-- Vertex similarity is reflexive. -/
@[refl]
theorem isSimilar_refl (G : SimpleGraph V) (u : V) : G.IsSimilar u u :=
  ⟨Iso.refl, rfl⟩

/-- Vertex similarity is symmetric. -/
@[symm]
theorem isSimilar_symm {G : SimpleGraph V} {u v : V} (h : G.IsSimilar u v) :
    G.IsSimilar v u := by
  obtain ⟨φ, rfl⟩ := h
  exact ⟨φ.symm, φ.symm_apply_apply u⟩

/-- Vertex similarity is transitive. -/
@[trans]
theorem isSimilar_trans {G : SimpleGraph V} {u v w : V}
    (huv : G.IsSimilar u v) (hvw : G.IsSimilar v w) : G.IsSimilar u w := by
  obtain ⟨φ, rfl⟩ := huv
  obtain ⟨ψ, rfl⟩ := hvw
  exact ⟨φ.trans ψ, rfl⟩

/-- Graph isomorphisms preserve and reflect vertex similarity. -/
theorem Iso.isSimilar_iff (e : G ≃g H) (u v : V) :
    G.IsSimilar u v ↔ H.IsSimilar (e u) (e v) := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ ⟨(e.symm.trans φ).trans e, ?_⟩,
    fun ⟨ψ, hψ⟩ ↦ ⟨(e.trans ψ).trans e.symm, ?_⟩⟩
  · simp [hφ]
  · simp [hψ]

/-- Vertex similarity is invariant under taking the graph complement. -/
@[simp]
theorem isSimilar_compl_iff (G : SimpleGraph V) (u v : V) :
    Gᶜ.IsSimilar u v ↔ G.IsSimilar u v := by
  have h (G : SimpleGraph V) : G.IsSimilar u v → Gᶜ.IsSimilar u v :=
    fun ⟨φ, hφ⟩ ↦ ⟨φ.compl, (φ.compl_apply u).trans hφ⟩
  exact ⟨fun h' ↦ compl_compl G ▸ h Gᶜ h', h G⟩

/-- Similar vertices have equal degrees. -/
theorem IsSimilar.degree_eq {G : SimpleGraph V} {u v : V}
    [Fintype (G.neighborSet u)] [Fintype (G.neighborSet v)]
    (h : G.IsSimilar u v) : G.degree u = G.degree v := by
  obtain ⟨φ, rfl⟩ := h
  exact (φ.degree_eq u).symm

/-- Similar vertices are simultaneously universal or non-universal. -/
theorem IsSimilar.isUniversal_iff {G : SimpleGraph V} {u v : V} (h : G.IsSimilar u v) :
    G.IsUniversal u ↔ G.IsUniversal v := by
  obtain ⟨φ, rfl⟩ := h
  refine ⟨fun hu w hne ↦ ?_, fun hv w hne ↦ ?_⟩
  · have hne' : u ≠ φ.symm w := fun h ↦ hne (by simp [h])
    simpa [φ.apply_symm_apply] using φ.map_adj_iff.mpr (hu hne')
  · exact φ.map_adj_iff.mp (hv (φ.injective.ne hne))

/-! ### 3. Removal-Similarity -/

/-- Two vertices `u` and `v` in a simple graph `G` are *removal-similar* if the vertex-deleted
induced subgraphs `G.induce ({u}ᶜ)` and `G.induce ({v}ᶜ)` are isomorphic. -/
def IsRemovalSimilar (G : SimpleGraph V) (u v : V) : Prop :=
  Nonempty (G.induce ({u}ᶜ : Set V) ≃g G.induce ({v}ᶜ : Set V))

/-- Definitional unfolding of `SimpleGraph.IsRemovalSimilar`. -/
lemma isRemovalSimilar_def (G : SimpleGraph V) (u v : V) :
    G.IsRemovalSimilar u v = Nonempty (G.induce ({u}ᶜ : Set V) ≃g G.induce ({v}ᶜ : Set V)) := by
  rfl

/-- Characterization of `SimpleGraph.IsRemovalSimilar` in terms of induced subgraphs. -/
@[grind =]
theorem isRemovalSimilar_iff {G : SimpleGraph V} {u v : V} :
    G.IsRemovalSimilar u v ↔ Nonempty (G.induce ({u}ᶜ : Set V) ≃g G.induce ({v}ᶜ : Set V)) := by
  rw [isRemovalSimilar_def]

/-- Constructor for `SimpleGraph.IsRemovalSimilar` from an isomorphism of vertex-deleted
subgraphs. -/
theorem IsRemovalSimilar.mk {G : SimpleGraph V} {u v : V}
    (e : G.induce ({u}ᶜ : Set V) ≃g G.induce ({v}ᶜ : Set V)) :
    G.IsRemovalSimilar u v :=
  ⟨e⟩

/-- Removal-similarity is reflexive. -/
@[refl]
theorem isRemovalSimilar_refl (G : SimpleGraph V) (u : V) : G.IsRemovalSimilar u u :=
  ⟨Iso.refl⟩

/-- Removal-similarity is symmetric. -/
@[symm]
theorem isRemovalSimilar_symm {G : SimpleGraph V} {u v : V} (h : G.IsRemovalSimilar u v) :
    G.IsRemovalSimilar v u := by
  obtain ⟨e⟩ := h
  exact ⟨e.symm⟩

/-- Removal-similarity is transitive. -/
@[trans]
theorem isRemovalSimilar_trans {G : SimpleGraph V} {u v w : V}
    (huv : G.IsRemovalSimilar u v) (hvw : G.IsRemovalSimilar v w) :
    G.IsRemovalSimilar u w := by
  obtain ⟨e₁⟩ := huv
  obtain ⟨e₂⟩ := hvw
  exact ⟨e₁.trans e₂⟩

/-- Similar vertices are removal-similar: an automorphism mapping `u` to `v` restricts to an
isomorphism between `G.induce ({u}ᶜ)` and `G.induce ({v}ᶜ)`. -/
theorem IsSimilar.isRemovalSimilar {G : SimpleGraph V} {u v : V} (h : G.IsSimilar u v) :
    G.IsRemovalSimilar u v := by
  obtain ⟨φ, rfl⟩ := h
  exact ⟨φ.induceComplOfBij (S₁ := {u}) (S₂ := {φ u}) fun _ ↦ φ.injective.eq_iff.symm⟩

/-- Graph isomorphisms preserve and reflect removal-similarity. -/
theorem Iso.isRemovalSimilar_iff (e : G ≃g H) (u v : V) :
    G.IsRemovalSimilar u v ↔ H.IsRemovalSimilar (e u) (e v) := by
  let eu : G.induce ({u}ᶜ : Set V) ≃g H.induce ({e u}ᶜ : Set W) :=
    e.induceComplOfBij (S₁ := {u}) (S₂ := {e u}) fun _ ↦ e.injective.eq_iff.symm
  let ev : G.induce ({v}ᶜ : Set V) ≃g H.induce ({e v}ᶜ : Set W) :=
    e.induceComplOfBij (S₁ := {v}) (S₂ := {e v}) fun _ ↦ e.injective.eq_iff.symm
  exact ⟨fun ⟨φ⟩ ↦ ⟨(eu.symm.trans φ).trans ev⟩, fun ⟨ψ⟩ ↦ ⟨(eu.trans ψ).trans ev.symm⟩⟩

/-- Removal-similarity is invariant under taking the graph complement. -/
@[simp]
theorem isRemovalSimilar_compl_iff (G : SimpleGraph V) (u v : V) :
    Gᶜ.IsRemovalSimilar u v ↔ G.IsRemovalSimilar u v := by
  have h (G : SimpleGraph V) : G.IsRemovalSimilar u v → Gᶜ.IsRemovalSimilar u v := by
    rw [isRemovalSimilar_iff, isRemovalSimilar_iff, induce_compl, induce_compl]
    exact fun ⟨φ⟩ ↦ ⟨φ.compl⟩
  exact ⟨fun h' ↦ compl_compl G ▸ h Gᶜ h', h G⟩

/-- In a finite graph, removal-similar vertices have equal degrees. -/
theorem IsRemovalSimilar.degree_eq [Fintype V] [DecidableRel G.Adj] {u v : V}
    (h : G.IsRemovalSimilar u v) : G.degree u = G.degree v := by
  classical
  obtain ⟨e⟩ := h
  have hu_le : G.degree u ≤ G.edgeFinset.card := G.degree_le_card_edgeFinset u
  have hv_le : G.degree v ≤ G.edgeFinset.card := G.degree_le_card_edgeFinset v
  have hedge : (G.induce ({u}ᶜ : Set V)).edgeFinset.card =
      (G.induce ({v}ᶜ : Set V)).edgeFinset.card := e.card_edgeFinset_eq
  rw [card_edgeFinset_induce_compl_singleton, card_edgeFinset_deleteIncidenceSet,
    card_edgeFinset_induce_compl_singleton, card_edgeFinset_deleteIncidenceSet] at hedge
  omega

/-! ### 4. Pseudosimilarity, Mates, and Asymmetry -/

/-- Two vertices `u` and `v` in a simple graph `G` are *pseudosimilar* if they are removal-similar
(`G.IsRemovalSimilar u v`) but not similar (`¬ G.IsSimilar u v`). -/
def IsPseudosimilar (G : SimpleGraph V) (u v : V) : Prop :=
  G.IsRemovalSimilar u v ∧ ¬ G.IsSimilar u v

/-- Definitional unfolding of `SimpleGraph.IsPseudosimilar`. -/
lemma isPseudosimilar_def (G : SimpleGraph V) (u v : V) :
    G.IsPseudosimilar u v = (G.IsRemovalSimilar u v ∧ ¬ G.IsSimilar u v) := by rfl

/-- Characterization of `SimpleGraph.IsPseudosimilar`. -/
@[grind =]
theorem isPseudosimilar_iff {G : SimpleGraph V} {u v : V} :
    G.IsPseudosimilar u v ↔ G.IsRemovalSimilar u v ∧ ¬ G.IsSimilar u v := by
  rw [isPseudosimilar_def]

/-- Constructor for `SimpleGraph.IsPseudosimilar`. -/
theorem IsPseudosimilar.mk {G : SimpleGraph V} {u v : V}
    (hrem : G.IsRemovalSimilar u v) (hnsim : ¬ G.IsSimilar u v) :
    G.IsPseudosimilar u v :=
  ⟨hrem, hnsim⟩

/-- Pseudosimilar vertices are removal-similar. -/
theorem IsPseudosimilar.isRemovalSimilar {G : SimpleGraph V} {u v : V}
    (h : G.IsPseudosimilar u v) : G.IsRemovalSimilar u v :=
  h.1

/-- Pseudosimilar vertices are not similar. -/
theorem IsPseudosimilar.not_isSimilar {G : SimpleGraph V} {u v : V}
    (h : G.IsPseudosimilar u v) : ¬ G.IsSimilar u v :=
  h.2

/-- Pseudosimilarity is symmetric. -/
@[symm]
theorem IsPseudosimilar.symm {G : SimpleGraph V} {u v : V} (h : G.IsPseudosimilar u v) :
    G.IsPseudosimilar v u :=
  ⟨isRemovalSimilar_symm h.1, fun hsim ↦ h.2 (isSimilar_symm hsim)⟩

/-- Pseudosimilarity is irreflexive: no vertex is pseudosimilar to itself. -/
@[simp]
theorem IsPseudosimilar.irrefl {G : SimpleGraph V} {u : V} : ¬ G.IsPseudosimilar u u :=
  fun h ↦ h.2 (isSimilar_refl G u)

/-- Pseudosimilar vertices are distinct. -/
theorem IsPseudosimilar.ne {G : SimpleGraph V} {u v : V} (h : G.IsPseudosimilar u v) : u ≠ v := by
  rintro rfl
  exact h.irrefl

/-- In a finite graph, pseudosimilar vertices have equal degrees. -/
theorem IsPseudosimilar.degree_eq [Fintype V] [DecidableRel G.Adj] {u v : V}
    (h : G.IsPseudosimilar u v) : G.degree u = G.degree v :=
  h.1.degree_eq

/-- Graph isomorphisms preserve and reflect pseudosimilarity. -/
theorem Iso.isPseudosimilar_iff (e : G ≃g H) (u v : V) :
    G.IsPseudosimilar u v ↔ H.IsPseudosimilar (e u) (e v) := by
  rw [SimpleGraph.isPseudosimilar_iff, SimpleGraph.isPseudosimilar_iff,
    e.isRemovalSimilar_iff, e.isSimilar_iff]

/-- Pseudosimilarity is invariant under taking the graph complement. -/
@[simp]
theorem isPseudosimilar_compl_iff (G : SimpleGraph V) (u v : V) :
    Gᶜ.IsPseudosimilar u v ↔ G.IsPseudosimilar u v := by
  simp only [isPseudosimilar_iff, isRemovalSimilar_compl_iff, isSimilar_compl_iff]

/-- A vertex `v` in a simple graph `G` *has a pseudosimilar mate* if there exists a vertex `u`
pseudosimilar to `v`. -/
def HasPseudosimilarMate (G : SimpleGraph V) (v : V) : Prop :=
  ∃ u : V, G.IsPseudosimilar u v

/-- Definitional unfolding of `SimpleGraph.HasPseudosimilarMate`. -/
lemma hasPseudosimilarMate_def (G : SimpleGraph V) (v : V) :
    G.HasPseudosimilarMate v = (∃ u : V, G.IsPseudosimilar u v) := by rfl

/-- Characterization of `SimpleGraph.HasPseudosimilarMate`. -/
@[grind =]
theorem hasPseudosimilarMate_iff {G : SimpleGraph V} {v : V} :
    G.HasPseudosimilarMate v ↔ ∃ u : V, G.IsPseudosimilar u v := by
  rw [hasPseudosimilarMate_def]

/-- Constructor for `SimpleGraph.HasPseudosimilarMate` from a pseudosimilar mate `u`. -/
theorem HasPseudosimilarMate.mk {G : SimpleGraph V} {u v : V} (h : G.IsPseudosimilar u v) :
    G.HasPseudosimilarMate v :=
  ⟨u, h⟩

/-- Graph isomorphisms preserve and reflect having a pseudosimilar mate. -/
theorem Iso.hasPseudosimilarMate_iff (e : G ≃g H) (v : V) :
    G.HasPseudosimilarMate v ↔ H.HasPseudosimilarMate (e v) := by
  rw [SimpleGraph.hasPseudosimilarMate_iff, SimpleGraph.hasPseudosimilarMate_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨e u, (e.isPseudosimilar_iff u v).mp hu⟩, fun ⟨w, hw⟩ ↦ ?_⟩
  refine ⟨e.symm w, (e.isPseudosimilar_iff (e.symm w) v).mpr ?_⟩
  simpa using hw

/-- Having a pseudosimilar mate is invariant under taking the graph complement. -/
@[simp]
theorem hasPseudosimilarMate_compl_iff (G : SimpleGraph V) (v : V) :
    Gᶜ.HasPseudosimilarMate v ↔ G.HasPseudosimilarMate v := by
  simp only [hasPseudosimilarMate_iff, isPseudosimilar_compl_iff]

/-- Characterization of `PaperLib.SimpleGraph.IsAsymmetric` as `Subsingleton (G ≃g G)`. -/
@[grind =]
theorem isAsymmetric_iff {G : SimpleGraph V} :
    PaperLib.SimpleGraph.IsAsymmetric G ↔ Subsingleton (G ≃g G) := by
  rw [PaperLib.SimpleGraph.isAsymmetric_def]

/-- Graph asymmetry is invariant under taking the graph complement. -/
@[simp]
theorem isAsymmetric_compl_iff (G : SimpleGraph V) :
    PaperLib.SimpleGraph.IsAsymmetric Gᶜ ↔ PaperLib.SimpleGraph.IsAsymmetric G := by
  have h (G : SimpleGraph V) :
      PaperLib.SimpleGraph.IsAsymmetric Gᶜ → PaperLib.SimpleGraph.IsAsymmetric G := by
    rw [isAsymmetric_iff, isAsymmetric_iff]
    intro hG
    refine ⟨fun φ ψ ↦ RelIso.ext fun v ↦ ?_⟩
    have h' := congrArg (fun f : Gᶜ ≃g Gᶜ ↦ f v) (hG.elim φ.compl ψ.compl)
    rwa [Iso.compl_apply, Iso.compl_apply] at h'
  exact ⟨h G, fun h' ↦ h Gᶜ (by rwa [compl_compl])⟩

end SimilarityAndPseudosimilarity

end SimpleGraph

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-- In an asymmetric graph, distinct vertices are never similar. -/
theorem IsAsymmetric.not_isSimilar {V : Type*} {G : SimpleGraph V}
    (h : IsAsymmetric G) {u v : V} (huv : u ≠ v) : ¬ G.IsSimilar u v := by
  rw [_root_.SimpleGraph.isAsymmetric_iff] at h
  rintro ⟨φ, rfl⟩
  have hφ : φ = Iso.refl := @Subsingleton.elim _ h φ Iso.refl
  exact huv (congrArg (fun f : G ≃g G ↦ f u) hφ).symm

/-- In an asymmetric graph, distinct removal-similar vertices are pseudosimilar. -/
theorem IsAsymmetric.isPseudosimilar {V : Type*} {G : SimpleGraph V}
    (h : IsAsymmetric G) {u v : V}
    (huv : u ≠ v) (hrem : G.IsRemovalSimilar u v) : G.IsPseudosimilar u v :=
  ⟨hrem, h.not_isSimilar huv⟩

end PaperLib.SimpleGraph

namespace SimpleGraph

section SimilarityAndPseudosimilarity

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-! ### 5. Complete and Empty Graphs -/

/-- No two vertices of the complete graph are pseudosimilar. -/
@[simp]
theorem not_isPseudosimilar_top (u v : V) : ¬ (⊤ : SimpleGraph V).IsPseudosimilar u v := by
  classical
  intro h
  exact h.not_isSimilar ⟨Iso.completeGraph (Equiv.swap u v), Equiv.swap_apply_left u v⟩

/-- No two vertices of the empty graph are pseudosimilar. -/
@[simp]
theorem not_isPseudosimilar_bot (u v : V) : ¬ (⊥ : SimpleGraph V).IsPseudosimilar u v := by
  rw [← isPseudosimilar_compl_iff, compl_bot]
  exact not_isPseudosimilar_top u v

/-- No vertex of the complete graph has a pseudosimilar mate. -/
@[simp]
theorem not_hasPseudosimilarMate_top (v : V) : ¬ (⊤ : SimpleGraph V).HasPseudosimilarMate v := by
  rintro ⟨u, h⟩
  exact not_isPseudosimilar_top u v h

/-- No vertex of the empty graph has a pseudosimilar mate. -/
@[simp]
theorem not_hasPseudosimilarMate_bot (v : V) : ¬ (⊥ : SimpleGraph V).HasPseudosimilarMate v := by
  rintro ⟨u, h⟩
  exact not_isPseudosimilar_bot u v h

end SimilarityAndPseudosimilarity

end SimpleGraph

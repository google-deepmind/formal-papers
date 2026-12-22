module

public import PaperLib.Combinatorics.Digraph.Acyclic

/-!
# Causal Directed Acyclic Graphs, Moralization, and $d$-Separation

This module develops ancestral hulls (`Digraph.ancestorSet`, `Digraph.descendantSet`,
`Digraph.IsAncestralSet`), surgical graph mutilations (`Digraph.deleteInEdges`,
`Digraph.deleteOutEdges`), moral graphs (`Digraph.moralGraph`), ancestral moral separation
(`Digraph.IsMoralSeparated`), polarised signed walks (`Digraph.SignedWalk`), Pearl's $d$-separation
(`Digraph.IsDSeparated`), the Lauritzen–Dawid–Larsen–Leimer equivalence theorem
(`Digraph.isDSeparated_iff_isMoralSeparated`), the semi-graphoid axioms, Berkson's collider
phenomenon (`Digraph.colliderDigraphFinThree`), directed local Markov separation
(`Digraph.IsAcyclic.isDSeparated_singleton_nonDescendant`), and Pearl's graphical back-door
criterion (`Digraph.IsBackDoorSet`) on arbitrary universe-polymorphic vertex types `V: Type*`.
Overlapping query sets require neither finiteness nor disjointness
, satisfying `D.IsDSeparated X X Z ↔ X ⊆ Z`
(`Digraph.isDSeparated_self_iff_subset`).

## Main declarations

- `Digraph.ancestorSet`, `Digraph.descendantSet`, `Digraph.IsAncestralSet`,
  `Digraph.deleteInEdges`, `Digraph.deleteOutEdges`
- `Digraph.moralGraph`, `Digraph.IsMoralSeparated`, `Digraph.SignedWalk`,
  `Digraph.SignedWalk.IsActive`, `Digraph.SignedWalk.HasFwdStepFrom`,
  `Digraph.SignedWalk.exists_fin_two_hasFwdStepFrom_and_not_hasFwdStepFrom`,
  `Digraph.exists_fin_three_isActive_and_not_isActive`, `Digraph.IsDSeparated`
- `Digraph.isDSeparated_iff_isMoralSeparated`, `Digraph.isDSeparated_self_iff_subset`
- `Digraph.isDSeparated_comm`, `Digraph.IsDSeparated.mono`, `Digraph.IsDSeparated.weak_union`,
  `Digraph.IsDSeparated.contraction`, `Digraph.colliderDigraphFinThree`
- `Digraph.IsAcyclic.isDSeparated_singleton_nonDescendant`,
  `Digraph.isDSeparated_deleteInEdges_empty`, `Digraph.IsBackDoorSet`,
  `Digraph.IsBackDoorSet.isDSeparated_deleteInEdges_empty`,
  `Digraph.IsBackDoorSet.hasFwdStepFrom_of_isActive`,
  `Digraph.IsBackDoorSet.exists_outEdge_of_isActive`

## References

* Bohao Yao, Robin J. Evans, *Regression Identifiability and Edge Interventions in Linear
  Structural Equation Models*, arXiv:2205.13432 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Relation

namespace Digraph
section AncestorsAndSurgery
variable {V : Type*}

/-- The ancestral hull $\mathrm{An}_D(S)$ of a vertex set `S` in a digraph `D`, consisting of all
vertices `u` that reach some `v ∈ S` in zero or more directed steps. -/
def ancestorSet (D : Digraph V) (S : Set V) : Set V := {u | ∃ v ∈ S, ReflTransGen D.Adj u v}

/-- Definitional equation for `Digraph.ancestorSet`. -/
lemma ancestorSet_def (D : Digraph V) (S : Set V) :
    D.ancestorSet S = {u | ∃ v ∈ S, ReflTransGen D.Adj u v} := rfl

/-- Membership characterization for the ancestral hull `D.ancestorSet S`. -/
@[simp, grind =] theorem mem_ancestorSet_iff {D : Digraph V} {S : Set V} {u : V} :
    u ∈ D.ancestorSet S ↔ ∃ v ∈ S, ReflTransGen D.Adj u v := .rfl

/-- The descendant hull $\mathrm{De}_D(S)$ of a vertex set `S` in a digraph `D`, consisting of all
vertices `w` reachable from some `v ∈ S` in zero or more directed steps. -/
def descendantSet (D : Digraph V) (S : Set V) : Set V := {w | ∃ v ∈ S, ReflTransGen D.Adj v w}

/-- Definitional equation for `Digraph.descendantSet`. -/
lemma descendantSet_def (D : Digraph V) (S : Set V) :
    D.descendantSet S = {w | ∃ v ∈ S, ReflTransGen D.Adj v w} := rfl

/-- Membership characterization for the descendant hull `D.descendantSet S`. -/
@[simp, grind =] theorem mem_descendantSet_iff {D : Digraph V} {S : Set V} {w : V} :
    w ∈ D.descendantSet S ↔ ∃ v ∈ S, ReflTransGen D.Adj v w := .rfl

/-- A subset `A` of vertices is `D`-ancestral if whenever `D.Adj u v` and `v ∈ A`, also `u ∈ A`. -/
def IsAncestralSet (D : Digraph V) (A : Set V) : Prop := ∀ ⦃u v : V⦄, D.Adj u v → v ∈ A → u ∈ A

/-- Definitional equation for `Digraph.IsAncestralSet`. -/
lemma isAncestralSet_def (D : Digraph V) (A : Set V) :
    D.IsAncestralSet A = ∀ ⦃u v : V⦄, D.Adj u v → v ∈ A → u ∈ A := rfl

/-- Characterization of `D.IsAncestralSet A` by backward arc closure. -/
@[grind =] theorem isAncestralSet_iff {D : Digraph V} {A : Set V} :
    D.IsAncestralSet A ↔ ∀ ⦃u v : V⦄, D.Adj u v → v ∈ A → u ∈ A := .rfl

/-- The incoming-deleted surgical digraph $D_{\overline{S}}$, obtained from `D` by deleting all
directed arcs whose head belongs to `S`. -/
def deleteInEdges (D : Digraph V) (S : Set V) : Digraph V where Adj u v := v ∉ S ∧ D.Adj u v

/-- Definitional equation for `Digraph.deleteInEdges`. -/
lemma deleteInEdges_def (D : Digraph V) (S : Set V) :
    D.deleteInEdges S = ⟨fun u v ↦ v ∉ S ∧ D.Adj u v⟩ := rfl

/-- Adjacency characterization in the incoming-deleted surgical digraph `D.deleteInEdges S`. -/
@[simp, grind =] theorem deleteInEdges_adj (D : Digraph V) (S : Set V) (u v : V) :
    (D.deleteInEdges S).Adj u v ↔ v ∉ S ∧ D.Adj u v := .rfl

/-- The outgoing-deleted surgical digraph $D_{\underline{S}}$, obtained from `D` by deleting all
directed arcs whose tail belongs to `S`. -/
def deleteOutEdges (D : Digraph V) (S : Set V) : Digraph V where Adj u v := u ∉ S ∧ D.Adj u v

/-- Definitional equation for `Digraph.deleteOutEdges`. -/
lemma deleteOutEdges_def (D : Digraph V) (S : Set V) :
    D.deleteOutEdges S = ⟨fun u v ↦ u ∉ S ∧ D.Adj u v⟩ := rfl

/-- Adjacency characterization in the outgoing-deleted surgical digraph `D.deleteOutEdges S`. -/
@[simp, grind =] theorem deleteOutEdges_adj (D : Digraph V) (S : Set V) (u v : V) :
    (D.deleteOutEdges S).Adj u v ↔ u ∉ S ∧ D.Adj u v := .rfl

/-- Every vertex set `S` is contained in its ancestral hull `D.ancestorSet S`. -/
theorem subset_ancestorSet (D : Digraph V) (S : Set V) : S ⊆ D.ancestorSet S :=
  fun _ hu ↦ ⟨_, hu, .refl⟩

/-- Every vertex set `S` is contained in its descendant hull `D.descendantSet S`. -/
theorem subset_descendantSet (D : Digraph V) (S : Set V) : S ⊆ D.descendantSet S :=
  fun _ hu ↦ ⟨_, hu, .refl⟩

/-- The ancestral hull of the empty set is empty. -/
@[simp] theorem ancestorSet_empty (D : Digraph V) : D.ancestorSet ∅ = ∅ := by ext; simp

/-- The descendant hull of the empty set is empty. -/
@[simp] theorem descendantSet_empty (D : Digraph V) : D.descendantSet ∅ = ∅ := by ext; simp

/-- The ancestral hull operator `D.ancestorSet` is monotone in the target vertex set. -/
@[gcongr] theorem ancestorSet_mono (D : Digraph V) {S T : Set V} (h : S ⊆ T) :
    D.ancestorSet S ⊆ D.ancestorSet T := fun _ ⟨v, hv, huv⟩ ↦ ⟨v, h hv, huv⟩

/-- The descendant hull operator `D.descendantSet` is monotone in the source vertex set. -/
@[gcongr] theorem descendantSet_mono (D : Digraph V) {S T : Set V} (h : S ⊆ T) :
    D.descendantSet S ⊆ D.descendantSet T := fun _ ⟨v, hv, hvw⟩ ↦ ⟨v, h hv, hvw⟩

/-- `D.ancestorSet S` is monotone with respect to spanning subdigraph inclusion. -/
@[gcongr] theorem ancestorSet_mono_digraph {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) (S : Set V) :
    D₁.ancestorSet S ⊆ D₂.ancestorSet S :=
  fun u ⟨v, hv, huv⟩ ↦ ⟨v, hv, ReflTransGen.mono (fun _ _ hadj ↦ h hadj) u v huv⟩

/-- The ancestral hull operator distributes over binary set unions. -/
@[simp] theorem ancestorSet_union (D : Digraph V) (S T : Set V) :
    D.ancestorSet (S ∪ T) = D.ancestorSet S ∪ D.ancestorSet T := by
  ext; simp [or_and_right, exists_or]

/-- The ancestral hull operator `D.ancestorSet` is idempotent. -/
@[simp] theorem ancestorSet_idem (D : Digraph V) (S : Set V) :
    D.ancestorSet (D.ancestorSet S) = D.ancestorSet S := by
  refine Set.Subset.antisymm ?_ (D.subset_ancestorSet _)
  rintro u ⟨m, ⟨v, hv, hmv⟩, hum⟩; exact ⟨v, hv, hum.trans hmv⟩

/-- Converse duality between descendants and ancestors: `D.descendantSet S` equals
`D.reverse.ancestorSet S`. -/
theorem descendantSet_eq_ancestorSet_reverse (D : Digraph V) (S : Set V) :
    D.descendantSet S = D.reverse.ancestorSet S := by
  ext; simp only [mem_descendantSet_iff, mem_ancestorSet_iff, reflTransGen_reverse_iff]

/-- The descendant hull operator distributes over binary set unions. -/
@[simp] theorem descendantSet_union (D : Digraph V) (S T : Set V) :
    D.descendantSet (S ∪ T) = D.descendantSet S ∪ D.descendantSet T := by
  rw [descendantSet_eq_ancestorSet_reverse, ancestorSet_union,
    ← descendantSet_eq_ancestorSet_reverse, ← descendantSet_eq_ancestorSet_reverse]

/-- The descendant hull operator `D.descendantSet` is idempotent. -/
@[simp] theorem descendantSet_idem (D : Digraph V) (S : Set V) :
    D.descendantSet (D.descendantSet S) = D.descendantSet S := by
  rw [descendantSet_eq_ancestorSet_reverse, descendantSet_eq_ancestorSet_reverse, ancestorSet_idem]

/-- Backward closure of an ancestral set along reflexive-transitive directed chains. -/
theorem IsAncestralSet.mem_of_reflTransGen {D : Digraph V} {A : Set V}
    (hA : D.IsAncestralSet A) {u v : V} (huv : ReflTransGen D.Adj u v) (hv : v ∈ A) : u ∈ A := by
  induction huv with | refl => exact hv | tail _ hxy ih => exact ih (hA hxy hv)

/-- A vertex set `A` is `D`-ancestral if and only if `D.ancestorSet A = A`. -/
theorem isAncestralSet_iff_ancestorSet_eq {D : Digraph V} {A : Set V} :
    D.IsAncestralSet A ↔ D.ancestorSet A = A := by
  refine ⟨fun hA ↦ Set.Subset.antisymm ?_ (D.subset_ancestorSet A), fun h u v huv hv ↦ ?_⟩
  · exact fun _ ⟨_, hv, huv⟩ ↦ hA.mem_of_reflTransGen huv hv
  · rw [← h]; exact ⟨v, hv, .single huv⟩

/-- The ancestral hull `D.ancestorSet S` of any vertex set `S` is `D`-ancestral. -/
theorem isAncestralSet_ancestorSet (D : Digraph V) (S : Set V) :
    D.IsAncestralSet (D.ancestorSet S) :=
  isAncestralSet_iff_ancestorSet_eq.mpr (D.ancestorSet_idem S)

/-- The empty vertex set is `D`-ancestral in every digraph `D`. -/
@[simp] theorem isAncestralSet_empty (D : Digraph V) : D.IsAncestralSet ∅ := fun _ _ _ hv ↦ hv

/-- The full vertex set `Set.univ` is `D`-ancestral in every digraph `D`. -/
@[simp] theorem isAncestralSet_univ (D : Digraph V) : D.IsAncestralSet Set.univ :=
  fun _ _ _ _ ↦ Set.mem_univ _

/-- Binary unions of `D`-ancestral sets are `D`-ancestral. -/
theorem IsAncestralSet.union {D : Digraph V} {A B : Set V}
    (hA : D.IsAncestralSet A) (hB : D.IsAncestralSet B) : D.IsAncestralSet (A ∪ B) :=
  fun _ _ huv h ↦ h.elim (fun hv ↦ .inl (hA huv hv)) (fun hv ↦ .inr (hB huv hv))

/-- Binary intersections of `D`-ancestral sets are `D`-ancestral. -/
theorem IsAncestralSet.inter {D : Digraph V} {A B : Set V}
    (hA : D.IsAncestralSet A) (hB : D.IsAncestralSet B) : D.IsAncestralSet (A ∩ B) :=
  fun _ _ huv ⟨hvA, hvB⟩ ↦ ⟨hA huv hvA, hB huv hvB⟩

/-- Indexed unions of `D`-ancestral sets are `D`-ancestral. -/
theorem isAncestralSet_iUnion {ι : Sort*} {D : Digraph V} {A : ι → Set V}
    (h : ∀ i, D.IsAncestralSet (A i)) : D.IsAncestralSet (⋃ i, A i) :=
  fun _ _ huv hv ↦ let ⟨i, hvi⟩ := Set.mem_iUnion.mp hv; Set.mem_iUnion.mpr ⟨i, h i huv hvi⟩

/-- Indexed intersections of `D`-ancestral sets are `D`-ancestral. -/
theorem isAncestralSet_iInter {ι : Sort*} {D : Digraph V} {A : ι → Set V}
    (h : ∀ i, D.IsAncestralSet (A i)) : D.IsAncestralSet (⋂ i, A i) :=
  fun _ _ huv hv ↦ Set.mem_iInter.mpr fun i ↦ h i huv (Set.mem_iInter.mp hv i)

/-- Deleting incoming arcs into `S` yields a spanning subdigraph of `D`. -/
theorem deleteInEdges_le (D : Digraph V) (S : Set V) : D.deleteInEdges S ≤ D := fun _ _ h ↦ h.2

/-- Deleting outgoing arcs out of `S` yields a spanning subdigraph of `D`. -/
theorem deleteOutEdges_le (D : Digraph V) (S : Set V) : D.deleteOutEdges S ≤ D := fun _ _ h ↦ h.2

/-- Deleting incoming arcs into the empty set leaves `D` unchanged. -/
@[simp] theorem deleteInEdges_empty (D : Digraph V) : D.deleteInEdges ∅ = D := by ext; simp

/-- Deleting outgoing arcs from the empty set leaves `D` unchanged. -/
@[simp] theorem deleteOutEdges_empty (D : Digraph V) : D.deleteOutEdges ∅ = D := by ext; simp

/-- Successive incoming-arc deletions combine into deletion on the union `S ∪ T`. -/
@[simp] theorem deleteInEdges_deleteInEdges (D : Digraph V) (S T : Set V) :
    (D.deleteInEdges S).deleteInEdges T = D.deleteInEdges (S ∪ T) := by
  ext; simp only [deleteInEdges_adj, Set.mem_union, not_or]; tauto

/-- Successive outgoing-arc deletions combine into deletion on the union `S ∪ T`. -/
@[simp] theorem deleteOutEdges_deleteOutEdges (D : Digraph V) (S T : Set V) :
    (D.deleteOutEdges S).deleteOutEdges T = D.deleteOutEdges (S ∪ T) := by
  ext; simp only [deleteOutEdges_adj, Set.mem_union, not_or]; tauto

/-- Incoming-arc deletion and outgoing-arc deletion commute on any digraph. -/
theorem deleteInEdges_deleteOutEdges_comm (D : Digraph V) (S T : Set V) :
    (D.deleteInEdges S).deleteOutEdges T = (D.deleteOutEdges T).deleteInEdges S := by
  ext; simp only [deleteInEdges_adj, deleteOutEdges_adj]; tauto

/-- Reversing `D.deleteInEdges S` equals `D.reverse.deleteOutEdges S`. -/
@[simp] theorem reverse_deleteInEdges (D : Digraph V) (S : Set V) :
    (D.deleteInEdges S).reverse = D.reverse.deleteOutEdges S := by ext; simp

/-- Reversing `D.deleteOutEdges S` equals `D.reverse.deleteInEdges S`. -/
@[simp] theorem reverse_deleteOutEdges (D : Digraph V) (S : Set V) :
    (D.deleteOutEdges S).reverse = D.reverse.deleteInEdges S := by ext; simp

/-- Incoming-arc surgical mutilation preserves directed acyclicity. -/
theorem IsAcyclic.deleteInEdges {D : Digraph V} (hD : D.IsAcyclic) (S : Set V) :
    (D.deleteInEdges S).IsAcyclic := hD.anti (D.deleteInEdges_le S)

/-- Outgoing-arc surgical mutilation preserves directed acyclicity. -/
theorem IsAcyclic.deleteOutEdges {D : Digraph V} (hD : D.IsAcyclic) (S : Set V) :
    (D.deleteOutEdges S).IsAcyclic := hD.anti (D.deleteOutEdges_le S)

/-- When `Z` is disjoint from `D.descendantSet X`, deleting outgoing arcs from `X` leaves the
ancestral hull of `Z` invariant. -/
theorem ancestorSet_deleteOutEdges_eq {D : Digraph V} {X Z : Set V}
    (hdisj : Disjoint Z (D.descendantSet X)) :
    (D.deleteOutEdges X).ancestorSet Z = D.ancestorSet Z := by
  refine Set.Subset.antisymm (ancestorSet_mono_digraph (D.deleteOutEdges_le X) Z) ?_
  rintro u ⟨z, hz, huz⟩; refine ⟨z, hz, ?_⟩
  induction huz using ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head a _ hab hbz ih =>
    exact .head ⟨fun ha ↦ hdisj.le_bot ⟨hz, ⟨a, ha, .head hab hbz⟩⟩, hab⟩ ih

/-- Nontrivial positive and negative witnesses for `IsAncestralSet` on `Fin 2`. -/
theorem exists_fin_two_isAncestralSet_and_not_isAncestralSet :
    ∃ D : Digraph (Fin 2), D.IsAcyclic ∧
      D.IsAncestralSet ({0} : Set (Fin 2)) ∧ ¬ D.IsAncestralSet ({1} : Set (Fin 2)) := by
  let D : Digraph (Fin 2) := ⟨fun u v ↦ u = 0 ∧ v = 1⟩
  refine ⟨D, isAcyclic_iff_exists_linearOrder.mpr
    ⟨inferInstance, fun _ _ ⟨hu, hv⟩ ↦ by subst hu hv; decide⟩, ?_, ?_⟩
  · rintro _ _ ⟨_, rfl⟩ hv; exact (Fin.zero_ne_one.symm (Set.mem_singleton_iff.mp hv)).elim
  · exact fun hA ↦ Fin.zero_ne_one (Set.mem_singleton_iff.mp (hA (u := 0) (v := 1) ⟨rfl, rfl⟩ rfl))

end AncestorsAndSurgery

section MoralGraphAndSignedWalks
variable {V : Type*}

/-- The undirected moral graph $D^{\mathrm{m}}$ of a digraph `D`, joining distinct vertices `u ≠ v`
whenever `D` has an arc between `u` and `v` or `u` and `v` share a common child `c` in `D`. -/
def moralGraph (D : Digraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (D.Adj u v ∨ D.Adj v u ∨ ∃ c : V, D.Adj u c ∧ D.Adj v c)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by
    rcases h.2 with h₁ | h₂ | ⟨c, hc₁, hc₂⟩
    exacts [.inr (.inl h₁), .inl h₂, .inr (.inr ⟨c, hc₂, hc₁⟩)]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional equation for `Digraph.moralGraph`. -/
lemma moralGraph_def (D : Digraph V) :
    D.moralGraph = SimpleGraph.mk
      (fun u v ↦ u ≠ v ∧ (D.Adj u v ∨ D.Adj v u ∨ ∃ c : V, D.Adj u c ∧ D.Adj v c)) := rfl

/-- Adjacency characterization in the moral graph `D.moralGraph`. -/
@[simp, grind =] theorem moralGraph_adj (D : Digraph V) (u v : V) :
    D.moralGraph.Adj u v ↔
      u ≠ v ∧ (D.Adj u v ∨ D.Adj v u ∨ ∃ c : V, D.Adj u c ∧ D.Adj v c) := .rfl

/-- The moral graph of the empty digraph `⊥` is the empty simple graph `⊥`. -/
@[simp] theorem moralGraph_bot : (⊥ : Digraph V).moralGraph = ⊥ := by ext; simp

/-- The inclusive underlying undirected graph of `D` is a spanning subgraph of `D.moralGraph`. -/
theorem toSimpleGraphInclusive_le_moralGraph (D : Digraph V) :
    D.toSimpleGraphInclusive ≤ D.moralGraph :=
  toSimpleGraphInclusive_le_iff.mpr fun _ _ ⟨huv, hne⟩ ↦ ⟨hne, .inl huv⟩

/-- Forming the moral graph is monotone with respect to spanning subdigraph inclusion. -/
@[gcongr, mono] theorem moralGraph_mono : Monotone (moralGraph (V := V)) := by
  intro D₁ D₂ h u v ⟨hne, hor⟩; refine ⟨hne, ?_⟩
  rcases hor with h₁ | h₂ | ⟨c, hc₁, hc₂⟩
  exacts [.inl (h h₁), .inr (.inl (h h₂)), .inr (.inr ⟨c, h hc₁, h hc₂⟩)]

/-- Ancestral moral separation: vertex sets `X` and `Y` are ancestrally morally separated by `Z`
in `D` if in the moral graph of the induced subdigraph on $\mathrm{An}_D(X \cup Y \cup Z)$, every
undirected walk from a vertex in `X` to a vertex in `Y` visits at least one vertex in `Z`. -/
def IsMoralSeparated (D : Digraph V) (X Y Z : Set V) : Prop :=
  ∀ ⦃x : V⦄, x ∈ X → ∀ ⦃y : V⦄, y ∈ Y →
    ∀ (hxA : x ∈ D.ancestorSet (X ∪ Y ∪ Z)) (hyA : y ∈ D.ancestorSet (X ∪ Y ∪ Z))
      (p : (D.induce (D.ancestorSet (X ∪ Y ∪ Z))).moralGraph.Walk ⟨x, hxA⟩ ⟨y, hyA⟩),
      ∃ v ∈ p.support, (v : V) ∈ Z

/-- Definitional equation for `Digraph.IsMoralSeparated`. -/
lemma isMoralSeparated_def (D : Digraph V) (X Y Z : Set V) :
    D.IsMoralSeparated X Y Z =
      (∀ ⦃x : V⦄, x ∈ X → ∀ ⦃y : V⦄, y ∈ Y →
        ∀ (hxA : x ∈ D.ancestorSet (X ∪ Y ∪ Z)) (hyA : y ∈ D.ancestorSet (X ∪ Y ∪ Z))
          (p : (D.induce (D.ancestorSet (X ∪ Y ∪ Z))).moralGraph.Walk ⟨x, hxA⟩ ⟨y, hyA⟩),
          ∃ v ∈ p.support, (v : V) ∈ Z) := rfl

/-- Characterization of ancestral moral separation `D.IsMoralSeparated X Y Z`. -/
theorem isMoralSeparated_iff {D : Digraph V} {X Y Z : Set V} :
    D.IsMoralSeparated X Y Z ↔
      ∀ ⦃x : V⦄, x ∈ X → ∀ ⦃y : V⦄, y ∈ Y →
        ∀ (hxA : x ∈ D.ancestorSet (X ∪ Y ∪ Z)) (hyA : y ∈ D.ancestorSet (X ∪ Y ∪ Z))
          (p : (D.induce (D.ancestorSet (X ∪ Y ∪ Z))).moralGraph.Walk ⟨x, hxA⟩ ⟨y, hyA⟩),
          ∃ v ∈ p.support, (v : V) ∈ Z := .rfl

/-- A polarised signed walk in a digraph `D` from `u` to `v`, recording at each step whether an arc
is traversed forward (`consFwd : D.Adj u m`) or backward (`consBwd : D.Adj m u`). -/
inductive SignedWalk (D : Digraph V) : V → V → Type _
  | /-- The zero-step signed walk at `u`. -/ nil {u : V} : SignedWalk D u u
  | /-- Prepend a forward directed step `u → v` to a signed walk from `v` to `w`. -/
    consFwd {u v w : V} (h : D.Adj u v) (rest : SignedWalk D v w) : SignedWalk D u w
  | /-- Prepend a backward directed step `u ← v` (`D.Adj v u`) to a signed walk from `v` to `w`. -/
    consBwd {u v w : V} (h : D.Adj v u) (rest : SignedWalk D v w) : SignedWalk D u w

namespace SignedWalk
variable {D : Digraph V}

/-- The number of steps along a signed walk. -/
def length : ∀ {u v : V}, SignedWalk D u v → ℕ
  | _, _, nil => 0
  | _, _, consFwd _ rest => rest.length + 1
  | _, _, consBwd _ rest => rest.length + 1

/-- The zero-step signed walk `nil` has length `0`. -/
@[simp, grind =] theorem length_nil {u : V} : (nil : SignedWalk D u u).length = 0 := rfl

/-- Prepending a forward step increments the length of a signed walk by `1`. -/
@[simp, grind =] theorem length_consFwd {u v w : V} (h : D.Adj u v) (rest : SignedWalk D v w) :
    (consFwd h rest).length = rest.length + 1 := rfl

/-- Prepending a backward step increments the length of a signed walk by `1`. -/
@[simp, grind =] theorem length_consBwd {u v w : V} (h : D.Adj v u) (rest : SignedWalk D v w) :
    (consBwd h rest).length = rest.length + 1 := rfl

/-- The ordered list of vertices visited along a signed walk. -/
def support : ∀ {u v : V}, SignedWalk D u v → List V
  | u, _, nil => [u]
  | u, _, consFwd _ rest => u :: rest.support
  | u, _, consBwd _ rest => u :: rest.support

/-- The support of the zero-step signed walk `nil` at `u` is `[u]`. -/
@[simp, grind =] theorem support_nil {u : V} : (nil : SignedWalk D u u).support = [u] := rfl

/-- The support of `consFwd h rest` prepends the starting vertex `u` to `rest.support`. -/
@[simp, grind =] theorem support_consFwd {u v w : V} (h : D.Adj u v) (rest : SignedWalk D v w) :
    (consFwd h rest).support = u :: rest.support := rfl

/-- The support of `consBwd h rest` prepends the starting vertex `u` to `rest.support`. -/
@[simp, grind =] theorem support_consBwd {u v w : V} (h : D.Adj v u) (rest : SignedWalk D v w) :
    (consBwd h rest).support = u :: rest.support := rfl

/-- The starting vertex `u` belongs to the support of any signed walk `w : SignedWalk D u v`. -/
@[simp] theorem start_mem_support {u v : V} (w : SignedWalk D u v) : u ∈ w.support := by
  cases w <;> simp

/-- The ending vertex `v` belongs to the support of any signed walk `w : SignedWalk D u v`. -/
@[simp] theorem end_mem_support {u v : V} (w : SignedWalk D u v) : v ∈ w.support := by
  induction w <;> simp [*]

/-- Concatenation of two signed walks sharing an intermediate vertex. -/
def append : ∀ {u v w : V}, SignedWalk D u v → SignedWalk D v w → SignedWalk D u w
  | _, _, _, nil, q => q
  | _, _, _, consFwd h p, q => consFwd h (p.append q)
  | _, _, _, consBwd h p, q => consBwd h (p.append q)

/-- Concatenating `nil` on the left is the identity on signed walks. -/
@[simp, grind =] theorem nil_append {u v : V} (q : SignedWalk D u v) : nil.append q = q := rfl

/-- Concatenating a forward-prefixed signed walk pulls `consFwd` to the outside. -/
@[simp, grind =] theorem consFwd_append {u v w t : V} (h : D.Adj u v) (p : SignedWalk D v w)
    (q : SignedWalk D w t) : (consFwd h p).append q = consFwd h (p.append q) := rfl

/-- Concatenating a backward-prefixed signed walk pulls `consBwd` to the outside. -/
@[simp, grind =] theorem consBwd_append {u v w t : V} (h : D.Adj v u) (p : SignedWalk D v w)
    (q : SignedWalk D w t) : (consBwd h p).append q = consBwd h (p.append q) := rfl

/-- Concatenating `nil` on the right is the identity on signed walks. -/
@[simp, grind =] theorem append_nil {u v : V} (p : SignedWalk D u v) : p.append nil = p := by
  induction p <;> simp [*]

/-- Associativity of signed-walk concatenation. -/
theorem append_assoc {u v w t : V} (p : SignedWalk D u v) (q : SignedWalk D v w)
    (r : SignedWalk D w t) : (p.append q).append r = p.append (q.append r) := by
  induction p <;> simp [*]

/-- The length of a concatenated signed walk equals the sum of the lengths of its factors. -/
@[simp] theorem length_append {u v w : V} (p : SignedWalk D u v) (q : SignedWalk D v w) :
    (p.append q).length = p.length + q.length := by
  induction p <;> simp [*, Nat.add_right_comm]

/-- Reversal of a signed walk from `u` to `v` into a signed walk from `v` to `u`, flipping each
forward step into a backward step and vice versa. -/
def reverse : ∀ {u v : V}, SignedWalk D u v → SignedWalk D v u
  | _, _, nil => nil
  | _, _, consFwd h rest => rest.reverse.append (consBwd h nil)
  | _, _, consBwd h rest => rest.reverse.append (consFwd h nil)

/-- Reversing the zero-step signed walk `nil` yields `nil`. -/
@[simp, grind =] theorem reverse_nil {u : V} : (nil : SignedWalk D u u).reverse = nil := rfl

/-- Reversing `consFwd h rest` appends a trailing backward step `consBwd h nil` to `rest.reverse`.
-/
@[simp, grind =] theorem reverse_consFwd {u v w : V} (h : D.Adj u v) (rest : SignedWalk D v w) :
    (consFwd h rest).reverse = rest.reverse.append (consBwd h nil) := rfl

/-- Reversing `consBwd h rest` appends a trailing forward step `consFwd h nil` to `rest.reverse`.
-/
@[simp, grind =] theorem reverse_consBwd {u v w : V} (h : D.Adj v u) (rest : SignedWalk D v w) :
    (consBwd h rest).reverse = rest.reverse.append (consFwd h nil) := rfl

/-- Reversal reverses the order of concatenated signed walks. -/
theorem reverse_append {u v w : V} (p : SignedWalk D u v) (q : SignedWalk D v w) :
    (p.append q).reverse = q.reverse.append p.reverse := by
  induction p <;> simp [*, append_assoc]

/-- Reversing a signed walk twice recovers the original walk. -/
@[simp, grind =] theorem reverse_reverse {u v : V} (p : SignedWalk D u v) :
    p.reverse.reverse = p := by induction p <;> simp [*, reverse_append]

/-- Reversing a signed walk preserves its length. -/
@[simp] theorem length_reverse {u v : V} (p : SignedWalk D u v) :
    p.reverse.length = p.length := by induction p <;> simp [*]

/-- Predicate asserting that a signed walk traverses at least one forward step `consFwd h _` whose
tail vertex belongs to `X`. -/
def HasFwdStepFrom (X : Set V) : ∀ {u v : V}, SignedWalk D u v → Prop
  | _, _, nil => False
  | u, _, consFwd _ rest => u ∈ X ∨ rest.HasFwdStepFrom X
  | _, _, consBwd _ rest => rest.HasFwdStepFrom X

/-- The zero-step signed walk `nil` has no forward step from `X`. -/
@[simp, grind =] theorem hasFwdStepFrom_nil {X : Set V} {u : V} :
    (nil : SignedWalk D u u).HasFwdStepFrom X ↔ False := .rfl

/-- `consFwd h rest` has a forward step from `X` iff its tail `u` lies in `X` or `rest` does. -/
@[simp, grind =] theorem hasFwdStepFrom_consFwd {X : Set V} {u v w : V}
    (h : D.Adj u v) (rest : SignedWalk D v w) :
    (consFwd h rest).HasFwdStepFrom X ↔ u ∈ X ∨ rest.HasFwdStepFrom X := .rfl

/-- `consBwd h rest` has a forward step from `X` iff `rest` does. -/
@[simp, grind =] theorem hasFwdStepFrom_consBwd {X : Set V} {u v w : V}
    (h : D.Adj v u) (rest : SignedWalk D v w) :
    (consBwd h rest).HasFwdStepFrom X ↔ rest.HasFwdStepFrom X := .rfl

/-- Every signed walk satisfying `HasFwdStepFrom X` contains an outgoing arc `D.Adj a b` between
support vertices with `a ∈ X`. -/
theorem HasFwdStepFrom.exists_mem_support_adj {X : Set V} {u v : V} {w : SignedWalk D u v}
    (hw : w.HasFwdStepFrom X) : ∃ a ∈ X, ∃ b ∈ w.support, a ∈ w.support ∧ D.Adj a b := by
  induction w with
  | nil => exact hw.elim
  | consFwd h rest ih =>
    rcases hw with huX | hr
    · exact ⟨_, huX, _, List.mem_cons_of_mem _ rest.start_mem_support, List.mem_cons_self, h⟩
    · obtain ⟨a, haX, b, hb, ha, hab⟩ := ih hr
      exact ⟨a, haX, b, List.mem_cons_of_mem _ hb, List.mem_cons_of_mem _ ha, hab⟩
  | consBwd _ _ ih =>
    obtain ⟨a, haX, b, hb, ha, hab⟩ := ih hw
    exact ⟨a, haX, b, List.mem_cons_of_mem _ hb, List.mem_cons_of_mem _ ha, hab⟩

/-- Nontrivial positive and negative witnesses for `SignedWalk.HasFwdStepFrom` on `Fin 2`. -/
theorem exists_fin_two_hasFwdStepFrom_and_not_hasFwdStepFrom :
    ∃ (D : Digraph (Fin 2)) (w : SignedWalk D 0 1),
      D.IsAcyclic ∧ w.HasFwdStepFrom ({0} : Set (Fin 2)) ∧
        ¬ w.HasFwdStepFrom ({1} : Set (Fin 2)) := by
  let D : Digraph (Fin 2) := ⟨fun u v ↦ u = 0 ∧ v = 1⟩
  refine ⟨D, .consFwd ⟨rfl, rfl⟩ .nil, isAcyclic_iff_exists_linearOrder.mpr
    ⟨inferInstance, fun _ _ ⟨hu, hv⟩ ↦ by subst hu hv; decide⟩, ?_, ?_⟩
  · simp
  · simp

/-- Pearl's trail activation predicate relative to a conditioning set `Z`: a signed walk from `u`
to `v` is `Z`-active if both endpoints lie outside `Z`, every interior head-to-head collider
junction `consFwd h₁ (consBwd h₂ rest)` at middle vertex `m` satisfies `m ∈ D.ancestorSet Z`, and
every other interior two-step junction (`consFwd _ (consFwd _ _)`, `consBwd _ (consFwd _ _)`,
`consBwd _ (consBwd _ _)`) has its middle vertex outside `Z`. -/
def IsActive (Z : Set V) : ∀ {u v : V}, SignedWalk D u v → Prop
  | u, _, nil => u ∉ Z
  | u, v, consFwd _ nil => u ∉ Z ∧ v ∉ Z
  | u, _, consFwd _ (consFwd h₂ rest) => u ∉ Z ∧ (consFwd h₂ rest).IsActive Z
  | u, _, @consFwd _ _ _ m _ _ (consBwd _ rest) =>
      u ∉ Z ∧ m ∈ D.ancestorSet Z ∧ rest.IsActive Z
  | u, _, consBwd _ rest => u ∉ Z ∧ rest.IsActive Z

/-- The zero-step signed walk `nil` at `u` is `Z`-active iff `u ∉ Z`. -/
@[simp, grind =] theorem isActive_nil {Z : Set V} {u : V} :
    (nil : SignedWalk D u u).IsActive Z ↔ u ∉ Z := .rfl

/-- A single forward step `consFwd h nil` is `Z`-active iff both endpoints lie outside `Z`. -/
@[simp, grind =] theorem isActive_consFwd_nil {Z : Set V} {u v : V} (h : D.Adj u v) :
    (consFwd h nil).IsActive Z ↔ u ∉ Z ∧ v ∉ Z := .rfl

/-- A forward-followed-by-forward walk is `Z`-active iff its start lies outside `Z` and its tail is
`Z`-active. -/
@[simp, grind =] theorem isActive_consFwd_consFwd {Z : Set V} {u m v w : V}
    (h₁ : D.Adj u m) (h₂ : D.Adj m v) (rest : SignedWalk D v w) :
    (consFwd h₁ (consFwd h₂ rest)).IsActive Z ↔ u ∉ Z ∧ (consFwd h₂ rest).IsActive Z := .rfl

/-- A head-to-head collider step `consFwd h₁ (consBwd h₂ rest)` at `m` is `Z`-active iff `u ∉ Z`,
`m ∈ D.ancestorSet Z`, and `rest` is `Z`-active. -/
@[simp, grind =] theorem isActive_consFwd_consBwd {Z : Set V} {u m v w : V}
    (h₁ : D.Adj u m) (h₂ : D.Adj v m) (rest : SignedWalk D v w) :
    (consFwd h₁ (consBwd h₂ rest)).IsActive Z ↔
      u ∉ Z ∧ m ∈ D.ancestorSet Z ∧ rest.IsActive Z := .rfl

/-- A backward-prefixed walk `consBwd h rest` is `Z`-active iff `u ∉ Z` and `rest` is `Z`-active. -/
@[simp, grind =] theorem isActive_consBwd {Z : Set V} {u v w : V}
    (h : D.Adj v u) (rest : SignedWalk D v w) :
    (consBwd h rest).IsActive Z ↔ u ∉ Z ∧ rest.IsActive Z := .rfl

/-- The starting vertex of any `Z`-active signed walk lies outside `Z`. -/
theorem IsActive.start_notMem {Z : Set V} {u v : V} {w : SignedWalk D u v}
    (h : w.IsActive Z) : u ∉ Z := by
  cases w with
  | nil => exact h
  | consFwd _ rest => cases rest <;> exact h.1
  | consBwd _ _ => exact h.1

/-- The ending vertex of any `Z`-active signed walk lies outside `Z`. -/
theorem IsActive.end_notMem {Z : Set V} {u v : V} {w : SignedWalk D u v}
    (h : w.IsActive Z) : v ∉ Z := by
  induction w using SignedWalk.IsActive.induct with
  | case1 => exact h | case2 => exact h.2
  | case3 _ _ _ _ _ _ _ ih => exact ih h.2
  | case4 _ _ _ _ _ _ _ ih => exact ih h.2.2
  | case5 _ _ _ _ _ ih => exact ih h.2

private lemma isActive_reverse_append {Z : Set V} :
    ∀ {u v w : V} (p : SignedWalk D u v) (acc : SignedWalk D u w),
      p.IsActive Z → acc.IsActive Z →
      (∀ {m : V} (h₁ : D.Adj m u) (p' : SignedWalk D m v) (n : V) (h₂ : D.Adj n u)
        (r : SignedWalk D n w), p = consBwd h₁ p' → acc = consBwd h₂ r → False) →
      (p.reverse.append acc).IsActive Z := by
  intro u v w p
  induction p using SignedWalk.IsActive.induct with
  | case1 => intro _ _ hacc _; exact hacc
  | case2 _ _ _ => intro _ hp hacc _; exact ⟨hp.2, hacc⟩
  | case3 _ _ _ h₁ _ _ _ ih =>
    intro acc hp hacc _; rw [reverse_consFwd, append_assoc]
    exact ih (consBwd h₁ acc) hp.2 ⟨hp.2.start_notMem, hacc⟩ (by rintro _ _ _ _ _ _ ⟨⟩)
  | case4 _ _ _ h₁ _ h₂ r ih =>
    intro acc hp hacc _
    have hstep : (consFwd h₂ (consBwd h₁ acc)).IsActive Z := ⟨hp.2.2.start_notMem, hp.2.1, hacc⟩
    have heq : (consFwd h₁ (consBwd h₂ r)).reverse.append acc =
        r.reverse.append (consFwd h₂ (consBwd h₁ acc)) := by simp [append_assoc]
    rw [heq]; exact ih (consFwd h₂ (consBwd h₁ acc)) hp.2.2 hstep (by rintro _ _ _ _ _ _ _ ⟨⟩)
  | case5 _ _ _ h₁ r ih =>
    intro acc hp hacc hno; rw [reverse_consBwd, append_assoc]
    refine ih (consFwd h₁ acc) hp.2 ?_ (by rintro _ _ _ _ _ _ _ ⟨⟩)
    cases acc with
    | nil => exact ⟨hp.2.start_notMem, hacc⟩
    | consFwd _ _ => exact ⟨hp.2.start_notMem, hacc⟩
    | consBwd h₂ rest => exact (hno h₁ r _ h₂ rest rfl rfl).elim

/-- Reversing a `Z`-active signed walk preserves `Z`-activity, since reversing step order and step
polarities preserves interior head-to-head colliders and non-colliders. -/
theorem IsActive.reverse {Z : Set V} {u v : V} {w : SignedWalk D u v}
    (hw : w.IsActive Z) : w.reverse.IsActive Z := by
  simpa using isActive_reverse_append w nil hw hw.start_notMem (by rintro _ _ _ _ _ _ _ ⟨⟩)

/-- A reversed signed walk is `Z`-active if and only if the original walk is `Z`-active. -/
@[simp] theorem isActive_reverse_iff {Z : Set V} {u v : V} {w : SignedWalk D u v} :
    w.reverse.IsActive Z ↔ w.IsActive Z :=
  ⟨fun h ↦ by simpa using h.reverse, IsActive.reverse⟩

end SignedWalk

/-- Pearl's $d$-separation criterion: vertex subsets `X` and `Y` are $d$-separated by `Z` in a
digraph `D` if there exists no `Z`-active signed walk in `D` from a vertex in `X` to a vertex in
`Y`. -/
def IsDSeparated (D : Digraph V) (X Y Z : Set V) : Prop :=
  ¬ ∃ x ∈ X, ∃ y ∈ Y, ∃ w : SignedWalk D x y, w.IsActive Z

/-- Definitional equation for `Digraph.IsDSeparated`. -/
lemma isDSeparated_def (D : Digraph V) (X Y Z : Set V) :
    D.IsDSeparated X Y Z = ¬ ∃ x ∈ X, ∃ y ∈ Y, ∃ w : SignedWalk D x y, w.IsActive Z := rfl

/-- Characterization of $d$-separation `D.IsDSeparated X Y Z` by absence of `Z`-active walks. -/
@[grind =] theorem isDSeparated_iff {D : Digraph V} {X Y Z : Set V} :
    D.IsDSeparated X Y Z ↔ ¬ ∃ x ∈ X, ∃ y ∈ Y, ∃ w : SignedWalk D x y, w.IsActive Z := .rfl

/-- The empty set is $d$-separated from any vertex set `Y` by any conditioning set `Z`. -/
@[simp] theorem isDSeparated_empty_left (D : Digraph V) (Y Z : Set V) :
    D.IsDSeparated ∅ Y Z := by simp [isDSeparated_iff]

/-- Any vertex set `X` is $d$-separated from the empty set by any conditioning set `Z`. -/
@[simp] theorem isDSeparated_empty_right (D : Digraph V) (X Z : Set V) :
    D.IsDSeparated X ∅ Z := by simp [isDSeparated_iff]

/-- Overlapping query characterization: a vertex subset `X` is $d$-separated from itself by `Z`
if and only if `X ⊆ Z`. -/
theorem isDSeparated_self_iff_subset {D : Digraph V} {X Z : Set V} :
    D.IsDSeparated X X Z ↔ X ⊆ Z :=
  ⟨fun h x hxX ↦ by_contra fun hxZ ↦ h ⟨x, hxX, x, hxX, .nil, hxZ⟩,
    fun h ⟨_, hxX, _, _, _, hw⟩ ↦ hw.start_notMem (h hxX)⟩

end MoralGraphAndSignedWalks

section LauritzenPearlEquivalence
variable {V : Type*}

namespace SignedWalk
variable {D : Digraph V}

private lemma mem_ancestor_of_consFwd_isActive {Z A : Set V}
    (hZA : D.ancestorSet Z ⊆ A) (hA : D.IsAncestralSet A) :
    ∀ {u m v : V} (h₁ : D.Adj u m) (rest : SignedWalk D m v),
      (consFwd h₁ rest).IsActive Z → v ∈ A → m ∈ A
  | _, _, _, _, nil, _, hv => hv
  | _, _, _, _, consFwd h₂ r, hw, hv =>
      hA h₂ (mem_ancestor_of_consFwd_isActive hZA hA h₂ r hw.2 hv)
  | _, _, _, _, consBwd _ _, hw, _ => hZA hw.2.1

private lemma cons_moralWalk_avoiding {Z A : Set V} {u m v : A}
    (huZ : (u : V) ∉ Z) (hadj_ne : u ≠ m → (D.induce A).moralGraph.Adj u m)
    {p : (D.induce A).moralGraph.Walk m v} (hp : ∀ a ∈ p.support, (a : V) ∉ Z) :
    ∃ q : (D.induce A).moralGraph.Walk u v, ∀ a ∈ q.support, (a : V) ∉ Z := by
  classical
  by_cases hne : u = m
  · subst hne; exact ⟨p, hp⟩
  · refine ⟨.cons (hadj_ne hne) p, ?_⟩
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons, forall_eq_or_imp]; exact ⟨huZ, hp⟩

private lemma exists_moralWalk_avoiding_of_isActive {Z A : Set V}
    (hZA : D.ancestorSet Z ⊆ A) (hA : D.IsAncestralSet A) :
    ∀ {u v : V} (w : SignedWalk D u v) (huA : u ∈ A) (hvA : v ∈ A),
      w.IsActive Z →
      ∃ p : (D.induce A).moralGraph.Walk ⟨u, huA⟩ ⟨v, hvA⟩, ∀ a ∈ p.support, (a : V) ∉ Z := by
  intro u v w
  induction w using SignedWalk.IsActive.induct with
  | case1 _ =>
    intro _ _ hw; refine ⟨.nil, ?_⟩
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton, forall_eq]; exact hw
  | case2 _ _ h =>
    intro _ _ hw
    refine cons_moralWalk_avoiding hw.1 (fun hne ↦ ⟨hne, .inl (induce_adj.mpr h)⟩) (p := .nil) ?_
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton, forall_eq]; exact hw.2
  | case3 _ _ m h₁ _ h₂ r ih =>
    intro _ hvA hw
    obtain ⟨p, hp⟩ := ih (mem_ancestor_of_consFwd_isActive hZA hA h₁ (consFwd h₂ r) hw hvA) hvA hw.2
    exact cons_moralWalk_avoiding hw.1 (fun hne ↦ ⟨hne, .inl (induce_adj.mpr h₁)⟩) hp
  | case4 _ _ m h₁ _ h₂ _ ih =>
    intro _ hvA hw
    have hmA : m ∈ A := hZA hw.2.1
    obtain ⟨p, hp⟩ := ih (hA h₂ hmA) hvA hw.2.2
    exact cons_moralWalk_avoiding hw.1
      (fun hne ↦ ⟨hne, .inr (.inr ⟨⟨m, hmA⟩, induce_adj.mpr h₁, induce_adj.mpr h₂⟩)⟩) hp
  | case5 _ _ _ h₁ _ ih =>
    intro huA hvA hw
    obtain ⟨p, hp⟩ := ih (hA h₁ huA) hvA hw.2
    exact cons_moralWalk_avoiding hw.1 (fun hne ↦ ⟨hne, .inr (.inl (induce_adj.mpr h₁))⟩) hp

private lemma exists_bwd_signedWalk_of_reflTransGen {Z : Set V} {u x : V}
    (hux : ReflTransGen D.Adj u x) (huZ : u ∉ D.ancestorSet Z) :
    ∃ b : SignedWalk D x u, b.IsActive Z ∧
      ∀ {w : V} (r : SignedWalk D u w), r.IsActive Z → (b.append r).IsActive Z := by
  induction hux with
  | refl => exact ⟨nil, fun hz ↦ huZ ⟨u, hz, .refl⟩, fun _ hr ↦ hr⟩
  | @tail a c hac hca ih =>
    have hc_notZ : c ∉ Z := fun hz ↦ huZ ⟨c, hz, hac.tail hca⟩
    obtain ⟨b, hb, hglue⟩ := ih
    exact ⟨consBwd hca b, ⟨hc_notZ, hb⟩, fun r hr ↦ ⟨hc_notZ, hglue r hr⟩⟩

private lemma exists_fwd_signedWalk_of_reflTransGen {Z : Set V} {u y : V}
    (huy : ReflTransGen D.Adj u y) (huZ : u ∉ D.ancestorSet Z) :
    ∃ f : SignedWalk D u y, f.IsActive Z ∧
      ∀ {v : V} (h : D.Adj v u) (r : SignedWalk D v y), f ≠ consBwd h r := by
  induction huy using ReflTransGen.head_induction_on with
  | refl => exact ⟨nil, fun hz ↦ huZ ⟨y, hz, .refl⟩, by rintro _ _ _ ⟨⟩⟩
  | @head a c hac _ ih =>
    have ha_notZ : a ∉ Z := fun hz ↦ huZ ⟨a, hz, .refl⟩
    obtain ⟨f, hf, hnobwd⟩ := ih fun ⟨z, hz, hcz⟩ ↦ huZ ⟨z, hz, .head hac hcz⟩
    refine ⟨consFwd hac f, ?_, by rintro _ _ _ ⟨⟩⟩
    cases f with
    | nil => exact ⟨ha_notZ, hf⟩
    | consFwd _ _ => exact ⟨ha_notZ, hf⟩
    | consBwd h₂ r => exact (hnobwd h₂ r rfl).elim

private lemma isActive_append_of_start_not_consBwd {Z : Set V} :
    ∀ {x u y : V} (w₁ : SignedWalk D x u) (w₂ : SignedWalk D u y),
      w₁.IsActive Z → w₂.IsActive Z →
      (u ∈ D.ancestorSet Z ∨ ∀ {v : V} (h : D.Adj v u) (r : SignedWalk D v y), w₂ ≠ consBwd h r) →
      (w₁.append w₂).IsActive Z := by
  intro x u y w₁
  induction w₁ using SignedWalk.IsActive.induct with
  | case1 => intro _ _ hw₂ _; exact hw₂
  | case2 _ _ _ =>
    intro w₂ hw₁ hw₂ hjunc
    cases w₂ with
    | nil => exact hw₁
    | consFwd _ _ => exact ⟨hw₁.1, hw₂⟩
    | consBwd h₂ r =>
      exact hjunc.elim (fun huZ ↦ ⟨hw₁.1, huZ, hw₂.2⟩) (fun hno ↦ (hno h₂ r rfl).elim)
  | case3 _ _ _ _ _ _ _ ih => intro w₂ hw₁ hw₂ hj; exact ⟨hw₁.1, ih w₂ hw₁.2 hw₂ hj⟩
  | case4 _ _ _ _ _ _ _ ih => intro w₂ hw₁ hw₂ hj; exact ⟨hw₁.1, hw₁.2.1, ih w₂ hw₁.2.2 hw₂ hj⟩
  | case5 _ _ _ _ _ ih => intro w₂ hw₁ hw₂ hj; exact ⟨hw₁.1, ih w₂ hw₁.2 hw₂ hj⟩

private lemma glue_active_walks {X' Y Z : Set V} {u x₀ y₀ : V}
    (huA : u ∈ D.ancestorSet (X' ∪ Y ∪ Z)) (hx₀ : x₀ ∈ X') (hy₀ : y₀ ∈ Y)
    (w₁ : SignedWalk D x₀ u) (hw₁ : w₁.IsActive Z)
    (w₂ : SignedWalk D u y₀) (hw₂ : w₂.IsActive Z) :
    ∃ x' ∈ X', ∃ y' ∈ Y, ∃ w : SignedWalk D x' y', w.IsActive Z := by
  classical
  by_cases huZ : u ∈ D.ancestorSet Z
  · exact ⟨x₀, hx₀, y₀, hy₀, w₁.append w₂,
      isActive_append_of_start_not_consBwd w₁ w₂ hw₁ hw₂ (.inl huZ)⟩
  · simp only [ancestorSet_union, Set.mem_union] at huA
    rcases huA with (⟨x', hx', hux'⟩ | ⟨y', hy', huy'⟩) | huZ'
    · obtain ⟨b, _, hglue⟩ := exists_bwd_signedWalk_of_reflTransGen hux' huZ
      exact ⟨x', hx', y₀, hy₀, b.append w₂, hglue w₂ hw₂⟩
    · obtain ⟨f, hf, hnobwd⟩ := exists_fwd_signedWalk_of_reflTransGen huy' huZ
      exact ⟨x₀, hx₀, y', hy', w₁.append f,
        isActive_append_of_start_not_consBwd w₁ f hw₁ hf (.inr hnobwd)⟩
    · exact (huZ huZ').elim

private lemma exists_isActive_of_moralWalk_avoiding {X Y Z : Set V} :
    ∀ {u y : D.ancestorSet (X ∪ Y ∪ Z)}
      (p : (D.induce (D.ancestorSet (X ∪ Y ∪ Z))).moralGraph.Walk u y),
      (y : V) ∈ Y → (∀ a ∈ p.support, (a : V) ∉ Z) →
      ∃ u' ∈ ({(u : V)} ∪ X : Set V), ∃ y' ∈ Y, ∃ w : SignedWalk D u' y', w.IsActive Z := by
  classical
  intro u y p hyY hpZ
  induction p with
  | nil =>
    rename_i a
    exact ⟨a, .inl rfl, a, hyY, nil, hpZ a (SimpleGraph.Walk.start_mem_support .nil)⟩
  | @cons a b _ hadj q ih =>
    have haZ : (a : V) ∉ Z := hpZ a (SimpleGraph.Walk.start_mem_support _)
    obtain ⟨b', hb', y₀, hy₀, w_tail, hw_tail⟩ :=
      ih hyY fun t ht ↦ hpZ t (List.mem_cons_of_mem a ht)
    rcases hb' with rfl | hbX
    · have hbZ : (b : V) ∉ Z := hw_tail.start_notMem
      have hbA' : (b : V) ∈ D.ancestorSet (({(a : V)} ∪ X) ∪ Y ∪ Z) :=
        D.ancestorSet_mono
          (by intro t ht; simp only [Set.mem_union, Set.mem_singleton_iff] at ht ⊢; tauto)
              b.property
      rcases hadj.2 with hab | hba | ⟨c, hac, hbc⟩
      · exact glue_active_walks hbA' (.inl rfl) hy₀
          (consFwd (induce_adj.mp hab) nil) ⟨haZ, hbZ⟩ w_tail hw_tail
      · exact glue_active_walks hbA' (.inl rfl) hy₀
          (consBwd (induce_adj.mp hba) nil) ⟨haZ, hbZ⟩ w_tail hw_tail
      · have hac' : D.Adj a c := induce_adj.mp hac
        have hbc' : D.Adj b c := induce_adj.mp hbc
        by_cases hcZ : (c : V) ∈ D.ancestorSet Z
        · exact glue_active_walks hbA' (.inl rfl) hy₀
            (consFwd hac' (consBwd hbc' nil)) ⟨haZ, hcZ, hbZ⟩ w_tail hw_tail
        · have hc_notZ : (c : V) ∉ Z := fun hz ↦ hcZ ⟨c, hz, .refl⟩
          have hcA := c.property; simp only [ancestorSet_union, Set.mem_union] at hcA
          rcases hcA with (⟨x'', hx'', hcx''⟩ | ⟨y'', hy'', hcy''⟩) | hcZ'
          · obtain ⟨b_walk, _, hglue⟩ := exists_bwd_signedWalk_of_reflTransGen (Z := Z) hcx'' hcZ
            obtain ⟨x', hx', y', hy', w', hw'⟩ :=
              glue_active_walks (X' := X) b.property hx'' hy₀ (b_walk.append (consBwd hbc' nil))
                (hglue (consBwd hbc' nil) ⟨hc_notZ, hbZ⟩) w_tail hw_tail
            exact ⟨x', .inr hx', y', hy', w', hw'⟩
          · obtain ⟨f_walk, hf_walk, hnobwd⟩ :=
              exists_fwd_signedWalk_of_reflTransGen (Z := Z) hcy'' hcZ
            exact ⟨a, .inl rfl, y'', hy'', consFwd hac' f_walk,
              isActive_append_of_start_not_consBwd (consFwd hac' nil) f_walk
                ⟨haZ, hc_notZ⟩ hf_walk (.inr hnobwd)⟩
          · exact (hcZ hcZ').elim
    · exact ⟨b', .inr hbX, y₀, hy₀, w_tail, hw_tail⟩

end SignedWalk

/-- **Lauritzen–Dawid–Larsen–Leimer Equivalence Theorem**: for every digraph `D` on an arbitrary
vertex type `V` and all subsets `X, Y, Z : Set V`, `X` and `Y` are $d$-separated by `Z` in `D` if
and only if `X` and `Y` are ancestrally morally separated by `Z` in `D`. -/
theorem isDSeparated_iff_isMoralSeparated (D : Digraph V) (X Y Z : Set V) :
    D.IsDSeparated X Y Z ↔ D.IsMoralSeparated X Y Z := by
  constructor
  · intro hD x hxX y hyY hxA hyA p
    by_contra! hpZ
    obtain ⟨u', hu', y', hy', w, hw⟩ := SignedWalk.exists_isActive_of_moralWalk_avoiding p hyY hpZ
    have hu'X : u' ∈ X := by rcases hu' with rfl | h <;> assumption
    exact hD ⟨u', hu'X, y', hy', w, hw⟩
  · intro hM ⟨x, hxX, y, hyY, w, hw⟩
    let A := D.ancestorSet (X ∪ Y ∪ Z)
    have hZA : D.ancestorSet Z ⊆ A := D.ancestorSet_mono Set.subset_union_right
    have hxA : x ∈ A := D.subset_ancestorSet _ (.inl (.inl hxX))
    have hyA : y ∈ A := D.subset_ancestorSet _ (.inl (.inr hyY))
    obtain ⟨p, hp⟩ := SignedWalk.exists_moralWalk_avoiding_of_isActive hZA
      (D.isAncestralSet_ancestorSet _) w hxA hyA hw
    obtain ⟨v, hv_supp, hvZ⟩ := hM hxX hyY hxA hyA p
    exact hp v hv_supp hvZ

end LauritzenPearlEquivalence

section SemigraphoidAndBerkson
variable {V : Type*}

/-- **Symmetry** of $d$-separation: `D.IsDSeparated X Y Z` is symmetric in `X` and `Y`. -/
theorem IsDSeparated.symm {D : Digraph V} {X Y Z : Set V}
    (h : D.IsDSeparated X Y Z) : D.IsDSeparated Y X Z :=
  fun ⟨y, hyY, x, hxX, w, hw⟩ ↦ h ⟨x, hxX, y, hyY, w.reverse, hw.reverse⟩

/-- **Symmetry** of $d$-separation (`iff` form). -/
theorem isDSeparated_comm {D : Digraph V} {X Y Z : Set V} :
    D.IsDSeparated X Y Z ↔ D.IsDSeparated Y X Z := ⟨IsDSeparated.symm, IsDSeparated.symm⟩

/-- **Left decomposition** (monotonicity) of $d$-separation. -/
theorem IsDSeparated.mono_left {D : Digraph V} {X X' Y Z : Set V}
    (h : D.IsDSeparated X Y Z) (hX : X' ⊆ X) : D.IsDSeparated X' Y Z :=
  fun ⟨x, hxX', y, hyY, w, hw⟩ ↦ h ⟨x, hX hxX', y, hyY, w, hw⟩

/-- **Right decomposition** (monotonicity) of $d$-separation. -/
theorem IsDSeparated.mono_right {D : Digraph V} {X Y Y' Z : Set V}
    (h : D.IsDSeparated X Y Z) (hY : Y' ⊆ Y) : D.IsDSeparated X Y' Z :=
  fun ⟨x, hxX, y, hyY', w, hw⟩ ↦ h ⟨x, hxX, y, hY hyY', w, hw⟩

/-- **Joint decomposition** of $d$-separation: narrowing both `X` and `Y` preserves separation by
`Z`. -/
theorem IsDSeparated.mono {D : Digraph V} {X X' Y Y' Z : Set V}
    (h : D.IsDSeparated X Y Z) (hX : X' ⊆ X) (hY : Y' ⊆ Y) : D.IsDSeparated X' Y' Z :=
  (h.mono_left hX).mono_right hY

/-- **Weak union** semi-graphoid axiom for $d$-separation: if `X` and `Y ∪ W` are $d$-separated by
`Z`, then `X` and `Y` are $d$-separated by `Z ∪ W`. -/
theorem IsDSeparated.weak_union {D : Digraph V} {X Y W Z : Set V}
    (h : D.IsDSeparated X (Y ∪ W) Z) : D.IsDSeparated X Y (Z ∪ W) := by
  rw [isDSeparated_iff_isMoralSeparated] at h ⊢
  have heq : X ∪ Y ∪ (Z ∪ W) = X ∪ (Y ∪ W) ∪ Z := by ext; simp; tauto
  have haux : ∀ (S : Set V) (hS : S = X ∪ (Y ∪ W) ∪ Z) {x y : V},
      x ∈ X → y ∈ Y → ∀ (hxA : x ∈ D.ancestorSet S) (hyA : y ∈ D.ancestorSet S)
        (p : (D.induce (D.ancestorSet S)).moralGraph.Walk ⟨x, hxA⟩ ⟨y, hyA⟩),
        ∃ v ∈ p.support, (v : V) ∈ Z ∪ W := by
    rintro _ rfl x y hxX hyY hxA hyA p
    obtain ⟨v, hv_supp, hvZ⟩ := h hxX (.inl hyY) hxA hyA p
    exact ⟨v, hv_supp, .inl hvZ⟩
  exact fun x hxX y hyY hxA hyA p ↦ haux _ heq hxX hyY hxA hyA p

private lemma contraction_walk_split {D : Digraph V} {Y Z : Set V} :
    ∀ {u t : V} (w : SignedWalk D u t), w.IsActive Z →
      (∃ y ∈ Y, ∃ p : SignedWalk D u y, p.IsActive Z ∧
        ∀ {a b : V} (h₁ : D.Adj u a) (r : SignedWalk D a t) (h₂ : D.Adj b u)
          (q : SignedWalk D b y), w = .consFwd h₁ r → p = .consBwd h₂ q → False) ∨
        w.IsActive (Z ∪ Y) := by
  classical
  intro u t w; induction w using SignedWalk.IsActive.induct with
  | case1 u =>
    intro hw; by_cases huY : u ∈ Y
    exacts [.inl ⟨u, huY, .nil, hw, by rintro _ _ _ _ _ _ ⟨⟩⟩, .inr fun h ↦ h.elim hw huY]
  | case2 u v h =>
    intro hw; by_cases huY : u ∈ Y
    · exact .inl ⟨u, huY, .nil, hw.1, by rintro _ _ _ _ _ _ _ ⟨⟩⟩
    · by_cases hvY : v ∈ Y
      exacts [.inl ⟨v, hvY, .consFwd h .nil, hw, by rintro _ _ _ _ _ _ _ ⟨⟩⟩,
        .inr ⟨fun hu ↦ hu.elim hw.1 huY, fun hv ↦ hv.elim hw.2 hvY⟩]
  | case3 u _ _ h₁ _ h₂ r ih =>
    intro hw; by_cases huY : u ∈ Y
    · exact .inl ⟨u, huY, .nil, hw.1, by rintro _ _ _ _ _ _ _ ⟨⟩⟩
    · rcases ih hw.2 with ⟨y, hyY, p, hp, hno⟩ | hZY
      · refine .inl ⟨y, hyY, .consFwd h₁ p, ?_, by rintro _ _ _ _ _ _ _ ⟨⟩⟩
        cases p <;> [exact ⟨hw.1, hp⟩; exact ⟨hw.1, hp⟩; exact (hno h₂ r ‹_› ‹_› rfl rfl).elim]
      · exact .inr ⟨fun hu ↦ hu.elim hw.1 huY, hZY⟩
  | case4 u _ _ h₁ _ h₂ _ ih =>
    intro hw; by_cases huY : u ∈ Y
    · exact .inl ⟨u, huY, .nil, hw.1, by rintro _ _ _ _ _ _ _ ⟨⟩⟩
    · rcases ih hw.2.2 with ⟨y, hyY, p, hp, _⟩ | hZY
      exacts [.inl ⟨y, hyY, .consFwd h₁ (.consBwd h₂ p), ⟨hw.1, hw.2.1, hp⟩,
          by rintro _ _ _ _ _ _ _ ⟨⟩⟩,
        .inr ⟨fun hu ↦ hu.elim hw.1 huY, D.ancestorSet_mono Set.subset_union_left hw.2.1, hZY⟩]
  | case5 u _ _ h₁ _ ih =>
    intro hw; by_cases huY : u ∈ Y
    · exact .inl ⟨u, huY, .nil, hw.1, by rintro _ _ _ _ _ _ ⟨⟩⟩
    · rcases ih hw.2 with ⟨y, hyY, p, hp, _⟩ | hZY
      exacts [.inl ⟨y, hyY, .consBwd h₁ p, ⟨hw.1, hp⟩, by rintro _ _ _ _ _ _ ⟨⟩⟩,
        .inr ⟨fun hu ↦ hu.elim hw.1 huY, hZY⟩]

/-- **Contraction** semi-graphoid axiom for $d$-separation: if `X` and `Y` are $d$-separated by `Z`
and `X` and `W` are $d$-separated by `Z ∪ Y`, then `X` and `Y ∪ W` are $d$-separated by `Z`. -/
theorem IsDSeparated.contraction {D : Digraph V} {X Y W Z : Set V}
    (hXY : D.IsDSeparated X Y Z) (hXW : D.IsDSeparated X W (Z ∪ Y)) :
    D.IsDSeparated X (Y ∪ W) Z := by
  rintro ⟨x, hxX, t, htYW, w, hw⟩
  rcases htYW with htY | htW
  · exact hXY ⟨x, hxX, t, htY, w, hw⟩
  · rcases contraction_walk_split (Y := Y) w hw with ⟨y, hyY, p, hp, _⟩ | hwZY
    · exact hXY ⟨x, hxX, y, hyY, p, hp⟩
    · exact hXW ⟨x, hxX, t, htW, w, hwZY⟩

/-- The canonical three-vertex collider digraph `0 → 1 ← 2` on `Fin 3`, witnessing Berkson's
collider activation phenomenon (failure of conditioning monotonicity). -/
def colliderDigraphFinThree : Digraph (Fin 3) where Adj u v := (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1)

/-- Definitional equation for `Digraph.colliderDigraphFinThree`. -/
lemma colliderDigraphFinThree_def :
    colliderDigraphFinThree = ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1)⟩ := rfl

/-- Adjacency characterization in the three-vertex collider digraph `0 → 1 ← 2`. -/
@[simp, grind =] theorem colliderDigraphFinThree_adj (u v : Fin 3) :
    colliderDigraphFinThree.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) := .rfl

private lemma isAcyclic_of_lt_map {D : Digraph V} (f : V → ℕ)
    (hf : ∀ {a b : V}, D.Adj a b → f a < f b) : D.IsAcyclic := by
  have hlt : ∀ {u v : V}, TransGen D.Adj u v → f u < f v := by
    intro u v ht; induction ht with | single h => exact hf h | tail _ h ih => exact ih.trans (hf h)
  exact fun v hv ↦ Nat.lt_irrefl (f v) (hlt hv)

/-- The three-vertex collider digraph `0 → 1 ← 2` is acyclic. -/
theorem isAcyclic_colliderDigraphFinThree : colliderDigraphFinThree.IsAcyclic :=
  isAcyclic_of_lt_map (fun | 0 => 0 | 2 => 1 | 1 => 2)
    (by rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide)

/-- On `colliderDigraphFinThree` (`0 → 1 ← 2`), `{0}` and `{2}` are $d$-separated by `∅`. -/
theorem isDSeparated_colliderDigraphFinThree_empty :
    colliderDigraphFinThree.IsDSeparated {0} {2} ∅ := by
  rintro ⟨x, hx, y, hy, w, hw⟩; rw [Set.mem_singleton_iff] at hx hy; subst hx hy
  cases w with
  | consFwd h₁ rest =>
    rcases h₁ with ⟨_, rfl⟩ | ⟨h02, _⟩
    · cases rest with
      | consFwd h₂ _ =>
        rcases h₂ with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
      | consBwd _ _ => have hm := hw.2.1; rw [ancestorSet_empty] at hm; exact hm
    · exact absurd h02 (by decide)
  | consBwd h₁ _ => rcases h₁ with ⟨_, h10⟩ | ⟨_, h10⟩ <;> exact absurd h10 (by decide)

/-- **Berkson's collider activation**: on `colliderDigraphFinThree` (`0 → 1 ← 2`), conditioning on
the shared child `{1}` opens an active head-to-head trail between `{0}` and `{2}`, so `{0}` and
`{2}` are not $d$-separated by `{1}`. -/
theorem not_isDSeparated_colliderDigraphFinThree_singleton :
    ¬ colliderDigraphFinThree.IsDSeparated {0} {2} {1} := fun hsep ↦
  have h01 : colliderDigraphFinThree.Adj 0 1 := .inl ⟨rfl, rfl⟩
  have h21 : colliderDigraphFinThree.Adj 2 1 := .inr ⟨rfl, rfl⟩
  hsep ⟨0, rfl, 2, rfl, .consFwd h01 (.consBwd h21 .nil),
    by simp, colliderDigraphFinThree.subset_ancestorSet {1} rfl, by simp⟩

/-- Nontrivial positive and negative witnesses for `SignedWalk.IsActive` on `Fin 3`: the
head-to-head collider trail `0 → 1 ← 2` in `colliderDigraphFinThree` is active given `{1}` and
blocked given `∅`. -/
theorem exists_fin_three_isActive_and_not_isActive :
    ∃ (D : Digraph (Fin 3)) (w : SignedWalk D 0 2),
      D.IsAcyclic ∧ w.IsActive ({1} : Set (Fin 3)) ∧ ¬ w.IsActive (∅ : Set (Fin 3)) :=
  have h01 : colliderDigraphFinThree.Adj 0 1 := .inl ⟨rfl, rfl⟩
  have h21 : colliderDigraphFinThree.Adj 2 1 := .inr ⟨rfl, rfl⟩
  ⟨colliderDigraphFinThree, .consFwd h01 (.consBwd h21 .nil),
    isAcyclic_colliderDigraphFinThree,
    ⟨by simp, colliderDigraphFinThree.subset_ancestorSet {1} rfl, by simp⟩,
    fun h ↦ by simpa using h.2.1⟩

/-- Nontrivial positive and negative witnesses for `IsDSeparated` and `IsMoralSeparated` on `Fin 3`.
-/
theorem exists_fin_three_isDSeparated_and_not_isDSeparated :
    ∃ D : Digraph (Fin 3), D.IsAcyclic ∧
      D.IsDSeparated {0} {2} ∅ ∧ D.IsMoralSeparated {0} {2} ∅ ∧
      ¬ D.IsDSeparated {0} {2} {1} ∧ ¬ D.IsMoralSeparated {0} {2} {1} :=
  ⟨colliderDigraphFinThree, isAcyclic_colliderDigraphFinThree,
    isDSeparated_colliderDigraphFinThree_empty,
    (isDSeparated_iff_isMoralSeparated _ _ _ _).mp isDSeparated_colliderDigraphFinThree_empty,
    not_isDSeparated_colliderDigraphFinThree_singleton,
    fun hm ↦ not_isDSeparated_colliderDigraphFinThree_singleton
      ((isDSeparated_iff_isMoralSeparated _ _ _ _).mpr hm)⟩

end SemigraphoidAndBerkson

section LocalMarkovAndBackDoor
variable {V : Type*}

private lemma transGen_or_collider_of_consFwd {D : Digraph V} {Z : Set V} {v : V} :
    ∀ {u m t : V} (h₁ : D.Adj u m) (rest : SignedWalk D m t),
      (SignedWalk.consFwd h₁ rest).IsActive Z → ReflTransGen D.Adj v u →
      TransGen D.Adj v t ∨ ∃ c : V, TransGen D.Adj v c ∧ c ∈ D.ancestorSet Z
  | _, _, _, h₁, .nil, _, hvu => .inl (TransGen.tail' hvu h₁)
  | _, _, _, h₁, .consFwd h₂ r, hw, hvu =>
      transGen_or_collider_of_consFwd h₂ r hw.2 (hvu.tail h₁)
  | _, _, _, h₁, .consBwd _ _, hw, hvu => .inr ⟨_, TransGen.tail' hvu h₁, hw.2.1⟩

/-- **Directed local Markov separation**: in any acyclic digraph `D` on `V`, every vertex `v` is
$d$-separated from its non-descendants outside its parent set `D.inNeighborSet v` given
`D.inNeighborSet v`. -/
theorem IsAcyclic.isDSeparated_singleton_nonDescendant {D : Digraph V} (hD : D.IsAcyclic) (v : V) :
    D.IsDSeparated {v} ((Set.univ \ D.descendantSet {v}) \ D.inNeighborSet v)
      (D.inNeighborSet v) := by
  rintro ⟨x, hx, t, ⟨⟨_, ht_ndesc⟩, _⟩, w, hw⟩
  rw [Set.mem_singleton_iff] at hx; subst hx
  cases w with
  | nil => exact ht_ndesc ⟨x, rfl, .refl⟩
  | consFwd h₁ rest =>
    rcases transGen_or_collider_of_consFwd h₁ rest hw .refl with hxt | ⟨c, hxc, p, hp, hcp⟩
    · exact ht_ndesc ⟨x, rfl, hxt.to_reflTransGen⟩
    · exact hD.not_transGen_self x (hxc.trans (TransGen.tail' hcp (mem_inNeighborSet_iff.mp hp)))
  | consBwd h₁ _ => exact hw.2.start_notMem (mem_inNeighborSet_iff.mpr h₁)

private lemma reflTransGen_of_consFwd_isActive_empty {D : Digraph V} :
    ∀ {u m t : V} (h₁ : D.Adj u m) (rest : SignedWalk D m t),
      (SignedWalk.consFwd h₁ rest).IsActive ∅ → ReflTransGen D.Adj u t
  | _, _, _, h₁, .nil, _ => .single h₁
  | _, _, _, h₁, .consFwd h₂ r, hw => .head h₁ (reflTransGen_of_consFwd_isActive_empty h₂ r hw.2)
  | _, _, _, _, .consBwd _ _, hw => by obtain ⟨_, hz, _⟩ := hw.2.1; exact hz.elim

/-- **Non-descendant interventional separation**: if `Z` contains no descendants of `X` in `D`,
then `X` and `Z` are $d$-separated by `∅` in the incoming-deleted interventional digraph
`D.deleteInEdges X`. -/
theorem isDSeparated_deleteInEdges_empty {D : Digraph V} {X Z : Set V}
    (hdisj : Disjoint Z (D.descendantSet X)) :
    (D.deleteInEdges X).IsDSeparated X Z ∅ := by
  rintro ⟨x, hxX, z, hzZ, w, hw⟩
  cases w with
  | nil => exact hdisj.le_bot ⟨hzZ, ⟨x, hxX, .refl⟩⟩
  | consFwd h₁ rest =>
    exact hdisj.le_bot ⟨hzZ, ⟨x, hxX, ReflTransGen.mono (fun _ _ h ↦ (D.deleteInEdges_le X) h)
      x z (reflTransGen_of_consFwd_isActive_empty h₁ rest hw)⟩⟩
  | consBwd h₁ _ => exact h₁.1 hxX

/-- Pearl's graphical **back-door criterion**: a conditioning set `Z` is back-door admissible
relative to `(X, Y)` in `D` if `Z` contains no descendants of `X` in `D` and `X` and `Y` are
$d$-separated by `Z` in the outgoing-deleted surgical digraph `D.deleteOutEdges X`. -/
def IsBackDoorSet (D : Digraph V) (X Y Z : Set V) : Prop :=
  Disjoint Z (D.descendantSet X) ∧ (D.deleteOutEdges X).IsDSeparated X Y Z

/-- Definitional equation for `Digraph.IsBackDoorSet`. -/
lemma isBackDoorSet_def (D : Digraph V) (X Y Z : Set V) :
    D.IsBackDoorSet X Y Z =
      (Disjoint Z (D.descendantSet X) ∧ (D.deleteOutEdges X).IsDSeparated X Y Z) := rfl

/-- Characterization of Pearl's graphical back-door criterion `D.IsBackDoorSet X Y Z`. -/
@[simp, grind =] theorem isBackDoorSet_iff {D : Digraph V} {X Y Z : Set V} :
    D.IsBackDoorSet X Y Z ↔
      Disjoint Z (D.descendantSet X) ∧ (D.deleteOutEdges X).IsDSeparated X Y Z := .rfl

/-- Whenever `Z` satisfies the back-door criterion relative to `(X, Y)` in `D`, `X` and `Z` are
$d$-separated by `∅` in the incoming-deleted interventional digraph `D.deleteInEdges X`. -/
theorem IsBackDoorSet.isDSeparated_deleteInEdges_empty {D : Digraph V} {X Y Z : Set V}
    (h : D.IsBackDoorSet X Y Z) : (D.deleteInEdges X).IsDSeparated X Z ∅ :=
  Digraph.isDSeparated_deleteInEdges_empty h.1

private lemma backdoor_suffix_aux {D : Digraph V} {X Z : Set V}
    (hanc : (D.deleteOutEdges X).ancestorSet Z = D.ancestorSet Z) :
    ∀ {u y : V} (w : SignedWalk D u y), w.IsActive Z → ¬ w.HasFwdStepFrom X →
      (∃ x' ∈ X, ∃ w' : SignedWalk (D.deleteOutEdges X) x' y, w'.IsActive Z) ∨
        ∃ w' : SignedWalk (D.deleteOutEdges X) u y, w'.IsActive Z ∧
          ∀ {a b : V} (h₁ : D.Adj u a) (r : SignedWalk D a y)
            (h₂ : (D.deleteOutEdges X).Adj b u) (q : SignedWalk (D.deleteOutEdges X) b y),
            w = .consFwd h₁ r → w' = .consBwd h₂ q → False := by
  classical
  intro u y w; induction w using SignedWalk.IsActive.induct with
  | case1 _ => intro hw _; exact .inr ⟨.nil, hw, by rintro _ _ _ _ _ _ ⟨⟩⟩
  | case2 _ _ h =>
    exact fun hw hno ↦ .inr ⟨.consFwd ⟨fun hu ↦ hno (.inl hu), h⟩ .nil, hw,
      by rintro _ _ _ _ _ _ _ ⟨⟩⟩
  | case3 _ _ _ h₁ _ h₂ r ih =>
    intro hw hno; rcases ih hw.2 (fun hr ↦ hno (.inr hr)) with hX | ⟨w', hw', hnobwd⟩
    · exact .inl hX
    · refine .inr ⟨.consFwd ⟨fun hu ↦ hno (.inl hu), h₁⟩ w', ?_, by rintro _ _ _ _ _ _ _ ⟨⟩⟩
      cases w' <;> [exact ⟨hw.1, hw'⟩; exact ⟨hw.1, hw'⟩; exact (hnobwd h₂ r ‹_› ‹_› rfl rfl).elim]
  | case4 _ _ _ h₁ m₂ h₂ _ ih =>
    intro hw hno; rcases ih hw.2.2 (fun hr ↦ hno (.inr hr)) with hX | ⟨w', hw', _⟩
    · exact .inl hX
    · by_cases hm₂X : m₂ ∈ X
      exacts [.inl ⟨m₂, hm₂X, w', hw'⟩,
        .inr ⟨.consFwd ⟨fun hu ↦ hno (.inl hu), h₁⟩ (.consBwd ⟨hm₂X, h₂⟩ w'),
          ⟨hw.1, hanc.symm ▸ hw.2.1, hw'⟩, by rintro _ _ _ _ _ _ _ ⟨⟩⟩]
  | case5 _ _ m h₁ _ ih =>
    intro hw hno; rcases ih hw.2 hno with hX | ⟨w', hw', _⟩
    · exact .inl hX
    · by_cases hmX : m ∈ X
      exacts [.inl ⟨m, hmX, w', hw'⟩,
        .inr ⟨.consBwd ⟨hmX, h₁⟩ w', ⟨hw.1, hw'⟩, by rintro _ _ _ _ _ _ ⟨⟩⟩]

/-- Whenever `Z` satisfies the back-door criterion relative to `(X, Y)` in `D`, every `Z`-active
signed walk in `D` from `x ∈ X` to `y ∈ Y` has positive length and traverses at least one forward
step `consFwd` whose tail lies in `X`. -/
theorem IsBackDoorSet.hasFwdStepFrom_of_isActive {D : Digraph V} {X Y Z : Set V}
    (hbd : D.IsBackDoorSet X Y Z) {x y : V} (hx : x ∈ X) (hy : y ∈ Y)
    {w : SignedWalk D x y} (hw : w.IsActive Z) :
    0 < w.length ∧ w.HasFwdStepFrom X := by
  have hf : w.HasFwdStepFrom X := by
    by_contra hno
    rcases backdoor_suffix_aux (ancestorSet_deleteOutEdges_eq hbd.1) w hw hno with
      ⟨x', hx'X, w', hw'⟩ | ⟨w', hw', _⟩
    · exact hbd.2 ⟨x', hx'X, y, hy, w', hw'⟩
    · exact hbd.2 ⟨x, hx, y, hy, w', hw'⟩
  refine ⟨?_, hf⟩
  cases w <;> [exact hf.elim; exact Nat.succ_pos _; exact Nat.succ_pos _]

/-- **Graphical back-door outgoing-arc theorem**: whenever `Z` satisfies the back-door criterion
relative to `(X, Y)` in `D`, every `Z`-active signed walk `w` in `D` from `x ∈ X` to `y ∈ Y` has
`0 < w.length` and traverses at least one forward step `u → u'` (`D.Adj u u'`) with `u ∈ X` (and
both `u, u' ∈ w.support`). -/
theorem IsBackDoorSet.exists_outEdge_of_isActive {D : Digraph V} {X Y Z : Set V}
    (hbd : D.IsBackDoorSet X Y Z) {x y : V} (hx : x ∈ X) (hy : y ∈ Y)
    {w : SignedWalk D x y} (hw : w.IsActive Z) :
    0 < w.length ∧ w.HasFwdStepFrom X ∧
      ∃ u ∈ X, ∃ u' ∈ w.support, u ∈ w.support ∧ D.Adj u u' := by
  obtain ⟨hpos, hf⟩ := hbd.hasFwdStepFrom_of_isActive hx hy hw
  exact ⟨hpos, hf, hf.exists_mem_support_adj⟩

/-- Nontrivial positive and negative witnesses for `IsBackDoorSet` on `Fin 3`, given by the
confounded fork-and-direct-effect acyclic digraph `1 → 0`, `1 → 2`, `0 → 2` where `{1}` is a valid
back-door adjustment set for `({0}, {2})` while `∅` is not. -/
theorem exists_fin_three_isBackDoorSet_and_not_isBackDoorSet :
    ∃ D : Digraph (Fin 3), D.IsAcyclic ∧
      D.IsBackDoorSet {0} {2} {1} ∧ ¬ D.IsBackDoorSet {0} {2} ∅ := by
  let D : Digraph (Fin 3) := ⟨fun u v ↦ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2)⟩
  let f : Fin 3 → ℕ := fun | 1 => 0 | 0 => 1 | 2 => 2
  have hstep : ∀ {a b : Fin 3}, D.Adj a b → f a < f b := by
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
  refine ⟨D, isAcyclic_of_lt_map f hstep, ⟨?_, ?_⟩, fun hbd ↦ ?_⟩
  · rw [Set.disjoint_left]; rintro z hz ⟨x, hx, hxz⟩
    rw [Set.mem_singleton_iff] at hz hx; subst hz hx
    have hle : ∀ {a b : Fin 3}, ReflTransGen D.Adj a b → f a ≤ f b := by
      intro a b hab; induction hab with
      | refl => exact le_rfl
      | tail _ h ih => exact ih.trans (hstep h).le
    exact absurd (hle hxz) (by decide)
  · rintro ⟨x, hx, y, hy, w, hw⟩; rw [Set.mem_singleton_iff] at hx hy; subst hx hy
    cases w with
    | consFwd h₁ _ => exact h₁.1 rfl
    | consBwd h₁ _ =>
      rcases h₁.2 with ⟨rfl, _⟩ | ⟨_, h20⟩ | ⟨_, h20⟩
      exacts [hw.2.start_notMem rfl, absurd h20 (by decide), absurd h20 (by decide)]
  · have h10 : (D.deleteOutEdges {0}).Adj 1 0 := ⟨by decide, .inl ⟨rfl, rfl⟩⟩
    have h12 : (D.deleteOutEdges {0}).Adj 1 2 := ⟨by decide, .inr (.inl ⟨rfl, rfl⟩)⟩
    exact hbd.2 ⟨0, rfl, 2, rfl, .consBwd h10 (.consFwd h12 .nil), ⟨by simp, by simp, by simp⟩⟩

end LocalMarkovAndBackDoor
end Digraph

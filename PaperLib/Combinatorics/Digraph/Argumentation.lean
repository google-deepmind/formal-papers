module

public import PaperLib.Combinatorics.Digraph.KernelPerfect
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Order.FixedPoints

import Mathlib.Order.Zorn

/-!
# Abstract Argumentation Semantics and Symmetric Conflict Graphs

This module develops Dung's abstract argumentation semantics (Dung, *Artificial Intelligence*
77(2), 321–357, 1995) on directed graphs (`Digraph V`, where `D.Adj u v` denotes that argument `u`
attacks argument `v`, permitting self-loops unless excluded explicitly) over universe-polymorphic
vertex types, together with specializations to symmetric digraphs and bidirected simple conflict
graphs (`G.toDigraph`), proved under standard Lean axioms:

1. **Acceptability and the characteristic defense operator**: `Digraph.IsAcceptable`,
   `Digraph.defenseSet`, and the monotone order homomorphism `Digraph.defenseOrderHom` on `Set V`,
   with unattacked-argument characterization and `Digraph.Iso` transport.
2. **Admissible sets and Dung's fundamental lemma**: `Digraph.IsAdmissible`, conflict-freeness and
   admissibility of `D.defenseSet S` for admissible `S`, Dung's fundamental lemma
   (`Digraph.IsAdmissible.insert_of_isAcceptable`,
   `Digraph.IsAdmissible.union_of_subset_defenseSet`, `Digraph.IsAdmissible.union_of_isIndepSet`),
   and chain closure (`Digraph.isAdmissible_sUnion_of_isChain`).
3. **Complete, preferred, maximum admissible, stable, and grounded extensions**:
   `Digraph.IsCompleteExtension`, `Digraph.IsPreferredExtension`, `Digraph.IsMaximumAdmissible`,
   `Digraph.IsStableExtension`, `Digraph.groundedExtension`, and `Digraph.IsGroundedExtension`;
   Zorn existence (`Digraph.IsAdmissible.exists_isPreferredExtension_superset`,
   `Digraph.exists_isPreferredExtension`); completeness of preferred extensions; reverse-kernel
   duality (`Digraph.isStableExtension_iff_isKernelSet_reverse`); Knaster–Tarski characterization
   of `D.groundedExtension` as the least complete extension; and coincidence of all four extension
   semantics under `WellFounded D.Adj` (and on finite acyclic digraphs).
4. **Symmetric digraphs and undirected conflict graphs (`SimpleGraph.toDigraph`)**: equivalence of
   admissibility with `IsIndepSet`, of preferred and (under `IsLoopless`) stable extensions with
   maximal independent sets, and of finite maximum admissible sets with `IsMaximumIndepSet`.
5. **Sharpness and benchmark witnesses**: strict separations on `Digraph.cycTournamentFinThree`,
   `(⊤ : SimpleGraph (Fin 2)).toDigraph`, `⊤ : Digraph (Fin 1)`, and `Digraph.attackChainFinThree`.

## Main declarations

- `Digraph.IsAcceptable`, `Digraph.defenseSet`, `Digraph.defenseOrderHom`
- `Digraph.IsAdmissible`, `Digraph.not_adj_of_isAdmissible_of_isAcceptable`,
  `Digraph.IsAdmissible.defenseSet`, `Digraph.IsAdmissible.insert_of_isAcceptable`,
  `Digraph.isAdmissible_sUnion_of_isChain`
- `Digraph.IsCompleteExtension`, `Digraph.IsPreferredExtension`, `Digraph.IsMaximumAdmissible`,
  `Digraph.IsStableExtension`, `Digraph.groundedExtension`, `Digraph.IsGroundedExtension`
- `Digraph.IsAdmissible.exists_isPreferredExtension_superset`,
  `Digraph.exists_isPreferredExtension`, `Digraph.IsPreferredExtension.isCompleteExtension`,
  `Digraph.exists_isMaximumAdmissible`, `Digraph.isStableExtension_iff_isKernelSet_reverse`,
  `Digraph.isCompleteExtension_groundedExtension`,
  `Digraph.isLeast_isCompleteExtension_groundedExtension`,
  `Digraph.isStableExtension_groundedExtension_of_wellFounded`
- `Digraph.IsSymmetric.isAdmissible_iff_isIndepSet`,
  `Digraph.IsSymmetric.isPreferredExtension_iff_isMaximalIndepSet`,
  `Digraph.IsSymmetric.isStableExtension_iff_isMaximalIndepSet`,
  `SimpleGraph.isAdmissible_toDigraph_iff`, `SimpleGraph.isPreferredExtension_toDigraph_iff`,
  `SimpleGraph.isStableExtension_toDigraph_iff`, `SimpleGraph.isMaximumAdmissible_toDigraph_iff`
- `Digraph.not_exists_isStableExtension_cycTournamentFinThree`,
  `Digraph.isCompleteExtension_empty_top_fin_two`, `Digraph.attackChainFinThree`,
  `Digraph.attackChainFinThree_groundedExtension`

## References

* Johnny Joyce, *Policy-Adaptable Methods For Resolving Normative Conflicts Through
  Argumentation and Graph Colouring*, arXiv:2501.11799 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function Relation

namespace Digraph

/-! ### 1. Acceptability and the Characteristic Defense Operator -/

section DefenseOperator
variable {V W : Type*}

/-- An argument `a : V` is acceptable with respect to `S : Set V` in `D` if every attacker `b` of
`a` (`D.Adj b a`) is attacked by at least one member `c ∈ S` (`D.Adj c b`). -/
def IsAcceptable (D : Digraph V) (S : Set V) (a : V) : Prop :=
  ∀ ⦃b : V⦄, D.Adj b a → ∃ c ∈ S, D.Adj c b

lemma isAcceptable_def (D : Digraph V) (S : Set V) (a : V) :
    D.IsAcceptable S a = ∀ ⦃b : V⦄, D.Adj b a → ∃ c ∈ S, D.Adj c b := rfl

@[grind =] theorem isAcceptable_iff {D : Digraph V} {S : Set V} {a : V} :
    D.IsAcceptable S a ↔ ∀ ⦃b : V⦄, D.Adj b a → ∃ c ∈ S, D.Adj c b := .rfl

/-- Acceptability is monotone with respect to inclusion of the defending set `S`. -/
theorem IsAcceptable.mono {D : Digraph V} {S T : Set V} {a : V} (hST : S ⊆ T)
    (h : D.IsAcceptable S a) : D.IsAcceptable T a :=
  fun _ hba ↦ let ⟨c, hc, hcb⟩ := h hba; ⟨c, hST hc, hcb⟩

/-- If `b` is acceptable with respect to `S`, then `b` remains acceptable wrt `insert a S`. -/
theorem IsAcceptable.insert {D : Digraph V} {S : Set V} {b : V} (hb : D.IsAcceptable S b)
    (a : V) : D.IsAcceptable (insert a S) b :=
  hb.mono (Set.subset_insert a S)

/-- Any unattacked argument `a` (`∀ b, ¬ D.Adj b a`) is acceptable with respect to every `S`. -/
theorem isAcceptable_of_forall_not_adj {D : Digraph V} {a : V} (ha : ∀ b : V, ¬ D.Adj b a)
    (S : Set V) : D.IsAcceptable S a :=
  fun b hba ↦ (ha b hba).elim

/-- An argument `a` is acceptable with respect to `∅` if and only if `a` has no attackers in `D`. -/
@[simp] theorem isAcceptable_empty_iff {D : Digraph V} {a : V} :
    D.IsAcceptable ∅ a ↔ ∀ b : V, ¬ D.Adj b a :=
  ⟨fun h _ hba ↦ let ⟨_, hc, _⟩ := h hba; hc, fun ha ↦ isAcceptable_of_forall_not_adj ha ∅⟩

@[simp] theorem isAcceptable_bot (S : Set V) (a : V) : (⊥ : Digraph V).IsAcceptable S a :=
  fun _ hba ↦ hba.elim

/-- Digraph isomorphisms preserve and reflect argument acceptability. -/
theorem Iso.isAcceptable_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {S : Set V} {a : V} :
    E.IsAcceptable (φ '' S) (φ a) ↔ D.IsAcceptable S a := by
  refine ⟨fun h b hba ↦ ?_, fun h w hwa ↦ ?_⟩
  · obtain ⟨_, ⟨c, hc, rfl⟩, hcb⟩ := h (φ.map_rel_iff.mpr hba)
    exact ⟨c, hc, φ.map_rel_iff.mp hcb⟩
  · obtain ⟨b, rfl⟩ := φ.surjective w
    obtain ⟨c, hc, hcb⟩ := h (φ.map_rel_iff.mp hwa)
    exact ⟨φ c, ⟨c, hc, rfl⟩, φ.map_rel_iff.mpr hcb⟩

/-- Dung's characteristic defense set `𝓕_D(S) = {a | D.IsAcceptable S a}` of `S` in `D`. -/
def defenseSet (D : Digraph V) (S : Set V) : Set V := {a : V | D.IsAcceptable S a}

lemma defenseSet_def (D : Digraph V) (S : Set V) :
    D.defenseSet S = {a : V | D.IsAcceptable S a} := rfl

@[simp, grind =] theorem mem_defenseSet_iff {D : Digraph V} {S : Set V} {a : V} :
    a ∈ D.defenseSet S ↔ D.IsAcceptable S a := .rfl

/-- Dung's characteristic defense operator `D.defenseSet` is monotone under set inclusion. -/
@[gcongr, mono] theorem defenseSet_mono (D : Digraph V) : Monotone D.defenseSet :=
  fun _ _ hST _ ha ↦ ha.mono hST

/-- Evaluating `D.defenseSet` on `∅` yields the set of unattacked arguments of `D`. -/
theorem defenseSet_empty (D : Digraph V) : D.defenseSet ∅ = {a : V | ∀ b : V, ¬ D.Adj b a} := by
  ext a; simp

/-- Digraph isomorphisms commute with `defenseSet`. -/
theorem Iso.image_defenseSet {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (S : Set V) :
    φ '' D.defenseSet S = E.defenseSet (φ '' S) := by
  ext w; obtain ⟨a, rfl⟩ := φ.surjective w
  simp only [mem_defenseSet_iff, ← φ.isAcceptable_iff, Set.mem_image]
  exact ⟨fun ⟨x, hx, hxa⟩ ↦ φ.injective hxa ▸ hx, fun ha ↦ ⟨a, ha, rfl⟩⟩

/-- Dung's characteristic defense operator packaged as a monotone order homomorphism on `Set V`. -/
def defenseOrderHom (D : Digraph V) : Set V →o Set V := ⟨D.defenseSet, D.defenseSet_mono⟩

lemma defenseOrderHom_def (D : Digraph V) :
    D.defenseOrderHom = ⟨D.defenseSet, D.defenseSet_mono⟩ := rfl

@[simp, grind =] theorem defenseOrderHom_apply (D : Digraph V) (S : Set V) :
    D.defenseOrderHom S = D.defenseSet S := rfl

end DefenseOperator

/-! ### 2. Admissible Sets and Dung's Fundamental Lemma -/

section Admissible
variable {V W : Type*}

/-- A set of arguments `S : Set V` is admissible in `D` if `S` is conflict-free (`D.IsIndepSet S`)
and defends all of its own members (`∀ a ∈ S, D.IsAcceptable S a`). -/
def IsAdmissible (D : Digraph V) (S : Set V) : Prop :=
  D.IsIndepSet S ∧ ∀ ⦃a : V⦄, a ∈ S → D.IsAcceptable S a

lemma isAdmissible_def (D : Digraph V) (S : Set V) :
    D.IsAdmissible S = (D.IsIndepSet S ∧ ∀ ⦃a : V⦄, a ∈ S → D.IsAcceptable S a) := rfl

@[grind =] theorem isAdmissible_iff {D : Digraph V} {S : Set V} :
    D.IsAdmissible S ↔ D.IsIndepSet S ∧ ∀ ⦃a : V⦄, a ∈ S → D.IsAcceptable S a := .rfl

/-- Characterization of admissibility as conflict-freeness together with `S ⊆ D.defenseSet S`. -/
theorem isAdmissible_iff_subset_defenseSet {D : Digraph V} {S : Set V} :
    D.IsAdmissible S ↔ D.IsIndepSet S ∧ S ⊆ D.defenseSet S := .rfl

/-- Every admissible set is conflict-free (`IsIndepSet`). -/
theorem IsAdmissible.isIndepSet {D : Digraph V} {S : Set V} (hS : D.IsAdmissible S) :
    D.IsIndepSet S := hS.1

/-- Every element of an admissible set `S` is acceptable with respect to `S`. -/
theorem IsAdmissible.isAcceptable {D : Digraph V} {S : Set V} (hS : D.IsAdmissible S) {a : V}
    (ha : a ∈ S) : D.IsAcceptable S a := hS.2 ha

/-- Every admissible set is a post-fixed point (`S ⊆ D.defenseSet S`) of `D.defenseSet`. -/
theorem IsAdmissible.subset_defenseSet {D : Digraph V} {S : Set V} (hS : D.IsAdmissible S) :
    S ⊆ D.defenseSet S := hS.2

/-- The empty set `∅` is admissible in every argumentation framework `D`. -/
@[simp] theorem isAdmissible_empty (D : Digraph V) : D.IsAdmissible ∅ :=
  ⟨isIndepSet_empty D, fun _ ha ↦ ha.elim⟩

@[simp] theorem isAdmissible_bot (S : Set V) : (⊥ : Digraph V).IsAdmissible S :=
  ⟨fun _ _ _ _ h ↦ h, fun _ _ ↦ isAcceptable_bot S _⟩

/-- Digraph isomorphisms preserve and reflect admissible sets. -/
theorem Iso.isAdmissible_image_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {S : Set V} :
    E.IsAdmissible (φ '' S) ↔ D.IsAdmissible S := by
  rw [isAdmissible_iff_subset_defenseSet, isAdmissible_iff_subset_defenseSet,
    φ.isIndepSet_image_iff, ← φ.image_defenseSet, Set.image_subset_image_iff φ.injective]

/-- No two arguments acceptable with respect to a common admissible set `S` can attack one another
(including self-attacks when `a = b`). -/
theorem not_adj_of_isAdmissible_of_isAcceptable {D : Digraph V} {S : Set V} (hS : D.IsAdmissible S)
    {a b : V} (ha : D.IsAcceptable S a) (hb : D.IsAcceptable S b) : ¬ D.Adj a b := by
  intro hab
  obtain ⟨c, hc, hca⟩ := hb hab
  obtain ⟨d, hd, hdc⟩ := ha hca
  exact hS.isIndepSet hd hc hdc

/-- If `S` is admissible in `D`, then its entire defense set `D.defenseSet S` is conflict-free. -/
theorem IsAdmissible.isIndepSet_defenseSet {D : Digraph V} {S : Set V} (hS : D.IsAdmissible S) :
    D.IsIndepSet (D.defenseSet S) :=
  fun _ ha _ hb ↦ not_adj_of_isAdmissible_of_isAcceptable hS ha hb

/-- Applying `D.defenseSet` preserves admissibility: if `S` is admissible, so is
`D.defenseSet S`. -/
theorem IsAdmissible.defenseSet {D : Digraph V} {S : Set V} (hS : D.IsAdmissible S) :
    D.IsAdmissible (D.defenseSet S) :=
  ⟨hS.isIndepSet_defenseSet, D.defenseSet_mono hS.subset_defenseSet⟩

/-- **Dung's Fundamental Lemma** (union form): if `S` is admissible and `T ⊆ D.defenseSet S`, then
`S ∪ T` is admissible. -/
theorem IsAdmissible.union_of_subset_defenseSet {D : Digraph V} {S T : Set V}
    (hS : D.IsAdmissible S) (hT : T ⊆ D.defenseSet S) : D.IsAdmissible (S ∪ T) := by
  have hsub : S ∪ T ⊆ D.defenseSet S := Set.union_subset hS.subset_defenseSet hT
  exact ⟨IsIndepSet.mono hsub hS.isIndepSet_defenseSet,
    hsub.trans (D.defenseSet_mono Set.subset_union_left)⟩

/-- **Dung's Fundamental Lemma** (admissibility of `insert a S`): if `S` is admissible and `a` is
acceptable with respect to `S`, then `insert a S` is admissible. -/
theorem IsAdmissible.insert_of_isAcceptable {D : Digraph V} {S : Set V} (hS : D.IsAdmissible S)
    {a : V} (ha : D.IsAcceptable S a) : D.IsAdmissible (insert a S) := by
  have hsub : insert a S ⊆ D.defenseSet S := Set.insert_subset_iff.mpr ⟨ha, hS.subset_defenseSet⟩
  exact ⟨IsIndepSet.mono hsub hS.isIndepSet_defenseSet,
    hsub.trans (D.defenseSet_mono (Set.subset_insert a S))⟩

/-- The union of two admissible sets `S` and `T` is admissible whenever `S ∪ T` is conflict-free. -/
theorem IsAdmissible.union_of_isIndepSet {D : Digraph V} {S T : Set V} (hS : D.IsAdmissible S)
    (hT : D.IsAdmissible T) (hind : D.IsIndepSet (S ∪ T)) : D.IsAdmissible (S ∪ T) :=
  ⟨hind, Set.union_subset (hS.subset_defenseSet.trans (D.defenseSet_mono Set.subset_union_left))
    (hT.subset_defenseSet.trans (D.defenseSet_mono Set.subset_union_right))⟩

/-- Admissible sets of `D` are closed under unions of chains ordered by `⊆`. -/
theorem isAdmissible_sUnion_of_isChain {D : Digraph V} {c : Set (Set V)}
    (hc : ∀ S ∈ c, D.IsAdmissible S) (hch : IsChain (· ⊆ ·) c) : D.IsAdmissible (⋃₀ c) := by
  refine ⟨fun u ⟨S₁, hS₁, hu⟩ v ⟨S₂, hS₂, hv⟩ ↦ ?_, fun a ⟨S, hS, ha⟩ ↦ ?_⟩
  · rcases hch.total hS₁ hS₂ with h₁₂ | h₂₁
    · exact (hc S₂ hS₂).isIndepSet (h₁₂ hu) hv
    · exact (hc S₁ hS₁).isIndepSet hu (h₂₁ hv)
  · exact ((hc S hS).isAcceptable ha).mono (Set.subset_sUnion_of_mem hS)

end Admissible

/-! ### 3. Complete, Preferred, Maximum Admissible, Stable, and Grounded Extensions -/

section Extensions
variable {V W : Type*}

/-- A set `S : Set V` is a complete extension of `D` if `S` is admissible and contains every
argument acceptable with respect to `S`. -/
def IsCompleteExtension (D : Digraph V) (S : Set V) : Prop :=
  D.IsAdmissible S ∧ ∀ ⦃a : V⦄, D.IsAcceptable S a → a ∈ S

lemma isCompleteExtension_def (D : Digraph V) (S : Set V) :
    D.IsCompleteExtension S = (D.IsAdmissible S ∧ ∀ ⦃a : V⦄, D.IsAcceptable S a → a ∈ S) := rfl

@[grind =] theorem isCompleteExtension_iff {D : Digraph V} {S : Set V} :
    D.IsCompleteExtension S ↔ D.IsAdmissible S ∧ ∀ ⦃a : V⦄, D.IsAcceptable S a → a ∈ S := .rfl

/-- Complete extensions are precisely the conflict-free fixed points of `D.defenseSet`. -/
theorem isCompleteExtension_iff_isIndepSet_and_defenseSet_eq {D : Digraph V} {S : Set V} :
    D.IsCompleteExtension S ↔ D.IsIndepSet S ∧ D.defenseSet S = S :=
  ⟨fun ⟨⟨hind, hsub⟩, hsup⟩ ↦ ⟨hind, Set.Subset.antisymm hsup hsub⟩,
   fun ⟨hind, hfix⟩ ↦ ⟨⟨hind, hfix.symm.subset⟩, hfix.subset⟩⟩

/-- Every complete extension is admissible. -/
theorem IsCompleteExtension.isAdmissible {D : Digraph V} {S : Set V}
    (hS : D.IsCompleteExtension S) : D.IsAdmissible S := hS.1

/-- Every complete extension is conflict-free (`IsIndepSet`). -/
theorem IsCompleteExtension.isIndepSet {D : Digraph V} {S : Set V}
    (hS : D.IsCompleteExtension S) : D.IsIndepSet S := hS.1.isIndepSet

/-- Every complete extension is a fixed point of `D.defenseSet`. -/
theorem IsCompleteExtension.defenseSet_eq {D : Digraph V} {S : Set V}
    (hS : D.IsCompleteExtension S) : D.defenseSet S = S :=
  (isCompleteExtension_iff_isIndepSet_and_defenseSet_eq.mp hS).2

/-- Membership in a complete extension `S` coincides with acceptability with respect to `S`. -/
theorem IsCompleteExtension.mem_iff_isAcceptable {D : Digraph V} {S : Set V}
    (hS : D.IsCompleteExtension S) {a : V} : a ∈ S ↔ D.IsAcceptable S a :=
  ⟨fun ha ↦ hS.isAdmissible.isAcceptable ha, fun ha ↦ hS.2 ha⟩

/-- The empty set `∅` is a complete extension of `D` if and only if every argument in `V` is
attacked by at least one argument. -/
theorem isCompleteExtension_empty_iff {D : Digraph V} :
    D.IsCompleteExtension ∅ ↔ ∀ a : V, ∃ b : V, D.Adj b a := by
  simp only [isCompleteExtension_iff, isAdmissible_empty, true_and, isAcceptable_empty_iff,
    Set.mem_empty_iff_false, imp_false]
  exact forall_congr' fun _ ↦ not_forall_not

/-- Digraph isomorphisms preserve and reflect complete extensions. -/
theorem Iso.isCompleteExtension_image_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {S : Set V} : E.IsCompleteExtension (φ '' S) ↔ D.IsCompleteExtension S := by
  rw [isCompleteExtension_iff_isIndepSet_and_defenseSet_eq,
    isCompleteExtension_iff_isIndepSet_and_defenseSet_eq, φ.isIndepSet_image_iff,
    ← φ.image_defenseSet, Set.image_eq_image φ.injective]

/-- A set `S : Set V` is a preferred extension of `D` if `S` is `⊆`-maximal among admissible sets
of `D`. -/
def IsPreferredExtension (D : Digraph V) (S : Set V) : Prop := Maximal D.IsAdmissible S

lemma isPreferredExtension_def (D : Digraph V) (S : Set V) :
    D.IsPreferredExtension S = Maximal D.IsAdmissible S := rfl

@[grind =] theorem isPreferredExtension_iff {D : Digraph V} {S : Set V} :
    D.IsPreferredExtension S ↔
      D.IsAdmissible S ∧ ∀ ⦃T : Set V⦄, D.IsAdmissible T → S ⊆ T → T ⊆ S := .rfl

/-- Every preferred extension is admissible. -/
theorem IsPreferredExtension.isAdmissible {D : Digraph V} {S : Set V}
    (hS : D.IsPreferredExtension S) : D.IsAdmissible S := hS.prop

/-- Every preferred extension is a complete extension, by Dung's fundamental lemma. -/
theorem IsPreferredExtension.isCompleteExtension {D : Digraph V} {S : Set V}
    (hS : D.IsPreferredExtension S) : D.IsCompleteExtension S :=
  ⟨hS.isAdmissible, fun a ha ↦
    hS.le_of_ge (hS.isAdmissible.insert_of_isAcceptable ha) (Set.subset_insert a S)
      (Set.mem_insert a S)⟩

/-- Every admissible set `S₀` of any digraph `D` extends to a preferred extension `S ⊇ S₀`. -/
theorem IsAdmissible.exists_isPreferredExtension_superset {D : Digraph V} {S₀ : Set V}
    (hS₀ : D.IsAdmissible S₀) : ∃ S : Set V, S₀ ⊆ S ∧ D.IsPreferredExtension S := by
  have hchain : ∀ c ⊆ Set.ofPred D.IsAdmissible, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ Set.ofPred D.IsAdmissible, ∀ z ∈ c, z ⊆ ub :=
    fun c hc hch _ ↦ ⟨⋃₀ c, isAdmissible_sUnion_of_isChain hc hch, fun _ hz ↦
      Set.subset_sUnion_of_mem hz⟩
  obtain ⟨S, hS₀S, hmax⟩ := zorn_subset_nonempty (Set.ofPred D.IsAdmissible) hchain S₀ hS₀
  exact ⟨S, hS₀S, hmax⟩

/-- Every argumentation framework `D` on an arbitrary vertex type possesses at least one preferred
extension. -/
theorem exists_isPreferredExtension (D : Digraph V) : ∃ S : Set V, D.IsPreferredExtension S := by
  obtain ⟨S, -, hS⟩ := (isAdmissible_empty D).exists_isPreferredExtension_superset
  exact ⟨S, hS⟩

/-- Preferred extensions of `D` are precisely the `⊆`-maximal complete extensions of `D`. -/
theorem isPreferredExtension_iff_maximal_isCompleteExtension {D : Digraph V} {S : Set V} :
    D.IsPreferredExtension S ↔ Maximal D.IsCompleteExtension S := by
  refine ⟨fun hS ↦ ⟨hS.isCompleteExtension, fun T hT hST ↦ hS.le_of_ge hT.isAdmissible hST⟩,
    fun hS ↦ ⟨hS.prop.isAdmissible, fun T hT hST ↦ ?_⟩⟩
  obtain ⟨P, hTP, hP⟩ := hT.exists_isPreferredExtension_superset
  exact hTP.trans (hS.le_of_ge hP.isCompleteExtension (hST.trans hTP))

/-- Digraph isomorphisms preserve and reflect preferred extensions. -/
theorem Iso.isPreferredExtension_image_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {S : Set V} : E.IsPreferredExtension (φ '' S) ↔ D.IsPreferredExtension S := by
  refine ⟨fun ⟨hadm, hmax⟩ ↦ ⟨φ.isAdmissible_image_iff.mp hadm, fun T hT hST ↦ ?_⟩,
    fun ⟨hadm, hmax⟩ ↦ ⟨φ.isAdmissible_image_iff.mpr hadm, fun U hU hSU ↦ ?_⟩⟩
  · exact (Set.image_subset_image_iff φ.injective).mp
      (hmax (φ.isAdmissible_image_iff.mpr hT) (Set.image_mono hST))
  · have hpre : D.IsAdmissible (φ ⁻¹' U) := by
      have himg : φ '' (φ ⁻¹' U) = U := Set.image_preimage_eq U φ.surjective
      exact φ.isAdmissible_image_iff.mp (himg.symm ▸ hU)
    have hsub : φ ⁻¹' U ⊆ S := hmax hpre (Set.image_subset_iff.mp hSU)
    rintro w hw; obtain ⟨v, rfl⟩ := φ.surjective w; exact ⟨v, hsub hw, rfl⟩

/-- A finset `S : Finset V` is a maximum-cardinality admissible finset of `D` if `(S : Set V)` is
admissible and `#T ≤ #S` for every admissible finset `T`. -/
def IsMaximumAdmissible (D : Digraph V) (S : Finset V) : Prop :=
  D.IsAdmissible (S : Set V) ∧ ∀ T : Finset V, D.IsAdmissible (T : Set V) → #T ≤ #S

lemma isMaximumAdmissible_def (D : Digraph V) (S : Finset V) :
    D.IsMaximumAdmissible S =
      (D.IsAdmissible (S : Set V) ∧ ∀ T : Finset V, D.IsAdmissible (T : Set V) → #T ≤ #S) := rfl

@[grind =] theorem isMaximumAdmissible_iff {D : Digraph V} {S : Finset V} :
    D.IsMaximumAdmissible S ↔
      D.IsAdmissible (S : Set V) ∧ ∀ T : Finset V, D.IsAdmissible (T : Set V) → #T ≤ #S := .rfl

/-- Every maximum-cardinality admissible finset is admissible as a set. -/
theorem IsMaximumAdmissible.isAdmissible {D : Digraph V} {S : Finset V}
    (hS : D.IsMaximumAdmissible S) : D.IsAdmissible (S : Set V) := hS.1

/-- Any admissible finset has cardinality at most that of a maximum-cardinality admissible
finset. -/
theorem IsMaximumAdmissible.card_le {D : Digraph V} {S T : Finset V}
    (hS : D.IsMaximumAdmissible S) (hT : D.IsAdmissible (T : Set V)) : #T ≤ #S := hS.2 T hT

/-- Every maximum-cardinality admissible finset of a finite digraph is a preferred extension. -/
theorem IsMaximumAdmissible.isPreferredExtension [Finite V] {D : Digraph V} {S : Finset V}
    (hS : D.IsMaximumAdmissible S) : D.IsPreferredExtension (S : Set V) := by
  classical
  refine ⟨hS.isAdmissible, fun T hT hST ↦ ?_⟩
  let _ := Fintype.ofFinite V
  have hTadm : D.IsAdmissible (T.toFinset : Set V) := by simpa using hT
  have hsub : S ⊆ T.toFinset := by rwa [← Finset.coe_subset, Set.coe_toFinset]
  have heq : S = T.toFinset := Finset.eq_of_subset_of_card_le hsub (hS.card_le hTadm)
  rw [← Set.coe_toFinset T, ← heq]

/-- Every maximum-cardinality admissible finset of a finite digraph is a complete extension. -/
theorem IsMaximumAdmissible.isCompleteExtension [Finite V] {D : Digraph V} {S : Finset V}
    (hS : D.IsMaximumAdmissible S) : D.IsCompleteExtension (S : Set V) :=
  hS.isPreferredExtension.isCompleteExtension

/-- Every argumentation framework `D` on a finite vertex type admits at least one
maximum-cardinality admissible finset. -/
theorem exists_isMaximumAdmissible [Finite V] (D : Digraph V) :
    ∃ S : Finset V, D.IsMaximumAdmissible S := by
  classical
  let _ := Fintype.ofFinite V
  let admFinsets : Finset (Finset V) :=
    Finset.univ.filter fun S : Finset V ↦ D.IsAdmissible (S : Set V)
  have hempty : (∅ : Finset V) ∈ admFinsets := by simp [admFinsets]
  obtain ⟨S, hSmem, hSmax⟩ := Finset.exists_max_image admFinsets Finset.card ⟨∅, hempty⟩
  exact ⟨S, (Finset.mem_filter.mp hSmem).2, fun T hT ↦
    hSmax T (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩)⟩

/-- A set `S : Set V` is a stable extension of `D` if `S` is conflict-free and attacks every
argument `z ∉ S` (`∃ y ∈ S, D.Adj y z`). -/
def IsStableExtension (D : Digraph V) (S : Set V) : Prop :=
  D.IsIndepSet S ∧ ∀ ⦃z : V⦄, z ∉ S → ∃ y ∈ S, D.Adj y z

lemma isStableExtension_def (D : Digraph V) (S : Set V) :
    D.IsStableExtension S = (D.IsIndepSet S ∧ ∀ ⦃z : V⦄, z ∉ S → ∃ y ∈ S, D.Adj y z) := rfl

@[grind =] theorem isStableExtension_iff {D : Digraph V} {S : Set V} :
    D.IsStableExtension S ↔ D.IsIndepSet S ∧ ∀ ⦃z : V⦄, z ∉ S → ∃ y ∈ S, D.Adj y z := .rfl

/-- Stable extensions of `D` coincide with von Neumann kernels (`IsKernelSet`) of `D.reverse`. -/
theorem isStableExtension_iff_isKernelSet_reverse {D : Digraph V} {S : Set V} :
    D.IsStableExtension S ↔ D.reverse.IsKernelSet S := by
  rw [isKernelSet_iff_sdiff, isIndepSet_reverse_iff]; rfl

/-- Every stable extension is conflict-free (`IsIndepSet`). -/
theorem IsStableExtension.isIndepSet {D : Digraph V} {S : Set V} (hS : D.IsStableExtension S) :
    D.IsIndepSet S := hS.1

/-- Every argument outside a stable extension `S` is attacked by some member of `S`. -/
theorem IsStableExtension.exists_adj_of_notMem {D : Digraph V} {S : Set V}
    (hS : D.IsStableExtension S) {z : V} (hz : z ∉ S) : ∃ y ∈ S, D.Adj y z := hS.2 hz

/-- Every stable extension is admissible. -/
theorem IsStableExtension.isAdmissible {D : Digraph V} {S : Set V}
    (hS : D.IsStableExtension S) : D.IsAdmissible S :=
  ⟨hS.isIndepSet, fun _ ha _ hba ↦ hS.exists_adj_of_notMem fun hb ↦ hS.isIndepSet hb ha hba⟩

/-- Every stable extension is a maximal independent set of `D`. -/
theorem IsStableExtension.isMaximalIndepSet {D : Digraph V} {S : Set V}
    (hS : D.IsStableExtension S) : D.IsMaximalIndepSet S := by
  refine ⟨hS.isIndepSet, fun T hT hST z hzT ↦ by_contra fun hzS ↦ ?_⟩
  obtain ⟨y, hy, hyz⟩ := hS.exists_adj_of_notMem hzS
  exact hT (hST hy) hzT hyz

/-- Every stable extension is a preferred extension. -/
theorem IsStableExtension.isPreferredExtension {D : Digraph V} {S : Set V}
    (hS : D.IsStableExtension S) : D.IsPreferredExtension S :=
  ⟨hS.isAdmissible, fun _ hT hST ↦ hS.isMaximalIndepSet.le_of_ge hT.isIndepSet hST⟩

/-- Every stable extension is a complete extension. -/
theorem IsStableExtension.isCompleteExtension {D : Digraph V} {S : Set V}
    (hS : D.IsStableExtension S) : D.IsCompleteExtension S :=
  hS.isPreferredExtension.isCompleteExtension

/-- Digraph isomorphisms preserve and reflect stable extensions. -/
theorem Iso.isStableExtension_image_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {S : Set V} : E.IsStableExtension (φ '' S) ↔ D.IsStableExtension S := by
  refine ⟨fun ⟨hind, habs⟩ ↦ ⟨φ.isIndepSet_image_iff.mp hind, fun z hz ↦ ?_⟩,
    fun ⟨hind, habs⟩ ↦ ⟨φ.isIndepSet_image_iff.mpr hind, fun w hw ↦ ?_⟩⟩
  · have hφz : φ z ∉ φ '' S := fun ⟨u, hu, heq⟩ ↦ hz (φ.injective heq ▸ hu)
    obtain ⟨_, ⟨y, hy, rfl⟩, hadj⟩ := habs hφz
    exact ⟨y, hy, φ.map_rel_iff.mp hadj⟩
  · obtain ⟨z, rfl⟩ := φ.surjective w
    obtain ⟨y, hy, hadj⟩ := habs fun hz ↦ hw ⟨z, hz, rfl⟩
    exact ⟨φ y, ⟨y, hy, rfl⟩, φ.map_rel_iff.mpr hadj⟩

/-- Dung's grounded extension of `D`, defined via Knaster–Tarski as the least fixed point of the
monotone characteristic defense operator `D.defenseOrderHom`. -/
def groundedExtension (D : Digraph V) : Set V := OrderHom.lfp D.defenseOrderHom

lemma groundedExtension_def (D : Digraph V) :
    D.groundedExtension = OrderHom.lfp D.defenseOrderHom := rfl

/-- Predicate asserting that `S` equals the grounded extension of `D`. -/
def IsGroundedExtension (D : Digraph V) (S : Set V) : Prop := S = D.groundedExtension

lemma isGroundedExtension_def (D : Digraph V) (S : Set V) :
    D.IsGroundedExtension S = (S = D.groundedExtension) := rfl

@[simp, grind =] theorem isGroundedExtension_iff {D : Digraph V} {S : Set V} :
    D.IsGroundedExtension S ↔ S = D.groundedExtension := .rfl

/-- The grounded extension is a fixed point of `D.defenseSet`. -/
@[simp] theorem defenseSet_groundedExtension (D : Digraph V) :
    D.defenseSet D.groundedExtension = D.groundedExtension :=
  D.defenseOrderHom.map_lfp

/-- The grounded extension is contained in every pre-fixed point of `D.defenseSet`. -/
theorem groundedExtension_subset_of_defenseSet_subset {D : Digraph V} {S : Set V}
    (hS : D.defenseSet S ⊆ S) : D.groundedExtension ⊆ S :=
  D.defenseOrderHom.lfp_le hS

/-- The grounded extension is contained in every complete extension of `D`. -/
theorem groundedExtension_subset_of_isCompleteExtension {D : Digraph V} {S : Set V}
    (hS : D.IsCompleteExtension S) : D.groundedExtension ⊆ S :=
  D.defenseOrderHom.lfp_le_fixed hS.defenseSet_eq

/-- The grounded extension of `D` is a complete extension of `D`. -/
theorem isCompleteExtension_groundedExtension (D : Digraph V) :
    D.IsCompleteExtension D.groundedExtension := by
  obtain ⟨P, hP⟩ := D.exists_isPreferredExtension
  have hGP : D.groundedExtension ⊆ P :=
    groundedExtension_subset_of_isCompleteExtension hP.isCompleteExtension
  exact isCompleteExtension_iff_isIndepSet_and_defenseSet_eq.mpr
    ⟨IsIndepSet.mono hGP hP.isAdmissible.isIndepSet, D.defenseSet_groundedExtension⟩

/-- The grounded extension of `D` is admissible. -/
theorem isAdmissible_groundedExtension (D : Digraph V) : D.IsAdmissible D.groundedExtension :=
  (isCompleteExtension_groundedExtension D).isAdmissible

/-- The grounded extension is the `⊆`-least complete extension of `D`. -/
theorem isLeast_isCompleteExtension_groundedExtension (D : Digraph V) :
    IsLeast {S : Set V | D.IsCompleteExtension S} D.groundedExtension :=
  ⟨isCompleteExtension_groundedExtension D, fun _ ↦ groundedExtension_subset_of_isCompleteExtension⟩

/-- Every argumentation framework `D` possesses a unique grounded extension. -/
theorem existsUnique_isGroundedExtension (D : Digraph V) : ∃! S : Set V, D.IsGroundedExtension S :=
  ⟨D.groundedExtension, rfl, fun _ h ↦ h⟩

/-- The grounded extension equals the intersection of all complete extensions of `D`. -/
theorem groundedExtension_eq_sInter_isCompleteExtension (D : Digraph V) :
    D.groundedExtension = ⋂₀ {S : Set V | D.IsCompleteExtension S} :=
  Set.Subset.antisymm
    (Set.subset_sInter fun _ hS ↦ groundedExtension_subset_of_isCompleteExtension hS)
    (Set.sInter_subset_of_mem (isCompleteExtension_groundedExtension D))

/-- The grounded extension is contained in the intersection of all preferred extensions of `D`. -/
theorem groundedExtension_subset_sInter_isPreferredExtension (D : Digraph V) :
    D.groundedExtension ⊆ ⋂₀ {S : Set V | D.IsPreferredExtension S} :=
  Set.subset_sInter fun _ hP ↦
    groundedExtension_subset_of_isCompleteExtension hP.isCompleteExtension

/-- The grounded extension of `D` is empty if and only if every argument in `V` is attacked. -/
theorem groundedExtension_eq_empty_iff {D : Digraph V} :
    D.groundedExtension = ∅ ↔ ∀ a : V, ∃ b : V, D.Adj b a := by
  rw [← isCompleteExtension_empty_iff]
  exact ⟨fun h ↦ h ▸ isCompleteExtension_groundedExtension D,
    fun h ↦ Set.eq_empty_of_subset (groundedExtension_subset_of_isCompleteExtension h) rfl⟩

/-- Digraph isomorphisms preserve the grounded extension. -/
theorem Iso.image_groundedExtension {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    φ '' D.groundedExtension = E.groundedExtension := by
  have hcomp : E.IsCompleteExtension (φ '' D.groundedExtension) :=
    φ.isCompleteExtension_image_iff.mpr (isCompleteExtension_groundedExtension D)
  have hcomp' : D.IsCompleteExtension (φ.symm '' E.groundedExtension) :=
    (Iso.isCompleteExtension_image_iff (φ := φ.symm)).mpr (isCompleteExtension_groundedExtension E)
  refine Set.Subset.antisymm ?_ (groundedExtension_subset_of_isCompleteExtension hcomp)
  have hsub := Set.image_mono (f := φ) (groundedExtension_subset_of_isCompleteExtension hcomp')
  exact hsub.trans (φ.toEquiv.image_symm_image E.groundedExtension).subset

/-- On a well-founded argumentation framework (`WellFounded D.Adj`), the grounded extension is a
stable extension. -/
theorem isStableExtension_groundedExtension_of_wellFounded {D : Digraph V} (h : WellFounded D.Adj) :
    D.IsStableExtension D.groundedExtension := by
  refine ⟨(isAdmissible_groundedExtension D).isIndepSet, fun z hz ↦ ?_⟩
  have hor : ∀ x : V, x ∈ D.groundedExtension ∨ ∃ y ∈ D.groundedExtension, D.Adj y x := fun x ↦
    @WellFounded.induction V D.Adj h
      (fun a ↦ a ∈ D.groundedExtension ∨ ∃ y ∈ D.groundedExtension, D.Adj y a) x fun a ih ↦ by
      by_cases hacc : D.IsAcceptable D.groundedExtension a
      · exact .inl (D.defenseSet_groundedExtension ▸ hacc)
      · rw [isAcceptable_iff] at hacc
        push Not at hacc
        obtain ⟨b, hba, hnob⟩ := hacc
        rcases ih b hba with hb | ⟨c, hc, hcb⟩
        · exact .inr ⟨b, hb, hba⟩
        · exact (hnob c hc hcb).elim
  exact (hor z).resolve_left hz

/-- On a well-founded argumentation framework, `D.groundedExtension` is the unique complete
extension. -/
theorem isCompleteExtension_iff_eq_groundedExtension_of_wellFounded {D : Digraph V}
    (h : WellFounded D.Adj) {S : Set V} :
    D.IsCompleteExtension S ↔ S = D.groundedExtension := by
  refine ⟨fun hS ↦ Set.Subset.antisymm ?_ (groundedExtension_subset_of_isCompleteExtension hS),
    fun hS ↦ hS ▸ isCompleteExtension_groundedExtension D⟩
  exact (isStableExtension_groundedExtension_of_wellFounded h).isPreferredExtension.le_of_ge
    hS.isAdmissible (groundedExtension_subset_of_isCompleteExtension hS)

/-- On a well-founded argumentation framework, `D.groundedExtension` is the unique preferred
extension. -/
theorem isPreferredExtension_iff_eq_groundedExtension_of_wellFounded {D : Digraph V}
    (h : WellFounded D.Adj) {S : Set V} :
    D.IsPreferredExtension S ↔ S = D.groundedExtension :=
  ⟨fun hS ↦
    (isCompleteExtension_iff_eq_groundedExtension_of_wellFounded h).mp hS.isCompleteExtension,
   fun hS ↦ hS ▸ (isStableExtension_groundedExtension_of_wellFounded h).isPreferredExtension⟩

/-- On a well-founded argumentation framework, `D.groundedExtension` is the unique stable
extension. -/
theorem isStableExtension_iff_eq_groundedExtension_of_wellFounded {D : Digraph V}
    (h : WellFounded D.Adj) {S : Set V} :
    D.IsStableExtension S ↔ S = D.groundedExtension :=
  ⟨fun hS ↦
    (isCompleteExtension_iff_eq_groundedExtension_of_wellFounded h).mp hS.isCompleteExtension,
   fun hS ↦ hS ▸ isStableExtension_groundedExtension_of_wellFounded h⟩

/-- Every finite acyclic digraph has well-founded adjacency relation `D.Adj`. -/
theorem IsAcyclic.wellFounded_adj [Finite V] {D : Digraph V} (hD : D.IsAcyclic) :
    WellFounded D.Adj := by
  have hwf : WellFounded (TransGen D.Adj) := by
    have _ : Std.Irrefl (TransGen D.Adj) := ⟨hD⟩
    exact Finite.wellFounded_of_trans_of_irrefl (TransGen D.Adj)
  exact Subrelation.wf (fun hadj ↦ TransGen.single hadj) hwf

/-- In a finite acyclic digraph `D`, `D.groundedExtension` is a stable extension (and hence the
unique complete, preferred, and stable extension of `D`). -/
theorem IsAcyclic.isStableExtension_groundedExtension [Finite V] {D : Digraph V}
    (hD : D.IsAcyclic) : D.IsStableExtension D.groundedExtension :=
  isStableExtension_groundedExtension_of_wellFounded hD.wellFounded_adj

end Extensions

/-! ### 4. Symmetric Digraphs and Undirected Conflict Graphs -/

section SymmetricDigraphs
variable {V : Type*}

/-- In a symmetric digraph, admissibility coincides with independence (`IsIndepSet`), since every
member of an independent set counterattacks all of its attackers by symmetry. -/
theorem IsSymmetric.isAdmissible_iff_isIndepSet {D : Digraph V} (hD : D.IsSymmetric) {S : Set V} :
    D.IsAdmissible S ↔ D.IsIndepSet S :=
  ⟨IsAdmissible.isIndepSet, fun hS ↦ ⟨hS, fun a ha _ hba ↦ ⟨a, ha, hD hba⟩⟩⟩

/-- In a symmetric digraph, preferred extensions coincide with maximal independent sets. -/
theorem IsSymmetric.isPreferredExtension_iff_isMaximalIndepSet {D : Digraph V} (hD : D.IsSymmetric)
    {S : Set V} : D.IsPreferredExtension S ↔ D.IsMaximalIndepSet S := by
  simp only [isPreferredExtension_iff, Maximal, isMaximalIndepSet_def,
    hD.isAdmissible_iff_isIndepSet]

/-- In a symmetric digraph, stable extensions coincide with kernels (`IsKernelSet`). -/
theorem IsSymmetric.isStableExtension_iff_isKernelSet {D : Digraph V} (hD : D.IsSymmetric)
    {S : Set V} : D.IsStableExtension S ↔ D.IsKernelSet S := by
  rw [isStableExtension_iff_isKernelSet_reverse, isSymmetric_iff_reverse_eq.mp hD]

/-- In a symmetric loopless digraph, stable extensions coincide with maximal independent sets. -/
theorem IsSymmetric.isStableExtension_iff_isMaximalIndepSet {D : Digraph V} (hD : D.IsSymmetric)
    (hloop : D.IsLoopless) {S : Set V} : D.IsStableExtension S ↔ D.IsMaximalIndepSet S := by
  refine ⟨IsStableExtension.isMaximalIndepSet, fun hS ↦ ⟨hS.isIndepSet, fun z hz ↦ ?_⟩⟩
  have hnot : ¬ D.IsIndepSet (insert z S) := (isMaximalIndepSet_iff_insert.mp hS).2 z hz
  rw [isIndepSet_insert_iff] at hnot; push Not at hnot
  obtain ⟨y, hy, hzy_imp⟩ := hnot (hloop z) hS.isIndepSet
  by_cases hzy : D.Adj z y
  · exact ⟨y, hy, hD hzy⟩
  · exact ⟨y, hy, hzy_imp hzy⟩

/-- In a symmetric loopless digraph, every maximal independent set is a complete extension. -/
theorem IsSymmetric.isCompleteExtension_of_isMaximalIndepSet {D : Digraph V} (hD : D.IsSymmetric)
    (hloop : D.IsLoopless) {S : Set V} (hS : D.IsMaximalIndepSet S) :
    D.IsCompleteExtension S :=
  ((hD.isStableExtension_iff_isMaximalIndepSet hloop).mpr hS).isCompleteExtension

end SymmetricDigraphs
end Digraph

namespace SimpleGraph
section ConflictGraphSemantics
variable {V : Type*}

/-- Independence in the bidirected digraph `G.toDigraph` coincides with independence in `G`. -/
@[simp] theorem isIndepSet_toDigraph_iff {G : SimpleGraph V} {S : Set V} :
    G.toDigraph.IsIndepSet S ↔ G.IsIndepSet S := by
  rw [(G.isLoopless_toDigraph).isIndepSet_iff_toSimpleGraphInclusive,
    G.toSimpleGraphInclusive_toDigraph]

/-- Characterization of acceptability in `G.toDigraph` in terms of undirected adjacency `G.Adj`. -/
theorem isAcceptable_toDigraph_iff {G : SimpleGraph V} {S : Set V} {a : V} :
    G.toDigraph.IsAcceptable S a ↔ ∀ ⦃b : V⦄, G.Adj b a → ∃ c ∈ S, G.Adj c b := .rfl

/-- On an undirected conflict graph `G`, admissible sets of `G.toDigraph` are precisely the
independent sets of `G`. -/
@[simp] theorem isAdmissible_toDigraph_iff {G : SimpleGraph V} {S : Set V} :
    G.toDigraph.IsAdmissible S ↔ G.IsIndepSet S :=
  (G.isSymmetric_toDigraph).isAdmissible_iff_isIndepSet.trans isIndepSet_toDigraph_iff

/-- Maximal independent sets of `G.toDigraph` coincide with `⊆`-maximal independent sets of `G`. -/
@[simp] theorem isMaximalIndepSet_toDigraph_iff {G : SimpleGraph V} {S : Set V} :
    G.toDigraph.IsMaximalIndepSet S ↔ Maximal G.IsIndepSet S := by
  simp only [Digraph.isMaximalIndepSet_def, Maximal, isIndepSet_toDigraph_iff]

/-- Preferred extensions of `G.toDigraph` are precisely the maximal independent sets of `G`. -/
@[simp] theorem isPreferredExtension_toDigraph_iff {G : SimpleGraph V} {S : Set V} :
    G.toDigraph.IsPreferredExtension S ↔ Maximal G.IsIndepSet S :=
  (G.isSymmetric_toDigraph).isPreferredExtension_iff_isMaximalIndepSet.trans
    isMaximalIndepSet_toDigraph_iff

/-- Stable extensions of `G.toDigraph` are precisely the maximal independent sets of `G`. -/
@[simp] theorem isStableExtension_toDigraph_iff {G : SimpleGraph V} {S : Set V} :
    G.toDigraph.IsStableExtension S ↔ Maximal G.IsIndepSet S :=
  ((G.isSymmetric_toDigraph).isStableExtension_iff_isMaximalIndepSet
    G.isLoopless_toDigraph).trans isMaximalIndepSet_toDigraph_iff

/-- Stable and preferred semantics coincide on every undirected conflict graph `G.toDigraph`. -/
theorem isStableExtension_toDigraph_iff_isPreferredExtension {G : SimpleGraph V} {S : Set V} :
    G.toDigraph.IsStableExtension S ↔ G.toDigraph.IsPreferredExtension S := by
  rw [isStableExtension_toDigraph_iff, isPreferredExtension_toDigraph_iff]

/-- Every maximal independent set of `G` is a complete extension of `G.toDigraph`. -/
theorem isCompleteExtension_toDigraph_of_maximal_isIndepSet {G : SimpleGraph V} {S : Set V}
    (hS : Maximal G.IsIndepSet S) : G.toDigraph.IsCompleteExtension S :=
  (isStableExtension_toDigraph_iff.mpr hS).isCompleteExtension

/-- Characterization of complete extensions of `G.toDigraph` in terms of `G.IsIndepSet` and
two-step undirected defense. -/
theorem isCompleteExtension_toDigraph_iff {G : SimpleGraph V} {S : Set V} :
    G.toDigraph.IsCompleteExtension S ↔
      G.IsIndepSet S ∧ ∀ ⦃a : V⦄, (∀ ⦃b : V⦄, G.Adj b a → ∃ c ∈ S, G.Adj c b) → a ∈ S := by
  rw [Digraph.isCompleteExtension_iff, isAdmissible_toDigraph_iff]; rfl

/-- On a finite simple graph `G`, maximum-cardinality admissible finsets of `G.toDigraph` are
precisely the maximum independent sets (`IsMaximumIndepSet`) of `G`. -/
@[simp] theorem isMaximumAdmissible_toDigraph_iff [Finite V] {G : SimpleGraph V} {S : Finset V} :
    G.toDigraph.IsMaximumAdmissible S ↔ G.IsMaximumIndepSet S := by
  simp only [Digraph.isMaximumAdmissible_iff, isMaximumIndepSet_iff, isAdmissible_toDigraph_iff]

/-- Every maximum independent set of a finite simple graph `G` is a stable extension of
`G.toDigraph`. -/
theorem IsMaximumIndepSet.isStableExtension_toDigraph [Finite V] {G : SimpleGraph V} {S : Finset V}
    (hS : G.IsMaximumIndepSet S) : G.toDigraph.IsStableExtension (S : Set V) :=
  isStableExtension_toDigraph_iff.mpr (hS.isMaximalIndepSet S)

/-- Every maximum independent set of a finite simple graph `G` is a preferred extension of
`G.toDigraph`. -/
theorem IsMaximumIndepSet.isPreferredExtension_toDigraph [Finite V] {G : SimpleGraph V}
    {S : Finset V} (hS : G.IsMaximumIndepSet S) : G.toDigraph.IsPreferredExtension (S : Set V) :=
  isPreferredExtension_toDigraph_iff.mpr (hS.isMaximalIndepSet S)

/-- Every maximum independent set of a finite simple graph `G` is a complete extension of
`G.toDigraph`. -/
theorem IsMaximumIndepSet.isCompleteExtension_toDigraph [Finite V] {G : SimpleGraph V}
    {S : Finset V} (hS : G.IsMaximumIndepSet S) : G.toDigraph.IsCompleteExtension (S : Set V) :=
  hS.isStableExtension_toDigraph.isCompleteExtension

end ConflictGraphSemantics
end SimpleGraph

namespace Digraph

/-! ### 5. Finite Benchmark and Sharpness Witnesses -/

section Witnesses

/-- On the directed `3`-cycle `cycTournamentFinThree` (`0 → 1 → 2 → 0`), `∅` is the unique
admissible set. -/
theorem cycTournamentFinThree_isAdmissible_iff {S : Set (Fin 3)} :
    cycTournamentFinThree.IsAdmissible S ↔ S = ∅ := by
  refine ⟨fun hS ↦ Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_,
    fun h ↦ h ▸ isAdmissible_empty _⟩
  have hsub : S.Subsingleton :=
    (isTournament_cycTournamentFinThree.isIndepSet_iff_subsingleton).mp hS.isIndepSet
  fin_cases v
  · have h20 : cycTournamentFinThree.Adj 2 0 := by rw [cycTournamentFinThree_adj]; simp
    obtain ⟨c, hc, hc2⟩ := hS.isAcceptable hv h20
    rw [hsub hc hv, cycTournamentFinThree_adj] at hc2; simp at hc2
  · have h01 : cycTournamentFinThree.Adj 0 1 := by rw [cycTournamentFinThree_adj]; simp
    obtain ⟨c, hc, hc0⟩ := hS.isAcceptable hv h01
    rw [hsub hc hv, cycTournamentFinThree_adj] at hc0; simp at hc0
  · have h12 : cycTournamentFinThree.Adj 1 2 := by rw [cycTournamentFinThree_adj]; simp
    obtain ⟨c, hc, hc1⟩ := hS.isAcceptable hv h12
    rw [hsub hc hv, cycTournamentFinThree_adj] at hc1; simp at hc1

/-- The grounded extension of `cycTournamentFinThree` is `∅`. -/
theorem cycTournamentFinThree_groundedExtension : cycTournamentFinThree.groundedExtension = ∅ :=
  cycTournamentFinThree_isAdmissible_iff.mp (isAdmissible_groundedExtension _)

/-- The empty set `∅` is the unique complete extension of `cycTournamentFinThree`. -/
theorem cycTournamentFinThree_isCompleteExtension_iff {S : Set (Fin 3)} :
    cycTournamentFinThree.IsCompleteExtension S ↔ S = ∅ :=
  ⟨fun hS ↦ cycTournamentFinThree_isAdmissible_iff.mp hS.isAdmissible,
   fun h ↦ h ▸ cycTournamentFinThree_groundedExtension ▸ isCompleteExtension_groundedExtension _⟩

/-- The empty set `∅` is the unique preferred extension of `cycTournamentFinThree`. -/
theorem cycTournamentFinThree_isPreferredExtension_iff {S : Set (Fin 3)} :
    cycTournamentFinThree.IsPreferredExtension S ↔ S = ∅ :=
  ⟨fun hS ↦ cycTournamentFinThree_isAdmissible_iff.mp hS.isAdmissible,
   fun h ↦ h ▸ ⟨isAdmissible_empty _, fun _ hT _ ↦
     (cycTournamentFinThree_isAdmissible_iff.mp hT).le⟩⟩

/-- The directed `3`-cycle `cycTournamentFinThree` admits no stable extension. -/
theorem not_exists_isStableExtension_cycTournamentFinThree :
    ¬ ∃ S : Set (Fin 3), cycTournamentFinThree.IsStableExtension S := by
  rintro ⟨S, hS⟩
  have hS0 : S = ∅ := cycTournamentFinThree_isAdmissible_iff.mp hS.isAdmissible
  subst hS0
  obtain ⟨_, hy, -⟩ := hS.exists_adj_of_notMem (Set.notMem_empty (0 : Fin 3)); exact hy

/-- On the symmetric conflict graph `(⊤ : SimpleGraph (Fin 2)).toDigraph` (`0 ↔ 1`), `∅` is a
complete extension. -/
theorem isCompleteExtension_empty_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).toDigraph.IsCompleteExtension ∅ := by
  rw [isCompleteExtension_empty_iff]; intro a; fin_cases a
  · exact ⟨1, Fin.zero_ne_one.symm⟩
  · exact ⟨0, Fin.zero_ne_one⟩

/-- The grounded extension of `(⊤ : SimpleGraph (Fin 2)).toDigraph` is `∅`. -/
theorem groundedExtension_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).toDigraph.groundedExtension = ∅ :=
  Set.eq_empty_of_subset
    (groundedExtension_subset_of_isCompleteExtension isCompleteExtension_empty_top_fin_two) rfl

/-- Each singleton `{i}` (`i : Fin 2`) is a maximum-cardinality admissible finset of
`(⊤ : SimpleGraph (Fin 2)).toDigraph`. -/
theorem isMaximumAdmissible_singleton_top_fin_two (i : Fin 2) :
    (⊤ : SimpleGraph (Fin 2)).toDigraph.IsMaximumAdmissible {i} := by
  rw [SimpleGraph.isMaximumAdmissible_toDigraph_iff, SimpleGraph.isMaximumIndepSet_iff]
  refine ⟨by simp, fun t ht ↦ ?_⟩
  rw [Finset.card_singleton]
  exact Finset.card_le_one.mpr fun x hx y hy ↦ by_contra fun hne ↦ ht hx hy hne hne

/-- Each singleton `{i}` (`i : Fin 2`) is a stable extension of
`(⊤ : SimpleGraph (Fin 2)).toDigraph`. -/
theorem isStableExtension_singleton_top_fin_two (i : Fin 2) :
    (⊤ : SimpleGraph (Fin 2)).toDigraph.IsStableExtension {i} := by
  have hmax : (⊤ : SimpleGraph (Fin 2)).IsMaximumIndepSet {i} :=
    SimpleGraph.isMaximumAdmissible_toDigraph_iff.mp (isMaximumAdmissible_singleton_top_fin_two i)
  simpa using hmax.isStableExtension_toDigraph

/-- On `(⊤ : SimpleGraph (Fin 2)).toDigraph`, `∅` is complete yet not a preferred extension. -/
theorem not_isPreferredExtension_empty_top_fin_two :
    ¬ (⊤ : SimpleGraph (Fin 2)).toDigraph.IsPreferredExtension ∅ := fun hpref ↦
  hpref.le_of_ge (isStableExtension_singleton_top_fin_two 0).isAdmissible
    (Set.empty_subset _) (Set.mem_singleton 0)

/-- On `(⊤ : SimpleGraph (Fin 2)).toDigraph`, `∅` is complete yet not a stable extension. -/
theorem not_isStableExtension_empty_top_fin_two :
    ¬ (⊤ : SimpleGraph (Fin 2)).toDigraph.IsStableExtension ∅ :=
  fun hst ↦ not_isPreferredExtension_empty_top_fin_two hst.isPreferredExtension

/-- Sharpness of `IsLoopless` in `IsSymmetric.isStableExtension_iff_isMaximalIndepSet`: on the
single-vertex looped digraph `⊤ : Digraph (Fin 1)`, `∅` is a maximal independent set (and preferred
extension) of a symmetric digraph, yet not a stable extension. -/
theorem exists_fin_one_isSymmetric_isMaximalIndepSet_not_isStableExtension :
    ∃ D : Digraph (Fin 1), D.IsSymmetric ∧ D.IsMaximalIndepSet ∅ ∧ ¬ D.IsStableExtension ∅ := by
  refine ⟨⊤, isSymmetric_top, ⟨isIndepSet_empty _, fun T hT _ x hx ↦ (hT hx hx trivial).elim⟩,
    fun hst ↦ ?_⟩
  obtain ⟨_, hy, -⟩ := hst.exists_adj_of_notMem (Set.notMem_empty (0 : Fin 1)); exact hy

/-- The asymmetric three-argument reinstatement chain `0 → 1 → 2` on `Fin 3`. -/
def attackChainFinThree : Digraph (Fin 3) where Adj u v := u.val + 1 = v.val

lemma attackChainFinThree_def : attackChainFinThree = ⟨fun u v ↦ u.val + 1 = v.val⟩ := rfl

/-- Decidable adjacency relation on `attackChainFinThree`. -/
local instance instDecidableRelAttackChainFinThreeAdj : DecidableRel attackChainFinThree.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.val + 1 = v.val))

@[simp, grind =] theorem attackChainFinThree_adj (u v : Fin 3) :
    attackChainFinThree.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) := by
  fin_cases u <;> fin_cases v <;> decide

/-- `attackChainFinThree` is an oriented (asymmetric) digraph. -/
theorem isOriented_attackChainFinThree : attackChainFinThree.IsOriented := by
  intro u v; fin_cases u <;> fin_cases v <;> decide

/-- `attackChainFinThree` is not symmetric (`0 → 1` without `1 → 0`). -/
theorem not_isSymmetric_attackChainFinThree : ¬ attackChainFinThree.IsSymmetric := by
  intro hsymm
  have h10 : attackChainFinThree.Adj 1 0 := hsymm (u := 0) (v := 1) (by decide)
  revert h10; decide

/-- `attackChainFinThree` is acyclic. -/
theorem isAcyclic_attackChainFinThree : attackChainFinThree.IsAcyclic := by
  have hlt : ∀ {u v : Fin 3}, TransGen attackChainFinThree.Adj u v → u.val < v.val := by
    intro u v h; induction h with
    | single huv => have h' : _ + 1 = _ := huv; omega
    | tail _ hwx ih => have h' : _ + 1 = _ := hwx; omega
  exact fun v hvv ↦ Nat.lt_irrefl v.val (hlt hvv)

/-- `{0, 2}` is a stable extension of `attackChainFinThree` (`0` attacks `1`, reinstating `2`). -/
theorem isStableExtension_attackChainFinThree :
    attackChainFinThree.IsStableExtension ({0, 2} : Set (Fin 3)) := by
  refine ⟨fun u hu v hv huv ↦ ?_, fun z hz ↦ ?_⟩
  · rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> revert huv <;> decide
  · fin_cases z
    · exact (hz (.inl rfl)).elim
    · exact ⟨0, .inl rfl, by decide⟩
    · exact (hz (.inr rfl)).elim

/-- `{0, 2}` is the grounded extension of `attackChainFinThree`. -/
theorem attackChainFinThree_groundedExtension :
    attackChainFinThree.groundedExtension = {0, 2} :=
  ((isStableExtension_iff_eq_groundedExtension_of_wellFounded
    isAcyclic_attackChainFinThree.wellFounded_adj).mp isStableExtension_attackChainFinThree).symm

/-- `{0, 2}` is the unique complete extension of `attackChainFinThree`. -/
theorem attackChainFinThree_isCompleteExtension_iff {S : Set (Fin 3)} :
    attackChainFinThree.IsCompleteExtension S ↔ S = {0, 2} := by
  rw [isCompleteExtension_iff_eq_groundedExtension_of_wellFounded
    isAcyclic_attackChainFinThree.wellFounded_adj, attackChainFinThree_groundedExtension]

/-- `{0, 2}` is the unique preferred extension of `attackChainFinThree`. -/
theorem attackChainFinThree_isPreferredExtension_iff {S : Set (Fin 3)} :
    attackChainFinThree.IsPreferredExtension S ↔ S = {0, 2} := by
  rw [isPreferredExtension_iff_eq_groundedExtension_of_wellFounded
    isAcyclic_attackChainFinThree.wellFounded_adj, attackChainFinThree_groundedExtension]

/-- `{0, 2}` is the unique stable extension of `attackChainFinThree`. -/
theorem attackChainFinThree_isStableExtension_iff {S : Set (Fin 3)} :
    attackChainFinThree.IsStableExtension S ↔ S = {0, 2} := by
  rw [isStableExtension_iff_eq_groundedExtension_of_wellFounded
    isAcyclic_attackChainFinThree.wellFounded_adj, attackChainFinThree_groundedExtension]

/-- In `attackChainFinThree`, `{2}` is conflict-free yet not admissible, separating `IsIndepSet`
from `IsAdmissible` on asymmetric digraphs. -/
theorem not_isAdmissible_singleton_two_attackChainFinThree :
    attackChainFinThree.IsIndepSet ({2} : Set (Fin 3)) ∧
      ¬ attackChainFinThree.IsAdmissible ({2} : Set (Fin 3)) := by
  refine ⟨isIndepSet_singleton_iff.mpr (by decide), fun hadm ↦ ?_⟩
  obtain ⟨c, hc, hc1⟩ := hadm.isAcceptable (Set.mem_singleton 2) (b := 1) (by decide)
  rw [Set.mem_singleton_iff] at hc; subst hc; revert hc1; decide

end Witnesses
end Digraph

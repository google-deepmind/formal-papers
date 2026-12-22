module

public import PaperLib.Combinatorics.Hypergraph.MultiHypergraph
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Order.Lattice.Submodular

/-!
# Spanning Hypertrees and Kálmán's Polymatroidal Characterization

This module develops Kálmán's spanning hypertrees and their polymatroidal characterization for
edge-indexed finite multi-hypergraphs `MultiHypergraph V E`. Projecting spanning trees of the
bipartite Levi incidence graph `MultiHypergraph.leviGraph` onto their hyperedge-degree profiles
minus `1` yields the integer bases of an integer polymatroid governed by the submodular
union-neighborhood cardinality function `MultiHypergraph.edgeUnionCard`.

## Main declarations

- `MultiHypergraph.trimmedEdgeDeg`, `MultiHypergraph.IsSpanningTreeOfLevi`,
  `MultiHypergraph.IsHypertree`, `MultiHypergraph.hypertrees`: trimmed hyperedge-degree vectors,
  spanning trees of the Levi graph, spanning hypertrees, and the finset of spanning hypertrees.
- `MultiHypergraph.edgeUnionCard`, `MultiHypergraph.edgeUnionCard_empty`,
  `MultiHypergraph.edgeUnionCard_singleton`, `MultiHypergraph.edgeUnionCard_eq_card_biUnion`,
  `MultiHypergraph.edgeUnionCard_mono`, `MultiHypergraph.edgeUnionCard_inter_add_union_le`,
  `MultiHypergraph.isSubmodular_edgeUnionCard`, `MultiHypergraph.isTight_union_of_inter_nonempty`:
  union-neighborhood cardinalities, submodularity (`TauCeti.IsSubmodular`), and union closure of
  tight edge subsets with intersecting vertex neighborhoods.
- `MultiHypergraph.isHypertree_iff_polymatroid`: Kálmán's polymatroidal characterization of
  spanning hypertrees.
- `MultiHypergraph.completeTwoThree`, `MultiHypergraph.hypertrees_completeTwoThree_spec`:
  complete `2 × 3` multi-hypergraph `K_{2, 3}` and `[Nontrivial]` positive and negative witnesses
  for `IsSpanningTreeOfLevi` and `IsHypertree`.

## References

* Xiaxia Guan, Xian'an Jin, Tianlong Ma, *A direct and elementary proof of the well-definedness
  of the interior and exterior polynomials of hypergraphs*, arXiv:2201.12496 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace MultiHypergraph

/-! ### Spanning hypertrees of the Levi incidence graph -/

section Defs
variable {V E : Type*}

/-- The *trimmed hyperedge-degree vector* `f_T : E → ℕ` of a spanning subgraph
`T : SimpleGraph (H.verts ⊕ H.edges)`, assigning `(T.neighborSet (Sum.inr ⟨e, he⟩)).ncard - 1`
to each `e ∈ H.edges` and `0` to `e ∉ H.edges`. -/
noncomputable def trimmedEdgeDeg (H : MultiHypergraph V E)
    (T : SimpleGraph (H.verts ⊕ H.edges)) (e : E) : ℕ :=
  @dite _ (e ∈ H.edges) (Classical.dec _)
    (fun he ↦ (T.neighborSet (Sum.inr ⟨e, he⟩)).ncard - 1) (fun _ ↦ 0)

/-- Definitional unfolding of `H.trimmedEdgeDeg T e`. -/
lemma trimmedEdgeDeg_def (H : MultiHypergraph V E)
    (T : SimpleGraph (H.verts ⊕ H.edges)) (e : E) :
    H.trimmedEdgeDeg T e = @dite _ (e ∈ H.edges) (Classical.dec _)
      (fun he ↦ (T.neighborSet (Sum.inr ⟨e, he⟩)).ncard - 1) (fun _ ↦ 0) := rfl

/-- On an active hyperedge `e ∈ H.edges`, `H.trimmedEdgeDeg T e` equals
`(T.neighborSet (Sum.inr ⟨e, he⟩)).ncard - 1`. -/
lemma trimmedEdgeDeg_of_mem {H : MultiHypergraph V E} {T : SimpleGraph (H.verts ⊕ H.edges)}
    {e : E} (he : e ∈ H.edges) :
    H.trimmedEdgeDeg T e = (T.neighborSet (Sum.inr ⟨e, he⟩)).ncard - 1 := by
  rw [trimmedEdgeDeg_def]; split_ifs; rfl

/-- Outside `H.edges`, `H.trimmedEdgeDeg T e` vanishes. -/
@[simp, grind =] lemma trimmedEdgeDeg_of_notMem {H : MultiHypergraph V E}
    {T : SimpleGraph (H.verts ⊕ H.edges)} {e : E} (he : e ∉ H.edges) :
    H.trimmedEdgeDeg T e = 0 := by rw [trimmedEdgeDeg_def]; split_ifs; rfl

/-- `T` is a *spanning tree of the Levi incidence graph* of `H` if `T ≤ H.leviGraph` and
`T.IsTree`. -/
def IsSpanningTreeOfLevi (H : MultiHypergraph V E) (T : SimpleGraph (H.verts ⊕ H.edges)) : Prop :=
  T ≤ H.leviGraph ∧ T.IsTree

/-- Definitional unfolding of `H.IsSpanningTreeOfLevi T`. -/
lemma isSpanningTreeOfLevi_def (H : MultiHypergraph V E) (T : SimpleGraph (H.verts ⊕ H.edges)) :
    H.IsSpanningTreeOfLevi T ↔ T ≤ H.leviGraph ∧ T.IsTree := Iff.rfl

/-- Characterization of `H.IsSpanningTreeOfLevi T` as `T ≤ H.leviGraph ∧ T.IsTree`. -/
@[simp, grind =] lemma isSpanningTreeOfLevi_iff {H : MultiHypergraph V E}
    {T : SimpleGraph (H.verts ⊕ H.edges)} :
    H.IsSpanningTreeOfLevi T ↔ T ≤ H.leviGraph ∧ T.IsTree := Iff.rfl

/-- A function `f : E → ℕ` is a *spanning hypertree* of `H` if `f = H.trimmedEdgeDeg T` for some
spanning tree `T` of `H.leviGraph`. -/
def IsHypertree (H : MultiHypergraph V E) (f : E → ℕ) : Prop :=
  ∃ T : SimpleGraph (H.verts ⊕ H.edges), H.IsSpanningTreeOfLevi T ∧ H.trimmedEdgeDeg T = f

/-- Definitional unfolding of `H.IsHypertree f`. -/
lemma isHypertree_def (H : MultiHypergraph V E) (f : E → ℕ) : H.IsHypertree f ↔
    ∃ T : SimpleGraph (H.verts ⊕ H.edges), H.IsSpanningTreeOfLevi T ∧ H.trimmedEdgeDeg T = f :=
  Iff.rfl

private lemma ncard_neighborSet_inr_le_card_verts {H : MultiHypergraph V E}
    {T : SimpleGraph (H.verts ⊕ H.edges)} (hT_le : T ≤ H.leviGraph) (e : H.edges) :
    (T.neighborSet (Sum.inr e)).ncard ≤ #H.verts :=
  (Set.ncard_le_ncard (SimpleGraph.neighborSet_mono hT_le _) (Set.toFinite _)).trans
    ((H.ncard_neighborSet_leviGraph_inr e).trans_le (Finset.card_le_card
        (H.inc_subset_verts e.property)))

private lemma one_le_ncard_neighborSet_inr_of_nonempty {H : MultiHypergraph V E}
    {T : SimpleGraph (H.verts ⊕ H.edges)} (hT_tree : T.IsTree) (hV : H.verts.Nonempty)
    (e : H.edges) : 1 ≤ (T.neighborSet (Sum.inr e)).ncard := by
  rcases hV with ⟨v₀, hv₀⟩
  rcases hT_tree.connected (Sum.inr e) (Sum.inl ⟨v₀, hv₀⟩) with ⟨w⟩
  exact (Set.ncard_pos (Set.toFinite _)).mpr
    ⟨w.snd, w.adj_snd (SimpleGraph.Walk.not_nil_of_ne (by simp))⟩

/-- Every spanning hypertree `f` of `H` vanishes outside `H.edges`. -/
theorem IsHypertree.apply_eq_zero_of_notMem {H : MultiHypergraph V E} {f : E → ℕ}
    (hf : H.IsHypertree f) {e : E} (he : e ∉ H.edges) : f e = 0 := by
  rcases hf with ⟨T, _, rfl⟩; exact trimmedEdgeDeg_of_notMem he

/-- Every spanning hypertree `f` of `H` takes values at most `#H.verts`. -/
theorem IsHypertree.apply_le_card_verts {H : MultiHypergraph V E} {f : E → ℕ}
    (hf : H.IsHypertree f) (e : E) : f e ≤ #H.verts := by
  rcases hf with ⟨T, ⟨hT_le, _⟩, rfl⟩
  by_cases he : e ∈ H.edges
  · rw [trimmedEdgeDeg_of_mem he]; have := ncard_neighborSet_inr_le_card_verts hT_le ⟨e, he⟩; omega
  · simp [he]

/-- When `H.verts` is nonempty, every spanning hypertree `f` of `H` satisfies `f e < #H.verts` for
every `e : E`. -/
theorem IsHypertree.apply_lt_card_verts {H : MultiHypergraph V E} {f : E → ℕ}
    (hf : H.IsHypertree f) {e : E} (hV : H.verts.Nonempty) : f e < #H.verts := by
  rcases hf with ⟨T, ⟨hT_le, hT_tree⟩, rfl⟩
  by_cases he : e ∈ H.edges
  · rw [trimmedEdgeDeg_of_mem he]; have := ncard_neighborSet_inr_le_card_verts hT_le ⟨e, he⟩
    have := one_le_ncard_neighborSet_inr_of_nonempty hT_tree hV ⟨e, he⟩; omega
  · rw [trimmedEdgeDeg_of_notMem he]; exact Finset.card_pos.mpr hV

/-- When `H.verts = ∅`, every spanning hypertree `f` of `H` is identically `0`. -/
theorem IsHypertree.eq_zero_of_verts_eq_empty {H : MultiHypergraph V E} {f : E → ℕ}
    (hf : H.IsHypertree f) (hV : H.verts = ∅) : f = 0 := by
  ext e; have hle := hf.apply_le_card_verts e; rw [hV, Finset.card_empty] at hle
  exact Nat.eq_zero_of_le_zero hle

/-- The finite set `B_H` of all spanning hypertrees of `H`. -/
noncomputable def hypertrees (H : MultiHypergraph V E) : Finset (E → ℕ) :=
  let extFun : (H.edges → ℕ) → E → ℕ := fun g e ↦
    @dite _ (e ∈ H.edges) (Classical.dec _) (fun he ↦ g ⟨e, he⟩) (fun _ ↦ 0)
  have hext_inj : Function.Injective extFun := fun g₁ g₂ h ↦ by
    ext ⟨e, he⟩; have heq := congrFun h e; dsimp only [extFun] at heq; split_ifs at heq; exact heq
  let box : Finset (H.edges → ℕ) := @Fintype.piFinset H.edges (Classical.decEq H.edges) _
    (fun _ ↦ ℕ) (fun _ ↦ Finset.range (#H.verts + 1))
  @Finset.filter (E → ℕ) H.IsHypertree (Classical.decPred _) (box.map ⟨extFun, hext_inj⟩)

/-- Definitional unfolding of `H.hypertrees`. -/
lemma hypertrees_def (H : MultiHypergraph V E) : H.hypertrees =
    let extFun : (H.edges → ℕ) → E → ℕ := fun g e ↦
      @dite _ (e ∈ H.edges) (Classical.dec _) (fun he ↦ g ⟨e, he⟩) (fun _ ↦ 0)
    let box : Finset (H.edges → ℕ) := @Fintype.piFinset H.edges (Classical.decEq H.edges) _
      (fun _ ↦ ℕ) (fun _ ↦ Finset.range (#H.verts + 1))
    @Finset.filter (E → ℕ) H.IsHypertree (Classical.decPred _)
      (box.map ⟨extFun, fun g₁ g₂ h ↦ by
        ext ⟨e, he⟩; have heq := congrFun h e; dsimp only [extFun] at heq; split_ifs at heq
        exact heq⟩) := rfl

/-- Membership characterization of `H.hypertrees`. -/
@[simp, grind =] theorem mem_hypertrees_iff {H : MultiHypergraph V E} {f : E → ℕ} :
    f ∈ H.hypertrees ↔ H.IsHypertree f := by
  rw [hypertrees_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  refine ⟨fun h ↦ h.2, fun hf ↦ ⟨Finset.mem_map.mpr ⟨fun e ↦ f e.val, ?_, ?_⟩, hf⟩⟩
  · rw [@Fintype.mem_piFinset H.edges (Classical.decEq H.edges)]
    exact fun e ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hf.apply_le_card_verts e.val))
  · ext e; change @dite _ (e ∈ H.edges) (Classical.dec _) (fun he ↦ f e) (fun _ ↦ 0) = f e
    split_ifs with he <;> [rfl; exact (hf.apply_eq_zero_of_notMem he).symm]

/-- The set `{f : E → ℕ | H.IsHypertree f}` of spanning hypertrees of `H` is finite. -/
theorem finite_setOf_isHypertree (H : MultiHypergraph V E) :
    {f : E → ℕ | H.IsHypertree f}.Finite :=
  H.hypertrees.finite_toSet.subset fun _ hf ↦ by simpa using hf

end Defs

/-! ### Kálmán's polymatroidal characterization of spanning hypertrees -/

section Polymatroid
variable {V E : Type*}

/-- The *union-neighborhood cardinality* `|⋃_{e ∈ S} ψ_H(e)|` of a finite hyperedge subset
`S : Finset E` in `H`. -/
noncomputable def edgeUnionCard (H : MultiHypergraph V E) (S : Finset E) : ℕ :=
  #(@Finset.biUnion E V (Classical.decEq V) S H.inc)

/-- Definitional unfolding of `H.edgeUnionCard S`. -/
lemma edgeUnionCard_def (H : MultiHypergraph V E) (S : Finset E) :
    H.edgeUnionCard S = #(@Finset.biUnion E V (Classical.decEq V) S H.inc) := rfl

/-- Explicit `[DecidableEq V]` evaluation of `H.edgeUnionCard S` as `#(S.biUnion H.inc)`. -/
@[simp, grind =] theorem edgeUnionCard_eq_card_biUnion [DecidableEq V] (H : MultiHypergraph V E)
    (S : Finset E) : H.edgeUnionCard S = #(S.biUnion H.inc) := by
  rw [edgeUnionCard_def, Subsingleton.elim (Classical.decEq V) inferInstance]

/-- The union-neighborhood cardinality of the empty hyperedge set is `0`. -/
@[simp, grind =] theorem edgeUnionCard_empty (H : MultiHypergraph V E) :
    H.edgeUnionCard ∅ = 0 := by
  classical rw [edgeUnionCard_eq_card_biUnion, Finset.biUnion_empty, Finset.card_empty]

/-- The union-neighborhood cardinality of a singleton `{e}` is `#(H.inc e)`. -/
@[simp, grind =] theorem edgeUnionCard_singleton (H : MultiHypergraph V E) (e : E) :
    H.edgeUnionCard {e} = #(H.inc e) := by
  classical rw [edgeUnionCard_eq_card_biUnion, Finset.singleton_biUnion]

/-- The union-neighborhood cardinality function `H.edgeUnionCard` is monotone under subset
inclusion. -/
theorem edgeUnionCard_mono (H : MultiHypergraph V E) : Monotone H.edgeUnionCard := by
  classical
  intro S₁ S₂ hsub; rw [edgeUnionCard_eq_card_biUnion, edgeUnionCard_eq_card_biUnion]
  exact Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left H.inc hsub)

end Polymatroid

section PolymatroidSubmodular
variable {V E : Type*} [DecidableEq E]

/-- **Submodular inequality for union-neighborhood cardinalities.** For all `S₁, S₂ : Finset E`,
`H.edgeUnionCard (S₁ ∩ S₂) + H.edgeUnionCard (S₁ ∪ S₂) ≤
  H.edgeUnionCard S₁ + H.edgeUnionCard S₂`. -/
theorem edgeUnionCard_inter_add_union_le (H : MultiHypergraph V E) (S₁ S₂ : Finset E) :
    H.edgeUnionCard (S₁ ∩ S₂) + H.edgeUnionCard (S₁ ∪ S₂) ≤
      H.edgeUnionCard S₁ + H.edgeUnionCard S₂ := by
  classical
  rw [edgeUnionCard_eq_card_biUnion, edgeUnionCard_eq_card_biUnion,
    edgeUnionCard_eq_card_biUnion, edgeUnionCard_eq_card_biUnion, Finset.union_biUnion]
  have hinter : (S₁ ∩ S₂).biUnion H.inc ⊆ S₁.biUnion H.inc ∩ S₂.biUnion H.inc := fun v hv ↦ by
    rcases Finset.mem_biUnion.mp hv with ⟨e, he, hv⟩
    exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨e, (Finset.mem_inter.mp he).1, hv⟩,
      Finset.mem_biUnion.mpr ⟨e, (Finset.mem_inter.mp he).2, hv⟩⟩
  exact (Nat.add_le_add_right (Finset.card_le_card hinter) _).trans_eq
    ((add_comm _ _).trans (Finset.card_union_add_card_inter _ _))

/-- `H.edgeUnionCard` is a submodular function on the lattice `Finset E` (`TauCeti.IsSubmodular`).
-/
theorem isSubmodular_edgeUnionCard (H : MultiHypergraph V E) :
    TauCeti.IsSubmodular H.edgeUnionCard := by
  rw [TauCeti.isSubmodular_def]; intro S₁ S₂; rw [add_comm]
  exact H.edgeUnionCard_inter_add_union_le S₁ S₂

end PolymatroidSubmodular

section PolymatroidCharacterization
variable {V E : Type*}

private def leviSubSet (H : MultiHypergraph V E) (U : Finset V) (S : Finset E) :
    Set (H.verts ⊕ H.edges) :=
  {x | match x with | Sum.inl v => (v : V) ∈ U | Sum.inr e => (e : E) ∈ S}

private lemma natCard_leviSubSet {H : MultiHypergraph V E} {U : Finset V} {S : Finset E}
    (hU : U ⊆ H.verts) (hS : S ⊆ H.edges) : Nat.card (leviSubSet H U S) = #U + #S := by
  let ev : U ⊕ S ≃ leviSubSet H U S :=
    { toFun | Sum.inl u => ⟨Sum.inl ⟨u.val, hU u.property⟩, u.property⟩ | Sum.inr e => ⟨Sum.inr
        ⟨e.val, hS e.property⟩, e.property⟩
      invFun | ⟨Sum.inl v, hv⟩ => Sum.inl ⟨v.val, hv⟩ | ⟨Sum.inr e, he⟩ => Sum.inr ⟨e.val, he⟩
      left_inv := fun x ↦ by cases x <;> rfl, right_inv := fun ⟨x, _⟩ ↦ by cases x <;> rfl }
  rw [Nat.card_congr ev.symm, Nat.card_sum, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_coe, Fintype.card_coe]

private lemma ncard_edgeSet_induce_leviSubSet {H : MultiHypergraph V E}
    {T : SimpleGraph (H.verts ⊕ H.edges)} (hT : T ≤ H.leviGraph)
    {U : Finset V} {S : Finset E} (hS : S ⊆ H.edges) (hinc : ∀ e ∈ S, H.inc e ⊆ U) :
    (T.induce (leviSubSet H U S)).edgeSet.ncard =
      ∑ e ∈ S.attach, (T.neighborSet (Sum.inr ⟨e.val, hS e.property⟩)).ncard := by
  have hmemW : ∀ (e : S) (z : T.neighborSet
      (Sum.inr ⟨e.val, hS e.property⟩)), z.val ∈ leviSubSet H U S := by
    rintro ⟨e, heS⟩ ⟨z, hz⟩; cases z with
    | inl v => exact hinc e heS (hT hz)
    | inr _ => exact False.elim (H.not_leviGraph_adj_inr_inr _ _ (hT hz))
  let f : (e : S) × T.neighborSet (Sum.inr ⟨e.val, hS e.property⟩) →
      (T.induce (leviSubSet H U S)).edgeSet :=
    fun ⟨e, z⟩ ↦ ⟨s(⟨Sum.inr ⟨e.val, hS e.property⟩, e.property⟩, ⟨z.val, hmemW e z⟩), z.property⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨e₁, he₁⟩, ⟨z₁, hz₁⟩⟩ ⟨⟨e₂, he₂⟩, ⟨z₂, hz₂⟩⟩ heq
      have hs := Sym2.eq_iff.mp (Subtype.mk.inj heq)
      cases z₁ with
      | inr _ => exact False.elim (H.not_leviGraph_adj_inr_inr _ _ (hT hz₁))
      | inl v₁ => cases z₂ with
        | inr _ => exact False.elim (H.not_leviGraph_adj_inr_inr _ _ (hT hz₂))
        | inl v₂ => rcases hs with ⟨h1, h2⟩ | ⟨h1, _⟩ <;> [(cases h1; cases h2; rfl); cases h1]
    · rintro ⟨m, hm⟩; induction m using Sym2.ind with
      | _ a b =>
        have hab : T.Adj a.val b.val := hm; rcases a with ⟨a1, haW⟩; rcases b with ⟨b1, hbW⟩
        cases a1 with
        | inl v => cases b1 with
          | inl _ => exact False.elim (H.not_leviGraph_adj_inl_inl _ _ (hT hab))
          | inr e => exact ⟨⟨⟨e.val, hbW⟩, ⟨Sum.inl v, hab.symm⟩⟩, Subtype.ext Sym2.eq_swap⟩
        | inr e => cases b1 with
          | inl v => exact ⟨⟨⟨e.val, haW⟩, ⟨Sum.inl v, hab⟩⟩, rfl⟩
          | inr _ => exact False.elim (H.not_leviGraph_adj_inr_inr _ _ (hT hab))
  rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofBijective f hf_bij).symm, Nat.card_sigma]
  simp_rw [Nat.card_coe_set_eq]; rfl

private lemma ncard_edgeSet_of_le_leviGraph {H : MultiHypergraph V E}
    {T : SimpleGraph (H.verts ⊕ H.edges)} (hT : T ≤ H.leviGraph) :
    T.edgeSet.ncard = ∑ e ∈ H.edges.attach, (T.neighborSet (Sum.inr e)).ncard := by
  have huniv : leviSubSet H H.verts H.edges = Set.univ := by ext x; cases x <;> simp [leviSubSet]
  have h1 := ncard_edgeSet_induce_leviSubSet hT Finset.Subset.rfl fun _ he ↦ H.inc_subset_verts he
  let iso : T.induce (leviSubSet H H.verts H.edges) ≃g T :=
    { toEquiv := (Set.equivOfEq huniv).trans (Equiv.Set.univ _), map_rel_iff' := Iff.rfl }
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr iso.mapEdgeSet, Nat.card_coe_set_eq, h1]

private def liftBipGraph {V' E' : Type*} (rel : V' → E' → Prop) : SimpleGraph (V' ⊕ E') where
  Adj | Sum.inl x, Sum.inr e | Sum.inr e, Sum.inl x => rel x e | _, _ => False
  symm := ⟨fun a b ↦ by cases a <;> cases b <;> exact id⟩
  loopless := ⟨fun a ↦ by cases a <;> exact id⟩

private lemma liftBipGraph_adj_inr_inl {V' E' : Type*} (rel : V' → E' → Prop) (e : E') (x : V') :
    (liftBipGraph rel).Adj (Sum.inr e) (Sum.inl x) ↔ rel x e := Iff.rfl

private lemma not_liftBipGraph_adj_inr_inr {V' E' : Type*} (rel : V' → E' → Prop) (e₁ e₂ : E') :
    ¬ (liftBipGraph rel).Adj (Sum.inr e₁) (Sum.inr e₂) := id

private def collapseVert [DecidableEq V] (v u : V) : V → V := Function.update id v u

private lemma collapseVert_apply [DecidableEq V] {v u : V} (x : V) :
    collapseVert v u x = if x = v then u else x := by
  dsimp only [collapseVert]; by_cases hx : x = v <;> simp [hx]

private lemma card_image_collapseVert [DecidableEq V] {u v : V} (huv : u ≠ v) (A : Finset V) :
    #(A.image (collapseVert v u)) = if u ∈ A ∧ v ∈ A then #A - 1 else #A := by
  by_cases hvA : v ∈ A
  · by_cases huA : u ∈ A
    · have himg : A.image (collapseVert v u) = A.erase v := by
        ext w; rw [Finset.mem_image, Finset.mem_erase]
        refine ⟨?_, fun ⟨hwv, hw⟩ ↦ ⟨w, hw, by rw [collapseVert_apply]; simp [hwv]⟩⟩
        rintro ⟨x, hx, rfl⟩; rw [collapseVert_apply]
        by_cases hxv : x = v <;> simp [hxv, huv, huA, hx]
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨huA, hvA⟩), himg,
        Finset.card_erase_of_mem hvA]
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (huA h.1)]
      refine Finset.card_image_of_injOn fun x hx y hy hxy ↦ ?_
      rw [collapseVert_apply, collapseVert_apply] at hxy
      by_cases hxv : x = v <;> by_cases hyv : y = v
      · exact hxv.trans hyv.symm
      · simp only [hxv, hyv, ↓reduceIte] at hxy; exact False.elim (huA (hxy ▸ hy))
      · simp only [hxv, hyv, ↓reduceIte] at hxy; exact False.elim (huA (hxy.symm ▸ hx))
      · simpa [hxv, hyv] using hxy
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hvA h.2)]
    refine Finset.card_image_of_injOn fun x hx y hy hxy ↦ ?_
    rw [collapseVert_apply, collapseVert_apply] at hxy
    simpa [show x ≠ v from fun h ↦ hvA (h ▸ hx), show y ≠ v from fun h ↦ hvA (h ▸ hy)] using hxy

private lemma contract_collapseVert_verts [DecidableEq V] {H : MultiHypergraph V E} {u v : V}
    (hu : u ∈ H.verts) (huv : u ≠ v) :
    (H.contract (collapseVert v u)).verts = H.verts.erase v := by
  ext w; rw [H.mem_contract_verts_iff, Finset.mem_erase]
  refine ⟨?_, fun ⟨hwv, hw⟩ ↦ ⟨w, hw, by rw [collapseVert_apply]; simp [hwv]⟩⟩
  rintro ⟨x, hx, rfl⟩; rw [collapseVert_apply]; by_cases hxv : x = v <;> simp [hxv, huv, hu, hx]

private def liftMapV [DecidableEq V] {H : MultiHypergraph V E} (v u : V) (y : H.verts) :
    (H.contract (collapseVert v u)).verts :=
  ⟨collapseVert v u y.val, H.mem_contract_verts_iff.mpr ⟨y.val, y.property, rfl⟩⟩

private lemma liftMapV_eq_u [DecidableEq V] {H : MultiHypergraph V E} {u v : V}
    (hu : u ∈ H.verts) (hv : v ∈ H.verts) (huv : u ≠ v) (x : H.verts) :
    liftMapV v u x = liftMapV v u ⟨u, hu⟩ ↔ x = ⟨u, hu⟩ ∨ x = ⟨v, hv⟩ := by
  rw [Subtype.ext_iff]
  change collapseVert v u x.val = collapseVert v u u ↔ x = ⟨u, hu⟩ ∨ x = ⟨v, hv⟩
  rw [collapseVert_apply, collapseVert_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (huv h)]
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> simp⟩
  by_cases hxv : x.val = v
  · exact Or.inr (Subtype.ext hxv)
  · rw [ite_eq_right_iff.mpr fun hv' ↦ False.elim (hxv hv')] at h; exact Or.inl (Subtype.ext h)

private lemma liftMapV_inj [DecidableEq V] {H : MultiHypergraph V E} {u v : V}
    {hv : v ∈ H.verts} {x y : H.verts} (hxv : x ≠ ⟨v, hv⟩) (hyv : y ≠ ⟨v, hv⟩)
    (heq : liftMapV v u x = liftMapV v u y) : x = y := by
  have hval : collapseVert v u x.val = collapseVert v u y.val := congrArg Subtype.val heq
  rw [collapseVert_apply, collapseVert_apply,
    ite_eq_right_iff.mpr fun h ↦ False.elim (hxv (Subtype.ext h)),
    ite_eq_right_iff.mpr fun h ↦ False.elim (hyv (Subtype.ext h))] at hval
  exact Subtype.ext hval

private def liftBaseRel [DecidableEq V] {H : MultiHypergraph V E} {u v : V}
    (hu : u ∈ H.verts) (hv : v ∈ H.verts)
    (T' : SimpleGraph ((H.contract (collapseVert v u)).verts ⊕
      (H.contract (collapseVert v u)).edges))
    (x : H.verts) (e : H.edges) : Prop :=
  (x ≠ ⟨u, hu⟩ ∧ x ≠ ⟨v, hv⟩ ∧ T'.Adj (Sum.inl (liftMapV v u x)) (Sum.inr ⟨e.val, e.property⟩)) ∨
  (T'.Adj (Sum.inl (liftMapV v u ⟨u, hu⟩)) (Sum.inr ⟨e.val, e.property⟩) ∧
    x = if u ∈ H.inc e.val then ⟨u, hu⟩ else ⟨v, hv⟩)

private lemma lift_ncard_neighborSet [DecidableEq V] [DecidableEq E] {H : MultiHypergraph V E}
    {u v : V} (hu : u ∈ H.verts) (hv : v ∈ H.verts) (huv : u ≠ v) {e₀ : E} (he₀ : e₀ ∈ H.edges)
    {T' : SimpleGraph ((H.contract (collapseVert v u)).verts ⊕
      (H.contract (collapseVert v u)).edges)}
    (hT'_le : T' ≤ (H.contract (collapseVert v u)).leviGraph)
    {e₁' : (H.contract (collapseVert v u)).edges}
    (he₁_eq : T'.Adj (Sum.inl (liftMapV v u ⟨u, hu⟩)) (Sum.inr ⟨e₀, he₀⟩) → e₁' = ⟨e₀, he₀⟩)
    (e : H.edges) :
    let extra : H.verts := if u ∈ H.inc e₁'.val then ⟨v, hv⟩ else ⟨u, hu⟩
    let rel (x : H.verts) (d : H.edges) : Prop :=
      liftBaseRel hu hv T' x d ∨ (d = ⟨e₀, he₀⟩ ∧ x = extra)
    ((liftBipGraph rel).neighborSet (Sum.inr e)).ncard =
      (T'.neighborSet (Sum.inr ⟨e.val, e.property⟩)).ncard + if e.val = e₀ then 1 else 0 := by
  intro extra rel
  let H' := H.contract (collapseVert v u)
  let uH : H.verts := ⟨u, hu⟩; let vH : H.verts := ⟨v, hv⟩; let u' : H'.verts := liftMapV v u uH
  let pick (d : E) : H.verts := if u ∈ H.inc d then uH else vH
  have hpick_u' : ∀ d : E, liftMapV v u (pick d) = u' := fun d ↦
    (liftMapV_eq_u hu hv huv (pick d)).mpr (by
      by_cases hd : u ∈ H.inc d <;>
        [exact Or.inl (ite_eq_left_iff.mpr fun h ↦ False.elim (h hd));
         exact Or.inr (ite_eq_right_iff.mpr fun h ↦ False.elim (hd h))])
  let e' : H'.edges := ⟨e.val, e.property⟩
  let baseVSet : Set H.verts := {x | liftBaseRel hu hv T' x e}
  let baseSet : Set (H.verts ⊕ H.edges) := Sum.inl '' baseVSet
  have hbase_adj : ∀ {x : H.verts}, x ∈ baseVSet → T'.Adj (Sum.inr e') (Sum.inl (liftMapV v u x)) :=
    by rintro x (⟨_, _, hadj⟩ | ⟨hadj, rfl⟩); exacts [hadj.symm, (hpick_u' e.val).symm ▸ hadj.symm]
  have hbase_ncard : baseSet.ncard = (T'.neighborSet (Sum.inr e')).ncard := by
    rw [Set.ncard_image_of_injective _ Sum.inl_injective]
    let g : baseVSet → T'.neighborSet (Sum.inr e') :=
      fun ⟨x, hx⟩ ↦ ⟨Sum.inl (liftMapV v u x), hbase_adj hx⟩
    have hg_bij : Function.Bijective g := by
      refine ⟨?_, ?_⟩
      · rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ heq
        have hval : liftMapV v u x₁ = liftMapV v u x₂ := Sum.inl.inj (Subtype.mk.inj heq)
        rcases hx₁ with ⟨hx₁u, hx₁v, _⟩ | ⟨_, rfl⟩ <;>
          rcases hx₂ with ⟨hx₂u, hx₂v, _⟩ | ⟨_, rfl⟩
        · exact Subtype.ext (liftMapV_inj hx₁v hx₂v hval)
        · rcases (liftMapV_eq_u hu hv huv x₁).mp (hval.trans (hpick_u' e.val)) with rfl | rfl <;>
            [exact False.elim (hx₁u rfl); exact False.elim (hx₁v rfl)]
        · rcases (liftMapV_eq_u hu hv huv x₂).mp (hval.symm.trans
            (hpick_u' e.val)) with rfl | rfl <;>
            [exact False.elim (hx₂u rfl); exact False.elim (hx₂v rfl)]
        · rfl
      · rintro ⟨w, hw⟩; cases w with
        | inr _ => exact False.elim (H'.not_leviGraph_adj_inr_inr _ _ (hT'_le hw))
        | inl y =>
          by_cases hyu : y = u'
          · subst hyu; exact ⟨⟨pick e.val, Or.inr ⟨hw.symm, rfl⟩⟩,
              Subtype.ext (congrArg Sum.inl (hpick_u' e.val))⟩
          · rcases H.mem_contract_verts_iff.mp y.property with ⟨x₀, hx₀, hφx₀⟩
            let x : H.verts := ⟨x₀, hx₀⟩
            have hmap_eq : liftMapV v u x = y := Subtype.ext hφx₀
            have hxu : x ≠ uH := fun h ↦ hyu (hmap_eq ▸ (liftMapV_eq_u hu hv huv x).mpr (Or.inl h))
            have hxv : x ≠ vH := fun h ↦ hyu (hmap_eq ▸ (liftMapV_eq_u hu hv huv x).mpr (Or.inr h))
            exact ⟨⟨x, Or.inl ⟨hxu, hxv, by rw [hmap_eq]; exact hw.symm⟩⟩,
              Subtype.ext (congrArg Sum.inl hmap_eq)⟩
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofBijective g hg_bij)]
  by_cases he0 : e.val = e₀
  · have he_eq : e = ⟨e₀, he₀⟩ := Subtype.ext he0
    have hset_eq : (liftBipGraph rel).neighborSet (Sum.inr e) = insert (Sum.inl extra) baseSet := by
      ext z; cases z with
      | inr _ => simp [SimpleGraph.mem_neighborSet, not_liftBipGraph_adj_inr_inr, baseSet]
      | inl x =>
        simp only [SimpleGraph.mem_neighborSet, liftBipGraph_adj_inr_inl, rel, he_eq, true_and,
          Set.mem_insert_iff, Sum.inl.injEq, baseSet, Set.mem_image, exists_eq_right, baseVSet,
          Set.mem_ofPred_eq]; exact Or.comm
    have hnotMem : Sum.inl extra ∉ baseSet := by
      rintro ⟨x, hx, hx_eq⟩; cases Sum.inl.inj hx_eq
      rcases hx with ⟨hexu, hexv, _⟩ | ⟨hadj0, hex_eq⟩
      · by_cases hu1 : u ∈ H.inc e₁'.val <;>
          [exact hexv (ite_eq_left_iff.mpr fun h ↦ False.elim (h hu1));
           exact hexu (ite_eq_right_iff.mpr fun h ↦ False.elim (hu1 h))]
      · have he10 : e₁' = ⟨e₀, he₀⟩ := he₁_eq ((Subtype.ext he0 : e' = ⟨e₀, he₀⟩) ▸ hadj0)
        have he1_val : e₁'.val = e.val := by rw [he10]; exact he0.symm
        have hne : extra ≠ pick e₁'.val := by
          by_cases hu1 : u ∈ H.inc e₁'.val <;> simp [extra, pick, uH, vH, hu1, huv, huv.symm]
        exact hne (he1_val ▸ hex_eq)
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h he0), hset_eq,
      Set.ncard_insert_of_notMem hnotMem baseSet.toFinite, hbase_ncard, add_comm]
  · have he_ne : e ≠ ⟨e₀, he₀⟩ := fun h ↦ he0 (congrArg Subtype.val h)
    have hset_eq : (liftBipGraph rel).neighborSet (Sum.inr e) = baseSet := by
      ext z; cases z with
      | inr _ => simp [SimpleGraph.mem_neighborSet, not_liftBipGraph_adj_inr_inr, baseSet]
      | inl x =>
        simp only [SimpleGraph.mem_neighborSet, liftBipGraph_adj_inr_inl, rel, he_ne, false_and,
          or_false, baseSet, Set.mem_image, Sum.inl.injEq, exists_eq_right, baseVSet,
          Set.mem_ofPred_eq]
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (he0 h), add_zero, hset_eq, hbase_ncard]

private lemma lift_walk_avoid [DecidableEq V] {H : MultiHypergraph V E} {u v : V}
    (hu : u ∈ H.verts) (hv : v ∈ H.verts) (huv : u ≠ v)
    {T' : SimpleGraph ((H.contract (collapseVert v u)).verts ⊕
      (H.contract (collapseVert v u)).edges)}
    (hT'_le : T' ≤ (H.contract (collapseVert v u)).leviGraph)
    {rel : H.verts → H.edges → Prop} (hrel : ∀ x e, liftBaseRel hu hv T' x e → rel x e)
    {a b : (H.contract (collapseVert v u)).verts ⊕ (H.contract (collapseVert v u)).edges}
    (w : T'.Walk a b) (hnot : Sum.inl (liftMapV v u ⟨u, hu⟩) ∉ w.support)
    (aH bH : H.verts ⊕ H.edges)
    (ha : match aH with
      | Sum.inl x => Sum.inl (liftMapV v u x) = a ∧ x ≠ ⟨u, hu⟩ ∧ x ≠ ⟨v, hv⟩
      | Sum.inr e => Sum.inr ⟨e.val, e.property⟩ = a)
    (hb : match bH with
      | Sum.inl x => Sum.inl (liftMapV v u x) = b ∧ x ≠ ⟨u, hu⟩ ∧ x ≠ ⟨v, hv⟩
      | Sum.inr e => Sum.inr ⟨e.val, e.property⟩ = b) :
    (liftBipGraph rel).Reachable aH bH := by
  let H' := H.contract (collapseVert v u)
  let uH : H.verts := ⟨u, hu⟩; let vH : H.verts := ⟨v, hv⟩; let u' : H'.verts := liftMapV v u uH
  induction w generalizing aH with
  | nil =>
    cases aH with
    | inl x => cases bH with
      | inl y => exact liftMapV_inj ha.2.2 hb.2.2 (Sum.inl.inj (ha.1.trans hb.1.symm)) ▸
          SimpleGraph.Reachable.refl _
      | inr _ => cases ha.1.trans hb.symm
    | inr e₁ => cases bH with
      | inl _ => cases ha.trans hb.1.symm
      | inr e₂ =>
        have he : e₁ = e₂ := Subtype.ext (congrArg Subtype.val (Sum.inr.inj (ha.trans hb.symm)))
        exact he ▸ SimpleGraph.Reachable.refl _
  | @cons a c b hadj rest ih =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hnot
    cases c with
    | inr ec =>
      let cH : H.verts ⊕ H.edges := Sum.inr ⟨ec.val, ec.property⟩
      have hadj_ac : (liftBipGraph rel).Adj aH cH := by
        cases aH with
        | inr ea =>
          have : a = Sum.inr ⟨ea.val, ea.property⟩ := ha.symm
          exact False.elim (H'.not_leviGraph_adj_inr_inr _ _ (hT'_le (this ▸ hadj)))
        | inl xa => exact hrel xa ⟨ec.val, ec.property⟩ (Or.inl ⟨ha.2.1, ha.2.2, ha.1.symm ▸ hadj⟩)
      exact hadj_ac.reachable.trans (ih hnot.2 cH rfl hb)
    | inl yc =>
      have hycu : yc ≠ u' := fun h ↦ hnot.2 (h ▸ SimpleGraph.Walk.start_mem_support rest)
      rcases H.mem_contract_verts_iff.mp yc.property with ⟨xc₀, hxc₀, hφxc₀⟩
      let xc : H.verts := ⟨xc₀, hxc₀⟩
      have hmap_xc : liftMapV v u xc = yc := Subtype.ext hφxc₀
      have hxcu : xc ≠ uH := fun h ↦ hycu (hmap_xc ▸ (liftMapV_eq_u hu hv huv xc).mpr (Or.inl h))
      have hxcv : xc ≠ vH := fun h ↦ hycu (hmap_xc ▸ (liftMapV_eq_u hu hv huv xc).mpr (Or.inr h))
      let cH : H.verts ⊕ H.edges := Sum.inl xc
      have hadj_ac : (liftBipGraph rel).Adj aH cH := by
        cases aH with
        | inl _ => exact False.elim (H'.not_leviGraph_adj_inl_inl _ _ (hT'_le (ha.1 ▸ hadj)))
        | inr ea =>
          have hadj' : T'.Adj (Sum.inr ⟨ea.val, ea.property⟩) (Sum.inl (liftMapV v u xc)) := by
            rw [ha, hmap_xc]; exact hadj
          exact hrel xc ea (Or.inl ⟨hxcu, hxcv, hadj'.symm⟩)
      exact hadj_ac.reachable.trans (ih hnot.2 cH ⟨congrArg Sum.inl hmap_xc, hxcu, hxcv⟩ hb)

private lemma lift_le_leviGraph [DecidableEq V] {H : MultiHypergraph V E} {u v : V}
    (hu : u ∈ H.verts) (hv : v ∈ H.verts) (huv : u ≠ v)
    {e₀ : E} (he₀ : e₀ ∈ H.edges) (hu_e₀ : u ∈ H.inc e₀) (hv_e₀ : v ∈ H.inc e₀)
    {T' : SimpleGraph ((H.contract (collapseVert v u)).verts ⊕
      (H.contract (collapseVert v u)).edges)}
    (hT'_le : T' ≤ (H.contract (collapseVert v u)).leviGraph)
    (e₁' : (H.contract (collapseVert v u)).edges) :
    let extra : H.verts := if u ∈ H.inc e₁'.val then ⟨v, hv⟩ else ⟨u, hu⟩
    let rel (x : H.verts) (e : H.edges) : Prop :=
      liftBaseRel hu hv T' x e ∨ (e = ⟨e₀, he₀⟩ ∧ x = extra)
    liftBipGraph rel ≤ H.leviGraph := by
  intro extra rel a b hab
  let H' := H.contract (collapseVert v u)
  have hu'_val : (liftMapV v u (⟨u, hu⟩ : H.verts)).val = u := by
    simp [liftMapV, collapseVert_apply, huv]
  suffices ∀ {x : H.verts} {e : H.edges}, rel x e → x.val ∈ H.inc e.val by
    cases a <;> cases b <;>
      [exact False.elim hab; exact this hab; exact this hab; exact False.elim hab]
  rintro x e ((⟨hxu, hxv, hadj⟩ | ⟨hadj, rfl⟩) | ⟨rfl, rfl⟩)
  · rcases H.mem_contract_inc_iff.mp (hT'_le hadj) with ⟨w, hw, hφw⟩
    have hxv' : x.val ≠ v := fun h ↦ hxv (Subtype.ext h)
    have hxφ : (liftMapV v u x).val = x.val := by simp [liftMapV, collapseVert_apply, hxv']
    rw [hxφ, collapseVert_apply] at hφw
    by_cases hwv : w = v
    · simp only [hwv, ↓reduceIte] at hφw; exact False.elim (hxu (Subtype.ext hφw.symm))
    · simp only [hwv, ↓reduceIte] at hφw; exact hφw ▸ hw
  · have hmem' : u ∈ H'.inc e.val := by
      have h1 : (liftMapV v u (⟨u, hu⟩ : H.verts)).val ∈ H'.inc e.val := hT'_le hadj
      rwa [hu'_val] at h1
    rcases H.mem_contract_inc_iff.mp hmem' with ⟨w, hw, hφw⟩
    rw [collapseVert_apply] at hφw
    by_cases hwv : w = v
    · subst hwv; by_cases hu_in : u ∈ H.inc e.val <;> [simp [hu_in]; simpa [hu_in] using hw]
    · simp only [hwv, ↓reduceIte] at hφw; subst hφw; simp [hw]
  · by_cases hu1 : u ∈ H.inc e₁'.val <;>
      [simpa [extra, hu1] using hv_e₀; simpa [extra, hu1] using hu_e₀]

private lemma lift_tree_step [DecidableEq V] [DecidableEq E] {H : MultiHypergraph V E} {u v : V}
    (hu : u ∈ H.verts) (hv : v ∈ H.verts) (huv : u ≠ v)
    (e₀ : E) (he₀ : e₀ ∈ H.edges) (hu_e₀ : u ∈ H.inc e₀) (hv_e₀ : v ∈ H.inc e₀)
    {T' : SimpleGraph ((H.contract (collapseVert v u)).verts ⊕
      (H.contract (collapseVert v u)).edges)}
    (hT'_le : T' ≤ (H.contract (collapseVert v u)).leviGraph) (hT'_tree : T'.IsTree) :
    ∃ T : SimpleGraph (H.verts ⊕ H.edges),
      T ≤ H.leviGraph ∧ T.IsTree ∧
      ∀ e : H.edges,
        (T.neighborSet (Sum.inr e)).ncard =
          (T'.neighborSet (Sum.inr ⟨e.val, e.property⟩)).ncard + if e.val = e₀ then 1 else 0 := by
  let H' := H.contract (collapseVert v u)
  let uH : H.verts := ⟨u, hu⟩; let vH : H.verts := ⟨v, hv⟩; let e₀H : H.edges := ⟨e₀, he₀⟩
  let u' : H'.verts := liftMapV v u uH; let e₀' : H'.edges := ⟨e₀, he₀⟩
  obtain ⟨p₀, hp₀⟩ := hT'_tree.connected.exists_isPath (Sum.inl u') (Sum.inr e₀')
  have hp₀_not_nil : ¬ p₀.Nil := SimpleGraph.Walk.not_nil_of_ne (by simp)
  have hadj_snd : T'.Adj (Sum.inl u') p₀.snd := p₀.adj_snd hp₀_not_nil
  obtain ⟨e₁', hsnd⟩ : ∃ e₁' : H'.edges, p₀.snd = Sum.inr e₁' := by
    cases hs : p₀.snd with
    | inl _ => exact False.elim (H'.not_leviGraph_adj_inl_inl _ _ (hT'_le (hs ▸ hadj_snd)))
    | inr e₁' => exact ⟨e₁', rfl⟩
  let pick (e : E) : H.verts := if u ∈ H.inc e then uH else vH
  let extra : H.verts := if u ∈ H.inc e₁'.val then vH else uH
  let rel (x : H.verts) (e : H.edges) : Prop :=
    liftBaseRel hu hv T' x e ∨ (e = e₀H ∧ x = extra)
  let T : SimpleGraph (H.verts ⊕ H.edges) := liftBipGraph rel
  have hT_le : T ≤ H.leviGraph := lift_le_leviGraph hu hv huv he₀ hu_e₀ hv_e₀ hT'_le e₁'
  have he₁_eq : T'.Adj (Sum.inl u') (Sum.inr e₀') → e₁' = e₀' := fun hadj0 ↦
    Sum.inr.inj (hsnd ▸ hT'_tree.isAcyclic.eq_snd_of_adj_start hp₀ hadj0 p₀.end_mem_support).symm
  have hdeg : ∀ e : H.edges, (T.neighborSet (Sum.inr e)).ncard =
      (T'.neighborSet (Sum.inr ⟨e.val, e.property⟩)).ncard + if e.val = e₀ then 1 else 0 :=
    lift_ncard_neighborSet hu hv huv he₀ hT'_le he₁_eq
  have hcard_edges : Nat.card T.edgeSet + 1 = Nat.card (H.verts ⊕ H.edges) := by
    rw [Nat.card_coe_set_eq, ncard_edgeSet_of_le_leviGraph hT_le]
    have hT'_edges : (∑ e ∈ H'.edges.attach, (T'.neighborSet (Sum.inr e)).ncard) + 1 =
        #H'.verts + #H'.edges := by
      have h := hT'_tree.ncard_edgeSet_add_one
      rw [ncard_edgeSet_of_le_leviGraph hT'_le, Nat.card_sum, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_coe] at h; exact h
    have hsum_eq : ∑ e ∈ H.edges.attach, (T.neighborSet (Sum.inr e)).ncard =
        (∑ e ∈ H'.edges.attach, (T'.neighborSet (Sum.inr e)).ncard) + 1 := by
      calc
        ∑ e ∈ H.edges.attach, (T.neighborSet (Sum.inr e)).ncard
          = ∑ e ∈ H.edges.attach,
              ((T'.neighborSet (Sum.inr ⟨e.val, e.property⟩)).ncard + if e = e₀H then 1 else 0) :=
            Finset.sum_congr rfl fun e _ ↦ by
              rw [hdeg e]; congr 1
              exact if_congr ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩ rfl rfl
        _ = (∑ e ∈ H'.edges.attach, (T'.neighborSet (Sum.inr e)).ncard) + 1 := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq' H.edges.attach e₀H]; simp [H']
    have hcard_V : #H'.verts + 1 = #H.verts := by
      rw [show H'.verts = H.verts.erase v from contract_collapseVert_verts hu huv,
        Finset.card_erase_add_one hv]
    have hcard_E : #H'.edges = #H.edges := congrArg Finset.card (H.contract_edges _)
    rw [hsum_eq, Nat.card_sum, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_coe, Fintype.card_coe]; omega
  have hnot_supp_tail : ∀ {z : H'.verts ⊕ H'.edges} {q : T'.Walk (Sum.inl u') z}
      (hq : q.IsPath) (hnn : ¬ q.Nil), Sum.inl u' ∉ q.tail.support := fun {z q} hq hnn ↦ by
    have hsup : q.support = Sum.inl u' :: q.tail.support := by
      conv_lhs => rw [← q.cons_tail_eq hnn]
      rfl
    exact (List.nodup_cons.mp (hsup ▸ hq.support_nodup)).1
  have hreach_uH_vH : T.Reachable (Sum.inl uH) (Sum.inl vH) := by
    let e₁H : H.edges := ⟨e₁'.val, e₁'.property⟩
    have htail : T.Reachable (Sum.inr e₁H) (Sum.inr e₀H) :=
      lift_walk_avoid hu hv huv hT'_le (fun _ _ h ↦ Or.inl h) p₀.tail
        (hnot_supp_tail hp₀ hp₀_not_nil) (Sum.inr e₁H) (Sum.inr e₀H) hsnd.symm rfl
    have hadj_pick : T.Adj (Sum.inl (pick e₁'.val)) (Sum.inr e₁H) :=
      Or.inl (Or.inr ⟨hsnd ▸ hadj_snd, rfl⟩)
    have hadj_extra : T.Adj (Sum.inr e₀H) (Sum.inl extra) := Or.inr ⟨rfl, rfl⟩
    have hpe := hadj_pick.reachable.trans (htail.trans hadj_extra.reachable)
    by_cases hu1 : u ∈ H.inc e₁'.val <;>
      [simpa [pick, extra, hu1] using hpe; simpa [pick, extra, hu1] using hpe.symm]
  have hreach_both : ∀ d : E, T.Reachable (Sum.inl uH) (Sum.inl (pick d)) := fun d ↦ by
    by_cases hd : u ∈ H.inc d <;> [simp [pick, hd]; simpa [pick, hd] using hreach_uH_vH]
  have hreach_from_uH : ∀ z : H.verts ⊕ H.edges, T.Reachable (Sum.inl uH) z := by
    intro z
    have hstep : ∀ {b : H'.verts ⊕ H'.edges} (q : T'.Walk (Sum.inl u') b) (hq : q.IsPath)
        (hnn : ¬ q.Nil) (bH : H.verts ⊕ H.edges),
        (match bH with
          | Sum.inl x => Sum.inl (liftMapV v u x) = b ∧ x ≠ uH ∧ x ≠ vH
          | Sum.inr e => Sum.inr ⟨e.val, e.property⟩ = b) →
        T.Reachable (Sum.inl uH) bH := by
      intro b q hq hnn bH hb
      have hadj_q : T'.Adj (Sum.inl u') q.snd := q.adj_snd hnn
      obtain ⟨eq', hqsnd⟩ : ∃ eq' : H'.edges, q.snd = Sum.inr eq' := by
        cases hs : q.snd with
        | inl _ => exact False.elim (H'.not_leviGraph_adj_inl_inl _ _ (hT'_le (hs ▸ hadj_q)))
        | inr eq' => exact ⟨eq', rfl⟩
      let eqH : H.edges := ⟨eq'.val, eq'.property⟩
      have h2 : T.Adj (Sum.inl (pick eq'.val)) (Sum.inr eqH) :=
        Or.inl (Or.inr ⟨hqsnd ▸ hadj_q, rfl⟩)
      exact (hreach_both eq'.val).trans (h2.reachable.trans
        (lift_walk_avoid hu hv huv hT'_le (fun _ _ h ↦ Or.inl h) q.tail
          (hnot_supp_tail hq hnn) (Sum.inr eqH) bH hqsnd.symm hb))
    cases z with
    | inl x =>
      by_cases hxu : x = uH; · exact hxu ▸ SimpleGraph.Reachable.refl _
      by_cases hxv : x = vH; · exact hxv ▸ hreach_uH_vH
      obtain ⟨q, hq⟩ := hT'_tree.connected.exists_isPath (Sum.inl u') (Sum.inl (liftMapV v u x))
      have hnn : ¬ q.Nil := SimpleGraph.Walk.not_nil_of_ne fun h ↦ by
        rcases (liftMapV_eq_u hu hv huv x).mp (Sum.inl.inj h.symm) with rfl | rfl <;>
          [exact hxu rfl; exact hxv rfl]
      exact hstep q hq hnn (Sum.inl x) ⟨rfl, hxu, hxv⟩
    | inr e =>
      obtain ⟨q, hq⟩ := hT'_tree.connected.exists_isPath (Sum.inl u') (Sum.inr ⟨e.val, e.property⟩)
      exact hstep q hq (SimpleGraph.Walk.not_nil_of_ne (by simp)) (Sum.inr e) rfl
  have : Nonempty (H.verts ⊕ H.edges) := ⟨Sum.inl uH⟩
  exact ⟨T, hT_le, SimpleGraph.isTree_iff_connected_and_card.mpr
    ⟨SimpleGraph.Connected.mk fun a b ↦ (hreach_from_uH a).symm.trans (hreach_from_uH b),
      hcard_edges⟩, hdeg⟩

/-- If `f : E → ℕ` satisfies the polymatroidal upper bound `(∑ e ∈ S, f e) + 1 ≤ H.edgeUnionCard S`
on all nonempty subsets `S ⊆ D`, then the union `S₁ ∪ S₂` of any two tight subsets `S₁, S₂ ⊆ D`
whose vertex neighborhoods `S₁.biUnion H.inc` and `S₂.biUnion H.inc` intersect is again tight. -/
theorem isTight_union_of_inter_nonempty [DecidableEq E] [DecidableEq V]
    {H : MultiHypergraph V E} {f : E → ℕ} {D : Finset E}
    (hpoly : ∀ S ⊆ D, S.Nonempty → (∑ e ∈ S, f e) + 1 ≤ H.edgeUnionCard S)
    {S₁ S₂ : Finset E} (hS₁ : S₁ ⊆ D) (hS₂ : S₂ ⊆ D)
    (ht₁ : (∑ e ∈ S₁, f e) + 1 = H.edgeUnionCard S₁)
    (ht₂ : (∑ e ∈ S₂, f e) + 1 = H.edgeUnionCard S₂)
    (hinter : (S₁.biUnion H.inc ∩ S₂.biUnion H.inc).Nonempty) :
    (∑ e ∈ S₁ ∪ S₂, f e) + 1 = H.edgeUnionCard (S₁ ∪ S₂) := by
  have hS₁_ne : S₁.Nonempty := by
    rcases hinter with ⟨v, hv⟩
    rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp hv).1 with ⟨e, he, _⟩; exact ⟨e, he⟩
  have hle_union := hpoly (S₁ ∪ S₂) (Finset.union_subset hS₁ hS₂)
    (hS₁_ne.mono Finset.subset_union_left)
  have hsum := Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂) (f := f)
  by_cases h12 : (S₁ ∩ S₂).Nonempty
  · have hle_inter := hpoly (S₁ ∩ S₂) (Finset.inter_subset_left.trans hS₁) h12
    have hsub := H.edgeUnionCard_inter_add_union_le S₁ S₂; omega
  · rw [Finset.not_nonempty_iff_eq_empty] at h12
    have hsum0 : ∑ e ∈ S₁ ∩ S₂, f e = 0 := by rw [h12, Finset.sum_empty]
    have hpos : 1 ≤ #(S₁.biUnion H.inc ∩ S₂.biUnion H.inc) := Finset.card_pos.mpr hinter
    have hcard_u : H.edgeUnionCard (S₁ ∪ S₂) + #(S₁.biUnion H.inc ∩ S₂.biUnion H.inc) =
        H.edgeUnionCard S₁ + H.edgeUnionCard S₂ := by
      rw [edgeUnionCard_eq_card_biUnion, edgeUnionCard_eq_card_biUnion,
        edgeUnionCard_eq_card_biUnion, Finset.union_biUnion, Finset.card_union_add_card_inter]
    omega

private lemma exists_pair_not_both_in_tight [DecidableEq E] [DecidableEq V]
    {H : MultiHypergraph V E} {f : E → ℕ} {e₀ : E} (he₀ : e₀ ∈ H.edges) (hfe₀ : 1 ≤ f e₀)
    (hpoly : ∀ S ⊆ H.edges, S.Nonempty → (∑ e ∈ S, f e) + 1 ≤ H.edgeUnionCard S) :
    ∃ u ∈ H.inc e₀, ∃ v ∈ H.inc e₀, u ≠ v ∧
      ∀ S ⊆ H.edges.erase e₀, S.Nonempty →
        (∑ e ∈ S, f e) + 1 = H.edgeUnionCard S → ¬ (u ∈ S.biUnion H.inc ∧ v ∈ S.biUnion H.inc) := by
  let D := H.edges.erase e₀
  have hD_sub : D ⊆ H.edges := Finset.erase_subset e₀ H.edges
  have hD_poly : ∀ S ⊆ D, S.Nonempty → (∑ e ∈ S, f e) + 1 ≤ H.edgeUnionCard S :=
    fun S hS hne ↦ hpoly S (hS.trans hD_sub) hne
  have hcard_e₀ : 2 ≤ #(H.inc e₀) := by
    have h := hpoly {e₀} (Finset.singleton_subset_iff.mpr he₀) (Finset.singleton_nonempty e₀)
    rw [Finset.sum_singleton, H.edgeUnionCard_singleton] at h; omega
  obtain ⟨u, hu, v₀, hv₀, huv₀⟩ := Finset.one_lt_card.mp (by omega : 1 < #(H.inc e₀))
  let tightAtU : Finset (Finset E) := D.powerset.filter
    fun S ↦ (S.Nonempty ∧ (∑ e ∈ S, f e) + 1 = H.edgeUnionCard S) ∧ u ∈ S.biUnion H.inc
  by_cases hU_empty : tightAtU = ∅
  · refine ⟨u, hu, v₀, hv₀, huv₀, fun S hSD hSne ht ⟨huS, _⟩ ↦ ?_⟩
    have hmem : S ∈ tightAtU :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSD, ⟨hSne, ht⟩, huS⟩
    rw [hU_empty] at hmem; exact Finset.notMem_empty _ hmem
  · obtain ⟨Smax, hSmax_mem, hSmax_ge⟩ :=
      Finset.exists_max_image tightAtU Finset.card (Finset.ne_empty_iff_nonempty.mp hU_empty)
    rcases Finset.mem_filter.mp hSmax_mem with ⟨hSmax_pow, ⟨hSmax_ne, hSmax_tight⟩, hu_Smax⟩
    have hSmax_D : Smax ⊆ D := Finset.mem_powerset.mp hSmax_pow
    have hsub_Smax : ∀ S ⊆ D, S.Nonempty → (∑ e ∈ S, f e) + 1 = H.edgeUnionCard S →
        u ∈ S.biUnion H.inc → S ⊆ Smax := by
      intro S hSD hSne ht huS
      have hunion_tight := isTight_union_of_inter_nonempty hD_poly hSmax_D hSD hSmax_tight ht
        ⟨u, Finset.mem_inter.mpr ⟨hu_Smax, huS⟩⟩
      have hunion_mem : Smax ∪ S ∈ tightAtU := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.union_subset hSmax_D hSD),
         ⟨hSmax_ne.mono Finset.subset_union_left, hunion_tight⟩,
         Finset.biUnion_subset_biUnion_of_subset_left H.inc Finset.subset_union_left hu_Smax⟩
      exact (Finset.eq_of_subset_of_card_le Finset.subset_union_left
        (hSmax_ge (Smax ∪ S) hunion_mem)) ▸ Finset.subset_union_right
    have hnot_sub : ¬ H.inc e₀ ⊆ Smax.biUnion H.inc := fun hsub ↦ by
      have he₀_not_Smax : e₀ ∉ Smax := fun h ↦ (Finset.mem_erase.mp (hSmax_D h)).1 rfl
      have hins_le := hpoly (insert e₀ Smax)
        (Finset.insert_subset he₀ (hSmax_D.trans hD_sub)) (Finset.insert_nonempty e₀ Smax)
      rw [Finset.sum_insert he₀_not_Smax] at hins_le
      have hunion_eq : H.edgeUnionCard (insert e₀ Smax) = H.edgeUnionCard Smax := by
        rw [edgeUnionCard_eq_card_biUnion, edgeUnionCard_eq_card_biUnion, Finset.biUnion_insert,
          Finset.union_eq_right.mpr hsub]
      omega
    obtain ⟨v, hv_e₀, hv_not⟩ := Finset.not_subset.mp hnot_sub
    exact ⟨u, hu, v, hv_e₀, fun h ↦ hv_not (h ▸ hu_Smax), fun S hSD hSne ht ⟨huS, hvS⟩ ↦
      hv_not (Finset.biUnion_subset_biUnion_of_subset_left H.inc
        (hsub_Smax S hSD hSne ht huS) hvS)⟩

private lemma isHypertree_of_polymatroid_zero {G : MultiHypergraph V E} {g : E → ℕ}
    (hsum0 : ∑ e ∈ G.edges, g e = 0) (hzero : ∀ e ∉ G.edges, g e = 0)
    (hcardV : (∑ e ∈ G.edges, g e) + 1 = #G.verts)
    (hpoly : ∀ S ⊆ G.edges, S.Nonempty → (∑ e ∈ S, g e) + 1 ≤ G.edgeUnionCard S) :
    G.IsHypertree g := by
  classical
  have hcard1 : #G.verts = 1 := by omega
  obtain ⟨v₀, hv₀_eq⟩ := Finset.card_eq_one.mp hcard1
  have hv₀_mem : v₀ ∈ G.verts := hv₀_eq ▸ Finset.mem_singleton_self v₀
  have hinc_eq : ∀ e ∈ G.edges, G.inc e = {v₀} := fun e he ↦ by
    have h := hpoly {e} (Finset.singleton_subset_iff.mpr he) (Finset.singleton_nonempty e)
    rw [G.edgeUnionCard_singleton] at h
    exact Finset.eq_of_subset_of_card_le (hv₀_eq ▸ G.inc_subset_verts he)
      (by rw [Finset.card_singleton]; omega)
  let center : G.verts ⊕ G.edges := Sum.inl ⟨v₀, hv₀_mem⟩
  have hreach : ∀ z : G.verts ⊕ G.edges, G.leviGraph.Reachable center z := fun z ↦ by
    cases z with
    | inl v =>
      have hveq : v = ⟨v₀, hv₀_mem⟩ := Subtype.ext (Finset.mem_singleton.mp (hv₀_eq ▸ v.property))
      exact hveq ▸ SimpleGraph.Reachable.refl _
    | inr e =>
      exact (show G.leviGraph.Adj center (Sum.inr e) by
        rw [G.leviGraph_adj_inl_inr, hinc_eq e.val e.property, Finset.mem_singleton]).reachable
  have : Nonempty (G.verts ⊕ G.edges) := ⟨center⟩
  have hncard_e : ∀ e : G.edges, (G.leviGraph.neighborSet (Sum.inr e)).ncard = 1 := fun e ↦ by
    rw [G.ncard_neighborSet_leviGraph_inr e, hinc_eq e.val e.property, Finset.card_singleton]
  have hcard_edges : Nat.card G.leviGraph.edgeSet + 1 = Nat.card (G.verts ⊕ G.edges) := by
    rw [Nat.card_coe_set_eq, ncard_edgeSet_of_le_leviGraph le_rfl, Nat.card_sum,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_coe,
      hcard1]
    have hsum_e : ∑ e ∈ G.edges.attach, (G.leviGraph.neighborSet (Sum.inr e)).ncard = #G.edges :=
      (Finset.sum_congr rfl fun e _ ↦ hncard_e e).trans (by simp)
    omega
  refine ⟨G.leviGraph, ⟨le_rfl, SimpleGraph.isTree_iff_connected_and_card.mpr
    ⟨SimpleGraph.Connected.mk fun a b ↦ (hreach a).symm.trans (hreach b), hcard_edges⟩⟩, ?_⟩
  ext e; by_cases he : e ∈ G.edges
  · rw [trimmedEdgeDeg_of_mem he, hncard_e ⟨e, he⟩]
    have := (Finset.sum_eq_zero_iff.mp hsum0) e he; omega
  · rw [trimmedEdgeDeg_of_notMem he, hzero e he]

private lemma isHypertree_of_polymatroid_succ {n : ℕ}
    (ih : ∀ (G' : MultiHypergraph V E) (g' : E → ℕ),
      G'.verts.Nonempty → ∑ e ∈ G'.edges, g' e = n →
      (∀ e ∉ G'.edges, g' e = 0) → (∑ e ∈ G'.edges, g' e) + 1 = #G'.verts →
      (∀ S ⊆ G'.edges, S.Nonempty → (∑ e ∈ S, g' e) + 1 ≤ G'.edgeUnionCard S) →
      G'.IsHypertree g')
    {G : MultiHypergraph V E} {g : E → ℕ}
    (hsum_succ : ∑ e ∈ G.edges, g e = n + 1) (hzero : ∀ e ∉ G.edges, g e = 0)
    (hcardV : (∑ e ∈ G.edges, g e) + 1 = #G.verts)
    (hpoly : ∀ S ⊆ G.edges, S.Nonempty → (∑ e ∈ S, g e) + 1 ≤ G.edgeUnionCard S) :
    G.IsHypertree g := by
  classical
  have hex_pos : ∃ e₀ ∈ G.edges, 1 ≤ g e₀ := by
    by_contra h; push Not at h
    have : ∑ e ∈ G.edges, g e = 0 := Finset.sum_eq_zero fun e he ↦ by have := h e he; omega
    omega
  obtain ⟨e₀, he₀, hge₀⟩ := hex_pos
  obtain ⟨u, hu_inc, v, hv_inc, huv, hno_tight⟩ := exists_pair_not_both_in_tight he₀ hge₀ hpoly
  have huV : u ∈ G.verts := G.inc_subset_verts he₀ hu_inc
  have hvV : v ∈ G.verts := G.inc_subset_verts he₀ hv_inc
  let G' := G.contract (collapseVert v u); let g' : E → ℕ := Function.update g e₀ (g e₀ - 1)
  have hG'_verts_eq : G'.verts = G.verts.erase v := contract_collapseVert_verts huV huv
  have hG'_nonempty : G'.verts.Nonempty := ⟨u, hG'_verts_eq ▸ Finset.mem_erase.mpr ⟨huv, huV⟩⟩
  have hg'_sum : ∑ e ∈ G'.edges, g' e = n := by
    rw [G.contract_edges]; dsimp only [g']
    rw [Finset.sum_update_of_mem he₀]
    rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem he₀ g] at hsum_succ; omega
  have hg'_zero : ∀ e ∉ G'.edges, g' e = 0 := fun e he ↦ by
    rw [G.contract_edges] at he; simp [g', show e ≠ e₀ from fun h ↦ he (h ▸ he₀), hzero e he]
  have hg'_cardV : (∑ e ∈ G'.edges, g' e) + 1 = #G'.verts := by
    have : #G'.verts + 1 = #G.verts := by rw [hG'_verts_eq, Finset.card_erase_add_one hvV]
    omega
  have hg'_poly : ∀ S ⊆ G'.edges, S.Nonempty → (∑ e ∈ S, g' e) + 1 ≤ G'.edgeUnionCard S := by
    intro S hS hSne; rw [G.contract_edges] at hS
    have hG'_union : G'.edgeUnionCard S = #((S.biUnion G.inc).image (collapseVert v u)) := by
      rw [edgeUnionCard_eq_card_biUnion]; congr 1; ext w
      simp only [Finset.mem_biUnion, Finset.mem_image, G']
      exact ⟨fun ⟨e, heS, hw⟩ ↦ by
          rcases G.mem_contract_inc_iff.mp hw with ⟨x, hx, rfl⟩; exact ⟨x, ⟨e, heS, hx⟩, rfl⟩,
        fun ⟨x, ⟨e, heS, hx⟩, hx_eq⟩ ↦ ⟨e, heS, G.mem_contract_inc_iff.mpr ⟨x, hx, hx_eq⟩⟩⟩
    rw [hG'_union, card_image_collapseVert huv (S.biUnion G.inc)]
    have horig := hpoly S hS hSne; rw [edgeUnionCard_eq_card_biUnion] at horig
    by_cases he₀S : e₀ ∈ S
    · dsimp only [g']; rw [Finset.sum_update_of_mem he₀S]
      rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem he₀S g] at horig
      split_ifs <;> omega
    · dsimp only [g']; rw [Finset.sum_update_of_notMem he₀S]
      have hS_er : S ⊆ G.edges.erase e₀ :=
        fun e he ↦ Finset.mem_erase.mpr ⟨fun h ↦ he₀S (h ▸ he), hS he⟩
      split_ifs with hboth
      · have hnot_t : (∑ e ∈ S, g e) + 1 ≠ G.edgeUnionCard S :=
          fun ht ↦ hno_tight S hS_er hSne ht hboth
        rw [edgeUnionCard_eq_card_biUnion] at hnot_t; omega
      · omega
  obtain ⟨T', ⟨hT'_le, hT'_tree⟩, hT'_deg⟩ :=
    ih G' g' hG'_nonempty hg'_sum hg'_zero hg'_cardV hg'_poly
  obtain ⟨T, hT_le, hT_tree, hT_ncard⟩ :=
    lift_tree_step huV hvV huv e₀ he₀ hu_inc hv_inc hT'_le hT'_tree
  refine ⟨T, ⟨hT_le, hT_tree⟩, ?_⟩
  ext e; by_cases he : e ∈ G.edges
  · rw [trimmedEdgeDeg_of_mem he, hT_ncard ⟨e, he⟩]
    have he' : e ∈ G'.edges := by rwa [G.contract_edges]
    have hdeg' : G'.trimmedEdgeDeg T' e = g' e := congrFun hT'_deg e
    rw [trimmedEdgeDeg_of_mem he'] at hdeg'
    have hpos' := one_le_ncard_neighborSet_inr_of_nonempty hT'_tree hG'_nonempty ⟨e, he'⟩
    have hnc_eq : (T'.neighborSet (Sum.inr ⟨(⟨e, he⟩ : G.edges).val, he⟩)).ncard =
        (T'.neighborSet (Sum.inr ⟨e, he'⟩)).ncard := rfl
    rw [hnc_eq]
    by_cases hee₀ : e = e₀
    · subst hee₀; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
      simp only [g', Function.update_self] at hdeg'; omega
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hee₀ h)]
      simp only [g', Function.update_of_ne hee₀] at hdeg'; omega
  · rw [trimmedEdgeDeg_of_notMem he, hzero e he]

/-- **Kálmán's polymatroidal characterization of spanning hypertrees.** Assuming `H.verts` is
nonempty, a function `f : E → ℕ` is a spanning hypertree of `H` if and only if:
1. `f e = 0` for all `e ∉ H.edges`;
2. `(∑ e ∈ H.edges, f e) + 1 = #H.verts`; and
3. for every nonempty subset `S ⊆ H.edges`, `(∑ e ∈ S, f e) + 1 ≤ H.edgeUnionCard S`. -/
theorem isHypertree_iff_polymatroid {H : MultiHypergraph V E} (hV : H.verts.Nonempty)
    (f : E → ℕ) :
    H.IsHypertree f ↔
      (∀ e ∉ H.edges, f e = 0) ∧
        (∑ e ∈ H.edges, f e) + 1 = #H.verts ∧
        ∀ S ⊆ H.edges, S.Nonempty → (∑ e ∈ S, f e) + 1 ≤ H.edgeUnionCard S := by
  classical
  constructor
  · intro hf
    have hzero : ∀ e ∉ H.edges, f e = 0 := fun e he ↦ hf.apply_eq_zero_of_notMem he
    rcases hf with ⟨T, ⟨hT_le, hT_tree⟩, rfl⟩
    have hdeg_pos := one_le_ncard_neighborSet_inr_of_nonempty hT_tree hV
    have hsum_on : ∀ {S : Finset E} (hS : S ⊆ H.edges),
        ∑ e ∈ S.attach, (T.neighborSet (Sum.inr ⟨e.val, hS e.property⟩)).ncard =
          (∑ e ∈ S, H.trimmedEdgeDeg T e) + #S := fun {S} hS ↦ by
      have h1 : ∑ e ∈ S.attach, (T.neighborSet (Sum.inr ⟨e.val, hS e.property⟩)).ncard =
          ∑ e ∈ S.attach, (H.trimmedEdgeDeg T e.val + 1) :=
        Finset.sum_congr rfl fun e _ ↦ by
          rw [trimmedEdgeDeg_of_mem (hS e.property)]; have := hdeg_pos ⟨e.val, hS e.property⟩; omega
      rw [h1, Finset.sum_add_distrib, Finset.sum_attach S (H.trimmedEdgeDeg T),
        Finset.sum_const, Finset.card_attach, smul_eq_mul, mul_one]
    have htree_card := hT_tree.ncard_edgeSet_add_one
    rw [ncard_edgeSet_of_le_leviGraph hT_le, hsum_on Finset.Subset.rfl, Nat.card_sum,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe,
      Fintype.card_coe] at htree_card
    refine ⟨hzero, by omega, fun S hS hSne ↦ ?_⟩
    let U := S.biUnion H.inc
    have hU_sub : U ⊆ H.verts := fun x hx ↦ by
      rcases Finset.mem_biUnion.mp hx with ⟨e, heS, hxe⟩; exact H.inc_subset_verts (hS heS) hxe
    rcases hSne with ⟨e_wit, he_wit⟩
    have : Nonempty (leviSubSet H U S) := ⟨⟨Sum.inr ⟨e_wit, hS he_wit⟩, he_wit⟩⟩
    have hle_ind := (hT_tree.isAcyclic.induce (leviSubSet H U S)).ncard_edgeSet_add_one_le_card
    rw [ncard_edgeSet_induce_leviSubSet hT_le hS
      (fun e heS ↦ Finset.subset_biUnion_of_mem H.inc heS),
      natCard_leviSubSet hU_sub hS, hsum_on hS] at hle_ind
    rw [edgeUnionCard_eq_card_biUnion]; change (∑ e ∈ S, H.trimmedEdgeDeg T e) + 1 ≤ #U; omega
  · suffices ∀ (n : ℕ) (G : MultiHypergraph V E) (g : E → ℕ),
        G.verts.Nonempty → ∑ e ∈ G.edges, g e = n →
        (∀ e ∉ G.edges, g e = 0) → (∑ e ∈ G.edges, g e) + 1 = #G.verts →
        (∀ S ⊆ G.edges, S.Nonempty → (∑ e ∈ S, g e) + 1 ≤ G.edgeUnionCard S) →
        G.IsHypertree g by
      rintro ⟨hzero, hsum, hpoly⟩; exact this (∑ e ∈ H.edges, f e) H f hV rfl hzero hsum hpoly
    intro n; induction n with
    | zero => exact fun G g _ h0 hz hc hp ↦ isHypertree_of_polymatroid_zero h0 hz hc hp
    | succ n ih => exact fun G g _ hs hz hc hp ↦ isHypertree_of_polymatroid_succ ih hs hz hc hp

end PolymatroidCharacterization

/-! ### Complete `2 × 3` multi-hypergraph `K_{2, 3}` and `[Nontrivial]` witnesses -/

section CompleteTwoThree

/-- The complete `2 × 3` multi-hypergraph `K_{2, 3}` on `Fin 2` vertices and `Fin 3` parallel
`2`-vertex hyperedges `{0, 1}`. -/
def completeTwoThree : MultiHypergraph (Fin 2) (Fin 3) where
  verts := Finset.univ
  edges := Finset.univ
  inc _ := Finset.univ
  inc_subset_verts _ _ := Finset.Subset.rfl
  inc_eq_empty_of_notMem _ h := False.elim (h (Finset.mem_univ _))

/-- Definitional unfolding of the fields of `completeTwoThree`. -/
lemma completeTwoThree_def :
    completeTwoThree.verts = Finset.univ ∧ completeTwoThree.edges = Finset.univ ∧
      ∀ e : Fin 3, completeTwoThree.inc e = Finset.univ := ⟨rfl, rfl, fun _ ↦ rfl⟩

/-- The vertex set of `completeTwoThree` is `Finset.univ : Finset (Fin 2)`. -/
@[simp, grind =] lemma completeTwoThree_verts :
    completeTwoThree.verts = (Finset.univ : Finset (Fin 2)) := rfl

/-- The edge-index set of `completeTwoThree` is `Finset.univ : Finset (Fin 3)`. -/
@[simp, grind =] lemma completeTwoThree_edges :
    completeTwoThree.edges = (Finset.univ : Finset (Fin 3)) := rfl

/-- Every hyperedge of `completeTwoThree` is incident to all vertices in `Fin 2`. -/
@[simp, grind =] lemma completeTwoThree_inc (e : Fin 3) :
    completeTwoThree.inc e = (Finset.univ : Finset (Fin 2)) := rfl

/-- Characterization of spanning hypertrees of `completeTwoThree` (`K_{2, 3}`): a profile
`f : Fin 3 → ℕ` is a spanning hypertree iff `f 0 + f 1 + f 2 = 1`. -/
theorem isHypertree_completeTwoThree_iff (f : Fin 3 → ℕ) :
    completeTwoThree.IsHypertree f ↔ f 0 + f 1 + f 2 = 1 := by
  have hV : completeTwoThree.verts.Nonempty := ⟨0, Finset.mem_univ _⟩
  rw [completeTwoThree.isHypertree_iff_polymatroid hV]
  have hsum_eq : ∑ e ∈ completeTwoThree.edges, f e = f 0 + f 1 + f 2 := by
    rw [completeTwoThree_edges]
    have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    rw [huniv]; simp [add_assoc]
  have hcardV : #completeTwoThree.verts = 2 := by decide
  refine ⟨fun ⟨_, hs, _⟩ ↦ by omega, fun hsum1 ↦ ⟨fun _ h ↦ False.elim (h (Finset.mem_univ _)),
    by omega, fun S _ hSne ↦ ?_⟩⟩
  rcases hSne with ⟨e₀, he₀⟩
  have hcardU : completeTwoThree.edgeUnionCard S = 2 := by
    have h1 := completeTwoThree.edgeUnionCard_mono (Finset.singleton_subset_iff.mpr he₀)
    have h2 := completeTwoThree.edgeUnionCard_mono (Finset.subset_univ S)
    have hc1 : completeTwoThree.edgeUnionCard {e₀} = 2 := by
      rw [completeTwoThree.edgeUnionCard_singleton, completeTwoThree_inc]; decide
    have hc2 : completeTwoThree.edgeUnionCard Finset.univ = 2 := by
      rw [edgeUnionCard_eq_card_biUnion]; decide
    omega
  have hle_all : ∑ e ∈ S, f e ≤ f 0 + f 1 + f 2 :=
    hsum_eq ▸ Finset.sum_le_sum_of_subset (Finset.subset_univ S)
  omega

/-- Explicit `[Nontrivial]` positive and negative witnesses on `completeTwoThree` (`Fin 2` and
`Fin 3`) for `IsSpanningTreeOfLevi` and `IsHypertree`. -/
theorem hypertrees_completeTwoThree_spec :
    (∃ T, completeTwoThree.IsSpanningTreeOfLevi T) ∧
      (∃ T, ¬ completeTwoThree.IsSpanningTreeOfLevi T) ∧
      (∃ f, completeTwoThree.IsHypertree f) ∧
      (∃ f, ¬ completeTwoThree.IsHypertree f) := by
  have hf : completeTwoThree.IsHypertree (fun j ↦ if j = 0 then 1 else 0) := by
    rw [isHypertree_completeTwoThree_iff]; decide
  rcases hf with ⟨T₀, hT₀, hdeg₀⟩
  have hnot_tree : ¬ completeTwoThree.IsSpanningTreeOfLevi ⊥ := by
    rintro ⟨_, hbot⟩
    rcases hbot.connected (Sum.inl ⟨0, Finset.mem_univ _⟩) (Sum.inr ⟨0, Finset.mem_univ _⟩) with ⟨w⟩
    exact w.adj_snd (SimpleGraph.Walk.not_nil_of_ne (by simp))
  exact ⟨⟨T₀, hT₀⟩, ⟨⊥, hnot_tree⟩, ⟨_, T₀, hT₀, hdeg₀⟩,
    ⟨0, by rw [isHypertree_completeTwoThree_iff]; decide⟩⟩

end CompleteTwoThree

end MultiHypergraph

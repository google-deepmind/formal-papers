module

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Connectivity

/-!
# Strongly and Weakly Connected Components, Sinks, Completeness, and Topological Orderings

This module develops component theory for directed graphs (`Digraph V`, permitting self-loops) on
arbitrary and finite vertex types, reusing `TauCeti`'s reachability partial order on
`@Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩`, `Mathlib`'s `SimpleGraph.ConnectedComponent` on
`D.toSimpleGraphInclusive`, and `Digraph.condensation`:

1. **Strongly and weakly connected components (`SCC` and `WCC`)**: canonical abbreviations
   `Digraph.SCC` / `Digraph.WCC`, quotient maps `Digraph.toSCC` / `Digraph.toWCC`, quiver bridge
   `Digraph.toWCC_eq_iff_weaklyConnectedComponent`, carriers `Digraph.SCC.carrier` /
   `Digraph.WCC.carrier`, finite sets `Digraph.SCC.finset` / `Digraph.WCC.finset`, induced strong
   connectivity `Digraph.isStronglyConnected_induce_scc`, adjacency closure of weak components, and
   the projection `Digraph.SCC.toWCC`.
2. **Reverse-digraph invariance**: converse invariance `Digraph.toWCC_reverse_eq_iff`,
   `Digraph.toSCC_reverse_eq_iff`, order reversal `Digraph.toSCC_reverse_le_iff`, and
   carrier-preserving bijections `Digraph.wccReverseEquiv` and `Digraph.sccReverseEquiv` (reusing
   `Digraph.toSimpleGraphInclusive_reverse`).
3. **Sink components, completeness, and essential vertices**: `Digraph.SCC.IsSink` characterized via
   outgoing arcs, reachability, and maximality, plus `Digraph.isSink_of_closed_adj`; loopless and
   reflexive completeness `Digraph.IsCompleteOn` / `Digraph.IsReflexiveCompleteOn`; the 3-vertex
   lower bound on non-complete SCCs (`Digraph.SCC.exists_ne_of_not_adj`,
   `Digraph.three_le_ncard_of_not_isCompleteOn`, `Digraph.three_le_card_finset_of_not_isCompleteOn`,
   `Digraph.isCompleteOn_of_card_finset_le_two`); and essential/inessential vertices
   (`Digraph.IsEssential`, `Digraph.IsInessential`, `Digraph.essentialSet`,
   `Digraph.inessentialSet`, `Digraph.isEssential_iff_isSink_toSCC`).
4. **Finite reachability to sinks and symmetric digraphs**: `Digraph.isSink_of_isSymmetric`,
   `Digraph.exists_isSink_le`, `Digraph.exists_isSink_in_wcc`, `Digraph.exists_path_to_essential`,
   and `Digraph.exists_adj_essential_of_inessential_wcc`.
5. **Lower block-triangular topological ordering on SCCs**: sinks-first reverse topological
   bijections `Digraph.exists_scc_order_sinks_first`,
   `Digraph.exists_scc_order_sinks_first_fintype`, `Digraph.exists_scc_equiv_fin_anti`, and
   `Digraph.exists_scc_equiv_fin_anti_fintype`.
6. **Nontrivial witnesses on `Fin 3`**: `Digraph.cycleFinThree` (non-complete 3-vertex sink SCC)
   and `Digraph.twoCycleWithTailFinThree` (2-vertex complete sink SCC with 1-vertex tail).

### Boundary regimes
On an empty vertex type, both `D.SCC` and `D.WCC` are empty. Distinguishing `Digraph.IsCompleteOn`
(distinct pairs) from `Digraph.IsReflexiveCompleteOn` (all pairs) avoids self-loop degeneracy on
loopless digraphs. Every non-complete SCC has size at least `3`, so SCCs of size at most `2` are
automatically complete.

## Main declarations

- `Digraph.SCC`, `Digraph.toSCC`, `Digraph.SCC.carrier`, `Digraph.SCC.finset`,
  `Digraph.isStronglyConnected_induce_scc`, `Digraph.WCC`, `Digraph.toWCC`,
  `Digraph.toWCC_eq_iff_weaklyConnectedComponent`, `Digraph.WCC.carrier`, `Digraph.WCC.finset`,
  `Digraph.SCC.toWCC`, `Digraph.wccReverseEquiv`, `Digraph.sccReverseEquiv`
- `Digraph.SCC.IsSink`, `Digraph.isSink_of_closed_adj`, `Digraph.IsCompleteOn`,
  `Digraph.IsReflexiveCompleteOn`, `Digraph.three_le_ncard_of_not_isCompleteOn`,
  `Digraph.three_le_card_finset_of_not_isCompleteOn`, `Digraph.isCompleteOn_of_card_finset_le_two`
- `Digraph.IsEssential`, `Digraph.IsInessential`, `Digraph.isEssential_iff_isSink_toSCC`,
  `Digraph.essentialSet`, `Digraph.inessentialSet`
- `Digraph.exists_isSink_le`, `Digraph.exists_isSink_in_wcc`, `Digraph.exists_path_to_essential`,
  `Digraph.exists_adj_essential_of_inessential_wcc`, `Digraph.isSink_of_isSymmetric`
- `Digraph.exists_scc_order_sinks_first`, `Digraph.exists_scc_order_sinks_first_fintype`,
  `Digraph.exists_scc_equiv_fin_anti`, `Digraph.exists_scc_equiv_fin_anti_fintype`
- `Digraph.cycleFinThree`, `Digraph.twoCycleWithTailFinThree`
-/

public section

open Finset Function Relation

namespace Digraph

section StronglyConnectedComponents
variable {V : Type*}

/-- Strongly connected components of `D`, reusing `TauCeti`'s reachability-ordered quotient. -/
abbrev SCC (D : Digraph V) := @Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩

/-- Quotient map sending `v : V` to its strongly connected component in `D.SCC`. -/
@[expose] def toSCC (D : Digraph V) (v : V) : D.SCC :=
  @Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ v

lemma toSCC_def (D : Digraph V) (v : V) :
    D.toSCC v = @Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ v := rfl

/-- Every strongly connected component contains a vertex. -/
theorem toSCC_surjective (D : Digraph V) : Surjective D.toSCC :=
  @Quiver.StronglyConnectedComponent.mk_surjective V ⟨D.AdjHom⟩

/-- `D.toSCC u ≤ D.toSCC v` iff `u` reaches `v` along `Relation.ReflTransGen D.Adj`. -/
@[grind =] theorem toSCC_le_iff {D : Digraph V} {u v : V} :
    D.toSCC u ≤ D.toSCC v ↔ ReflTransGen D.Adj u v := stronglyConnectedComponent_mk_le_mk_iff

/-- `D.toSCC u = D.toSCC v` iff `u` and `v` are mutually reachable along `D.Adj`. -/
@[grind =] theorem toSCC_eq_iff {D : Digraph V} {u v : V} :
    D.toSCC u = D.toSCC v ↔ ReflTransGen D.Adj u v ∧ ReflTransGen D.Adj v u :=
  stronglyConnectedComponent_mk_eq_mk_iff

/-- Every directed arc `(u, v)` induces `D.toSCC u ≤ D.toSCC v`. -/
theorem toSCC_le_of_adj {D : Digraph V} {u v : V} (h : D.Adj u v) : D.toSCC u ≤ D.toSCC v :=
  toSCC_le_iff.mpr (.single h)

/-- The vertex set (carrier) of a strongly connected component `C : D.SCC`. -/
@[expose] def SCC.carrier {D : Digraph V} (C : D.SCC) : Set V := {v | D.toSCC v = C}

lemma SCC.carrier_def {D : Digraph V} (C : D.SCC) : C.carrier = {v | D.toSCC v = C} := rfl

@[simp, grind =] theorem SCC.mem_carrier {D : Digraph V} {C : D.SCC} {v : V} :
    v ∈ C.carrier ↔ D.toSCC v = C := .rfl

theorem SCC.mem_carrier_self (D : Digraph V) (v : V) : v ∈ (D.toSCC v).carrier := rfl

/-- Every strongly connected component has a nonempty carrier. -/
theorem SCC.carrier_nonempty {D : Digraph V} (C : D.SCC) : C.carrier.Nonempty :=
  D.toSCC_surjective C

/-- Distinct strongly connected components have distinct carriers. -/
theorem SCC.carrier_injective (D : Digraph V) : Injective (SCC.carrier (D := D)) := by
  intro C₁ C₂ h; obtain ⟨v, hv⟩ := C₁.carrier_nonempty
  have hv₂ : v ∈ C₂.carrier := h ▸ hv; exact hv.symm.trans hv₂

@[simp] theorem SCC.carrier_eq_iff {D : Digraph V} {C₁ C₂ : D.SCC} :
    C₁.carrier = C₂.carrier ↔ C₁ = C₂ := (SCC.carrier_injective D).eq_iff

theorem SCC.disjoint_carrier_of_ne {D : Digraph V} {C₁ C₂ : D.SCC} (hne : C₁ ≠ C₂) :
    Disjoint C₁.carrier C₂.carrier :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)

/-- The carriers of strongly connected components are pairwise disjoint. -/
theorem SCC.pairwise_disjoint_carrier (D : Digraph V) :
    Pairwise (fun C₁ C₂ : D.SCC ↦ Disjoint C₁.carrier C₂.carrier) :=
  fun _ _ hne ↦ SCC.disjoint_carrier_of_ne hne

/-- The carriers of all strongly connected components cover `Set.univ`. -/
theorem SCC.iUnion_carrier (D : Digraph V) : (⋃ C : D.SCC, C.carrier) = Set.univ := by
  ext v; simp only [Set.mem_iUnion, SCC.mem_carrier, Set.mem_univ, iff_true]; exact ⟨D.toSCC v, rfl⟩

theorem SCC.reflTransGen_of_mem_carrier {D : Digraph V} {C : D.SCC} {u v : V}
    (hu : u ∈ C.carrier) (hv : v ∈ C.carrier) : ReflTransGen D.Adj u v :=
  (toSCC_eq_iff.mp (hu.trans hv.symm)).1

/-- Order-convexity of SCCs: every vertex on a directed walk between two vertices of `C` lies in
`C`. -/
theorem SCC.mem_carrier_of_reflTransGen_between {D : Digraph V} {C : D.SCC} {u v w : V}
    (hu : u ∈ C.carrier) (hv : v ∈ C.carrier) (huw : ReflTransGen D.Adj u w)
    (hwv : ReflTransGen D.Adj w v) : w ∈ C.carrier :=
  le_antisymm (hv ▸ toSCC_le_iff.mpr hwv) (hu ▸ toSCC_le_iff.mpr huw)

/-- The subdigraph induced on the carrier of any strongly connected component is strongly
connected. -/
theorem isStronglyConnected_induce_scc {D : Digraph V} (C : D.SCC) :
    (D.induce C.carrier).IsStronglyConnected := by
  intro u v
  have hpath : ∀ {x : V}, ReflTransGen D.Adj u.val x → ReflTransGen D.Adj x v.val →
      (hx : x ∈ C.carrier) → ReflTransGen (D.induce C.carrier).Adj u ⟨x, hx⟩ := by
    intro x hux hxv hx
    induction hux with
    | refl => exact .refl
    | @tail y z huy hyz ih =>
      have hy := SCC.mem_carrier_of_reflTransGen_between u.property v.property huy
          (ReflTransGen.head hyz hxv)
      exact (ih (ReflTransGen.head hyz hxv) hy).tail (induce_adj.mpr hyz)
  exact hpath (SCC.reflTransGen_of_mem_carrier u.property v.property) .refl v.property

/-- The finite vertex set of a strongly connected component `C : D.SCC`. -/
@[expose] noncomputable def SCC.finset [Fintype V] {D : Digraph V} (C : D.SCC) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ D.toSCC v = C

lemma SCC.finset_def [Fintype V] {D : Digraph V} (C : D.SCC) :
    (C.finset : Set V) = C.carrier := by classical ext v; simp [SCC.finset]

@[simp, grind =] theorem SCC.mem_finset [Fintype V] {D : Digraph V} {C : D.SCC} {v : V} :
    v ∈ C.finset ↔ D.toSCC v = C := by classical simp [SCC.finset]

@[simp] theorem SCC.coe_finset [Fintype V] {D : Digraph V} (C : D.SCC) :
    (C.finset : Set V) = C.carrier := SCC.finset_def C

/-- Every strongly connected component has a nonempty finite vertex set. -/
theorem SCC.finset_nonempty [Fintype V] {D : Digraph V} (C : D.SCC) : C.finset.Nonempty :=
  let ⟨v, hv⟩ := C.carrier_nonempty; ⟨v, SCC.mem_finset.mpr hv⟩

theorem SCC.card_finset_pos [Fintype V] {D : Digraph V} (C : D.SCC) : 0 < C.finset.card :=
  C.finset_nonempty.card_pos

theorem SCC.card_finset_eq_ncard [Fintype V] {D : Digraph V} (C : D.SCC) :
    C.finset.card = C.carrier.ncard := by rw [← C.coe_finset, Set.ncard_coe_finset]

theorem SCC.disjoint_finset_of_ne [Fintype V] {D : Digraph V} {C₁ C₂ : D.SCC} (hne : C₁ ≠ C₂) :
    Disjoint C₁.finset C₂.finset :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne ((SCC.mem_finset.mp h₁).symm.trans (SCC.mem_finset.mp h₂))

/-- The finite vertex sets of strongly connected components are pairwise disjoint. -/
theorem SCC.pairwise_disjoint_finset [Fintype V] (D : Digraph V) :
    Pairwise (fun C₁ C₂ : D.SCC ↦ Disjoint C₁.finset C₂.finset) :=
  fun _ _ hne ↦ SCC.disjoint_finset_of_ne hne

/-- The disjoint union of `C.finset` over all `C : D.SCC` equals `Finset.univ`. -/
theorem SCC.biUnion_finset [Fintype V] [DecidableEq V] {D : Digraph V} [Fintype D.SCC] :
    (Finset.univ : Finset D.SCC).biUnion SCC.finset = Finset.univ := by
  ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, SCC.mem_finset, iff_true]
  exact ⟨D.toSCC v, rfl⟩

/-- The sum of the cardinalities of all strongly connected components equals `Fintype.card V`. -/
theorem SCC.sum_card_finset [Fintype V] {D : Digraph V} [Fintype D.SCC] :
    ∑ C : D.SCC, C.finset.card = Fintype.card V := by
  classical
  rw [← Finset.card_univ, ← SCC.biUnion_finset (D := D), Finset.card_biUnion]
  exact fun _ _ _ _ hne ↦ SCC.disjoint_finset_of_ne hne

end StronglyConnectedComponents

section WeaklyConnectedComponents
variable {V : Type*}

/-- Weakly connected components of `D`, as connected components of `D.toSimpleGraphInclusive`. -/
abbrev WCC (D : Digraph V) := D.toSimpleGraphInclusive.ConnectedComponent

/-- Quotient map sending `v : V` to its weakly connected component in `D.WCC`. -/
@[expose] def toWCC (D : Digraph V) (v : V) : D.WCC :=
  D.toSimpleGraphInclusive.connectedComponentMk v

lemma toWCC_def (D : Digraph V) (v : V) :
    D.toWCC v = D.toSimpleGraphInclusive.connectedComponentMk v := rfl

/-- Every weakly connected component contains a vertex. -/
theorem toWCC_surjective (D : Digraph V) : Surjective D.toWCC := fun W ↦ W.ind fun v ↦ ⟨v, rfl⟩

theorem toWCC_eq_iff_reachable {D : Digraph V} {u v : V} :
    D.toWCC u = D.toWCC v ↔ D.toSimpleGraphInclusive.Reachable u v :=
  SimpleGraph.ConnectedComponent.eq

/-- Bridge between `Digraph.toWCC` and `TauCeti`'s quiver weakly connected components. -/
theorem toWCC_eq_iff_weaklyConnectedComponent {D : Digraph V} {u v : V} :
    D.toWCC u = D.toWCC v ↔
      @Quiver.WeaklyConnectedComponent.mk V ⟨D.AdjHom⟩ u =
        @Quiver.WeaklyConnectedComponent.mk V ⟨D.AdjHom⟩ v :=
  toWCC_eq_iff_reachable.trans weaklyConnectedComponent_mk_eq_mk_iff.symm

/-- Adjacent vertices lie in the same weakly connected component. -/
theorem toWCC_eq_of_adj {D : Digraph V} {u v : V} (h : D.Adj u v) : D.toWCC u = D.toWCC v := by
  by_cases huv : u = v
  · exact congrArg D.toWCC huv
  · exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable ⟨huv, .inl h⟩)

/-- Directed reachability implies equality of weakly connected components. -/
theorem toWCC_eq_of_reflTransGen {D : Digraph V} {u v : V} (h : ReflTransGen D.Adj u v) :
    D.toWCC u = D.toWCC v := by
  induction h with
  | refl => rfl
  | tail _ hxy ih => exact ih.trans (toWCC_eq_of_adj hxy)

theorem toWCC_eq_of_toSCC_le {D : Digraph V} {u v : V} (h : D.toSCC u ≤ D.toSCC v) :
    D.toWCC u = D.toWCC v := toWCC_eq_of_reflTransGen (toSCC_le_iff.mp h)

theorem toWCC_eq_of_toSCC_eq {D : Digraph V} {u v : V} (h : D.toSCC u = D.toSCC v) :
    D.toWCC u = D.toWCC v := toWCC_eq_of_toSCC_le h.le

/-- The vertex set (carrier) of a weakly connected component `W : D.WCC`. -/
@[expose] def WCC.carrier {D : Digraph V} (W : D.WCC) : Set V := {v | D.toWCC v = W}

lemma WCC.carrier_def {D : Digraph V} (W : D.WCC) : W.carrier = {v | D.toWCC v = W} := rfl

@[simp, grind =] theorem WCC.mem_carrier {D : Digraph V} {W : D.WCC} {v : V} :
    v ∈ W.carrier ↔ D.toWCC v = W := .rfl

theorem WCC.mem_carrier_self (D : Digraph V) (v : V) : v ∈ (D.toWCC v).carrier := rfl

/-- Every weakly connected component has a nonempty carrier. -/
theorem WCC.carrier_nonempty {D : Digraph V} (W : D.WCC) : W.carrier.Nonempty :=
  D.toWCC_surjective W

theorem WCC.carrier_injective (D : Digraph V) : Injective (WCC.carrier (D := D)) :=
  SimpleGraph.ConnectedComponent.supp_injective

@[simp] theorem WCC.carrier_eq_iff {D : Digraph V} {W₁ W₂ : D.WCC} :
    W₁.carrier = W₂.carrier ↔ W₁ = W₂ := (WCC.carrier_injective D).eq_iff

theorem WCC.disjoint_carrier_of_ne {D : Digraph V} {W₁ W₂ : D.WCC} (hne : W₁ ≠ W₂) :
    Disjoint W₁.carrier W₂.carrier :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)

/-- The carriers of weakly connected components are pairwise disjoint. -/
theorem WCC.pairwise_disjoint_carrier (D : Digraph V) :
    Pairwise (fun W₁ W₂ : D.WCC ↦ Disjoint W₁.carrier W₂.carrier) :=
  fun _ _ hne ↦ WCC.disjoint_carrier_of_ne hne

/-- The carriers of all weakly connected components cover `Set.univ`. -/
theorem WCC.iUnion_carrier (D : Digraph V) : (⋃ W : D.WCC, W.carrier) = Set.univ := by
  ext v; simp only [Set.mem_iUnion, WCC.mem_carrier, Set.mem_univ, iff_true]; exact ⟨D.toWCC v, rfl⟩

/-- Weakly connected component carriers are closed under forward adjacency `D.Adj`. -/
theorem WCC.mem_carrier_of_adj_left {D : Digraph V} {W : D.WCC} {u v : V}
    (hu : u ∈ W.carrier) (huv : D.Adj u v) : v ∈ W.carrier := (toWCC_eq_of_adj huv).symm.trans hu

/-- Weakly connected component carriers are closed under backward adjacency `D.Adj`. -/
theorem WCC.mem_carrier_of_adj_right {D : Digraph V} {W : D.WCC} {u v : V}
    (hv : v ∈ W.carrier) (huv : D.Adj u v) : u ∈ W.carrier := (toWCC_eq_of_adj huv).trans hv

theorem WCC.mem_carrier_iff_of_adj {D : Digraph V} {W : D.WCC} {u v : V} (huv : D.Adj u v) :
    u ∈ W.carrier ↔ v ∈ W.carrier :=
  ⟨fun hu ↦ WCC.mem_carrier_of_adj_left hu huv, fun hv ↦ WCC.mem_carrier_of_adj_right hv huv⟩

/-- The finite vertex set of a weakly connected component `W : D.WCC`. -/
@[expose] noncomputable def WCC.finset [Fintype V] {D : Digraph V} (W : D.WCC) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ D.toWCC v = W

lemma WCC.finset_def [Fintype V] {D : Digraph V} (W : D.WCC) :
    (W.finset : Set V) = W.carrier := by classical ext v; simp [WCC.finset]

@[simp, grind =] theorem WCC.mem_finset [Fintype V] {D : Digraph V} {W : D.WCC} {v : V} :
    v ∈ W.finset ↔ D.toWCC v = W := by classical simp [WCC.finset]

@[simp] theorem WCC.coe_finset [Fintype V] {D : Digraph V} (W : D.WCC) :
    (W.finset : Set V) = W.carrier := WCC.finset_def W

/-- Every weakly connected component has a nonempty finite vertex set. -/
theorem WCC.finset_nonempty [Fintype V] {D : Digraph V} (W : D.WCC) : W.finset.Nonempty :=
  let ⟨v, hv⟩ := W.carrier_nonempty; ⟨v, WCC.mem_finset.mpr hv⟩

theorem WCC.card_finset_pos [Fintype V] {D : Digraph V} (W : D.WCC) : 0 < W.finset.card :=
  W.finset_nonempty.card_pos

theorem WCC.card_finset_eq_ncard [Fintype V] {D : Digraph V} (W : D.WCC) :
    W.finset.card = W.carrier.ncard := by rw [← W.coe_finset, Set.ncard_coe_finset]

theorem WCC.disjoint_finset_of_ne [Fintype V] {D : Digraph V} {W₁ W₂ : D.WCC} (hne : W₁ ≠ W₂) :
    Disjoint W₁.finset W₂.finset :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne ((WCC.mem_finset.mp h₁).symm.trans (WCC.mem_finset.mp h₂))

/-- The finite vertex sets of weakly connected components are pairwise disjoint. -/
theorem WCC.pairwise_disjoint_finset [Fintype V] (D : Digraph V) :
    Pairwise (fun W₁ W₂ : D.WCC ↦ Disjoint W₁.finset W₂.finset) :=
  fun _ _ hne ↦ WCC.disjoint_finset_of_ne hne

/-- The disjoint union of `W.finset` over all `W : D.WCC` equals `Finset.univ`. -/
theorem WCC.biUnion_finset [Fintype V] [DecidableEq V] {D : Digraph V} [Fintype D.WCC] :
    (Finset.univ : Finset D.WCC).biUnion WCC.finset = Finset.univ := by
  ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, WCC.mem_finset, iff_true]
  exact ⟨D.toWCC v, rfl⟩

theorem WCC.mem_finset_of_adj_left [Fintype V] {D : Digraph V} {W : D.WCC} {u v : V}
    (hu : u ∈ W.finset) (huv : D.Adj u v) : v ∈ W.finset :=
  WCC.mem_finset.mpr (WCC.mem_carrier_of_adj_left (WCC.mem_finset.mp hu) huv)

theorem WCC.mem_finset_of_adj_right [Fintype V] {D : Digraph V} {W : D.WCC} {u v : V}
    (hv : v ∈ W.finset) (huv : D.Adj u v) : u ∈ W.finset :=
  WCC.mem_finset.mpr (WCC.mem_carrier_of_adj_right (WCC.mem_finset.mp hv) huv)

/-- Canonical projection from `D.SCC` to the enclosing weakly connected component in `D.WCC`. -/
@[expose] def SCC.toWCC {D : Digraph V} (C : D.SCC) : D.WCC :=
  Quotient.liftOn C D.toWCC fun _ _ h ↦
    toWCC_eq_of_reflTransGen (nonempty_arrowWalk_iff_reflTransGen.mp h.1)

lemma SCC.toWCC_def (D : Digraph V) (v : V) : (D.toSCC v).toWCC = D.toWCC v := rfl

@[simp, grind =] theorem SCC.toWCC_toSCC (D : Digraph V) (v : V) :
    (D.toSCC v).toWCC = D.toWCC v := rfl

/-- The map `SCC.toWCC : D.SCC → D.WCC` is surjective. -/
theorem SCC.toWCC_surjective (D : Digraph V) : Surjective (SCC.toWCC (D := D)) := fun W ↦
  let ⟨v, hv⟩ := D.toWCC_surjective W; ⟨D.toSCC v, hv⟩

/-- Order-related strongly connected components project to the same weakly connected component. -/
theorem SCC.toWCC_eq_of_le {D : Digraph V} {C₁ C₂ : D.SCC} (h : C₁ ≤ C₂) :
    C₁.toWCC = C₂.toWCC := by
  obtain ⟨u, rfl⟩ := D.toSCC_surjective C₁
  obtain ⟨v, rfl⟩ := D.toSCC_surjective C₂
  exact toWCC_eq_of_toSCC_le h

/-- Every strongly connected component carrier is contained in its enclosing weak component. -/
theorem SCC.carrier_subset_toWCC_carrier {D : Digraph V} (C : D.SCC) :
    C.carrier ⊆ C.toWCC.carrier := fun v hv ↦ by
  have hv' : D.toSCC v = C := hv; rw [WCC.mem_carrier, ← hv', SCC.toWCC_toSCC]

theorem SCC.finset_subset_toWCC_finset [Fintype V] {D : Digraph V} (C : D.SCC) :
    C.finset ⊆ C.toWCC.finset := fun _ hv ↦
  WCC.mem_finset.mpr (C.carrier_subset_toWCC_carrier (SCC.mem_finset.mp hv))

end WeaklyConnectedComponents

section ReverseInvariance
variable {V : Type*}

/-- Weakly connected equivalence is invariant under arc reversal `D ↦ D.reverse`. -/
theorem toWCC_reverse_eq_iff {D : Digraph V} {u v : V} :
    D.reverse.toWCC u = D.reverse.toWCC v ↔ D.toWCC u = D.toWCC v := by
  rw [toWCC_eq_iff_reachable, toWCC_eq_iff_reachable, toSimpleGraphInclusive_reverse]

/-- Arc reversal reverses the reachability partial order on strongly connected components. -/
theorem toSCC_reverse_le_iff {D : Digraph V} {u v : V} :
    D.reverse.toSCC u ≤ D.reverse.toSCC v ↔ D.toSCC v ≤ D.toSCC u := by
  rw [toSCC_le_iff, toSCC_le_iff, reflTransGen_reverse_iff]

/-- Strongly connected equivalence is invariant under arc reversal `D ↦ D.reverse`. -/
theorem toSCC_reverse_eq_iff {D : Digraph V} {u v : V} :
    D.reverse.toSCC u = D.reverse.toSCC v ↔ D.toSCC u = D.toSCC v := by
  rw [toSCC_eq_iff, toSCC_eq_iff, reflTransGen_reverse_iff, reflTransGen_reverse_iff, and_comm]

/-- Canonical carrier-preserving bijection between `D.reverse.WCC` and `D.WCC`. -/
@[expose] def wccReverseEquiv (D : Digraph V) : D.reverse.WCC ≃ D.WCC where
  toFun W := W.lift D.toWCC fun _ _ p _ ↦
    toWCC_reverse_eq_iff.mp (SimpleGraph.ConnectedComponent.sound p.reachable)
  invFun W := W.lift D.reverse.toWCC fun _ _ p _ ↦
    toWCC_reverse_eq_iff.mpr (SimpleGraph.ConnectedComponent.sound p.reachable)
  left_inv W := W.ind fun _ ↦ rfl
  right_inv W := W.ind fun _ ↦ rfl

@[simp] theorem wccReverseEquiv_toWCC (D : Digraph V) (v : V) :
    D.wccReverseEquiv (D.reverse.toWCC v) = D.toWCC v := rfl

@[simp] theorem wccReverseEquiv_symm_toWCC (D : Digraph V) (v : V) :
    D.wccReverseEquiv.symm (D.toWCC v) = D.reverse.toWCC v := rfl

/-- `wccReverseEquiv` preserves vertex carriers identically. -/
theorem carrier_wccReverseEquiv (D : Digraph V) (W : D.reverse.WCC) :
    (D.wccReverseEquiv W).carrier = W.carrier := by
  obtain ⟨v, rfl⟩ := D.reverse.toWCC_surjective W
  ext u; simp only [wccReverseEquiv_toWCC, WCC.mem_carrier, toWCC_reverse_eq_iff]

/-- Canonical carrier-preserving bijection between `D.reverse.SCC` and `D.SCC`. -/
@[expose] def sccReverseEquiv (D : Digraph V) : D.reverse.SCC ≃ D.SCC where
  toFun C := Quotient.liftOn C D.toSCC fun _ _ h ↦
    toSCC_reverse_eq_iff.mp (toSCC_eq_iff.mpr
      ⟨nonempty_arrowWalk_iff_reflTransGen.mp h.1, nonempty_arrowWalk_iff_reflTransGen.mp h.2⟩)
  invFun C := Quotient.liftOn C D.reverse.toSCC fun _ _ h ↦
    toSCC_reverse_eq_iff.mpr (toSCC_eq_iff.mpr
      ⟨nonempty_arrowWalk_iff_reflTransGen.mp h.1, nonempty_arrowWalk_iff_reflTransGen.mp h.2⟩)
  left_inv C := by obtain ⟨v, rfl⟩ := D.reverse.toSCC_surjective C; rfl
  right_inv C := by obtain ⟨v, rfl⟩ := D.toSCC_surjective C; rfl

@[simp] theorem sccReverseEquiv_toSCC (D : Digraph V) (v : V) :
    D.sccReverseEquiv (D.reverse.toSCC v) = D.toSCC v := rfl

@[simp] theorem sccReverseEquiv_symm_toSCC (D : Digraph V) (v : V) :
    D.sccReverseEquiv.symm (D.toSCC v) = D.reverse.toSCC v := rfl

/-- `sccReverseEquiv` reverses the component reachability partial order. -/
theorem sccReverseEquiv_le_iff {D : Digraph V} {C₁ C₂ : D.reverse.SCC} :
    D.sccReverseEquiv C₁ ≤ D.sccReverseEquiv C₂ ↔ C₂ ≤ C₁ := by
  obtain ⟨u, rfl⟩ := D.reverse.toSCC_surjective C₁
  obtain ⟨v, rfl⟩ := D.reverse.toSCC_surjective C₂
  simp only [sccReverseEquiv_toSCC]; exact toSCC_reverse_le_iff.symm

/-- `sccReverseEquiv` preserves vertex carriers identically. -/
theorem carrier_sccReverseEquiv (D : Digraph V) (C : D.reverse.SCC) :
    (D.sccReverseEquiv C).carrier = C.carrier := by
  obtain ⟨v, rfl⟩ := D.reverse.toSCC_surjective C
  ext u; simp only [sccReverseEquiv_toSCC, SCC.mem_carrier, toSCC_reverse_eq_iff]

end ReverseInvariance

section SinksCompletenessEssential
variable {V : Type*}

/-- A strongly connected component `C : D.SCC` is a sink component if no condensation arc leaves
`C`. -/
@[expose] def SCC.IsSink {D : Digraph V} (C : D.SCC) : Prop := D.condensation.IsSink C

lemma SCC.isSink_def {D : Digraph V} (C : D.SCC) : C.IsSink = D.condensation.IsSink C := rfl

/-- A strongly connected component `C` is a sink iff its carrier is closed under outgoing arcs. -/
theorem SCC.isSink_iff_forall_adj {D : Digraph V} {C : D.SCC} :
    C.IsSink ↔ ∀ u ∈ C.carrier, ∀ v : V, D.Adj u v → v ∈ C.carrier := by
  constructor
  · intro h u hu v huv; by_contra hnot
    exact h (D.toSCC v) ⟨fun heq ↦ hnot heq.symm, u, v, hu, rfl, huv⟩
  · rintro h C' ⟨hne, u, v, hu, hv, huv⟩; exact hne ((h u hu v huv).symm.trans hv)

/-- A strongly connected component `C` is a sink iff its carrier is closed under reachability. -/
theorem SCC.isSink_iff_forall_reflTransGen {D : Digraph V} {C : D.SCC} :
    C.IsSink ↔ ∀ u ∈ C.carrier, ∀ v : V, ReflTransGen D.Adj u v → v ∈ C.carrier := by
  rw [SCC.isSink_iff_forall_adj]
  refine ⟨fun h u hu v huv ↦ ?_, fun h u hu v huv ↦ h u hu v (.single huv)⟩
  induction huv with
  | refl => exact hu
  | tail _ hxy ih => exact h _ ih _ hxy

/-- A strongly connected component `C` is a sink iff it is maximal in the reachability order. -/
theorem SCC.isSink_iff_maximal {D : Digraph V} {C : D.SCC} :
    C.IsSink ↔ ∀ C' : D.SCC, C ≤ C' → C' = C :=
  ⟨fun h _ hle ↦ h.eq_of_reflTransGen (reflTransGen_condensation_iff_le.mpr hle),
    fun h C' hadj ↦ hadj.1 (h C' (reflTransGen_condensation_iff_le.mp (.single hadj))).symm⟩

theorem SCC.isSink_iff_isMax {D : Digraph V} {C : D.SCC} : C.IsSink ↔ IsMax C := by
  rw [SCC.isSink_iff_maximal]
  exact ⟨fun h C' hle ↦ (h C' hle).le, fun h C' hle ↦ le_antisymm (h hle) hle⟩

theorem SCC.IsSink.mem_carrier_of_adj {D : Digraph V} {C : D.SCC} (h : C.IsSink) {u v : V}
    (hu : u ∈ C.carrier) (huv : D.Adj u v) : v ∈ C.carrier :=
  SCC.isSink_iff_forall_adj.mp h u hu v huv

theorem SCC.IsSink.mem_carrier_of_reflTransGen {D : Digraph V} {C : D.SCC} (h : C.IsSink)
    {u v : V} (hu : u ∈ C.carrier) (huv : ReflTransGen D.Adj u v) : v ∈ C.carrier :=
  SCC.isSink_iff_forall_reflTransGen.mp h u hu v huv

theorem SCC.IsSink.eq_of_le {D : Digraph V} {C C' : D.SCC} (h : C.IsSink) (hle : C ≤ C') :
    C' = C := SCC.isSink_iff_maximal.mp h C' hle

/-- If `S` is mutually reachable in `D` and closed under `D.Adj`, then for every `v ∈ S`,
`(D.toSCC v).carrier = S` and `(D.toSCC v).IsSink`. -/
theorem isSink_of_closed_adj {D : Digraph V} {S : Set V}
    (hstrong : ∀ u ∈ S, ∀ w ∈ S, ReflTransGen D.Adj u w)
    (hclosed : ∀ u ∈ S, ∀ w : V, D.Adj u w → w ∈ S) {v : V} (hv : v ∈ S) :
    (D.toSCC v).carrier = S ∧ (D.toSCC v).IsSink := by
  have hrt : ∀ u ∈ S, ∀ w : V, ReflTransGen D.Adj u w → w ∈ S := by
    intro u hu w huw; induction huw with
    | refl => exact hu
    | tail _ hxy ih => exact hclosed _ ih _ hxy
  have hcar : (D.toSCC v).carrier = S := by
    ext u; simp only [SCC.mem_carrier, toSCC_eq_iff]
    exact ⟨fun ⟨_, hvu⟩ ↦ hrt v hv u hvu, fun hu ↦ ⟨hstrong u hu v hv, hstrong v hv u hu⟩⟩
  refine ⟨hcar, SCC.isSink_iff_forall_adj.mpr fun u hu w huw ↦ ?_⟩
  rw [hcar] at hu ⊢; exact hclosed u hu w huw

/-- `D` is complete on `S` if every pair of distinct vertices in `S` is joined by an arc. -/
@[expose] def IsCompleteOn (D : Digraph V) (S : Set V) : Prop :=
  ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ S → u ≠ v → D.Adj u v

lemma isCompleteOn_def (D : Digraph V) (S : Set V) :
    D.IsCompleteOn S = ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ S → u ≠ v → D.Adj u v := rfl

@[grind =] theorem isCompleteOn_iff {D : Digraph V} {S : Set V} :
    D.IsCompleteOn S ↔ ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ S → u ≠ v → D.Adj u v := .rfl

theorem IsCompleteOn.mono_set {D : Digraph V} {S T : Set V} (hsub : T ⊆ S)
    (h : D.IsCompleteOn S) : D.IsCompleteOn T := fun _ hu _ hv hne ↦ h (hsub hu) (hsub hv) hne

theorem IsCompleteOn.mono {D₁ D₂ : Digraph V} {S : Set V} (hle : D₁ ≤ D₂)
    (h : D₁.IsCompleteOn S) : D₂.IsCompleteOn S := fun _ hu _ hv hne ↦ hle (h hu hv hne)

theorem isCompleteOn_subsingleton (D : Digraph V) {S : Set V} (hS : S.Subsingleton) :
    D.IsCompleteOn S := fun _ hu _ hv hne ↦ (hne (hS hu hv)).elim

/-- `D` is reflexively complete on `S` if every ordered pair `(u, v)` in `S` is an arc. -/
@[expose] def IsReflexiveCompleteOn (D : Digraph V) (S : Set V) : Prop :=
  ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ S → D.Adj u v

lemma isReflexiveCompleteOn_def (D : Digraph V) (S : Set V) :
    D.IsReflexiveCompleteOn S = ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ S → D.Adj u v := rfl

@[grind =] theorem isReflexiveCompleteOn_iff {D : Digraph V} {S : Set V} :
    D.IsReflexiveCompleteOn S ↔ ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ S → D.Adj u v := .rfl

theorem IsReflexiveCompleteOn.isCompleteOn {D : Digraph V} {S : Set V}
    (h : D.IsReflexiveCompleteOn S) : D.IsCompleteOn S := fun _ hu _ hv _ ↦ h hu hv

/-- On a vertex subset where every vertex has a self-loop, reflexive and loopless completeness
coincide. -/
theorem isReflexiveCompleteOn_iff_isCompleteOn_of_reflexive {D : Digraph V} {S : Set V}
    (hrefl : ∀ v ∈ S, D.Adj v v) : D.IsReflexiveCompleteOn S ↔ D.IsCompleteOn S := by
  refine ⟨IsReflexiveCompleteOn.isCompleteOn, fun h u hu v hv ↦ ?_⟩
  by_cases huv : u = v; exacts [huv ▸ hrefl u hu, h hu hv huv]

/-- If distinct `u, v ∈ C.carrier` lack the direct arc `(u, v)`, then `C` contains a third vertex
`w` distinct from both `u` and `v`. -/
theorem SCC.exists_ne_of_not_adj {D : Digraph V} {C : D.SCC} {u v : V} (hu : u ∈ C.carrier)
    (hv : v ∈ C.carrier) (hne : u ≠ v) (hnadj : ¬ D.Adj u v) :
    ∃ w ∈ C.carrier, w ≠ u ∧ w ≠ v := by
  have haux : ∀ {x : V}, ReflTransGen D.Adj x v → x ∈ C.carrier → x ≠ v → ¬ D.Adj x v →
      ∃ w ∈ C.carrier, w ≠ x ∧ w ≠ v := by
    intro x hxv
    refine ReflTransGen.head_induction_on hxv (fun _ hne' _ ↦ (hne' rfl).elim) ?_
    intro a b hab hbv ih ha hne' hnadj'
    by_cases hba : b = a; · subst hba; exact ih ha hne' hnadj'
    by_cases hbv_eq : b = v; · subst hbv_eq; exact (hnadj' hab).elim
    exact ⟨b, SCC.mem_carrier_of_reflTransGen_between ha hv (.single hab) hbv, hba, hbv_eq⟩
  exact haux (SCC.reflTransGen_of_mem_carrier hu hv) hu hne hnadj

/-- Every finite non-complete strongly connected component contains at least `3` vertices. -/
theorem three_le_ncard_of_not_isCompleteOn {D : Digraph V} {C : D.SCC} (hfin : C.carrier.Finite)
    (hnc : ¬ D.IsCompleteOn C.carrier) : 3 ≤ C.carrier.ncard := by
  rw [isCompleteOn_iff] at hnc; push Not at hnc
  obtain ⟨u, hu, v, hv, huv, hnadj⟩ := hnc
  obtain ⟨w, hw, hwu, hwv⟩ := SCC.exists_ne_of_not_adj hu hv huv hnadj
  have hsub : ({u, v, w} : Set V) ⊆ C.carrier := by
    intro x hx; rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({u, v, w} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
    · simp [hwv.symm]
    · simp [huv, hwu.symm]
  exact hcard ▸ Set.ncard_le_ncard hsub hfin

/-- Every finite non-complete SCC contains at least `2` vertices. -/
theorem two_le_ncard_of_not_isCompleteOn {D : Digraph V} {C : D.SCC} (hfin : C.carrier.Finite)
    (hnc : ¬ D.IsCompleteOn C.carrier) : 2 ≤ C.carrier.ncard :=
  Nat.le_of_succ_le (three_le_ncard_of_not_isCompleteOn hfin hnc)

/-- On a finite vertex type, every non-complete SCC has cardinality at least `3`. -/
theorem three_le_card_finset_of_not_isCompleteOn [Fintype V] {D : Digraph V} {C : D.SCC}
    (hnc : ¬ D.IsCompleteOn C.carrier) : 3 ≤ C.finset.card := by
  rw [SCC.card_finset_eq_ncard]; exact three_le_ncard_of_not_isCompleteOn (Set.toFinite _) hnc

/-- On a finite vertex type, every non-complete SCC has cardinality at least `2`. -/
theorem two_le_card_finset_of_not_isCompleteOn [Fintype V] {D : Digraph V} {C : D.SCC}
    (hnc : ¬ D.IsCompleteOn C.carrier) : 2 ≤ C.finset.card :=
  Nat.le_of_succ_le (three_le_card_finset_of_not_isCompleteOn hnc)

/-- Every strongly connected component of cardinality at most `2` is complete on its carrier. -/
theorem isCompleteOn_of_card_finset_le_two [Fintype V] {D : Digraph V} {C : D.SCC}
    (h : C.finset.card ≤ 2) : D.IsCompleteOn C.carrier := by
  by_contra hnc; have h3 := three_le_card_finset_of_not_isCompleteOn hnc; omega

/-- A vertex `v` is essential in `D` if every vertex reachable from `v` can reach `v` back. -/
@[expose] def IsEssential (D : Digraph V) (v : V) : Prop :=
  ∀ w : V, ReflTransGen D.Adj v w → ReflTransGen D.Adj w v

lemma isEssential_def (D : Digraph V) (v : V) :
    D.IsEssential v = ∀ w : V, ReflTransGen D.Adj v w → ReflTransGen D.Adj w v := rfl

@[grind =] theorem isEssential_iff {D : Digraph V} {v : V} :
    D.IsEssential v ↔ ∀ w : V, ReflTransGen D.Adj v w → ReflTransGen D.Adj w v := .rfl

/-- A vertex `v` is inessential in `D` if it is not essential. -/
@[expose] def IsInessential (D : Digraph V) (v : V) : Prop := ¬ D.IsEssential v

lemma isInessential_def (D : Digraph V) (v : V) : D.IsInessential v = ¬ D.IsEssential v := rfl

@[grind =] theorem isInessential_iff {D : Digraph V} {v : V} :
    D.IsInessential v ↔ ¬ D.IsEssential v := .rfl

theorem isInessential_iff_exists_not_reflTransGen {D : Digraph V} {v : V} :
    D.IsInessential v ↔ ∃ w : V, ReflTransGen D.Adj v w ∧ ¬ ReflTransGen D.Adj w v := by
  rw [isInessential_iff, isEssential_iff]; push Not; rfl

/-- A vertex `v` is essential iff its strongly connected component `D.toSCC v` is a sink. -/
theorem isEssential_iff_isSink_toSCC (D : Digraph V) (v : V) :
    D.IsEssential v ↔ (D.toSCC v).IsSink := by
  rw [isEssential_iff, SCC.isSink_iff_forall_reflTransGen]
  refine ⟨fun h u hu w huw ↦ ?_, fun h w hvw ↦ (toSCC_eq_iff.mp (h v rfl w hvw)).1⟩
  have hvw : ReflTransGen D.Adj v w := (toSCC_eq_iff.mp hu).2.trans huw
  exact toSCC_eq_iff.mpr ⟨h w hvw, hvw⟩

/-- A vertex `v` is inessential iff its strongly connected component is not a sink. -/
theorem isInessential_iff_not_isSink_toSCC (D : Digraph V) (v : V) :
    D.IsInessential v ↔ ¬ (D.toSCC v).IsSink := by
  rw [isInessential_iff, isEssential_iff_isSink_toSCC]

/-- The set of all essential vertices of `D`. -/
@[expose] def essentialSet (D : Digraph V) : Set V := {v | D.IsEssential v}

lemma essentialSet_def (D : Digraph V) : D.essentialSet = {v | D.IsEssential v} := rfl

@[simp, grind =] theorem mem_essentialSet_iff {D : Digraph V} {v : V} :
    v ∈ D.essentialSet ↔ D.IsEssential v := .rfl

/-- The set of all inessential vertices of `D`. -/
@[expose] def inessentialSet (D : Digraph V) : Set V := {v | D.IsInessential v}

lemma inessentialSet_def (D : Digraph V) : D.inessentialSet = {v | D.IsInessential v} := rfl

@[simp, grind =] theorem mem_inessentialSet_iff {D : Digraph V} {v : V} :
    v ∈ D.inessentialSet ↔ D.IsInessential v := .rfl

theorem inessentialSet_eq_compl_essentialSet (D : Digraph V) :
    D.inessentialSet = D.essentialSetᶜ := rfl

theorem disjoint_essentialSet_inessentialSet (D : Digraph V) :
    Disjoint D.essentialSet D.inessentialSet := disjoint_compl_right

theorem essentialSet_union_inessentialSet (D : Digraph V) :
    D.essentialSet ∪ D.inessentialSet = Set.univ := Set.union_compl_self D.essentialSet

/-- The essential set is closed under outgoing directed arcs. -/
theorem mem_essentialSet_of_adj {D : Digraph V} {u v : V} (hu : u ∈ D.essentialSet)
    (huv : D.Adj u v) : v ∈ D.essentialSet := by
  rw [mem_essentialSet_iff, isEssential_iff_isSink_toSCC] at hu ⊢
  exact (hu.mem_carrier_of_adj rfl huv) ▸ hu

/-- The essential set is closed under directed reachability. -/
theorem mem_essentialSet_of_reflTransGen {D : Digraph V} {u v : V} (hu : u ∈ D.essentialSet)
    (huv : ReflTransGen D.Adj u v) : v ∈ D.essentialSet := by
  induction huv with
  | refl => exact hu
  | tail _ hxy ih => exact mem_essentialSet_of_adj ih hxy

/-- Every vertex in a sink component belongs to `D.essentialSet`. -/
theorem SCC.carrier_subset_essentialSet_of_isSink {D : Digraph V} {C : D.SCC} (h : C.IsSink) :
    C.carrier ⊆ D.essentialSet := fun v hv ↦ by
  rw [mem_essentialSet_iff, isEssential_iff_isSink_toSCC]
  have hv' : D.toSCC v = C := hv; exact hv' ▸ h

/-- Every vertex in a non-sink component belongs to `D.inessentialSet`. -/
theorem SCC.carrier_subset_inessentialSet_of_not_isSink {D : Digraph V} {C : D.SCC}
    (h : ¬ C.IsSink) : C.carrier ⊆ D.inessentialSet := fun v hv ↦ by
  rw [mem_inessentialSet_iff, isInessential_iff_not_isSink_toSCC]
  have hv' : D.toSCC v = C := hv; exact hv' ▸ h

end SinksCompletenessEssential

section FiniteReachabilityAndSymmetry
variable {V : Type*}

/-- In a symmetric digraph, every strongly connected component is a sink component. -/
theorem isSink_of_isSymmetric {D : Digraph V} (h : D.IsSymmetric) (C : D.SCC) : C.IsSink := by
  rw [SCC.isSink_iff_forall_adj]
  exact fun _ hu _ huv ↦ (toSCC_eq_iff.mpr ⟨.single (h huv), .single huv⟩).trans hu

/-- In a symmetric digraph, every vertex is essential. -/
theorem isEssential_of_isSymmetric {D : Digraph V} (h : D.IsSymmetric) (v : V) : D.IsEssential v :=
  (isEssential_iff_isSink_toSCC D v).mpr (isSink_of_isSymmetric h (D.toSCC v))

/-- In a symmetric digraph, every vertex lies in `D.essentialSet`. -/
theorem essentialSet_eq_univ_of_isSymmetric {D : Digraph V} (h : D.IsSymmetric) :
    D.essentialSet = Set.univ := Set.eq_univ_of_forall (isEssential_of_isSymmetric h)

/-- In a symmetric digraph, `D.inessentialSet` is empty. -/
theorem inessentialSet_eq_empty_of_isSymmetric {D : Digraph V} (h : D.IsSymmetric) :
    D.inessentialSet = ∅ := by
  rw [inessentialSet_eq_compl_essentialSet, essentialSet_eq_univ_of_isSymmetric h, Set.compl_univ]

/-- On a finite vertex type, every strongly connected component reaches some sink component. -/
theorem exists_isSink_le [Finite V] (D : Digraph V) (C : D.SCC) :
    ∃ S : D.SCC, S.IsSink ∧ C ≤ S := by
  let U : Set D.SCC := {C' | C ≤ C'}
  have : Nonempty U := ⟨⟨C, show C ≤ C from le_rfl⟩⟩
  have hacyc : (D.condensation.induce U).IsAcyclic := (isAcyclic_condensation D).induce U
  obtain ⟨⟨S, hCS⟩, hsink⟩ := hacyc.exists_isSink
  refine ⟨S, fun C' hadj ↦ ?_, hCS⟩
  exact hsink ⟨C', hCS.trans (reflTransGen_condensation_iff_le.mp (.single hadj))⟩
    (induce_adj.mpr hadj)

/-- On a finite vertex type, every weakly connected component contains a sink SCC. -/
theorem exists_isSink_in_wcc [Finite V] (D : Digraph V) (W : D.WCC) :
    ∃ S : D.SCC, S.IsSink ∧ S.toWCC = W := by
  obtain ⟨v, hv⟩ := W.carrier_nonempty
  obtain ⟨S, hS, hle⟩ := D.exists_isSink_le (D.toSCC v)
  refine ⟨S, hS, ?_⟩; rw [← SCC.toWCC_eq_of_le hle, SCC.toWCC_toSCC]; exact hv

/-- On a finite vertex type, every vertex reaches some essential vertex along
`Relation.ReflTransGen D.Adj`. -/
theorem exists_path_to_essential [Finite V] (D : Digraph V) (v : V) :
    ∃ w ∈ D.essentialSet, ReflTransGen D.Adj v w := by
  obtain ⟨S, hS, hle⟩ := D.exists_isSink_le (D.toSCC v)
  obtain ⟨w, hw⟩ := S.carrier_nonempty
  exact ⟨w, SCC.carrier_subset_essentialSet_of_isSink hS hw, toSCC_le_iff.mp (hw.symm ▸ hle)⟩

/-- On a finite vertex type, every weakly connected component of `D.induce D.inessentialSet`
contains a vertex with an outgoing arc in `D` to some essential vertex. -/
theorem exists_adj_essential_of_inessential_wcc [Finite V] (D : Digraph V)
    (W : (D.induce D.inessentialSet).WCC) :
    ∃ u : D.inessentialSet, u ∈ W.carrier ∧ ∃ w ∈ D.essentialSet, D.Adj u.val w := by
  obtain ⟨x, hxW⟩ := W.carrier_nonempty
  obtain ⟨z, hz, hxz⟩ := D.exists_path_to_essential x.val
  have haux : ∀ {a : V}, ReflTransGen D.Adj a z → (ha : a ∈ D.inessentialSet) →
      (⟨a, ha⟩ : D.inessentialSet) ∈ W.carrier →
      ∃ u : D.inessentialSet, u ∈ W.carrier ∧ ∃ w ∈ D.essentialSet, D.Adj u.val w := by
    intro a haz
    refine ReflTransGen.head_induction_on haz (fun ha _ ↦ (ha hz).elim) ?_
    intro a b hab hbz ih ha haW
    by_cases hb : b ∈ D.essentialSet
    · exact ⟨⟨a, ha⟩, haW, b, hb, hab⟩
    · exact ih hb (WCC.mem_carrier_of_adj_left haW (induce_adj.mpr hab))
  exact haux hxz x.property hxW

end FiniteReachabilityAndSymmetry

section TopologicalOrdering
variable {V : Type*}

private theorem transGen_condensation_induce_not_isSink {D : Digraph V} {C₁ C₂ : D.SCC}
    (h₁ : ¬ C₁.IsSink) (h₂ : ¬ C₂.IsSink) (hlt : C₁ < C₂) :
    TransGen (D.condensation.induce {C : D.SCC | ¬ C.IsSink}).Adj ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ := by
  have haux : ∀ {X Y : D.SCC}, TransGen D.condensation.Adj X Y →
      (hX : ¬ X.IsSink) → (hY : ¬ Y.IsSink) →
      TransGen (D.condensation.induce {C : D.SCC | ¬ C.IsSink}).Adj ⟨X, hX⟩ ⟨Y, hY⟩ := by
    intro X Y h
    induction h with
    | single hadj => intro _ _; exact .single (induce_adj.mpr hadj)
    | @tail Z Y _ hZY ih =>
      intro hX hY
      have hZ : ¬ Z.IsSink := fun hZsink ↦
        hY (hZsink.eq_of_le (reflTransGen_condensation_iff_le.mp (.single hZY)) ▸ hZsink)
      exact (ih hX hZ).tail (induce_adj.mpr hZY)
  exact haux (transGen_condensation_iff_lt.mpr hlt) h₁ h₂

/-- **Sinks-first lower block-triangular ordering (`Fintype D.SCC` form)**: there exists a bijection
`e : D.SCC ≃ Fin (Fintype.card D.SCC)` placing all sink components at the initial segment
`< Nat.card {S : D.SCC // S.IsSink}` and strictly reversing the condensation reachability order. -/
theorem exists_scc_order_sinks_first_fintype {D : Digraph V} [Fintype D.SCC] :
    ∃ e : D.SCC ≃ Fin (Fintype.card D.SCC),
      (∀ C : D.SCC, (e C : ℕ) < Nat.card {S : D.SCC // S.IsSink} ↔ C.IsSink) ∧
      (∀ ⦃S C : D.SCC⦄, S.IsSink → ¬ C.IsSink → e S < e C) ∧
      (∀ ⦃C₁ C₂ : D.SCC⦄, C₁ < C₂ → e C₂ < e C₁) ∧
      (∀ ⦃C₁ C₂ : D.SCC⦄, C₁ ≤ C₂ → e C₂ ≤ e C₁) := by
  classical
  let k : ℕ := Fintype.card {C : D.SCC // C.IsSink}
  let m : ℕ := Fintype.card {C : D.SCC // ¬ C.IsSink}
  have hk_nat : Nat.card {S : D.SCC // S.IsSink} = k := Nat.card_eq_fintype_card
  let e₁ : {C : D.SCC // C.IsSink} ≃ Fin k := Fintype.equivFin _
  have hacyc : (D.condensation.induce {C : D.SCC | ¬ C.IsSink}).reverse.IsAcyclic :=
    ((isAcyclic_condensation D).induce {C : D.SCC | ¬ C.IsSink}).reverse
  obtain ⟨e₂, he₂⟩ := isAcyclic_iff_exists_equiv_fin.mp hacyc
  have he₂_lt : ∀ {a b : {C : D.SCC // ¬ C.IsSink}},
      TransGen (D.condensation.induce {C : D.SCC | ¬ C.IsSink}).Adj a b → e₂ b < e₂ a := by
    intro a b hab; induction hab with
    | single hadj => exact he₂ hadj
    | tail _ hxy ih => exact (he₂ hxy).trans ih
  let hsum : {C : D.SCC // C.IsSink} ⊕ {C : D.SCC // ¬ C.IsSink} ≃ D.SCC :=
    Equiv.sumCompl SCC.IsSink
  have hcard : k + m = Fintype.card D.SCC := by
    rw [← Fintype.card_sum]; exact Fintype.card_congr hsum
  let e : D.SCC ≃ Fin (Fintype.card D.SCC) :=
    hsum.symm.trans ((Equiv.sumCongr e₁ e₂).trans (finSumFinEquiv.trans (finCongr hcard)))
  have hval_sink : ∀ (C : D.SCC) (h : C.IsSink), (e C : ℕ) = (e₁ ⟨C, h⟩ : ℕ) := fun C h ↦ by
    have hsym : hsum.symm C = Sum.inl ⟨C, h⟩ := by apply hsum.injective; simp [hsum]
    simp [e, hsym]
  have hval_nonsink : ∀ (C : D.SCC) (h : ¬ C.IsSink), (e C : ℕ) = k + (e₂ ⟨C, h⟩ : ℕ) :=
    fun C h ↦ by
      have hsym : hsum.symm C = Sum.inr ⟨C, h⟩ := by apply hsum.injective; simp [hsum]
      simp [e, hsym]
  have hlt_iff : ∀ C : D.SCC, (e C : ℕ) < Nat.card {S : D.SCC // S.IsSink} ↔ C.IsSink := fun C ↦ by
    rw [hk_nat]; by_cases hC : C.IsSink
    · simp [hC, hval_sink C hC, (e₁ ⟨C, hC⟩).isLt]
    · simp [hC, hval_nonsink C hC]
  have hsink_lt : ∀ ⦃S C : D.SCC⦄, S.IsSink → ¬ C.IsSink → e S < e C := fun S C hS hC ↦ by
    rw [Fin.lt_def, hval_sink S hS, hval_nonsink C hC]
    exact Nat.lt_of_lt_of_le (e₁ ⟨S, hS⟩).isLt (Nat.le_add_right _ _)
  have hanti_lt : ∀ ⦃C₁ C₂ : D.SCC⦄, C₁ < C₂ → e C₂ < e C₁ := fun C₁ C₂ hlt ↦ by
    have h₁ : ¬ C₁.IsSink := fun hS ↦ hlt.ne (hS.eq_of_le hlt.le).symm
    by_cases h₂ : C₂.IsSink
    · exact hsink_lt h₂ h₁
    · rw [Fin.lt_def, hval_nonsink C₂ h₂, hval_nonsink C₁ h₁]
      exact Nat.add_lt_add_left (he₂_lt (transGen_condensation_induce_not_isSink h₁ h₂ hlt)) k
  refine ⟨e, hlt_iff, hsink_lt, hanti_lt, fun C₁ C₂ hle ↦ ?_⟩
  rcases hle.eq_or_lt with rfl | hlt; exacts [le_rfl, (hanti_lt hlt).le]

/-- **Sinks-first lower block-triangular ordering (`Nat.card` form)**: on any finite vertex type
`V`, there exists a bijection `e : D.SCC ≃ Fin (Nat.card D.SCC)` placing all sink components before
all non-sink components and strictly reversing the condensation reachability order. -/
theorem exists_scc_order_sinks_first [Finite V] (D : Digraph V) :
    ∃ e : D.SCC ≃ Fin (Nat.card D.SCC),
      (∀ C : D.SCC, (e C : ℕ) < Nat.card {S : D.SCC // S.IsSink} ↔ C.IsSink) ∧
      (∀ ⦃S C : D.SCC⦄, S.IsSink → ¬ C.IsSink → e S < e C) ∧
      (∀ ⦃C₁ C₂ : D.SCC⦄, C₁ < C₂ → e C₂ < e C₁) ∧
      (∀ ⦃C₁ C₂ : D.SCC⦄, C₁ ≤ C₂ → e C₂ ≤ e C₁) := by
  let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
  obtain ⟨e, h1, h2, h3, h4⟩ := exists_scc_order_sinks_first_fintype (D := D)
  have hcard : Fintype.card D.SCC = Nat.card D.SCC := (Nat.card_eq_fintype_card (α := D.SCC)).symm
  exact ⟨e.trans (finCongr hcard), fun C ↦ h1 C, fun _ _ hS hC ↦ Fin.lt_def.mpr (h2 hS hC),
    fun _ _ hlt ↦ Fin.lt_def.mpr (h3 hlt), fun _ _ hle ↦ Fin.le_def.mpr (h4 hle)⟩

/-- **Reverse topological numbering of SCCs (`Fintype D.SCC` form)**: bijection
`D.SCC ≃ Fin (Fintype.card D.SCC)` strictly reversing the condensation reachability order. -/
theorem exists_scc_equiv_fin_anti_fintype {D : Digraph V} [Fintype D.SCC] :
    ∃ e : D.SCC ≃ Fin (Fintype.card D.SCC),
      (∀ ⦃C₁ C₂ : D.SCC⦄, D.condensation.Adj C₁ C₂ → e C₂ < e C₁) ∧
      (∀ ⦃C₁ C₂ : D.SCC⦄, C₁ < C₂ → e C₂ < e C₁) ∧
      (∀ ⦃C₁ C₂ : D.SCC⦄, C₁ ≤ C₂ → e C₂ ≤ e C₁) := by
  obtain ⟨e, -, -, hlt, hle⟩ := exists_scc_order_sinks_first_fintype (D := D)
  exact ⟨e, fun _ _ hadj ↦ hlt (transGen_condensation_iff_lt.mp (.single hadj)), hlt, hle⟩

/-- **Reverse topological numbering of SCCs (`Nat.card` form)**: on any finite vertex type `V`,
bijection `D.SCC ≃ Fin (Nat.card D.SCC)` strictly reversing the condensation reachability order. -/
theorem exists_scc_equiv_fin_anti [Finite V] (D : Digraph V) :
    ∃ e : D.SCC ≃ Fin (Nat.card D.SCC),
      (∀ ⦃C₁ C₂ : D.SCC⦄, D.condensation.Adj C₁ C₂ → e C₂ < e C₁) ∧
      (∀ ⦃C₁ C₂ : D.SCC⦄, C₁ < C₂ → e C₂ < e C₁) ∧
      (∀ ⦃C₁ C₂ : D.SCC⦄, C₁ ≤ C₂ → e C₂ ≤ e C₁) := by
  obtain ⟨e, -, -, hlt, hle⟩ := exists_scc_order_sinks_first D
  exact ⟨e, fun _ _ hadj ↦ hlt (transGen_condensation_iff_lt.mp (.single hadj)), hlt, hle⟩

end TopologicalOrdering

section Witnesses

/-- The directed 3-cycle `0 → 1 → 2 → 0` on `Fin 3`. -/
@[expose] def cycleFinThree : Digraph (Fin 3) := ofArcSet {(0, 1), (1, 2), (2, 0)}

lemma cycleFinThree_def : cycleFinThree = ofArcSet {(0, 1), (1, 2), (2, 0)} := rfl

@[simp, grind =] theorem cycleFinThree_adj (u v : Fin 3) :
    cycleFinThree.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := by
  simp [cycleFinThree_def, ofArcSet_adj, Prod.mk.injEq]

/-- The directed 3-cycle `cycleFinThree` is strongly connected. -/
theorem isStronglyConnected_cycleFinThree : cycleFinThree.IsStronglyConnected := by
  have h01 : ReflTransGen cycleFinThree.Adj 0 1 := .single (by simp)
  have h12 : ReflTransGen cycleFinThree.Adj 1 2 := .single (by simp)
  have h20 : ReflTransGen cycleFinThree.Adj 2 0 := .single (by simp)
  intro u v; fin_cases u <;> fin_cases v
  exacts [.refl, h01, h01.trans h12, h12.trans h20, .refl, h12, h20, h20.trans h01, .refl]

/-- Nontrivial witness on `Fin 3` of a non-complete 3-vertex sink strongly connected component. -/
theorem exists_fin_three_noncomplete_sink_scc :
    ∃ (D : Digraph (Fin 3)) (C : D.SCC),
      C.IsSink ∧ ¬ D.IsCompleteOn C.carrier ∧ 3 ≤ C.finset.card := by
  refine ⟨cycleFinThree, cycleFinThree.toSCC 0, ?_, ?_, ?_⟩
  · have hcar : (cycleFinThree.toSCC 0).carrier = Set.univ := by
      ext v; simp only [SCC.mem_carrier, Set.mem_univ, iff_true, toSCC_eq_iff]
      exact ⟨isStronglyConnected_cycleFinThree v 0, isStronglyConnected_cycleFinThree 0 v⟩
    rw [SCC.isSink_iff_forall_adj, hcar]; intro _ _ _ _; trivial
  · intro hcomp
    have h2 : (2 : Fin 3) ∈ (cycleFinThree.toSCC 0).carrier := by
      rw [SCC.mem_carrier, toSCC_eq_iff]
      exact ⟨isStronglyConnected_cycleFinThree 2 0, isStronglyConnected_cycleFinThree 0 2⟩
    have hadj : cycleFinThree.Adj 0 2 := hcomp rfl h2 (by decide)
    simp at hadj
  · have hsub : (cycleFinThree.toSCC 0).finset = Finset.univ := by
      ext v; simp only [SCC.mem_finset, Finset.mem_univ, iff_true, toSCC_eq_iff]
      exact ⟨isStronglyConnected_cycleFinThree v 0, isStronglyConnected_cycleFinThree 0 v⟩
    rw [hsub]; decide

/-- The 3-vertex digraph with a bidirected 2-cycle `{0, 1}` and an incoming tail `2 → 0`. -/
@[expose] def twoCycleWithTailFinThree : Digraph (Fin 3) := ofArcSet {(0, 1), (1, 0), (2, 0)}

lemma twoCycleWithTailFinThree_def :
    twoCycleWithTailFinThree = ofArcSet {(0, 1), (1, 0), (2, 0)} := rfl

@[simp, grind =] theorem twoCycleWithTailFinThree_adj (u v : Fin 3) :
    twoCycleWithTailFinThree.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 0) := by
  simp [twoCycleWithTailFinThree_def, ofArcSet_adj, Prod.mk.injEq]

/-- Nontrivial witness on `Fin 3` featuring a 2-vertex complete sink component `{0, 1}` together
with a 1-vertex inessential component `{2}` lying in the same weakly connected component. -/
theorem exists_fin_three_complete_sink_and_inessential :
    ∃ D : Digraph (Fin 3),
      (D.toSCC 0).IsSink ∧ D.IsCompleteOn (D.toSCC 0).carrier ∧ (D.toSCC 0).finset.card = 2 ∧
      D.IsEssential 0 ∧ D.IsEssential 1 ∧ D.IsInessential 2 ∧
      ¬ (D.toSCC 2).IsSink ∧ D.toWCC 2 = D.toWCC 0 := by
  let S : Set (Fin 3) := {0, 1}
  have hstrong : ∀ u ∈ S, ∀ w ∈ S, ReflTransGen twoCycleWithTailFinThree.Adj u w := by
    intro u hu w hw
    rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
    exacts [.refl, .single (by simp), .single (by simp), .refl]
  have hclosed : ∀ u ∈ S, ∀ w : Fin 3, twoCycleWithTailFinThree.Adj u w → w ∈ S := by
    intro u hu w huw
    rcases hu with rfl | rfl <;>
    · simp only [twoCycleWithTailFinThree_adj] at huw
      rcases huw with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, _⟩ <;> first | exact .inl rfl | exact .inr rfl |
        exact absurd h (by decide)
  obtain ⟨hcar0, hsink0⟩ := isSink_of_closed_adj hstrong hclosed (v := (0 : Fin 3)) (.inl rfl)
  have h01 : twoCycleWithTailFinThree.toSCC 1 = twoCycleWithTailFinThree.toSCC 0 := by
    rw [← SCC.mem_carrier, hcar0]; exact .inr rfl
  have hfin0 : (twoCycleWithTailFinThree.toSCC 0).finset = {0, 1} := by
    ext v; rw [SCC.mem_finset, ← SCC.mem_carrier, hcar0]; simp [S]
  have hcard0 : (twoCycleWithTailFinThree.toSCC 0).finset.card = 2 := by rw [hfin0]; decide
  have h20 : twoCycleWithTailFinThree.Adj 2 0 := by simp
  have h2_not_mem : (2 : Fin 3) ∉ (twoCycleWithTailFinThree.toSCC 0).carrier := by
    rw [hcar0]; simp [S]
  have hnot_sink2 : ¬ (twoCycleWithTailFinThree.toSCC 2).IsSink := fun hs2 ↦
    h2_not_mem (hs2.mem_carrier_of_adj rfl h20).symm
  refine ⟨twoCycleWithTailFinThree, hsink0,
    isCompleteOn_of_card_finset_le_two (by omega), hcard0,
    (isEssential_iff_isSink_toSCC _ 0).mpr hsink0,
    (isEssential_iff_isSink_toSCC _ 1).mpr (h01.symm ▸ hsink0),
    (isInessential_iff_not_isSink_toSCC _ 2).mpr hnot_sink2,
    hnot_sink2, toWCC_eq_of_adj h20⟩

end Witnesses

end Digraph

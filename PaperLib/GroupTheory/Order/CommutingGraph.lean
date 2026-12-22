module

public import PaperLib.Combinatorics.SimpleGraph.SuperGraph
public import Mathlib.GroupTheory.Subgroup.Center

/-!
# Full Commuting Graphs and Order-Super-Commuting Graphs on Groups

This module develops the structural and metric theory of full commuting graphs, order-equivalence
super-commuting graphs, and reduced order-super-commuting graphs on arbitrary groups (following
Dalal, Mukherjee, and Patra, *Discrete Mathematics* 347 (2024), 113728):

1. **Full commuting graphs (`Group.fullCommutingGraph`)**: defined on the entire vertex set `G`
   (including central elements, in contrast with the center-removed commuting graph on
   `G \ Z(G)`), with adjacency `x ≠ y ∧ Commute x y`, characterization of universal vertices as
   elements of `Subgroup.center G`, connectedness, extended diameter `≤ 2`, completeness
   criterion for abelian groups, and isomorphism functoriality `MulEquiv.fullCommutingGraphIso`.
2. **Order-super-commuting graphs (`Group.orderSuperCommutingGraph`,
   `Group.reducedOrderSuperCommutingGraph`)**: construction as
   `(Group.fullCommutingGraph G).superGraph (Group.orderSetoid G)`, spanning subgraph inclusion,
   connectedness, extended diameter `≤ 2`, clique structure of conjugacy classes, centrality
   universality, reduced graph on non-universal vertices, and isomorphism functoriality
   `MulEquiv.orderSuperCommutingGraphIso` and `MulEquiv.reducedOrderSuperCommutingGraphIso`.

## Main declarations

* **Full commuting graphs**: `Group.fullCommutingGraph`, `Group.fullCommutingGraph_def`,
  `Group.fullCommutingGraph_adj`, `Group.isUniversal_fullCommutingGraph_iff_mem_center`,
  `Group.universalVerts_fullCommutingGraph`, `Group.connected_fullCommutingGraph`,
  `Group.ediam_fullCommutingGraph_le_two`, `Group.fullCommutingGraph_eq_top_iff`.
* **Order-super-commuting graphs**: `Group.orderSetoid`, `Group.orderSetoid_def`,
  `Group.orderSetoid_rel`, `Group.orderSuperCommutingGraph`, `Group.orderSuperCommutingGraph_def`,
  `Group.orderSuperCommutingGraph_adj`, `Group.fullCommutingGraph_le_orderSuperCommutingGraph`,
  `Group.connected_orderSuperCommutingGraph`, `Group.ediam_orderSuperCommutingGraph_le_two`,
  `Group.isClique_orderSuperCommutingGraph_conjugacyClass`,
  `Group.isUniversal_orderSuperCommutingGraph_of_mem_center`,
  `Group.isUniversal_orderSuperCommutingGraph_of_orderOf_eq`,
  `Group.reducedOrderSuperCommutingGraph`, `Group.reducedOrderSuperCommutingGraph_def`,
  `Group.reducedOrderSuperCommutingGraph_adj`.
* **Group isomorphism functoriality**: `MulEquiv.fullCommutingGraphIso`,
  `MulEquiv.fullCommutingGraphIso_apply`, `MulEquiv.fullCommutingGraphIso_symm_apply`,
  `MulEquiv.orderSuperCommutingGraphIso`, `MulEquiv.orderSuperCommutingGraphIso_apply`,
  `MulEquiv.orderSuperCommutingGraphIso_symm_apply`,
  `MulEquiv.reducedOrderSuperCommutingGraphIso`,
  `MulEquiv.reducedOrderSuperCommutingGraphIso_apply`,
  `MulEquiv.reducedOrderSuperCommutingGraphIso_symm_apply`.

## References

* Janko Bra ci c, Bojan Kuzma, *On the diameter of a super-order-commuting graph*,
  arXiv:2401.14335 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Group

section ExplicitGroup

/-- The **full commuting graph** of a group `G` on the entire vertex set `G` (including central
elements): two distinct elements `x ≠ y` are adjacent if and only if they commute (`Commute x y`).
-/
def fullCommutingGraph (G : Type*) [Group G] : SimpleGraph G where
  Adj x y := x ≠ y ∧ Commute x y
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of adjacency in `Group.fullCommutingGraph`. -/
theorem fullCommutingGraph_def (G : Type*) [Group G] :
    (fullCommutingGraph G).Adj = fun x y ↦ x ≠ y ∧ Commute x y := by rfl

/-- The **element-order equivalence relation** `orderOf x = orderOf y` on a group `G`. -/
noncomputable def orderSetoid (G : Type*) [Group G] : Setoid G := Setoid.ker orderOf

/-- Definitional unfolding of `Group.orderSetoid`. -/
theorem orderSetoid_def (G : Type*) [Group G] : orderSetoid G = Setoid.ker orderOf := by rfl

/-- The **order-super-commuting graph** of a group `G`, obtained as the super-graph of
`Group.fullCommutingGraph G` with respect to `Group.orderSetoid G`. -/
noncomputable def orderSuperCommutingGraph (G : Type*) [Group G] : SimpleGraph G :=
  (fullCommutingGraph G).superGraph (orderSetoid G)

/-- Definitional unfolding of `Group.orderSuperCommutingGraph`. -/
theorem orderSuperCommutingGraph_def (G : Type*) [Group G] :
    orderSuperCommutingGraph G = (fullCommutingGraph G).superGraph (orderSetoid G) := by rfl

/-- The **reduced order-super-commuting graph** of a group `G`, induced on the non-universal
vertices of `Group.orderSuperCommutingGraph G`. -/
noncomputable def reducedOrderSuperCommutingGraph (G : Type*) [Group G] :
    SimpleGraph (orderSuperCommutingGraph G).ReducedVerts :=
  (orderSuperCommutingGraph G).reducedGraph

/-- Definitional unfolding of `Group.reducedOrderSuperCommutingGraph`. -/
theorem reducedOrderSuperCommutingGraph_def (G : Type*) [Group G] :
    reducedOrderSuperCommutingGraph G = (orderSuperCommutingGraph G).reducedGraph := by rfl

end ExplicitGroup

section ImplicitGroup

variable {G : Type*} [Group G]

/-- Two elements `x, y : G` are adjacent in `Group.fullCommutingGraph G` iff `x ≠ y` and
`Commute x y`. -/
@[simp, grind =]
theorem fullCommutingGraph_adj {x y : G} :
    (fullCommutingGraph G).Adj x y ↔ x ≠ y ∧ Commute x y := Iff.rfl

/-- An element `x : G` is universal (dominant) in `Group.fullCommutingGraph G` if and only if `x`
belongs to the center `Subgroup.center G`. -/
theorem isUniversal_fullCommutingGraph_iff_mem_center {x : G} :
    (fullCommutingGraph G).IsUniversal x ↔ x ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff]
  refine ⟨fun h g ↦ ?_, fun hx y hxy ↦ ⟨hxy, (hx y).symm⟩⟩
  rcases eq_or_ne x g with rfl | hxg
  · rfl
  · exact (h hxg).2.symm.eq

/-- Two elements of `G` are related by `Group.orderSetoid G` iff they have equal `orderOf`. -/
@[simp, grind =]
theorem orderSetoid_rel {x y : G} :
    (orderSetoid G).r x y ↔ orderOf x = orderOf y := Iff.rfl

/-- Two elements `x, y : G` are adjacent in `Group.orderSuperCommutingGraph G` iff `x ≠ y` and
there exist commuting elements `u, v : G` with `orderOf u = orderOf x` and
`orderOf v = orderOf y`. -/
@[simp, grind =]
theorem orderSuperCommutingGraph_adj {x y : G} :
    (orderSuperCommutingGraph G).Adj x y ↔
      x ≠ y ∧ ∃ u v : G, orderOf u = orderOf x ∧ orderOf v = orderOf y ∧ Commute u v := by
  rw [orderSuperCommutingGraph, SimpleGraph.superGraph_adj]
  refine and_congr_right fun _ ↦ exists₂_congr fun u v ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro (rfl | ⟨_, hcomm⟩)
    · exact Commute.refl u
    · exact hcomm
  · intro hcomm
    rcases eq_or_ne u v with rfl | huv
    · exact Or.inl rfl
    · exact Or.inr ⟨huv, hcomm⟩

/-- Every conjugacy class `{y : G | IsConj x y}` forms a clique in
`Group.orderSuperCommutingGraph G`. -/
theorem isClique_orderSuperCommutingGraph_conjugacyClass (x : G) :
    (orderSuperCommutingGraph G).IsClique {y : G | IsConj x y} := by
  intro y₁ hy₁ y₂ hy₂ hne
  obtain ⟨c₁, hc₁⟩ := hy₁
  obtain ⟨c₂, hc₂⟩ := hy₂
  exact ((fullCommutingGraph G).isClique_superGraph_equivClass (orderSetoid G) x)
    hc₁.orderOf_eq.symm hc₂.orderOf_eq.symm hne

/-- Every central element of `G` is universal in `Group.orderSuperCommutingGraph G`. -/
theorem isUniversal_orderSuperCommutingGraph_of_mem_center {x : G} (hx : x ∈ Subgroup.center G) :
    (orderSuperCommutingGraph G).IsUniversal x :=
  (isUniversal_fullCommutingGraph_iff_mem_center.mpr hx).superGraph

/-- Any element `x : G` having the same order as a central element `y ∈ Subgroup.center G` is
universal in `Group.orderSuperCommutingGraph G`. -/
theorem isUniversal_orderSuperCommutingGraph_of_orderOf_eq {x y : G}
    (hy : y ∈ Subgroup.center G) (hxy : orderOf x = orderOf y) :
    (orderSuperCommutingGraph G).IsUniversal x :=
  (isUniversal_fullCommutingGraph_iff_mem_center.mpr hy).superGraph_of_equiv hxy

/-- Adjacency in `Group.reducedOrderSuperCommutingGraph G` coincides with ambient adjacency in
`Group.orderSuperCommutingGraph G`. -/
@[simp, grind =]
theorem reducedOrderSuperCommutingGraph_adj {x y : (orderSuperCommutingGraph G).ReducedVerts} :
    (reducedOrderSuperCommutingGraph G).Adj x y ↔
      (orderSuperCommutingGraph G).Adj x.val y.val := Iff.rfl

end ImplicitGroup

section GlobalGroupProps

/-- The universal vertex set of `Group.fullCommutingGraph G` coincides with `Subgroup.center G`. -/
theorem universalVerts_fullCommutingGraph (G : Type*) [Group G] :
    (fullCommutingGraph G).universalVerts = Subgroup.center G :=
  Set.ext fun _ ↦ isUniversal_fullCommutingGraph_iff_mem_center

/-- The full commuting graph of every group is connected (via the universal identity element
`1`). -/
theorem connected_fullCommutingGraph (G : Type*) [Group G] : (fullCommutingGraph G).Connected :=
  (isUniversal_fullCommutingGraph_iff_mem_center.mpr (Subgroup.one_mem _)).connected

/-- The full commuting graph of every group has extended diameter at most `2`. -/
theorem ediam_fullCommutingGraph_le_two (G : Type*) [Group G] :
    (fullCommutingGraph G).ediam ≤ 2 :=
  (isUniversal_fullCommutingGraph_iff_mem_center.mpr (Subgroup.one_mem _)).ediam_le_two

/-- The full commuting graph of `G` is complete (`⊤`) if and only if all elements of `G`
commute. -/
theorem fullCommutingGraph_eq_top_iff (G : Type*) [Group G] :
    fullCommutingGraph G = ⊤ ↔ ∀ x y : G, Commute x y := by
  rw [SimpleGraph.ext_iff]
  refine ⟨fun h x y ↦ ?_, fun h ↦ funext fun x ↦ funext fun y ↦ propext ?_⟩
  · rcases eq_or_ne x y with rfl | hxy
    · exact Commute.refl x
    · have hadj : (fullCommutingGraph G).Adj x y := by rw [h]; exact hxy
      exact hadj.2
  · exact ⟨fun hxy ↦ hxy.1, fun hxy ↦ ⟨hxy, h x y⟩⟩

/-- The full commuting graph of `G` is a spanning subgraph of
`Group.orderSuperCommutingGraph G`. -/
theorem fullCommutingGraph_le_orderSuperCommutingGraph (G : Type*) [Group G] :
    fullCommutingGraph G ≤ orderSuperCommutingGraph G :=
  (fullCommutingGraph G).le_superGraph (orderSetoid G)

/-- The order-super-commuting graph of every group is connected. -/
theorem connected_orderSuperCommutingGraph (G : Type*) [Group G] :
    (orderSuperCommutingGraph G).Connected :=
  (connected_fullCommutingGraph G).superGraph

/-- The order-super-commuting graph of every group has extended diameter at most `2`. -/
theorem ediam_orderSuperCommutingGraph_le_two (G : Type*) [Group G] :
    (orderSuperCommutingGraph G).ediam ≤ 2 :=
  (SimpleGraph.ediam_superGraph_le _ _).trans (ediam_fullCommutingGraph_le_two G)

end GlobalGroupProps

end Group

namespace MulEquiv

section GraphIso

variable {G H : Type*} [Group G] [Group H]

/-- A group isomorphism `e : G ≃* H` induces a graph isomorphism between full commuting graphs.
-/
def fullCommutingGraphIso (e : G ≃* H) :
    Group.fullCommutingGraph G ≃g Group.fullCommutingGraph H where
  toEquiv := e.toEquiv
  map_rel_iff' {x y} := by
    simp only [Group.fullCommutingGraph_adj]
    refine and_congr e.injective.ne_iff ?_
    change Commute (e x) (e y) ↔ Commute x y
    simp only [commute_iff_eq, ← map_mul, e.injective.eq_iff]

/-- Evaluation rule for `MulEquiv.fullCommutingGraphIso`. -/
@[simp]
theorem fullCommutingGraphIso_apply (e : G ≃* H) (x : G) :
    e.fullCommutingGraphIso x = e x := by rfl

/-- Inverse evaluation rule for `MulEquiv.fullCommutingGraphIso`. -/
@[simp]
theorem fullCommutingGraphIso_symm_apply (e : G ≃* H) (y : H) :
    e.fullCommutingGraphIso.symm y = e.symm y := by rfl

/-- A group isomorphism `e : G ≃* H` induces a graph isomorphism between
order-super-commuting graphs. -/
noncomputable def orderSuperCommutingGraphIso (e : G ≃* H) :
    Group.orderSuperCommutingGraph G ≃g Group.orderSuperCommutingGraph H :=
  e.fullCommutingGraphIso.superGraphIso fun x y ↦ by
    simp [Group.orderSetoid_rel, e.orderOf_eq]

/-- Evaluation rule for `MulEquiv.orderSuperCommutingGraphIso`. -/
@[simp]
theorem orderSuperCommutingGraphIso_apply (e : G ≃* H) (x : G) :
    e.orderSuperCommutingGraphIso x = e x := by rfl

/-- Inverse evaluation rule for `MulEquiv.orderSuperCommutingGraphIso`. -/
@[simp]
theorem orderSuperCommutingGraphIso_symm_apply (e : G ≃* H) (y : H) :
    e.orderSuperCommutingGraphIso.symm y = e.symm y := by rfl

/-- A group isomorphism `e : G ≃* H` induces a graph isomorphism between reduced
order-super-commuting graphs. -/
noncomputable def reducedOrderSuperCommutingGraphIso (e : G ≃* H) :
    Group.reducedOrderSuperCommutingGraph G ≃g Group.reducedOrderSuperCommutingGraph H :=
  e.orderSuperCommutingGraphIso.reducedGraphIso

/-- Evaluation rule for `MulEquiv.reducedOrderSuperCommutingGraphIso`. -/
@[simp]
theorem reducedOrderSuperCommutingGraphIso_apply (e : G ≃* H)
    (x : (Group.orderSuperCommutingGraph G).ReducedVerts) :
    e.reducedOrderSuperCommutingGraphIso x =
      ⟨e x.val, fun hd ↦
        x.property (e.orderSuperCommutingGraphIso.isUniversal_iff.mp
          (e.orderSuperCommutingGraphIso_apply x.val ▸ hd))⟩ := by ext; rfl

/-- Inverse evaluation rule for `MulEquiv.reducedOrderSuperCommutingGraphIso`. -/
@[simp]
theorem reducedOrderSuperCommutingGraphIso_symm_apply (e : G ≃* H)
    (y : (Group.orderSuperCommutingGraph H).ReducedVerts) :
    e.reducedOrderSuperCommutingGraphIso.symm y =
      ⟨e.symm y.val, fun hd ↦
        y.property (e.orderSuperCommutingGraphIso.symm.isUniversal_iff.mp
          (e.orderSuperCommutingGraphIso_symm_apply y.val ▸ hd))⟩ := by ext; rfl

end GraphIso

end MulEquiv

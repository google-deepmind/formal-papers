module

public import PaperLib.Combinatorics.SimpleGraph.BiconvexBipartite.Basic
public import PaperLib.Combinatorics.SimpleGraph.ChainGraph
public import Mathlib.Algebra.Group.End

import Mathlib.Data.Finset.Sort
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Permutation Graphs, Bipartite Permutation Graphs, and Chain Graphs

Reusable simple-graph theory under standard Lean axioms for permutation graphs
(`SimpleGraph.permutationGraph`, `SimpleGraph.IsPermutationGraph`), their linear-order and
`Fin`-permutation characterizations, and the structural hierarchy connecting chain graphs,
bipartite permutation graphs, and straight biconvex bipartite graphs
(`SimpleGraph.IsBiconvexSOrdering` and `SimpleGraph.IsBiconvexBipartite`).

## Main declarations

* **Permutation graphs**: `SimpleGraph.permutationGraph`, `SimpleGraph.permutationGraph_def`,
  `SimpleGraph.permutationGraph_adj`, `SimpleGraph.instDecidableRelPermutationGraphAdj`,
  `SimpleGraph.permutationGraph_adj_iff_comm`,
  `SimpleGraph.permutationGraph_adj_iff_ne_and_lt_iff`,
  `SimpleGraph.permutationGraph_refl_eq_bot`.
* **Permutation-graph predicate & characterizations**: `SimpleGraph.IsPermutationGraph`,
  `SimpleGraph.isPermutationGraph_def`, `SimpleGraph.isPermutationGraph_iff`,
  `SimpleGraph.isPermutationGraph_permutationGraph`, `SimpleGraph.Iso.isPermutationGraph_iff`,
  `SimpleGraph.isPermutationGraph_iff_exists_iso_permutationGraph`,
  `SimpleGraph.IsPermutationGraph.exists_linearOrders`,
  `SimpleGraph.isPermutationGraph_iff_exists_orderIso_linearOrders`,
  `SimpleGraph.isPermutationGraph_iff_exists_linearOrders`,
  `SimpleGraph.IsPermutationGraph.induce`,
  `SimpleGraph.isPermutationGraph_iff_exists_fin_perm`.
* **Bipartite permutation and chain graphs**:
  `SimpleGraph.IsBipartiteWith.isBiconvexSOrdering_of_isPermutationGraph`,
  `SimpleGraph.IsPermutationGraph.exists_isBiconvexSOrdering_of_isBipartite`,
  `SimpleGraph.IsPermutationGraph.isBiconvexBipartite_of_isBipartite`,
  `SimpleGraph.IsChainGraph.exists_isBiconvexSOrdering`,
  `SimpleGraph.IsChainGraph.isBiconvexBipartite`.
* **Concrete witnesses and separations**: `SimpleGraph.isPermutationGraph_bot`,
  `SimpleGraph.isPermutationGraph_top_fin`, `SimpleGraph.isPermutationGraph_pathGraph`,
  `SimpleGraph.isPermutationGraph_doubleStar`, `SimpleGraph.isBiconvexBipartite_doubleStar`,
  `SimpleGraph.isPermutationGraph_twoK2Graph`, `SimpleGraph.not_isPermutationGraph_subdividedClaw`.

## References

* Dhanyamol Antony, Anita Das, Shirish Gosavi, Dalu Jacob, Shashanka Kulamarva, *Spanning
  caterpillar in biconvex bipartite graphs*, arXiv:2312.10956 (2023) (source licensed under CC
  BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Permutation Graphs -/

section PermutationGraph

variable {ι : Type*}

/-- The **permutation graph** `permutationGraph π` of a permutation `π : Equiv.Perm ι` on a
linearly ordered index type `(ι, <)`: two indices `i` and `j` are adjacent iff `π` inverts their
order, i.e. `(i < j ∧ π j < π i) ∨ (j < i ∧ π i < π j)`. -/
def permutationGraph [LinearOrder ι] (π : Equiv.Perm ι) : SimpleGraph ι where
  Adj i j := (i < j ∧ π j < π i) ∨ (j < i ∧ π i < π j)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.elim (fun h' ↦ lt_irrefl _ h'.1) (fun h' ↦ lt_irrefl _ h'.1)⟩

/-- Adjacency characterization in `SimpleGraph.permutationGraph`: `i` and `j` are adjacent iff
`π` reverses their strict order. -/
@[simp, grind =] theorem permutationGraph_adj [LinearOrder ι] (π : Equiv.Perm ι) (i j : ι) :
    (permutationGraph π).Adj i j ↔ (i < j ∧ π j < π i) ∨ (j < i ∧ π i < π j) := Iff.rfl

/-- Definitional unfolding of `SimpleGraph.permutationGraph`. -/
lemma permutationGraph_def [LinearOrder ι] (π : Equiv.Perm ι) :
    (permutationGraph π).Adj = fun i j ↦ (i < j ∧ π j < π i) ∨ (j < i ∧ π i < π j) := by
  ext i j
  exact permutationGraph_adj π i j

/-- Decidable adjacency instance for `SimpleGraph.permutationGraph` from `[LinearOrder ι]`. -/
instance instDecidableRelPermutationGraphAdj [LinearOrder ι] (π : Equiv.Perm ι) :
    DecidableRel (permutationGraph π).Adj :=
  fun i j ↦ decidable_of_iff' ((i < j ∧ π j < π i) ∨ (j < i ∧ π i < π j))
    (permutationGraph_adj π i j)

/-- Symmetry equivalence for adjacency in `SimpleGraph.permutationGraph`. -/
theorem permutationGraph_adj_iff_comm [LinearOrder ι] (π : Equiv.Perm ι) (i j : ι) :
    (permutationGraph π).Adj i j ↔ (permutationGraph π).Adj j i :=
  (permutationGraph π).adj_comm i j

/-- Inversion characterization of adjacency in `SimpleGraph.permutationGraph`: `i` and `j` are
adjacent iff `i ≠ j` and `i < j ↔ π j < π i`. -/
theorem permutationGraph_adj_iff_ne_and_lt_iff [LinearOrder ι] (π : Equiv.Perm ι) (i j : ι) :
    (permutationGraph π).Adj i j ↔ i ≠ j ∧ (i < j ↔ π j < π i) := by
  rw [permutationGraph_adj]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hne_p : π j ≠ π i := π.injective.ne hlt.ne'
    rcases lt_trichotomy (π j) (π i) with hlt' | heq | hgt'
    · simp [hlt, hlt.ne, hlt']
    · exact False.elim (hne_p heq)
    · simp [hlt, hlt.not_gt, hgt'.not_gt]
  · simp
  · have hne_p : π j ≠ π i := π.injective.ne hgt.ne
    rcases lt_trichotomy (π j) (π i) with hlt' | heq | hgt'
    · simp [hgt, hgt.not_gt, hlt', hlt'.not_gt]
    · exact False.elim (hne_p heq)
    · simp [hgt, hgt.not_gt, hgt', hgt'.not_gt, hgt.ne']

/-- The permutation graph of the identity permutation `Equiv.refl ι` is the edgeless graph `⊥`. -/
@[simp] theorem permutationGraph_refl_eq_bot [LinearOrder ι] :
    permutationGraph (Equiv.refl ι) = ⊥ := by
  ext i j
  simp only [permutationGraph_adj, Equiv.refl_apply, bot_adj, iff_false, not_or, not_and]
  exact ⟨fun h ↦ h.not_gt, fun h ↦ h.not_gt⟩

end PermutationGraph

/-! ### 2. The `IsPermutationGraph` Predicate and Linear-Order Characterizations -/

section IsPermutationGraph

universe u

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A simple graph `G : SimpleGraph V` is a **permutation graph** if there exist a linear order
`lo : LinearOrder V` and a permutation `π : Equiv.Perm V` such that
`G = @permutationGraph V lo π`. -/
def IsPermutationGraph (G : SimpleGraph V) : Prop :=
  ∃ (lo : LinearOrder V) (π : Equiv.Perm V), G = @permutationGraph V lo π

/-- Logical characterization of `SimpleGraph.IsPermutationGraph`. -/
@[simp, grind =] theorem isPermutationGraph_iff :
    G.IsPermutationGraph ↔
      ∃ (lo : LinearOrder V) (π : Equiv.Perm V), G = @permutationGraph V lo π := Iff.rfl

/-- Definitional expansion of `SimpleGraph.IsPermutationGraph`. -/
lemma isPermutationGraph_def (G : SimpleGraph V) :
    G.IsPermutationGraph =
      ∃ (lo : LinearOrder V) (π : Equiv.Perm V), G = @permutationGraph V lo π :=
  propext isPermutationGraph_iff

/-- Every `permutationGraph π` satisfies `SimpleGraph.IsPermutationGraph`. -/
theorem isPermutationGraph_permutationGraph {ι : Type*} [LinearOrder ι] (π : Equiv.Perm ι) :
    (permutationGraph π).IsPermutationGraph := ⟨‹_›, π, rfl⟩

private lemma isPermutationGraph_of_iso (e : G ≃g H) (h : H.IsPermutationGraph) :
    G.IsPermutationGraph := by
  obtain ⟨loH, πH, rfl⟩ := h
  let loV : LinearOrder V := @LinearOrder.lift' V W loH e e.injective
  let πV : Equiv.Perm V := (e.toEquiv.trans πH).trans e.toEquiv.symm
  refine ⟨loV, πV, ?_⟩
  ext u v
  rw [← e.map_adj_iff]
  simp only [permutationGraph_adj]
  have hlt (x y : V) : @LT.lt V loV.toLT x y ↔ @LT.lt W loH.toLT (e x) (e y) := Iff.rfl
  have hπ (x : V) : e (πV x) = πH (e x) := e.apply_symm_apply _
  simp only [hlt, hπ]

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsPermutationGraph`. -/
theorem Iso.isPermutationGraph_iff (e : G ≃g H) :
    G.IsPermutationGraph ↔ H.IsPermutationGraph :=
  ⟨fun h ↦ isPermutationGraph_of_iso e.symm h, fun h ↦ isPermutationGraph_of_iso e h⟩

/-- `G : SimpleGraph V` (`V : Type u`) is a permutation graph iff `G` is isomorphic to
`permutationGraph π` for some linearly ordered index type `ι : Type u` and `π : Equiv.Perm ι`. -/
theorem isPermutationGraph_iff_exists_iso_permutationGraph {V : Type u} {G : SimpleGraph V} :
    G.IsPermutationGraph ↔
      ∃ (ι : Type u) (_ : LinearOrder ι) (π : Equiv.Perm ι),
        Nonempty (G ≃g permutationGraph π) := by
  refine ⟨fun ⟨lo, π, hG⟩ ↦ ⟨V, lo, π, ⟨hG ▸ Iso.refl⟩⟩, fun ⟨ι, lo, π, ⟨e⟩⟩ ↦ ?_⟩
  exact e.isPermutationGraph_iff.mpr (isPermutationGraph_permutationGraph π)

/-- Every permutation graph `G : SimpleGraph V` admits a pair of linear orders `(lo₁, lo₂)` on `V`
whose strict-order inversions characterize adjacency in `G`. -/
theorem IsPermutationGraph.exists_linearOrders (h : G.IsPermutationGraph) :
    ∃ (lo₁ lo₂ : LinearOrder V), ∀ u v : V,
      G.Adj u v ↔ u ≠ v ∧ (@LT.lt V lo₁.toLT u v ↔ @LT.lt V lo₂.toLT v u) := by
  obtain ⟨lo₁, π, rfl⟩ := h
  let lo₂ : LinearOrder V := @LinearOrder.lift' V V lo₁ π π.injective
  refine ⟨lo₁, lo₂, fun u v ↦ ?_⟩
  exact @permutationGraph_adj_iff_ne_and_lt_iff V lo₁ π u v

/-- A simple graph `G : SimpleGraph V` is a permutation graph iff there exist two order-isomorphic
linear orders `(lo₁, lo₂)` on `V` whose strict-order inversions characterize adjacency in `G`. -/
theorem isPermutationGraph_iff_exists_orderIso_linearOrders :
    G.IsPermutationGraph ↔
      ∃ (lo₁ lo₂ : LinearOrder V), Nonempty (@OrderIso V V lo₁.toLE lo₂.toLE) ∧
        ∀ u v : V, G.Adj u v ↔ u ≠ v ∧ (@LT.lt V lo₁.toLT u v ↔ @LT.lt V lo₂.toLT v u) := by
  refine ⟨fun h ↦ ?_, fun ⟨lo₁, lo₂, ⟨e⟩, hadj⟩ ↦ ?_⟩
  · obtain ⟨lo₁, π, rfl⟩ := h
    let lo₂ : LinearOrder V := @LinearOrder.lift' V V lo₁ π π.injective
    let e : @OrderIso V V lo₁.toLE lo₂.toLE :=
      { toEquiv := π.symm
        map_rel_iff' := fun {a b} ↦ by
          change @LE.le V lo₁.toLE (π (π.symm a)) (π (π.symm b)) ↔ @LE.le V lo₁.toLE a b
          simp }
    exact ⟨lo₁, lo₂, ⟨e⟩, fun u v ↦ @permutationGraph_adj_iff_ne_and_lt_iff V lo₁ π u v⟩
  · refine ⟨lo₁, e.toEquiv.symm, ?_⟩
    ext u v
    rw [hadj u v, @permutationGraph_adj_iff_ne_and_lt_iff V lo₁]
    have hle (x y : V) :
        @LE.le V lo₁.toLE (e.toEquiv.symm x) (e.toEquiv.symm y) ↔ @LE.le V lo₂.toLE x y := by
      have hmap := e.map_rel_iff' (a := e.toEquiv.symm x) (b := e.toEquiv.symm y)
      rw [e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply] at hmap
      exact hmap.symm
    have hlt (x y : V) :
        @LT.lt V lo₁.toLT (e.toEquiv.symm x) (e.toEquiv.symm y) ↔ @LT.lt V lo₂.toLT x y := by
      rw [lo₁.lt_iff_le_not_ge, lo₂.lt_iff_le_not_ge, hle x y, hle y x]
    simp only [hlt]

/-- On a finite vertex type `V`, `G` is a permutation graph iff there exist two linear orders
`(lo₁, lo₂)` on `V` whose strict-order inversions characterize adjacency in `G`. (Finiteness is
needed for the backward direction since arbitrary infinite linear orders need not be
order-isomorphic.) -/
theorem isPermutationGraph_iff_exists_linearOrders [Finite V] :
    G.IsPermutationGraph ↔
      ∃ (lo₁ lo₂ : LinearOrder V), ∀ u v : V,
        G.Adj u v ↔ u ≠ v ∧ (@LT.lt V lo₁.toLT u v ↔ @LT.lt V lo₂.toLT v u) := by
  refine ⟨IsPermutationGraph.exists_linearOrders, fun ⟨lo₁, lo₂, hadj⟩ ↦ ?_⟩
  let _ : Fintype V := Fintype.ofFinite V
  let e₁ : @OrderIso (Fin (Fintype.card V)) V _ lo₁.toLE :=
    @Fintype.orderIsoFinOfCardEq V lo₁ _ (Fintype.card V) rfl
  let e₂ : @OrderIso (Fin (Fintype.card V)) V _ lo₂.toLE :=
    @Fintype.orderIsoFinOfCardEq V lo₂ _ (Fintype.card V) rfl
  let e : @OrderIso V V lo₁.toLE lo₂.toLE :=
    { toEquiv := e₁.toEquiv.symm.trans e₂.toEquiv
      map_rel_iff' := fun {a b} ↦ by
        have h2 := e₂.map_rel_iff' (a := e₁.toEquiv.symm a) (b := e₁.toEquiv.symm b)
        have h1 := e₁.map_rel_iff' (a := e₁.toEquiv.symm a) (b := e₁.toEquiv.symm b)
        rw [e₁.toEquiv.apply_symm_apply, e₁.toEquiv.apply_symm_apply] at h1
        exact h2.trans h1.symm }
  exact isPermutationGraph_iff_exists_orderIso_linearOrders.mpr ⟨lo₁, lo₂, ⟨e⟩, hadj⟩

/-- Every finite induced subgraph `G.induce S` of a permutation graph `G` is a permutation graph.
(Finiteness of `S` is required because restricting an order-isomorphic pair of linear orders to an
infinite subset `S` can produce non-isomorphic linear orders on `S`.) -/
theorem IsPermutationGraph.induce (h : G.IsPermutationGraph) (S : Set V) [Finite S] :
    (G.induce S).IsPermutationGraph := by
  obtain ⟨lo₁, lo₂, hadj⟩ := h.exists_linearOrders
  let lo₁S : LinearOrder S := @LinearOrder.lift' S V lo₁ Subtype.val Subtype.coe_injective
  let lo₂S : LinearOrder S := @LinearOrder.lift' S V lo₂ Subtype.val Subtype.coe_injective
  refine isPermutationGraph_iff_exists_linearOrders.mpr ⟨lo₁S, lo₂S, fun u v ↦ ?_⟩
  change G.Adj u.val v.val ↔ u ≠ v ∧ (@LT.lt V lo₁.toLT u.val v.val ↔ @LT.lt V lo₂.toLT v.val u.val)
  rw [hadj u.val v.val, Subtype.coe_ne_coe]

/-- On a `Fintype V`, `G` is a permutation graph iff `G` is isomorphic to `permutationGraph π` for
some permutation `π : Equiv.Perm (Fin (Fintype.card V))`. -/
theorem isPermutationGraph_iff_exists_fin_perm [Fintype V] :
    G.IsPermutationGraph ↔
      ∃ π : Equiv.Perm (Fin (Fintype.card V)), Nonempty (G ≃g permutationGraph π) := by
  refine ⟨fun h ↦ ?_, fun ⟨π, ⟨e⟩⟩ ↦ ?_⟩
  · obtain ⟨lo, π, rfl⟩ := h
    let e : @OrderIso (Fin (Fintype.card V)) V _ lo.toLE :=
      @Fintype.orderIsoFinOfCardEq V lo _ (Fintype.card V) rfl
    let πFin : Equiv.Perm (Fin (Fintype.card V)) := (e.toEquiv.trans π).trans e.toEquiv.symm
    refine ⟨πFin, ⟨({ toEquiv := e.toEquiv.symm, map_rel_iff' := fun {u v} ↦ ?_ } :
      @permutationGraph V lo π ≃g permutationGraph πFin)⟩⟩
    change (permutationGraph πFin).Adj (e.symm u) (e.symm v) ↔ (@permutationGraph V lo π).Adj u v
    have hlt (x y : V) : e.symm x < e.symm y ↔ @LT.lt V lo.toLT x y :=
      @OrderIso.lt_iff_lt V (Fin (Fintype.card V)) lo.toPreorder _ e.symm x y
    have hπ (x : V) : πFin (e.symm x) = e.symm (π x) := by
      simp [πFin]
    simp only [permutationGraph_adj, hπ, hlt]
  · exact e.isPermutationGraph_iff.mpr (isPermutationGraph_permutationGraph π)

end IsPermutationGraph

/-! ### 3. Bipartite Permutation Graphs and Straight Biconvex Orderings -/

section BipartitePermutation

/-- Every covering bipartition `(A, B)` of a permutation graph `G` admits linear orders on `A` and
`B` (by restricting the first defining linear order of `G`) making `(A, B)` a biconvex `S`-ordering
of `G`. -/
theorem IsBipartiteWith.isBiconvexSOrdering_of_isPermutationGraph
    {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) (huniv : A ∪ B = Set.univ)
    (hperm : G.IsPermutationGraph) :
    ∃ (_ : LinearOrder A) (_ : LinearOrder B), G.IsBiconvexSOrdering A B := by
  obtain ⟨lo₁, lo₂, hadj⟩ := hperm.exists_linearOrders
  let ordA : LinearOrder A := @LinearOrder.lift' A V lo₁ Subtype.val Subtype.coe_injective
  let ordB : LinearOrder B := @LinearOrder.lift' B V lo₁ Subtype.val Subtype.coe_injective
  have indepA {x y : V} (hx : x ∈ A) (hy : y ∈ A) : ¬ G.Adj x y :=
    fun hxy ↦ Set.disjoint_left.mp hbip.disjoint hy (hbip.mem_of_mem_adj hx hxy)
  have indepB {x y : V} (hx : x ∈ B) (hy : y ∈ B) : ¬ G.Adj x y :=
    fun hxy ↦ Set.disjoint_right.mp hbip.disjoint hx (hbip.mem_of_mem_adj' hy hxy)
  have agree_of_not_adj {x y : V} (hnadj : ¬ G.Adj x y)
      (hlt : @LT.lt V lo₁.toLT x y) : @LT.lt V lo₂.toLT x y := by
    have hne : x ≠ y := @ne_of_lt V lo₁.toPreorder _ _ hlt
    have hnot : ¬ @LT.lt V lo₂.toLT y x := by
      intro hlt2
      exact hnadj ((hadj x y).mpr ⟨hne, iff_of_true hlt hlt2⟩)
    exact (@lt_or_gt_of_ne V lo₂ _ _ hne).resolve_right hnot
  have agree_le_of_not_adj {x y : V} (hnadj : ¬ G.Adj x y)
      (hle : @LE.le V lo₁.toLE x y) : @LE.le V lo₂.toLE x y := by
    rcases @eq_or_lt_of_le V lo₁.toPartialOrder _ _ hle with rfl | hlt
    · exact @le_refl V lo₂.toPreorder _
    · exact @le_of_lt V lo₂.toPreorder _ _ (agree_of_not_adj hnadj hlt)
  have adj_iff {x y : V} (hne : x ≠ y) :
      G.Adj x y ↔
        (@LT.lt V lo₁.toLT x y ∧ @LT.lt V lo₂.toLT y x) ∨
        (@LT.lt V lo₁.toLT y x ∧ @LT.lt V lo₂.toLT x y) := by
    rw [hadj x y]
    refine ⟨fun ⟨_, hiff⟩ ↦ ?_, fun h ↦ ⟨hne, ?_⟩⟩
    · rcases @lt_or_gt_of_ne V lo₁ _ _ hne with h1 | h1
      · exact .inl ⟨h1, hiff.mp h1⟩
      · refine .inr ⟨h1, (@lt_or_gt_of_ne V lo₂ _ _ hne).resolve_right fun h2 ↦ ?_⟩
        exact (@lt_asymm V lo₁.toPreorder _ _ h1) (hiff.mpr h2)
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
      · exact ⟨fun h1' ↦ False.elim ((@lt_asymm V lo₁.toPreorder _ _ h1) h1'),
          fun h2' ↦ False.elim ((@lt_asymm V lo₂.toPreorder _ _ h2) h2')⟩
  refine ⟨ordA, ordB, ⟨hbip, huniv, ?_, ?_⟩, ?_⟩
  · intro b hb
    refine @Set.OrdConnected.mk A ordA.toPreorder _ ?_
    rintro a₁ ha₁ a₃ ha₃ a₂ ⟨ha₂_1, ha₂_2⟩
    change G.Adj a₁.val b at ha₁
    change G.Adj a₃.val b at ha₃
    change @LE.le V lo₁.toLE a₁.val a₂.val at ha₂_1
    change @LE.le V lo₁.toLE a₂.val a₃.val at ha₂_2
    have ha₂_le₁ : @LE.le V lo₂.toLE a₁.val a₂.val :=
      agree_le_of_not_adj (indepA a₁.property a₂.property) ha₂_1
    have ha₂_le₃ : @LE.le V lo₂.toLE a₂.val a₃.val :=
      agree_le_of_not_adj (indepA a₂.property a₃.property) ha₂_2
    have hne₂ : a₂.val ≠ b := fun heq ↦ Set.disjoint_left.mp hbip.disjoint (heq ▸ a₂.property) hb
    rcases @lt_or_gt_of_ne V lo₁ _ _ hne₂ with h2b | hb2
    · have h1b : @LT.lt V lo₁.toLT a₁.val b :=
        @lt_of_le_of_lt V lo₁.toPreorder _ _ _ ha₂_1 h2b
      have hb1 : @LT.lt V lo₂.toLT b a₁.val := ((adj_iff (G.ne_of_adj ha₁)).mp ha₁).elim
        (fun h ↦ h.2) (fun h ↦ False.elim ((@lt_asymm V lo₁.toPreorder _ _ h1b) h.1))
      exact (adj_iff hne₂).mpr (.inl ⟨h2b, @lt_of_lt_of_le V lo₂.toPreorder _ _ _ hb1 ha₂_le₁⟩)
    · have hb3 : @LT.lt V lo₁.toLT b a₃.val :=
        @lt_of_lt_of_le V lo₁.toPreorder _ _ _ hb2 ha₂_2
      have h3b : @LT.lt V lo₂.toLT a₃.val b := ((adj_iff (G.ne_of_adj ha₃)).mp ha₃).elim
        (fun h ↦ False.elim ((@lt_asymm V lo₁.toPreorder _ _ hb3) h.1)) (fun h ↦ h.2)
      exact (adj_iff hne₂).mpr (.inr ⟨hb2, @lt_of_le_of_lt V lo₂.toPreorder _ _ _ ha₂_le₃ h3b⟩)
  · intro a ha
    refine @Set.OrdConnected.mk B ordB.toPreorder _ ?_
    rintro b₁ hb₁ b₃ hb₃ b₂ ⟨hb₂_1, hb₂_2⟩
    change G.Adj a b₁.val at hb₁
    change G.Adj a b₃.val at hb₃
    change @LE.le V lo₁.toLE b₁.val b₂.val at hb₂_1
    change @LE.le V lo₁.toLE b₂.val b₃.val at hb₂_2
    have hb₂_le₁ : @LE.le V lo₂.toLE b₁.val b₂.val :=
      agree_le_of_not_adj (indepB b₁.property b₂.property) hb₂_1
    have hb₂_le₃ : @LE.le V lo₂.toLE b₂.val b₃.val :=
      agree_le_of_not_adj (indepB b₂.property b₃.property) hb₂_2
    have hne₂ : a ≠ b₂.val := fun heq ↦ Set.disjoint_left.mp hbip.disjoint ha (heq ▸ b₂.property)
    rcases @lt_or_gt_of_ne V lo₁ _ _ hne₂ with ha2 | h2a
    · have ha3 : @LT.lt V lo₁.toLT a b₃.val :=
        @lt_of_lt_of_le V lo₁.toPreorder _ _ _ ha2 hb₂_2
      have h3a : @LT.lt V lo₂.toLT b₃.val a := ((adj_iff (G.ne_of_adj hb₃)).mp hb₃).elim
        (fun h ↦ h.2) (fun h ↦ False.elim ((@lt_asymm V lo₁.toPreorder _ _ ha3) h.1))
      exact (adj_iff hne₂).mpr (.inl ⟨ha2, @lt_of_le_of_lt V lo₂.toPreorder _ _ _ hb₂_le₃ h3a⟩)
    · have h1a : @LT.lt V lo₁.toLT b₁.val a :=
        @lt_of_le_of_lt V lo₁.toPreorder _ _ _ hb₂_1 h2a
      have ha1 : @LT.lt V lo₂.toLT a b₁.val := ((adj_iff (G.ne_of_adj hb₁)).mp hb₁).elim
        (fun h ↦ False.elim ((@lt_asymm V lo₁.toPreorder _ _ h1a) h.1)) (fun h ↦ h.2)
      exact (adj_iff hne₂).mpr (.inr ⟨h2a, @lt_of_lt_of_le V lo₂.toPreorder _ _ _ ha1 hb₂_le₁⟩)
  · intro a₁ a₂ b₁ b₂ ha hb h12 h21
    change @LT.lt V lo₁.toLT a₁.val a₂.val at ha
    change @LT.lt V lo₁.toLT b₁.val b₂.val at hb
    have ha₂ : @LT.lt V lo₂.toLT a₁.val a₂.val :=
        agree_of_not_adj (indepA a₁.property a₂.property) ha
    have hb₂ : @LT.lt V lo₂.toLT b₁.val b₂.val :=
        agree_of_not_adj (indepB b₁.property b₂.property) hb
    have hne11 : a₁.val ≠ b₁.val :=
        fun heq ↦ Set.disjoint_left.mp hbip.disjoint a₁.property (heq ▸ b₁.property)
    have hne22 : a₂.val ≠ b₂.val :=
        fun heq ↦ Set.disjoint_left.mp hbip.disjoint a₂.property (heq ▸ b₂.property)
    rcases (adj_iff (G.ne_of_adj h12)).mp h12 with ⟨ha1b2, hb2a1⟩ | ⟨hb2a1, ha1b2⟩ <;>
      rcases (adj_iff (G.ne_of_adj h21)).mp h21 with ⟨ha2b1, hb1a2⟩ | ⟨hb1a2, ha2b1⟩
    · exact .inl ((adj_iff hne11).mpr (.inl ⟨@lt_trans V lo₁.toPreorder _ _ _ ha ha2b1,
        @lt_trans V lo₂.toPreorder _ _ _ hb₂ hb2a1⟩))
    · exact False.elim ((@lt_irrefl V lo₂.toPreorder a₁.val)
        (@lt_trans V lo₂.toPreorder _ _ _ ha₂
          (@lt_trans V lo₂.toPreorder _ _ _ ha2b1 (@lt_trans V lo₂.toPreorder _ _ _ hb₂ hb2a1))))
    · exact False.elim ((@lt_irrefl V lo₁.toPreorder b₁.val)
        (@lt_trans V lo₁.toPreorder _ _ _ hb
          (@lt_trans V lo₁.toPreorder _ _ _ hb2a1 (@lt_trans V lo₁.toPreorder _ _ _ ha ha2b1))))
    · exact .inr ((adj_iff hne22).mpr (.inr ⟨@lt_trans V lo₁.toPreorder _ _ _ hb2a1 ha,
        @lt_trans V lo₂.toPreorder _ _ _ ha2b1 hb₂⟩))

/-- Every bipartite permutation graph admits a biconvex `S`-ordering. -/
theorem IsPermutationGraph.exists_isBiconvexSOrdering_of_isBipartite
    {V : Type*} {G : SimpleGraph V} (hperm : G.IsPermutationGraph) (hbip : G.IsBipartite) :
    ∃ (A B : Set V) (_ : LinearOrder A) (_ : LinearOrder B), G.IsBiconvexSOrdering A B := by
  obtain ⟨c⟩ := hbip
  let A : Set V := {v | c v = 0}
  let B : Set V := {v | c v = 1}
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun v hv0 hv1 ↦
    absurd ((hv0 : c v = 0).symm.trans (hv1 : c v = 1)) (by decide)
  have huniv : A ∪ B = Set.univ := Set.eq_univ_iff_forall.mpr fun v ↦ by
    have := (c v).isLt
    exact (by omega : (c v).val = 0 ∨ (c v).val = 1).imp Fin.ext Fin.ext
  have hbipWith : G.IsBipartiteWith A B :=
    { disjoint := hdisj
      mem_of_adj := fun {x y} hxy ↦ by
        have hne := c.valid hxy
        rcases Set.eq_univ_iff_forall.mp huniv x with hxA | hxB <;>
          rcases Set.eq_univ_iff_forall.mp huniv y with hyA | hyB
        exacts [absurd (hxA.trans hyA.symm) hne, .inl ⟨hxA, hyB⟩, .inr ⟨hxB, hyA⟩,
          absurd (hxB.trans hyB.symm) hne] }
  obtain ⟨ordA, ordB, hS⟩ := hbipWith.isBiconvexSOrdering_of_isPermutationGraph huniv hperm
  exact ⟨A, B, ordA, ordB, hS⟩

/-- Every bipartite permutation graph is biconvex bipartite. -/
theorem IsPermutationGraph.isBiconvexBipartite_of_isBipartite
    {V : Type*} {G : SimpleGraph V} (hperm : G.IsPermutationGraph) (hbip : G.IsBipartite) :
    G.IsBiconvexBipartite :=
  let ⟨_, _, _, _, hS⟩ := hperm.exists_isBiconvexSOrdering_of_isBipartite hbip
  hS.isBiconvexBipartite

end BipartitePermutation

/-! ### 4. Finite Chain Graphs as Straight Biconvex Bipartite Graphs -/

section ChainGraphBridge

/-- Every finite chain graph `G` admits a biconvex `S`-ordering: in any nested bipartition
`(A, B)`, ordering `A` in nondecreasing neighborhood size and `B` in nonincreasing neighborhood size
gives nested neighborhoods `(a₁ ≤ a₂ → N(a₁) ⊆ N(a₂))` and `(b₁ ≤ b₂ → N(b₂) ⊆ N(b₁))`. -/
theorem IsChainGraph.exists_isBiconvexSOrdering {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsChainGraph) :
    ∃ (A B : Set V) (_ : LinearOrder A) (_ : LinearOrder B), G.IsBiconvexSOrdering A B := by
  obtain ⟨A, B, hAB⟩ := isChainGraph_iff_exists_isNestedBipartition.mp hG
  let idxA : A ≃ Fin (Nat.card A) := Finite.equivFin A
  let idxB : B ≃ Fin (Nat.card B) := Finite.equivFin B
  let fA : A → ℕ ×ₗ Fin (Nat.card A) := fun a ↦ toLex ((G.neighborSet a.val).ncard, idxA a)
  let fB : B → ℕᵒᵈ ×ₗ Fin (Nat.card B) :=
    fun b ↦ toLex (OrderDual.toDual (G.neighborSet b.val).ncard, idxB b)
  have hfA_inj : Function.Injective fA := fun a₁ a₂ h ↦
    idxA.injective (congrArg (fun p : ℕ ×ₗ Fin (Nat.card A) ↦ (ofLex p).2) h)
  have hfB_inj : Function.Injective fB := fun b₁ b₂ h ↦
    idxB.injective (congrArg (fun p : ℕᵒᵈ ×ₗ Fin (Nat.card B) ↦ (ofLex p).2) h)
  let ordA : LinearOrder A := LinearOrder.lift' fA hfA_inj
  let ordB : LinearOrder B := LinearOrder.lift' fB hfB_inj
  have hsubA {a₁ a₂ : A} (hle : @LE.le A ordA.toLE a₁ a₂) :
      G.neighborSet a₁.val ⊆ G.neighborSet a₂.val := by
    have hcard : (G.neighborSet a₁.val).ncard ≤ (G.neighborSet a₂.val).ncard :=
      Prod.Lex.monotone_fst _ _ hle
    rcases hAB.2.2.1 a₁.property a₂.property with hsub | hsub
    · exact hsub
    · exact (Set.eq_of_subset_of_ncard_le hsub hcard (Set.toFinite _)).symm.subset
  have hsubB {b₁ b₂ : B} (hle : @LE.le B ordB.toLE b₁ b₂) :
      G.neighborSet b₂.val ⊆ G.neighborSet b₁.val := by
    have hcard : (G.neighborSet b₂.val).ncard ≤ (G.neighborSet b₁.val).ncard :=
      Prod.Lex.monotone_fst _ _ hle
    rcases hAB.2.2.2 b₁.property b₂.property with hsub | hsub
    · exact (Set.eq_of_subset_of_ncard_le hsub hcard (Set.toFinite _)).symm.subset
    · exact hsub
  refine ⟨A, B, ordA, ordB, ⟨⟨hAB.1, hAB.2.1, ?_, ?_⟩, ?_⟩⟩
  · intro b _
    refine @Set.OrdConnected.mk A ordA.toPreorder _ fun a₁ ha₁ a₃ _ a₂ ha₂ ↦ ?_
    exact hsubA ha₂.1 ha₁
  · intro a _
    refine @Set.OrdConnected.mk B ordB.toPreorder _ fun b₁ _ b₃ hb₃ b₂ hb₂ ↦ ?_
    exact (hsubB hb₂.2 (hb₃.symm : a ∈ G.neighborSet b₃.val)).symm
  · intro a₁ a₂ b₁ b₂ ha _ h12 _
    exact .inr (hsubA (@le_of_lt A ordA.toPreorder _ _ ha) h12)

/-- Every finite chain graph is biconvex bipartite. -/
theorem IsChainGraph.isBiconvexBipartite {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsChainGraph) : G.IsBiconvexBipartite :=
  let ⟨_, _, _, _, hS⟩ := hG.exists_isBiconvexSOrdering
  hS.isBiconvexBipartite

end ChainGraphBridge

/-! ### 5. Concrete Witnesses and Separating Examples -/

section Witnesses

/-- Every edgeless graph `⊥` is a permutation graph. -/
theorem isPermutationGraph_bot (V : Type*) : (⊥ : SimpleGraph V).IsPermutationGraph := by
  classical
  let lo : LinearOrder V := linearOrderOfSTO WellOrderingRel
  exact ⟨lo, Equiv.refl V, permutationGraph_refl_eq_bot.symm⟩

/-- Every finite complete graph `⊤ : SimpleGraph (Fin n)` is a permutation graph. -/
theorem isPermutationGraph_top_fin (n : ℕ) : (⊤ : SimpleGraph (Fin n)).IsPermutationGraph := by
  let rev : Equiv.Perm (Fin n) :=
    { toFun := Fin.rev, invFun := Fin.rev, left_inv := Fin.rev_rev, right_inv := Fin.rev_rev }
  have hrev (x : Fin n) : rev x = Fin.rev x := rfl
  refine ⟨inferInstance, rev, ?_⟩
  ext i j
  simp only [top_adj, permutationGraph_adj, hrev, Fin.rev_lt_rev]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.ne]
  · simp
  · simp [h, h.ne']

/-- Every finite path graph `pathGraph n` is a permutation graph. -/
theorem isPermutationGraph_pathGraph (n : ℕ) : (pathGraph n).IsPermutationGraph := by
  let f₁ : Fin n → ℕ := fun i ↦ if i.val % 2 = 0 then i.val + 1 else i.val - 1
  let f₂ : Fin n → ℕ := fun i ↦
    if i.val = 0 then 0 else if i.val % 2 = 1 then i.val + 1 else i.val - 1
  have hf₁ : Function.Injective f₁ := fun u v h ↦
    Fin.ext (by dsimp [f₁] at h; split_ifs at h <;> omega)
  have hf₂ : Function.Injective f₂ := fun u v h ↦
    Fin.ext (by dsimp [f₂] at h; split_ifs at h <;> omega)
  let lo₁ : LinearOrder (Fin n) := LinearOrder.lift' f₁ hf₁
  let lo₂ : LinearOrder (Fin n) := LinearOrder.lift' f₂ hf₂
  refine isPermutationGraph_iff_exists_linearOrders.mpr ⟨lo₁, lo₂, fun u v ↦ ?_⟩
  change (pathGraph n).Adj u v ↔ u ≠ v ∧ (f₁ u < f₁ v ↔ f₂ v < f₂ u)
  rw [pathGraph_adj, Fin.ne_iff_vne]
  dsimp only [f₁, f₂]
  split_ifs <;> omega

/-- Every double star `doubleStar m n` is a permutation graph. -/
theorem isPermutationGraph_doubleStar (m n : ℕ) : (doubleStar m n).IsPermutationGraph := by
  let f₁ : Option (Fin m) ⊕ Option (Fin n) → ℕ
    | .inl (some i) => i.val
    | .inr none => m
    | .inl none => m + 1
    | .inr (some j) => m + 2 + j.val
  let f₂ : Option (Fin m) ⊕ Option (Fin n) → ℕ
    | .inl none => 0
    | .inl (some i) => 1 + i.val
    | .inr (some j) => m + 1 + j.val
    | .inr none => m + n + 1
  have hf₁ : Function.Injective f₁ := by
    rintro ((_ | i) | (_ | j)) ((_ | i') | (_ | j')) h <;> dsimp [f₁] at h <;>
      simp only [Sum.inl.injEq, Sum.inr.injEq, Option.some.injEq, reduceCtorEq] <;>
      first | exact Fin.ext (by omega) | omega
  have hf₂ : Function.Injective f₂ := by
    rintro ((_ | i) | (_ | j)) ((_ | i') | (_ | j')) h <;> dsimp [f₂] at h <;>
      simp only [Sum.inl.injEq, Sum.inr.injEq, Option.some.injEq, reduceCtorEq] <;>
      first | exact Fin.ext (by omega) | omega
  refine isPermutationGraph_iff_exists_linearOrders.mpr
    ⟨LinearOrder.lift' f₁ hf₁, LinearOrder.lift' f₂ hf₂, fun u v ↦ ?_⟩
  change (doubleStar m n).Adj u v ↔ u ≠ v ∧ (f₁ u < f₁ v ↔ f₂ v < f₂ u)
  rcases u with (_ | i) | (_ | j) <;> rcases v with (_ | i') | (_ | j') <;>
    simp only [doubleStar_adj_inl_inl, doubleStar_adj_inl_inr, doubleStar_adj_inr_inl,
      doubleStar_adj_inr_inr, f₁, f₂, ne_eq, Sum.inl.injEq, Sum.inr.injEq, Option.some.injEq,
      reduceCtorEq, not_false_eq_true, not_true_eq_false, true_and, and_true, false_and,
      and_false, or_false, or_true, Fin.ext_iff] <;>
    first
    | exact ⟨fun h ↦ False.elim h, fun h ↦ by omega⟩
    | exact ⟨fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩, fun _ ↦ trivial⟩

/-- Every double star `doubleStar m n` is biconvex bipartite. -/
theorem isBiconvexBipartite_doubleStar (m n : ℕ) : (doubleStar m n).IsBiconvexBipartite :=
  (isChainGraph_doubleStar m n).isBiconvexBipartite

/-- `twoK2Graph` is a bipartite permutation graph (showing bipartite permutation graphs strictly
contain chain graphs). -/
theorem isPermutationGraph_twoK2Graph : twoK2Graph.IsPermutationGraph := by
  let f₁ : Fin 2 ⊕ Fin 2 → ℕ
    | .inl i => i.val
    | .inr j => 2 + j.val
  let f₂ : Fin 2 ⊕ Fin 2 → ℕ
    | .inl i => 1 - i.val
    | .inr j => 3 - j.val
  have hf₁ : Function.Injective f₁ := by
    rintro (i | j) (i' | j') h <;> dsimp [f₁] at h <;>
      first | exact congrArg Sum.inl (Fin.ext (by omega))
            | exact congrArg Sum.inr (Fin.ext (by omega)) | omega
  have hf₂ : Function.Injective f₂ := by
    rintro (i | j) (i' | j') h <;> dsimp [f₂] at h <;>
      first | exact congrArg Sum.inl (Fin.ext (by omega))
            | exact congrArg Sum.inr (Fin.ext (by omega)) | omega
  refine isPermutationGraph_iff_exists_linearOrders.mpr
    ⟨LinearOrder.lift' f₁ hf₁, LinearOrder.lift' f₂ hf₂, fun u v ↦ ?_⟩
  change twoK2Graph.Adj u v ↔ u ≠ v ∧ (f₁ u < f₁ v ↔ f₂ v < f₂ u)
  revert u v; decide

/-- The `7`-vertex subdivided claw `subdividedClaw` is a bipartite (and convex bipartite) tree
that is not a permutation graph. -/
theorem not_isPermutationGraph_subdividedClaw : ¬ subdividedClaw.IsPermutationGraph :=
  fun h ↦ not_isBiconvexBipartite_subdividedClaw
    (h.isBiconvexBipartite_of_isBipartite isConvexBipartite_subdividedClaw.isBipartite)

end Witnesses

end SimpleGraph

end

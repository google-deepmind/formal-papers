module

public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.Rays
public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FinCases

/-!
# Covering Maps of Simple Graphs, Disjoint Tree-Lifting, and Tame Fibres

Textbook theory of weak and strong covering maps of simple graphs, subtree lifts, disjoint
tree-lifting, tame and bounded fibres, free isometric group-action quotients, automatic tameness
on quasi-transitive graphs (Martineau--Severo), and the uniform duplicated-exit lemma.

## Main declarations

* **Weak and strong covering maps**:
  `PaperLib.SimpleGraph.IsWeakCovering`, `PaperLib.SimpleGraph.isWeakCovering_iff`,
  `PaperLib.SimpleGraph.IsStrongCovering`, `PaperLib.SimpleGraph.isStrongCovering_iff`,
  `PaperLib.SimpleGraph.IsStrongCovering.isWeakCovering`,
  `PaperLib.SimpleGraph.isStrongCovering_id`,
  `PaperLib.SimpleGraph.isWeakCovering_id`, `PaperLib.SimpleGraph.Iso.isStrongCovering`,
  `PaperLib.SimpleGraph.IsWeakCovering.comp`, `PaperLib.SimpleGraph.IsStrongCovering.comp`,
  `PaperLib.SimpleGraph.IsWeakCovering.edist_le`, `PaperLib.SimpleGraph.IsWeakCovering.dist_le`,
  `PaperLib.SimpleGraph.IsWeakCovering.exists_walk_lift`,
  `PaperLib.SimpleGraph.IsWeakCovering.image_metricBall`,
  `PaperLib.SimpleGraph.IsWeakCovering.surjective`,
  `PaperLib.SimpleGraph.IsStrongCovering.existsUnique_walk_lift`.
* **Subtree lifts, disjoint tree-lifting, tame fibres, and bounded fibres**:
  `PaperLib.SimpleGraph.IsSubgraphLift`, `PaperLib.SimpleGraph.isSubgraphLift_iff`,
  `PaperLib.SimpleGraph.IsSubgraphLift.iso`, `PaperLib.SimpleGraph.IsSubgraphLift.isTree`,
  `PaperLib.SimpleGraph.HasDisjointTreeLifting`,
  `PaperLib.SimpleGraph.hasDisjointTreeLifting_iff`, `PaperLib.SimpleGraph.HasTameFibres`,
  `PaperLib.SimpleGraph.hasTameFibres_iff`, `PaperLib.SimpleGraph.HasBoundedFibres`,
  `PaperLib.SimpleGraph.hasBoundedFibres_iff`,
  `PaperLib.SimpleGraph.IsWeakCovering.exists_subtreeLift`,
  `PaperLib.SimpleGraph.IsWeakCovering.edist_le_add_of_fibre_bound`,
  `PaperLib.SimpleGraph.IsWeakCovering.preimage_metricBall_subset`,
  `PaperLib.SimpleGraph.HasBoundedFibres.finite_preimage`.
* **Strong coverings and free isometric group quotients**:
  `PaperLib.SimpleGraph.IsStrongCovering.hasDisjointTreeLifting`,
  `PaperLib.SimpleGraph.orbitQuotientGraph`, `PaperLib.SimpleGraph.orbitQuotientMk`,
  `PaperLib.SimpleGraph.isWeakCovering_orbitQuotientMk`,
  `PaperLib.SimpleGraph.hasDisjointTreeLifting_orbitQuotientMk`.
* **Automatic tameness and uniform duplicated exits**:
  `PaperLib.SimpleGraph.IsWeakCovering.injective_of_iso`,
  `PaperLib.SimpleGraph.IsWeakCovering.hasTameFibres_of_isQuasiTransitive`,
  `PaperLib.SimpleGraph.liftCluster`, `PaperLib.SimpleGraph.IsWeakCovering.exists_duplicated_exits`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Weak and Strong Covering Maps -/

section CoveringMaps

variable {V W U : Type*}

/-- A map `π : V → W` between simple graphs `G` and `H` is a **weak covering map** if it is
1-Lipschitz on edges and satisfies weak neighbor lifting: every neighbor `u` of `π x` in `H`
lifts to at least one neighbor `y` of `x` in `G` with `π y = u`. -/
@[expose] def IsWeakCovering (G : SimpleGraph V) (H : SimpleGraph W) (π : V → W) : Prop :=
  (∀ ⦃x y : V⦄, G.Adj x y → π x = π y ∨ H.Adj (π x) (π y)) ∧
  (∀ (x : V) (u : W), H.Adj (π x) u → ∃ y : V, G.Adj x y ∧ π y = u)

/-- Logical characterization of `PaperLib.SimpleGraph.IsWeakCovering`. -/
lemma isWeakCovering_iff {G : SimpleGraph V} {H : SimpleGraph W} {π : V → W} :
    IsWeakCovering G H π ↔
      (∀ ⦃x y : V⦄, G.Adj x y → π x = π y ∨ H.Adj (π x) (π y)) ∧
      (∀ (x : V) (u : W), H.Adj (π x) u → ∃ y : V, G.Adj x y ∧ π y = u) := Iff.rfl

/-- A map `π : V → W` between simple graphs `G` and `H` is a **strong covering map** if it is a
graph homomorphism (`G.Adj x y → H.Adj (π x) (π y)`) and every neighbor `u` of `π x` in `H` lifts
to a unique neighbor `y` of `x` in `G` with `π y = u`. -/
@[expose] def IsStrongCovering (G : SimpleGraph V) (H : SimpleGraph W) (π : V → W) : Prop :=
  (∀ ⦃x y : V⦄, G.Adj x y → H.Adj (π x) (π y)) ∧
  (∀ (x : V) (u : W), H.Adj (π x) u → ∃! y : V, G.Adj x y ∧ π y = u)

/-- Logical characterization of `PaperLib.SimpleGraph.IsStrongCovering`. -/
lemma isStrongCovering_iff {G : SimpleGraph V} {H : SimpleGraph W} {π : V → W} :
    IsStrongCovering G H π ↔
      (∀ ⦃x y : V⦄, G.Adj x y → H.Adj (π x) (π y)) ∧
      (∀ (x : V) (u : W), H.Adj (π x) u → ∃! y : V, G.Adj x y ∧ π y = u) := Iff.rfl

/-- Every strong covering map is a weak covering map. -/
theorem IsStrongCovering.isWeakCovering {G : SimpleGraph V} {H : SimpleGraph W} {π : V → W}
    (h : IsStrongCovering G H π) : IsWeakCovering G H π :=
  ⟨fun _ _ hadj ↦ Or.inr (h.1 hadj), fun x u hxu ↦ let ⟨y, hy, _⟩ := h.2 x u hxu; ⟨y, hy⟩⟩

/-- The identity map is a strong covering map. -/
lemma isStrongCovering_id (G : SimpleGraph V) : IsStrongCovering G G id :=
  ⟨fun _ _ h ↦ h, fun _ u h ↦ ⟨u, ⟨h, rfl⟩, fun _ ⟨_, heq⟩ ↦ heq⟩⟩

/-- The identity map is a weak covering map. -/
lemma isWeakCovering_id (G : SimpleGraph V) : IsWeakCovering G G id :=
  (isStrongCovering_id G).isWeakCovering

/-- Every graph isomorphism is a strong covering map. -/
lemma Iso.isStrongCovering {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsStrongCovering G H e :=
  ⟨fun _ _ h ↦ e.map_rel_iff.mpr h, fun _ u h ↦
    ⟨e.symm u, ⟨e.map_rel_iff.mp (by simpa using h), e.apply_symm_apply u⟩,
      fun y ⟨_, hy⟩ ↦ by simpa [hy] using (e.symm_apply_apply y).symm⟩⟩

/-- Weak covering maps are closed under composition. -/
theorem IsWeakCovering.comp {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}
    {π₁ : V → W} {π₂ : W → U}
    (h₂ : IsWeakCovering H K π₂) (h₁ : IsWeakCovering G H π₁) :
    IsWeakCovering G K (π₂ ∘ π₁) := by
  refine ⟨fun x y hxy ↦ ?_, fun x u hxu ↦ ?_⟩
  · rcases h₁.1 hxy with heq | hadj
    · exact Or.inl (congrArg π₂ heq)
    · exact h₂.1 hadj
  · obtain ⟨w, hw, rfl⟩ := h₂.2 (π₁ x) u hxu
    obtain ⟨y, hy, rfl⟩ := h₁.2 x w hw
    exact ⟨y, hy, rfl⟩

/-- Strong covering maps are closed under composition. -/
theorem IsStrongCovering.comp {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}
    {π₁ : V → W} {π₂ : W → U}
    (h₂ : IsStrongCovering H K π₂) (h₁ : IsStrongCovering G H π₁) :
    IsStrongCovering G K (π₂ ∘ π₁) := by
  refine ⟨fun _ _ hxy ↦ h₂.1 (h₁.1 hxy), fun x u hxu ↦ ?_⟩
  obtain ⟨w, ⟨hw, hwu⟩, hw_uniq⟩ := h₂.2 (π₁ x) u hxu
  obtain ⟨y, ⟨hy, hyw⟩, hy_uniq⟩ := h₁.2 x w hw
  exact ⟨y, ⟨hy, by simp [Function.comp_apply, hyw, hwu]⟩, fun y' ⟨hy', hy'u⟩ ↦
    hy_uniq y' ⟨hy', hw_uniq (π₁ y') ⟨h₁.1 hy', hy'u⟩⟩⟩

/-- Every weak covering map is 1-Lipschitz with respect to `SimpleGraph.edist`. -/
theorem IsWeakCovering.edist_le {G : SimpleGraph V} {H : SimpleGraph W} {π : V → W}
    (hπ : IsWeakCovering G H π) (x y : V) : H.edist (π x) (π y) ≤ G.edist x y := by
  refine le_iInf fun p ↦ ?_
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    have hstep : H.edist (π a) (π b) ≤ 1 := by
      rcases hπ.1 hab with heq | hadj
      · simp [heq]
      · rw [edist_eq_one_iff_adj.mpr hadj]
    calc H.edist (π a) (π c) ≤ H.edist (π a) (π b) + H.edist (π b) (π c) := H.edist_triangle
      _ ≤ 1 + (q.length : ℕ∞) := add_le_add hstep ih
      _ = ((Walk.cons hab q).length : ℕ∞) := by simp [add_comm]

/-- Every weak covering map is 1-Lipschitz with respect to `SimpleGraph.dist` on reachable pairs. -/
theorem IsWeakCovering.dist_le {G : SimpleGraph V} {H : SimpleGraph W} {π : V → W}
    (hπ : IsWeakCovering G H π) {x y : V} (hr : G.Reachable x y) :
    H.dist (π x) (π y) ≤ G.dist x y :=
  ENat.toNat_le_toNat (hπ.edist_le x y) (edist_ne_top_iff_reachable.mpr hr)

/-- Walk lifting for weak covering maps: any walk `p` in `H` starting at `π x` lifts to a walk `q`
in `G` starting at `x` with the same length and `q.support.map π = p.support`. -/
theorem IsWeakCovering.exists_walk_lift {G : SimpleGraph V} {H : SimpleGraph W} {π : V → W}
    (hπ : IsWeakCovering G H π) {u v : W} (p : H.Walk u v) :
    ∀ {x : V}, π x = u →
      ∃ (y : V) (q : G.Walk x y), π y = v ∧ q.length = p.length ∧ q.support.map π = p.support := by
  induction p with
  | nil => intro x hx; exact ⟨x, .nil, hx, rfl, by simp [hx]⟩
  | @cons a b c hab p' ih =>
    intro x hx
    obtain ⟨x₁, hxx₁, hx₁b⟩ := hπ.2 x b (hx ▸ hab)
    obtain ⟨y, q', hyc, hlen, hsupp⟩ := ih hx₁b
    exact ⟨y, .cons hxx₁ q', hyc, by simp [hlen], by simp [Walk.support_cons, hx, hsupp]⟩

/-- Weak covering maps send closed metric balls onto closed metric balls of the same radius. -/
theorem IsWeakCovering.image_metricBall {G : SimpleGraph V} {H : SimpleGraph W} {π : V → W}
    (hπ : IsWeakCovering G H π) (x : V) (r : ℕ) :
    π '' G.metricBall x r = H.metricBall (π x) r := by
  ext u
  refine ⟨?_, fun hu ↦ ?_⟩
  · rintro ⟨y, hy, rfl⟩; exact (hπ.edist_le x y).trans hy
  obtain ⟨p, hp⟩ := mem_metricBall_iff_exists_walk.mp hu
  obtain ⟨y, q, hyu, hlen, _⟩ := hπ.exists_walk_lift p rfl
  exact ⟨y, mem_metricBall_iff_exists_walk.mpr ⟨q, hlen.symm ▸ hp⟩, hyu⟩

/-- Every weak covering map from a nonempty graph into a connected graph is surjective. -/
theorem IsWeakCovering.surjective {G : SimpleGraph V} {H : SimpleGraph W} {π : V → W}
    (hπ : IsWeakCovering G H π) [Nonempty V] (hH : H.Connected) :
    Function.Surjective π := fun u ↦ by
  obtain ⟨x₀⟩ := ‹Nonempty V›
  obtain ⟨p⟩ := hH (π x₀) u
  obtain ⟨y, _, hyu, _, _⟩ := hπ.exists_walk_lift p rfl
  exact ⟨y, hyu⟩

/-- Unique walk lifting for strong covering maps: any walk `p` in `H` starting at `π x` lifts to a
unique pair `⟨y, q⟩` with `q : G.Walk x y` and `q.support.map π = p.support`. -/
theorem IsStrongCovering.existsUnique_walk_lift {G : SimpleGraph V} {H : SimpleGraph W} {π : V → W}
    (hπ : IsStrongCovering G H π) {u v : W} (p : H.Walk u v) :
    ∀ {x : V}, π x = u →
      ∃! yq : Σ y : V, G.Walk x y, yq.2.support.map π = p.support := by
  induction p with
  | nil =>
    intro x hx
    refine ⟨⟨x, .nil⟩, by simp [hx], fun ⟨y, q⟩ hq ↦ ?_⟩
    cases q with
    | nil => rfl
    | cons _ _ => simp [Walk.support_cons] at hq
  | @cons a b c hab p' ih =>
    intro x hx
    obtain ⟨x₁, ⟨hxx₁, hx₁b⟩, hx₁_uniq⟩ := hπ.2 x b (hx ▸ hab)
    obtain ⟨⟨y, q'⟩, hq', hq'_uniq⟩ := ih hx₁b
    refine ⟨⟨y, .cons hxx₁ q'⟩, by simp [Walk.support_cons, hx, hq'], fun ⟨y₂, q₂⟩ hq₂ ↦ ?_⟩
    cases q₂ with
    | nil => simp [Walk.support_cons] at hq₂
    | @cons _ z _ hxz q₂' =>
      simp only [Walk.support_cons, List.map_cons, List.cons.injEq] at hq₂
      have hzb : π z = b := by
        have hhead := congrArg List.head? hq₂.2
        rw [List.head?_map, ← q₂'.cons_tail_support, ← p'.cons_tail_support,
          List.head?_cons, List.head?_cons] at hhead
        exact Option.some.inj (by simpa using hhead)
      obtain rfl : z = x₁ := hx₁_uniq z ⟨hxz, hzb⟩
      have heq : (⟨y₂, q₂'⟩ : Σ y : V, G.Walk z y) = ⟨y, q'⟩ := hq'_uniq ⟨y₂, q₂'⟩ hq₂.2
      obtain rfl : y₂ = y := congrArg Sigma.fst heq
      obtain rfl : q₂' = q' := eq_of_heq (Sigma.ext_iff.mp heq).2
      rfl

end CoveringMaps

/-! ### 2. Subtree Lifts, Disjoint Tree-Lifting, Tame Fibres, and Bounded Fibres -/

section TreeLiftingAndFibres

variable {V W : Type*}

/-- A subgraph `T'` of `G` is a **lift** of a subgraph `T` of `H` along `π : V → W` if `π` maps
`T'.verts` bijectively onto `T.verts` and preserves and reflects subgraph adjacency. -/
@[expose] def IsSubgraphLift (G : SimpleGraph V) (H : SimpleGraph W) (π : V → W)
    (T : H.Subgraph) (T' : G.Subgraph) : Prop :=
  Set.BijOn π T'.verts T.verts ∧
  ∀ ⦃x y : V⦄, x ∈ T'.verts → y ∈ T'.verts → (T'.Adj x y ↔ T.Adj (π x) (π y))

/-- Logical characterization of `PaperLib.SimpleGraph.IsSubgraphLift`. -/
lemma isSubgraphLift_iff {G : SimpleGraph V} {H : SimpleGraph W} {π : V → W}
    {T : H.Subgraph} {T' : G.Subgraph} :
    IsSubgraphLift G H π T T' ↔
      Set.BijOn π T'.verts T.verts ∧
      ∀ ⦃x y : V⦄, x ∈ T'.verts → y ∈ T'.verts → (T'.Adj x y ↔ T.Adj (π x) (π y)) := Iff.rfl

/-- The graph isomorphism `T'.coe ≃g T.coe` induced by `π` on a subgraph lift `T'` of `T`. -/
@[expose] noncomputable def IsSubgraphLift.iso {G : SimpleGraph V} {H : SimpleGraph W} {π : V → W}
    {T : H.Subgraph} {T' : G.Subgraph} (h : IsSubgraphLift G H π T T') : T'.coe ≃g T.coe where
  toEquiv := h.1.equiv π
  map_rel_iff' := fun {a b} ↦ (h.2 a.property b.property).symm

/-- Evaluation of `IsSubgraphLift.iso` on underlying vertices. -/
@[simp, grind =]
lemma IsSubgraphLift.iso_apply {G : SimpleGraph V} {H : SimpleGraph W} {π : V → W}
    {T : H.Subgraph} {T' : G.Subgraph} (h : IsSubgraphLift G H π T T') (a : T'.verts) :
    (h.iso a).val = π a.val := rfl

/-- A lift of a subtree is a subtree. -/
lemma IsSubgraphLift.isTree {G : SimpleGraph V} {H : SimpleGraph W} {π : V → W}
    {T : H.Subgraph} {T' : G.Subgraph} (h : IsSubgraphLift G H π T T') (hT : T.coe.IsTree) :
    T'.coe.IsTree :=
  h.iso.isTree_iff.mpr hT

/-- A map `π : V → W` has the **disjoint tree-lifting property** if for every subtree `T` of `H`
and every pair of distinct vertices `x ≠ y` in the same fibre over a vertex of `T`, there exist
vertex-disjoint lifts `T₁` and `T₂` of `T` containing `x` and `y` respectively. -/
@[expose] def HasDisjointTreeLifting (G : SimpleGraph V) (H : SimpleGraph W) (π : V → W) : Prop :=
  ∀ (T : H.Subgraph), T.coe.IsTree →
    ∀ ⦃x y : V⦄, x ≠ y → π x = π y → π x ∈ T.verts →
      ∃ T₁ T₂ : G.Subgraph,
        IsSubgraphLift G H π T T₁ ∧ IsSubgraphLift G H π T T₂ ∧
        x ∈ T₁.verts ∧ y ∈ T₂.verts ∧ Disjoint T₁.verts T₂.verts

/-- Logical characterization of `PaperLib.SimpleGraph.HasDisjointTreeLifting`. -/
lemma hasDisjointTreeLifting_iff {G : SimpleGraph V} {H : SimpleGraph W} {π : V → W} :
    HasDisjointTreeLifting G H π ↔
      ∀ (T : H.Subgraph), T.coe.IsTree →
        ∀ ⦃x y : V⦄, x ≠ y → π x = π y → π x ∈ T.verts →
          ∃ T₁ T₂ : G.Subgraph,
            IsSubgraphLift G H π T T₁ ∧ IsSubgraphLift G H π T T₂ ∧
            x ∈ T₁.verts ∧ y ∈ T₂.verts ∧ Disjoint T₁.verts T₂.verts := Iff.rfl

/-- The fibres of `π : V → W` are **tame** in `G` if there is a uniform `R : ℕ` such that every
vertex `x : V` has a distinct fibre-mate `y ≠ x` with `G.edist x y ≤ R`. -/
@[expose] def HasTameFibres (G : SimpleGraph V) (π : V → W) : Prop :=
  ∃ R : ℕ, ∀ x : V, ∃ y : V, π y = π x ∧ y ≠ x ∧ G.edist x y ≤ R

/-- Logical characterization of `PaperLib.SimpleGraph.HasTameFibres`. -/
lemma hasTameFibres_iff {G : SimpleGraph V} {π : V → W} :
    HasTameFibres G π ↔ ∃ R : ℕ, ∀ x : V, ∃ y : V, π y = π x ∧ y ≠ x ∧ G.edist x y ≤ R := Iff.rfl

/-- On a connected graph, `HasTameFibres` is equivalent to the `SimpleGraph.dist` formulation. -/
lemma Connected.hasTameFibres_iff_dist {G : SimpleGraph V} (hG : G.Connected) {π : V → W} :
    HasTameFibres G π ↔ ∃ R : ℕ, ∀ x : V, ∃ y : V, π y = π x ∧ 0 < G.dist x y ∧ G.dist x y ≤ R := by
  refine exists_congr fun R ↦ forall_congr' fun x ↦ exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
  rw [← (hG x y).coe_dist_eq_edist, Nat.cast_le]
  exact and_congr_left fun _ ↦ ⟨fun hne ↦ (hG x y).pos_dist_of_ne hne.symm,
    fun hpos hEq ↦ by subst hEq; simp at hpos⟩

/-- The fibres of `π : V → W` are **bounded** in `G` if there is a uniform `K : ℕ` such that any
two vertices in the same fibre satisfy `G.edist x y ≤ K`. -/
@[expose] def HasBoundedFibres (G : SimpleGraph V) (π : V → W) : Prop :=
  ∃ K : ℕ, ∀ x y : V, π x = π y → G.edist x y ≤ K

/-- Logical characterization of `PaperLib.SimpleGraph.HasBoundedFibres`. -/
lemma hasBoundedFibres_iff {G : SimpleGraph V} {π : V → W} :
    HasBoundedFibres G π ↔ ∃ K : ℕ, ∀ x y : V, π x = π y → G.edist x y ≤ K := Iff.rfl

/-- On a connected graph, `HasBoundedFibres` is equivalent to the `SimpleGraph.dist` formulation. -/
lemma Connected.hasBoundedFibres_iff_dist {G : SimpleGraph V} (hG : G.Connected) {π : V → W} :
    HasBoundedFibres G π ↔ ∃ K : ℕ, ∀ x y : V, π x = π y → G.dist x y ≤ K := by
  refine exists_congr fun K ↦ forall_congr' fun x ↦ forall_congr' fun y ↦
    imp_congr_right fun _ ↦ ?_
  rw [← (hG x y).coe_dist_eq_edist, Nat.cast_le]

/-- Metric comparison under a weak covering map with fibre-diameter bound `K`:
`G.edist x y ≤ H.edist (π x) (π y) + K`. -/
theorem IsWeakCovering.edist_le_add_of_fibre_bound {G : SimpleGraph V} {H : SimpleGraph W}
    {π : V → W} (hπ : IsWeakCovering G H π) {K : ℕ}
    (hK : ∀ a b : V, π a = π b → G.edist a b ≤ K) (x y : V) :
    G.edist x y ≤ H.edist (π x) (π y) + K := by
  by_cases htop : H.edist (π x) (π y) = ⊤
  · simp [htop]
  · obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top htop
    obtain ⟨y', q, hy', hlen, _⟩ := hπ.exists_walk_lift p rfl
    calc G.edist x y ≤ G.edist x y' + G.edist y' y := G.edist_triangle
      _ ≤ (q.length : ℕ∞) + K := add_le_add q.edist_le (hK y' y hy')
      _ = H.edist (π x) (π y) + K := by rw [hlen, hp]

/-- Under a weak covering map with fibre-diameter bound `K`, preimages of closed `ℓ`-balls in `H`
lie inside closed `(ℓ + K)`-balls in `G`. -/
theorem IsWeakCovering.preimage_metricBall_subset {G : SimpleGraph V} {H : SimpleGraph W}
    {π : V → W} (hπ : IsWeakCovering G H π) {K : ℕ}
    (hK : ∀ a b : V, π a = π b → G.edist a b ≤ K) (x : V) (ℓ : ℕ) :
    π ⁻¹' H.metricBall (π x) ℓ ⊆ G.metricBall x (ℓ + K) := fun y hy ↦
  calc G.edist x y ≤ H.edist (π x) (π y) + K := hπ.edist_le_add_of_fibre_bound hK x y
    _ ≤ (ℓ : ℕ∞) + K := add_le_add hy le_rfl
    _ = ((ℓ + K : ℕ) : ℕ∞) := by push_cast; rfl

/-- In a locally finite graph, a map with bounded fibres has finite preimages of finite sets. -/
theorem HasBoundedFibres.finite_preimage {G : SimpleGraph V} [G.LocallyFinite] {π : V → W}
    (hbd : HasBoundedFibres G π) {A : Set W} (hA : A.Finite) : (π ⁻¹' A).Finite := by
  obtain ⟨K, hK⟩ := hbd
  rw [show π ⁻¹' A = ⋃ u ∈ A, π ⁻¹' {u} by ext x; simp]
  refine hA.biUnion fun u _ ↦ ?_
  rcases (π ⁻¹' {u}).eq_empty_or_nonempty with hemp | ⟨x, hx⟩
  · simp [hemp]
  · exact (G.finite_metricBall x K).subset fun y hy ↦ hK x y (hx.trans hy.symm)

private lemma exists_unique_treePath {G : SimpleGraph V} (hT : G.IsTree) (r u : V) :
    ∃! p : G.Walk r u, p.IsPath := (isTree_iff_existsUnique_path.mp hT).2 r u

private noncomputable def treePath {G : SimpleGraph V} (hT : G.IsTree) (r u : V) : G.Walk r u :=
  (exists_unique_treePath hT r u).choose

private lemma treePath_isPath {G : SimpleGraph V} (hT : G.IsTree) (r u : V) :
    (treePath hT r u).IsPath := (exists_unique_treePath hT r u).choose_spec.1

private lemma treePath_eq {G : SimpleGraph V} (hT : G.IsTree) {r u : V} {p : G.Walk r u}
    (hp : p.IsPath) : p = treePath hT r u := (exists_unique_treePath hT r u).choose_spec.2 p hp

private lemma treePath_self {G : SimpleGraph V} (hT : G.IsTree) (r : V) :
    treePath hT r r = .nil := (treePath_eq hT Walk.IsPath.nil).symm

private lemma treePath_concat_or_concat {G : SimpleGraph V} (hT : G.IsTree) (r : V)
    {u v : V} (h : G.Adj u v) :
    treePath hT r v = (treePath hT r u).concat h ∨
      treePath hT r u = (treePath hT r v).concat h.symm := by
  by_cases hu : u ∈ (treePath hT r v).support
  · exact Or.inl (hT.isAcyclic.path_concat (treePath_isPath hT r u) (treePath_isPath hT r v) h hu)
  · have hv : v ∈ (treePath hT r u).support :=
      hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
        (treePath_isPath hT r u) (treePath_isPath hT r v) h hu
    exact Or.inr
      (hT.isAcyclic.path_concat (treePath_isPath hT r v) (treePath_isPath hT r u) h.symm hv)

private lemma penultimate_concat {G : SimpleGraph V} {r u v : V} (p : G.Walk r u) (h : G.Adj u v) :
    (p.concat h).penultimate = u := by
  rw [Walk.penultimate_concat]

private noncomputable def treeLiftAux {G : SimpleGraph V} {H : SimpleGraph W} {π : V → W}
    (hπ : IsWeakCovering G H π) (T : H.Subgraph) (hT : T.coe.IsTree) (x : V)
    (hx : π x ∈ T.verts) :
    (n : ℕ) → ∀ w : T.verts, (treePath hT ⟨π x, hx⟩ w).length = n → {y : V // π y = w.val}
  | 0, w, hw => ⟨x, (Walk.eq_of_length_eq_zero hw).symm ▸ rfl⟩
  | n + 1, w, hw =>
    let p := treePath hT ⟨π x, hx⟩ w
    let hnp : ¬ p.Nil := fun hnil ↦ by
      have := Walk.Nil.length_eq_zero hnil; change p.length = n + 1 at hw; omega
    let v : T.verts := p.penultimate
    have hv_len : (treePath hT ⟨π x, hx⟩ v).length = n := by
      have hdl_eq : treePath hT ⟨π x, hx⟩ v = p.dropLast :=
        (treePath_eq hT (treePath_isPath hT ⟨π x, hx⟩ w).dropLast).symm
      have hdl := Walk.length_dropLast p
      change p.length = n + 1 at hw
      rw [hdl_eq]; omega
    let fv := treeLiftAux hπ T hT x hx n v hv_len
    let hy := hπ.2 fv.val w.val (fv.property.symm ▸ T.adj_sub (p.adj_penultimate hnp))
    ⟨hy.choose, hy.choose_spec.2⟩

private noncomputable def treeLiftFn {G : SimpleGraph V} {H : SimpleGraph W} {π : V → W}
    (hπ : IsWeakCovering G H π) (T : H.Subgraph) (hT : T.coe.IsTree) (x : V)
    (hx : π x ∈ T.verts) (w : T.verts) : {y : V // π y = w.val} :=
  treeLiftAux hπ T hT x hx (treePath hT ⟨π x, hx⟩ w).length w rfl

private lemma treeLiftAux_irrel {G : SimpleGraph V} {H : SimpleGraph W} {π : V → W}
    (hπ : IsWeakCovering G H π) (T : H.Subgraph) (hT : T.coe.IsTree) (x : V)
    (hx : π x ∈ T.verts) {n₁ n₂ : ℕ} {w : T.verts}
    (h1 : (treePath hT ⟨π x, hx⟩ w).length = n₁)
    (h2 : (treePath hT ⟨π x, hx⟩ w).length = n₂) :
    treeLiftAux hπ T hT x hx n₁ w h1 = treeLiftAux hπ T hT x hx n₂ w h2 := by
  subst h1; cases h2; rfl

private lemma treeLiftFn_root {G : SimpleGraph V} {H : SimpleGraph W} {π : V → W}
    (hπ : IsWeakCovering G H π) (T : H.Subgraph) (hT : T.coe.IsTree) (x : V)
    (hx : π x ∈ T.verts) : (treeLiftFn hπ T hT x hx ⟨π x, hx⟩).val = x := by
  have h0 : (treePath hT ⟨π x, hx⟩ ⟨π x, hx⟩).length = 0 := by simp [treePath_self]
  unfold treeLiftFn; rw [treeLiftAux_irrel hπ T hT x hx _ h0]; rfl

private lemma treeLiftFn_step {G : SimpleGraph V} {H : SimpleGraph W} {π : V → W}
    (hπ : IsWeakCovering G H π) (T : H.Subgraph) (hT : T.coe.IsTree) (x : V)
    (hx : π x ∈ T.verts) {u v : T.verts} (h : T.coe.Adj u v)
    (hconcat : treePath hT ⟨π x, hx⟩ v = (treePath hT ⟨π x, hx⟩ u).concat h) :
    G.Adj (treeLiftFn hπ T hT x hx u).val (treeLiftFn hπ T hT x hx v).val := by
  set n := (treePath hT ⟨π x, hx⟩ u).length
  have hv_len : (treePath hT ⟨π x, hx⟩ v).length = n + 1 := by rw [hconcat, Walk.length_concat]
  have hpen : (treePath hT ⟨π x, hx⟩ v).penultimate = u := by rw [hconcat, penultimate_concat]
  conv_rhs =>
    unfold treeLiftFn
    rw [treeLiftAux_irrel hπ T hT x hx _ hv_len]
    dsimp only [treeLiftAux]
  generalize_proofs hv_len' hadj
  have hspec := hadj.choose_spec.1
  have hrec : (treeLiftAux hπ T hT x hx n (treePath hT ⟨π x, hx⟩ v).penultimate hv_len').val =
      (treeLiftFn hπ T hT x hx u).val := by
    have heq : ∀ {w : T.verts} (hw : w = u)
        (h1 : (treePath hT ⟨π x, hx⟩ w).length = n),
        (treeLiftAux hπ T hT x hx n w h1).val = (treeLiftFn hπ T hT x hx u).val := by
      rintro _ rfl h1; unfold treeLiftFn; rw [treeLiftAux_irrel hπ T hT x hx h1 rfl]
    exact heq hpen hv_len'
  rw [← hrec]
  exact hspec

/-- Every weak covering map lifts any subtree `T` of `H` to a subtree `T'` of `G` through any
prescribed preimage `x` of a vertex of `T`. -/
theorem IsWeakCovering.exists_subtreeLift {G : SimpleGraph V} {H : SimpleGraph W} {π : V → W}
    (hπ : IsWeakCovering G H π) (T : H.Subgraph) (hT : T.coe.IsTree) {x : V}
    (hx : π x ∈ T.verts) :
    ∃ T' : G.Subgraph, IsSubgraphLift G H π T T' ∧ x ∈ T'.verts := by
  classical
  let r : T.verts := ⟨π x, hx⟩
  let f : T.verts → V := fun u ↦ (treeLiftFn hπ T hT x hx u).val
  have hf_pi : ∀ u : T.verts, π (f u) = u.val := fun u ↦ (treeLiftFn hπ T hT x hx u).property
  have hf_inj : Function.Injective f := fun u v huv ↦
    Subtype.ext ((hf_pi u).symm.trans (congrArg π huv |>.trans (hf_pi v)))
  have hf_adj : ∀ {u v : T.verts}, T.coe.Adj u v → G.Adj (f u) (f v) := fun h ↦ by
    rcases treePath_concat_or_concat hT r h with h1 | h2
    · exact treeLiftFn_step hπ T hT x hx h h1
    · exact (treeLiftFn_step hπ T hT x hx h.symm h2).symm
  let T' : G.Subgraph :=
    { verts := Set.range f
      Adj := fun a b ↦ ∃ u v : T.verts, a = f u ∧ b = f v ∧ T.Adj u.val v.val
      adj_sub := by rintro a b ⟨u, v, rfl, rfl, huv⟩; exact hf_adj huv
      edge_vert := by rintro a b ⟨u, v, rfl, rfl, _⟩; exact ⟨u, rfl⟩
      symm := ⟨by rintro a b ⟨u, v, rfl, rfl, huv⟩; exact ⟨v, u, rfl, rfl, huv.symm⟩⟩ }
  refine ⟨T', ⟨⟨?_, ?_, ?_⟩, ?_⟩, ⟨r, treeLiftFn_root hπ T hT x hx⟩⟩
  · rintro _ ⟨u, rfl⟩; rw [hf_pi]; exact u.property
  · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ hEq; rw [hf_pi, hf_pi] at hEq; exact congrArg f (Subtype.ext hEq)
  · rintro w hw; exact ⟨f ⟨w, hw⟩, ⟨⟨w, hw⟩, rfl⟩, hf_pi ⟨w, hw⟩⟩
  · rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩; simp only [T', hf_pi]
    exact ⟨fun ⟨u', v', hu', hv', huv'⟩ ↦ by rw [hf_inj hu', hf_inj hv']; exact huv',
      fun huv ↦ ⟨u, v, rfl, rfl, huv⟩⟩

end TreeLiftingAndFibres

/-! ### 3. Strong Coverings and Free Isometric Group Quotients -/

section StrongAndQuotients

variable {V W : Type*}

private lemma eq_of_map_support_eq {G : SimpleGraph V} {H : SimpleGraph W} {π : V → W}
    {x z : V} {u v : W} {q : G.Walk x z} {p : H.Walk u v}
    (h : q.support.map π = p.support) : π z = v := by
  have hlast := congrArg List.getLast? h
  rw [List.getLast?_map, q.support.getLast?_eq_some_getLast q.support_ne_nil,
    p.support.getLast?_eq_some_getLast p.support_ne_nil,
    Walk.getLast_support, Walk.getLast_support] at hlast
  simpa using hlast

/-- Every strong covering map has the disjoint tree-lifting property. -/
theorem IsStrongCovering.hasDisjointTreeLifting {G : SimpleGraph V} {H : SimpleGraph W}
    {π : V → W} (hπ : IsStrongCovering G H π) : HasDisjointTreeLifting G H π := by
  intro T hT x y hne hxy hxT
  let r : T.verts := ⟨π x, hxT⟩
  let buildLift : ∀ (z : V) (hz : π z = r.val),
      ∃ T' : G.Subgraph, IsSubgraphLift G H π T T' ∧ z ∈ T'.verts ∧
        ∀ a ∈ T'.verts, ∃ (u : T.verts) (q : G.Walk z a),
          q.support.map π = ((treePath hT r u).map T.hom).support := fun z hz ↦ by
    let g := fun u ↦ (hπ.existsUnique_walk_lift ((treePath hT r u).map T.hom) hz).choose
    have hg_supp : ∀ u, (g u).2.support.map π = ((treePath hT r u).map T.hom).support :=
      fun u ↦ (hπ.existsUnique_walk_lift ((treePath hT r u).map T.hom) hz).choose_spec.1
    have hg_uniq : ∀ u a (q : G.Walk z a),
        q.support.map π = ((treePath hT r u).map T.hom).support →
        (⟨a, q⟩ : Σ a, G.Walk z a) = g u :=
      fun u a q hq ↦ (hπ.existsUnique_walk_lift ((treePath hT r u).map T.hom) hz).choose_spec.2
        ⟨a, q⟩ hq
    have hg_pi : ∀ u, π (g u).1 = u.val := fun u ↦ eq_of_map_support_eq (hg_supp u)
    have hg_root : (g r).1 = z :=
      congrArg Sigma.fst (hg_uniq r z .nil (by simp [treePath_self, hz])).symm
    have hg_step : ∀ {u v : T.verts} (h : T.coe.Adj u v),
        treePath hT r v = (treePath hT r u).concat h → G.Adj (g u).1 (g v).1 := fun {u v} h hc ↦ by
      obtain ⟨b, ⟨hab, hbv⟩, _⟩ := hπ.2 (g u).1 v.val (by rw [hg_pi u]; exact T.adj_sub h)
      have hq_supp : ((g u).2.concat hab).support.map π =
          ((treePath hT r v).map T.hom).support := by
        rw [hc, Walk.support_concat, List.map_append, List.map_singleton, hbv, hg_supp u,
          Walk.concat_eq_append, Walk.map_append, Walk.support_append,
          Walk.map_cons, Walk.map_nil, Walk.support_cons, Walk.support_nil]
        rfl
      exact (congrArg Sigma.fst (hg_uniq v b ((g u).2.concat hab) hq_supp) : b = (g v).1) ▸ hab
    have hg_adj : ∀ {u v : T.verts}, T.coe.Adj u v → G.Adj (g u).1 (g v).1 := fun h ↦ by
      rcases treePath_concat_or_concat hT r h with h1 | h2
      · exact hg_step h h1
      · exact (hg_step h.symm h2).symm
    have hg_inj : Function.Injective (fun u ↦ (g u).1) := fun u v huv ↦
      Subtype.ext ((hg_pi u).symm.trans (congrArg π huv |>.trans (hg_pi v)))
    let Tz : G.Subgraph :=
      { verts := Set.range fun u ↦ (g u).1
        Adj := fun a b ↦ ∃ u v : T.verts, a = (g u).1 ∧ b = (g v).1 ∧ T.Adj u.val v.val
        adj_sub := by rintro a b ⟨u, v, rfl, rfl, huv⟩; exact hg_adj huv
        edge_vert := by rintro a b ⟨u, v, rfl, rfl, _⟩; exact ⟨u, rfl⟩
        symm := ⟨by rintro a b ⟨u, v, rfl, rfl, huv⟩; exact ⟨v, u, rfl, rfl, huv.symm⟩⟩ }
    refine ⟨Tz, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ⟨r, hg_root⟩, fun _ ⟨u, hu⟩ ↦ hu ▸ ⟨u, (g u).2, hg_supp u⟩⟩
    · rintro _ ⟨u, rfl⟩; rw [hg_pi]; exact u.property
    · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ hEq; rw [hg_pi, hg_pi] at hEq
      exact congrArg (fun t ↦ (g t).1) (Subtype.ext hEq)
    · rintro w hw; exact ⟨(g ⟨w, hw⟩).1, ⟨⟨w, hw⟩, rfl⟩, hg_pi ⟨w, hw⟩⟩
    · rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩; simp only [Tz, hg_pi]
      exact ⟨fun ⟨u', v', hu', hv', huv'⟩ ↦ by rw [hg_inj hu', hg_inj hv']; exact huv',
        fun huv ↦ ⟨u, v, rfl, rfl, huv⟩⟩
  obtain ⟨T₁, hT₁, hx₁, hwalk₁⟩ := buildLift x rfl
  obtain ⟨T₂, hT₂, hy₂, hwalk₂⟩ := buildLift y hxy.symm
  refine ⟨T₁, T₂, hT₁, hT₂, hx₁, hy₂, Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_⟩
  obtain ⟨u₁, q₁, hq₁⟩ := hwalk₁ z hz₁
  obtain ⟨u₂, q₂, hq₂⟩ := hwalk₂ z hz₂
  obtain rfl : u₁ = u₂ :=
    Subtype.ext ((eq_of_map_support_eq hq₁).symm.trans (eq_of_map_support_eq hq₂))
  have hzπ : π z = u₁.val := eq_of_map_support_eq hq₁
  have hrev₁ : q₁.reverse.support.map π = ((treePath hT r u₁).map T.hom).reverse.support := by
    rw [Walk.support_reverse, Walk.support_reverse, List.map_reverse, hq₁]
  have hrev₂ : q₂.reverse.support.map π = ((treePath hT r u₁).map T.hom).reverse.support := by
    rw [Walk.support_reverse, Walk.support_reverse, List.map_reverse, hq₂]
  obtain ⟨_, _, hw₀_uniq⟩ := hπ.existsUnique_walk_lift ((treePath hT r u₁).map T.hom).reverse hzπ
  exact hne (congrArg Sigma.fst ((hw₀_uniq ⟨x, q₁.reverse⟩ hrev₁).trans
    (hw₀_uniq ⟨y, q₂.reverse⟩ hrev₂).symm))

/-- The canonical quotient map `V → MulAction.orbitRel.Quotient Γ V`. -/
@[expose] def orbitQuotientMk (Γ : Type*) {V : Type*} [Group Γ] [MulAction Γ V] :
    V → MulAction.orbitRel.Quotient Γ V :=
  Quotient.mk (MulAction.orbitRel Γ V)

/-- Definitional expansion of `PaperLib.SimpleGraph.orbitQuotientMk`. -/
lemma orbitQuotientMk_def (Γ : Type*) {V : Type*} [Group Γ] [MulAction Γ V] (x : V) :
    orbitQuotientMk Γ x = Quotient.mk (MulAction.orbitRel Γ V) x := rfl

/-- Orbit quotient map is invariant under the group action. -/
@[simp, grind =]
lemma orbitQuotientMk_smul {Γ : Type*} {V : Type*} [Group Γ] [MulAction Γ V] (g : Γ) (x : V) :
    orbitQuotientMk Γ (g • x) = orbitQuotientMk Γ x :=
  Quotient.sound ⟨g, rfl⟩

/-- Two vertices have the same image under `orbitQuotientMk` iff they lie in the same `Γ`-orbit. -/
lemma orbitQuotientMk_eq_iff {Γ : Type*} {V : Type*} [Group Γ] [MulAction Γ V] {x y : V} :
    orbitQuotientMk Γ x = orbitQuotientMk Γ y ↔ ∃ g : Γ, g • y = x :=
  Quotient.eq

/-- The quotient simple graph `G / Γ` on `MulAction.orbitRel.Quotient Γ V`: two distinct orbits
are adjacent iff some representatives are adjacent in `G`. -/
@[expose] def orbitQuotientGraph (G : SimpleGraph V) (Γ : Type*) [Group Γ] [MulAction Γ V] :
    SimpleGraph (MulAction.orbitRel.Quotient Γ V) where
  Adj u v := u ≠ v ∧ ∃ x y : V, orbitQuotientMk Γ x = u ∧ orbitQuotientMk Γ y = v ∧ G.Adj x y
  symm := ⟨fun _ _ ⟨hne, x, y, hx, hy, hadj⟩ ↦ ⟨hne.symm, y, x, hy, hx, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `PaperLib.SimpleGraph.orbitQuotientGraph` adjacency. -/
lemma orbitQuotientGraph_adj_def (G : SimpleGraph V) (Γ : Type*) [Group Γ] [MulAction Γ V]
    (u v : MulAction.orbitRel.Quotient Γ V) :
    (orbitQuotientGraph G Γ).Adj u v =
      (u ≠ v ∧ ∃ x y : V, orbitQuotientMk Γ x = u ∧ orbitQuotientMk Γ y = v ∧ G.Adj x y) := rfl

/-- Adjacency characterization in `orbitQuotientGraph G Γ` for an isometric group action. -/
lemma orbitQuotientGraph_adj_mk_iff {G : SimpleGraph V} {Γ : Type*} [Group Γ] [MulAction Γ V]
    [G.IsIsometricAction Γ] {x y : V} :
    (orbitQuotientGraph G Γ).Adj (orbitQuotientMk Γ x) (orbitQuotientMk Γ y) ↔
      orbitQuotientMk Γ x ≠ orbitQuotientMk Γ y ∧ ∃ g : Γ, G.Adj x (g • y) := by
  refine ⟨?_, fun ⟨hne, g, hadj⟩ ↦ ⟨hne, x, g • y, rfl, orbitQuotientMk_smul g y, hadj⟩⟩
  rintro ⟨hne, x', y', hx', hy', hadj⟩
  obtain ⟨g₁, rfl⟩ := orbitQuotientMk_eq_iff.mp hx'
  obtain ⟨g₂, rfl⟩ := orbitQuotientMk_eq_iff.mp hy'
  refine ⟨hne, g₁⁻¹ * g₂, ?_⟩
  simpa [mul_smul] using (IsIsometricAction.adj_smul_iff g₁⁻¹).mpr hadj

/-- For any isometric group action `Γ` on `G`, the orbit quotient map `G → G / Γ` is a weak
covering map. -/
theorem isWeakCovering_orbitQuotientMk (G : SimpleGraph V) (Γ : Type*) [Group Γ] [MulAction Γ V]
    [G.IsIsometricAction Γ] :
    IsWeakCovering G (orbitQuotientGraph G Γ) (orbitQuotientMk Γ) := by
  refine ⟨fun x y hxy ↦ ?_, fun x u hxu ↦ ?_⟩
  · by_cases heq : orbitQuotientMk Γ x = orbitQuotientMk Γ y
    · exact Or.inl heq
    · exact Or.inr ⟨heq, x, y, rfl, rfl, hxy⟩
  · induction u using Quotient.ind with
    | _ y₀ =>
      obtain ⟨_, g, hadj⟩ := orbitQuotientGraph_adj_mk_iff.mp hxu
      exact ⟨g • y₀, hadj, orbitQuotientMk_smul g y₀⟩

/-- For a free isometric action of `Γ` on `G`, the orbit quotient map `G → G / Γ` has the disjoint
tree-lifting property. -/
theorem hasDisjointTreeLifting_orbitQuotientMk (G : SimpleGraph V) (Γ : Type*) [Group Γ]
    [MulAction Γ V] [G.IsIsometricAction Γ]
    (hfree : ∀ (g : Γ) (x : V), g • x = x → g = 1) :
    HasDisjointTreeLifting G (orbitQuotientGraph G Γ) (orbitQuotientMk Γ) := by
  intro T hT x y hne hxy hxT
  obtain ⟨g, hg⟩ := orbitQuotientMk_eq_iff.mp hxy
  have hg1 : g ≠ 1 := fun h1 ↦ hne (by simpa [h1] using hg.symm)
  obtain ⟨T₁, hT₁, hx₁⟩ := (isWeakCovering_orbitQuotientMk G Γ).exists_subtreeLift T hT hxT
  let T₂ : G.Subgraph :=
    { verts := (g⁻¹ • ·) '' T₁.verts
      Adj := fun a b ↦ T₁.Adj (g • a) (g • b)
      adj_sub := fun hadj ↦ by
        simpa using (IsIsometricAction.adj_smul_iff g⁻¹).mpr (T₁.adj_sub hadj)
      edge_vert := fun hadj ↦ ⟨g • _, T₁.edge_vert hadj, by simp⟩
      symm := ⟨fun _ _ hadj ↦ hadj.symm⟩ }
  have hT₂ : IsSubgraphLift G (orbitQuotientGraph G Γ) (orbitQuotientMk Γ) T T₂ := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩; rw [orbitQuotientMk_smul]; exact hT₁.1.mapsTo ha
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hEq
      rw [orbitQuotientMk_smul, orbitQuotientMk_smul] at hEq
      exact congrArg (g⁻¹ • ·) (hT₁.1.injOn ha hb hEq)
    · intro w hw; obtain ⟨a, ha, rfl⟩ := hT₁.1.surjOn hw
      exact ⟨g⁻¹ • a, ⟨a, ha, rfl⟩, orbitQuotientMk_smul g⁻¹ a⟩
    · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      simp only [T₂, smul_inv_smul, orbitQuotientMk_smul]; exact hT₁.2 ha hb
  refine ⟨T₁, T₂, hT₁, hT₂, hx₁, ⟨x, hx₁, inv_smul_eq_iff.mpr hg.symm⟩,
    Set.disjoint_left.mpr fun z hz₁ ⟨a, ha, hza⟩ ↦ ?_⟩
  have hga : g⁻¹ • a = a :=
    hT₁.1.injOn (by change g⁻¹ • a = z at hza; rw [hza]; exact hz₁) ha
      (orbitQuotientMk_smul g⁻¹ a)
  exact hg1 (inv_eq_one.mp (hfree g⁻¹ a hga))

end StrongAndQuotients

/-! ### 4. Automatic Tameness on Quasi-Transitive Graphs -/

section AutomaticTameness

variable {V W : Type*}

private lemma isAcyclic_of_forall_adj_le_eq {V α : Type*} [LinearOrder α]
    {G : SimpleGraph V} (f : V → α)
    (h : ∀ v u w : V, G.Adj v u → G.Adj v w → f u ≤ f v → f w ≤ f v → u = w) :
    G.IsAcyclic := by
  classical
  intro v c hc
  have hne : c.support.toFinset.Nonempty := ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
  obtain ⟨m, hm_mem, hm_max⟩ := c.support.toFinset.exists_max_image f hne
  have hm : m ∈ c.support := List.mem_toFinset.mp hm_mem
  let c' := c.rotate m hm
  have hc' : c'.IsCycle := hc.rotate hm
  have hlen : 3 ≤ c'.length := hc'.three_le_length
  have htail : ∀ z ∈ c'.support.tail, z ∈ c.support := fun z hz ↦
    List.mem_of_mem_tail ((c.support_rotate m hm).mem_iff.mp hz)
  cases hc'_c : c' with
  | nil => simp [hc'_c] at hlen
  | @cons _ b _ hmb q =>
    have hq_len : 2 ≤ q.length := by
      have : (Walk.cons hmb q).length = q.length + 1 := rfl
      rw [← hc'_c] at this
      omega
    have hedges_nodup : (Walk.cons hmb q).edges.Nodup := hc'_c ▸ hc'.isTrail.edges_nodup
    cases hqr : q.reverse with
    | nil =>
      have := congrArg Walk.length hqr
      rw [Walk.length_reverse, Walk.length_nil] at this
      omega
    | @cons _ w _ hmw r =>
      have hb_mem : b ∈ c.support := htail b (by simp [hc'_c, Walk.support_cons])
      have hw_q : w ∈ q.support := by
        rw [← List.mem_reverse, ← Walk.support_reverse, hqr, Walk.support_cons]
        exact List.mem_cons_of_mem _ r.start_mem_support
      have hw_mem : w ∈ c.support := htail w (by simp [hc'_c, Walk.support_cons, hw_q])
      have heq : b = w :=
        h m b w hmb hmw
          (hm_max b (List.mem_toFinset.mpr hb_mem))
          (hm_max w (List.mem_toFinset.mpr hw_mem))
      have hmw_edge : s(m, w) ∈ q.edges := by
        rw [← List.mem_reverse, ← Walk.edges_reverse, hqr, Walk.edges_cons]
        exact List.mem_cons_self
      exact (List.nodup_cons.mp (Walk.edges_cons hmb q ▸ hedges_nodup)).1 (heq ▸ hmw_edge)

private lemma isTree_toSubgraph_of_isPath {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.IsPath) : p.toSubgraph.coe.IsTree := by
  classical
  have hconn : p.toSubgraph.coe.Connected := by
    refine (connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨u, p.start_mem_verts_toSubgraph⟩⟩⟩
    have hreach_u : ∀ (w : V) (hw : w ∈ p.toSubgraph.verts),
        p.toSubgraph.coe.Reachable ⟨u, p.start_mem_verts_toSubgraph⟩ ⟨w, hw⟩ := fun w hw ↦ by
      have hw' : w ∈ p.support := (p.mem_verts_toSubgraph).mp hw
      let qInd := (p.takeUntil w hw').induce p.toSubgraph.verts fun z hz ↦
        (p.mem_verts_toSubgraph).mpr (Walk.support_takeUntil_subset_support p hw' hz)
      refine ⟨qInd.transfer p.toSubgraph.coe fun e he ↦ ?_⟩
      induction e using Sym2.ind with
      | _ a b =>
        have he' : s(a.val, b.val) ∈ (qInd.map (Embedding.induce _).toHom).edges := by
          rw [Walk.edges_map]; exact List.mem_map_of_mem he
        rw [Walk.map_induce] at he'
        exact (p.mem_edges_toSubgraph).mpr (Walk.edges_takeUntil_subset_edges p hw' he')
    exact (hreach_u a.val a.property).symm.trans (hreach_u b.val b.property)
  refine ⟨hconn, ?_⟩
  have hidx_adj : ∀ {a b : V}, p.toSubgraph.Adj a b →
      p.support.idxOf a + 1 = p.support.idxOf b ∨
        p.support.idxOf b + 1 = p.support.idxOf a := fun {a b} hab ↦ by
    have hstep : ∀ {c d : V}, (c, d) ∈ p.support.zip p.support.tail →
        p.support.idxOf c + 1 = p.support.idxOf d := fun {c d} hcd ↦ by
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hcd
      have hi1 : i < p.support.length := by
        simp only [List.length_zip, List.length_tail] at hi; omega
      have hi2 : i + 1 < p.support.length := by
        simp only [List.length_zip, List.length_tail] at hi; omega
      have hpair : (p.support[i], p.support[i + 1]) = (c, d) := by
        simpa [List.getElem_zip, List.getElem_tail] using hget
      have hc : p.support[i] = c := congrArg Prod.fst hpair
      have hd : p.support[i + 1] = d := congrArg Prod.snd hpair
      rw [← hc, ← hd, hp.support_nodup.idxOf_getElem i hi1,
        hp.support_nodup.idxOf_getElem (i + 1) hi2]
    have hmem_zip : ∀ {x y : V} (q : G.Walk x y), s(a, b) ∈ q.edges →
        (a, b) ∈ q.support.zip q.support.tail ∨ (b, a) ∈ q.support.zip q.support.tail := by
      intro x y q
      induction q with
      | nil => simp
      | @cons x y z hxy q' ih =>
        rw [Walk.edges_cons, List.mem_cons]
        rintro (hEq | hmem')
        · rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · left; cases q' <;> simp [Walk.support_cons]
          · right; cases q' <;> simp [Walk.support_cons]
        · rcases ih hmem' with h1 | h2
          · left
            rw [Walk.support_cons, List.tail_cons, ← q'.cons_tail_support, List.zip_cons_cons]
            exact List.mem_cons_of_mem _ (by simpa [q'.cons_tail_support] using h1)
          · right
            rw [Walk.support_cons, List.tail_cons, ← q'.cons_tail_support, List.zip_cons_cons]
            exact List.mem_cons_of_mem _ (by simpa [q'.cons_tail_support] using h2)
    exact (hmem_zip p ((p.mem_edges_toSubgraph).mp hab)).imp hstep hstep
  refine isAcyclic_of_forall_adj_le_eq (fun w : p.toSubgraph.verts ↦ p.support.idxOf w.val)
      fun a b c hab hac hba hca ↦ ?_
  have hb_eq : p.support.idxOf b.val + 1 = p.support.idxOf a.val := by
    rcases hidx_adj hab with h | h <;> omega
  have hc_eq : p.support.idxOf c.val + 1 = p.support.idxOf a.val := by
    rcases hidx_adj hac with h | h <;> omega
  have hb_lt : p.support.idxOf b.val < p.support.length :=
    List.idxOf_lt_length_iff.mpr ((p.mem_verts_toSubgraph).mp b.property)
  have hc_lt : p.support.idxOf c.val < p.support.length :=
    List.idxOf_lt_length_iff.mpr ((p.mem_verts_toSubgraph).mp c.property)
  have hidx_eq : p.support.idxOf b.val = p.support.idxOf c.val := by omega
  apply Subtype.ext
  calc b.val = p.support[p.support.idxOf b.val]'hb_lt := (List.getElem_idxOf hb_lt).symm
    _ = p.support[p.support.idxOf c.val]'hc_lt := by simp [hidx_eq]
    _ = c.val := List.getElem_idxOf hc_lt

private lemma injOn_metricBall_of_no_fibre_mate {G : SimpleGraph V} {H : SimpleGraph W}
    {π : V → W} (hπ : IsWeakCovering G H π) (hdtl : HasDisjointTreeLifting G H π)
    {x : V} {m : ℕ}
    (hfar : ∀ y : V, π y = π x → y ≠ x → ((2 * m : ℕ) : ℕ∞) < G.edist x y) :
    Set.InjOn π (G.metricBall x m) := by
  intro u hu v hv huv
  by_contra hne
  have hHux : H.edist (π u) (π x) ≤ m :=
    (hπ.edist_le u x).trans (edist_comm.trans_le hu)
  have hreach : H.Reachable (π u) (π x) :=
    reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top m) hHux)
  obtain ⟨p, hp_path, hp_len⟩ := hreach.exists_path_of_dist
  have hp_le : p.length ≤ m := by
    rw [hp_len, ← Nat.cast_le (α := ℕ∞), hreach.coe_dist_eq_edist]; exact hHux
  obtain ⟨T₁, T₂, hT₁, hT₂, hu₁, hv₂, hdisj⟩ :=
    hdtl p.toSubgraph (isTree_toSubgraph_of_isPath p hp_path) hne huv p.start_mem_verts_toSubgraph
  have hdist_lift : ∀ {a : V} {T' : G.Subgraph} (hT' : IsSubgraphLift G H π p.toSubgraph T')
      (ha : a ∈ T'.verts) (haπ : π a = π u),
      ∃ z ∈ T'.verts, π z = π x ∧ G.edist a z ≤ m := by
    intro a T' hT' ha haπ
    obtain ⟨z, hz, hzπ⟩ := hT'.1.surjOn p.end_mem_verts_toSubgraph
    let pSub := p.mapToSubgraph
    have ha_eq : hT'.iso.symm ⟨π u, p.start_mem_verts_toSubgraph⟩ = ⟨a, ha⟩ := by
      apply hT'.iso.injective; apply Subtype.ext; simp [haπ]
    have hz_eq : hT'.iso.symm ⟨π x, p.end_mem_verts_toSubgraph⟩ = ⟨z, hz⟩ := by
      apply hT'.iso.injective; apply Subtype.ext; simp [hzπ]
    let qSub := pSub.map hT'.iso.symm.toHom
    let q : G.Walk a z :=
      (qSub.map T'.hom).copy (congrArg Subtype.val ha_eq) (congrArg Subtype.val hz_eq)
    have h1 : q.length = pSub.length :=
      (Walk.length_copy _ _ _).trans ((Walk.length_map _ _).trans (Walk.length_map _ _))
    have h2 : pSub.length = p.length := by
      have h3 := congrArg Walk.length p.map_mapToSubgraph_hom; rw [Walk.length_map] at h3; exact h3
    exact ⟨z, hz, hzπ, q.edist_le.trans (Nat.cast_le.mpr (by omega))⟩
  obtain ⟨z₁, hz₁, hz₁π, hd₁⟩ := hdist_lift hT₁ hu₁ rfl
  obtain ⟨z₂, hz₂, hz₂π, hd₂⟩ := hdist_lift hT₂ hv₂ huv.symm
  have hz_ne : z₁ ≠ z₂ := fun hEq ↦ Set.disjoint_left.mp hdisj hz₁ (hEq ▸ hz₂)
  by_cases h1 : z₁ ≠ x
  · have hle : G.edist x z₁ ≤ ((2 * m : ℕ) : ℕ∞) := by
      calc G.edist x z₁ ≤ G.edist x u + G.edist u z₁ := G.edist_triangle
        _ ≤ (m : ℕ∞) + m := add_le_add hu hd₁
        _ = ((2 * m : ℕ) : ℕ∞) := by rw [two_mul, Nat.cast_add]
    exact not_lt_of_ge hle (hfar z₁ hz₁π h1)
  · have hle : G.edist x z₂ ≤ ((2 * m : ℕ) : ℕ∞) := by
      calc G.edist x z₂ ≤ G.edist x v + G.edist v z₂ := G.edist_triangle
        _ ≤ (m : ℕ∞) + m := add_le_add hv hd₂
        _ = ((2 * m : ℕ) : ℕ∞) := by rw [two_mul, Nat.cast_add]
    exact not_lt_of_ge hle (hfar z₂ hz₂π fun hEq ↦ hz_ne ((not_ne_iff.mp h1).trans hEq.symm))

private lemma iso_induce_metricBall_of_injOn {G : SimpleGraph V} {H : SimpleGraph W} {π : V → W}
    (hπ : IsWeakCovering G H π) {x : V} {m : ℕ}
    (hinj : Set.InjOn π (G.metricBall x (m + 1))) :
    ∃ e : G.induce (G.metricBall x m) ≃g H.induce (H.metricBall (π x) m),
      (e ⟨x, G.self_mem_metricBall x m⟩).val = π x := by
  have hbij : Set.BijOn π (G.metricBall x m) (H.metricBall (π x) m) :=
    ⟨fun y hy ↦ (hπ.edist_le x y).trans hy, hinj.mono (G.metricBall_mono (Nat.le_succ m)),
      by rw [← hπ.image_metricBall x m]; exact Set.surjOn_image π _⟩
  refine ⟨{ toEquiv := hbij.equiv π, map_rel_iff' := fun {a b} ↦ ?_ }, rfl⟩
  change H.Adj (π a.val) (π b.val) ↔ G.Adj a.val b.val
  refine ⟨fun hadjH ↦ ?_, fun hadjG ↦ ?_⟩
  · obtain ⟨b', hab', hb'π⟩ := hπ.2 a.val (π b.val) hadjH
    have hEq := hinj (G.adj_mem_metricBall_succ a.property hab')
      (G.metricBall_mono (Nat.le_succ m) b.property) hb'π
    exact hEq ▸ hab'
  · rcases hπ.1 hadjG with heq | hadjH
    · exact absurd (hinj (G.metricBall_mono (Nat.le_succ m) a.property)
        (G.metricBall_mono (Nat.le_succ m) b.property) heq) hadjG.ne
    · exact hadjH

private lemma walk_in_metricBall {G : SimpleGraph V} {x₀ v : V} {m : ℕ}
    (p : G.Walk x₀ v) (hp : p.length ≤ m) :
    ∃ q : (G.induce (G.metricBall x₀ m)).Walk ⟨x₀, G.self_mem_metricBall x₀ m⟩
      ⟨v, mem_metricBall_iff_exists_walk.mpr ⟨p, hp⟩⟩, q.length = p.length := by
  have hmem : ∀ w ∈ p.support, w ∈ G.metricBall x₀ m := fun w hw ↦ by
    classical
    exact mem_metricBall_iff_exists_walk.mpr ⟨p.takeUntil w hw,
      (p.length_takeUntil_le_length hw).trans hp⟩
  refine ⟨p.induce (G.metricBall x₀ m) hmem, ?_⟩
  have hs := congrArg List.length (Walk.support_induce (s := G.metricBall x₀ m) p hmem)
  simp only [Walk.length_support, List.length_attachWith] at hs; omega

private lemma ballIso_maps_smaller_ball {G : SimpleGraph V} {H : SimpleGraph W}
    {x₀ : V} {u₀ : W} {m k : ℕ} (hmk : m ≤ k)
    (e : G.induce (G.metricBall x₀ k) ≃g H.induce (H.metricBall u₀ k))
    (he0 : (e ⟨x₀, G.self_mem_metricBall x₀ k⟩).val = u₀)
    {v : V} (hv : v ∈ G.metricBall x₀ m) :
    (e ⟨v, G.metricBall_mono hmk hv⟩).val ∈ H.metricBall u₀ m := by
  obtain ⟨p, hp⟩ := mem_metricBall_iff_exists_walk.mp hv
  obtain ⟨q, hq_len⟩ := walk_in_metricBall p (hp.trans hmk)
  let qH := q.map e.toHom
  let pH := (qH.map (Embedding.induce (H.metricBall u₀ k)).toHom).copy he0 rfl
  refine mem_metricBall_iff_exists_walk.mpr ⟨pH, ?_⟩
  have hpH : pH.length = q.length := by
    calc pH.length = (qH.map (Embedding.induce (H.metricBall u₀ k)).toHom).length :=
          Walk.length_copy _ _ _
      _ = qH.length := Walk.length_map _ _
      _ = q.length := Walk.length_map _ _
  exact hpH.symm ▸ hq_len.symm ▸ hp

private def ballIso_restrict {G : SimpleGraph V} {H : SimpleGraph W} {x₀ : V} {u₀ : W}
    {m k : ℕ} (hmk : m ≤ k) (e : G.induce (G.metricBall x₀ k) ≃g H.induce (H.metricBall u₀ k))
    (he0 : (e ⟨x₀, G.self_mem_metricBall x₀ k⟩).val = u₀)
    (he0_symm : ((e.symm) ⟨u₀, H.self_mem_metricBall u₀ k⟩).val = x₀) :
    G.induce (G.metricBall x₀ m) ≃g H.induce (H.metricBall u₀ m) where
  toFun a := ⟨(e ⟨a.val, G.metricBall_mono hmk a.property⟩).val,
    ballIso_maps_smaller_ball hmk e he0 a.property⟩
  invFun b := ⟨(e.symm ⟨b.val, H.metricBall_mono hmk b.property⟩).val,
    ballIso_maps_smaller_ball hmk e.symm he0_symm b.property⟩
  left_inv a := by apply Subtype.ext; simp
  right_inv b := by apply Subtype.ext; simp
  map_rel_iff' {a b} :=
    e.map_rel_iff (a := ⟨a.val, G.metricBall_mono hmk a.property⟩) (b :=
        ⟨b.val, G.metricBall_mono hmk b.property⟩)

private lemma exists_iso_of_forall_metricBall_iso {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (hG : G.Connected) (hH : H.Connected)
    (x₀ : V) (u₀ : W)
    (hball : ∀ m : ℕ, ∃ e : G.induce (G.metricBall x₀ m) ≃g H.induce (H.metricBall u₀ m),
      (e ⟨x₀, G.self_mem_metricBall x₀ m⟩).val = u₀) :
    Nonempty (G ≃g H) := by
  classical
  let e := fun k ↦ (hball k).choose
  have he0 : ∀ k, (e k ⟨x₀, G.self_mem_metricBall x₀ k⟩).val = u₀ := fun k ↦ (hball k).choose_spec
  have he0_symm : ∀ k, ((e k).symm ⟨u₀, H.self_mem_metricBall u₀ k⟩).val = x₀ := fun k ↦ by
    have h := congrArg (fun a ↦ ((e k).symm a).val) (Subtype.ext (he0 k) :
      e k ⟨x₀, G.self_mem_metricBall x₀ k⟩ = ⟨u₀, H.self_mem_metricBall u₀ k⟩)
    simpa using h.symm
  let P (m : ℕ) :=
    (G.metricBall x₀ m → H.metricBall u₀ m) × (H.metricBall u₀ m → G.metricBall x₀ m)
  have hP_fin : ∀ m, Finite (P m) := fun m ↦ by
    have _ : Finite (G.metricBall x₀ m) := (G.finite_metricBall x₀ m).to_subtype
    have _ : Finite (H.metricBall u₀ m) := (H.finite_metricBall u₀ m).to_subtype
    infer_instance
  let restrictPair (m k : ℕ) (hmk : m ≤ k) : P m :=
    (fun v ↦ ⟨(e k ⟨v.val, G.metricBall_mono hmk v.property⟩).val,
        ballIso_maps_smaller_ball hmk (e k) (he0 k) v.property⟩,
     fun w ↦ ⟨((e k).symm ⟨w.val, H.metricBall_mono hmk w.property⟩).val,
        ballIso_maps_smaller_ball hmk (e k).symm (he0_symm k) w.property⟩)
  let seq : ∀ m : ℕ, {S : Set ℕ // S.Infinite ∧ (∀ k ∈ S, m ≤ k) ∧
      ∃ p : P m, ∀ (k : ℕ) (hk : k ∈ S) (hmk : m ≤ k), restrictPair m k hmk = p} :=
    Nat.rec
      ⟨Set.univ, Set.infinite_univ, fun _ _ ↦ Nat.zero_le _,
        ⟨restrictPair 0 0 le_rfl, fun k _ _ ↦ by
          ext v
          · have hv : v.val = x₀ := by simpa [metricBall_zero] using v.property
            simp [restrictPair, hv, he0]
          · have hv : v.val = u₀ := by simpa [metricBall_zero] using v.property
            simp [restrictPair, hv, he0_symm]⟩⟩
      fun m ih ↦ by
        let S' : Set ℕ := ih.val \ {m}
        have hS'_inf : S'.Infinite := ih.property.1.sdiff (Set.finite_singleton m)
        have hS'_ge : ∀ k ∈ S', m + 1 ≤ k := fun k ⟨hk, hne⟩ ↦ by
          have := ih.property.2.1 k hk
          have : k ≠ m := by simpa using hne
          omega
        have _ : Finite (P (m + 1)) := hP_fin (m + 1)
        have _ : Infinite S' := hS'_inf.to_subtype
        have hex : ∃ p : P (m + 1),
            ((fun k : S' ↦ restrictPair (m +
                1) k.val (hS'_ge k.val k.property)) ⁻¹' {p}).Infinite := by
          obtain ⟨p, hp⟩ := Finite.exists_infinite_fiber
            (fun k : S' ↦ restrictPair (m + 1) k.val (hS'_ge k.val k.property))
          exact ⟨p, Set.infinite_coe_iff.mp hp⟩
        let T : Set ℕ := Subtype.val ''
          ((fun k : S' ↦ restrictPair (m + 1) k.val (hS'_ge k.val k.property)) ⁻¹' {hex.choose})
        exact ⟨T, hex.choose_spec.image Subtype.val_injective.injOn,
          (by rintro k ⟨⟨k', hk'⟩, _, rfl⟩; exact hS'_ge k' hk'),
          ⟨hex.choose, by rintro k ⟨⟨k', hk'⟩, hk'p, rfl⟩ _; exact hk'p⟩⟩
  have hS_sub : ∀ m : ℕ, (seq (m + 1)).val ⊆ (seq m).val := fun m k ⟨⟨_, hk', _⟩, _, hk⟩ ↦
    hk ▸ hk'
  have hS_mono : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → (seq m₂).val ⊆ (seq m₁).val := by
    intro m₁ m₂ h
    induction h with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact (hS_sub _).trans ih
  let p_at (m : ℕ) : P m := (seq m).property.2.2.choose
  have hp_spec : ∀ (m k : ℕ) (hk : k ∈ (seq m).val),
      restrictPair m k ((seq m).property.2.1 k hk) = p_at m :=
    fun m k hk ↦ (seq m).property.2.2.choose_spec k hk ((seq m).property.2.1 k hk)
  let F : V → W := fun v ↦
    ((p_at (G.dist x₀ v)).1 ⟨v, by
      rw [mem_metricBall_iff, ← (hG x₀ v).coe_dist_eq_edist]⟩).val
  let Finv : W → V := fun w ↦
    ((p_at (H.dist u₀ w)).2 ⟨w, by
      rw [mem_metricBall_iff, ← (hH u₀ w).coe_dist_eq_edist]⟩).val
  have hF_eq : ∀ {m k : ℕ} (hk : k ∈ (seq m).val) {v : V} (hv : G.dist x₀ v ≤ m),
      F v = (e k ⟨v, G.metricBall_mono ((seq m).property.2.1 k hk)
        (by rw [mem_metricBall_iff, ← (hG x₀ v).coe_dist_eq_edist]
            exact Nat.cast_le.mpr hv)⟩).val := by
    intro m k hk v hv
    have hv_ball : v ∈ G.metricBall x₀ (G.dist x₀ v) := by
      rw [mem_metricBall_iff, ← (hG x₀ v).coe_dist_eq_edist]
    exact (congrArg (fun pr : P _ ↦ (pr.1 ⟨v, hv_ball⟩).val)
      (hp_spec (G.dist x₀ v) k (hS_mono hv hk))).symm
  have hFinv_eq : ∀ {m k : ℕ} (hk : k ∈ (seq m).val) {w : W} (hw : H.dist u₀ w ≤ m),
      Finv w = ((e k).symm ⟨w, H.metricBall_mono ((seq m).property.2.1 k hk)
        (by rw [mem_metricBall_iff, ← (hH u₀ w).coe_dist_eq_edist]
            exact Nat.cast_le.mpr hw)⟩).val := by
    intro m k hk w hw
    have hw_ball : w ∈ H.metricBall u₀ (H.dist u₀ w) := by
      rw [mem_metricBall_iff, ← (hH u₀ w).coe_dist_eq_edist]
    exact (congrArg (fun pr : P _ ↦ (pr.2 ⟨w, hw_ball⟩).val)
      (hp_spec (H.dist u₀ w) k (hS_mono hw hk))).symm
  refine ⟨{ toFun := F, invFun := Finv, left_inv := ?_, right_inv := ?_, map_rel_iff' := ?_ }⟩
  · intro v
    obtain ⟨k, hk⟩ := (seq (max (G.dist x₀ v) (H.dist u₀ (F v)))).property.1.nonempty
    have h1 := hF_eq hk (le_max_left _ _)
    have h2 := hFinv_eq hk (le_max_right _ _)
    have hv_mem : v ∈ G.metricBall x₀ k := G.metricBall_mono ((seq _).property.2.1 k hk)
      (by rw [mem_metricBall_iff, ← (hG x₀ v).coe_dist_eq_edist]
          exact Nat.cast_le.mpr (le_max_left _ _))
    have hFv_mem : F v ∈ H.metricBall u₀ k := H.metricBall_mono ((seq _).property.2.1 k hk)
      (by rw [mem_metricBall_iff, ← (hH u₀ (F v)).coe_dist_eq_edist]
          exact Nat.cast_le.mpr (le_max_right _ _))
    have hsub : (⟨F v, hFv_mem⟩ : H.metricBall u₀ k) = e k ⟨v, hv_mem⟩ := Subtype.ext h1
    rw [h2]; simp [hsub]
  · intro w
    obtain ⟨k, hk⟩ := (seq (max (H.dist u₀ w) (G.dist x₀ (Finv w)))).property.1.nonempty
    have h1 := hFinv_eq hk (le_max_left _ _)
    have h2 := hF_eq hk (le_max_right _ _)
    have hw_mem : w ∈ H.metricBall u₀ k := H.metricBall_mono ((seq _).property.2.1 k hk)
      (by rw [mem_metricBall_iff, ← (hH u₀ w).coe_dist_eq_edist]
          exact Nat.cast_le.mpr (le_max_left _ _))
    have hFw_mem : Finv w ∈ G.metricBall x₀ k := G.metricBall_mono ((seq _).property.2.1 k hk)
      (by rw [mem_metricBall_iff, ← (hG x₀ (Finv w)).coe_dist_eq_edist]
          exact Nat.cast_le.mpr (le_max_right _ _))
    have hsub : (⟨Finv w, hFw_mem⟩ : G.metricBall x₀ k) = (e k).symm ⟨w, hw_mem⟩ := Subtype.ext h1
    rw [h2]; simp [hsub]
  · intro a b
    obtain ⟨k, hk⟩ := (seq (max (G.dist x₀ a) (G.dist x₀ b))).property.1.nonempty
    change H.Adj (F a) (F b) ↔ G.Adj a b
    rw [hF_eq hk (le_max_left _ _), hF_eq hk (le_max_right _ _)]
    exact (e k).map_rel_iff

/-- A connected locally finite quasi-transitive graph admits no non-injective weak covering onto
an isomorphic graph (ball-growth Hopfian property). -/
theorem IsWeakCovering.injective_of_iso {G : SimpleGraph V} {H : SimpleGraph W} {π : V → W}
    [G.LocallyFinite] (hG : G.Connected) (hH : H.Connected)
    (hGqt : G.IsQuasiTransitive) (hπ : IsWeakCovering G H π) (e : G ≃g H) :
    Function.Injective π := by
  let bG : V → (ℕ → ℕ) := fun x r ↦ (G.metricBall x r).ncard
  let bH : W → (ℕ → ℕ) := fun u r ↦ (H.metricBall u r).ncard
  have hbG_aut : ∀ (φ : G ≃g G) (x : V), bG (φ x) = bG x := fun φ x ↦ funext fun r ↦ by
    simp only [bG, ← φ.image_metricBall x r]; exact Set.ncard_image_of_injective _ φ.injective
  have hbH_eq : ∀ x : V, bH (e x) = bG x := fun x ↦ funext fun r ↦ by
    simp only [bH, bG, ← e.image_metricBall x r]; exact Set.ncard_image_of_injective _ e.injective
  let q : MulAction.orbitRel.Quotient (G ≃g G) V → (ℕ → ℕ) :=
    Quotient.lift bG fun x y ⟨φ, hφ⟩ ↦ by simpa [← hφ] using hbG_aut φ y
  have hrange : Set.range bG = Set.range q := Set.ext fun f ↦
    ⟨fun ⟨x, hx⟩ ↦ ⟨Quotient.mk _ x, hx⟩,
     fun ⟨c, hc⟩ ↦ Quotient.inductionOn c (fun x hx ↦ ⟨x, hx⟩) hc⟩
  have _ : Finite (MulAction.orbitRel.Quotient (G ≃g G) V) := hGqt
  obtain ⟨x₀⟩ := hG.nonempty
  obtain ⟨_, ⟨x₁, rfl⟩, hf_max⟩ := (hrange ▸ Set.finite_range q).exists_maximal ⟨bG x₀, x₀, rfl⟩
  have : Nonempty V := ⟨x₀⟩
  obtain ⟨x, hx⟩ := hπ.surjective hH (e x₁)
  have hle : bG x₁ ≤ bG x := fun r ↦ by
    rw [← hbH_eq x₁]; simp only [bH, bG, ← hx, ← hπ.image_metricBall x r]
    exact Set.ncard_image_le (G.finite_metricBall x r)
  have hEq : bG x = bG x₁ := le_antisymm (hf_max ⟨x, rfl⟩ hle) hle
  have hinj_ball : ∀ r : ℕ, Set.InjOn π (G.metricBall x r) := fun r ↦ by
    have hcard : (π '' G.metricBall x r).ncard = (G.metricBall x r).ncard := by
      rw [hπ.image_metricBall x r]
      have h1 : bH (π x) r = bG x₁ r := by rw [hx, hbH_eq x₁]
      exact h1.trans (congrFun hEq.symm r)
    exact Set.injOn_of_ncard_image_eq hcard (G.finite_metricBall x r)
  intro a b hab
  refine hinj_ball (max (G.dist x a) (G.dist x b)) ?_ ?_ hab
  · rw [mem_metricBall_iff, ← (hG x a).coe_dist_eq_edist]; exact Nat.cast_le.mpr (le_max_left _ _)
  · rw [mem_metricBall_iff, ← (hG x b).coe_dist_eq_edist]; exact Nat.cast_le.mpr (le_max_right _ _)

private def ballIso_of_iso {G : SimpleGraph V} {x₀ y₀ : V} (m : ℕ) (φ : G ≃g G)
    (hφ : φ x₀ = y₀) : G.induce (G.metricBall x₀ m) ≃g G.induce (G.metricBall y₀ m) where
  toFun a := ⟨φ a.val, by rw [← hφ, ← φ.image_metricBall]; exact ⟨a.val, a.property, rfl⟩⟩
  invFun b := ⟨φ.symm b.val, by
    have hb : b.val ∈ φ '' G.metricBall x₀ m := by rw [φ.image_metricBall, hφ]; exact b.property
    rcases hb with ⟨a, ha, hab⟩; simpa [← hab] using ha⟩
  left_inv a := Subtype.ext (φ.symm_apply_apply a.val)
  right_inv b := Subtype.ext (φ.apply_symm_apply b.val)
  map_rel_iff' := φ.map_rel_iff

/-- Automatic tameness (Martineau--Severo): every non-injective weak covering map with the
disjoint tree-lifting property between connected locally finite quasi-transitive graphs has tame
fibres. -/
theorem IsWeakCovering.hasTameFibres_of_isQuasiTransitive {G : SimpleGraph V} {H : SimpleGraph W}
    {π : V → W} [G.LocallyFinite] [H.LocallyFinite] (hG : G.Connected) (hH : H.Connected)
    (hGqt : G.IsQuasiTransitive) (hHqt : H.IsQuasiTransitive)
    (hπ : IsWeakCovering G H π) (hdtl : HasDisjointTreeLifting G H π)
    (hni : ¬ Function.Injective π) :
    HasTameFibres G π := by
  classical
  by_contra hnot
  rw [hasTameFibres_iff] at hnot
  push Not at hnot
  have hx_ex : ∀ m : ℕ, ∃ x : V,
      ∃ e : G.induce (G.metricBall x m) ≃g H.induce (H.metricBall (π x) m),
        (e ⟨x, G.self_mem_metricBall x m⟩).val = π x := fun m ↦ by
    obtain ⟨x, hx⟩ := hnot (2 * (m + 1))
    exact ⟨x, iso_induce_metricBall_of_injOn hπ (injOn_metricBall_of_no_fibre_mate hπ hdtl hx)⟩
  let xm : ℕ → V := fun m ↦ (hx_ex m).choose
  let em : ∀ m : ℕ, G.induce (G.metricBall (xm m) m) ≃g H.induce (H.metricBall (π (xm m)) m) :=
    fun m ↦ (hx_ex m).choose_spec.choose
  have hem0 : ∀ m : ℕ, (em m ⟨xm m, G.self_mem_metricBall (xm m) m⟩).val = π (xm m) :=
    fun m ↦ (hx_ex m).choose_spec.choose_spec
  have _ : Finite (MulAction.orbitRel.Quotient (G ≃g G) V) := hGqt
  have _ : Finite (MulAction.orbitRel.Quotient (H ≃g H) W) := hHqt
  let pair : ℕ → MulAction.orbitRel.Quotient (G ≃g G) V × MulAction.orbitRel.Quotient (H ≃g H) W :=
    fun m ↦ (Quotient.mk _ (xm m), Quotient.mk _ (π (xm m)))
  obtain ⟨⟨qG, qH⟩, hinf⟩ := Finite.exists_infinite_fiber pair
  induction qG using Quotient.ind with
  | _ x₀ =>
    induction qH using Quotient.ind with
    | _ u₀ =>
      have hballs : ∀ m : ℕ,
          ∃ e : G.induce (G.metricBall x₀ m) ≃g H.induce (H.metricBall u₀ m),
            (e ⟨x₀, G.self_mem_metricBall x₀ m⟩).val = u₀ := fun m ↦ by
        obtain ⟨k, hk_mem, hmk⟩ := (Set.infinite_coe_iff.mp hinf).exists_gt m
        obtain ⟨φ, hφ⟩ := Quotient.exact (congrArg Prod.fst (hk_mem : pair k = _))
        obtain ⟨ψ, hψ⟩ := Quotient.exact (congrArg Prod.snd (hk_mem : pair k = _))
        change φ x₀ = xm k at hφ
        change ψ u₀ = π (xm k) at hψ
        have hsymm0 : ((em k).symm ⟨π (xm k), H.self_mem_metricBall (π (xm k)) k⟩).val = xm k := by
          have h := congrArg (fun a ↦ ((em k).symm a).val) (Subtype.ext (hem0 k) :
            em k ⟨xm k, G.self_mem_metricBall (xm k) k⟩ =
              ⟨π (xm k), H.self_mem_metricBall (π (xm k)) k⟩)
          simpa using h.symm
        let eRestr := ballIso_restrict (Nat.le_of_lt hmk) (em k) (hem0 k) hsymm0
        refine ⟨((ballIso_of_iso m φ hφ).trans eRestr).trans (ballIso_of_iso m ψ hψ).symm, ?_⟩
        have h1 : ballIso_of_iso m φ hφ ⟨x₀, G.self_mem_metricBall x₀ m⟩ =
            ⟨xm k, G.self_mem_metricBall (xm k) m⟩ := Subtype.ext hφ
        change ((ballIso_of_iso m ψ hψ).symm
          (eRestr (ballIso_of_iso m φ hφ ⟨x₀, G.self_mem_metricBall x₀ m⟩))).val = u₀
        rw [h1]
        change ψ.symm ((em k ⟨xm k, G.self_mem_metricBall (xm k) k⟩).val) = u₀
        rw [hem0 k, ← hψ, ψ.symm_apply_apply]
      obtain ⟨iso⟩ := exists_iso_of_forall_metricBall_iso hG hH x₀ u₀ hballs
      exact hni (hπ.injective_of_iso hG hH hGqt iso)

end AutomaticTameness

/-! ### 5. Uniform Duplicated Exits -/

section DuplicatedExits

variable {V W : Type*}

/-- The local lift cluster `Z(x, r)` around `x : V` of radius `r`: the connected component of `x`
in the subgraph of `G` induced on `π ⁻¹' H.metricBall (π x) r ∩ G.metricBall x (3 * r)`. -/
@[expose] def liftCluster (G : SimpleGraph V) (H : SimpleGraph W) (π : V → W)
    (x : V) (r : ℕ) : Set V :=
  {z : V | ∃ hz : z ∈ π ⁻¹' H.metricBall (π x) r ∩ G.metricBall x (3 * r),
    (G.induce (π ⁻¹' H.metricBall (π x) r ∩ G.metricBall x (3 * r))).Reachable
      ⟨x, H.self_mem_metricBall (π x) r, G.self_mem_metricBall x (3 * r)⟩ ⟨z, hz⟩}

/-- Definitional expansion of `PaperLib.SimpleGraph.liftCluster`. -/
lemma liftCluster_def (G : SimpleGraph V) (H : SimpleGraph W) (π : V → W) (x : V) (r : ℕ) :
    liftCluster G H π x r =
      {z : V | ∃ hz : z ∈ π ⁻¹' H.metricBall (π x) r ∩ G.metricBall x (3 * r),
        (G.induce (π ⁻¹' H.metricBall (π x) r ∩ G.metricBall x (3 * r))).Reachable
          ⟨x, H.self_mem_metricBall (π x) r, G.self_mem_metricBall x (3 * r)⟩ ⟨z, hz⟩} := rfl

/-- Membership characterization of `PaperLib.SimpleGraph.liftCluster`. -/
lemma mem_liftCluster_iff {G : SimpleGraph V} {H : SimpleGraph W} {π : V → W} {x z : V} {r : ℕ} :
    z ∈ liftCluster G H π x r ↔
      ∃ hz : z ∈ π ⁻¹' H.metricBall (π x) r ∩ G.metricBall x (3 * r),
        (G.induce (π ⁻¹' H.metricBall (π x) r ∩ G.metricBall x (3 * r))).Reachable
          ⟨x, H.self_mem_metricBall (π x) r, G.self_mem_metricBall x (3 * r)⟩ ⟨z, hz⟩ := Iff.rfl

/-- Every vertex belongs to its own local lift cluster. -/
lemma self_mem_liftCluster (G : SimpleGraph V) (H : SimpleGraph W) (π : V → W) (x : V) (r : ℕ) :
    x ∈ liftCluster G H π x r :=
  ⟨⟨H.self_mem_metricBall (π x) r, G.self_mem_metricBall x (3 * r)⟩, .refl _⟩

/-- Every vertex of `liftCluster G H π x r` maps into `H.metricBall (π x) r`. -/
lemma liftCluster_subset_preimage_metricBall (G : SimpleGraph V) (H : SimpleGraph W)
    (π : V → W) (x : V) (r : ℕ) :
    liftCluster G H π x r ⊆ π ⁻¹' H.metricBall (π x) r := fun _ ⟨hz, _⟩ ↦ hz.1

/-- Every vertex of `liftCluster G H π x r` lies in `G.metricBall x (3 * r)`. -/
lemma liftCluster_subset_metricBall (G : SimpleGraph V) (H : SimpleGraph W)
    (π : V → W) (x : V) (r : ℕ) :
    liftCluster G H π x r ⊆ G.metricBall x (3 * r) := fun _ ⟨hz, _⟩ ↦ hz.2

/-- In a locally finite graph, every local lift cluster `liftCluster G H π x r` is finite. -/
lemma finite_liftCluster (G : SimpleGraph V) [G.LocallyFinite] (H : SimpleGraph W)
    (π : V → W) (x : V) (r : ℕ) : (liftCluster G H π x r).Finite :=
  (G.finite_metricBall x (3 * r)).subset (liftCluster_subset_metricBall G H π x r)

private lemma exists_bfs_parent {H : SimpleGraph W} {u w : W}
    (hreach : H.Reachable u w) (hne : w ≠ u) :
    ∃ p : W, H.Adj p w ∧ H.dist u p + 1 = H.dist u w ∧ H.Reachable u p := by
  obtain ⟨q, hq⟩ := hreach.exists_walk_length_eq_dist
  have hpos : 0 < H.dist u w := hreach.pos_dist_of_ne hne.symm
  have hnp : ¬ q.Nil := fun hnil ↦ by have := Walk.Nil.length_eq_zero hnil; omega
  refine ⟨q.penultimate, q.adj_penultimate hnp, ?_, q.dropLast.reachable⟩
  have hle1 : H.dist u q.penultimate ≤ q.dropLast.length := dist_le q.dropLast
  have hdl : q.dropLast.length + 1 = q.length := by have := Walk.length_dropLast q; omega
  have hle2 : H.dist u w ≤ H.dist u q.penultimate + 1 :=
    (q.dropLast.reachable.dist_triangle_left w).trans
      (by rw [dist_eq_one_iff_adj.mpr (q.adj_penultimate hnp)])
  omega

/-- Uniform duplicated exits (Martineau--Severo): under a weak covering map with tame fibres and
disjoint tree-lifting, there exists a radius `r ≥ 1` such that for every `x : V` and every
`v ∈ H.metricSphere (π x) (r + 1)`, there exist `p_v ∈ H.metricSphere (π x) r` and two distinct
edges `s(g₁, g₁') ≠ s(g₂, g₂')` of `G` lifting `{p_v, v}` with inner endpoints `g₁, g₂` in the
local lift cluster `liftCluster G H π x r` and outer endpoints `g₁', g₂'` in `π ⁻¹' {v}`. -/
theorem IsWeakCovering.exists_duplicated_exits {G : SimpleGraph V} {H : SimpleGraph W} {π : V → W}
    (hπ : IsWeakCovering G H π) (htame : HasTameFibres G π)
    (hdtl : HasDisjointTreeLifting G H π) :
    ∃ r : ℕ, 1 ≤ r ∧ ∀ (x : V) (v : W), v ∈ H.metricSphere (π x) (r + 1) →
      ∃ (p_v : W) (g₁ g₁' g₂ g₂' : V),
        p_v ∈ H.metricSphere (π x) r ∧ H.Adj p_v v ∧
        G.Adj g₁ g₁' ∧ G.Adj g₂ g₂' ∧ s(g₁, g₁') ≠ s(g₂, g₂') ∧
        g₁ ∈ liftCluster G H π x r ∧ g₂ ∈ liftCluster G H π x r ∧
        π g₁ = p_v ∧ π g₁' = v ∧ π g₂ = p_v ∧ π g₂' = v := by
  classical
  obtain ⟨R, hR⟩ := htame
  let r : ℕ := max 1 ((R + 1) / 2)
  have hR2r : R ≤ 2 * r := by have : (R + 1) / 2 ≤ r := le_max_right 1 _; omega
  refine ⟨r, le_max_left 1 _, fun x v hv ↦ ?_⟩
  obtain ⟨y, hyπ, hyx, hyd⟩ := hR x
  let u := π x
  let B := H.metricBall u (r + 1)
  have hB_reach : ∀ w ∈ B, H.Reachable u w := fun w hw ↦
    reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top (r + 1)) hw)
  let parent : W → W := fun w ↦
    if h : w ∈ B ∧ w ≠ u then (exists_bfs_parent (hB_reach w h.1) h.2).choose else u
  have hparent_spec : ∀ {w : W}, w ∈ B → w ≠ u →
      H.Adj (parent w) w ∧ H.dist u (parent w) + 1 = H.dist u w ∧ parent w ∈ B :=
    fun {w} hw hne ↦ by
      have hsp := (exists_bfs_parent (hB_reach w hw) hne).choose_spec
      rw [show parent w = (exists_bfs_parent (hB_reach w hw) hne).choose by simp [parent, hw, hne]]
      refine ⟨hsp.1, hsp.2.1, ?_⟩
      rw [mem_metricBall_iff, ← hsp.2.2.coe_dist_eq_edist]
      have hw_le : H.dist u w ≤ r + 1 := by
        rw [← Nat.cast_le (α := ℕ∞), (hB_reach w hw).coe_dist_eq_edist]; exact hw
      exact Nat.cast_le.mpr (by omega)
  let T : H.Subgraph :=
    { verts := B
      Adj := fun a b ↦ (a ∈ B ∧ b ∈ B) ∧ ((b ≠ u ∧ a = parent b) ∨ (a ≠ u ∧ b = parent a))
      adj_sub := by
        rintro a b ⟨⟨ha, hb⟩, ⟨hne, rfl⟩ | ⟨hne, rfl⟩⟩
        exacts [(hparent_spec hb hne).1, (hparent_spec ha hne).1.symm]
      edge_vert := fun h ↦ h.1.1
      symm := ⟨fun _ _ ⟨⟨ha, hb⟩, h⟩ ↦ ⟨⟨hb, ha⟩, h.symm⟩⟩ }
  have hT_dist_path : ∀ d : ℕ, ∀ w (hw : w ∈ B), H.dist u w = d →
      ∃ q : T.coe.Walk ⟨u, H.self_mem_metricBall u (r + 1)⟩ ⟨w, hw⟩,
        q.length = d ∧ ∀ z ∈ q.support, H.dist u z.val ≤ d := fun d ↦ by
    induction d with
    | zero =>
      intro w hw hd; obtain rfl : u = w := (hB_reach w hw).dist_eq_zero_iff.mp hd
      exact ⟨.nil, rfl, fun z hz ↦ by simp at hz; simp [hz]⟩
    | succ d ih =>
      intro w hw hd; have hne : w ≠ u := fun hEq ↦ by subst hEq; simp at hd
      obtain ⟨_, hdp, hpB⟩ := hparent_spec hw hne
      obtain ⟨q, hq_len, hq_dist⟩ := ih (parent w) hpB (by omega)
      have hadjT : T.coe.Adj ⟨parent w, hpB⟩ ⟨w, hw⟩ := ⟨⟨hpB, hw⟩, Or.inl ⟨hne, rfl⟩⟩
      refine ⟨q.concat hadjT, by rw [Walk.length_concat, hq_len], fun z hz ↦ ?_⟩
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact (hq_dist z hz).trans (Nat.le_succ d)
      · exact le_of_eq hd
  have hT_tree : T.coe.IsTree := by
    refine ⟨(connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨u, H.self_mem_metricBall u (r + 1)⟩⟩⟩, ?_⟩
    · obtain ⟨qa, _⟩ := hT_dist_path (H.dist u a.val) a.val a.property rfl
      obtain ⟨qb, _⟩ := hT_dist_path (H.dist u b.val) b.val b.property rfl
      exact qa.reachable.symm.trans qb.reachable
    · refine isAcyclic_of_forall_adj_le_eq (fun w : T.verts ↦ H.dist u w.val)
          fun a b c hab hac hba hca ↦ ?_
      have hmust : ∀ {z : T.verts}, T.coe.Adj a z → H.dist u z.val ≤ H.dist u a.val →
          z.val = parent a.val := fun {z} haz _ ↦ by
        rcases haz.2 with ⟨hne, heq⟩ | ⟨_, heq⟩
        · have := (hparent_spec z.property hne).2.1; rw [← heq] at this; omega
        · exact heq
      exact Subtype.ext ((hmust hab hba).trans (hmust hac hca).symm)
  obtain ⟨T₁, T₂, hT₁, hT₂, hx₁, hy₂, hdisj⟩ :=
    hdtl T hT_tree hyx.symm hyπ.symm (H.self_mem_metricBall u (r + 1))
  let S : Set V := π ⁻¹' H.metricBall u r ∩ G.metricBall x (3 * r)
  have hxS : x ∈ S := ⟨H.self_mem_metricBall u r, G.self_mem_metricBall x (3 * r)⟩
  have hreach_xy : G.Reachable x y :=
    reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top R) hyd)
  obtain ⟨γ, hγ_len⟩ := hreach_xy.exists_walk_length_eq_dist
  have hγ_le : γ.length ≤ 2 * r := by
    have : G.dist x y ≤ R := by rw [← Nat.cast_le (α := ℕ∞), hreach_xy.coe_dist_eq_edist]; exact hyd
    omega
  have hγ_in_S : ∀ z ∈ γ.support, z ∈ S := fun z hz ↦ by
    have hsplit : (γ.takeUntil z hz).length + (γ.dropUntil z hz).length = γ.length := by
      have h := congrArg Walk.length (γ.take_spec hz); rw [Walk.length_append] at h; exact h
    have hd_left : G.edist x z ≤ (γ.takeUntil z hz).length := (γ.takeUntil z hz).edist_le
    refine ⟨?_, hd_left.trans (Nat.cast_le.mpr (by omega))⟩
    change H.edist u (π z) ≤ r
    by_cases hkr : (γ.takeUntil z hz).length ≤ r
    · exact (hπ.edist_le x z).trans (hd_left.trans (Nat.cast_le.mpr hkr))
    · calc H.edist u (π z) = H.edist (π z) (π y) := by rw [hyπ, edist_comm]
        _ ≤ G.edist z y := hπ.edist_le z y
        _ ≤ (γ.dropUntil z hz).length := (γ.dropUntil z hz).edist_le
        _ ≤ r := Nat.cast_le.mpr (by omega)
  have hy_reach : (G.induce S).Reachable ⟨x, hxS⟩ ⟨y, hγ_in_S y γ.end_mem_support⟩ :=
    ⟨γ.induce S hγ_in_S⟩
  have hlift_in_Z : ∀ {a : V} {T' : G.Subgraph} (hT' : IsSubgraphLift G H π T T')
      (ha : a ∈ T'.verts) (haπ : π a = u) {haS : a ∈ S}
      (ha_reach : (G.induce S).Reachable ⟨x, hxS⟩ ⟨a, haS⟩)
      (ha_dist : G.edist x a ≤ 2 * r) {w : W} (hw : w ∈ H.metricBall u r),
      ∃ g ∈ T'.verts, π g = w ∧ g ∈ liftCluster G H π x r := by
    intro a T' hT' ha haπ haS ha_reach ha_dist w hw
    have hwB : w ∈ B := H.metricBall_mono (Nat.le_succ r) hw
    have hw_dist : H.dist u w ≤ r := by
      rw [← Nat.cast_le (α := ℕ∞), (hB_reach w hwB).coe_dist_eq_edist]; exact hw
    obtain ⟨qT, _, hqT_dist⟩ := hT_dist_path (H.dist u w) w hwB rfl
    obtain ⟨g, hg, hgπ⟩ := hT'.1.surjOn hwB
    have ha_eq : hT'.iso.symm ⟨u, H.self_mem_metricBall u (r + 1)⟩ = ⟨a, ha⟩ := by
      apply hT'.iso.injective; apply Subtype.ext; simp [haπ]
    have hg_eq : hT'.iso.symm ⟨w, hwB⟩ = ⟨g, hg⟩ := by
      apply hT'.iso.injective; apply Subtype.ext; simp [hgπ]
    let qSub := qT.map hT'.iso.symm.toHom
    let qG0 : G.Walk _ _ := qSub.map T'.hom
    let qG : G.Walk a g := qG0.copy (congrArg Subtype.val ha_eq) (congrArg Subtype.val hg_eq)
    have hqG_len : qG.length ≤ r := by
      have hlen : qG.length = qT.length :=
        (Walk.length_copy _ _ _).trans ((Walk.length_map _ _).trans (Walk.length_map _ _))
      omega
    have hqG_in_S : ∀ z ∈ qG.support, z ∈ S := fun z hz ↦ by
      have hz_proj : π z ∈ H.metricBall u r := by
        have hz' : z ∈ qG0.support := (Walk.support_copy _ _ _ : qG.support = qG0.support) ▸ hz
        rw [Walk.support_map, Walk.support_map, List.mem_map] at hz'
        rcases hz' with ⟨t, ht, rfl⟩
        rcases List.mem_map.mp ht with ⟨s, hs, rfl⟩
        have hsπ : π (hT'.iso.symm s).val = s.val :=
            congrArg Subtype.val (hT'.iso.apply_symm_apply s)
        change H.edist u (π (hT'.iso.symm s).val) ≤ r
        rw [hsπ, ← (hB_reach s.val s.property).coe_dist_eq_edist]
        exact Nat.cast_le.mpr ((hqT_dist s hs).trans hw_dist)
      have hz_dist : G.edist x z ≤ ((3 * r : ℕ) : ℕ∞) := by
        have htake : G.edist a z ≤ r := (qG.takeUntil z hz).edist_le.trans
          (Nat.cast_le.mpr ((qG.length_takeUntil_le_length hz).trans hqG_len))
        calc G.edist x z ≤ G.edist x a + G.edist a z := G.edist_triangle
          _ ≤ ((2 * r : ℕ) : ℕ∞) + r := add_le_add ha_dist htake
          _ = ((3 * r : ℕ) : ℕ∞) := by rw [← Nat.cast_add, show 2 * r + r = 3 * r by omega]
      exact ⟨hz_proj, hz_dist⟩
    exact ⟨g, hg, hgπ, hqG_in_S g qG.end_mem_support, ha_reach.trans ⟨qG.induce S hqG_in_S⟩⟩
  have hvB : v ∈ B := H.metricSphere_subset_metricBall u (r + 1) hv
  have hv_ne : v ≠ u := fun hEq ↦ by
    have : H.edist u v = 0 := by simp [hEq]
    rw [hv] at this; exact Nat.succ_ne_zero r (Nat.cast_injective this)
  obtain ⟨hpv_adj, hpv_dist, hpvB⟩ := hparent_spec hvB hv_ne
  have hv_dist : H.dist u v = r + 1 := by
    rw [← Nat.cast_inj (R := ℕ∞), (hB_reach v hvB).coe_dist_eq_edist]; exact hv
  have hpv_sph : parent v ∈ H.metricSphere u r := by
    rw [mem_metricSphere_iff, ← (hB_reach (parent v) hpvB).coe_dist_eq_edist]
    exact congrArg Nat.cast (by omega)
  have hpv_ball : parent v ∈ H.metricBall u r := H.metricSphere_subset_metricBall u r hpv_sph
  obtain ⟨g₁, hg₁, hg₁π, hg₁Z⟩ := hlift_in_Z hT₁ hx₁ rfl (.refl _) (by simp) hpv_ball
  obtain ⟨g₂, hg₂, hg₂π, hg₂Z⟩ :=
    hlift_in_Z hT₂ hy₂ hyπ hy_reach (hyd.trans (Nat.cast_le.mpr hR2r)) hpv_ball
  obtain ⟨g₁', hg₁', hg₁'π⟩ := hT₁.1.surjOn hvB
  obtain ⟨g₂', hg₂', hg₂'π⟩ := hT₂.1.surjOn hvB
  have hT_edge : T.Adj (parent v) v := ⟨⟨hpvB, hvB⟩, Or.inl ⟨hv_ne, rfl⟩⟩
  have hadj₁ : G.Adj g₁ g₁' := T₁.adj_sub ((hT₁.2 hg₁ hg₁').mpr (by rwa [hg₁π, hg₁'π]))
  have hadj₂ : G.Adj g₂ g₂' := T₂.adj_sub ((hT₂.2 hg₂ hg₂').mpr (by rwa [hg₂π, hg₂'π]))
  have hedg_ne : s(g₁, g₁') ≠ s(g₂, g₂') := fun hEq ↦ by
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Set.disjoint_left.mp hdisj hg₁ hg₂
    · exact Set.disjoint_left.mp hdisj hg₁ hg₂'
  exact ⟨parent v, g₁, g₁', g₂, g₂', hpv_sph, hpv_adj, hadj₁, hadj₂, hedg_ne,
    hg₁Z, hg₂Z, hg₁π, hg₁'π, hg₂π, hg₂'π⟩

end DuplicatedExits

/-! ### 6. Nontrivial Positive and Negative Witnesses -/

section Witnesses

private def fin6ToFin3 (i : Fin 6) : Fin 3 := ⟨i.val % 3, Nat.mod_lt _ (by omega)⟩

private def fin3ToFin2 (i : Fin 3) : Fin 2 := if i = 0 then 0 else 1

private def intParity (n : ℤ) : Fin 2 := if n % 2 = 0 then 0 else 1

private lemma isStrongCovering_cycleGraph6_fin6ToFin3 :
    IsStrongCovering (cycleGraph 6) ⊤ fin6ToFin3 := by
  refine ⟨by decide, fun x u hxu ↦ ?_⟩
  have hex : ∀ (a : Fin 6) (b : Fin 3), (⊤ : SimpleGraph (Fin 3)).Adj (fin6ToFin3 a) b →
      ∃ y : Fin 6, ((cycleGraph 6).Adj a y ∧ fin6ToFin3 y = b) ∧
        ∀ y' : Fin 6, ((cycleGraph 6).Adj a y' ∧ fin6ToFin3 y' = b) → y' = y := by decide
  exact hex x u hxu

private lemma cycleGraph6_edist_le_three_of_fin6ToFin3_eq (x y : Fin 6)
    (h : fin6ToFin3 x = fin6ToFin3 y) : (cycleGraph 6).edist x y ≤ 3 := by
  have hadj : ∀ a : Fin 6, (cycleGraph 6).Adj a (a + 1) := by decide
  rcases (by decide : ∀ a b : Fin 6, fin6ToFin3 a = fin6ToFin3 b → b = a ∨ b = a + 3) x y h
    with rfl | rfl
  · simp
  · exact (Walk.cons (hadj x) (Walk.cons (hadj (x + 1))
      (Walk.cons (by simpa [add_assoc] using hadj (x + 2)) .nil))).edist_le

/-- Positive nontrivial witness: the mod-3 projection `C₆ → K₃` is a non-injective strong
covering map with disjoint tree-lifting, tame fibres, and bounded fibres. -/
private theorem exists_nontrivial_strongCovering_witness :
    ∃ (G : SimpleGraph (Fin 6)) (H : SimpleGraph (Fin 3)) (π : Fin 6 → Fin 3),
      IsStrongCovering G H π ∧ IsWeakCovering G H π ∧ HasDisjointTreeLifting G H π ∧
      HasTameFibres G π ∧ HasBoundedFibres G π ∧ ¬ Function.Injective π := by
  have hsc := isStrongCovering_cycleGraph6_fin6ToFin3
  refine ⟨cycleGraph 6, ⊤, fin6ToFin3, hsc, hsc.isWeakCovering, hsc.hasDisjointTreeLifting,
    ⟨3, fun x ↦ ⟨x + 3, by revert x; decide, by revert x; decide,
      cycleGraph6_edist_le_three_of_fin6ToFin3_eq x (x + 3) (by revert x; decide)⟩⟩,
    ⟨3, cycleGraph6_edist_le_three_of_fin6ToFin3_eq⟩,
    fun hinj ↦ (by decide : (0 : Fin 6) ≠ 3) (hinj (by decide : fin6ToFin3 0 = fin6ToFin3 3))⟩

/-- Separating nontrivial witness: collapsing two vertices of `K₃` onto `K₂` gives a weak covering
map that is neither a strong covering map nor satisfies disjoint tree-lifting. -/
private theorem exists_nontrivial_weak_not_strong_witness :
    ∃ (G : SimpleGraph (Fin 3)) (H : SimpleGraph (Fin 2)) (π : Fin 3 → Fin 2),
      IsWeakCovering G H π ∧ ¬ IsStrongCovering G H π ∧ ¬ HasDisjointTreeLifting G H π := by
  refine ⟨⊤, ⊤, fin3ToFin2, ?_, ?_, ?_⟩
  · exact ⟨by decide, fun x u hxu ↦ (by decide : ∀ (a : Fin 3) (b : Fin 2),
      (⊤ : SimpleGraph (Fin 2)).Adj (fin3ToFin2 a) b →
        ∃ y : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj a y ∧ fin3ToFin2 y = b) x u hxu⟩
  · intro hsc
    obtain ⟨y, _, hy_uniq⟩ := hsc.2 0 1 (by decide)
    exact (by decide : (1 : Fin 3) ≠ 2) ((hy_uniq 1 ⟨by decide, by decide⟩).trans
      (hy_uniq 2 ⟨by decide, by decide⟩).symm)
  · intro hdtl
    have hadj01 : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
    let T : (⊤ : SimpleGraph (Fin 2)).Subgraph := (⊤ : SimpleGraph (Fin 2)).subgraphOfAdj hadj01
    obtain ⟨T₁, T₂, hT₁, hT₂, _, _, hdisj⟩ := hdtl T (IsTree.coe_subgraphOfAdj hadj01)
      (by decide : (1 : Fin 3) ≠ 2) (by decide) (by simp [T, fin3ToFin2])
    obtain ⟨a₁, ha₁, ha₁π⟩ := hT₁.1.surjOn (by simp [T] : (0 : Fin 2) ∈ T.verts)
    obtain ⟨a₂, ha₂, ha₂π⟩ := hT₂.1.surjOn (by simp [T] : (0 : Fin 2) ∈ T.verts)
    have hpre0 : ∀ a : Fin 3, fin3ToFin2 a = 0 → a = 0 := by decide
    exact Set.disjoint_left.mp hdisj (hpre0 a₁ ha₁π ▸ ha₁) (hpre0 a₂ ha₂π ▸ ha₂)

/-- Negative nontrivial witness for `IsWeakCovering`: `id : Fin 2 → Fin 2` is not a weak covering
from the empty graph `⊥` to `⊤`. -/
private theorem exists_nontrivial_not_weakCovering_witness :
    ∃ (G H : SimpleGraph (Fin 2)) (π : Fin 2 → Fin 2), ¬ IsWeakCovering G H π :=
  ⟨⊥, ⊤, id, fun h ↦ let ⟨_, hy, _⟩ := h.2 0 1 (by decide); hy⟩

/-- Separating nontrivial witness: the parity projection `hasse ℤ → K₂` is a weak covering with
tame fibres that does not have bounded fibres. -/
private theorem exists_nontrivial_tame_not_bounded_witness :
    ∃ (G : SimpleGraph ℤ) (H : SimpleGraph (Fin 2)) (π : ℤ → Fin 2),
      IsWeakCovering G H π ∧ HasTameFibres G π ∧ ¬ HasBoundedFibres G π := by
  have hadjZ : ∀ a b : ℤ, (hasse ℤ).Adj a b ↔ a + 1 = b ∨ b + 1 = a := fun a b ↦ by
    simp only [hasse_adj, covBy_iff_lt_and_eq_or_eq]
    refine ⟨?_, ?_⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; by_contra; have := h2 (a + 1) (by omega) (by omega); omega
      · right; by_contra; have := h2 (b + 1) (by omega) (by omega); omega
    · rintro (rfl | rfl)
      · exact Or.inl ⟨by omega, fun c _ _ ↦ by omega⟩
      · exact Or.inr ⟨by omega, fun c _ _ ↦ by omega⟩
  have hpar_succ : ∀ n : ℤ, intParity (n + 1) ≠ intParity n := fun n ↦ by
    rcases Int.emod_two_eq_zero_or_one n with h | h <;> simp [intParity, h, Int.add_emod]
  have hpar_add2 : ∀ n : ℤ, intParity (n + 2) = intParity n := fun n ↦ by
    dsimp [intParity]; simp [show (n + 2) % 2 = n % 2 by omega]
  refine ⟨hasse ℤ, ⊤, intParity, ?_, ?_, ?_⟩
  · refine ⟨fun x y hxy ↦ ?_, fun x u hxu ↦ ⟨x + 1, (hadjZ x (x + 1)).mpr (Or.inl rfl), ?_⟩⟩
    · rcases (hadjZ x y).mp hxy with rfl | rfl
      · exact Or.inr (hpar_succ x).symm
      · exact Or.inr (hpar_succ y)
    · have h1 := (intParity (x + 1)).isLt
      have h2 := (intParity x).isLt
      have h3 := u.isLt
      have h1' : (intParity (x + 1)).val ≠ (intParity x).val := Fin.val_ne_of_ne (hpar_succ x)
      have h2' : u.val ≠ (intParity x).val := Fin.val_ne_of_ne hxu.symm
      exact Fin.ext (by omega)
  · refine ⟨2, fun x ↦ ⟨x + 2, hpar_add2 x, by omega, ?_⟩⟩
    exact ((Walk.cons ((hadjZ x (x + 1)).mpr (Or.inl rfl))
      (Walk.cons ((hadjZ (x + 1) (x + 2)).mpr (Or.inl (by omega))) .nil)).edist_le).trans
        (by simp)
  · rintro ⟨K, hK⟩
    have hpar : intParity 0 = intParity (2 * (K + 1) : ℤ) := by simp [intParity]
    obtain ⟨p, hp⟩ := mem_metricBall_iff_exists_walk.mp (hK 0 (2 * (K + 1) : ℤ) hpar)
    have hdiff : ∀ {a b : ℤ} (q : (hasse ℤ).Walk a b), |b - a| ≤ q.length := fun q ↦ by
      induction q with
      | nil => simp
      | @cons a b c hab q' ih =>
        have hstep : |b - a| ≤ 1 := by rcases (hadjZ a b).mp hab with rfl | rfl <;> simp
        have htri : |c - a| ≤ |c - b| + |b - a| := by
          have := abs_add_le (c - b) (b - a); simpa [sub_add_sub_cancel] using this
        simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]; omega
    have hdp := hdiff p
    have hpZ : (p.length : ℤ) ≤ K := Int.ofNat_le.mpr hp
    have hK0 : (0 : ℤ) ≤ K := Int.natCast_nonneg K
    have habs : |(2 * (K + 1 : ℤ) : ℤ) - 0| = 2 * (K : ℤ) + 2 := by
      rw [sub_zero, abs_of_nonneg (by omega)]; omega
    rw [habs] at hdp; omega

/-- Negative nontrivial witness for `HasTameFibres`: the identity map on `K₂` does not have tame
fibres. -/
private theorem exists_nontrivial_not_tame_witness :
    ∃ (G : SimpleGraph (Fin 2)) (π : Fin 2 → Fin 2), ¬ HasTameFibres G π :=
  ⟨⊤, id, fun ⟨_, h⟩ ↦ let ⟨_, hy, hne, _⟩ := h 0; hne hy⟩

end Witnesses

end PaperLib.SimpleGraph

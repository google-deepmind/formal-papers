module

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import PaperLib.Combinatorics.SimpleGraph.DistanceBalanced
public import PaperLib.Combinatorics.SimpleGraph.MetricDimension

/-!
# Edge-Pair Distances, Edge Closeness Shells, and Szeged Invariants

This module develops edge-to-edge shortest-walk distances, edge closeness and equidistant sets
(building on `SimpleGraph.closerSet` and `SimpleGraph.closerVertexCard` from
`PaperLib.Combinatorics.SimpleGraph.DistanceBalanced`), distance-partition edge shells, Szeged and
edge-Szeged indices, and exact complete-bipartite closeness counts on canonical `Mathlib`
`SimpleGraph` carriers under standard Lean axioms.

## Main declarations

* `SimpleGraph.edgePairEDist`, `SimpleGraph.edgePairDist`, `SimpleGraph.edgePairEDist_mk`,
  `SimpleGraph.edgePairDist_mk`, `SimpleGraph.Connected.coe_edgePairDist_eq_edgePairEDist`,
  `SimpleGraph.Iso.edgePairEDist_map`, `SimpleGraph.Iso.edgePairDist_map`.
* `SimpleGraph.closerEdgeSet`, `SimpleGraph.closerEdgeCard`,
  `SimpleGraph.equidistEdgeSet`, `SimpleGraph.equidistEdgeCard`,
  `SimpleGraph.closerEdgeCard_add_add_equidistEdgeCard`,
  `SimpleGraph.one_le_equidistEdgeCard_of_adj`,
  `SimpleGraph.Iso.closerEdgeCard_eq`, `SimpleGraph.Iso.equidistEdgeCard_eq`.
* `SimpleGraph.edgeDistShell`, `SimpleGraph.edgeDistShellCard`,
  `SimpleGraph.edgeDistShell_zero_zero_eq_singleton`, `SimpleGraph.edgeEDist_diff_le_one_of_adj`,
  `SimpleGraph.closerEdgeSet_eq_biUnion_edgeDistShell`,
  `SimpleGraph.closerEdgeCard_eq_sum_edgeDistShell`,
  `SimpleGraph.equidistEdgeSet_eq_insert_biUnion_edgeDistShell`,
  `SimpleGraph.equidistEdgeCard_eq_one_add_sum_edgeDistShell`.
* `SimpleGraph.szegedIndex`, `SimpleGraph.edgeSzegedIndex`, `SimpleGraph.szegedIndex_eq_sum`,
  `SimpleGraph.edgeSzegedIndex_eq_sum`, `SimpleGraph.szegedIndex_eq_sum_edgeFinset`,
  `SimpleGraph.edgeSzegedIndex_eq_sum_edgeFinset`, `SimpleGraph.Iso.szegedIndex_eq`,
  `SimpleGraph.Iso.edgeSzegedIndex_eq`.
* `SimpleGraph.closerVertexCard_completeBipartiteGraph_inl_inr`,
  `SimpleGraph.closerVertexCard_completeBipartiteGraph_inr_inl`,
  `SimpleGraph.closerEdgeCard_completeBipartiteGraph_inl_inr`,
  `SimpleGraph.closerEdgeCard_completeBipartiteGraph_inr_inl`.

## References

* Zohreh Aliannejadi, Mehdi Alaeiyan, Alireza Gilani, *Generalized T-Edge Distance-Balanced
  Graphs*, arXiv:2312.14863 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Edge-pair distances and edge closeness sets -/

section ClosenessSets

variable {V W : Type*}

/-- Extended distance in `ℕ∞` between two unordered vertex pairs `e₁, e₂ : Sym2 V`, defined as
`min (G.edgeEDist u e₂) (G.edgeEDist v e₂)` for `e₁ = s(u, v)`. -/
noncomputable def edgePairEDist (G : SimpleGraph V) (e₁ e₂ : Sym2 V) : ℕ∞ :=
  e₁.lift ⟨fun u v ↦ min (G.edgeEDist u e₂) (G.edgeEDist v e₂), fun _ _ ↦ min_comm _ _⟩

/-- Definitional expansion of `SimpleGraph.edgePairEDist`. -/
theorem edgePairEDist_def (G : SimpleGraph V) (e₁ e₂ : Sym2 V) :
    G.edgePairEDist e₁ e₂ =
      e₁.lift ⟨fun u v ↦ min (G.edgeEDist u e₂) (G.edgeEDist v e₂),
        fun _ _ ↦ min_comm _ _⟩ := by rfl

/-- Four-endpoint minimum formula for `SimpleGraph.edgePairEDist` on `s(u₁, v₁)` and `s(u₂, v₂)`. -/
@[simp, grind =]
theorem edgePairEDist_mk (G : SimpleGraph V) (u₁ v₁ u₂ v₂ : V) :
    G.edgePairEDist s(u₁, v₁) s(u₂, v₂) =
      min (min (G.edist u₁ u₂) (G.edist u₁ v₂)) (min (G.edist v₁ u₂) (G.edist v₁ v₂)) := by
  simp [edgePairEDist, edgeEDist_mk]

/-- Natural-number distance between two unordered vertex pairs `e₁, e₂ : Sym2 V`, defined as
`min (G.edgeDist u e₂) (G.edgeDist v e₂)` for `e₁ = s(u, v)`. -/
noncomputable def edgePairDist (G : SimpleGraph V) (e₁ e₂ : Sym2 V) : ℕ :=
  e₁.lift ⟨fun u v ↦ min (G.edgeDist u e₂) (G.edgeDist v e₂), fun _ _ ↦ min_comm _ _⟩

/-- Definitional expansion of `SimpleGraph.edgePairDist`. -/
theorem edgePairDist_def (G : SimpleGraph V) (e₁ e₂ : Sym2 V) :
    G.edgePairDist e₁ e₂ =
      e₁.lift ⟨fun u v ↦ min (G.edgeDist u e₂) (G.edgeDist v e₂),
        fun _ _ ↦ min_comm _ _⟩ := by rfl

/-- Four-endpoint minimum formula for `SimpleGraph.edgePairDist` on `s(u₁, v₁)` and `s(u₂, v₂)`. -/
@[simp, grind =]
theorem edgePairDist_mk (G : SimpleGraph V) (u₁ v₁ u₂ v₂ : V) :
    G.edgePairDist s(u₁, v₁) s(u₂, v₂) =
      min (min (G.dist u₁ u₂) (G.dist u₁ v₂)) (min (G.dist v₁ u₂) (G.dist v₁ v₂)) := by
  simp [edgePairDist, edgeDist_mk]

private lemma coe_min_enat (a b : ℕ) : ((min a b : ℕ) : ℕ∞) = min (a : ℕ∞) (b : ℕ∞) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (Nat.cast_le.mpr h)]
  · rw [min_eq_right h, min_eq_right (Nat.cast_le.mpr h)]

/-- On a connected graph, `G.edgePairDist` casts into `ℕ∞` as `G.edgePairEDist`. -/
theorem Connected.coe_edgePairDist_eq_edgePairEDist {G : SimpleGraph V} (hconn : G.Connected)
    (e₁ e₂ : Sym2 V) : (G.edgePairDist e₁ e₂ : ℕ∞) = G.edgePairEDist e₁ e₂ := by
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ =>
    simp only [edgePairDist, edgePairEDist, Sym2.lift_mk, coe_min_enat,
      hconn.coe_edgeDist_eq_edgeEDist]

/-- Graph isomorphisms preserve `SimpleGraph.edgePairEDist`. -/
theorem Iso.edgePairEDist_map {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (e₁ e₂ : Sym2 V) : H.edgePairEDist (e₁.map f) (e₂.map f) = G.edgePairEDist e₁ e₂ := by
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ => simp [edgePairEDist, f.edgeEDist_map]

/-- Graph isomorphisms preserve `SimpleGraph.edgePairDist`. -/
theorem Iso.edgePairDist_map {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (e₁ e₂ : Sym2 V) : H.edgePairDist (e₁.map f) (e₂.map f) = G.edgePairDist e₁ e₂ := by
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ => simp [edgePairDist, f.edgeDist_map]

/-- The set of edges of `G` strictly closer to `a` than to `b` in extended vertex--edge
distance. -/
def closerEdgeSet (G : SimpleGraph V) (a b : V) : Set G.edgeSet :=
  {e | G.edgeEDist a e.val < G.edgeEDist b e.val}

/-- Definitional expansion of `SimpleGraph.closerEdgeSet`. -/
theorem closerEdgeSet_def (G : SimpleGraph V) (a b : V) :
    G.closerEdgeSet a b = {e | G.edgeEDist a e.val < G.edgeEDist b e.val} := by rfl

@[simp, grind =] theorem mem_closerEdgeSet (G : SimpleGraph V) (a b : V) (e : G.edgeSet) :
    e ∈ G.closerEdgeSet a b ↔ G.edgeEDist a e.val < G.edgeEDist b e.val := by rfl

/-- The cardinality of `G.closerEdgeSet a b` (taking `0` when infinite). -/
noncomputable def closerEdgeCard (G : SimpleGraph V) (a b : V) : ℕ :=
  (G.closerEdgeSet a b).ncard

/-- Definitional expansion of `SimpleGraph.closerEdgeCard`. -/
theorem closerEdgeCard_def (G : SimpleGraph V) (a b : V) :
    G.closerEdgeCard a b = (G.closerEdgeSet a b).ncard := by rfl

/-- The set of edges of `G` equidistant from `a` and `b` in extended vertex--edge distance. -/
def equidistEdgeSet (G : SimpleGraph V) (a b : V) : Set G.edgeSet :=
  {e | G.edgeEDist a e.val = G.edgeEDist b e.val}

/-- Definitional expansion of `SimpleGraph.equidistEdgeSet`. -/
theorem equidistEdgeSet_def (G : SimpleGraph V) (a b : V) :
    G.equidistEdgeSet a b = {e | G.edgeEDist a e.val = G.edgeEDist b e.val} := by rfl

@[simp, grind =] theorem mem_equidistEdgeSet (G : SimpleGraph V) (a b : V) (e : G.edgeSet) :
    e ∈ G.equidistEdgeSet a b ↔ G.edgeEDist a e.val = G.edgeEDist b e.val := by rfl

/-- The cardinality of `G.equidistEdgeSet a b` (taking `0` when infinite). -/
noncomputable def equidistEdgeCard (G : SimpleGraph V) (a b : V) : ℕ :=
  (G.equidistEdgeSet a b).ncard

/-- Definitional expansion of `SimpleGraph.equidistEdgeCard`. -/
theorem equidistEdgeCard_def (G : SimpleGraph V) (a b : V) :
    G.equidistEdgeCard a b = (G.equidistEdgeSet a b).ncard := by rfl

@[simp] theorem closerEdgeSet_self (G : SimpleGraph V) (a : V) :
    G.closerEdgeSet a a = ∅ := by ext e; simp

@[simp] theorem closerEdgeCard_self (G : SimpleGraph V) (a : V) :
    G.closerEdgeCard a a = 0 := by simp [closerEdgeCard]

@[simp] theorem equidistEdgeSet_self (G : SimpleGraph V) (a : V) :
    G.equidistEdgeSet a a = Set.univ := by ext e; simp

/-- `equidistEdgeSet` is symmetric in its two vertices. -/
theorem equidistEdgeSet_comm (G : SimpleGraph V) (a b : V) :
    G.equidistEdgeSet a b = G.equidistEdgeSet b a := by ext e; simp [eq_comm]

/-- `equidistEdgeCard` is symmetric in its two vertices. -/
theorem equidistEdgeCard_comm (G : SimpleGraph V) (a b : V) :
    G.equidistEdgeCard a b = G.equidistEdgeCard b a := by
  simp [equidistEdgeCard, equidistEdgeSet_comm]

/-- On a connected graph, membership in `closerEdgeSet` reduces to natural-number `G.edgeDist`. -/
theorem Connected.mem_closerEdgeSet_iff_dist {G : SimpleGraph V} (hconn : G.Connected)
    (a b : V) (e : G.edgeSet) :
    e ∈ G.closerEdgeSet a b ↔ G.edgeDist a e.val < G.edgeDist b e.val := by
  rw [mem_closerEdgeSet, ← hconn.coe_edgeDist_eq_edgeEDist a e.val,
    ← hconn.coe_edgeDist_eq_edgeEDist b e.val, Nat.cast_lt]

/-- On a connected graph, membership in `equidistEdgeSet` reduces to `G.edgeDist`. -/
theorem Connected.mem_equidistEdgeSet_iff_dist {G : SimpleGraph V} (hconn : G.Connected)
    (a b : V) (e : G.edgeSet) :
    e ∈ G.equidistEdgeSet a b ↔ G.edgeDist a e.val = G.edgeDist b e.val := by
  rw [mem_equidistEdgeSet, ← hconn.coe_edgeDist_eq_edgeEDist a e.val,
    ← hconn.coe_edgeDist_eq_edgeEDist b e.val, Nat.cast_inj]

/-- `G.closerEdgeSet a b` and `G.closerEdgeSet b a` are disjoint. -/
theorem closerEdgeSet_disjoint (G : SimpleGraph V) (a b : V) :
    Disjoint (G.closerEdgeSet a b) (G.closerEdgeSet b a) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ lt_asymm (by simpa using h₁) (by simpa using h₂)

/-- An edge `s(a, b)` itself is equidistant from `a` and `b`. -/
theorem mem_equidistEdgeSet_self {G : SimpleGraph V} {a b : V} (h : G.Adj a b) :
    ⟨s(a, b), h⟩ ∈ G.equidistEdgeSet a b := by simp [edgeEDist_mk]

/-- On every finite graph, `closerEdgeSet a b`, `closerEdgeSet b a`, and `equidistEdgeSet a b`
partition `G.edgeSet`. -/
theorem closerEdgeCard_add_add_equidistEdgeCard [Finite V] (G : SimpleGraph V) (a b : V) :
    G.closerEdgeCard a b + G.closerEdgeCard b a + G.equidistEdgeCard a b = Nat.card G.edgeSet := by
  have hdisj₂ : Disjoint (G.closerEdgeSet a b ∪ G.closerEdgeSet b a) (G.equidistEdgeSet a b) :=
    Set.disjoint_left.mpr fun e he₁ he₂ ↦ by
      rw [mem_equidistEdgeSet] at he₂
      rcases he₁ with hlt | hlt
      · exact ne_of_lt (by simpa using hlt) he₂
      · exact ne_of_gt (by simpa using hlt) he₂
  have huniv : G.closerEdgeSet a b ∪ G.closerEdgeSet b a ∪ G.equidistEdgeSet a b = Set.univ := by
    ext e; simp only [Set.mem_union, mem_closerEdgeSet, mem_equidistEdgeSet, Set.mem_univ, iff_true]
    rcases lt_trichotomy (G.edgeEDist a e.val) (G.edgeEDist b e.val) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · exact Or.inr heq
    · exact Or.inl (Or.inr hgt)
  rw [closerEdgeCard, closerEdgeCard, equidistEdgeCard,
    ← Set.ncard_union_eq (G.closerEdgeSet_disjoint a b) (Set.toFinite _) (Set.toFinite _),
    ← Set.ncard_union_eq hdisj₂ (Set.toFinite _) (Set.toFinite _), huniv, Set.ncard_univ]

/-- Any adjacent pair `a`, `b` in a finite graph has at least one equidistant edge. -/
theorem one_le_equidistEdgeCard_of_adj [Finite V] {G : SimpleGraph V} {a b : V}
    (hadj : G.Adj a b) : 1 ≤ G.equidistEdgeCard a b :=
  (Set.ncard_pos (Set.toFinite _)).mpr ⟨⟨s(a, b), hadj⟩, mem_equidistEdgeSet_self hadj⟩

private lemma iso_mapEdgeSet_ncard_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (P : G.edgeSet → Prop) (Q : H.edgeSet → Prop)
    (hPQ : ∀ e : G.edgeSet, P e ↔ Q (f.mapEdgeSet e)) :
    {e' : H.edgeSet | Q e'}.ncard = {e : G.edgeSet | P e}.ncard := by
  have himg : f.mapEdgeSet '' {e : G.edgeSet | P e} = {e' : H.edgeSet | Q e'} := by
    ext e'
    refine ⟨?_, fun he' ↦ ⟨f.mapEdgeSet.symm e', ?_, f.mapEdgeSet.apply_symm_apply e'⟩⟩
    · rintro ⟨e, he, rfl⟩; exact (hPQ e).mp he
    · exact (hPQ _).mpr ((f.mapEdgeSet.apply_symm_apply e').symm ▸ he')
  rw [← himg, Set.ncard_image_of_injective _ f.mapEdgeSet.injective]

/-- Graph isomorphisms preserve `closerEdgeCard`. -/
@[simp] theorem Iso.closerEdgeCard_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (a b : V) : H.closerEdgeCard (f a) (f b) = G.closerEdgeCard a b :=
  iso_mapEdgeSet_ncard_eq f _ _ fun e ↦ by simp [Iso.mapEdgeSet, f.edgeEDist_map]

/-- Graph isomorphisms preserve `equidistEdgeCard`. -/
@[simp] theorem Iso.equidistEdgeCard_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (a b : V) : H.equidistEdgeCard (f a) (f b) = G.equidistEdgeCard a b :=
  iso_mapEdgeSet_ncard_eq f _ _ fun e ↦ by simp [Iso.mapEdgeSet, f.edgeEDist_map]

end ClosenessSets

/-! ### 2. Distance-partition edge shells -/

section EdgeDistShell

variable {V W : Type*}

/-- The distance-partition shell `edgeDistShell G a b i j` consists of all edges of `G` at
extended distance `i` from `a` and `j` from `b`. -/
def edgeDistShell (G : SimpleGraph V) (a b : V) (i j : ℕ) : Set G.edgeSet :=
  {e | G.edgeEDist a e.val = i ∧ G.edgeEDist b e.val = j}

/-- Definitional expansion of `SimpleGraph.edgeDistShell`. -/
theorem edgeDistShell_def (G : SimpleGraph V) (a b : V) (i j : ℕ) :
    G.edgeDistShell a b i j = {e | G.edgeEDist a e.val = i ∧ G.edgeEDist b e.val = j} := by rfl

@[simp, grind =] theorem mem_edgeDistShell (G : SimpleGraph V) (a b : V) (i j : ℕ)
    (e : G.edgeSet) :
    e ∈ G.edgeDistShell a b i j ↔ G.edgeEDist a e.val = i ∧ G.edgeEDist b e.val = j := by rfl

/-- The cardinality of `G.edgeDistShell a b i j` (taking `0` when infinite). -/
noncomputable def edgeDistShellCard (G : SimpleGraph V) (a b : V) (i j : ℕ) : ℕ :=
  (G.edgeDistShell a b i j).ncard

/-- Definitional expansion of `SimpleGraph.edgeDistShellCard`. -/
theorem edgeDistShellCard_def (G : SimpleGraph V) (a b : V) (i j : ℕ) :
    G.edgeDistShellCard a b i j = (G.edgeDistShell a b i j).ncard := by rfl

/-- Swapping endpoints `a` and `b` swaps the shell indices `i` and `j`. -/
theorem edgeDistShell_swap (G : SimpleGraph V) (a b : V) (i j : ℕ) :
    G.edgeDistShell b a j i = G.edgeDistShell a b i j := by ext e; simp [and_comm]

/-- Swapping endpoints `a` and `b` swaps the shell cardinalities `i` and `j`. -/
theorem edgeDistShellCard_swap (G : SimpleGraph V) (a b : V) (i j : ℕ) :
    G.edgeDistShellCard b a j i = G.edgeDistShellCard a b i j := by
  simp [edgeDistShellCard, edgeDistShell_swap]

/-- Graph isomorphisms preserve `edgeDistShellCard`. -/
@[simp] theorem Iso.edgeDistShellCard_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (a b : V) (i j : ℕ) : H.edgeDistShellCard (f a) (f b) i j = G.edgeDistShellCard a b i j :=
  iso_mapEdgeSet_ncard_eq f _ _ fun e ↦ by simp [Iso.mapEdgeSet, f.edgeEDist_map]

/-- For an adjacent pair `a ~ b`, the `(0, 0)`-shell consists solely of the edge `s(a, b)`. -/
theorem edgeDistShell_zero_zero_eq_singleton {G : SimpleGraph V} {a b : V} (h : G.Adj a b) :
    G.edgeDistShell a b 0 0 = {⟨s(a, b), h⟩} := by
  ext e
  simp only [mem_edgeDistShell, Nat.cast_zero, edgeEDist_eq_zero_iff, Set.mem_singleton_iff,
    Subtype.ext_iff]
  refine ⟨?_, fun he ↦ by rw [he]; simp⟩
  rintro ⟨ha, hb⟩; rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    rcases Sym2.mem_iff.mp ha with rfl | rfl <;> rcases Sym2.mem_iff.mp hb with rfl | rfl
    · exact (h.ne rfl).elim
    · rfl
    · exact Sym2.eq_swap
    · exact (h.ne rfl).elim

/-- Adjacent vertices differ in extended vertex--edge distance to any pair `e` by at most `1`. -/
theorem edgeEDist_diff_le_one_of_adj {G : SimpleGraph V} {a b : V} (hadj : G.Adj a b)
    (e : Sym2 V) : G.edgeEDist a e ≤ G.edgeEDist b e + 1 := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [edgeEDist_mk, edgeEDist_mk]
    have h1 : G.edist a u ≤ G.edist b u + 1 :=
      G.edist_triangle.trans (by rw [edist_eq_one_iff_adj.mpr hadj, add_comm])
    have h2 : G.edist a v ≤ G.edist b v + 1 :=
      G.edist_triangle.trans (by rw [edist_eq_one_iff_adj.mpr hadj, add_comm])
    rcases le_total (G.edist b u) (G.edist b v) with hle | hle
    · rw [min_eq_left hle]; exact (min_le_left _ _).trans h1
    · rw [min_eq_right hle]; exact (min_le_right _ _).trans h2

private lemma edgeDist_le_diam_of_connected [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (v : V) (e : Sym2 V) : G.edgeDist v e ≤ G.diam := by
  have : Nonempty V := hconn.nonempty
  have hediam : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  induction e using Sym2.ind with
  | _ u w => rw [edgeDist_mk]; exact (min_le_left _ _).trans (dist_le_diam hediam)

private lemma ncard_biUnion_finset {α ι : Type*} [Finite α] (s : Finset ι)
    (t : ι → Set α) (hdisj : (s : Set ι).PairwiseDisjoint t) :
    (⋃ i ∈ s, t i).ncard = ∑ i ∈ s, (t i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.coe_insert] at hdisj
    have hda : Disjoint (t a) (⋃ i ∈ s, t i) := Set.disjoint_iUnion₂_right.mpr fun i hi ↦
      hdisj (Set.mem_insert a _) (Set.mem_insert_of_mem a hi) (fun h ↦ ha (h ▸ hi))
    rw [Finset.set_biUnion_insert, Set.ncard_union_eq hda (Set.toFinite _) (Set.toFinite _),
      Finset.sum_insert ha, ih (hdisj.subset (Set.subset_insert a _))]

/-- On a finite connected graph, `G.closerEdgeSet a b` for `G.Adj a b` decomposes as the union
of shells `G.edgeDistShell a b (i - 1) i` over `1 ≤ i ≤ G.diam`. -/
theorem closerEdgeSet_eq_biUnion_edgeDistShell [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {a b : V} (hadj : G.Adj a b) :
    G.closerEdgeSet a b = ⋃ i ∈ Set.Icc 1 G.diam, G.edgeDistShell a b (i - 1) i := by
  ext e
  simp only [mem_closerEdgeSet, Set.mem_iUnion, Set.mem_Icc, mem_edgeDistShell, exists_prop]
  constructor
  · intro hlt
    rw [← hconn.coe_edgeDist_eq_edgeEDist a e.val, ← hconn.coe_edgeDist_eq_edgeEDist b e.val,
      Nat.cast_lt] at hlt
    have hdiff := edgeEDist_diff_le_one_of_adj hadj.symm e.val
    rw [← hconn.coe_edgeDist_eq_edgeEDist b e.val, ← hconn.coe_edgeDist_eq_edgeEDist a e.val,
      ← Nat.cast_one, ← Nat.cast_add, Nat.cast_le] at hdiff
    refine ⟨G.edgeDist b e.val, ⟨by omega, edgeDist_le_diam_of_connected hconn b e.val⟩, ?_, ?_⟩
    · rw [← hconn.coe_edgeDist_eq_edgeEDist a e.val, Nat.cast_inj]; omega
    · exact (hconn.coe_edgeDist_eq_edgeEDist b e.val).symm
  · rintro ⟨i, ⟨hi1, _⟩, ha, hb⟩; rw [ha, hb, Nat.cast_lt]; omega

/-- On a finite connected graph, `G.closerEdgeCard a b` for `G.Adj a b` is the sum of
`G.edgeDistShellCard a b (i - 1) i` over `1 ≤ i ≤ G.diam`. -/
theorem closerEdgeCard_eq_sum_edgeDistShell [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {a b : V} (hadj : G.Adj a b) :
    G.closerEdgeCard a b = ∑ i ∈ Finset.Icc 1 G.diam, G.edgeDistShellCard a b (i - 1) i := by
  rw [closerEdgeCard, closerEdgeSet_eq_biUnion_edgeDistShell hconn hadj, ← Finset.coe_Icc]
  refine ncard_biUnion_finset (Finset.Icc 1 G.diam) (fun i ↦ G.edgeDistShell a b (i - 1) i) ?_
  intro i _ j _ hij
  refine Set.disjoint_left.mpr fun e hi hj ↦ hij ?_
  rw [mem_edgeDistShell] at hi hj; exact Nat.cast_injective (hi.2.symm.trans hj.2)

/-- On a finite connected graph, `G.equidistEdgeSet a b` for `G.Adj a b` decomposes as
`s(a, b)` together with the diagonal shells `G.edgeDistShell a b i i` over `1 ≤ i ≤ G.diam`. -/
theorem equidistEdgeSet_eq_insert_biUnion_edgeDistShell [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {a b : V} (hadj : G.Adj a b) :
    G.equidistEdgeSet a b =
      insert ⟨s(a, b), hadj⟩ (⋃ i ∈ Set.Icc 1 G.diam, G.edgeDistShell a b i i) := by
  ext e
  simp only [mem_equidistEdgeSet, Set.mem_insert_iff, Set.mem_iUnion, Set.mem_Icc,
    mem_edgeDistShell, exists_prop]
  constructor
  · intro heq
    have hka : G.edgeEDist a e.val = G.edgeDist a e.val :=
        (hconn.coe_edgeDist_eq_edgeEDist a e.val).symm
    have hkb : G.edgeEDist b e.val = G.edgeDist a e.val := heq.symm.trans hka
    rcases Nat.eq_zero_or_pos (G.edgeDist a e.val) with h0 | hpos
    · have h00 : e ∈ G.edgeDistShell a b 0 0 := by
        rw [mem_edgeDistShell, hka, hkb, h0, Nat.cast_zero]; exact ⟨rfl, rfl⟩
      rw [edgeDistShell_zero_zero_eq_singleton hadj, Set.mem_singleton_iff] at h00
      exact Or.inl h00
    · exact Or.inr
        ⟨G.edgeDist a e.val, ⟨hpos, edgeDist_le_diam_of_connected hconn a e.val⟩, hka, hkb⟩
  · rintro (rfl | ⟨i, _, ha, hb⟩)
    · exact mem_equidistEdgeSet_self hadj
    · exact ha.trans hb.symm

/-- On a finite connected graph, `G.equidistEdgeCard a b` for `G.Adj a b` equals `1` plus the sum
of diagonal shell cardinalities `G.edgeDistShellCard a b i i` over `1 ≤ i ≤ G.diam`. -/
theorem equidistEdgeCard_eq_one_add_sum_edgeDistShell [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {a b : V} (hadj : G.Adj a b) :
    G.equidistEdgeCard a b = 1 + ∑ i ∈ Finset.Icc 1 G.diam, G.edgeDistShellCard a b i i := by
  have hnot : ⟨s(a, b), hadj⟩ ∉ ⋃ i ∈ Set.Icc 1 G.diam, G.edgeDistShell a b i i := by
    simp only [Set.mem_iUnion, Set.mem_Icc, mem_edgeDistShell, exists_prop, not_exists, not_and]
    intro i hi ha _
    have h0 : G.edgeEDist a s(a, b) = 0 := by simp [edgeEDist_mk]
    rw [h0, eq_comm, Nat.cast_eq_zero] at ha; omega
  rw [equidistEdgeCard, equidistEdgeSet_eq_insert_biUnion_edgeDistShell hconn hadj,
    Set.ncard_insert_of_notMem hnot (Set.toFinite _), add_comm _ 1, ← Finset.coe_Icc]
  congr 1
  refine ncard_biUnion_finset (Finset.Icc 1 G.diam) (fun i ↦ G.edgeDistShell a b i i) ?_
  intro i _ j _ hij
  refine Set.disjoint_left.mpr fun e hi hj ↦ hij ?_
  rw [mem_edgeDistShell] at hi hj; exact Nat.cast_injective (hi.1.symm.trans hj.1)

end EdgeDistShell

/-! ### 3. Szeged and edge-Szeged indices -/

section SzegedIndices

variable {V W : Type*}

/-- The *Szeged index* `G.szegedIndex` of a simple graph `G`. -/
noncomputable def szegedIndex (G : SimpleGraph V) : ℕ :=
  ∑ᶠ e : G.edgeSet,
    e.val.lift ⟨fun a b ↦ G.closerVertexCard a b * G.closerVertexCard b a, fun _ _ ↦ mul_comm _ _⟩

/-- Definitional expansion of `SimpleGraph.szegedIndex`. -/
theorem szegedIndex_def (G : SimpleGraph V) : G.szegedIndex = ∑ᶠ e : G.edgeSet,
    e.val.lift ⟨fun a b ↦ G.closerVertexCard a b * G.closerVertexCard b a,
      fun _ _ ↦ mul_comm _ _⟩ := by rfl

/-- The *edge-Szeged index* `G.edgeSzegedIndex` of a simple graph `G`. -/
noncomputable def edgeSzegedIndex (G : SimpleGraph V) : ℕ :=
  ∑ᶠ e : G.edgeSet,
    e.val.lift ⟨fun a b ↦ G.closerEdgeCard a b * G.closerEdgeCard b a, fun _ _ ↦ mul_comm _ _⟩

/-- Definitional expansion of `SimpleGraph.edgeSzegedIndex`. -/
theorem edgeSzegedIndex_def (G : SimpleGraph V) : G.edgeSzegedIndex = ∑ᶠ e : G.edgeSet,
    e.val.lift ⟨fun a b ↦ G.closerEdgeCard a b * G.closerEdgeCard b a,
      fun _ _ ↦ mul_comm _ _⟩ := by rfl

/-- When `G.edgeSet` is a `Fintype`, `G.szegedIndex` equals the finite sum over `G.edgeSet`. -/
theorem szegedIndex_eq_sum (G : SimpleGraph V) [Fintype G.edgeSet] : G.szegedIndex =
    ∑ e : G.edgeSet, e.val.lift ⟨fun a b ↦ G.closerVertexCard a b * G.closerVertexCard b a,
      fun _ _ ↦ mul_comm _ _⟩ := finsum_eq_sum_of_fintype _

/-- When `G.edgeSet` is a `Fintype`, `G.edgeSzegedIndex` equals the sum over `G.edgeSet`. -/
theorem edgeSzegedIndex_eq_sum (G : SimpleGraph V) [Fintype G.edgeSet] : G.edgeSzegedIndex =
    ∑ e : G.edgeSet, e.val.lift ⟨fun a b ↦ G.closerEdgeCard a b * G.closerEdgeCard b a,
      fun _ _ ↦ mul_comm _ _⟩ := finsum_eq_sum_of_fintype _

/-- When `G.edgeSet` is a `Fintype`, `G.szegedIndex` equals the sum over `G.edgeFinset`. -/
theorem szegedIndex_eq_sum_edgeFinset (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.szegedIndex = ∑ e ∈ G.edgeFinset,
      e.lift ⟨fun a b ↦ G.closerVertexCard a b * G.closerVertexCard b a,
        fun _ _ ↦ mul_comm _ _⟩ := by
  classical rw [szegedIndex_eq_sum, ← Finset.sum_subtype G.edgeFinset (fun _ ↦ mem_edgeFinset)]

/-- When `G.edgeSet` is a `Fintype`, `G.edgeSzegedIndex` equals the sum over `G.edgeFinset`. -/
theorem edgeSzegedIndex_eq_sum_edgeFinset (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.edgeSzegedIndex = ∑ e ∈ G.edgeFinset,
      e.lift ⟨fun a b ↦ G.closerEdgeCard a b * G.closerEdgeCard b a,
        fun _ _ ↦ mul_comm _ _⟩ := by
  classical rw [edgeSzegedIndex_eq_sum, ← Finset.sum_subtype G.edgeFinset (fun _ ↦ mem_edgeFinset)]

/-- Graph isomorphisms preserve `szegedIndex`. -/
theorem Iso.szegedIndex_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    H.szegedIndex = G.szegedIndex := by
  rw [szegedIndex, szegedIndex, ← finsum_comp_equiv f.mapEdgeSet]
  refine finsum_congr fun e ↦ ?_; rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ a b => change (s(a, b).map f).lift _ = _; simp [f.closerVertexCard_eq]

/-- Graph isomorphisms preserve `edgeSzegedIndex`. -/
theorem Iso.edgeSzegedIndex_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    H.edgeSzegedIndex = G.edgeSzegedIndex := by
  rw [edgeSzegedIndex, edgeSzegedIndex, ← finsum_comp_equiv f.mapEdgeSet]
  refine finsum_congr fun e ↦ ?_; rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ a b => change (s(a, b).map f).lift _ = _; simp [f.closerEdgeCard_eq]

end SzegedIndices

/-! ### 4. Complete bipartite closeness counts -/

section CompleteBipartite

variable {α β : Type*}

private lemma edist_completeBipartiteGraph_inl_inr (a : α) (b : β) :
    (completeBipartiteGraph α β).edist (.inl a) (.inr b) = 1 :=
  edist_eq_one_iff_adj.mpr (by simp)

private lemma edist_completeBipartiteGraph_inr_inl (b : β) (a : α) :
    (completeBipartiteGraph α β).edist (.inr b) (.inl a) = 1 :=
  edist_eq_one_iff_adj.mpr (by simp)

private lemma edist_completeBipartiteGraph_inl_inl_of_ne [Nonempty β] {a₁ a₂ : α}
    (h : a₁ ≠ a₂) : (completeBipartiteGraph α β).edist (.inl a₁) (.inl a₂) = 2 := by
  obtain ⟨b⟩ := ‹Nonempty β›
  exact edist_eq_two_iff.mpr
    ⟨Sum.inl_injective.ne h, by simp, ⟨.inr b, by simp [mem_commonNeighbors]⟩⟩

private lemma edist_completeBipartiteGraph_inr_inr_of_ne [Nonempty α] {b₁ b₂ : β}
    (h : b₁ ≠ b₂) : (completeBipartiteGraph α β).edist (.inr b₁) (.inr b₂) = 2 := by
  obtain ⟨a⟩ := ‹Nonempty α›
  exact edist_eq_two_iff.mpr
    ⟨Sum.inr_injective.ne h, by simp, ⟨.inl a, by simp [mem_commonNeighbors]⟩⟩

/-- In `completeBipartiteGraph α β`, the number of vertices closer to `.inl i` than to `.inr j`
is `Nat.card β`. -/
theorem closerVertexCard_completeBipartiteGraph_inl_inr [Finite α] [Finite β] (i : α) (j : β) :
    (completeBipartiteGraph α β).closerVertexCard (.inl i) (.inr j) = Nat.card β := by
  classical
  have : Nonempty α := ⟨i⟩
  have : Nonempty β := ⟨j⟩
  have hset : (completeBipartiteGraph α β).closerSet (.inl i) (.inr j) =
      ({.inl i} : Set (α ⊕ β)) ∪ Sum.inr '' ({j}ᶜ : Set β) := by
    ext (i' | j')
    · simp only [mem_closerSet, Set.mem_union, Set.mem_singleton_iff, Sum.inl.injEq,
        Set.mem_image, Set.mem_compl_iff, reduceCtorEq, and_false, exists_false, or_false]
      rcases eq_or_ne i' i with rfl | hi
      · simp [edist_completeBipartiteGraph_inl_inr]
      · rw [edist_completeBipartiteGraph_inl_inl_of_ne hi, edist_completeBipartiteGraph_inl_inr]
        simp [hi]
    · simp only [mem_closerSet, Set.mem_union, Set.mem_singleton_iff, reduceCtorEq,
        Set.mem_image, Set.mem_compl_iff, Sum.inr.injEq, exists_eq_right, false_or]
      rcases eq_or_ne j' j with rfl | hj
      · simp [edist_completeBipartiteGraph_inr_inl]
      · rw [edist_completeBipartiteGraph_inr_inl, edist_completeBipartiteGraph_inr_inr_of_ne hj]
        simp [hj]
  have hdisj : Disjoint ({.inl i} : Set (α ⊕ β)) (Sum.inr '' ({j}ᶜ : Set β)) :=
    Set.disjoint_left.mpr fun _ h1 ⟨_, _, h2⟩ ↦ by subst h1; exact Sum.inr_ne_inl h2
  have hpos : 1 ≤ Nat.card β := Nat.card_pos
  rw [closerVertexCard_eq_ncard_closerSet, hset,
    Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), Set.ncard_singleton,
    Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_compl, Set.ncard_singleton]
  omega

/-- In `completeBipartiteGraph α β`, the number of vertices closer to `.inr j` than to `.inl i`
is `Nat.card α`. -/
theorem closerVertexCard_completeBipartiteGraph_inr_inl [Finite α] [Finite β] (i : α) (j : β) :
    (completeBipartiteGraph α β).closerVertexCard (.inr j) (.inl i) = Nat.card α := by
  let φ : completeBipartiteGraph β α ≃g completeBipartiteGraph α β :=
    ⟨Equiv.sumComm β α, by rintro (b | a) (b' | a') <;> simp⟩
  simpa [φ] using (φ.closerVertexCard_eq (.inl j) (.inr i)).trans
    (closerVertexCard_completeBipartiteGraph_inl_inr j i)

private def completeBipartiteEdgeMap (α β : Type*) :
    α × β → (completeBipartiteGraph α β).edgeSet :=
  fun p ↦ ⟨s(.inl p.1, .inr p.2), by simp⟩

private lemma completeBipartiteEdgeMap_bijective (α β : Type*) :
    Function.Bijective (completeBipartiteEdgeMap α β) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have hval := congrArg Subtype.val h
    simp only [completeBipartiteEdgeMap, Sym2.eq_iff] at hval
    rcases hval with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
    · exact absurd h1 Sum.inl_ne_inr
  · rintro ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ x y =>
      rw [mem_edgeSet] at hs
      rcases x with a | b <;> rcases y with a' | b'
      · simp at hs
      · exact ⟨(a, b'), rfl⟩
      · exact ⟨(a', b), Subtype.ext Sym2.eq_swap⟩
      · simp at hs

/-- In `completeBipartiteGraph α β`, the number of edges closer to `.inl i` than to `.inr j`
is `Nat.card β - 1`. -/
theorem closerEdgeCard_completeBipartiteGraph_inl_inr [Finite β] (i : α) (j : β) :
    (completeBipartiteGraph α β).closerEdgeCard (.inl i) (.inr j) = Nat.card β - 1 := by
  classical
  have : Nonempty α := ⟨i⟩
  have : Nonempty β := ⟨j⟩
  have hmem : ∀ i' : α, ∀ j' : β, completeBipartiteEdgeMap α β (i', j') ∈
      (completeBipartiteGraph α β).closerEdgeSet (.inl i) (.inr j) ↔ i' = i ∧ j' ≠ j := by
    intro i' j'
    simp only [mem_closerEdgeSet, completeBipartiteEdgeMap, edgeEDist_mk,
      edist_completeBipartiteGraph_inl_inr, edist_completeBipartiteGraph_inr_inl]
    rcases eq_or_ne i i' with rfl | hi <;> rcases eq_or_ne j j' with rfl | hj
    · simp
    · simp [edist_completeBipartiteGraph_inr_inr_of_ne hj, hj.symm]
    · simp [edist_completeBipartiteGraph_inl_inl_of_ne hi, hi.symm]
    · simp [edist_completeBipartiteGraph_inl_inl_of_ne hi,
        edist_completeBipartiteGraph_inr_inr_of_ne hj, hi.symm]
  have hbij : (completeBipartiteGraph α β).closerEdgeSet (.inl i) (.inr j) =
      completeBipartiteEdgeMap α β '' ((fun j' : β ↦ (i, j')) '' ({j}ᶜ : Set β)) := by
    ext e; obtain ⟨⟨i', j'⟩, rfl⟩ := (completeBipartiteEdgeMap_bijective α β).2 e
    rw [hmem]; constructor
    · rintro ⟨rfl, hj'⟩; exact ⟨(i', j'), ⟨j', hj', rfl⟩, rfl⟩
    · rintro ⟨_, ⟨j₀, hj₀, rfl⟩, hval⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp ((completeBipartiteEdgeMap_bijective α β).1 hval)
      exact ⟨rfl, hj₀⟩
  rw [closerEdgeCard, hbij,
    Set.ncard_image_of_injective _ (completeBipartiteEdgeMap_bijective α β).1,
    Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2),
    Set.ncard_compl, Set.ncard_singleton]

/-- In `completeBipartiteGraph α β`, the number of edges closer to `.inr j` than to `.inl i`
is `Nat.card α - 1`. -/
theorem closerEdgeCard_completeBipartiteGraph_inr_inl [Finite α] (i : α) (j : β) :
    (completeBipartiteGraph α β).closerEdgeCard (.inr j) (.inl i) = Nat.card α - 1 := by
  let φ : completeBipartiteGraph β α ≃g completeBipartiteGraph α β :=
    ⟨Equiv.sumComm β α, by rintro (b | a) (b' | a') <;> simp⟩
  simpa [φ] using (φ.closerEdgeCard_eq (.inl j) (.inr i)).trans
    (closerEdgeCard_completeBipartiteGraph_inl_inr j i)

end CompleteBipartite

end SimpleGraph

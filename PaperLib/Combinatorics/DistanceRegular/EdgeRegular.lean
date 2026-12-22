module

public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular

/-!
# Edge-Regular Graphs, Regular Cliques, and Clique Spreads

Finite edge-regular graphs, `SimpleGraph.IsSRGWith` bridges, $e$-regular cliques, clique spreads,
regular-clique double counting, and nontrivial separation witnesses on `SimpleGraph V`.

## Main declarations

- `SimpleGraph.card_neighborFinset_inter_eq_card_commonNeighbors`: common-neighbor finset bridge.
- `SimpleGraph.IsEdgeRegularWith`, `SimpleGraph.IsEdgeRegular`, `SimpleGraph.IsStronglyRegular`:
  edge-regularity, strong regularity, `IsSRGWith` bridges, non-completeness, and `Iso` laws.
- `SimpleGraph.IsERegularClique`, `SimpleGraph.IsRegularCliqueWith`,
  `SimpleGraph.IsRegularClique`, `SimpleGraph.IsCliqueSpread`,
  `SimpleGraph.IsRegularCliqueSpreadWith`: $e$-regular cliques, clique spreads, and `Iso` laws.
- `SimpleGraph.IsRegularCliqueWith` double-counting and $e = 1$ identities
  (`card_edgesBetween_compl_eq`, `sub_two_le_edge_common`, `sub_one_mul_edge_common_eq`,
  `verts_eq_of_eq_one`, `edge_common_eq_of_eq_one_of_ne_top`).
- Concrete nontrivial witnesses on `Fin 3`, `Fin 4`, and `Fin 6`.
-/

@[expose] public section

namespace SimpleGraph

/- ### Common-neighbor bridge -/

/-- The cardinality of `G.neighborFinset x ∩ G.neighborFinset y` equals
`Fintype.card (G.commonNeighbors x y)`. -/
theorem card_neighborFinset_inter_eq_card_commonNeighbors
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    (G.neighborFinset x ∩ G.neighborFinset y).card = Fintype.card (G.commonNeighbors x y) := by
  rw [← Set.toFinset_card]; congr 1; ext z; simp [mem_commonNeighbors]

/- ### Edge-regular and strongly regular graphs -/

section EdgeRegularDefs

variable {V : Type*} [Fintype V]

/-- A finite simple graph `G` is edge-regular with parameters `(v, k, l)` if `Fintype.card V = v`,
`0 < v`, `G` is `k`-regular, and every pair of adjacent vertices has `l` common neighbors. -/
def IsEdgeRegularWith (G : SimpleGraph V) [DecidableRel G.Adj] (v k l : ℕ) : Prop :=
  Fintype.card V = v ∧ 0 < v ∧ G.IsRegularOfDegree k ∧
    ∀ x y, G.Adj x y → Fintype.card (G.commonNeighbors x y) = l

/-- Definitional unfolding of `SimpleGraph.IsEdgeRegularWith`. -/
theorem isEdgeRegularWith_def (G : SimpleGraph V) [DecidableRel G.Adj] (v k l : ℕ) :
    G.IsEdgeRegularWith v k l = (Fintype.card V = v ∧ 0 < v ∧ G.IsRegularOfDegree k ∧
      ∀ x y, G.Adj x y → Fintype.card (G.commonNeighbors x y) = l) := rfl

@[simp, grind =]
theorem isEdgeRegularWith_iff {G : SimpleGraph V} [DecidableRel G.Adj] {v k l : ℕ} :
    G.IsEdgeRegularWith v k l ↔ Fintype.card V = v ∧ 0 < v ∧ G.IsRegularOfDegree k ∧
      ∀ x y, G.Adj x y → Fintype.card (G.commonNeighbors x y) = l := Iff.rfl

/-- A finite simple graph `G` is edge-regular if it is edge-regular for some `(v, k, l)`. -/
def IsEdgeRegular (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ v k l, G.IsEdgeRegularWith v k l

/-- Definitional unfolding of `SimpleGraph.IsEdgeRegular`. -/
theorem isEdgeRegular_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsEdgeRegular = (∃ v k l, G.IsEdgeRegularWith v k l) := rfl

@[simp, grind =]
theorem isEdgeRegular_iff {G : SimpleGraph V} [DecidableRel G.Adj] :
    G.IsEdgeRegular ↔ ∃ v k l, G.IsEdgeRegularWith v k l := Iff.rfl

/-- A finite simple graph `G` is strongly regular if `G.IsSRGWith v k l μ` holds for some
parameters `(v, k, l, μ)`. -/
def IsStronglyRegular (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ v k l μ, G.IsSRGWith v k l μ

/-- Definitional unfolding of `SimpleGraph.IsStronglyRegular`. -/
theorem isStronglyRegular_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsStronglyRegular = (∃ v k l μ, G.IsSRGWith v k l μ) := rfl

@[simp, grind =]
theorem isStronglyRegular_iff {G : SimpleGraph V} [DecidableRel G.Adj] :
    G.IsStronglyRegular ↔ ∃ v k l μ, G.IsSRGWith v k l μ := Iff.rfl

end EdgeRegularDefs

section EdgeRegularProjections

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {v k l μ : ℕ}

/-- Vertex count of an edge-regular graph. -/
theorem IsEdgeRegularWith.card_eq (h : G.IsEdgeRegularWith v k l) : Fintype.card V = v := h.1

/-- Strict positivity of the vertex count of an edge-regular graph. -/
theorem IsEdgeRegularWith.pos (h : G.IsEdgeRegularWith v k l) : 0 < v := h.2.1

/-- An edge-regular graph has a nonempty vertex type. -/
theorem IsEdgeRegularWith.nonempty (h : G.IsEdgeRegularWith v k l) : Nonempty V :=
  Fintype.card_pos_iff.mp (h.card_eq ▸ h.pos)

/-- Regularity projection from `IsEdgeRegularWith`. -/
theorem IsEdgeRegularWith.regular (h : G.IsEdgeRegularWith v k l) : G.IsRegularOfDegree k := h.2.2.1

/-- Every vertex in a `(v, k, l)`-edge-regular graph has degree `k`. -/
theorem IsEdgeRegularWith.degree_eq (h : G.IsEdgeRegularWith v k l) (x : V) : G.degree x = k :=
  h.regular x

/-- Every vertex in a `(v, k, l)`-edge-regular graph has neighbor finset cardinality `k`. -/
theorem IsEdgeRegularWith.card_neighborFinset_eq (h : G.IsEdgeRegularWith v k l) (x : V) :
    (G.neighborFinset x).card = k := by rw [card_neighborFinset_eq_degree, h.degree_eq x]

/-- Every adjacent pair in a `(v, k, l)`-edge-regular graph has `l` common neighbors. -/
theorem IsEdgeRegularWith.card_commonNeighbors_eq (h : G.IsEdgeRegularWith v k l) {x y : V}
    (hxy : G.Adj x y) : Fintype.card (G.commonNeighbors x y) = l := h.2.2.2 x y hxy

/-- Neighbor-finset intersection version of `IsEdgeRegularWith.card_commonNeighbors_eq`. -/
theorem IsEdgeRegularWith.card_neighborFinset_inter_eq [DecidableEq V]
    (h : G.IsEdgeRegularWith v k l) {x y : V} (hxy : G.Adj x y) :
    (G.neighborFinset x ∩ G.neighborFinset y).card = l := by
  rw [G.card_neighborFinset_inter_eq_card_commonNeighbors x y, h.card_commonNeighbors_eq hxy]

/-- Forgetful bridge from `IsEdgeRegularWith` to `IsEdgeRegular`. -/
theorem IsEdgeRegularWith.isEdgeRegular (h : G.IsEdgeRegularWith v k l) : G.IsEdgeRegular :=
  ⟨v, k, l, h⟩

/-- Forgetful bridge from `IsSRGWith` to `IsStronglyRegular`. -/
theorem IsSRGWith.isStronglyRegular (h : G.IsSRGWith v k l μ) : G.IsStronglyRegular :=
  ⟨v, k, l, μ, h⟩

/-- Upward bridge from `IsSRGWith` with `0 < v` to `IsEdgeRegularWith`. -/
theorem IsSRGWith.isEdgeRegularWith (h : G.IsSRGWith v k l μ) (hv : 0 < v) :
    G.IsEdgeRegularWith v k l := ⟨h.card, hv, h.regular, h.of_adj⟩

/-- Upward bridge from `IsSRGWith` on a nonempty vertex type to `IsEdgeRegularWith`. -/
theorem IsSRGWith.isEdgeRegularWith_of_nonempty [Nonempty V] (h : G.IsSRGWith v k l μ) :
    G.IsEdgeRegularWith v k l := h.isEdgeRegularWith (h.card ▸ Fintype.card_pos)

/-- Upward bridge from `IsSRGWith` on a nonempty vertex type to `IsEdgeRegular`. -/
theorem IsSRGWith.isEdgeRegular [Nonempty V] (h : G.IsSRGWith v k l μ) : G.IsEdgeRegular :=
  h.isEdgeRegularWith_of_nonempty.isEdgeRegular

/-- Every nonempty strongly regular graph satisfies `IsEdgeRegularWith` for some parameters. -/
theorem IsStronglyRegular.exists_isEdgeRegularWith [Nonempty V] (h : G.IsStronglyRegular) :
    ∃ v k l, G.IsEdgeRegularWith v k l :=
  let ⟨v, k, l, _, h'⟩ := h; ⟨v, k, l, h'.isEdgeRegularWith_of_nonempty⟩

/-- Every nonempty strongly regular graph is edge-regular. -/
theorem IsStronglyRegular.isEdgeRegular [Nonempty V] (h : G.IsStronglyRegular) :
    G.IsEdgeRegular := h.exists_isEdgeRegularWith

/-- Given `IsEdgeRegularWith v k l`, `IsSRGWith v k l μ` reduces to the constant `μ` on distinct
non-adjacent pairs. -/
theorem IsEdgeRegularWith.isSRGWith_iff (h : G.IsEdgeRegularWith v k l) {μ : ℕ} :
    G.IsSRGWith v k l μ ↔
      Pairwise fun x y ↦ ¬ G.Adj x y → Fintype.card (G.commonNeighbors x y) = μ :=
  ⟨fun h' ↦ h'.of_not_adj, fun h' ↦ ⟨h.card_eq, h.regular, h.2.2.2, h'⟩⟩

/-- Given `IsEdgeRegularWith v k l`, `IsStronglyRegular` reduces to a common-neighbor constant `μ`
on distinct non-adjacent pairs. -/
theorem IsEdgeRegularWith.isStronglyRegular_iff (h : G.IsEdgeRegularWith v k l) :
    G.IsStronglyRegular ↔
      ∃ μ, Pairwise fun x y ↦ ¬ G.Adj x y → Fintype.card (G.commonNeighbors x y) = μ :=
  ⟨fun ⟨_, _, _, μ, h'⟩ ↦ ⟨μ, h'.of_not_adj⟩,
    fun ⟨μ, hμ⟩ ↦ ⟨v, k, l, μ, h.isSRGWith_iff.mpr hμ⟩⟩

/-- An edge-regular graph that is not strongly regular cannot be the complete graph. -/
theorem IsEdgeRegularWith.ne_top_of_not_isStronglyRegular
    (h : G.IsEdgeRegularWith v k l) (hns : ¬ G.IsStronglyRegular) : G ≠ ⊤ := fun htop ↦
  hns ⟨v, k, l, 0, h.isSRGWith_iff.mpr fun x y hne hna ↦
    (hna (htop ▸ (top_adj x y).mpr hne)).elim⟩

end EdgeRegularProjections

/-- Graph isomorphisms preserve the number of common neighbors of any pair of vertices. -/
theorem Iso.card_commonNeighbors_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) (x y : V) :
    Fintype.card (H.commonNeighbors (φ x) (φ y)) = Fintype.card (G.commonNeighbors x y) := by
  refine (Fintype.card_congr ?_).symm
  exact
    { toFun := fun z ↦ ⟨φ z.val, φ.map_adj_iff.mpr z.property.1, φ.map_adj_iff.mpr z.property.2⟩
      invFun := fun w ↦ ⟨φ.symm w.val, by simpa using φ.symm.map_adj_iff.mpr w.property.1,
        by simpa using φ.symm.map_adj_iff.mpr w.property.2⟩
      left_inv := fun _ ↦ by simp
      right_inv := fun _ ↦ by simp }

private lemma iso_isEdgeRegularWith_mp {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] (φ : G₁ ≃g G₂) {v k l : ℕ} (h : G₁.IsEdgeRegularWith v k l) :
    G₂.IsEdgeRegularWith v k l := by
  refine ⟨φ.card_eq.symm.trans h.card_eq, h.pos, fun y ↦ ?_, fun y₁ y₂ hy ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := φ.surjective y; rw [φ.degree_eq x, h.degree_eq x]
  · obtain ⟨x₁, rfl⟩ := φ.surjective y₁; obtain ⟨x₂, rfl⟩ := φ.surjective y₂
    rw [φ.card_commonNeighbors_eq x₁ x₂, h.card_commonNeighbors_eq (φ.map_adj_iff.mp hy)]

private lemma iso_isSRGWith_mp {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] (φ : G₁ ≃g G₂) {v k l μ : ℕ} (h : G₁.IsSRGWith v k l μ) :
    G₂.IsSRGWith v k l μ where
  card := φ.card_eq.symm.trans h.card
  regular y := by obtain ⟨x, rfl⟩ := φ.surjective y; rw [φ.degree_eq x, h.regular x]
  of_adj y₁ y₂ hy := by
    obtain ⟨x₁, rfl⟩ := φ.surjective y₁; obtain ⟨x₂, rfl⟩ := φ.surjective y₂
    rw [φ.card_commonNeighbors_eq x₁ x₂, h.of_adj x₁ x₂ (φ.map_adj_iff.mp hy)]
  of_not_adj y₁ y₂ hne hna := by
    obtain ⟨x₁, rfl⟩ := φ.surjective y₁; obtain ⟨x₂, rfl⟩ := φ.surjective y₂
    rw [φ.card_commonNeighbors_eq x₁ x₂]
    exact h.of_not_adj (fun h' ↦ hne (congrArg φ h')) (mt φ.map_adj_iff.mpr hna)

section EdgeRegularIso

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Graph isomorphisms preserve and reflect `IsEdgeRegularWith`. -/
theorem Iso.isEdgeRegularWith_iff (φ : G ≃g H) {v k l : ℕ} :
    G.IsEdgeRegularWith v k l ↔ H.IsEdgeRegularWith v k l :=
  ⟨iso_isEdgeRegularWith_mp φ, iso_isEdgeRegularWith_mp φ.symm⟩

/-- Graph isomorphisms preserve and reflect `IsEdgeRegular`. -/
theorem Iso.isEdgeRegular_iff (φ : G ≃g H) : G.IsEdgeRegular ↔ H.IsEdgeRegular :=
  exists₃_congr fun _ _ _ ↦ φ.isEdgeRegularWith_iff

/-- Graph isomorphisms preserve and reflect `IsSRGWith`. -/
theorem Iso.isSRGWith_iff (φ : G ≃g H) {v k l μ : ℕ} :
    G.IsSRGWith v k l μ ↔ H.IsSRGWith v k l μ :=
  ⟨iso_isSRGWith_mp φ, iso_isSRGWith_mp φ.symm⟩

/-- Graph isomorphisms preserve and reflect `IsStronglyRegular`. -/
theorem Iso.isStronglyRegular_iff (φ : G ≃g H) : G.IsStronglyRegular ↔ H.IsStronglyRegular :=
  exists₄_congr fun _ _ _ _ ↦ φ.isSRGWith_iff

end EdgeRegularIso

/- ### Regular cliques and clique spreads -/

section CliqueDefs

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] [DecidableEq V]

/-- A nonempty clique `C` is `e`-regular (`0 < e`) if each `x ∉ C` has `e` neighbors in `C`. -/
def IsERegularClique (C : Finset V) (e : ℕ) : Prop :=
  G.IsClique (C : Set V) ∧ C.Nonempty ∧ 0 < e ∧
    ∀ x ∉ C, (G.neighborFinset x ∩ C).card = e

/-- Definitional unfolding of `SimpleGraph.IsERegularClique`. -/
theorem isERegularClique_def (C : Finset V) (e : ℕ) :
    G.IsERegularClique C e = (G.IsClique (C : Set V) ∧ C.Nonempty ∧ 0 < e ∧
      ∀ x ∉ C, (G.neighborFinset x ∩ C).card = e) := rfl

/-- `C` is a regular clique of order `c` and nexus `e` in `G`. -/
def IsRegularCliqueWith (C : Finset V) (c e : ℕ) : Prop := G.IsERegularClique C e ∧ C.card = c

/-- Definitional unfolding of `SimpleGraph.IsRegularCliqueWith`. -/
theorem isRegularCliqueWith_def (C : Finset V) (c e : ℕ) :
    G.IsRegularCliqueWith C c e = (G.IsERegularClique C e ∧ C.card = c) := rfl

/-- `C` is a regular clique in `G` for some positive nexus `e`. -/
def IsRegularClique (C : Finset V) : Prop := ∃ e, G.IsERegularClique C e

/-- Definitional unfolding of `SimpleGraph.IsRegularClique`. -/
theorem isRegularClique_def (C : Finset V) :
    G.IsRegularClique C = (∃ e, G.IsERegularClique C e) := rfl

end CliqueDefs

section CliqueIffs

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] [DecidableEq V] {C : Finset V}
  {c e : ℕ}

@[simp, grind =]
theorem isERegularClique_iff :
    G.IsERegularClique C e ↔ G.IsClique (C : Set V) ∧ C.Nonempty ∧ 0 < e ∧
      ∀ x ∉ C, (G.neighborFinset x ∩ C).card = e := Iff.rfl

@[simp, grind =]
theorem isRegularCliqueWith_iff :
    G.IsRegularCliqueWith C c e ↔ G.IsERegularClique C e ∧ C.card = c := Iff.rfl

/-- Characterization of `SimpleGraph.IsRegularCliqueWith` via `SimpleGraph.IsNClique`. -/
theorem isRegularCliqueWith_iff_isNClique :
    G.IsRegularCliqueWith C c e ↔
      G.IsNClique c C ∧ 0 < c ∧ 0 < e ∧ ∀ x ∉ C, (G.neighborFinset x ∩ C).card = e :=
  ⟨fun ⟨⟨hc, hne, he, hreg⟩, hcard⟩ ↦
      ⟨⟨hc, hcard⟩, hcard ▸ hne.card_pos, he, hreg⟩,
    fun ⟨⟨hc, hcard⟩, hcpos, he, hreg⟩ ↦
      ⟨⟨hc, Finset.card_pos.mp (hcard ▸ hcpos), he, hreg⟩, hcard⟩⟩

@[simp, grind =]
theorem isRegularClique_iff : G.IsRegularClique C ↔ ∃ e, G.IsERegularClique C e := Iff.rfl

end CliqueIffs

/-- A clique spread of `G` is a finite collection `S` of pairwise disjoint nonempty cliques
partitioning the vertex set `V`. -/
def IsCliqueSpread {V : Type*} (G : SimpleGraph V) (S : Finset (Finset V)) : Prop :=
  (∀ C ∈ S, G.IsClique (C : Set V) ∧ C.Nonempty) ∧
    (S : Set (Finset V)).PairwiseDisjoint id ∧ ∀ x : V, ∃ C ∈ S, x ∈ C

/-- Definitional unfolding of `SimpleGraph.IsCliqueSpread`. -/
theorem isCliqueSpread_def {V : Type*} (G : SimpleGraph V) (S : Finset (Finset V)) :
    G.IsCliqueSpread S = ((∀ C ∈ S, G.IsClique (C : Set V) ∧ C.Nonempty) ∧
      (S : Set (Finset V)).PairwiseDisjoint id ∧ ∀ x : V, ∃ C ∈ S, x ∈ C) := rfl

@[simp, grind =]
theorem isCliqueSpread_iff {V : Type*} {G : SimpleGraph V} {S : Finset (Finset V)} :
    G.IsCliqueSpread S ↔ (∀ C ∈ S, G.IsClique (C : Set V) ∧ C.Nonempty) ∧
      (S : Set (Finset V)).PairwiseDisjoint id ∧ ∀ x : V, ∃ C ∈ S, x ∈ C := Iff.rfl

/-- A `(c, e)`-regular clique spread partitions `V` into `e`-regular `c`-cliques. -/
def IsRegularCliqueSpreadWith {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] [DecidableEq V]
    (S : Finset (Finset V)) (c e : ℕ) : Prop :=
  G.IsCliqueSpread S ∧ ∀ C ∈ S, G.IsRegularCliqueWith C c e

/-- Definitional unfolding of `SimpleGraph.IsRegularCliqueSpreadWith`. -/
theorem isRegularCliqueSpreadWith_def {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    [DecidableEq V] (S : Finset (Finset V)) (c e : ℕ) :
    G.IsRegularCliqueSpreadWith S c e =
      (G.IsCliqueSpread S ∧ ∀ C ∈ S, G.IsRegularCliqueWith C c e) := rfl

@[simp, grind =]
theorem isRegularCliqueSpreadWith_iff {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    [DecidableEq V] {S : Finset (Finset V)} {c e : ℕ} :
    G.IsRegularCliqueSpreadWith S c e ↔
      G.IsCliqueSpread S ∧ ∀ C ∈ S, G.IsRegularCliqueWith C c e := Iff.rfl

section ERegularProjections

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] [DecidableEq V] {C : Finset V}
  {c e : ℕ}

/-- Clique projection from `IsERegularClique`. -/
theorem IsERegularClique.isClique (h : G.IsERegularClique C e) : G.IsClique (C : Set V) := h.1

/-- Nonemptiness projection from `IsERegularClique`. -/
theorem IsERegularClique.nonempty (h : G.IsERegularClique C e) : C.Nonempty := h.2.1

/-- Strict positivity of `C.card` from `IsERegularClique`. -/
theorem IsERegularClique.card_pos (h : G.IsERegularClique C e) : 0 < C.card := h.nonempty.card_pos

/-- Strict positivity of the nexus from `IsERegularClique`. -/
theorem IsERegularClique.pos (h : G.IsERegularClique C e) : 0 < e := h.2.2.1

/-- Nexus degree outside `C` from `IsERegularClique`. -/
theorem IsERegularClique.card_neighborFinset_inter_eq (h : G.IsERegularClique C e)
    {x : V} (hx : x ∉ C) : (G.neighborFinset x ∩ C).card = e := h.2.2.2 x hx

/-- Forgetful bridge from `IsERegularClique` to `IsRegularClique`. -/
theorem IsERegularClique.isRegularClique (h : G.IsERegularClique C e) : G.IsRegularClique C :=
  ⟨e, h⟩

/-- Promotion from `IsERegularClique` to `IsRegularCliqueWith` using `C.card`. -/
theorem IsERegularClique.isRegularCliqueWith (h : G.IsERegularClique C e) :
    G.IsRegularCliqueWith C C.card e := ⟨h, rfl⟩

/-- Any vertex outside an `e`-regular clique `C` yields `e ≤ C.card`. -/
theorem IsERegularClique.le_card (h : G.IsERegularClique C e) {x : V}
    (hx : x ∉ C) : e ≤ C.card :=
  h.card_neighborFinset_inter_eq hx ▸ Finset.card_le_card Finset.inter_subset_right

/-- Underlying `IsERegularClique` from `IsRegularCliqueWith`. -/
theorem IsRegularCliqueWith.isERegularClique (h : G.IsRegularCliqueWith C c e) :
    G.IsERegularClique C e := h.1

/-- Cardinality projection from `IsRegularCliqueWith`. -/
theorem IsRegularCliqueWith.card_eq (h : G.IsRegularCliqueWith C c e) : C.card = c := h.2

/-- Clique projection from `IsRegularCliqueWith`. -/
theorem IsRegularCliqueWith.isClique (h : G.IsRegularCliqueWith C c e) : G.IsClique (C : Set V) :=
  h.1.isClique

/-- `IsNClique` projection from `IsRegularCliqueWith`. -/
theorem IsRegularCliqueWith.isNClique (h : G.IsRegularCliqueWith C c e) : G.IsNClique c C :=
  ⟨h.isClique, h.card_eq⟩

/-- Nonemptiness projection from `IsRegularCliqueWith`. -/
theorem IsRegularCliqueWith.nonempty (h : G.IsRegularCliqueWith C c e) : C.Nonempty := h.1.nonempty

/-- Strict positivity of the clique order `c` from `IsRegularCliqueWith`. -/
theorem IsRegularCliqueWith.card_pos (h : G.IsRegularCliqueWith C c e) : 0 < c :=
  h.card_eq ▸ h.1.card_pos

/-- Strict positivity of the nexus `e` from `IsRegularCliqueWith`. -/
theorem IsRegularCliqueWith.pos (h : G.IsRegularCliqueWith C c e) : 0 < e := h.1.pos

/-- Nexus degree outside `C` from `IsRegularCliqueWith`. -/
theorem IsRegularCliqueWith.card_neighborFinset_inter_eq (h : G.IsRegularCliqueWith C c e)
    {x : V} (hx : x ∉ C) : (G.neighborFinset x ∩ C).card = e :=
  h.1.card_neighborFinset_inter_eq hx

/-- Forgetful bridge from `IsRegularCliqueWith` to `IsRegularClique`. -/
theorem IsRegularCliqueWith.isRegularClique (h : G.IsRegularCliqueWith C c e) :
    G.IsRegularClique C := h.1.isRegularClique

/-- Any vertex outside a `(c, e)`-regular clique yields `e ≤ c`. -/
theorem IsRegularCliqueWith.le_card (h : G.IsRegularCliqueWith C c e) {x : V} (hx : x ∉ C) :
    e ≤ c := h.card_eq ▸ h.1.le_card hx

/-- Parameter extraction from `IsRegularClique`. -/
theorem IsRegularClique.exists_isRegularCliqueWith (h : G.IsRegularClique C) :
    ∃ c e, G.IsRegularCliqueWith C c e := let ⟨e, he⟩ := h; ⟨C.card, e, he, rfl⟩

/-- Clique projection from `IsRegularClique`. -/
theorem IsRegularClique.isClique (h : G.IsRegularClique C) : G.IsClique (C : Set V) :=
  let ⟨_, he⟩ := h; he.isClique

/-- Nonemptiness projection from `IsRegularClique`. -/
theorem IsRegularClique.nonempty (h : G.IsRegularClique C) : C.Nonempty :=
  let ⟨_, he⟩ := h; he.nonempty

end ERegularProjections

section SpreadProjections

variable {V : Type*} {G : SimpleGraph V} {S : Finset (Finset V)}

/-- Every member of a clique spread is a clique in `G`. -/
theorem IsCliqueSpread.isClique (h : G.IsCliqueSpread S) {C : Finset V} (hC : C ∈ S) :
    G.IsClique (C : Set V) := (h.1 C hC).1

/-- Every member of a clique spread is nonempty. -/
theorem IsCliqueSpread.nonempty (h : G.IsCliqueSpread S) {C : Finset V}
    (hC : C ∈ S) : C.Nonempty := (h.1 C hC).2

/-- Distinct cliques in a clique spread are pairwise disjoint. -/
theorem IsCliqueSpread.pairwiseDisjoint (h : G.IsCliqueSpread S) :
    (S : Set (Finset V)).PairwiseDisjoint id := h.2.1

/-- Every vertex belongs to some clique in a clique spread. -/
theorem IsCliqueSpread.exists_mem (h : G.IsCliqueSpread S) (x : V) : ∃ C ∈ S, x ∈ C := h.2.2 x

/-- Every vertex belongs to a unique clique in a clique spread. -/
theorem IsCliqueSpread.existsUnique_mem (h : G.IsCliqueSpread S) (x : V) :
    ∃! C, C ∈ S ∧ x ∈ C := by
  obtain ⟨C, hCS, hxC⟩ := h.exists_mem x
  refine ⟨C, ⟨hCS, hxC⟩, fun D ⟨hDS, hxD⟩ ↦ ?_⟩
  by_contra hDC; exact Finset.disjoint_left.mp (h.pairwiseDisjoint hDS hCS hDC) hxD hxC

/-- The union of a clique spread equals `Finset.univ` on a finite vertex type. -/
theorem IsCliqueSpread.biUnion_eq_univ [Fintype V] [DecidableEq V] (h : G.IsCliqueSpread S) :
    S.biUnion id = Finset.univ := Finset.ext fun x ↦ by simpa using h.exists_mem x

/-- The sum of clique sizes across a clique spread equals `Fintype.card V`. -/
theorem IsCliqueSpread.sum_card_eq_card [Fintype V] (h : G.IsCliqueSpread S) :
    ∑ C ∈ S, C.card = Fintype.card V := by
  classical
  have hbi : (S.biUnion id).card = ∑ C ∈ S, (id C).card :=
    Finset.card_biUnion fun C₁ h₁ C₂ h₂ hne ↦ h.pairwiseDisjoint h₁ h₂ hne
  rw [h.biUnion_eq_univ, Finset.card_univ] at hbi; exact hbi.symm

variable [G.LocallyFinite] [DecidableEq V] {c e : ℕ}

/-- Underlying `IsCliqueSpread` from `IsRegularCliqueSpreadWith`. -/
theorem IsRegularCliqueSpreadWith.isCliqueSpread (h : G.IsRegularCliqueSpreadWith S c e) :
    G.IsCliqueSpread S := h.1

/-- Every member of a `(c, e)`-regular clique spread satisfies `IsRegularCliqueWith C c e`. -/
theorem IsRegularCliqueSpreadWith.isRegularCliqueWith
    (h : G.IsRegularCliqueSpreadWith S c e) {C : Finset V} (hC : C ∈ S) :
    G.IsRegularCliqueWith C c e := h.2 C hC

/-- Every member of a `(c, e)`-regular clique spread satisfies `IsERegularClique C e`. -/
theorem IsRegularCliqueSpreadWith.isERegularClique
    (h : G.IsRegularCliqueSpreadWith S c e) {C : Finset V} (hC : C ∈ S) :
    G.IsERegularClique C e := (h.isRegularCliqueWith hC).isERegularClique

/-- Every member of a `(c, e)`-regular clique spread satisfies `IsRegularClique C`. -/
theorem IsRegularCliqueSpreadWith.isRegularClique
    (h : G.IsRegularCliqueSpreadWith S c e) {C : Finset V} (hC : C ∈ S) :
    G.IsRegularClique C := (h.isRegularCliqueWith hC).isRegularClique

/-- On a nonempty vertex type, a regular clique spread yields a regular clique. -/
theorem IsRegularCliqueSpreadWith.exists_isRegularCliqueWith [Nonempty V]
    (h : G.IsRegularCliqueSpreadWith S c e) : ∃ C, G.IsRegularCliqueWith C c e :=
  let ⟨x⟩ := ‹Nonempty V›; let ⟨C, hCS, _⟩ := h.isCliqueSpread.exists_mem x
  ⟨C, h.isRegularCliqueWith hCS⟩

/-- Counting vertices via a `(c, e)`-regular clique spread gives `S.card * c = Fintype.card V`. -/
theorem IsRegularCliqueSpreadWith.card_mul_eq [Fintype V]
    (h : G.IsRegularCliqueSpreadWith S c e) : S.card * c = Fintype.card V := by
  rw [← h.isCliqueSpread.sum_card_eq_card,
    Finset.sum_congr rfl (fun C hC ↦ (h.isRegularCliqueWith hC).card_eq),
    Finset.sum_const, smul_eq_mul]

end SpreadProjections

section CliqueIso

private lemma iso_isClique_image_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) (s : Set V₁) :
    G₂.IsClique (φ '' s) ↔ G₁.IsClique s := by
  refine ⟨fun h u hu v hv huv ↦ φ.map_adj_iff.mp (h (Set.mem_image_of_mem φ hu)
    (Set.mem_image_of_mem φ hv) (φ.injective.ne huv)), ?_⟩
  rintro h _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hxy
  exact φ.map_adj_iff.mpr (h hu hv (ne_of_apply_ne φ hxy))

private lemma iso_isCliqueSpread_mp {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) {S : Finset (Finset V₁)}
    (hS : G₁.IsCliqueSpread S) : G₂.IsCliqueSpread
      (S.map ⟨Finset.map φ.toEquiv.toEmbedding, Finset.map_injective _⟩) := by
  refine ⟨?_, ?_, fun y ↦ ?_⟩
  · rintro _ hD; simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hD
    rcases hD with ⟨C, hCS, rfl⟩
    rw [Finset.coe_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
    exact ⟨(iso_isClique_image_iff φ _).mpr (hS.isClique hCS),
      Finset.map_nonempty.mpr (hS.nonempty hCS)⟩
  · rintro _ hD₁ _ hD₂ hne
    simp only [Finset.mem_coe, Finset.mem_map, Function.Embedding.coeFn_mk] at hD₁ hD₂
    rcases hD₁ with ⟨C₁, hC₁, rfl⟩; rcases hD₂ with ⟨C₂, hC₂, rfl⟩
    refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
    simp only [id_eq, Finset.mem_map, Equiv.toEmbedding_apply,
      RelIso.coe_fn_toEquiv] at hw₁ hw₂
    rcases hw₁ with ⟨v₁, hv₁, rfl⟩; rcases hw₂ with ⟨v₂, hv₂, hv⟩
    exact Finset.disjoint_left.mp (hS.pairwiseDisjoint hC₁ hC₂
      fun h ↦ hne (congrArg _ h)) hv₁ (φ.injective hv ▸ hv₂)
  · obtain ⟨C, hCS, hxC⟩ := hS.exists_mem (φ.symm y)
    exact ⟨_, Finset.mem_map_of_mem _ hCS,
      Finset.mem_map.mpr ⟨_, hxC, φ.apply_symm_apply y⟩⟩

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma card_neighborFinset_inter_map_eq [G.LocallyFinite] [H.LocallyFinite]
    [DecidableEq V] [DecidableEq W] (φ : G ≃g H) (C : Finset V) (y : W) :
    (H.neighborFinset y ∩ C.map φ.toEquiv.toEmbedding).card =
      (G.neighborFinset (φ.symm y) ∩ C).card := by
  refine Finset.card_bij (fun w _ ↦ φ.symm w) (fun w hw ↦ ?_)
    (fun _ _ _ _ h ↦ φ.symm.injective h) fun v hv ↦ ?_
  · simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_map, Equiv.toEmbedding_apply,
      RelIso.coe_fn_toEquiv] at hw ⊢
    rcases hw with ⟨hadj, v, hv, rfl⟩
    exact ⟨by simpa using φ.symm.map_adj_iff.mpr hadj, by simpa using hv⟩
  · simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_map, Equiv.toEmbedding_apply,
      RelIso.coe_fn_toEquiv] at hv ⊢
    exact ⟨φ v, ⟨by simpa using φ.map_adj_iff.mpr hv.1, v, hv.2, rfl⟩, by simp⟩

/-- Graph isomorphisms preserve and reflect `IsERegularClique` under `Finset.map`. -/
theorem Iso.isERegularClique_map_iff [G.LocallyFinite] [H.LocallyFinite]
    [DecidableEq V] [DecidableEq W] (φ : G ≃g H) (C : Finset V) (e : ℕ) :
    H.IsERegularClique (C.map φ.toEquiv.toEmbedding) e ↔ G.IsERegularClique C e := by
  rw [isERegularClique_iff, isERegularClique_iff, Finset.coe_map, Equiv.coe_toEmbedding,
    RelIso.coe_fn_toEquiv, iso_isClique_image_iff, Finset.map_nonempty]
  refine and_congr Iff.rfl <| and_congr Iff.rfl <| and_congr Iff.rfl
    ⟨fun h x hx ↦ ?_, fun h y hy ↦ ?_⟩
  · have hmem : φ x ∉ C.map φ.toEquiv.toEmbedding := fun h' ↦ hx <| by
      rcases Finset.mem_map.mp h' with ⟨a, ha, hae⟩; exact (φ.injective hae) ▸ ha
    have hcard := card_neighborFinset_inter_map_eq φ C (φ x)
    rw [RelIso.symm_apply_apply] at hcard; rw [← hcard]; exact h (φ x) hmem
  · rw [card_neighborFinset_inter_map_eq φ C y]
    exact h (φ.symm y) fun hmem ↦ hy (Finset.mem_map.mpr ⟨φ.symm y, hmem, by simp⟩)

/-- Graph isomorphisms preserve and reflect `IsRegularCliqueWith` under `Finset.map`. -/
theorem Iso.isRegularCliqueWith_map_iff [G.LocallyFinite] [H.LocallyFinite]
    [DecidableEq V] [DecidableEq W] (φ : G ≃g H) (C : Finset V) (c e : ℕ) :
    H.IsRegularCliqueWith (C.map φ.toEquiv.toEmbedding) c e ↔ G.IsRegularCliqueWith C c e := by
  simp only [isRegularCliqueWith_iff, φ.isERegularClique_map_iff, Finset.card_map]

/-- Graph isomorphisms preserve and reflect `IsRegularClique` under `Finset.map`. -/
theorem Iso.isRegularClique_map_iff [G.LocallyFinite] [H.LocallyFinite]
    [DecidableEq V] [DecidableEq W] (φ : G ≃g H) (C : Finset V) :
    H.IsRegularClique (C.map φ.toEquiv.toEmbedding) ↔ G.IsRegularClique C :=
  exists_congr fun _ ↦ φ.isERegularClique_map_iff C _

private lemma spread_map_symm_map_eq (φ : G ≃g H) (S : Finset (Finset V)) :
    (S.map ⟨Finset.map φ.toEquiv.toEmbedding, Finset.map_injective _⟩).map
      ⟨Finset.map φ.symm.toEquiv.toEmbedding, Finset.map_injective _⟩ = S := by
  have hc : ∀ D : Finset V,
      (D.map φ.toEquiv.toEmbedding).map φ.symm.toEquiv.toEmbedding = D := fun D ↦ by
    ext x; simp only [Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
    exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, h⟩ ↦ by simpa [← h] using hz,
      fun hx ↦ ⟨φ x, ⟨x, hx, rfl⟩, by simp⟩⟩
  ext C; simp [hc]

/-- Graph isomorphisms preserve and reflect `IsCliqueSpread` under mapping clique elements. -/
theorem Iso.isCliqueSpread_map_iff (φ : G ≃g H) (S : Finset (Finset V)) :
    H.IsCliqueSpread (S.map ⟨Finset.map φ.toEquiv.toEmbedding, Finset.map_injective _⟩) ↔
      G.IsCliqueSpread S :=
  ⟨fun hS ↦ spread_map_symm_map_eq φ S ▸ iso_isCliqueSpread_mp φ.symm hS,
    iso_isCliqueSpread_mp φ⟩

/-- Graph isomorphisms preserve and reflect `IsRegularCliqueSpreadWith`. -/
theorem Iso.isRegularCliqueSpreadWith_map_iff [G.LocallyFinite] [H.LocallyFinite]
    [DecidableEq V] [DecidableEq W] (φ : G ≃g H) (S : Finset (Finset V)) (c e : ℕ) :
    H.IsRegularCliqueSpreadWith
      (S.map ⟨Finset.map φ.toEquiv.toEmbedding, Finset.map_injective _⟩) c e ↔
      G.IsRegularCliqueSpreadWith S c e := by
  simp only [isRegularCliqueSpreadWith_iff, φ.isCliqueSpread_map_iff, Finset.mem_map,
    Function.Embedding.coeFn_mk, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    φ.isRegularCliqueWith_map_iff]

end CliqueIso

/- ### Double-counting identities for regular cliques -/

section LocallyFinite

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] [DecidableEq V]
  {C : Finset V} {c e : ℕ}

private lemma clique_neighborFinset_inter (hC : G.IsRegularCliqueWith C c e)
    {x y : V} (hx : x ∈ C) (hy : y ∈ C) :
    (G.neighborFinset x ∩ G.neighborFinset y) ∩ C = (C.erase x).erase y := by
  ext z; simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_erase]
  exact ⟨fun ⟨⟨hxz, hyz⟩, hz⟩ ↦ ⟨hyz.ne.symm, hxz.ne.symm, hz⟩,
    fun ⟨hzy, hzx, hz⟩ ↦
      ⟨⟨hC.isClique hx hz hzx.symm, hC.isClique hy hz hzy.symm⟩, hz⟩⟩

private lemma card_clique_neighborFinset_inter (hC : G.IsRegularCliqueWith C c e)
    {x y : V} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    ((G.neighborFinset x ∩ G.neighborFinset y) ∩ C).card = c - 2 := by
  rw [clique_neighborFinset_inter hC hx hy,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩),
    Finset.card_erase_of_mem hx, hC.card_eq]; omega

/-- For a vertex `x ∈ C` of a regular clique `C`, `G.neighborFinset x ∩ C = C.erase x`. -/
theorem IsRegularCliqueWith.neighborFinset_inter_eq_erase
    (hC : G.IsRegularCliqueWith C c e) {x : V} (hx : x ∈ C) :
    G.neighborFinset x ∩ C = C.erase x := by
  ext y; simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_erase]
  exact ⟨fun ⟨hadj, hy⟩ ↦ ⟨hadj.ne.symm, hy⟩,
    fun ⟨hne, hy⟩ ↦ ⟨hC.isClique hx hy hne.symm, hy⟩⟩

/-- For `x ∈ C` in a `(c, e)`-regular clique, `(G.neighborFinset x ∩ C).card = c - 1`. -/
theorem IsRegularCliqueWith.card_neighborFinset_inter_eq_sub_one
    (hC : G.IsRegularCliqueWith C c e) {x : V} (hx : x ∈ C) :
    (G.neighborFinset x ∩ C).card = c - 1 := by
  rw [hC.neighborFinset_inter_eq_erase hx, Finset.card_erase_of_mem hx, hC.card_eq]

/-- In a `1`-regular clique `C`, common neighbors of distinct `x, y ∈ C` lie in `C`. -/
theorem IsRegularCliqueWith.commonNeighbors_subset_of_eq_one
    (hC : G.IsRegularCliqueWith C c e) (he : e = 1) {x y : V}
    (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) : G.commonNeighbors x y ⊆ (C : Set V) := by
  intro z hz; by_contra hzC
  have hle := Finset.card_le_card (Finset.insert_subset_iff.mpr
    ⟨Finset.mem_inter.mpr ⟨(mem_neighborFinset G z x).mpr hz.1.symm, hx⟩,
      Finset.singleton_subset_iff.mpr <|
        Finset.mem_inter.mpr ⟨(mem_neighborFinset G z y).mpr hz.2.symm, hy⟩⟩)
  rw [Finset.card_pair hxy, hC.card_neighborFinset_inter_eq hzC, he] at hle; omega

/-- In a `1`-regular clique `C`, distinct `x, y ∈ C` share neighbors `(C.erase x).erase y`. -/
theorem IsRegularCliqueWith.neighborFinset_inter_eq_erase_erase_of_eq_one
    (hC : G.IsRegularCliqueWith C c e) (he : e = 1) {x y : V}
    (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    G.neighborFinset x ∩ G.neighborFinset y = (C.erase x).erase y := by
  ext z; simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_erase]
  exact ⟨fun ⟨hxz, hyz⟩ ↦ ⟨hyz.ne.symm, hxz.ne.symm,
      hC.commonNeighbors_subset_of_eq_one he hx hy hxy ⟨hxz, hyz⟩⟩,
    fun ⟨hzy, hzx, hzC⟩ ↦ ⟨hC.isClique hx hzC hzx.symm, hC.isClique hy hzC hzy.symm⟩⟩

end LocallyFinite

section Finite

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  {C : Finset V} {v k l c e : ℕ}

/-- In a `1`-regular `c`-clique, distinct `x, y ∈ C` have `c - 2` common neighbors. -/
theorem IsRegularCliqueWith.card_commonNeighbors_eq_of_mem_of_eq_one
    (hC : G.IsRegularCliqueWith C c e) (he : e = 1) {x y : V}
    (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    Fintype.card (G.commonNeighbors x y) = c - 2 := by
  rw [← G.card_neighborFinset_inter_eq_card_commonNeighbors x y,
    hC.neighborFinset_inter_eq_erase_erase_of_eq_one he hx hy hxy,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩),
    Finset.card_erase_of_mem hx, hC.card_eq]; omega

/-- In a `k`-regular edge-regular graph, a clique of order `c` satisfies `c - 1 ≤ k`. -/
theorem IsRegularCliqueWith.sub_one_le_deg (hC : G.IsRegularCliqueWith C c e)
    (hG : G.IsEdgeRegularWith v k l) : c - 1 ≤ k := by
  obtain ⟨x, hx⟩ := hC.nonempty
  rw [← hC.card_neighborFinset_inter_eq_sub_one hx, ← hG.card_neighborFinset_eq x]
  exact Finset.card_le_card Finset.inter_subset_left

/-- For `x ∈ C` in a `(c, e)`-regular clique, `(G.neighborFinset x \ C).card = k - (c - 1)`. -/
theorem IsRegularCliqueWith.card_neighborFinset_sdiff_eq (hC : G.IsRegularCliqueWith C c e)
    (hG : G.IsEdgeRegularWith v k l) {x : V} (hx : x ∈ C) :
    (G.neighborFinset x \ C).card = k - (c - 1) := by
  have hadd := Finset.card_inter_add_card_sdiff (G.neighborFinset x) C
  rw [hC.card_neighborFinset_inter_eq_sub_one hx, hG.card_neighborFinset_eq x] at hadd; omega

/-- A regular clique of order `c` in a `(v, k, l)`-edge-regular graph satisfies `c ≤ v`. -/
theorem IsRegularCliqueWith.card_le_verts (hC : G.IsRegularCliqueWith C c e)
    (hG : G.IsEdgeRegularWith v k l) : c ≤ v := by
  rw [← hC.card_eq, ← hG.card_eq, ← Finset.card_univ]; exact Finset.card_le_univ C

/-- In a `(v, k, l)`-edge-regular graph, the complement of a `c`-clique has size `v - c`. -/
theorem IsRegularCliqueWith.card_univ_sdiff_eq (hC : G.IsRegularCliqueWith C c e)
    (hG : G.IsEdgeRegularWith v k l) : (Finset.univ \ C).card = v - c := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, hG.card_eq, hC.card_eq]

/-- Edge double counting between `C` and `V \ C` gives `c * (k + 1 - c) = (v - c) * e`. -/
theorem IsRegularCliqueWith.card_edgesBetween_compl_eq (hC : G.IsRegularCliqueWith C c e)
    (hG : G.IsEdgeRegularWith v k l) : c * (k + 1 - c) = (v - c) * e := by
  have hcpos := hC.card_pos
  have hcnt := Finset.card_mul_eq_card_mul G.Adj (s := C) (t := Finset.univ \ C)
    (m := k + 1 - c) (n := e)
    (fun x hx ↦ by
      rw [show (Finset.univ \ C).bipartiteAbove G.Adj x = G.neighborFinset x \ C by
          ext y; simp [Finset.mem_bipartiteAbove, and_comm],
        hC.card_neighborFinset_sdiff_eq hG hx]; omega)
    (fun y hy ↦ by
      rw [show C.bipartiteBelow G.Adj y = G.neighborFinset y ∩ C by
          ext x; simp [Finset.mem_bipartiteBelow, adj_comm, and_comm],
        hC.card_neighborFinset_inter_eq (Finset.mem_sdiff.mp hy).2])
  rwa [hC.card_eq, hC.card_univ_sdiff_eq hG] at hcnt

/-- In a `(v, k, l)`-edge-regular graph, any regular clique of order `c` satisfies `c - 2 ≤ l`. -/
theorem IsRegularCliqueWith.sub_two_le_edge_common (hC : G.IsRegularCliqueWith C c e)
    (hG : G.IsEdgeRegularWith v k l) : c - 2 ≤ l := by
  by_cases hc : 2 ≤ c
  · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by rw [hC.card_eq]; omega)
    have hle := Finset.card_le_card (Finset.inter_subset_left
      (s₁ := G.neighborFinset x ∩ G.neighborFinset y) (s₂ := C))
    rw [card_clique_neighborFinset_inter hC hx hy hxy,
      hG.card_neighborFinset_inter_eq (hC.isClique hx hy hxy)] at hle; exact hle
  · omega

/-- Distinct `x, y ∈ C` in a `(c, e)`-regular clique have `l + 2 - c` common neighbors off `C`. -/
theorem IsRegularCliqueWith.card_commonNeighbors_sdiff_eq (hC : G.IsRegularCliqueWith C c e)
    (hG : G.IsEdgeRegularWith v k l) {x y : V} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    ((G.neighborFinset x ∩ G.neighborFinset y) \ C).card = l + 2 - c := by
  have hc2 : 2 ≤ c := by rw [← hC.card_eq]; exact Finset.one_lt_card.mpr ⟨x, hx, y, hy, hxy⟩
  have hadd := Finset.card_inter_add_card_sdiff (G.neighborFinset x ∩ G.neighborFinset y) C
  rw [card_clique_neighborFinset_inter hC hx hy hxy,
    hG.card_neighborFinset_inter_eq (hC.isClique hx hy hxy)] at hadd; omega

/-- Counting `(y, u)` across `C.erase x` and `G.neighborFinset x \ C` gives the `l`-identity. -/
theorem IsRegularCliqueWith.sub_one_mul_edge_common_eq (hC : G.IsRegularCliqueWith C c e)
    (hG : G.IsEdgeRegularWith v k l) : (c - 1) * (l + 2 - c) = (k + 1 - c) * (e - 1) := by
  obtain ⟨x, hx⟩ := hC.nonempty; have hcpos := hC.card_pos
  have hcnt := Finset.card_mul_eq_card_mul G.Adj
    (s := C.erase x) (t := G.neighborFinset x \ C) (m := l + 2 - c) (n := e - 1)
    (fun y hy ↦ by
      rw [show (G.neighborFinset x \ C).bipartiteAbove G.Adj y =
          (G.neighborFinset x ∩ G.neighborFinset y) \ C by
          ext u; simp only [Finset.mem_bipartiteAbove, Finset.mem_sdiff, Finset.mem_inter,
            mem_neighborFinset]; tauto,
        hC.card_commonNeighbors_sdiff_eq hG hx (Finset.mem_erase.mp hy).2
          (Finset.mem_erase.mp hy).1.symm])
    (fun u hu ↦ by
      rw [show (C.erase x).bipartiteBelow G.Adj u = (G.neighborFinset u ∩ C).erase x by
          ext y; simp only [Finset.mem_bipartiteBelow, Finset.mem_erase, Finset.mem_inter,
            mem_neighborFinset, adj_comm]; tauto]
      rw [Finset.mem_sdiff, mem_neighborFinset] at hu
      rw [Finset.card_erase_of_mem
          (Finset.mem_inter.mpr ⟨(mem_neighborFinset G u x).mpr hu.1.symm, hx⟩),
        hC.card_neighborFinset_inter_eq hu.2])
  rw [Finset.card_erase_of_mem hx, hC.card_eq, hC.card_neighborFinset_sdiff_eq hG hx] at hcnt
  rwa [show k - (c - 1) = k + 1 - c by omega] at hcnt

/-- If `G ≠ ⊤`, any regular clique `C` omits at least one vertex. -/
theorem IsRegularCliqueWith.exists_notMem_of_ne_top (hC : G.IsRegularCliqueWith C c e)
    (htop : G ≠ ⊤) : ∃ x, x ∉ C := by
  by_contra h; push Not at h
  exact htop (isClique_univ.mp ((Set.eq_univ_iff_forall.mpr h) ▸ hC.isClique))

/-- If `G ≠ ⊤`, a regular clique of order `c` satisfies `c < v`. -/
theorem IsRegularCliqueWith.card_lt_verts_of_ne_top (hC : G.IsRegularCliqueWith C c e)
    (hG : G.IsEdgeRegularWith v k l) (htop : G ≠ ⊤) : c < v := by
  obtain ⟨x, hx⟩ := hC.exists_notMem_of_ne_top htop; rw [← hC.card_eq, ← hG.card_eq]
  exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun h ↦ hx (h ▸ Finset.mem_univ x))

/-- If `G ≠ ⊤`, a `(c, e)`-regular clique satisfies `e ≤ c`. -/
theorem IsRegularCliqueWith.le_card_of_ne_top (hC : G.IsRegularCliqueWith C c e)
    (htop : G ≠ ⊤) : e ≤ c :=
  let ⟨_, hx⟩ := hC.exists_notMem_of_ne_top htop; hC.le_card hx

/-- If `G ≠ ⊤`, a regular clique of order `c` satisfies `c ≤ k`. -/
theorem IsRegularCliqueWith.le_deg_of_ne_top (hC : G.IsRegularCliqueWith C c e)
    (hG : G.IsEdgeRegularWith v k l) (htop : G ≠ ⊤) : c ≤ k := by
  have hkpos := Nat.pos_of_mul_pos_left (a := c) <| by
    rw [hC.card_edgesBetween_compl_eq hG]
    exact Nat.mul_pos (Nat.sub_pos_of_lt (hC.card_lt_verts_of_ne_top hG htop)) hC.pos
  omega

/-- For a `1`-regular clique of order `c`, `v - c = c * (k + 1 - c)`. -/
theorem IsRegularCliqueWith.verts_sub_eq_of_eq_one (hC : G.IsRegularCliqueWith C c e)
    (hG : G.IsEdgeRegularWith v k l) (he : e = 1) : v - c = c * (k + 1 - c) := by
  have heq := hC.card_edgesBetween_compl_eq hG; rw [he, mul_one] at heq; exact heq.symm

/-- For a `1`-regular clique of order `c`, `v = c * (k + 2 - c)`. -/
theorem IsRegularCliqueWith.verts_eq_of_eq_one (hC : G.IsRegularCliqueWith C c e)
    (hG : G.IsEdgeRegularWith v k l) (he : e = 1) : v = c * (k + 2 - c) := by
  have hle := hC.card_le_verts hG; have hdeg := hC.sub_one_le_deg hG
  have hcpos := hC.card_pos; have hsub := hC.verts_sub_eq_of_eq_one hG he
  rw [show k + 2 - c = (k + 1 - c) + 1 by omega, mul_add, mul_one, ← hsub]; omega

/-- In a non-complete edge-regular graph, any `1`-regular clique has order `c ≥ 2`. -/
theorem IsRegularCliqueWith.two_le_of_eq_one_of_ne_top (hC : G.IsRegularCliqueWith C c e)
    (hG : G.IsEdgeRegularWith v k l) (he : e = 1) (htop : G ≠ ⊤) : 2 ≤ c := by
  by_contra hc; have hc1 : c = 1 := by have := hC.card_pos; omega
  have hv := hC.verts_eq_of_eq_one hG he; rw [hc1, one_mul] at hv
  have hk : k = Fintype.card V - 1 := by rw [hG.card_eq, hv]; omega
  apply htop; ext a b; exact ⟨fun hadj ↦ (top_adj a b).mpr hadj.ne,
    fun hne ↦ (G.degree_eq_card_sub_one a).mp (hk ▸ hG.degree_eq a) ((top_adj a b).mp hne)⟩

/-- In a non-complete `(v, k, l)`-edge-regular graph, a `1`-regular clique has order `l + 2`. -/
theorem IsRegularCliqueWith.card_eq_edge_common_add_two_of_eq_one_of_ne_top
    (hC : G.IsRegularCliqueWith C c e) (hG : G.IsEdgeRegularWith v k l)
    (he : e = 1) (htop : G ≠ ⊤) : c = l + 2 := by
  have hc2 := hC.two_le_of_eq_one_of_ne_top hG he htop; have hle := hC.sub_two_le_edge_common hG
  have hmul := hC.sub_one_mul_edge_common_eq hG; rw [he, Nat.sub_self, mul_zero] at hmul
  rcases Nat.mul_eq_zero.mp hmul with h | h <;> omega

/-- In a non-complete `(v, k, l)`-edge-regular graph, a `1`-regular `c`-clique has `l = c - 2`. -/
theorem IsRegularCliqueWith.edge_common_eq_of_eq_one_of_ne_top
    (hC : G.IsRegularCliqueWith C c e) (hG : G.IsEdgeRegularWith v k l)
    (he : e = 1) (htop : G ≠ ⊤) : l = c - 2 := by
  have := hC.card_eq_edge_common_add_two_of_eq_one_of_ne_top hG he htop; omega

end Finite

/- ### Non-vacuity and separation witnesses -/

/-- The complete graph on `Fin 3` is `(3, 2, 1)`-edge-regular. -/
theorem isEdgeRegularWith_top_fin_three : (⊤ : SimpleGraph (Fin 3)).IsEdgeRegularWith 3 2 1 :=
  ⟨rfl, by decide, IsRegularOfDegree.top,
    fun x y hxy ↦ by rw [card_commonNeighbors_top hxy.ne]; decide⟩

/-- The complete graph on `Fin 3` is strongly regular. -/
theorem isStronglyRegular_top_fin_three : (⊤ : SimpleGraph (Fin 3)).IsStronglyRegular :=
  ⟨3, 2, 1, 0, IsSRGWith.top⟩

/-- The star graph on `Fin 3` centered at `0` is not edge-regular. -/
theorem not_isEdgeRegular_starGraph_fin_three : ¬ (starGraph (0 : Fin 3)).IsEdgeRegular := by
  rintro ⟨_, k, _, _, _, hreg, _⟩; have h0 := hreg 0; have h1 := hreg 1
  rw [degree_starGraph_center, Fintype.card_fin] at h0
  rw [degree_starGraph_of_ne_center (by decide)] at h1; omega

private lemma isRegularOfDegree_cycleGraph_add_three (n : ℕ) :
    (cycleGraph (n + 3)).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le

/-- The $4$-cycle `cycleGraph 4` is `(4, 2, 0)`-edge-regular. -/
theorem isEdgeRegularWith_cycleGraph_four : (cycleGraph 4).IsEdgeRegularWith 4 2 0 :=
  ⟨rfl, by decide, isRegularOfDegree_cycleGraph_add_three 1, fun x y hxy ↦ by
    rw [← card_neighborFinset_inter_eq_card_commonNeighbors]; revert x y hxy; decide⟩

/-- The $4$-cycle `cycleGraph 4` is strongly regular with parameters `(4, 2, 0, 2)`. -/
theorem isSRGWith_cycleGraph_four : (cycleGraph 4).IsSRGWith 4 2 0 2 :=
  isEdgeRegularWith_cycleGraph_four.isSRGWith_iff.mpr fun x y hne hna ↦ by
    rw [← card_neighborFinset_inter_eq_card_commonNeighbors]; revert x y hne hna; decide

/-- The $6$-cycle `cycleGraph 6` is `(6, 2, 0)`-edge-regular. -/
theorem isEdgeRegularWith_cycleGraph_six : (cycleGraph 6).IsEdgeRegularWith 6 2 0 :=
  ⟨rfl, by decide, isRegularOfDegree_cycleGraph_add_three 3, fun x y hxy ↦ by
    rw [← card_neighborFinset_inter_eq_card_commonNeighbors]; revert x y hxy; decide⟩

/-- The $6$-cycle `cycleGraph 6` is edge-regular yet not strongly regular. -/
theorem not_isStronglyRegular_cycleGraph_six : ¬ (cycleGraph 6).IsStronglyRegular := by
  intro hsr; obtain ⟨μ, hμ⟩ := isEdgeRegularWith_cycleGraph_six.isStronglyRegular_iff.mp hsr
  have h02 := hμ (by decide : (0 : Fin 6) ≠ 2) (by decide)
  have h03 := hμ (by decide : (0 : Fin 6) ≠ 3) (by decide)
  rw [← card_neighborFinset_inter_eq_card_commonNeighbors] at h02 h03
  exact absurd (h02.trans h03.symm) (by decide)

/-- The edge `{0, 1}` is a `(2, 1)`-regular clique in `cycleGraph 4`. -/
theorem isRegularCliqueWith_cycleGraph_four : (cycleGraph 4).IsRegularCliqueWith {0, 1} 2 1 :=
  ⟨⟨fun x hx y hy hne ↦ by revert x hx y hy hne; decide, by decide, by decide,
    fun x hx ↦ by revert x hx; decide⟩, by decide⟩

/-- The singleton `{0}` in `cycleGraph 4` is a clique that is not a regular clique. -/
theorem not_isRegularClique_cycleGraph_four_singleton : ¬ (cycleGraph 4).IsRegularClique {0} := by
  rintro ⟨e, _, _, he, hreg⟩; have h2 := hreg 2 (by decide)
  have h0 : ((cycleGraph 4).neighborFinset 2 ∩ {0}).card = 0 := by decide
  omega

/-- `{{0, 1}, {2, 3}}` is a `(2, 1)`-regular clique spread in `cycleGraph 4`. -/
theorem isRegularCliqueSpreadWith_cycleGraph_four :
    (cycleGraph 4).IsRegularCliqueSpreadWith {{0, 1}, {2, 3}} 2 1 := by
  have h23 : (cycleGraph 4).IsRegularCliqueWith {2, 3} 2 1 :=
    ⟨⟨fun x hx y hy hne ↦ by revert x hx y hy hne; decide, by decide, by decide,
      fun x hx ↦ by revert x hx; decide⟩, by decide⟩
  have hmem : ∀ C ∈ ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))),
      (cycleGraph 4).IsRegularCliqueWith C 2 1 := by
    rintro C hC; simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl <;> first | exact isRegularCliqueWith_cycleGraph_four | exact h23
  refine ⟨⟨fun C hC ↦ ⟨(hmem C hC).isClique, (hmem C hC).nonempty⟩, ?_, fun x ↦ ?_⟩, hmem⟩
  · intro C₁ h₁ C₂ h₂ hne
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
      first | exact (hne rfl).elim | decide
  · fin_cases x <;> first
      | exact ⟨{0, 1}, by decide, by decide⟩ | exact ⟨{2, 3}, by decide, by decide⟩

/-- `{{0, 1}}` fails to cover `cycleGraph 4` and is not a clique spread. -/
theorem not_isCliqueSpread_cycleGraph_four_singleton :
    ¬ (cycleGraph 4).IsCliqueSpread {{0, 1}} := by
  rintro ⟨_, _, hcov⟩; obtain ⟨C, hC, h2⟩ := hcov 2
  rw [Finset.mem_singleton] at hC; subst hC; revert h2; decide

end SimpleGraph

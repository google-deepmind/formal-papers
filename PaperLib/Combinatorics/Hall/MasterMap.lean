module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Combinatorics.Hall.Finite

/-!
# Capacitated and $1$-to-$r$ Master Maps via Hall's Marriage Theorem

Given a simple graph `G : SimpleGraph V`, finite vertex sets `X Y : Finset V`, and a capacity
function `cap : V → ℕ`, a *capacitated master map* from `X` to `Y` is an assignment `m : V → V`
sending every `x ∈ X` to an adjacent vertex `m x ∈ Y` such that every `y ∈ Y` has fiber
`{x ∈ X | m x = y}` of cardinality at most `cap y`. Specializing `cap` to a constant `r : ℕ`
gives a *$1$-to-$r$ master map* (`SimpleGraph.IsOneToRMasterMap`), equivalently a bounded-fiber
assignment or (when `Disjoint X Y`) a bipartite subgraph `M ≤ G` between `X` and `Y` in which
every `x ∈ X` has degree `1` and every `y ∈ Y` has degree at most `r`.

By cloning each target vertex `y ∈ Y` into `Fin (cap y)` and applying Hall's marriage theorem
(`Finset.all_card_le_biUnion_card_iff_existsInjective'`), we prove that a capacitated master map
exists if and only if `#S ≤ ∑ y ∈ G.neighborsIn Y S, cap y` for every `S ⊆ X`, and specialize to
the uniform criterion `#S ≤ r * #(G.neighborsIn Y S)`. When this Hall condition fails, choosing a
minimum-cardinality violating subset `S ⊆ X` yields a *critical violation*: `S` is nonempty,
inclusion-minimal among Hall-violating subsets, and satisfies the strict reverse-expansion bound
`∑ y ∈ T, cap y < #(G.neighborsIn S T)` for every nonempty `T ⊆ G.neighborsIn Y S` — in particular
every neighbor `y ∈ G.neighborsIn Y S` has at least `cap y + 1` (uniformly, `r + 1`) neighbors in
`S`. This critical-violation dichotomy is the standard Hall engine behind discharging and
alternator arguments (Borodin–Kostochka–Woodall, Wu–Wang, Yu–Zhang–Liu).

## Main declarations

- `SimpleGraph.neighborsIn`: relative neighborhood of `S` inside `Y` (`neighborsIn_def`,
  `@[simp, grind =] mem_neighborsIn`, monotonicity, union distributivity, iso equivariance).
- `SimpleGraph.IsCapacitatedMasterMap`, `SimpleGraph.IsOneToRMasterMap`: capacitated and uniform
  `1`-to-`r` master map predicates (`_def`, `@[simp, grind =] _iff`, `Finset.filter` bridges,
  monotonicity, isomorphism invariance, `r = 0` boundary characterization).
- `SimpleGraph.exists_isCapacitatedMasterMap_iff_exists_bipartite_subgraph`,
  `SimpleGraph.exists_isOneToRMasterMap_iff_exists_bipartite_subgraph`: bipartite subgraph
  characterizations when `Disjoint X Y`.
- `SimpleGraph.exists_isCapacitatedMasterMap_iff_hall`,
  `SimpleGraph.exists_isCapacitatedMasterMap_of_hall`,
  `SimpleGraph.exists_isOneToRMasterMap_iff_hall`, `SimpleGraph.exists_isOneToRMasterMap_of_hall`:
  weighted and uniform Hall characterizations.
- `SimpleGraph.sum_cap_lt_card_neighborsIn_of_minimal_violation`,
  `SimpleGraph.mul_card_lt_card_neighborsIn_of_minimal_violation`: reverse-expansion bounds from
  inclusion-minimal violating sets.
- `SimpleGraph.exists_critical_violation_of_not_capacitated_hall`,
  `SimpleGraph.exists_isCapacitatedMasterMap_or_exists_critical_violation`,
  `SimpleGraph.exists_critical_violation_of_not_hall`,
  `SimpleGraph.exists_critical_violation_of_not_hall_card_filter`,
  `SimpleGraph.exists_isOneToRMasterMap_or_exists_critical_violation`,
  `SimpleGraph.exists_isOneToRMasterMap_or_exists_critical_violation_card_filter`: critical
  violation existence and master-map-or-critical-violation dichotomies.
- `SimpleGraph.masterMapStarGraph`: $K_{2,1}$ witness on `Fin 3` separating `r = 2` from `r = 1`
  with an explicit critical violation, plus `[Nontrivial V]` and `Fin 2` witnesses.
-/

@[expose] public section

namespace SimpleGraph

private lemma card_filter_eq_natCard {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card = Nat.card {x : α // x ∈ s ∧ p x} := by
  let e : ↥(s.filter p) ≃ {x : α // x ∈ s ∧ p x} :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
      invFun := fun ⟨x, hxs, hxp⟩ ↦ ⟨x, Finset.mem_filter.mpr ⟨hxs, hxp⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma sigma_fin_ext {α : Type*} {c : α → ℕ} {p q : Σ y : α, Fin (c y)}
    (h1 : p.1 = q.1) (h2 : p.2.val = q.2.val) : p = q := by
  rcases p with ⟨y₁, i₁⟩
  rcases q with ⟨y₂, i₂⟩
  dsimp only at h1 h2
  subst h1
  exact congrArg (Sigma.mk y₁) (Fin.ext h2)

private lemma sum_le_sum_of_subset_nat {α : Type*} {s t : Finset α} {f : α → ℕ}
    (h : s ⊆ t) : ∑ x ∈ s, f x ≤ ∑ x ∈ t, f x := by
  classical
  have hsd := Finset.sum_sdiff h (f := f)
  omega

private lemma map_iso_symm_map_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (s : Finset V) :
    (s.map e.toEquiv.toEmbedding).map e.symm.toEquiv.toEmbedding = s := by
  ext x
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
  exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ by rw [← h, e.symm_apply_apply]; exact ha,
    fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩

section NeighborsIn

variable {V : Type*}

/-- The relative neighborhood of a finite vertex set $S$ inside a finite target set $Y$ in a
simple graph $G$: the set of vertices $y \in Y$ adjacent to at least one vertex $x \in S$. -/
noncomputable def neighborsIn (G : SimpleGraph V) (Y S : Finset V) : Finset V := by
  classical
  exact Y.filter fun y ↦ ∃ x ∈ S, G.Adj x y

/-- Definitional characterization of `SimpleGraph.neighborsIn` as a filtered `Finset`. -/
theorem neighborsIn_def (G : SimpleGraph V) (Y S : Finset V)
    [DecidablePred fun y ↦ ∃ x ∈ S, G.Adj x y] :
    G.neighborsIn Y S = Y.filter fun y ↦ ∃ x ∈ S, G.Adj x y :=
  Finset.filter_congr_decidable _ _ _

/-- Membership characterization of `SimpleGraph.neighborsIn`. -/
@[simp, grind =]
theorem mem_neighborsIn {G : SimpleGraph V} {Y S : Finset V} {y : V} :
    y ∈ G.neighborsIn Y S ↔ y ∈ Y ∧ ∃ x ∈ S, G.Adj x y := by
  classical
  simp [neighborsIn_def]

/-- The relative neighborhood `G.neighborsIn Y S` is always a subset of `Y`. -/
theorem neighborsIn_subset (G : SimpleGraph V) (Y S : Finset V) : G.neighborsIn Y S ⊆ Y :=
  fun _ hy ↦ (mem_neighborsIn.mp hy).1

/-- Monotonicity of `SimpleGraph.neighborsIn` in the source set `S`. -/
theorem neighborsIn_mono_right {G : SimpleGraph V} {Y S₁ S₂ : Finset V} (hS : S₁ ⊆ S₂) :
    G.neighborsIn Y S₁ ⊆ G.neighborsIn Y S₂ := fun _ hy ↦ by
  obtain ⟨hyY, x, hx, hxy⟩ := mem_neighborsIn.mp hy
  exact mem_neighborsIn.mpr ⟨hyY, x, hS hx, hxy⟩

/-- Monotonicity of `SimpleGraph.neighborsIn` in the target set `Y`. -/
theorem neighborsIn_mono_left {G : SimpleGraph V} {Y₁ Y₂ S : Finset V} (hY : Y₁ ⊆ Y₂) :
    G.neighborsIn Y₁ S ⊆ G.neighborsIn Y₂ S := fun _ hy ↦ by
  obtain ⟨hyY, x, hx, hxy⟩ := mem_neighborsIn.mp hy
  exact mem_neighborsIn.mpr ⟨hY hyY, x, hx, hxy⟩

/-- Monotonicity of `SimpleGraph.neighborsIn` under adding edges to the graph. -/
theorem neighborsIn_mono_graph {H G : SimpleGraph V} (hHG : H ≤ G) (Y S : Finset V) :
    H.neighborsIn Y S ⊆ G.neighborsIn Y S := fun _ hy ↦ by
  obtain ⟨hyY, x, hx, hxy⟩ := mem_neighborsIn.mp hy
  exact mem_neighborsIn.mpr ⟨hyY, x, hx, hHG hxy⟩

/-- The relative neighborhood of the empty set is empty. -/
@[simp, grind =]
theorem neighborsIn_empty_right (G : SimpleGraph V) (Y : Finset V) : G.neighborsIn Y ∅ = ∅ := by
  ext y; simp

/-- The relative neighborhood inside the empty target set is empty. -/
@[simp, grind =]
theorem neighborsIn_empty_left (G : SimpleGraph V) (S : Finset V) : G.neighborsIn ∅ S = ∅ := by
  ext y; simp

/-- Relative neighborhoods distribute over binary unions of source sets. -/
theorem neighborsIn_union_right [DecidableEq V] (G : SimpleGraph V) (Y S₁ S₂ : Finset V) :
    G.neighborsIn Y (S₁ ∪ S₂) = G.neighborsIn Y S₁ ∪ G.neighborsIn Y S₂ := by
  ext y
  simp only [mem_neighborsIn, Finset.mem_union]
  exact ⟨fun ⟨hyY, x, hx, hxy⟩ ↦ hx.imp (fun h ↦ ⟨hyY, x, h, hxy⟩) (fun h ↦ ⟨hyY, x, h, hxy⟩),
    fun h ↦ h.elim (fun ⟨hyY, x, hx, hxy⟩ ↦ ⟨hyY, x, Or.inl hx, hxy⟩)
      (fun ⟨hyY, x, hx, hxy⟩ ↦ ⟨hyY, x, Or.inr hx, hxy⟩)⟩

/-- Equivariance of `SimpleGraph.neighborsIn` under a graph isomorphism `e : G ≃g H`. -/
theorem neighborsIn_map_iso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (Y S : Finset V) :
    H.neighborsIn (Y.map e.toEquiv.toEmbedding) (S.map e.toEquiv.toEmbedding) =
      (G.neighborsIn Y S).map e.toEquiv.toEmbedding := by
  ext w
  simp only [mem_neighborsIn, Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
  exact ⟨fun ⟨⟨y, hyY, hye⟩, ⟨_, ⟨x, hxS, rfl⟩, hxy⟩⟩ ↦
      ⟨y, ⟨hyY, x, hxS, e.map_rel_iff.mp (hye ▸ hxy)⟩, hye⟩,
    fun ⟨y, ⟨hyY, x, hxS, hxy⟩, hye⟩ ↦
      ⟨⟨y, hyY, hye⟩, ⟨e x, ⟨x, hxS, rfl⟩, hye ▸ e.map_rel_iff.mpr hxy⟩⟩⟩

/-- The cardinality of the neighbors of a single vertex `y` inside `S` equals the natural
cardinality of the subtype `{x : V // x ∈ S ∧ G.Adj x y}`. -/
theorem card_neighborsIn_singleton_eq_natCard (G : SimpleGraph V) (S : Finset V) (y : V) :
    (G.neighborsIn S {y}).card = Nat.card {x : V // x ∈ S ∧ G.Adj x y} := by
  classical
  have hEq : G.neighborsIn S {y} = S.filter fun x ↦ G.Adj x y := by
    ext x
    simp only [mem_neighborsIn, Finset.mem_singleton, exists_eq_left, Finset.mem_filter]
    exact and_congr_right fun _ ↦ G.adj_comm y x
  rw [hEq, card_filter_eq_natCard]

/-- Under a decidable adjacency predicate, `(G.neighborsIn S {y}).card` equals
`(S.filter fun x ↦ G.Adj x y).card`. -/
theorem card_neighborsIn_singleton_eq_card_filter (G : SimpleGraph V) (S : Finset V) (y : V)
    [DecidablePred fun x ↦ G.Adj x y] :
    (G.neighborsIn S {y}).card = (S.filter fun x ↦ G.Adj x y).card := by
  rw [card_neighborsIn_singleton_eq_natCard, card_filter_eq_natCard]

end NeighborsIn

section MasterMapDefs

variable {V : Type*}

/-- A *capacitated master map* for a simple graph $G$ from a finite source set $X$ into a finite
target set $Y$ with capacity function $\mathrm{cap} : V \to \mathbb{N}$ is an assignment
$m : V \to V$ sending every $x \in X$ to an adjacent vertex $m(x) \in Y$ such that each
$y \in Y$ receives at most $\mathrm{cap}(y)$ elements of $X$. -/
def IsCapacitatedMasterMap (G : SimpleGraph V) (X Y : Finset V) (cap : V → ℕ) (m : V → V) : Prop :=
  (∀ x ∈ X, m x ∈ Y ∧ G.Adj x (m x)) ∧ ∀ y ∈ Y, Nat.card {x : V // x ∈ X ∧ m x = y} ≤ cap y

/-- Definitional equality for `SimpleGraph.IsCapacitatedMasterMap`. -/
theorem isCapacitatedMasterMap_def (G : SimpleGraph V) (X Y : Finset V) (cap : V → ℕ) (m : V → V) :
    G.IsCapacitatedMasterMap X Y cap m =
      ((∀ x ∈ X, m x ∈ Y ∧ G.Adj x (m x)) ∧
        ∀ y ∈ Y, Nat.card {x : V // x ∈ X ∧ m x = y} ≤ cap y) := rfl

/-- Logical characterization of `SimpleGraph.IsCapacitatedMasterMap`. -/
@[simp, grind =]
theorem isCapacitatedMasterMap_iff (G : SimpleGraph V) (X Y : Finset V) (cap : V → ℕ) (m : V → V) :
    G.IsCapacitatedMasterMap X Y cap m ↔
      (∀ x ∈ X, m x ∈ Y ∧ G.Adj x (m x)) ∧
        ∀ y ∈ Y, Nat.card {x : V // x ∈ X ∧ m x = y} ≤ cap y := Iff.rfl

/-- Characterization of `SimpleGraph.IsCapacitatedMasterMap` in terms of `Finset.filter`
cardinalities when `V` has decidable equality. -/
theorem isCapacitatedMasterMap_iff_card_filter [DecidableEq V] (G : SimpleGraph V)
    (X Y : Finset V) (cap : V → ℕ) (m : V → V) :
    G.IsCapacitatedMasterMap X Y cap m ↔
      (∀ x ∈ X, m x ∈ Y ∧ G.Adj x (m x)) ∧ ∀ y ∈ Y, (X.filter fun x ↦ m x = y).card ≤ cap y := by
  simp only [isCapacitatedMasterMap_iff, card_filter_eq_natCard]

/-- Fiber-size bound in `Finset.filter` form for a capacitated master map. -/
theorem IsCapacitatedMasterMap.card_filter_le [DecidableEq V] {G : SimpleGraph V}
    {X Y : Finset V} {cap : V → ℕ} {m : V → V} (hm : G.IsCapacitatedMasterMap X Y cap m)
    {y : V} (hy : y ∈ Y) : (X.filter fun x ↦ m x = y).card ≤ cap y :=
  ((isCapacitatedMasterMap_iff_card_filter G X Y cap m).mp hm).2 y hy

/-- Increasing the capacity bound on `Y` preserves a capacitated master map. -/
theorem IsCapacitatedMasterMap.mono_cap {G : SimpleGraph V} {X Y : Finset V}
    {cap₁ cap₂ : V → ℕ} {m : V → V} (hm : G.IsCapacitatedMasterMap X Y cap₁ m)
    (hcap : ∀ y ∈ Y, cap₁ y ≤ cap₂ y) : G.IsCapacitatedMasterMap X Y cap₂ m :=
  ⟨hm.1, fun y hy ↦ (hm.2 y hy).trans (hcap y hy)⟩

/-- Shrinking the source set `X` preserves a capacitated master map. -/
theorem IsCapacitatedMasterMap.mono_left {G : SimpleGraph V} {X' X Y : Finset V}
    {cap : V → ℕ} {m : V → V} (hm : G.IsCapacitatedMasterMap X Y cap m) (hX : X' ⊆ X) :
    G.IsCapacitatedMasterMap X' Y cap m := by
  classical
  refine ⟨fun x hx ↦ hm.1 x (hX hx), fun y hy ↦ ?_⟩
  rw [← card_filter_eq_natCard]
  exact (Finset.card_le_card (Finset.filter_subset_filter _ hX)).trans
    ((card_filter_eq_natCard X _).trans_le (hm.2 y hy))

/-- Enlarging the target set `Y` preserves a capacitated master map (vertices outside the original
`Y` have empty fiber). -/
theorem IsCapacitatedMasterMap.mono_right {G : SimpleGraph V} {X Y Y' : Finset V}
    {cap : V → ℕ} {m : V → V} (hm : G.IsCapacitatedMasterMap X Y cap m) (hY : Y ⊆ Y') :
    G.IsCapacitatedMasterMap X Y' cap m := by
  classical
  refine ⟨fun x hx ↦ ⟨hY (hm.1 x hx).1, (hm.1 x hx).2⟩, fun y _ ↦ ?_⟩
  by_cases hy : y ∈ Y
  · exact hm.2 y hy
  · rw [← card_filter_eq_natCard]
    have hempty : X.filter (fun x ↦ m x = y) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun x hx hmx ↦ hy (hmx ▸ (hm.1 x hx).1)
    rw [hempty, Finset.card_empty]; exact Nat.zero_le _

/-- Adding edges to the graph preserves a capacitated master map. -/
theorem IsCapacitatedMasterMap.mono_graph {H G : SimpleGraph V} {X Y : Finset V}
    {cap : V → ℕ} {m : V → V} (hm : H.IsCapacitatedMasterMap X Y cap m) (hHG : H ≤ G) :
    G.IsCapacitatedMasterMap X Y cap m :=
  ⟨fun x hx ↦ ⟨(hm.1 x hx).1, hHG (hm.1 x hx).2⟩, hm.2⟩

/-- Transport of a capacitated master map along a graph isomorphism `e : G ≃g H`. -/
theorem IsCapacitatedMasterMap.map_iso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {X Y : Finset V} {cap : V → ℕ} {m : V → V}
    (hm : G.IsCapacitatedMasterMap X Y cap m) :
    H.IsCapacitatedMasterMap (X.map e.toEquiv.toEmbedding) (Y.map e.toEquiv.toEmbedding)
      (cap ∘ e.symm) (fun w ↦ e (m (e.symm w))) := by
  refine ⟨?_, ?_⟩
  · intro w hw
    obtain ⟨x, hxX, rfl⟩ := Finset.mem_map.mp hw
    have hx := hm.1 x hxX
    refine ⟨Finset.mem_map.mpr ⟨m x, hx.1, by simp⟩, ?_⟩
    simpa only [Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv, RelIso.symm_apply_apply] using
      e.map_rel_iff.mpr hx.2
  · intro w hw
    obtain ⟨y, hyY, rfl⟩ := Finset.mem_map.mp hw
    let eqv : {u : W // u ∈ X.map e.toEquiv.toEmbedding ∧
        e (m (e.symm u)) = e.toEquiv.toEmbedding y} ≃ {x : V // x ∈ X ∧ m x = y} :=
      { toFun := fun ⟨u, hu, hmu⟩ ↦
          ⟨e.symm u, by obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hu; simpa using hx,
            e.injective (by simpa using hmu)⟩
        invFun := fun ⟨x, hx, hmx⟩ ↦ ⟨e x, Finset.mem_map.mpr ⟨x, hx, rfl⟩, by simp [hmx]⟩
        left_inv := fun ⟨u, _, _⟩ ↦ Subtype.ext (e.apply_symm_apply u)
        right_inv := fun ⟨x, _, _⟩ ↦ Subtype.ext (e.symm_apply_apply x) }
    rw [Nat.card_congr eqv]; simpa using hm.2 y hyY

/-- Existence of a capacitated master map is invariant under graph isomorphism. -/
theorem exists_isCapacitatedMasterMap_congr_iso {W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (X Y : Finset V) (cap : V → ℕ) :
    (∃ m, G.IsCapacitatedMasterMap X Y cap m) ↔
      ∃ m, H.IsCapacitatedMasterMap (X.map e.toEquiv.toEmbedding) (Y.map e.toEquiv.toEmbedding)
        (cap ∘ e.symm) m := by
  constructor
  · rintro ⟨m, hm⟩; exact ⟨_, hm.map_iso e⟩
  · rintro ⟨m, hm⟩
    have hm' := hm.map_iso e.symm
    have hcap : (cap ∘ e.symm) ∘ e.symm.symm = cap := by funext v; simp
    rw [map_iso_symm_map_eq e X, map_iso_symm_map_eq e Y, hcap] at hm'
    exact ⟨_, hm'⟩

/-- Every function is a capacitated master map from the empty source set `∅`. -/
theorem isCapacitatedMasterMap_empty_left (G : SimpleGraph V) (Y : Finset V) (cap : V → ℕ)
    (m : V → V) : G.IsCapacitatedMasterMap ∅ Y cap m := by
  refine ⟨fun x hx ↦ (Finset.notMem_empty x hx).elim, fun y _ ↦ ?_⟩
  have : IsEmpty {x : V // x ∈ (∅ : Finset V) ∧ m x = y} :=
    ⟨fun ⟨x, hx, _⟩ ↦ Finset.notMem_empty x hx⟩
  simp

/-- A *$1$-to-$r$ master map* for a simple graph $G$ from a finite source set $X$ into a finite
target set $Y$ is an assignment $m : V \to V$ sending every $x \in X$ to an adjacent vertex
$m(x) \in Y$ such that each $y \in Y$ receives at most $r$ elements of $X$. -/
def IsOneToRMasterMap (G : SimpleGraph V) (X Y : Finset V) (r : ℕ) (m : V → V) : Prop :=
  G.IsCapacitatedMasterMap X Y (fun _ ↦ r) m

/-- Definitional equality for `SimpleGraph.IsOneToRMasterMap`. -/
theorem isOneToRMasterMap_def (G : SimpleGraph V) (X Y : Finset V) (r : ℕ) (m : V → V) :
    G.IsOneToRMasterMap X Y r m = G.IsCapacitatedMasterMap X Y (fun _ ↦ r) m := rfl

/-- Logical characterization of `SimpleGraph.IsOneToRMasterMap`. -/
@[simp, grind =]
theorem isOneToRMasterMap_iff (G : SimpleGraph V) (X Y : Finset V) (r : ℕ) (m : V → V) :
    G.IsOneToRMasterMap X Y r m ↔
      (∀ x ∈ X, m x ∈ Y ∧ G.Adj x (m x)) ∧
        ∀ y ∈ Y, Nat.card {x : V // x ∈ X ∧ m x = y} ≤ r := Iff.rfl

/-- Characterization of `SimpleGraph.IsOneToRMasterMap` in terms of `Finset.filter`
cardinalities when `V` has decidable equality. -/
theorem isOneToRMasterMap_iff_card_filter [DecidableEq V] (G : SimpleGraph V) (X Y : Finset V)
    (r : ℕ) (m : V → V) :
    G.IsOneToRMasterMap X Y r m ↔
      (∀ x ∈ X, m x ∈ Y ∧ G.Adj x (m x)) ∧ ∀ y ∈ Y, (X.filter fun x ↦ m x = y).card ≤ r :=
  isCapacitatedMasterMap_iff_card_filter G X Y (fun _ ↦ r) m

/-- Fiber-size bound in `Finset.filter` form for a `1`-to-`r` master map. -/
theorem card_filter_le_of_isOneToRMasterMap [DecidableEq V] {G : SimpleGraph V} {X Y : Finset V}
    {r : ℕ} {m : V → V} (hm : G.IsOneToRMasterMap X Y r m) {y : V} (hy : y ∈ Y) :
    (X.filter fun x ↦ m x = y).card ≤ r :=
  IsCapacitatedMasterMap.card_filter_le hm hy

/-- Monotonicity of `SimpleGraph.IsOneToRMasterMap` in the capacity parameter `r`. -/
theorem IsOneToRMasterMap.mono_r {G : SimpleGraph V} {X Y : Finset V} {r₁ r₂ : ℕ} {m : V → V}
    (hm : G.IsOneToRMasterMap X Y r₁ m) (hr : r₁ ≤ r₂) : G.IsOneToRMasterMap X Y r₂ m :=
  IsCapacitatedMasterMap.mono_cap hm fun _ _ ↦ hr

/-- Shrinking the source set `X` preserves a `1`-to-`r` master map. -/
theorem IsOneToRMasterMap.mono_left {G : SimpleGraph V} {X' X Y : Finset V} {r : ℕ} {m : V → V}
    (hm : G.IsOneToRMasterMap X Y r m) (hX : X' ⊆ X) : G.IsOneToRMasterMap X' Y r m :=
  IsCapacitatedMasterMap.mono_left hm hX

/-- Enlarging the target set `Y` preserves a `1`-to-`r` master map. -/
theorem IsOneToRMasterMap.mono_right {G : SimpleGraph V} {X Y Y' : Finset V} {r : ℕ} {m : V → V}
    (hm : G.IsOneToRMasterMap X Y r m) (hY : Y ⊆ Y') : G.IsOneToRMasterMap X Y' r m :=
  IsCapacitatedMasterMap.mono_right hm hY

/-- Adding edges to the graph preserves a `1`-to-`r` master map. -/
theorem IsOneToRMasterMap.mono_graph {H G : SimpleGraph V} {X Y : Finset V} {r : ℕ} {m : V → V}
    (hm : H.IsOneToRMasterMap X Y r m) (hHG : H ≤ G) : G.IsOneToRMasterMap X Y r m :=
  IsCapacitatedMasterMap.mono_graph hm hHG

/-- Transport of a `1`-to-`r` master map along a graph isomorphism `e : G ≃g H`. -/
theorem IsOneToRMasterMap.map_iso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {X Y : Finset V} {r : ℕ} {m : V → V} (hm : G.IsOneToRMasterMap X Y r m) :
    H.IsOneToRMasterMap (X.map e.toEquiv.toEmbedding) (Y.map e.toEquiv.toEmbedding) r
      (fun w ↦ e (m (e.symm w))) :=
  IsCapacitatedMasterMap.map_iso e hm

/-- Existence of a `1`-to-`r` master map is invariant under graph isomorphism. -/
theorem exists_isOneToRMasterMap_congr_iso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (X Y : Finset V) (r : ℕ) :
    (∃ m, G.IsOneToRMasterMap X Y r m) ↔
      ∃ m, H.IsOneToRMasterMap (X.map e.toEquiv.toEmbedding) (Y.map e.toEquiv.toEmbedding) r m :=
  exists_isCapacitatedMasterMap_congr_iso e X Y (fun _ ↦ r)

/-- Every function is a `1`-to-`r` master map from the empty source set `∅`. -/
theorem isOneToRMasterMap_empty_left (G : SimpleGraph V) (Y : Finset V) (r : ℕ) (m : V → V) :
    G.IsOneToRMasterMap ∅ Y r m :=
  isCapacitatedMasterMap_empty_left G Y (fun _ ↦ r) m

/-- Boundary case $r = 0$: a `1`-to-`0` master map exists if and only if $X = \emptyset$. -/
theorem exists_isOneToRMasterMap_zero_iff (G : SimpleGraph V) (X Y : Finset V) :
    (∃ m, G.IsOneToRMasterMap X Y 0 m) ↔ X = ∅ := by
  classical
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun h ↦ h ▸ ⟨id, isOneToRMasterMap_empty_left G Y 0 id⟩⟩
  by_contra hne
  obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.mp hne
  have hle := card_filter_le_of_isOneToRMasterMap hm (hm.1 x hx).1
  have hpos : 0 < (X.filter fun u ↦ m u = m x).card :=
    Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  omega

end MasterMapDefs

section BipartiteSubgraph

variable {V : Type*}

/-- Bipartite subgraph characterization of capacitated master maps: when $X$ and $Y$ are disjoint,
a capacitated master map from $X$ to $Y$ with capacity $\mathrm{cap}$ exists if and only if $G$
contains a bipartite subgraph $M \le G$ between $X$ and $Y$ in which every $x \in X$ has degree
$1$ and every $y \in Y$ has degree at most $\mathrm{cap}(y)$. -/
theorem exists_isCapacitatedMasterMap_iff_exists_bipartite_subgraph {G : SimpleGraph V}
    {X Y : Finset V} {cap : V → ℕ} (hdisj : Disjoint X Y) :
    (∃ m, G.IsCapacitatedMasterMap X Y cap m) ↔
      ∃ M : SimpleGraph V, M ≤ G ∧
        (∀ u v, M.Adj u v → (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X)) ∧
        (∀ x ∈ X, Nat.card (M.neighborSet x) = 1) ∧
        (∀ y ∈ Y, Nat.card (M.neighborSet y) ≤ cap y) := by
  classical
  constructor
  · rintro ⟨m, hm⟩
    let M : SimpleGraph V :=
      { Adj := fun u v ↦ (u ∈ X ∧ v = m u) ∨ (v ∈ X ∧ u = m v)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun u h ↦ by
          rcases h with ⟨hu, heq⟩ | ⟨hu, heq⟩ <;> exact G.ne_of_adj (hm.1 u hu).2 heq⟩ }
    refine ⟨M, ?_, ?_, ?_, ?_⟩
    · rintro u v (⟨hu, rfl⟩ | ⟨hv, rfl⟩)
      · exact (hm.1 u hu).2
      · exact (hm.1 v hv).2.symm
    · rintro u v (⟨hu, rfl⟩ | ⟨hv, rfl⟩)
      · exact Or.inl ⟨hu, (hm.1 u hu).1⟩
      · exact Or.inr ⟨(hm.1 v hv).1, hv⟩
    · intro x hx
      have hxY : x ∉ Y := Finset.disjoint_left.mp hdisj hx
      let eqv : M.neighborSet x ≃ Unit :=
        { toFun := fun _ ↦ ()
          invFun := fun _ ↦ ⟨m x, Or.inl ⟨hx, rfl⟩⟩
          left_inv := fun ⟨_, hv⟩ ↦ by
            apply Subtype.ext
            rcases hv with ⟨_, rfl⟩ | ⟨hvX, hmv⟩
            · rfl
            · exact (hxY (hmv ▸ (hm.1 _ hvX).1)).elim
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr eqv, Nat.card_unique]
    · intro y hy
      have hyX : y ∉ X := Finset.disjoint_right.mp hdisj hy
      let eqv : M.neighborSet y ≃ {x : V // x ∈ X ∧ m x = y} :=
        { toFun := fun ⟨x, hx⟩ ↦
            ⟨x, by
              rcases hx with ⟨hy', _⟩ | ⟨hxX, hmx⟩
              · exact (hyX hy').elim
              · exact ⟨hxX, hmx.symm⟩⟩
          invFun := fun ⟨x, hxX, hmx⟩ ↦ ⟨x, Or.inr ⟨hxX, hmx.symm⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr eqv]
      exact hm.2 y hy
  · rintro ⟨M, hMG, hbip, hdegX, hdegY⟩
    have hex : ∀ x ∈ X, ∃ y, M.Adj x y := by
      intro x hx
      by_contra hno
      push Not at hno
      have : IsEmpty (M.neighborSet x) := ⟨fun ⟨y, hy⟩ ↦ hno y hy⟩
      have h1 := hdegX x hx
      simp at h1
    let m : V → V := fun x ↦ if hx : x ∈ X then (hex x hx).choose else x
    have hm_adj : ∀ x ∈ X, M.Adj x (m x) := fun x hx ↦ by
      simpa only [m, hx, ↓reduceDIte] using (hex x hx).choose_spec
    refine ⟨m, ?_, ?_⟩
    · intro x hx
      have hadj := hm_adj x hx
      have hxY : x ∉ Y := Finset.disjoint_left.mp hdisj hx
      rcases hbip x (m x) hadj with ⟨_, hmy⟩ | ⟨hx', _⟩
      · exact ⟨hmy, hMG hadj⟩
      · exact (hxY hx').elim
    · intro y hy
      have hyX : y ∉ X := Finset.disjoint_right.mp hdisj hy
      have hsub : M.neighborSet y ⊆ (X : Set V) := fun x hx ↦ by
        rcases hbip y x hx with ⟨hy', _⟩ | ⟨_, hxX⟩
        · exact (hyX hy').elim
        · exact hxX
      have hfin : Finite (M.neighborSet y) :=
        Set.Finite.to_subtype (X.finite_toSet.subset hsub)
      let f : {x : V // x ∈ X ∧ m x = y} → M.neighborSet y :=
        fun ⟨x, hxX, hmx⟩ ↦ ⟨x, (hmx ▸ hm_adj x hxX).symm⟩
      have hf : Function.Injective f := fun _ _ hab ↦
        Subtype.ext (congrArg (fun p : M.neighborSet y ↦ p.val) hab)
      exact (Nat.card_le_card_of_injective f hf).trans (hdegY y hy)

/-- Bipartite subgraph characterization of `1`-to-`r` master maps: when $X$ and $Y$ are disjoint,
a `1`-to-`r` master map from $X$ to $Y$ exists if and only if $G$ contains a bipartite subgraph
$M \le G$ between $X$ and $Y$ in which every $x \in X$ has degree $1$ and every $y \in Y$ has
degree at most $r$. -/
theorem exists_isOneToRMasterMap_iff_exists_bipartite_subgraph {G : SimpleGraph V}
    {X Y : Finset V} {r : ℕ} (hdisj : Disjoint X Y) :
    (∃ m, G.IsOneToRMasterMap X Y r m) ↔
      ∃ M : SimpleGraph V, M ≤ G ∧
        (∀ u v, M.Adj u v → (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X)) ∧
        (∀ x ∈ X, Nat.card (M.neighborSet x) = 1) ∧
        (∀ y ∈ Y, Nat.card (M.neighborSet y) ≤ r) :=
  exists_isCapacitatedMasterMap_iff_exists_bipartite_subgraph hdisj

end BipartiteSubgraph

section HallCharacterization

variable {V : Type*}

/-- Hall's theorem for capacitated master maps: a capacitated master map from $X$ to $Y$ with
capacity function $\mathrm{cap} : V \to \mathbb{N}$ exists if and only if
$|S| \le \sum_{y \in N_G(S) \cap Y} \mathrm{cap}(y)$ for every subset $S \subseteq X$. -/
theorem exists_isCapacitatedMasterMap_iff_hall (G : SimpleGraph V) (X Y : Finset V)
    (cap : V → ℕ) :
    (∃ m, G.IsCapacitatedMasterMap X Y cap m) ↔
      ∀ S ⊆ X, S.card ≤ ∑ y ∈ G.neighborsIn Y S, cap y := by
  classical
  let t : ↥X → Finset (Σ y : V, Fin (cap y)) := fun x ↦
    (G.neighborsIn Y {x.val}).sigma fun y ↦ (Finset.univ : Finset (Fin (cap y)))
  have hbi : ∀ U : Finset ↥X,
      U.biUnion t = (G.neighborsIn Y (U.image Subtype.val)).sigma
        fun y ↦ (Finset.univ : Finset (Fin (cap y))) := by
    intro U
    ext ⟨y, i⟩
    simp only [t, Finset.mem_biUnion, Finset.mem_sigma, Finset.mem_univ, and_true,
      mem_neighborsIn, Finset.mem_singleton, exists_eq_left, Finset.mem_image]
    constructor
    · rintro ⟨x, hxU, hyY, hxy⟩; exact ⟨hyY, x.val, ⟨x, hxU, rfl⟩, hxy⟩
    · rintro ⟨hyY, _, ⟨x, hxU, rfl⟩, hxy⟩; exact ⟨x, hxU, hyY, hxy⟩
  have hcard_sigma : ∀ S : Finset V,
      ((G.neighborsIn Y S).sigma fun y ↦ (Finset.univ : Finset (Fin (cap y)))).card =
        ∑ y ∈ G.neighborsIn Y S, cap y := fun S ↦ by
    simp only [Finset.card_sigma, Finset.card_univ, Fintype.card_fin]
  have hEquiv : (∃ m, G.IsCapacitatedMasterMap X Y cap m) ↔
      ∃ f : ↥X → (Σ y : V, Fin (cap y)), Function.Injective f ∧ ∀ x, f x ∈ t x := by
    constructor
    · rintro ⟨m, hm⟩
      let fib : V → Finset V := fun y ↦ X.filter fun x ↦ m x = y
      have hfib_le : ∀ y ∈ Y, (fib y).card ≤ cap y := fun y hy ↦
        (card_filter_eq_natCard X (fun x ↦ m x = y)).trans_le (hm.2 y hy)
      let emb : ∀ y, ↥(fib y) ≃ Fin (fib y).card := fun y ↦ (fib y).equivFin
      let f : ↥X → (Σ y : V, Fin (cap y)) := fun x ↦
        ⟨m x.val, Fin.castLE (hfib_le (m x.val) (hm.1 x.val x.property).1)
          (emb (m x.val) ⟨x.val, Finset.mem_filter.mpr ⟨x.property, rfl⟩⟩)⟩
      refine ⟨f, ?_, ?_⟩
      · intro x₁ x₂ h
        have hmEq : m x₁.val = m x₂.val := congrArg Sigma.fst h
        have hval : (emb (m x₁.val) ⟨x₁.val, Finset.mem_filter.mpr ⟨x₁.property, rfl⟩⟩).val =
            (emb (m x₂.val) ⟨x₂.val, Finset.mem_filter.mpr ⟨x₂.property, rfl⟩⟩).val :=
          congrArg (fun p : Σ y : V, Fin (cap y) ↦ p.2.val) h
        have hAux : ∀ (y₁ y₂ : V), y₁ = y₂ → ∀ (u : ↥(fib y₁)) (v : ↥(fib y₂)),
            (emb y₁ u).val = (emb y₂ v).val → u.val = v.val := by
          rintro y _ rfl u v huv
          exact congrArg (fun p : ↥(fib y) ↦ p.val) ((emb y).injective (Fin.ext huv))
        exact Subtype.ext (hAux (m x₁.val) (m x₂.val) hmEq _ _ hval)
      · intro x
        simp only [t, f, Finset.mem_sigma, Finset.mem_univ, and_true, mem_neighborsIn,
          Finset.mem_singleton, exists_eq_left]
        exact hm.1 x.val x.property
    · rintro ⟨f, hf, hmem⟩
      let m : V → V := fun x ↦ if hx : x ∈ X then (f ⟨x, hx⟩).1 else x
      refine ⟨m, ?_, ?_⟩
      · intro x hx
        have hx' := hmem ⟨x, hx⟩
        simp only [t, Finset.mem_sigma, Finset.mem_univ, and_true, mem_neighborsIn,
          Finset.mem_singleton, exists_eq_left] at hx'
        simpa only [m, hx, ↓reduceDIte] using hx'
      · intro y _
        let g : {x : V // x ∈ X ∧ m x = y} → Fin (cap y) := fun ⟨x, hxX, hmx⟩ ↦
          have hfx : (f ⟨x, hxX⟩).1 = y := by simpa only [m, hxX, ↓reduceDIte] using hmx
          ⟨(f ⟨x, hxX⟩).2.val, hfx ▸ (f ⟨x, hxX⟩).2.isLt⟩
        have hg : Function.Injective g := by
          rintro ⟨x₁, hx₁, hmx₁⟩ ⟨x₂, hx₂, hmx₂⟩ heq
          have hfx₁ : (f ⟨x₁, hx₁⟩).1 = y := by simpa only [m, hx₁, ↓reduceDIte] using hmx₁
          have hfx₂ : (f ⟨x₂, hx₂⟩).1 = y := by simpa only [m, hx₂, ↓reduceDIte] using hmx₂
          have hEqSigma : f ⟨x₁, hx₁⟩ = f ⟨x₂, hx₂⟩ :=
            sigma_fin_ext (hfx₁.trans hfx₂.symm) (congrArg Fin.val heq)
          exact Subtype.ext (congrArg (fun p : ↥X ↦ p.val) (hf hEqSigma))
        simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
          Nat.card_le_card_of_injective g hg
  rw [hEquiv, ← Finset.all_card_le_biUnion_card_iff_existsInjective' t]
  constructor
  · intro h S hSX
    let U : Finset ↥X := X.attach.filter fun x ↦ x.val ∈ S
    have hImg : U.image Subtype.val = S := by
      ext x
      simp only [U, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
        Subtype.exists]
      exact ⟨fun ⟨_, _, haS, hax⟩ ↦ hax ▸ haS, fun hxS ↦ ⟨x, hSX hxS, hxS, rfl⟩⟩
    have hUcard : U.card = S.card := by
      rw [← hImg, Finset.card_image_of_injective U Subtype.val_injective]
    have hU := h U
    rw [hbi U, hImg, hcard_sigma, hUcard] at hU
    exact hU
  · intro h U
    have hsub : U.image Subtype.val ⊆ X := fun x hx ↦ by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      exact u.property
    rw [hbi U, hcard_sigma, ← Finset.card_image_of_injective U Subtype.val_injective]
    exact h (U.image Subtype.val) hsub

/-- Sufficient Hall condition for the existence of a capacitated master map. -/
theorem exists_isCapacitatedMasterMap_of_hall {G : SimpleGraph V} {X Y : Finset V}
    {cap : V → ℕ} (h : ∀ S ⊆ X, S.card ≤ ∑ y ∈ G.neighborsIn Y S, cap y) :
    ∃ m, G.IsCapacitatedMasterMap X Y cap m :=
  (exists_isCapacitatedMasterMap_iff_hall G X Y cap).mpr h

/-- Hall's theorem for `1`-to-`r` master maps: a `1`-to-`r` master map from $X$ to $Y$ exists if
and only if $|S| \le r \cdot |N_G(S) \cap Y|$ for every subset $S \subseteq X$. -/
theorem exists_isOneToRMasterMap_iff_hall (G : SimpleGraph V) (X Y : Finset V) (r : ℕ) :
    (∃ m, G.IsOneToRMasterMap X Y r m) ↔
      ∀ S ⊆ X, S.card ≤ r * (G.neighborsIn Y S).card := by
  simpa only [IsOneToRMasterMap, Finset.sum_const, Nat.nsmul_eq_mul, mul_comm] using
    exists_isCapacitatedMasterMap_iff_hall G X Y (fun _ ↦ r)

/-- Sufficient Hall condition for the existence of a `1`-to-`r` master map. -/
theorem exists_isOneToRMasterMap_of_hall {G : SimpleGraph V} {X Y : Finset V} {r : ℕ}
    (h : ∀ S ⊆ X, S.card ≤ r * (G.neighborsIn Y S).card) :
    ∃ m, G.IsOneToRMasterMap X Y r m :=
  (exists_isOneToRMasterMap_iff_hall G X Y r).mpr h

end HallCharacterization

section CriticalViolations

variable {V : Type*}

/-- Reverse expansion from an inclusion-minimal capacitated Hall violation: if $S$ satisfies
$\sum_{y \in N_G(S) \cap Y} \mathrm{cap}(y) < |S|$ and every proper subset $S' \subsetneq S$
satisfies the capacitated Hall bound, then for every nonempty $T \subseteq N_G(S) \cap Y$,
$\sum_{y \in T} \mathrm{cap}(y) < |N_G(T) \cap S|$. -/
theorem sum_cap_lt_card_neighborsIn_of_minimal_violation {G : SimpleGraph V}
    {Y S T : Finset V} {cap : V → ℕ}
    (hviol : ∑ y ∈ G.neighborsIn Y S, cap y < S.card)
    (hmin : ∀ S' ⊂ S, S'.card ≤ ∑ y ∈ G.neighborsIn Y S', cap y)
    (hTsub : T ⊆ G.neighborsIn Y S) (hTne : T.Nonempty) :
    ∑ y ∈ T, cap y < (G.neighborsIn S T).card := by
  classical
  let S' : Finset V := S \ G.neighborsIn S T
  have hAS : G.neighborsIn S T ⊆ S := neighborsIn_subset G S T
  have hAne : (G.neighborsIn S T).Nonempty := by
    obtain ⟨y, hyT⟩ := hTne
    obtain ⟨_, x, hxS, hxy⟩ := mem_neighborsIn.mp (hTsub hyT)
    exact ⟨x, mem_neighborsIn.mpr ⟨hxS, y, hyT, hxy.symm⟩⟩
  have hS'ss : S' ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq ↦ by
    obtain ⟨x, hxA⟩ := hAne
    have hxS : x ∈ S := hAS hxA
    rw [← heq] at hxS
    exact (Finset.mem_sdiff.mp hxS).2 hxA⟩
  have hNsub : G.neighborsIn Y S' ⊆ G.neighborsIn Y S \ T := fun y hy ↦ by
    refine Finset.mem_sdiff.mpr ⟨neighborsIn_mono_right Finset.sdiff_subset hy, fun hyT ↦ ?_⟩
    obtain ⟨_, x, hxS', hxy⟩ := mem_neighborsIn.mp hy
    have hx := Finset.mem_sdiff.mp hxS'
    exact hx.2 (mem_neighborsIn.mpr ⟨hx.1, y, hyT, hxy.symm⟩)
  have hsum1 := sum_le_sum_of_subset_nat (f := cap) hNsub
  have hsum2 := Finset.sum_sdiff (f := cap) hTsub
  have hS'le : S'.card ≤ ∑ z ∈ G.neighborsIn Y S', cap z := hmin S' hS'ss
  have hcard : S'.card + (G.neighborsIn S T).card = S.card :=
    Finset.card_sdiff_add_card_eq_card hAS
  omega

/-- Pointwise degree lower bound for a minimal capacitated Hall violation: every vertex
$y \in N_G(S) \cap Y$ has at least $\mathrm{cap}(y) + 1$ neighbors in $S$. -/
theorem cap_add_one_le_natCard_of_minimal_violation {G : SimpleGraph V} {Y S : Finset V}
    {cap : V → ℕ} (hviol : ∑ y ∈ G.neighborsIn Y S, cap y < S.card)
    (hmin : ∀ S' ⊂ S, S'.card ≤ ∑ y ∈ G.neighborsIn Y S', cap y)
    {y : V} (hy : y ∈ G.neighborsIn Y S) :
    cap y + 1 ≤ Nat.card {x : V // x ∈ S ∧ G.Adj x y} := by
  have hlt := sum_cap_lt_card_neighborsIn_of_minimal_violation hviol hmin
    (Finset.singleton_subset_iff.mpr hy) (Finset.singleton_nonempty y)
  rw [Finset.sum_singleton, card_neighborsIn_singleton_eq_natCard] at hlt
  exact hlt

/-- `Finset.filter` form of `SimpleGraph.cap_add_one_le_natCard_of_minimal_violation`. -/
theorem cap_add_one_le_card_filter_of_minimal_violation {G : SimpleGraph V} {Y S : Finset V}
    {cap : V → ℕ} (hviol : ∑ y ∈ G.neighborsIn Y S, cap y < S.card)
    (hmin : ∀ S' ⊂ S, S'.card ≤ ∑ y ∈ G.neighborsIn Y S', cap y)
    {y : V} (hy : y ∈ G.neighborsIn Y S) [DecidablePred fun x ↦ G.Adj x y] :
    cap y + 1 ≤ (S.filter fun x ↦ G.Adj x y).card := by
  rw [card_filter_eq_natCard]
  exact cap_add_one_le_natCard_of_minimal_violation hviol hmin hy

/-- Existence of a critical violating subset whenever the capacitated Hall condition fails:
there exists a nonempty subset $S \subseteq X$ violating the capacitated Hall bound that is
inclusion-minimal among violating subsets, and every $y \in N_G(S) \cap Y$ has at least
$\mathrm{cap}(y) + 1$ neighbors in $S$. -/
theorem exists_critical_violation_of_not_capacitated_hall {G : SimpleGraph V} {X Y : Finset V}
    {cap : V → ℕ} (h : ¬ ∀ S ⊆ X, S.card ≤ ∑ y ∈ G.neighborsIn Y S, cap y) :
    ∃ S ⊆ X, S.Nonempty ∧
      (∑ y ∈ G.neighborsIn Y S, cap y < S.card) ∧
      (∀ S' ⊂ S, S'.card ≤ ∑ y ∈ G.neighborsIn Y S', cap y) ∧
      (∀ y ∈ G.neighborsIn Y S, cap y + 1 ≤ Nat.card {x : V // x ∈ S ∧ G.Adj x y}) := by
  classical
  push Not at h
  obtain ⟨S₀, hS₀X, hS₀lt⟩ := h
  have hex : ∃ n : ℕ, ∃ S ⊆ X, S.card = n ∧ ∑ y ∈ G.neighborsIn Y S, cap y < S.card :=
    ⟨S₀.card, S₀, hS₀X, rfl, hS₀lt⟩
  obtain ⟨S, hSX, hScard, hSlt⟩ := Nat.find_spec hex
  have hSne : S.Nonempty := Finset.card_pos.mp ((Nat.zero_le _).trans_lt hSlt)
  have hmin : ∀ S' ⊂ S, S'.card ≤ ∑ y ∈ G.neighborsIn Y S', cap y := by
    intro S' hS'ss
    by_contra hlt
    push Not at hlt
    have hlt_min : S'.card < Nat.find hex := hScard ▸ Finset.card_lt_card hS'ss
    exact Nat.find_min hex hlt_min ⟨S', hS'ss.subset.trans hSX, rfl, hlt⟩
  exact ⟨S, hSX, hSne, hSlt, hmin, fun y hy ↦
    cap_add_one_le_natCard_of_minimal_violation hSlt hmin hy⟩

/-- Dichotomy for capacitated master maps: either there exists a capacitated master map from $X$
to $Y$ with capacity $\mathrm{cap}$, or there exists a nonempty inclusion-minimal Hall-violating
subset $S \subseteq X$ such that every $y \in N_G(S) \cap Y$ has at least $\mathrm{cap}(y) + 1$
neighbors in $S$. -/
theorem exists_isCapacitatedMasterMap_or_exists_critical_violation (G : SimpleGraph V)
    (X Y : Finset V) (cap : V → ℕ) :
    (∃ m, G.IsCapacitatedMasterMap X Y cap m) ∨
      ∃ S ⊆ X, S.Nonempty ∧
        (∑ y ∈ G.neighborsIn Y S, cap y < S.card) ∧
        (∀ S' ⊂ S, S'.card ≤ ∑ y ∈ G.neighborsIn Y S', cap y) ∧
        (∀ y ∈ G.neighborsIn Y S, cap y + 1 ≤ Nat.card {x : V // x ∈ S ∧ G.Adj x y}) := by
  by_cases h : ∀ S ⊆ X, S.card ≤ ∑ y ∈ G.neighborsIn Y S, cap y
  · exact Or.inl (exists_isCapacitatedMasterMap_of_hall h)
  · exact Or.inr (exists_critical_violation_of_not_capacitated_hall h)

/-- Uniform-capacity reverse expansion from a minimal Hall violation: if $r \cdot |N_G(S) \cap Y|
< |S|$ and every proper subset $S' \subsetneq S$ satisfies $|S'| \le r \cdot |N_G(S') \cap Y|$,
then for every nonempty $T \subseteq N_G(S) \cap Y$, $r \cdot |T| < |N_G(T) \cap S|$. -/
theorem mul_card_lt_card_neighborsIn_of_minimal_violation {G : SimpleGraph V}
    {Y S T : Finset V} {r : ℕ}
    (hviol : r * (G.neighborsIn Y S).card < S.card)
    (hmin : ∀ S' ⊂ S, S'.card ≤ r * (G.neighborsIn Y S').card)
    (hTsub : T ⊆ G.neighborsIn Y S) (hTne : T.Nonempty) :
    r * T.card < (G.neighborsIn S T).card := by
  have h1 : ∑ _ ∈ G.neighborsIn Y S, r < S.card := by
    simpa only [Finset.sum_const, Nat.nsmul_eq_mul, mul_comm] using hviol
  have h2 : ∀ S' ⊂ S, S'.card ≤ ∑ _ ∈ G.neighborsIn Y S', r := fun S' hS' ↦ by
    simpa only [Finset.sum_const, Nat.nsmul_eq_mul, mul_comm] using hmin S' hS'
  simpa only [Finset.sum_const, Nat.nsmul_eq_mul, mul_comm] using
    sum_cap_lt_card_neighborsIn_of_minimal_violation h1 h2 hTsub hTne

/-- Existence of a critical violating subset whenever the uniform capacity-$r$ Hall condition
fails: there exists a nonempty $S \subseteq X$ with $r \cdot |N_G(S) \cap Y| < |S|$, minimal
under strict inclusion, such that every $y \in N_G(S) \cap Y$ has at least $r + 1$ neighbors in
$S$. -/
theorem exists_critical_violation_of_not_hall {G : SimpleGraph V} {X Y : Finset V} {r : ℕ}
    (h : ¬ ∀ S ⊆ X, S.card ≤ r * (G.neighborsIn Y S).card) :
    ∃ S ⊆ X, S.Nonempty ∧
      r * (G.neighborsIn Y S).card < S.card ∧
      (∀ S' ⊂ S, S'.card ≤ r * (G.neighborsIn Y S').card) ∧
      (∀ y ∈ G.neighborsIn Y S, r + 1 ≤ Nat.card {x : V // x ∈ S ∧ G.Adj x y}) := by
  have h' : ¬ ∀ S ⊆ X, S.card ≤ ∑ _ ∈ G.neighborsIn Y S, r := by
    simpa only [Finset.sum_const, Nat.nsmul_eq_mul, mul_comm] using h
  obtain ⟨S, hSX, hSne, hlt, hmin, hdeg⟩ :=
    exists_critical_violation_of_not_capacitated_hall h'
  refine ⟨S, hSX, hSne, ?_, ?_, hdeg⟩
  · simpa only [Finset.sum_const, Nat.nsmul_eq_mul, mul_comm] using hlt
  · intro S' hS'
    simpa only [Finset.sum_const, Nat.nsmul_eq_mul, mul_comm] using hmin S' hS'

/-- `Finset.filter` form of `SimpleGraph.exists_critical_violation_of_not_hall` when `G.Adj` is
decidable. -/
theorem exists_critical_violation_of_not_hall_card_filter {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} {r : ℕ}
    (h : ¬ ∀ S ⊆ X, S.card ≤ r * (G.neighborsIn Y S).card) :
    ∃ S ⊆ X, S.Nonempty ∧
      r * (G.neighborsIn Y S).card < S.card ∧
      (∀ S' ⊂ S, S'.card ≤ r * (G.neighborsIn Y S').card) ∧
      (∀ y ∈ G.neighborsIn Y S, r + 1 ≤ (S.filter fun x ↦ G.Adj x y).card) := by
  obtain ⟨S, hSX, hSne, hlt, hmin, hdeg⟩ := exists_critical_violation_of_not_hall h
  exact ⟨S, hSX, hSne, hlt, hmin, fun y hy ↦ by rw [card_filter_eq_natCard]; exact hdeg y hy⟩

/-- Master-map-or-critical-violation dichotomy for uniform capacity $r$: either there exists a
$1$-to-$r$ master map from $X$ to $Y$, or there exists a nonempty inclusion-minimal violating
subset $S \subseteq X$ with $r \cdot |N_G(S) \cap Y| < |S|$ in which every $y \in N_G(S) \cap Y$
has at least $r + 1$ neighbors in $S$. -/
theorem exists_isOneToRMasterMap_or_exists_critical_violation (G : SimpleGraph V)
    (X Y : Finset V) (r : ℕ) :
    (∃ m, G.IsOneToRMasterMap X Y r m) ∨
      ∃ S ⊆ X, S.Nonempty ∧
        r * (G.neighborsIn Y S).card < S.card ∧
        (∀ S' ⊂ S, S'.card ≤ r * (G.neighborsIn Y S').card) ∧
        (∀ y ∈ G.neighborsIn Y S, r + 1 ≤ Nat.card {x : V // x ∈ S ∧ G.Adj x y}) := by
  by_cases h : ∀ S ⊆ X, S.card ≤ r * (G.neighborsIn Y S).card
  · exact Or.inl (exists_isOneToRMasterMap_of_hall h)
  · exact Or.inr (exists_critical_violation_of_not_hall h)

/-- `Finset.filter` form of `SimpleGraph.exists_isOneToRMasterMap_or_exists_critical_violation`
when `G.Adj` is decidable. -/
theorem exists_isOneToRMasterMap_or_exists_critical_violation_card_filter (G : SimpleGraph V)
    [DecidableRel G.Adj] (X Y : Finset V) (r : ℕ) :
    (∃ m, G.IsOneToRMasterMap X Y r m) ∨
      ∃ S ⊆ X, S.Nonempty ∧
        r * (G.neighborsIn Y S).card < S.card ∧
        (∀ S' ⊂ S, S'.card ≤ r * (G.neighborsIn Y S').card) ∧
        (∀ y ∈ G.neighborsIn Y S, r + 1 ≤ (S.filter fun x ↦ G.Adj x y).card) := by
  by_cases h : ∀ S ⊆ X, S.card ≤ r * (G.neighborsIn Y S).card
  · exact Or.inl (exists_isOneToRMasterMap_of_hall h)
  · exact Or.inr (exists_critical_violation_of_not_hall_card_filter h)

end CriticalViolations

section Witnesses

/-- Positive non-vacuity witness on any nontrivial vertex type: the complete graph admits a
`1`-to-`1` master map between distinct singleton sets `{u}` and `{v}`. -/
theorem exists_isOneToRMasterMap_of_nontrivial (V : Type*) [Nontrivial V] :
    ∃ (G : SimpleGraph V) (X Y : Finset V) (m : V → V),
      X.Nonempty ∧ Y.Nonempty ∧ G.IsOneToRMasterMap X Y 1 m := by
  classical
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  refine ⟨⊤, {u}, {v}, fun _ ↦ v, Finset.singleton_nonempty u, Finset.singleton_nonempty v, ?_⟩
  rw [isOneToRMasterMap_iff_card_filter]
  exact ⟨fun x hx ↦ by rw [Finset.mem_singleton.mp hx]; exact ⟨Finset.mem_singleton_self v, huv⟩,
    fun _ _ ↦ (Finset.card_filter_le _ _).trans_eq (Finset.card_singleton u)⟩

/-- Negative non-tautology witness on any nontrivial vertex type: the empty graph admits no
`1`-to-`1` master map from a nonempty source `{u}` to `{v}`. -/
theorem exists_not_isOneToRMasterMap_of_nontrivial (V : Type*) [Nontrivial V] :
    ∃ (G : SimpleGraph V) (X Y : Finset V),
      X.Nonempty ∧ Y.Nonempty ∧ ¬ ∃ m, G.IsOneToRMasterMap X Y 1 m := by
  obtain ⟨u, v, _⟩ := exists_pair_ne V
  refine ⟨⊥, {u}, {v}, Finset.singleton_nonempty u, Finset.singleton_nonempty v, ?_⟩
  rintro ⟨m, hm⟩
  exact (hm.1 u (Finset.mem_singleton_self u)).2

/-- Concrete positive witness on `Fin 2`: the complete graph on `Fin 2` admits a `1`-to-`1`
master map from `{0}` to `{1}`. -/
theorem exists_isOneToRMasterMap_fin2 :
    ∃ m, (⊤ : SimpleGraph (Fin 2)).IsOneToRMasterMap {0} {1} 1 m := by
  refine ⟨fun _ ↦ 1, ?_⟩
  rw [isOneToRMasterMap_iff_card_filter]
  exact ⟨fun x hx ↦ by
    rw [Finset.mem_singleton.mp hx]
    exact ⟨Finset.mem_singleton_self 1, by decide⟩,
    fun _ _ ↦ (Finset.card_filter_le _ _).trans_eq (Finset.card_singleton 0)⟩

/-- Concrete negative boundary witness on `Fin 2`: no `1`-to-`0` master map exists from the
nonempty set `{0}` to `{1}`. -/
theorem not_exists_isOneToRMasterMap_zero_fin2 :
    ¬ ∃ m, (⊤ : SimpleGraph (Fin 2)).IsOneToRMasterMap {0} {1} 0 m := by
  rw [exists_isOneToRMasterMap_zero_iff]
  decide

/-- The star graph $K_{2,1}$ on `Fin 3` with center vertex `2` adjacent to both leaves `0` and
`1`. It witnesses that a `1`-to-`2` master map exists from `{0, 1}` to `{2}` while a `1`-to-`1`
master map fails and `{0, 1}` is a critical Hall violation. -/
def masterMapStarGraph : SimpleGraph (Fin 3) where
  Adj u v := (u ≠ 2 ∧ v = 2) ∨ (v ≠ 2 ∧ u = 2)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h1 h2⟩

/-- Definitional equality for `SimpleGraph.masterMapStarGraph`. -/
theorem masterMapStarGraph_def :
    masterMapStarGraph =
      { Adj := fun u v ↦ (u ≠ 2 ∧ v = 2) ∨ (v ≠ 2 ∧ u = 2)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h1 h2⟩ } :=
  rfl

/-- Adjacency characterization of `SimpleGraph.masterMapStarGraph`. -/
@[simp, grind =]
theorem masterMapStarGraph_adj (u v : Fin 3) :
    masterMapStarGraph.Adj u v ↔ (u ≠ 2 ∧ v = 2) ∨ (v ≠ 2 ∧ u = 2) :=
  Iff.rfl

/-- Positive witness on `Fin 3`: `masterMapStarGraph` admits a `1`-to-`2` master map from the
leaves `{0, 1}` to the center `{2}`. -/
theorem exists_isOneToRMasterMap_two_masterMapStarGraph :
    ∃ m, masterMapStarGraph.IsOneToRMasterMap {0, 1} {2} 2 m := by
  refine ⟨fun _ ↦ 2, (isOneToRMasterMap_iff_card_filter ..).mpr ⟨fun x hx ↦ ?_,
    fun _ _ ↦ (Finset.card_filter_le _ _).trans (by decide)⟩⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> exact ⟨Finset.mem_singleton_self 2, Or.inl ⟨by decide, rfl⟩⟩

/-- Negative witness on `Fin 3`: `masterMapStarGraph` admits no `1`-to-`1` master map from
`{0, 1}` to `{2}`. -/
theorem not_exists_isOneToRMasterMap_one_masterMapStarGraph :
    ¬ ∃ m, masterMapStarGraph.IsOneToRMasterMap {0, 1} {2} 1 m := by
  rw [exists_isOneToRMasterMap_iff_hall]
  intro h
  have hS := h {0, 1} Finset.Subset.rfl
  have hN : (masterMapStarGraph.neighborsIn {2} {0, 1}).card ≤ 1 :=
    (Finset.card_le_card (neighborsIn_subset _ _ _)).trans_eq (Finset.card_singleton 2)
  have hX : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  omega

/-- Explicit critical violation witness on `Fin 3`: for `masterMapStarGraph` with `X = {0, 1}`,
`Y = {2}`, and `r = 1`, the full leaf set `{0, 1}` is a nonempty inclusion-minimal violating
subset, and vertex `2` has at least `2` neighbors in `{0, 1}`. -/
theorem is_critical_violation_masterMapStarGraph :
    ({0, 1} : Finset (Fin 3)).Nonempty ∧
      1 * (masterMapStarGraph.neighborsIn {2} {0, 1}).card < ({0, 1} : Finset (Fin 3)).card ∧
      (∀ S' ⊂ ({0, 1} : Finset (Fin 3)),
        S'.card ≤ 1 * (masterMapStarGraph.neighborsIn {2} S').card) ∧
      (∀ y ∈ masterMapStarGraph.neighborsIn {2} {0, 1},
        1 + 1 ≤ Nat.card {x : Fin 3 // x ∈ ({0, 1} : Finset (Fin 3)) ∧
          masterMapStarGraph.Adj x y}) := by
  have hNS : masterMapStarGraph.neighborsIn {2} {0, 1} = {2} := by
    ext y
    simp only [mem_neighborsIn, Finset.mem_singleton, Finset.mem_insert]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, 0, Or.inl rfl, h ▸ Or.inl ⟨by decide, rfl⟩⟩⟩
  have hviol : 1 * (masterMapStarGraph.neighborsIn {2} {0, 1}).card <
      ({0, 1} : Finset (Fin 3)).card := by
    rw [hNS]; decide
  have hmin : ∀ S' ⊂ ({0, 1} : Finset (Fin 3)),
      S'.card ≤ 1 * (masterMapStarGraph.neighborsIn {2} S').card := by
    intro S' hS'
    by_cases he : S' = ∅
    · subst he; simp
    · obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.mp he
      have hxS : x ∈ ({0, 1} : Finset (Fin 3)) := hS'.subset hx
      have hcard : S'.card < ({0, 1} : Finset (Fin 3)).card := Finset.card_lt_card hS'
      have hSc : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
      have h2 : (2 : Fin 3) ∈ masterMapStarGraph.neighborsIn {2} S' := by
        refine mem_neighborsIn.mpr ⟨Finset.mem_singleton_self 2, x, hx, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxS
        rcases hxS with rfl | rfl <;> exact Or.inl ⟨by decide, rfl⟩
      have hNpos : 1 ≤ (masterMapStarGraph.neighborsIn {2} S').card := Finset.card_pos.mpr ⟨2, h2⟩
      omega
  refine ⟨by decide, hviol, hmin, fun y hy ↦ ?_⟩
  have h1 : ∑ _ ∈ masterMapStarGraph.neighborsIn {2} {0, 1}, (1 : ℕ) <
      ({0, 1} : Finset (Fin 3)).card := by
    simpa only [Finset.sum_const, Nat.nsmul_eq_mul, mul_comm] using hviol
  have h2 : ∀ S' ⊂ ({0, 1} : Finset (Fin 3)),
      S'.card ≤ ∑ _ ∈ masterMapStarGraph.neighborsIn {2} S', (1 : ℕ) := fun S' hS' ↦ by
    simpa only [Finset.sum_const, Nat.nsmul_eq_mul, mul_comm] using hmin S' hS'
  exact cap_add_one_le_natCard_of_minimal_violation h1 h2 hy

/-- Weighted capacity witness on `Fin 3` (feasible): `masterMapStarGraph` admits a capacitated
master map from `{0, 1}` to `{2}` under non-uniform capacities `![0, 0, 2]`. -/
theorem exists_isCapacitatedMasterMap_masterMapStarGraph :
    ∃ m, masterMapStarGraph.IsCapacitatedMasterMap {0, 1} {2} ![0, 0, 2] m := by
  obtain ⟨m, hm⟩ := exists_isOneToRMasterMap_two_masterMapStarGraph
  exact ⟨m, hm.mono_cap fun y hy ↦ by rw [Finset.mem_singleton.mp hy]; decide⟩

/-- Weighted capacity witness on `Fin 3` (infeasible): `masterMapStarGraph` admits no capacitated
master map from `{0, 1}` to `{2}` under non-uniform capacities `![2, 2, 1]`. -/
theorem not_exists_isCapacitatedMasterMap_masterMapStarGraph :
    ¬ ∃ m, masterMapStarGraph.IsCapacitatedMasterMap {0, 1} {2} ![2, 2, 1] m := by
  rw [exists_isCapacitatedMasterMap_iff_hall]
  intro h
  have hS := h {0, 1} Finset.Subset.rfl
  have hsum : ∑ y ∈ masterMapStarGraph.neighborsIn {2} {0, 1}, (![2, 2, 1] : Fin 3 → ℕ) y ≤ 1 :=
    (sum_le_sum_of_subset_nat (neighborsIn_subset _ _ _)).trans_eq (by decide)
  have hX : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  omega

end Witnesses

end SimpleGraph

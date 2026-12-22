/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Generalized Sierpiński Graphs, Isometric Prefix Copies, and Hypercube Embeddings

This module develops generalized Sierpiński graphs $S_G^r$ (`SimpleGraph.sierpinskiGraph G r`) over
arbitrary base simple graphs `G : SimpleGraph V` and word lengths `r : ℕ`:

1. **Definition, decidability, and recursive structure**: `SimpleGraph.sierpinskiGraph`,
   `SimpleGraph.sierpinskiGraph_adj_iff_rev` (matching the reverse-indexed literature convention),
   `SimpleGraph.instDecidableRelSierpinskiGraphAdj`, base cases `r = 0` and `⊥`, monotonicity,
   the base isomorphism `SimpleGraph.sierpinskiGraphOneIso`, functorial maps
   (`Hom.sierpinskiGraphMap`, `Embedding.sierpinskiGraphMap`, `Iso.sierpinskiGraphCongr`), and the
   recursive `Fin.cons` adjacency characterization `SimpleGraph.sierpinskiGraph_succ_adj_cons_iff`.
2. **Prefix copies and universal isometricity**: `SimpleGraph.sierpinskiPrefixSet`, the embedding
   `SimpleGraph.sierpinskiPrefixEmb`, induced isomorphism `SimpleGraph.sierpinskiInducePrefixIso`,
   bridge counting `SimpleGraph.sierpinskiBridgeCount`, the three-case walk bridge-parity lower
   bound `SimpleGraph.sierpinskiGraph_walk_bridge_parity_bound`, and universal isometricity of every
   prefix copy (`SimpleGraph.sierpinskiGraph_succ_edist_cons`,
   `SimpleGraph.sierpinskiGraph_succ_dist_cons`).
3. **Connectedness, colorings, and clique-freeness**: extreme-vertex distance bound
   `SimpleGraph.edist_sierpinskiGraph_const_le`, preconnectedness and connectedness
   (`SimpleGraph.Preconnected.sierpinskiGraph`, `SimpleGraph.Connected.sierpinskiGraph`),
   the last-coordinate homomorphism `SimpleGraph.sierpinskiLastHom`, colorings
   `SimpleGraph.Coloring.sierpinskiGraph`, bipartiteness `SimpleGraph.IsBipartite.sierpinskiGraph`,
   and clique-freeness `SimpleGraph.CliqueFree.sierpinskiGraph`.
4. **Bipartite bridge parity, cross-block distances, and hypercube embedding of $S_{C_4}^r$**:
   bridge parity `SimpleGraph.odd_sierpinskiBridgeCount_iff`, exact adjacent-block and extreme
   bipartite distances (`SimpleGraph.IsBipartite.edist_sierpinskiGraph_cons_of_adj`,
   `SimpleGraph.IsBipartite.edist_sierpinskiGraph_const_of_adj`), exact same-color common-neighbor
   cross-block formulas (`SimpleGraph.IsBipartite.edist_sierpinskiGraph_cons_of_common_neighbors`,
   `SimpleGraph.dist_sierpinskiGraph_cycleGraph_four_cons_add_two`), and the 2-bit Gray-code
   consecutive-XOR bijection `SimpleGraph.sierpinskiSquareHypercubeEquiv` embedding
   `(cycleGraph 4).sierpinskiGraph r` as a spanning subgraph of `hypercubeGraph (2 * r)`.
5. **Concrete witnesses on $S_{C_4}^2$**: connectedness, bipartiteness, triangle-freeness,
   exact corner distance `6`, and strict spanning-subgraph containment inside `hypercubeGraph 4`.

## Main declarations

* `SimpleGraph.sierpinskiGraph`, `SimpleGraph.sierpinskiGraph_adj_iff`,
  `SimpleGraph.sierpinskiGraph_adj_iff_rev`, `SimpleGraph.sierpinskiGraphOneIso`,
  `SimpleGraph.sierpinskiGraph_succ_adj_cons_iff`.
* `SimpleGraph.Hom.sierpinskiGraphMap`, `SimpleGraph.Embedding.sierpinskiGraphMap`,
  `SimpleGraph.Iso.sierpinskiGraphCongr`.
* `SimpleGraph.sierpinskiPrefixSet`, `SimpleGraph.sierpinskiPrefixEmb`,
  `SimpleGraph.sierpinskiInducePrefixIso`, `SimpleGraph.sierpinskiBridgeCount`,
  `SimpleGraph.sierpinskiGraph_walk_bridge_parity_bound`,
  `SimpleGraph.sierpinskiGraph_succ_edist_cons`, `SimpleGraph.sierpinskiGraph_succ_dist_cons`.
* `SimpleGraph.edist_sierpinskiGraph_const_le`, `SimpleGraph.Preconnected.sierpinskiGraph`,
  `SimpleGraph.Connected.sierpinskiGraph`, `SimpleGraph.sierpinskiLastHom`,
  `SimpleGraph.Coloring.sierpinskiGraph`, `SimpleGraph.IsBipartite.sierpinskiGraph`,
  `SimpleGraph.CliqueFree.sierpinskiGraph`.
* `SimpleGraph.odd_sierpinskiBridgeCount_iff`,
  `SimpleGraph.IsBipartite.edist_sierpinskiGraph_cons_of_adj`,
  `SimpleGraph.IsBipartite.dist_sierpinskiGraph_cons_of_adj`,
  `SimpleGraph.IsBipartite.edist_sierpinskiGraph_const_of_adj`,
  `SimpleGraph.IsBipartite.edist_sierpinskiGraph_const_of_common_neighbors`,
  `SimpleGraph.IsBipartite.edist_sierpinskiGraph_cons_of_common_neighbors`,
  `SimpleGraph.IsBipartite.dist_sierpinskiGraph_cons_of_common_neighbors`,
  `SimpleGraph.dist_sierpinskiGraph_cycleGraph_four_cons_add_two`.
* `SimpleGraph.finFourGrayEquiv`, `SimpleGraph.sierpinskiSquareHypercubeEquiv`,
  `SimpleGraph.sierpinskiSquareToHypercubeHom`,
  `SimpleGraph.map_sierpinskiSquareHypercubeEquiv_le_hypercubeGraph`.

## References

* Savari Prabhu, T. Jenifer Janany, Sandi Klavžar, *Metric dimensions of generalized Sierpiński
  graphs over squares*, arXiv:2404.00771 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Definition, decidability, and recursive structure -/

section Definition

variable {V W : Type*}

/-- The generalized Sierpiński graph $S_G^r$ on words `Fin r → V` over a base simple graph
`G : SimpleGraph V`. Two words `x` and `y` are adjacent iff at their first differing index `p`
we have `G.Adj (x p) (y p)` and every later coordinate `i > p` satisfies `x i = y p` and
`y i = x p`. -/
def sierpinskiGraph (G : SimpleGraph V) (r : ℕ) : SimpleGraph (Fin r → V) where
  Adj x y := ∃ p : Fin r,
    (∀ i < p, x i = y i) ∧ G.Adj (x p) (y p) ∧ (∀ i > p, x i = y p ∧ y i = x p)
  symm := ⟨fun _ _ ⟨p, hlt, hadj, hgt⟩ ↦
    ⟨p, fun i hi ↦ (hlt i hi).symm, hadj.symm, fun i hi ↦ ⟨(hgt i hi).2, (hgt i hi).1⟩⟩⟩
  loopless := ⟨fun _ ⟨_, _, hadj, _⟩ ↦ G.loopless.irrefl _ hadj⟩

/-- Definitional expansion of `SimpleGraph.sierpinskiGraph`. -/
theorem sierpinskiGraph_def (G : SimpleGraph V) (r : ℕ) :
    G.sierpinskiGraph r =
      { Adj := fun x y ↦ ∃ p : Fin r,
          (∀ i < p, x i = y i) ∧ G.Adj (x p) (y p) ∧ (∀ i > p, x i = y p ∧ y i = x p)
        symm := ⟨fun _ _ ⟨p, hlt, hadj, hgt⟩ ↦
          ⟨p, fun i hi ↦ (hlt i hi).symm, hadj.symm, fun i hi ↦ ⟨(hgt i hi).2, (hgt i hi).1⟩⟩⟩
        loopless := ⟨fun _ ⟨_, _, hadj, _⟩ ↦ G.loopless.irrefl _ hadj⟩ } := rfl

/-- Definitional expansion of adjacency in `SimpleGraph.sierpinskiGraph`. -/
theorem sierpinskiGraph_adj_def (G : SimpleGraph V) (r : ℕ) (x y : Fin r → V) :
    (G.sierpinskiGraph r).Adj x y = ∃ p : Fin r,
      (∀ i < p, x i = y i) ∧ G.Adj (x p) (y p) ∧ (∀ i > p, x i = y p ∧ y i = x p) := rfl

/-- Adjacency characterization of `SimpleGraph.sierpinskiGraph`. -/
@[simp, grind =]
theorem sierpinskiGraph_adj_iff {G : SimpleGraph V} {r : ℕ} {x y : Fin r → V} :
    (G.sierpinskiGraph r).Adj x y ↔ ∃ p : Fin r,
      (∀ i < p, x i = y i) ∧ G.Adj (x p) (y p) ∧ (∀ i > p, x i = y p ∧ y i = x p) := Iff.rfl

/-- Reverse-indexed adjacency characterization of `SimpleGraph.sierpinskiGraph`, matching the
convention where coordinates `i.rev` are ordered from the most significant index down to `0`. -/
theorem sierpinskiGraph_adj_iff_rev {G : SimpleGraph V} {r : ℕ} {x y : Fin r → V} :
    (G.sierpinskiGraph r).Adj x y ↔ ∃ t : Fin r,
      (∀ i > t, x i.rev = y i.rev) ∧ x t.rev ≠ y t.rev ∧
        G.Adj (x t.rev) (y t.rev) ∧ (∀ i < t, x i.rev = y t.rev ∧ y i.rev = x t.rev) := by
  refine ⟨fun ⟨p, hlt, hadj, hgt⟩ ↦ ⟨p.rev, fun i hi ↦ hlt i.rev (Fin.rev_lt_iff.mp hi),
      by simpa using G.ne_of_adj hadj, by simpa using hadj,
      fun i hi ↦ by simpa using hgt i.rev (Fin.lt_rev_iff.mp hi)⟩,
    fun ⟨t, hgt, _, hadj, hlt⟩ ↦ ⟨t.rev, fun i hi ↦ by simpa using hgt i.rev (Fin.lt_rev_iff.mp hi),
      hadj, fun i hi ↦ by simpa using hlt i.rev (Fin.rev_lt_iff.mp hi)⟩⟩

/-- Decidable adjacency instance for `SimpleGraph.sierpinskiGraph`. -/
instance instDecidableRelSierpinskiGraphAdj [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : ℕ) : DecidableRel (G.sierpinskiGraph r).Adj :=
  fun _ _ ↦ decidable_of_iff _ sierpinskiGraph_adj_iff.symm

/-- For word length `0`, `SimpleGraph.sierpinskiGraph G 0` is the edgeless graph `⊥`. -/
@[simp]
theorem sierpinskiGraph_zero_eq_bot (G : SimpleGraph V) : G.sierpinskiGraph 0 = ⊥ :=
  Subsingleton.elim _ _

/-- Over the edgeless graph `⊥`, `SimpleGraph.sierpinskiGraph ⊥ r` is edgeless for every `r`. -/
@[simp]
theorem sierpinskiGraph_bot (V : Type*) (r : ℕ) : (⊥ : SimpleGraph V).sierpinskiGraph r = ⊥ := by
  ext x y; simp

/-- `SimpleGraph.sierpinskiGraph · r` is monotone in the base graph. -/
@[gcongr]
theorem sierpinskiGraph_mono {G H : SimpleGraph V} (h : G ≤ H) (r : ℕ) :
    G.sierpinskiGraph r ≤ H.sierpinskiGraph r :=
  fun _ _ ⟨p, hlt, hadj, hgt⟩ ↦ ⟨p, hlt, h hadj, hgt⟩

/-- Canonical graph isomorphism $S_G^1 \simeq_g G$ identifying length-`1` words with their unique
entry. -/
def sierpinskiGraphOneIso (G : SimpleGraph V) : G.sierpinskiGraph 1 ≃g G where
  toEquiv := Equiv.funUnique (Fin 1) V
  map_rel_iff' := by
    intro x y
    simp only [Equiv.funUnique_apply, sierpinskiGraph_adj_iff]
    refine ⟨fun hadj ↦ ⟨0, fun i hi ↦ (Fin.not_lt_zero i hi).elim,
        by simpa [Fin.default_eq_zero] using hadj, fun i hi ↦ ?_⟩,
      fun ⟨p, _, hadj, _⟩ ↦ by simpa [Fin.eq_zero p, Fin.default_eq_zero] using hadj⟩
    exact (lt_irrefl (0 : Fin 1) (Fin.eq_zero i ▸ hi)).elim

@[simp, grind =]
theorem sierpinskiGraphOneIso_apply (G : SimpleGraph V) (x : Fin 1 → V) :
    G.sierpinskiGraphOneIso x = x 0 := rfl

@[simp, grind =]
theorem sierpinskiGraphOneIso_symm_apply (G : SimpleGraph V) (a : V) :
    (G.sierpinskiGraphOneIso).symm a = Function.const (Fin 1) a := rfl

/-- Recursive `Fin.cons` adjacency characterization for `SimpleGraph.sierpinskiGraph (r + 1)`:
either the heads coincide and the tails are adjacent in `G.sierpinskiGraph r`, or the heads are
`G`-adjacent and each tail is constant at the opposite head. -/
@[grind =]
theorem sierpinskiGraph_succ_adj_cons_iff (G : SimpleGraph V) (r : ℕ)
    (a b : V) (u w : Fin r → V) :
    (G.sierpinskiGraph (r + 1)).Adj (Fin.cons a u) (Fin.cons b w) ↔
      (a = b ∧ (G.sierpinskiGraph r).Adj u w) ∨
        (G.Adj a b ∧ u = Function.const (Fin r) b ∧ w = Function.const (Fin r) a) := by
  constructor
  · rintro ⟨p, hlt, hadj, hgt⟩
    induction p using Fin.cases with
    | zero =>
      refine Or.inr ⟨hadj, funext fun j ↦ (hgt j.succ (Fin.succ_pos j)).1,
        funext fun j ↦ (hgt j.succ (Fin.succ_pos j)).2⟩
    | succ q =>
      refine Or.inl ⟨hlt 0 (Fin.succ_pos q), q, fun j hj ↦ ?_, hadj, fun j hj ↦ ?_⟩
      · simpa using hlt j.succ (Fin.succ_lt_succ_iff.mpr hj)
      · simpa using hgt j.succ (Fin.succ_lt_succ_iff.mpr hj)
  · rintro (⟨rfl, q, hlt, hadj, hgt⟩ | ⟨hadj, rfl, rfl⟩)
    · refine ⟨q.succ, fun i hi ↦ ?_, hadj, fun i hi ↦ ?_⟩
      · cases i using Fin.cases with
        | zero => rfl
        | succ j => exact hlt j (Fin.succ_lt_succ_iff.mp hi)
      · cases i using Fin.cases with
        | zero => exact (Fin.not_lt_zero _ hi).elim
        | succ j => exact hgt j (Fin.succ_lt_succ_iff.mp hi)
    · refine ⟨0, fun i hi ↦ (Fin.not_lt_zero i hi).elim, hadj, fun i hi ↦ ?_⟩
      cases i using Fin.cases with
      | zero => exact (lt_irrefl (0 : Fin (r + 1)) hi).elim
      | succ j => exact ⟨rfl, rfl⟩

/-- When two words in `Fin (r + 1) → V` have equal head entries, adjacency in
`G.sierpinskiGraph (r + 1)` reduces to adjacency of their tails in `G.sierpinskiGraph r`. -/
theorem sierpinskiGraph_succ_adj_of_head_eq {G : SimpleGraph V} {r : ℕ}
    {x y : Fin (r + 1) → V} (heq : x 0 = y 0) :
    (G.sierpinskiGraph (r + 1)).Adj x y ↔
      (G.sierpinskiGraph r).Adj (Fin.tail x) (Fin.tail y) := by
  have hcons := sierpinskiGraph_succ_adj_cons_iff G r (x 0) (y 0) (Fin.tail x) (Fin.tail y)
  rw [Fin.cons_self_tail, Fin.cons_self_tail, heq] at hcons
  simpa [G.loopless.irrefl] using hcons

/-- When two words in `Fin (r + 1) → V` have distinct head entries, adjacency in
`G.sierpinskiGraph (r + 1)` holds iff their heads are `G`-adjacent and their tails are constant at
the opposite heads. -/
theorem sierpinskiGraph_succ_adj_of_head_ne {G : SimpleGraph V} {r : ℕ}
    {x y : Fin (r + 1) → V} (hne : x 0 ≠ y 0) :
    (G.sierpinskiGraph (r + 1)).Adj x y ↔
      G.Adj (x 0) (y 0) ∧ Fin.tail x = Function.const (Fin r) (y 0) ∧
        Fin.tail y = Function.const (Fin r) (x 0) := by
  have hcons := sierpinskiGraph_succ_adj_cons_iff G r (x 0) (y 0) (Fin.tail x) (Fin.tail y)
  rw [Fin.cons_self_tail, Fin.cons_self_tail] at hcons
  simpa [hne] using hcons

/-- Functorial action of a graph homomorphism `G →g H` on `SimpleGraph.sierpinskiGraph`. -/
def Hom.sierpinskiGraphMap {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) (r : ℕ) :
    G.sierpinskiGraph r →g H.sierpinskiGraph r where
  toFun x i := f (x i)
  map_rel' := fun ⟨p, hlt, hadj, hgt⟩ ↦
    ⟨p, fun i hi ↦ congrArg f (hlt i hi), f.map_adj hadj,
      fun i hi ↦ ⟨congrArg f (hgt i hi).1, congrArg f (hgt i hi).2⟩⟩

@[simp, grind =]
theorem Hom.sierpinskiGraphMap_apply {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (r : ℕ) (x : Fin r → V) :
    f.sierpinskiGraphMap r x = fun i ↦ f (x i) := rfl

/-- Functorial action of a graph embedding `G ↪g H` on `SimpleGraph.sierpinskiGraph`. -/
def Embedding.sierpinskiGraphMap {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) (r : ℕ) :
    G.sierpinskiGraph r ↪g H.sierpinskiGraph r where
  toFun x i := f (x i)
  inj' _ _ h := funext fun i ↦ f.injective (congrFun h i)
  map_rel_iff' := by
    intro x y
    simp only [sierpinskiGraph_adj_iff]
    exact ⟨fun ⟨p, hlt, hadj, hgt⟩ ↦ ⟨p, fun i hi ↦ f.injective (hlt i hi), f.map_adj_iff.mp hadj,
        fun i hi ↦ ⟨f.injective (hgt i hi).1, f.injective (hgt i hi).2⟩⟩,
      fun ⟨p, hlt, hadj, hgt⟩ ↦ ⟨p, fun i hi ↦ congrArg f (hlt i hi), f.map_adj_iff.mpr hadj,
        fun i hi ↦ ⟨congrArg f (hgt i hi).1, congrArg f (hgt i hi).2⟩⟩⟩

@[simp, grind =]
theorem Embedding.sierpinskiGraphMap_apply {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (r : ℕ) (x : Fin r → V) :
    f.sierpinskiGraphMap r x = fun i ↦ f (x i) := rfl

/-- Functorial action of a graph isomorphism `G ≃g H` on `SimpleGraph.sierpinskiGraph`. -/
def Iso.sierpinskiGraphCongr {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (r : ℕ) :
    G.sierpinskiGraph r ≃g H.sierpinskiGraph r where
  toEquiv := Equiv.piCongrRight fun _ ↦ f.toEquiv
  map_rel_iff' {x y} := (f.toEmbedding.sierpinskiGraphMap r).map_rel_iff' (a := x) (b := y)

@[simp, grind =]
theorem Iso.sierpinskiGraphCongr_apply {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (r : ℕ) (x : Fin r → V) :
    f.sierpinskiGraphCongr r x = fun i ↦ f (x i) := rfl

@[simp, grind =]
theorem Iso.sierpinskiGraphCongr_symm_apply {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (r : ℕ) (y : Fin r → W) :
    (f.sierpinskiGraphCongr r).symm y = fun i ↦ f.symm (y i) := rfl

end Definition

/-! ### 2. Prefix copies, bridge counting, and universal isometricity -/

section PrefixAndIsometricity

variable {V : Type*}

/-- The prefix block $V_a(S_G^{r+1})$ of words `Fin (r + 1) → V` with leading entry `a`. -/
def sierpinskiPrefixSet (V : Type*) (r : ℕ) (a : V) : Set (Fin (r + 1) → V) :=
  {x | x 0 = a}

/-- Definitional characterization of `SimpleGraph.sierpinskiPrefixSet`. -/
theorem sierpinskiPrefixSet_def (V : Type*) (r : ℕ) (a : V) :
    sierpinskiPrefixSet V r a = {x | x 0 = a} := rfl

/-- Membership characterization for `SimpleGraph.sierpinskiPrefixSet`. -/
@[simp, grind =]
theorem mem_sierpinskiPrefixSet {r : ℕ} {a : V} {x : Fin (r + 1) → V} :
    x ∈ sierpinskiPrefixSet V r a ↔ x 0 = a := Iff.rfl

/-- `SimpleGraph.sierpinskiPrefixSet V r a` coincides with `Set.range (Fin.cons a)`. -/
theorem sierpinskiPrefixSet_eq_range_cons (r : ℕ) (a : V) :
    sierpinskiPrefixSet V r a = Set.range (Fin.cons (α := fun _ ↦ V) a) := by
  ext x
  refine ⟨fun hx ↦ ⟨Fin.tail x, ?_⟩, fun ⟨u, hu⟩ ↦ hu ▸ Fin.cons_zero (α := fun _ ↦ V) a u⟩
  rw [← hx, Fin.cons_self_tail]

/-- Distinct prefix values determine disjoint prefix blocks. -/
theorem pairwise_disjoint_sierpinskiPrefixSet (V : Type*) (r : ℕ) :
    Pairwise fun a b ↦ Disjoint (sierpinskiPrefixSet V r a) (sierpinskiPrefixSet V r b) := by
  intro a b hab
  rw [Set.disjoint_left]
  exact fun x ha hb ↦ hab (ha.symm.trans hb)

/-- Distinct prefix blocks `sierpinskiPrefixSet V r a` and `sierpinskiPrefixSet V r b` are
disjoint. -/
theorem disjoint_sierpinskiPrefixSet {r : ℕ} {a b : V} (hab : a ≠ b) :
    Disjoint (sierpinskiPrefixSet V r a) (sierpinskiPrefixSet V r b) :=
  pairwise_disjoint_sierpinskiPrefixSet V r hab

/-- The prefix blocks cover `Fin (r + 1) → V`. -/
@[simp]
theorem iUnion_sierpinskiPrefixSet_eq_univ (V : Type*) (r : ℕ) :
    ⋃ a : V, sierpinskiPrefixSet V r a = Set.univ := by
  ext x; simp

/-- Canonical graph embedding `Fin.cons a` of `G.sierpinskiGraph r` onto the prefix copy
`sierpinskiPrefixSet V r a` inside `G.sierpinskiGraph (r + 1)`. -/
def sierpinskiPrefixEmb (G : SimpleGraph V) (r : ℕ) (a : V) :
    G.sierpinskiGraph r ↪g G.sierpinskiGraph (r + 1) where
  toEmbedding := ⟨Fin.cons (α := fun _ ↦ V) a, Fin.cons_right_injective (α := fun _ ↦ V) a⟩
  map_rel_iff' {u w} := by
    change (G.sierpinskiGraph (r + 1)).Adj (Fin.cons a u) (Fin.cons a w) ↔
      (G.sierpinskiGraph r).Adj u w
    rw [sierpinskiGraph_succ_adj_cons_iff]
    simp

@[simp, grind =]
theorem sierpinskiPrefixEmb_apply (G : SimpleGraph V) (r : ℕ) (a : V) (u : Fin r → V) :
    G.sierpinskiPrefixEmb r a u = Fin.cons a u := rfl

/-- Graph isomorphism between the subgraph of `G.sierpinskiGraph (r + 1)` induced on
`sierpinskiPrefixSet V r a` and `G.sierpinskiGraph r`. -/
def sierpinskiInducePrefixIso (G : SimpleGraph V) (r : ℕ) (a : V) :
    (G.sierpinskiGraph (r + 1)).induce (sierpinskiPrefixSet V r a) ≃g G.sierpinskiGraph r where
  toEquiv :=
    { toFun := fun x ↦ Fin.tail x.val
      invFun := fun u ↦
        ⟨Fin.cons (α := fun _ ↦ V) a u,
          mem_sierpinskiPrefixSet.mpr (Fin.cons_zero (α := fun _ ↦ V) a u)⟩
      left_inv := fun x ↦ Subtype.ext (funext (Fin.cases x.property.symm fun _ ↦ rfl))
      right_inv := fun u ↦ Fin.tail_cons (α := fun _ ↦ V) a u }
  map_rel_iff' := by
    intro x y
    have hx : x.val 0 = a := x.property
    have hy : y.val 0 = a := y.property
    simpa only [Equiv.coe_fn_mk, induce_adj] using
      (sierpinskiGraph_succ_adj_of_head_eq (hx.trans hy.symm)).symm

@[simp, grind =]
theorem sierpinskiInducePrefixIso_apply (G : SimpleGraph V) (r : ℕ) (a : V)
    (x : sierpinskiPrefixSet V r a) :
    G.sierpinskiInducePrefixIso r a x = Fin.tail x.val := rfl

@[simp, grind =]
theorem sierpinskiInducePrefixIso_symm_apply (G : SimpleGraph V) (r : ℕ) (a : V) (u : Fin r → V) :
    (G.sierpinskiInducePrefixIso r a).symm u =
      ⟨Fin.cons a u, mem_sierpinskiPrefixSet.mpr (Fin.cons_zero (α := fun _ ↦ V) a u)⟩ := rfl

/-- Number of inter-block bridge edges (steps changing coordinate `0`) along a walk in
`G.sierpinskiGraph (r + 1)`. -/
noncomputable def sierpinskiBridgeCount {G : SimpleGraph V} {r : ℕ}
    {x y : Fin (r + 1) → V} : (G.sierpinskiGraph (r + 1)).Walk x y → ℕ
  | .nil => 0
  | .cons (v := z) _ W =>
      let _ := Classical.dec (x 0 ≠ z 0)
      (if x 0 ≠ z 0 then 1 else 0) + sierpinskiBridgeCount W

@[simp]
theorem sierpinskiBridgeCount_nil {G : SimpleGraph V} {r : ℕ} (x : Fin (r + 1) → V) :
    sierpinskiBridgeCount (.nil : (G.sierpinskiGraph (r + 1)).Walk x x) = 0 := rfl

theorem sierpinskiBridgeCount_cons_of_head_eq {G : SimpleGraph V} {r : ℕ}
    {x z y : Fin (r + 1) → V} (hadj : (G.sierpinskiGraph (r + 1)).Adj x z)
    (W : (G.sierpinskiGraph (r + 1)).Walk z y) (heq : x 0 = z 0) :
    sierpinskiBridgeCount (.cons hadj W) = sierpinskiBridgeCount W := by
  simp [sierpinskiBridgeCount, heq]

theorem sierpinskiBridgeCount_cons_of_head_ne {G : SimpleGraph V} {r : ℕ}
    {x z y : Fin (r + 1) → V} (hadj : (G.sierpinskiGraph (r + 1)).Adj x z)
    (W : (G.sierpinskiGraph (r + 1)).Walk z y) (hne : x 0 ≠ z 0) :
    sierpinskiBridgeCount (.cons hadj W) = sierpinskiBridgeCount W + 1 := by
  simp [sierpinskiBridgeCount, hne, Nat.add_comm]

/-- The number of bridge steps of any walk in `G.sierpinskiGraph (r + 1)` never exceeds its
length. -/
theorem sierpinskiBridgeCount_le_length {G : SimpleGraph V} {r : ℕ}
    {x y : Fin (r + 1) → V} (W : (G.sierpinskiGraph (r + 1)).Walk x y) :
    sierpinskiBridgeCount W ≤ W.length := by
  induction W with
  | nil => simp
  | @cons x z _ hadj W ih =>
    by_cases hxz : x 0 = z 0
    · rw [sierpinskiBridgeCount_cons_of_head_eq hadj W hxz, Walk.length_cons]; omega
    · rw [sierpinskiBridgeCount_cons_of_head_ne hadj W hxz, Walk.length_cons]; omega

/-- **Three-case walk bridge-parity lower bound** for every simple graph `G`:
along any walk `W` from `x` to `y` in `G.sierpinskiGraph (r + 1)` with
`m = sierpinskiBridgeCount W`:
1. if `m = 0`, `x 0 = y 0` and `(G.sierpinskiGraph r).edist (Fin.tail x) (Fin.tail y) ≤ W.length`;
2. if `Odd m`, then the distance from `Fin.tail x` to `const (y 0)` plus that from `const (x 0)`
   to `Fin.tail y` plus `m` is at most `W.length`;
3. if `m ≠ 0 ∧ Even m`, then some `G`-neighbor `c` of `x 0` witnesses that the distances
   `edist (Fin.tail x) (const c)`, `edist (const c) (Fin.tail y)`, and
   `edist (const (x 0)) (const (y 0))`, together with `m`, sum to at most `W.length`. -/
theorem sierpinskiGraph_walk_bridge_parity_bound {G : SimpleGraph V} {r : ℕ}
    {x y : Fin (r + 1) → V} (W : (G.sierpinskiGraph (r + 1)).Walk x y) :
    let a := x 0
    let u := Fin.tail x
    let b := y 0
    let w := Fin.tail y
    let m := sierpinskiBridgeCount W
    (m = 0 → a = b ∧ (G.sierpinskiGraph r).edist u w ≤ W.length) ∧
    (Odd m →
      (G.sierpinskiGraph r).edist u (Function.const (Fin r) b) +
        (G.sierpinskiGraph r).edist (Function.const (Fin r) a) w + m ≤ W.length) ∧
    (m ≠ 0 ∧ Even m →
      ∃ c : V, G.Adj a c ∧
        (G.sierpinskiGraph r).edist u (Function.const (Fin r) c) +
          (G.sierpinskiGraph r).edist (Function.const (Fin r) c) w +
          (G.sierpinskiGraph r).edist (Function.const (Fin r) a) (Function.const (Fin r) b) +
          m ≤ W.length) := by
  induction W with
  | nil => exact ⟨fun _ ↦ ⟨rfl, by simp⟩, fun h ↦ by simp at h, fun ⟨h, _⟩ ↦ (h rfl).elim⟩
  | @cons x z y hadj W' ih =>
    let K : V → (Fin r → V) := Function.const (Fin r)
    dsimp only at ih ⊢
    obtain ⟨ih0, ihOdd, ihEven⟩ := ih
    by_cases hxz : x 0 = z 0
    · have hm := sierpinskiBridgeCount_cons_of_head_eq hadj W' hxz
      have h1 : (G.sierpinskiGraph r).edist (Fin.tail x) (Fin.tail z) ≤ 1 :=
        (edist_le ((sierpinskiGraph_succ_adj_of_head_eq hxz).mp hadj).toWalk).trans_eq (by simp)
      rw [hm, Walk.length_cons, Nat.cast_add, Nat.cast_one]
      refine ⟨fun h0 ↦ ?_, fun hodd ↦ ?_, fun heven ↦ ?_⟩
      · obtain ⟨hzb, hlen⟩ := ih0 h0
        exact ⟨hxz.trans hzb,
          (SimpleGraph.edist_triangle.trans (add_le_add h1 hlen)).trans_eq (add_comm _ _)⟩
      · have hlen := hxz ▸ ihOdd hodd
        calc
          (G.sierpinskiGraph r).edist (Fin.tail x) (K (y 0)) +
                (G.sierpinskiGraph r).edist (K (x 0)) (Fin.tail y) + (sierpinskiBridgeCount W' : ℕ∞)
              ≤ (G.sierpinskiGraph r).edist (Fin.tail x) (Fin.tail z) +
                  ((G.sierpinskiGraph r).edist (Fin.tail z) (K (y 0)) +
                    (G.sierpinskiGraph r).edist (K (x 0)) (Fin.tail y) +
                    (sierpinskiBridgeCount W' : ℕ∞)) := by
                grw [SimpleGraph.edist_triangle (v := Fin.tail z)]
                exact le_of_eq (by ac_rfl)
          _ ≤ 1 + (W'.length : ℕ∞) := add_le_add h1 hlen
          _ = (W'.length : ℕ∞) + 1 := add_comm _ _
      · obtain ⟨c, hc, hlen⟩ := ihEven heven
        refine ⟨c, hxz ▸ hc, ?_⟩
        rw [← hxz] at hlen
        calc
          (G.sierpinskiGraph r).edist (Fin.tail x) (K c) +
                (G.sierpinskiGraph r).edist (K c) (Fin.tail y) +
                (G.sierpinskiGraph r).edist (K (x 0)) (K (y 0)) + (sierpinskiBridgeCount W' : ℕ∞)
              ≤ (G.sierpinskiGraph r).edist (Fin.tail x) (Fin.tail z) +
                  ((G.sierpinskiGraph r).edist (Fin.tail z) (K c) +
                    (G.sierpinskiGraph r).edist (K c) (Fin.tail y) +
                    (G.sierpinskiGraph r).edist (K (x 0)) (K (y 0)) +
                    (sierpinskiBridgeCount W' : ℕ∞)) := by
                grw [SimpleGraph.edist_triangle (v := Fin.tail z)]
                exact le_of_eq (by ac_rfl)
          _ ≤ 1 + (W'.length : ℕ∞) := add_le_add h1 hlen
          _ = (W'.length : ℕ∞) + 1 := add_comm _ _
    · have hm := sierpinskiBridgeCount_cons_of_head_ne hadj W' hxz
      obtain ⟨hadj0, htx, htz⟩ := (sierpinskiGraph_succ_adj_of_head_ne hxz).mp hadj
      rw [hm, Walk.length_cons, Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_one]
      refine ⟨fun h0 ↦ by simp at h0, fun hodd ↦ ?_, fun ⟨_, heven⟩ ↦ ?_⟩
      · have heven' : Even (sierpinskiBridgeCount W') :=
          Nat.not_odd_iff_even.mp fun h ↦ (Nat.not_odd_iff_even.mpr h.add_one) hodd
        rcases eq_or_ne (sierpinskiBridgeCount W') 0 with hm0 | hmne
        · obtain ⟨hzb, hlen⟩ := ih0 hm0
          rw [htz] at hlen; rw [htx, hzb]
          simpa [edist_self, hm0] using add_le_add hlen (le_refl (1 : ℕ∞))
        · obtain ⟨c, _, hlen⟩ := ihEven ⟨hmne, heven'⟩
          rw [htz] at hlen; rw [htx]
          calc
            (G.sierpinskiGraph r).edist (K (z 0)) (K (y 0)) +
                  (G.sierpinskiGraph r).edist (K (x 0)) (Fin.tail y) +
                  ((sierpinskiBridgeCount W' : ℕ∞) + 1)
                ≤ ((G.sierpinskiGraph r).edist (K (x 0)) (K c) +
                    (G.sierpinskiGraph r).edist (K c) (Fin.tail y) +
                    (G.sierpinskiGraph r).edist (K (z 0)) (K (y 0)) +
                    (sierpinskiBridgeCount W' : ℕ∞)) + 1 := by
                  grw [SimpleGraph.edist_triangle (u := K (x 0)) (v := K c)]
                  exact le_of_eq (by ac_rfl)
            _ ≤ (W'.length : ℕ∞) + 1 := add_le_add hlen le_rfl
      · have hodd' : Odd (sierpinskiBridgeCount W') :=
          Nat.not_even_iff_odd.mp (Nat.even_add_one.mp heven)
        have hlen := ihOdd hodd'
        refine ⟨z 0, hadj0, ?_⟩
        rw [htz] at hlen; rw [htx]
        calc
          (G.sierpinskiGraph r).edist (K (z 0)) (K (z 0)) +
                (G.sierpinskiGraph r).edist (K (z 0)) (Fin.tail y) +
                (G.sierpinskiGraph r).edist (K (x 0)) (K (y 0)) +
                ((sierpinskiBridgeCount W' : ℕ∞) + 1)
              = ((G.sierpinskiGraph r).edist (K (x 0)) (K (y 0)) +
                  (G.sierpinskiGraph r).edist (K (z 0)) (Fin.tail y) +
                  (sierpinskiBridgeCount W' : ℕ∞)) + 1 := by
                simp only [edist_self, zero_add]; ac_rfl
          _ ≤ (W'.length : ℕ∞) + 1 := add_le_add hlen le_rfl

/-- Zero-bridge case of `SimpleGraph.sierpinskiGraph_walk_bridge_parity_bound`. -/
theorem sierpinskiGraph_walk_edist_le_of_bridgeCount_eq_zero {G : SimpleGraph V} {r : ℕ}
    {x y : Fin (r + 1) → V} (W : (G.sierpinskiGraph (r + 1)).Walk x y)
    (hm : sierpinskiBridgeCount W = 0) :
    x 0 = y 0 ∧ (G.sierpinskiGraph r).edist (Fin.tail x) (Fin.tail y) ≤ W.length :=
  (sierpinskiGraph_walk_bridge_parity_bound W).1 hm

/-- Odd-bridge case of `SimpleGraph.sierpinskiGraph_walk_bridge_parity_bound`. -/
theorem sierpinskiGraph_walk_edist_le_of_odd_bridgeCount {G : SimpleGraph V} {r : ℕ}
    {x y : Fin (r + 1) → V} (W : (G.sierpinskiGraph (r + 1)).Walk x y)
    (hm : Odd (sierpinskiBridgeCount W)) :
    (G.sierpinskiGraph r).edist (Fin.tail x) (Function.const (Fin r) (y 0)) +
      (G.sierpinskiGraph r).edist (Function.const (Fin r) (x 0)) (Fin.tail y) +
      sierpinskiBridgeCount W ≤ W.length :=
  (sierpinskiGraph_walk_bridge_parity_bound W).2.1 hm

/-- Nonzero-even-bridge case of `SimpleGraph.sierpinskiGraph_walk_bridge_parity_bound`. -/
theorem sierpinskiGraph_walk_edist_le_of_even_bridgeCount {G : SimpleGraph V} {r : ℕ}
    {x y : Fin (r + 1) → V} (W : (G.sierpinskiGraph (r + 1)).Walk x y)
    (hm0 : sierpinskiBridgeCount W ≠ 0) (hmeven : Even (sierpinskiBridgeCount W)) :
    ∃ c : V, G.Adj (x 0) c ∧
      (G.sierpinskiGraph r).edist (Fin.tail x) (Function.const (Fin r) c) +
        (G.sierpinskiGraph r).edist (Function.const (Fin r) c) (Fin.tail y) +
        (G.sierpinskiGraph r).edist (Function.const (Fin r) (x 0)) (Function.const (Fin r) (y 0)) +
        sierpinskiBridgeCount W ≤ W.length :=
  (sierpinskiGraph_walk_bridge_parity_bound W).2.2 ⟨hm0, hmeven⟩

/-- **Universal isometricity of every prefix copy** (extended distance). -/
@[simp]
theorem sierpinskiGraph_succ_edist_cons (G : SimpleGraph V) (r : ℕ) (a : V) (u w : Fin r → V) :
    (G.sierpinskiGraph (r + 1)).edist (Fin.cons a u) (Fin.cons a w) =
      (G.sierpinskiGraph r).edist u w := by
  refine le_antisymm (by simpa using (G.sierpinskiPrefixEmb r a).toHom.edist_le u w)
    (le_iInf fun W ↦ ?_)
  rcases Nat.even_or_odd (sierpinskiBridgeCount W) with heven | hodd
  · rcases eq_or_ne (sierpinskiBridgeCount W) 0 with hm0 | hmne
    · simpa using (sierpinskiGraph_walk_edist_le_of_bridgeCount_eq_zero W hm0).2
    · obtain ⟨c, -, hlen⟩ := sierpinskiGraph_walk_edist_le_of_even_bridgeCount W hmne heven
      simp only [Fin.tail_cons, Fin.cons_zero, edist_self, add_zero] at hlen
      grw [SimpleGraph.edist_triangle (v := Function.const (Fin r) c)]
      exact le_self_add.trans hlen
  · have hlen := sierpinskiGraph_walk_edist_le_of_odd_bridgeCount W hodd
    simp only [Fin.cons_zero, Fin.tail_cons] at hlen
    grw [SimpleGraph.edist_triangle (v := Function.const (Fin r) a)]
    exact le_self_add.trans hlen

/-- **Universal isometricity of every prefix copy** (natural-number distance). -/
@[simp]
theorem sierpinskiGraph_succ_dist_cons (G : SimpleGraph V) (r : ℕ) (a : V) (u w : Fin r → V) :
    (G.sierpinskiGraph (r + 1)).dist (Fin.cons a u) (Fin.cons a w) =
      (G.sierpinskiGraph r).dist u w := by
  simp [SimpleGraph.dist]

end PrefixAndIsometricity

/-! ### 3. Connectedness, colorings, bipartiteness, and clique-freeness -/

section ConnectednessAndColoring

variable {V : Type*}

private lemma const_succ_eq_cons (a : V) (r : ℕ) :
    Function.const (Fin (r + 1)) a = Fin.cons a (Function.const (Fin r) a) := by
  ext i; cases i using Fin.cases <;> rfl

private lemma edist_sierpinskiGraph_zero_const (G : SimpleGraph V) (a b : V) :
    (G.sierpinskiGraph 0).edist (Function.const (Fin 0) a) (Function.const (Fin 0) b) = 0 := by
  have heq : Function.const (Fin 0) a = Function.const (Fin 0) b := Subsingleton.elim _ _
  simp [heq]

private lemma sierpinskiGraph_bridge_adj {G : SimpleGraph V} {r : ℕ} {a b : V}
    (hadj : G.Adj a b) :
    (G.sierpinskiGraph (r + 1)).Adj
      (Fin.cons a (Function.const (Fin r) b)) (Fin.cons b (Function.const (Fin r) a)) :=
  (sierpinskiGraph_succ_adj_cons_iff G r a b _ _).mpr (Or.inr ⟨hadj, rfl, rfl⟩)

/-- Extreme-vertex distance upper bound across an adjacent pair in `G`:
`(G.sierpinskiGraph r).edist (const a) (const b) ≤ 2 ^ r - 1`. -/
theorem edist_sierpinskiGraph_const_le_of_adj {G : SimpleGraph V} {a b : V}
    (hadj : G.Adj a b) (r : ℕ) :
    (G.sierpinskiGraph r).edist (Function.const (Fin r) a) (Function.const (Fin r) b) ≤
      ((2 ^ r - 1 : ℕ) : ℕ∞) := by
  induction r with
  | zero => exact (edist_sierpinskiGraph_zero_const G a b).le
  | succ r ih =>
    rw [const_succ_eq_cons a r, const_succ_eq_cons b r]
    let K : V → (Fin r → V) := Function.const (Fin r)
    have h1 : (G.sierpinskiGraph (r + 1)).edist (Fin.cons a (K a)) (Fin.cons a (K b)) ≤
        ((2 ^ r - 1 : ℕ) : ℕ∞) := by rw [sierpinskiGraph_succ_edist_cons]; exact ih
    have h2 : (G.sierpinskiGraph (r + 1)).edist (Fin.cons a (K b)) (Fin.cons b (K a)) = 1 :=
      edist_eq_one_iff_adj.mpr (sierpinskiGraph_bridge_adj hadj)
    have h3 : (G.sierpinskiGraph (r + 1)).edist (Fin.cons b (K a)) (Fin.cons b (K b)) ≤
        ((2 ^ r - 1 : ℕ) : ℕ∞) := by rw [sierpinskiGraph_succ_edist_cons]; exact ih
    have hpos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    calc
      (G.sierpinskiGraph (r + 1)).edist (Fin.cons a (K a)) (Fin.cons b (K b))
          ≤ (G.sierpinskiGraph (r + 1)).edist (Fin.cons a (K a)) (Fin.cons a (K b)) +
            (G.sierpinskiGraph (r + 1)).edist (Fin.cons a (K b)) (Fin.cons b (K b)) :=
            SimpleGraph.edist_triangle
      _ ≤ (G.sierpinskiGraph (r + 1)).edist (Fin.cons a (K a)) (Fin.cons a (K b)) +
          ((G.sierpinskiGraph (r + 1)).edist (Fin.cons a (K b)) (Fin.cons b (K a)) +
            (G.sierpinskiGraph (r + 1)).edist (Fin.cons b (K a)) (Fin.cons b (K b))) :=
          add_le_add le_rfl SimpleGraph.edist_triangle
      _ ≤ ((2 ^ r - 1 : ℕ) : ℕ∞) + (1 + ((2 ^ r - 1 : ℕ) : ℕ∞)) :=
          add_le_add h1 (add_le_add h2.le h3)
      _ = ((2 ^ (r + 1) - 1 : ℕ) : ℕ∞) := by
          norm_cast; rw [Nat.pow_succ, Nat.mul_two]; omega

private lemma edist_sierpinskiGraph_const_le_walk_length {G : SimpleGraph V} {a b : V}
    (W : G.Walk a b) (r : ℕ) :
    (G.sierpinskiGraph r).edist (Function.const (Fin r) a) (Function.const (Fin r) b) ≤
      ((2 ^ r - 1 : ℕ) : ℕ∞) * W.length := by
  induction W with
  | nil => simp
  | cons hadj W' ih =>
    grw [SimpleGraph.edist_triangle (v := Function.const (Fin r) _),
      edist_sierpinskiGraph_const_le_of_adj hadj r, ih]
    simp [mul_add, add_comm]

/-- General extreme-vertex distance upper bound in `SimpleGraph.sierpinskiGraph`:
`(G.sierpinskiGraph r).edist (const a) (const b) ≤ (2 ^ r - 1) * G.edist a b`. -/
theorem edist_sierpinskiGraph_const_le (G : SimpleGraph V) (r : ℕ) (a b : V) :
    (G.sierpinskiGraph r).edist (Function.const (Fin r) a) (Function.const (Fin r) b) ≤
      ((2 ^ r - 1 : ℕ) : ℕ∞) * G.edist a b := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp [Subsingleton.elim (Function.const (Fin 0) a) (Function.const (Fin 0) b)]
  · by_cases htop : G.edist a b = ⊤
    · have hne : (((2 ^ r - 1 : ℕ) : ℕ∞)) ≠ 0 := by
        have h2 : 2 ≤ 2 ^ r := Nat.le_self_pow hr 2
        norm_cast; omega
      rw [htop, ENat.mul_top hne]
      exact le_top
    · obtain ⟨W, hW⟩ := exists_walk_of_edist_ne_top htop
      rw [← hW]
      exact edist_sierpinskiGraph_const_le_walk_length W r

/-- Natural-number extreme-vertex distance upper bound when all pairs in `G` are reachable. -/
theorem dist_sierpinskiGraph_const_le {G : SimpleGraph V} (hr : ∀ a b : V, G.Reachable a b)
    (r : ℕ) (a b : V) :
    (G.sierpinskiGraph r).dist (Function.const (Fin r) a) (Function.const (Fin r) b) ≤
      (2 ^ r - 1) * G.dist a b := by
  have h := edist_sierpinskiGraph_const_le G r a b
  rw [← (hr a b).coe_dist_eq_edist] at h
  have hlt : ((2 ^ r - 1 : ℕ) : ℕ∞) * (G.dist a b : ℕ∞) < ⊤ := by
    rw [← Nat.cast_mul]; exact ENat.natCast_lt_top _
  have hfinite : (G.sierpinskiGraph r).edist (Function.const (Fin r) a)
      (Function.const (Fin r) b) ≠ ⊤ := (lt_of_le_of_lt h hlt).ne
  rw [← (reachable_of_edist_ne_top hfinite).coe_dist_eq_edist] at h
  exact_mod_cast h

/-- Preconnectedness of `G` passes to `G.sierpinskiGraph r` for every `r : ℕ`. -/
theorem Preconnected.sierpinskiGraph {G : SimpleGraph V} (hG : G.Preconnected) (r : ℕ) :
    (G.sierpinskiGraph r).Preconnected := by
  induction r with
  | zero => intro x y; rw [Subsingleton.elim x y]
  | succ r ih =>
    intro x y
    have h1 : (G.sierpinskiGraph (r + 1)).Reachable x (Function.const (Fin (r + 1)) (x 0)) := by
      have hmap := (ih (Fin.tail x) (Function.const (Fin r) (x 0))).map
        (G.sierpinskiPrefixEmb r (x 0)).toHom
      simpa [Fin.cons_self_tail, ← const_succ_eq_cons] using hmap
    have h2 : (G.sierpinskiGraph (r + 1)).Reachable (Function.const (Fin (r + 1)) (x 0))
        (Function.const (Fin (r + 1)) (y 0)) := by
      apply reachable_of_edist_ne_top
      have hle := edist_sierpinskiGraph_const_le G (r + 1) (x 0) (y 0)
      rw [← (hG (x 0) (y 0)).coe_dist_eq_edist] at hle
      have hlt : ((2 ^ (r + 1) - 1 : ℕ) : ℕ∞) * (G.dist (x 0) (y 0) : ℕ∞) < ⊤ := by
        rw [← Nat.cast_mul]; exact ENat.natCast_lt_top _
      exact (lt_of_le_of_lt hle hlt).ne
    have h3 : (G.sierpinskiGraph (r + 1)).Reachable (Function.const (Fin (r + 1)) (y 0)) y := by
      have hmap := (ih (Function.const (Fin r) (y 0)) (Fin.tail y)).map
        (G.sierpinskiPrefixEmb r (y 0)).toHom
      simpa [Fin.cons_self_tail, ← const_succ_eq_cons] using hmap
    exact (h1.trans h2).trans h3

/-- Connectedness of `G` passes to `G.sierpinskiGraph r` for every `r : ℕ`. -/
theorem Connected.sierpinskiGraph {G : SimpleGraph V} (hG : G.Connected) (r : ℕ) :
    (G.sierpinskiGraph r).Connected := by
  have : Nonempty V := hG.nonempty
  exact ⟨hG.preconnected.sierpinskiGraph r⟩

/-- Canonical graph homomorphism `G.sierpinskiGraph (r + 1) →g G` projecting a word to its last
coordinate `x (Fin.last r)`. -/
def sierpinskiLastHom (G : SimpleGraph V) (r : ℕ) : G.sierpinskiGraph (r + 1) →g G where
  toFun x := x (Fin.last r)
  map_rel' {x y} := fun ⟨p, _, hadj, hgt⟩ ↦ by
    rcases eq_or_lt_of_le (Fin.le_last p) with rfl | hp
    · exact hadj
    · obtain ⟨hx, hy⟩ := hgt (Fin.last r) hp
      rw [hx, hy]; exact hadj.symm

@[simp, grind =]
theorem sierpinskiLastHom_apply (G : SimpleGraph V) (r : ℕ) (x : Fin (r + 1) → V) :
    G.sierpinskiLastHom r x = x (Fin.last r) := rfl

/-- For `1 ≤ r`, `G.sierpinskiGraph r` is connected if and only if `G` is connected. -/
theorem connected_sierpinskiGraph_iff {G : SimpleGraph V} {r : ℕ} (hr : 1 ≤ r) :
    (G.sierpinskiGraph r).Connected ↔ G.Connected := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.sierpinskiGraph r⟩
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have : Nonempty V := ⟨h.nonempty.some (Fin.last k)⟩
  refine ⟨fun a b ↦ ?_⟩
  have hreach := h.preconnected (Function.const (Fin (k + 1)) a) (Function.const (Fin (k + 1)) b)
  simpa using hreach.map (G.sierpinskiLastHom k)

/-- Lifting an `α`-coloring of `G` (for nonempty `α`) to `G.sierpinskiGraph r` via the last
coordinate `x (Fin.last r)` for `r ≥ 1`, and a constant coloring for `r = 0`. -/
noncomputable def Coloring.sierpinskiGraph {G : SimpleGraph V} {α : Type*} [Nonempty α]
    (c : G.Coloring α) : (r : ℕ) → (G.sierpinskiGraph r).Coloring α
  | 0 => Coloring.mk (fun _ ↦ Classical.arbitrary α) fun hadj ↦ by simp at hadj
  | r + 1 => c.comap (G.sierpinskiLastHom r)

@[simp, grind =]
theorem Coloring.sierpinskiGraph_succ_apply {G : SimpleGraph V} {α : Type*} [Nonempty α]
    (c : G.Coloring α) (r : ℕ) (x : Fin (r + 1) → V) :
    c.sierpinskiGraph (r + 1) x = c (x (Fin.last r)) := rfl

/-- Lifting an arbitrary `α`-coloring of `G` to `G.sierpinskiGraph (r + 1)` without requiring
`Nonempty α`. -/
def Coloring.sierpinskiGraphSucc {G : SimpleGraph V} {α : Type*} (c : G.Coloring α) (r : ℕ) :
    (G.sierpinskiGraph (r + 1)).Coloring α :=
  c.comap (G.sierpinskiLastHom r)

@[simp, grind =]
theorem Coloring.sierpinskiGraphSucc_apply {G : SimpleGraph V} {α : Type*} (c : G.Coloring α)
    (r : ℕ) (x : Fin (r + 1) → V) :
    c.sierpinskiGraphSucc r x = c (x (Fin.last r)) := rfl

/-- `n`-colorability (for `n ≥ 1`) passes from `G` to `G.sierpinskiGraph r`. -/
theorem Colorable.sierpinskiGraph {G : SimpleGraph V} {n : ℕ} [NeZero n]
    (hc : G.Colorable n) (r : ℕ) : (G.sierpinskiGraph r).Colorable n := by
  cases r with
  | zero =>
    rw [sierpinskiGraph_zero_eq_bot]
    exact Colorable.mono NeZero.one_le (by simp : (⊥ : SimpleGraph (Fin 0 → V)).Colorable 1)
  | succ r => exact hc.of_hom (G.sierpinskiLastHom r)

/-- Bipartiteness passes from `G` to `G.sierpinskiGraph r` for every `r : ℕ`. -/
theorem IsBipartite.sierpinskiGraph {G : SimpleGraph V} (hbip : G.IsBipartite) (r : ℕ) :
    (G.sierpinskiGraph r).IsBipartite :=
  Colorable.sierpinskiGraph hbip r

/-- Clique-freeness (`k ≥ 2`) passes from `G` to `G.sierpinskiGraph r` for every `r : ℕ`. -/
theorem CliqueFree.sierpinskiGraph {G : SimpleGraph V} {k : ℕ} (hcf : G.CliqueFree k)
    (r : ℕ) (hk : 2 ≤ k) : (G.sierpinskiGraph r).CliqueFree k := by
  cases r with
  | zero => rw [sierpinskiGraph_zero_eq_bot]; exact cliqueFree_bot hk
  | succ r =>
    classical
    intro s hs
    let f := G.sierpinskiLastHom r
    have hinj : Set.InjOn f s := fun x hx y hy hxy ↦
      by_contra fun hne ↦ G.ne_of_adj (f.map_adj (hs.isClique hx hy hne)) hxy
    refine hcf (s.image f) ⟨?_, (Finset.card_image_of_injOn hinj).trans hs.card_eq⟩
    intro u hu v hv hne
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hu hv
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨y, hy, rfl⟩ := hv
    exact f.map_adj (hs.isClique hx hy fun h ↦ hne (congrArg f h))

end ConnectednessAndColoring

/-! ### 4. Bipartite bridge parity, cross-block distances, and $S_{C_4}^r \le Q_{2r}$ -/

section BipartiteAndHypercube

variable {V : Type*}

/-- Under a `Bool`-coloring `c : G.Coloring Bool`, a walk in `G.sierpinskiGraph (r + 1)` crosses
an odd number of bridges if and only if its endpoint blocks have opposite colors under `c`. -/
theorem odd_sierpinskiBridgeCount_iff {G : SimpleGraph V} (c : G.Coloring Bool) {r : ℕ}
    {x y : Fin (r + 1) → V} (W : (G.sierpinskiGraph (r + 1)).Walk x y) :
    Odd (sierpinskiBridgeCount W) ↔ c (x 0) ≠ c (y 0) := by
  induction W with
  | nil => simp
  | @cons x z y hadj W' ih =>
    by_cases hxz : x 0 = z 0
    · rw [sierpinskiBridgeCount_cons_of_head_eq hadj W' hxz, ih, hxz]
    · rw [sierpinskiBridgeCount_cons_of_head_ne hadj W' hxz, Nat.odd_add_one, ih]
      obtain ⟨hadj0, _, _⟩ := (sierpinskiGraph_succ_adj_of_head_ne hxz).mp hadj
      have hne : c (x 0) ≠ c (z 0) := c.valid hadj0
      cases hcx : c (x 0) <;> cases hcz : c (z 0) <;> cases hcy : c (y 0) <;> simp_all

/-- Exact extended distance between vertices in `G`-adjacent prefix blocks on a bipartite graph. -/
theorem IsBipartite.edist_sierpinskiGraph_cons_of_adj {G : SimpleGraph V}
    (hbip : G.IsBipartite) {r : ℕ} {a b : V} (hadj : G.Adj a b) (u w : Fin r → V) :
    (G.sierpinskiGraph (r + 1)).edist (Fin.cons a u) (Fin.cons b w) =
      (G.sierpinskiGraph r).edist u (Function.const (Fin r) b) + 1 +
        (G.sierpinskiGraph r).edist (Function.const (Fin r) a) w := by
  refine le_antisymm ?_ (le_iInf fun W ↦ ?_)
  · have hmid := sierpinskiGraph_bridge_adj (r := r) hadj
    let K : V → (Fin r → V) := Function.const (Fin r)
    calc
      (G.sierpinskiGraph (r + 1)).edist (Fin.cons a u) (Fin.cons b w)
          ≤ (G.sierpinskiGraph (r + 1)).edist (Fin.cons a u) (Fin.cons b (K a)) +
            (G.sierpinskiGraph (r + 1)).edist (Fin.cons b (K a)) (Fin.cons b w) :=
            SimpleGraph.edist_triangle
      _ ≤ ((G.sierpinskiGraph (r + 1)).edist (Fin.cons a u) (Fin.cons a (K b)) +
            (G.sierpinskiGraph (r + 1)).edist (Fin.cons a (K b)) (Fin.cons b (K a))) +
            (G.sierpinskiGraph (r + 1)).edist (Fin.cons b (K a)) (Fin.cons b w) :=
            add_le_add SimpleGraph.edist_triangle le_rfl
      _ = (G.sierpinskiGraph r).edist u (K b) + 1 + (G.sierpinskiGraph r).edist (K a) w := by
          rw [sierpinskiGraph_succ_edist_cons, edist_eq_one_iff_adj.mpr hmid,
            sierpinskiGraph_succ_edist_cons]
  · let c : G.Coloring Bool := G.recolorOfEquiv finTwoEquiv hbip.some
    have hodd : Odd (sierpinskiBridgeCount W) :=
      (odd_sierpinskiBridgeCount_iff c W).mpr (by simpa using c.valid hadj)
    have hm1 : (1 : ℕ∞) ≤ sierpinskiBridgeCount W := by exact_mod_cast hodd.pos
    have hlen := sierpinskiGraph_walk_edist_le_of_odd_bridgeCount W hodd
    simp only [Fin.cons_zero, Fin.tail_cons] at hlen
    grw [← hm1] at hlen
    exact le_trans (le_of_eq (by ac_rfl)) hlen

/-- Exact natural-number distance between vertices in `G`-adjacent prefix blocks on a connected
bipartite graph. -/
theorem IsBipartite.dist_sierpinskiGraph_cons_of_adj {G : SimpleGraph V}
    (hbip : G.IsBipartite) (hconn : G.Connected) {r : ℕ} {a b : V} (hadj : G.Adj a b)
    (u w : Fin r → V) :
    (G.sierpinskiGraph (r + 1)).dist (Fin.cons a u) (Fin.cons b w) =
      (G.sierpinskiGraph r).dist u (Function.const (Fin r) b) + 1 +
        (G.sierpinskiGraph r).dist (Function.const (Fin r) a) w := by
  have h := hbip.edist_sierpinskiGraph_cons_of_adj hadj u w
  have hc0 := hconn.sierpinskiGraph r
  have hc1 := hconn.sierpinskiGraph (r + 1)
  rw [← (hc1.preconnected _ _).coe_dist_eq_edist,
    ← (hc0.preconnected _ _).coe_dist_eq_edist,
    ← (hc0.preconnected _ _).coe_dist_eq_edist] at h
  exact_mod_cast h

/-- Exact extended distance between extreme constant vertices `(const a)` and `(const b)` for
adjacent `a, b` in a bipartite graph `G`: equals `2 ^ r - 1`. -/
theorem IsBipartite.edist_sierpinskiGraph_const_of_adj {G : SimpleGraph V}
    (hbip : G.IsBipartite) {r : ℕ} {a b : V} (hadj : G.Adj a b) :
    (G.sierpinskiGraph r).edist (Function.const (Fin r) a) (Function.const (Fin r) b) =
      ((2 ^ r - 1 : ℕ) : ℕ∞) := by
  induction r with
  | zero => exact edist_sierpinskiGraph_zero_const G a b
  | succ r ih =>
    rw [const_succ_eq_cons a r, const_succ_eq_cons b r,
      hbip.edist_sierpinskiGraph_cons_of_adj hadj, ih]
    have hpos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    norm_cast; rw [Nat.pow_succ, Nat.mul_two]; omega

/-- Exact natural-number distance between extreme constant vertices `(const a)` and `(const b)`
for adjacent `a, b` in a bipartite graph `G`. -/
theorem IsBipartite.dist_sierpinskiGraph_const_of_adj {G : SimpleGraph V}
    (hbip : G.IsBipartite) {r : ℕ} {a b : V} (hadj : G.Adj a b) :
    (G.sierpinskiGraph r).dist (Function.const (Fin r) a) (Function.const (Fin r) b) =
      2 ^ r - 1 := by
  rw [SimpleGraph.dist, hbip.edist_sierpinskiGraph_const_of_adj hadj, ENat.toNat_natCast]

private lemma coloring_eq_of_common_neighbor {G : SimpleGraph V} (c : G.Coloring Bool)
    {a b : V} (hne : (G.neighborSet a).Nonempty) (hcommon : ∀ v, G.Adj a v → G.Adj v b) :
    c a = c b := by
  obtain ⟨v, hv⟩ := hne
  have h1 : c a ≠ c v := c.valid hv
  have h2 : c v ≠ c b := c.valid (hcommon v hv)
  cases ha : c a <;> cases hb : c b <;> cases hcv : c v <;> simp_all

private lemma edist_sierpinskiGraph_cons_le_via_neighbor {G : SimpleGraph V} {r : ℕ}
    {a b v : V} (hav : G.Adj a v) (hvb : G.Adj v b) (u w : Fin r → V) :
    (G.sierpinskiGraph (r + 1)).edist (Fin.cons a u) (Fin.cons b w) ≤
      (G.sierpinskiGraph r).edist u (Function.const (Fin r) v) + 1 +
        (G.sierpinskiGraph r).edist (Function.const (Fin r) a) (Function.const (Fin r) b) + 1 +
        (G.sierpinskiGraph r).edist (Function.const (Fin r) v) w := by
  let K : V → (Fin r → V) := Function.const (Fin r)
  calc
    (G.sierpinskiGraph (r + 1)).edist (Fin.cons a u) (Fin.cons b w)
        ≤ (G.sierpinskiGraph (r + 1)).edist (Fin.cons a u) (Fin.cons a (K v)) +
          (G.sierpinskiGraph (r + 1)).edist (Fin.cons a (K v)) (Fin.cons b w) :=
          SimpleGraph.edist_triangle
    _ ≤ (G.sierpinskiGraph (r + 1)).edist (Fin.cons a u) (Fin.cons a (K v)) +
          ((G.sierpinskiGraph (r + 1)).edist (Fin.cons a (K v)) (Fin.cons v (K a)) +
            (G.sierpinskiGraph (r + 1)).edist (Fin.cons v (K a)) (Fin.cons b w)) :=
          add_le_add le_rfl SimpleGraph.edist_triangle
    _ ≤ (G.sierpinskiGraph (r + 1)).edist (Fin.cons a u) (Fin.cons a (K v)) +
          ((G.sierpinskiGraph (r + 1)).edist (Fin.cons a (K v)) (Fin.cons v (K a)) +
            ((G.sierpinskiGraph (r + 1)).edist (Fin.cons v (K a)) (Fin.cons v (K b)) +
              (G.sierpinskiGraph (r + 1)).edist (Fin.cons v (K b)) (Fin.cons b w))) :=
          add_le_add le_rfl (add_le_add le_rfl SimpleGraph.edist_triangle)
    _ ≤ (G.sierpinskiGraph (r + 1)).edist (Fin.cons a u) (Fin.cons a (K v)) +
          ((G.sierpinskiGraph (r + 1)).edist (Fin.cons a (K v)) (Fin.cons v (K a)) +
            ((G.sierpinskiGraph (r + 1)).edist (Fin.cons v (K a)) (Fin.cons v (K b)) +
              ((G.sierpinskiGraph (r + 1)).edist (Fin.cons v (K b)) (Fin.cons b (K v)) +
                (G.sierpinskiGraph (r + 1)).edist (Fin.cons b (K v)) (Fin.cons b w)))) :=
          add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl SimpleGraph.edist_triangle))
    _ = (G.sierpinskiGraph r).edist u (K v) + 1 + (G.sierpinskiGraph r).edist (K a) (K b) + 1 +
          (G.sierpinskiGraph r).edist (K v) w := by
        rw [sierpinskiGraph_succ_edist_cons,
          edist_eq_one_iff_adj.mpr (sierpinskiGraph_bridge_adj hav),
          sierpinskiGraph_succ_edist_cons,
          edist_eq_one_iff_adj.mpr (sierpinskiGraph_bridge_adj hvb),
          sierpinskiGraph_succ_edist_cons]
        ac_rfl

/-- Exact extended distance between extreme constant vertices `(const a)` and `(const b)` in a
bipartite graph `G` when `a ≠ b` share all neighbors of `a`: equals `2 ^ (r + 1) - 2`. -/
theorem IsBipartite.edist_sierpinskiGraph_const_of_common_neighbors {G : SimpleGraph V}
    (hbip : G.IsBipartite) {r : ℕ} {a b : V} (hab : a ≠ b)
    (hne : (G.neighborSet a).Nonempty) (hcommon : ∀ v, G.Adj a v → G.Adj v b) :
    (G.sierpinskiGraph r).edist (Function.const (Fin r) a) (Function.const (Fin r) b) =
      ((2 ^ (r + 1) - 2 : ℕ) : ℕ∞) := by
  induction r with
  | zero => exact edist_sierpinskiGraph_zero_const G a b
  | succ r ih =>
    have hpow_le : 2 ≤ 2 ^ (r + 1) := Nat.le_self_pow (Nat.succ_ne_zero r) 2
    have h1_le : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    rw [const_succ_eq_cons a r, const_succ_eq_cons b r]
    refine le_antisymm ?_ (le_iInf fun W ↦ ?_)
    · obtain ⟨v₀, hv₀⟩ := hne
      have hle := edist_sierpinskiGraph_cons_le_via_neighbor hv₀ (hcommon v₀ hv₀)
        (Function.const (Fin r) a) (Function.const (Fin r) b)
      rw [hbip.edist_sierpinskiGraph_const_of_adj hv₀, ih,
        hbip.edist_sierpinskiGraph_const_of_adj (hcommon v₀ hv₀)] at hle
      refine hle.trans_eq ?_
      norm_cast; rw [Nat.pow_succ 2 (r + 1), Nat.pow_succ 2 r]; omega
    · let c : G.Coloring Bool := G.recolorOfEquiv finTwoEquiv hbip.some
      have heven : Even (sierpinskiBridgeCount W) := Nat.not_odd_iff_even.mp fun hodd ↦
        ((odd_sierpinskiBridgeCount_iff c W).mp hodd)
          (coloring_eq_of_common_neighbor c hne hcommon)
      have hm0 : sierpinskiBridgeCount W ≠ 0 := fun h0 ↦
        hab (sierpinskiGraph_walk_edist_le_of_bridgeCount_eq_zero W h0).1
      have hm2 : (2 : ℕ∞) ≤ sierpinskiBridgeCount W := by
        obtain ⟨k, hk⟩ := heven; exact_mod_cast (by omega : 2 ≤ sierpinskiBridgeCount W)
      obtain ⟨v, hav, hlen⟩ := sierpinskiGraph_walk_edist_le_of_even_bridgeCount W hm0 heven
      have hav' : G.Adj a v := by simpa using hav
      simp only [Fin.cons_zero, Fin.tail_cons] at hlen
      rw [hbip.edist_sierpinskiGraph_const_of_adj hav',
        hbip.edist_sierpinskiGraph_const_of_adj (hcommon v hav'), ih] at hlen
      have heq : ((2 ^ (r + 2) - 2 : ℕ) : ℕ∞) = ((2 ^ r - 1 : ℕ) : ℕ∞) +
          ((2 ^ r - 1 : ℕ) : ℕ∞) + ((2 ^ (r + 1) - 2 : ℕ) : ℕ∞) + 2 := by
        norm_cast; rw [Nat.pow_succ 2 (r + 1), Nat.pow_succ 2 r]; omega
      rw [heq]
      exact (add_le_add_right hm2 _).trans hlen

/-- Exact natural-number distance between extreme constant vertices `(const a)` and `(const b)`
when `a ≠ b` share all neighbors of `a` in a bipartite graph `G`. -/
theorem IsBipartite.dist_sierpinskiGraph_const_of_common_neighbors {G : SimpleGraph V}
    (hbip : G.IsBipartite) {r : ℕ} {a b : V} (hab : a ≠ b)
    (hne : (G.neighborSet a).Nonempty) (hcommon : ∀ v, G.Adj a v → G.Adj v b) :
    (G.sierpinskiGraph r).dist (Function.const (Fin r) a) (Function.const (Fin r) b) =
      2 ^ (r + 1) - 2 := by
  rw [SimpleGraph.dist, hbip.edist_sierpinskiGraph_const_of_common_neighbors hab hne hcommon,
    ENat.toNat_natCast]

/-- Exact same-color cross-block extended distance in `G.sierpinskiGraph (r + 1)` on a bipartite
graph `G` when `a ≠ b` share all neighbors of `a`. -/
theorem IsBipartite.edist_sierpinskiGraph_cons_of_common_neighbors {G : SimpleGraph V}
    (hbip : G.IsBipartite) {r : ℕ} {a b : V} (hab : a ≠ b)
    (hne : (G.neighborSet a).Nonempty) (hcommon : ∀ v, G.Adj a v → G.Adj v b)
    (u w : Fin r → V) :
    (G.sierpinskiGraph (r + 1)).edist (Fin.cons a u) (Fin.cons b w) =
      ((2 ^ (r + 1) : ℕ) : ℕ∞) +
        sInf ((fun v : V ↦ (G.sierpinskiGraph r).edist u (Function.const (Fin r) v) +
          (G.sierpinskiGraph r).edist (Function.const (Fin r) v) w) '' G.neighborSet a) := by
  have hpow_le : 2 ≤ 2 ^ (r + 1) := Nat.le_self_pow (Nat.succ_ne_zero r) 2
  have hconst := hbip.edist_sierpinskiGraph_const_of_common_neighbors (r := r) hab hne hcommon
  refine le_antisymm ?_ (le_iInf fun W ↦ ?_)
  · rw [ENat.add_sInf]
    refine le_iInf₂ fun d hd ↦ ?_
    obtain ⟨v, hv, rfl⟩ := hd
    have hle := edist_sierpinskiGraph_cons_le_via_neighbor hv (hcommon v hv) u w
    rw [hconst] at hle
    have hadd : (1 : ℕ∞) + ((2 ^ (r + 1) - 2 : ℕ) : ℕ∞) + 1 = ((2 ^ (r + 1) : ℕ) : ℕ∞) := by
      norm_cast; omega
    calc
      (G.sierpinskiGraph (r + 1)).edist (Fin.cons a u) (Fin.cons b w)
          ≤ (1 + ((2 ^ (r + 1) - 2 : ℕ) : ℕ∞) + 1) +
              ((G.sierpinskiGraph r).edist u (Function.const (Fin r) v) +
                (G.sierpinskiGraph r).edist (Function.const (Fin r) v) w) :=
            hle.trans_eq (by ac_rfl)
      _ = ((2 ^ (r + 1) : ℕ) : ℕ∞) +
            ((G.sierpinskiGraph r).edist u (Function.const (Fin r) v) +
              (G.sierpinskiGraph r).edist (Function.const (Fin r) v) w) := by rw [hadd]
  · let c : G.Coloring Bool := G.recolorOfEquiv finTwoEquiv hbip.some
    have heven : Even (sierpinskiBridgeCount W) := Nat.not_odd_iff_even.mp fun hodd ↦
      ((odd_sierpinskiBridgeCount_iff c W).mp hodd)
        (coloring_eq_of_common_neighbor c hne hcommon)
    have hm0 : sierpinskiBridgeCount W ≠ 0 := fun h0 ↦
      hab (sierpinskiGraph_walk_edist_le_of_bridgeCount_eq_zero W h0).1
    have hm2 : (2 : ℕ∞) ≤ sierpinskiBridgeCount W := by
      obtain ⟨k, hk⟩ := heven; exact_mod_cast (by omega : 2 ≤ sierpinskiBridgeCount W)
    obtain ⟨v, hv, hlen⟩ := sierpinskiGraph_walk_edist_le_of_even_bridgeCount W hm0 heven
    simp only [Fin.cons_zero, Fin.tail_cons] at hlen
    rw [hconst] at hlen
    have hsInf : sInf ((fun x : V ↦ (G.sierpinskiGraph r).edist u (Function.const (Fin r) x) +
          (G.sierpinskiGraph r).edist (Function.const (Fin r) x) w) '' G.neighborSet a) ≤
        (G.sierpinskiGraph r).edist u (Function.const (Fin r) v) +
          (G.sierpinskiGraph r).edist (Function.const (Fin r) v) w := sInf_le ⟨v, hv, rfl⟩
    have hpow2 : ((2 ^ (r + 1) : ℕ) : ℕ∞) = ((2 ^ (r + 1) - 2 : ℕ) : ℕ∞) + 2 := by
      norm_cast; omega
    grw [hsInf, hpow2, hm2]
    exact le_trans (le_of_eq (by ac_rfl)) hlen

/-- Exact natural-number same-color cross-block distance in `G.sierpinskiGraph (r + 1)` on a
connected bipartite graph `G` when `a ≠ b` share all neighbors of `a`. -/
theorem IsBipartite.dist_sierpinskiGraph_cons_of_common_neighbors {G : SimpleGraph V}
    (hbip : G.IsBipartite) (hconn : G.Connected) {r : ℕ} {a b : V} (hab : a ≠ b)
    (hne : (G.neighborSet a).Nonempty) (hcommon : ∀ v, G.Adj a v → G.Adj v b)
    (u w : Fin r → V) :
    (G.sierpinskiGraph (r + 1)).dist (Fin.cons a u) (Fin.cons b w) =
      2 ^ (r + 1) +
        sInf ((fun v : V ↦ (G.sierpinskiGraph r).dist u (Function.const (Fin r) v) +
          (G.sierpinskiGraph r).dist (Function.const (Fin r) v) w) '' G.neighborSet a) := by
  have h := hbip.edist_sierpinskiGraph_cons_of_common_neighbors hab hne hcommon u w
  have hc0 := hconn.sierpinskiGraph r
  have hc1 := hconn.sierpinskiGraph (r + 1)
  have hcoe_img :
      ((fun v : V ↦ (G.sierpinskiGraph r).edist u (Function.const (Fin r) v) +
          (G.sierpinskiGraph r).edist (Function.const (Fin r) v) w) '' G.neighborSet a) =
        (Nat.cast : ℕ → ℕ∞) ''
          ((fun v : V ↦ (G.sierpinskiGraph r).dist u (Function.const (Fin r) v) +
            (G.sierpinskiGraph r).dist (Function.const (Fin r) v) w) '' G.neighborSet a) := by
    rw [← Set.image_comp]
    refine Set.image_congr fun v _ ↦ by
      rw [Function.comp_apply, Nat.cast_add, (hc0.preconnected _ _).coe_dist_eq_edist,
        (hc0.preconnected _ _).coe_dist_eq_edist]
  have hsne := hne.image (fun v : V ↦ (G.sierpinskiGraph r).dist u (Function.const (Fin r) v) +
      (G.sierpinskiGraph r).dist (Function.const (Fin r) v) w)
  have heq : ((G.sierpinskiGraph (r + 1)).dist (Fin.cons a u) (Fin.cons b w) : ℕ∞) =
      ((2 ^ (r + 1) +
        sInf ((fun v : V ↦ (G.sierpinskiGraph r).dist u (Function.const (Fin r) v) +
          (G.sierpinskiGraph r).dist (Function.const (Fin r) v) w) ''
          G.neighborSet a) : ℕ) : ℕ∞) := by
    rw [(hc1.preconnected _ _).coe_dist_eq_edist, h, hcoe_img, sInf_image,
      ← ENat.natCast_sInf hsne, Nat.cast_add]
  exact Nat.cast_injective heq

/-- Binary `min` specialization of
`SimpleGraph.IsBipartite.dist_sierpinskiGraph_cons_of_common_neighbors` when
`G.neighborSet a = {c₁, c₂}`. -/
theorem IsBipartite.dist_sierpinskiGraph_cons_of_two_common_neighbors {G : SimpleGraph V}
    (hbip : G.IsBipartite) (hconn : G.Connected) {r : ℕ} {a b c₁ c₂ : V} (hab : a ≠ b)
    (hneigh : G.neighborSet a = {c₁, c₂}) (hcommon : ∀ v, G.Adj a v → G.Adj v b)
    (u w : Fin r → V) :
    (G.sierpinskiGraph (r + 1)).dist (Fin.cons a u) (Fin.cons b w) =
      2 ^ (r + 1) +
        min
          ((G.sierpinskiGraph r).dist u (Function.const (Fin r) c₁) +
            (G.sierpinskiGraph r).dist (Function.const (Fin r) c₁) w)
          ((G.sierpinskiGraph r).dist u (Function.const (Fin r) c₂) +
            (G.sierpinskiGraph r).dist (Function.const (Fin r) c₂) w) := by
  have hne : (G.neighborSet a).Nonempty := ⟨c₁, by simp [hneigh]⟩
  rw [hbip.dist_sierpinskiGraph_cons_of_common_neighbors hconn hab hne hcommon u w, hneigh,
    Set.image_pair]
  congr 1
  apply le_antisymm
  · exact le_min (Nat.sInf_le (Set.mem_insert _ _))
      (Nat.sInf_le (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  · refine le_csInf (Set.insert_nonempty _ _) ?_
    rintro d (rfl | rfl) <;> [exact min_le_left _ _; exact min_le_right _ _]

private lemma isBipartite_cycleGraph_four : (cycleGraph 4).IsBipartite :=
  ⟨Coloring.mk (fun i ↦ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩) (by decide)⟩

/-- Exact cross-block distance between opposite blocks `a` and `a + 2` in
`(cycleGraph 4).sierpinskiGraph (r + 1)`. -/
theorem dist_sierpinskiGraph_cycleGraph_four_cons_add_two (r : ℕ) (a : Fin 4)
    (u w : Fin r → Fin 4) :
    ((cycleGraph 4).sierpinskiGraph (r + 1)).dist (Fin.cons a u) (Fin.cons (a + 2) w) =
      2 ^ (r + 1) +
        min
          (((cycleGraph 4).sierpinskiGraph r).dist u (Function.const (Fin r) (a + 1)) +
            ((cycleGraph 4).sierpinskiGraph r).dist (Function.const (Fin r) (a + 1)) w)
          (((cycleGraph 4).sierpinskiGraph r).dist u (Function.const (Fin r) (a + 3)) +
            ((cycleGraph 4).sierpinskiGraph r).dist (Function.const (Fin r) (a + 3)) w) := by
  have hconn : (cycleGraph 4).Connected := connected_cycleGraph_add_one (n := 3)
  have hab : a ≠ a + 2 := by fin_cases a <;> decide
  have hneigh : (cycleGraph 4).neighborSet a = {a + 1, a + 3} := by
    rw [cycleGraph_neighborSet]; ext v; fin_cases a <;> fin_cases v <;> decide
  have hcommon : ∀ v, (cycleGraph 4).Adj a v → (cycleGraph 4).Adj v (a + 2) := by
    intro v hv
    have hmem : v ∈ ({a + 1, a + 3} : Set (Fin 4)) := hneigh ▸ hv
    rcases hmem with rfl | rfl
    · have h2 := TauCeti.cycleGraph_adj_add_one (m := 4) (by decide) (a + 1)
      rwa [show a + 1 + 1 = a + 2 from by fin_cases a <;> rfl] at h2
    · have h4 := TauCeti.cycleGraph_adj_add_one (m := 4) (by decide) (a + 2)
      rw [show a + 2 + 1 = a + 3 from by fin_cases a <;> rfl] at h4
      exact h4.symm
  exact isBipartite_cycleGraph_four.dist_sierpinskiGraph_cons_of_two_common_neighbors
    hconn hab hneigh hcommon u w

/-- The 2-bit Gray-code bijection `Fin 4 ≃ Bool × Bool` sending
`0 ↦ (false, false)`, `1 ↦ (false, true)`, `2 ↦ (true, true)`, `3 ↦ (true, false)`. -/
def finFourGrayEquiv : Fin 4 ≃ Bool × Bool where
  toFun
    | 0 => (false, false)
    | 1 => (false, true)
    | 2 => (true, true)
    | 3 => (true, false)
  invFun
    | (false, false) => 0
    | (false, true) => 1
    | (true, true) => 2
    | (true, false) => 3
  left_inv a := by fin_cases a <;> rfl
  right_inv p := by rcases p with ⟨⟨⟩, ⟨⟩⟩ <;> rfl

@[simp, grind =] theorem finFourGrayEquiv_zero : finFourGrayEquiv 0 = (false, false) := rfl

@[simp, grind =] theorem finFourGrayEquiv_one : finFourGrayEquiv 1 = (false, true) := rfl

@[simp, grind =] theorem finFourGrayEquiv_two : finFourGrayEquiv 2 = (true, true) := rfl

@[simp, grind =] theorem finFourGrayEquiv_three : finFourGrayEquiv 3 = (true, false) := rfl

/-- Under `finFourGrayEquiv`, adjacency in `cycleGraph 4` holds if and only if the two 2-bit
images differ in exactly one coordinate. -/
theorem finFourGrayEquiv_cycleGraph_adj_iff (a b : Fin 4) :
    (cycleGraph 4).Adj a b ↔
      ((finFourGrayEquiv a).1 ≠ (finFourGrayEquiv b).1 ∧
        (finFourGrayEquiv a).2 = (finFourGrayEquiv b).2) ∨
      ((finFourGrayEquiv a).1 = (finFourGrayEquiv b).1 ∧
        (finFourGrayEquiv a).2 ≠ (finFourGrayEquiv b).2) := by
  fin_cases a <;> fin_cases b <;> decide

/-- Cumulative XOR decoder for 2-bit blocks of a vector `y : Fin (2 * r) → Bool` at step `k`. -/
def sierpinskiSquareCumXor {r : ℕ} (y : Fin (2 * r) → Bool) : ℕ → Bool × Bool
  | 0 => if h : 0 < r then (y ⟨0, by omega⟩, y ⟨1, by omega⟩) else (false, false)
  | k + 1 =>
      if h : k + 1 < r then
        let prev := sierpinskiSquareCumXor y k
        (xor prev.1 (y ⟨2 * (k + 1), by omega⟩),
          xor prev.2 (y ⟨2 * (k + 1) + 1, by omega⟩))
      else (false, false)

@[simp]
theorem sierpinskiSquareCumXor_zero {r : ℕ} (y : Fin (2 * r) → Bool) (h : 0 < r) :
    sierpinskiSquareCumXor y 0 = (y ⟨0, by omega⟩, y ⟨1, by omega⟩) := by
  simp [sierpinskiSquareCumXor, h]

@[simp]
theorem sierpinskiSquareCumXor_succ {r : ℕ} (y : Fin (2 * r) → Bool) {k : ℕ} (h : k + 1 < r) :
    sierpinskiSquareCumXor y (k + 1) =
      (xor (sierpinskiSquareCumXor y k).1 (y ⟨2 * (k + 1), by omega⟩),
        xor (sierpinskiSquareCumXor y k).2 (y ⟨2 * (k + 1) + 1, by omega⟩)) := by
  simp [sierpinskiSquareCumXor, h]

private lemma bool_xor_cancel_left (a b : Bool) : xor a (xor a b) = b := by
  rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

/-- Consecutive-XOR Gray-code bit encoding `(Fin r → Fin 4) → (Fin (2 * r) → Bool)`. -/
def sierpinskiSquareGrayEncode (r : ℕ) (x : Fin r → Fin 4) (i : Fin (2 * r)) : Bool :=
  let j : Fin r := ⟨i.val / 2, by have := i.isLt; omega⟩
  if j.val = 0 then
    if i.val % 2 = 0 then (finFourGrayEquiv (x j)).1 else (finFourGrayEquiv (x j)).2
  else
    let prev := finFourGrayEquiv (x ⟨j.val - 1, by have := j.isLt; omega⟩)
    if i.val % 2 = 0 then xor prev.1 (finFourGrayEquiv (x j)).1
    else xor prev.2 (finFourGrayEquiv (x j)).2

private lemma sierpinskiSquareGrayEncode_even {r : ℕ} (x : Fin r → Fin 4) (j : Fin r)
    (hj : 2 * j.val < 2 * r := by have := j.isLt; omega) :
    sierpinskiSquareGrayEncode r x ⟨2 * j.val, hj⟩ =
      if j.val = 0 then (finFourGrayEquiv (x j)).1
      else xor (finFourGrayEquiv (x ⟨j.val - 1, by have := j.isLt; omega⟩)).1
        (finFourGrayEquiv (x j)).1 := by
  unfold sierpinskiSquareGrayEncode
  have hdiv : (2 * j.val) / 2 = j.val := by omega
  have hmod : (2 * j.val) % 2 = 0 := by omega
  dsimp only
  simp only [hdiv, hmod, ↓reduceIte]

private lemma sierpinskiSquareGrayEncode_odd {r : ℕ} (x : Fin r → Fin 4) (j : Fin r)
    (hj : 2 * j.val + 1 < 2 * r := by have := j.isLt; omega) :
    sierpinskiSquareGrayEncode r x ⟨2 * j.val + 1, hj⟩ =
      if j.val = 0 then (finFourGrayEquiv (x j)).2
      else xor (finFourGrayEquiv (x ⟨j.val - 1, by have := j.isLt; omega⟩)).2
        (finFourGrayEquiv (x j)).2 := by
  unfold sierpinskiSquareGrayEncode
  have hdiv : (2 * j.val + 1) / 2 = j.val := by omega
  have hmod : (2 * j.val + 1) % 2 ≠ 0 := by omega
  dsimp only
  simp only [hdiv, hmod, ↓reduceIte]

private lemma sierpinskiSquareCumXor_encode {r : ℕ} (x : Fin r → Fin 4) :
    ∀ k : ℕ, ∀ hk : k < r,
      sierpinskiSquareCumXor (sierpinskiSquareGrayEncode r x) k = finFourGrayEquiv (x ⟨k, hk⟩)
  | 0, hk => by
    have h0 := sierpinskiSquareGrayEncode_even x ⟨0, hk⟩ (by omega)
    have h1 := sierpinskiSquareGrayEncode_odd x ⟨0, hk⟩ (by omega)
    dsimp at h0 h1
    rw [sierpinskiSquareCumXor_zero _ hk]
    ext <;> simp [h0, h1]
  | k + 1, hk => by
    have hk' : k < r := Nat.lt_of_succ_lt hk
    have ih := sierpinskiSquareCumXor_encode x k hk'
    have h0 := sierpinskiSquareGrayEncode_even x ⟨k + 1, hk⟩ (by omega)
    have h1 := sierpinskiSquareGrayEncode_odd x ⟨k + 1, hk⟩ (by omega)
    dsimp at h0 h1
    rw [sierpinskiSquareCumXor_succ _ hk, ih, h0, h1]
    ext <;> simp

/-- Consecutive-XOR Gray-code bijection `(Fin r → Fin 4) ≃ (Fin (2 * r) → Bool)`. -/
def sierpinskiSquareHypercubeEquiv (r : ℕ) : (Fin r → Fin 4) ≃ (Fin (2 * r) → Bool) where
  toFun := sierpinskiSquareGrayEncode r
  invFun y j := finFourGrayEquiv.symm (sierpinskiSquareCumXor y j.val)
  left_inv x := funext fun j ↦ by
    dsimp only
    rw [sierpinskiSquareCumXor_encode x j.val j.isLt, finFourGrayEquiv.symm_apply_apply]
  right_inv y := funext fun i ↦ by
    dsimp only
    have hi_lt := i.isLt
    let j : Fin r := ⟨i.val / 2, by omega⟩
    have hj_lt := j.isLt
    by_cases hm : i.val % 2 = 0
    · have hi_eq : i = ⟨2 * j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      rw [hi_eq, sierpinskiSquareGrayEncode_even]
      rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
      · simp only [hj0, ↓reduceIte, finFourGrayEquiv.apply_symm_apply,
          sierpinskiSquareCumXor_zero y (by omega)]
      · obtain ⟨k, hk⟩ : ∃ k, j.val = k + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hjpos)
        have hkr : k + 1 < r := hk ▸ hj_lt
        simp only [hk, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          finFourGrayEquiv.apply_symm_apply, Nat.add_sub_cancel,
          sierpinskiSquareCumXor_succ y hkr]
        exact bool_xor_cancel_left _ _
    · have hi_eq : i = ⟨2 * j.val + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      rw [hi_eq, sierpinskiSquareGrayEncode_odd]
      rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
      · simp only [hj0, ↓reduceIte, finFourGrayEquiv.apply_symm_apply,
          sierpinskiSquareCumXor_zero y (by omega)]
      · obtain ⟨k, hk⟩ : ∃ k, j.val = k + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hjpos)
        have hkr : k + 1 < r := hk ▸ hj_lt
        simp only [hk, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          finFourGrayEquiv.apply_symm_apply, Nat.add_sub_cancel,
          sierpinskiSquareCumXor_succ y hkr]
        exact bool_xor_cancel_left _ _

@[simp, grind =]
theorem sierpinskiSquareHypercubeEquiv_apply (r : ℕ) (x : Fin r → Fin 4) (i : Fin (2 * r)) :
    sierpinskiSquareHypercubeEquiv r x i = sierpinskiSquareGrayEncode r x i := rfl

private lemma sierpinskiSquareHypercubeEquiv_even {r : ℕ} (x : Fin r → Fin 4) (j : Fin r)
    (hj : 2 * j.val < 2 * r) :
    sierpinskiSquareHypercubeEquiv r x ⟨2 * j.val, hj⟩ =
      if j.val = 0 then (finFourGrayEquiv (x j)).1
      else xor (finFourGrayEquiv (x ⟨j.val - 1, by have := j.isLt; omega⟩)).1
        (finFourGrayEquiv (x j)).1 :=
  sierpinskiSquareGrayEncode_even x j hj

private lemma sierpinskiSquareHypercubeEquiv_odd {r : ℕ} (x : Fin r → Fin 4) (j : Fin r)
    (hj : 2 * j.val + 1 < 2 * r) :
    sierpinskiSquareHypercubeEquiv r x ⟨2 * j.val + 1, hj⟩ =
      if j.val = 0 then (finFourGrayEquiv (x j)).2
      else xor (finFourGrayEquiv (x ⟨j.val - 1, by have := j.isLt; omega⟩)).2
        (finFourGrayEquiv (x j)).2 :=
  sierpinskiSquareGrayEncode_odd x j hj

private lemma sierpinskiSquareHypercubeEquiv_const_zero (r : ℕ) :
    sierpinskiSquareHypercubeEquiv r (Function.const (Fin r) (0 : Fin 4)) = fun _ ↦ false := by
  ext i
  simp only [sierpinskiSquareHypercubeEquiv_apply, sierpinskiSquareGrayEncode,
    Function.const_apply, finFourGrayEquiv_zero]
  split_ifs <;> rfl

private lemma sierpinskiSquare_adj_block_diff {r : ℕ} {x y : Fin r → Fin 4}
    (hxy : ((cycleGraph 4).sierpinskiGraph r).Adj x y) :
    ∃ p : Fin r,
      (∀ j : Fin r, j ≠ p →
        (sierpinskiSquareHypercubeEquiv r x ⟨2 * j.val, by have := j.isLt; omega⟩ =
            sierpinskiSquareHypercubeEquiv r y ⟨2 * j.val, by have := j.isLt; omega⟩ ∧
          sierpinskiSquareHypercubeEquiv r x ⟨2 * j.val + 1, by have := j.isLt; omega⟩ =
            sierpinskiSquareHypercubeEquiv r y ⟨2 * j.val + 1, by have := j.isLt; omega⟩)) ∧
      ((sierpinskiSquareHypercubeEquiv r x ⟨2 * p.val, by have := p.isLt; omega⟩ ≠
            sierpinskiSquareHypercubeEquiv r y ⟨2 * p.val, by have := p.isLt; omega⟩ ∧
          sierpinskiSquareHypercubeEquiv r x ⟨2 * p.val + 1, by have := p.isLt; omega⟩ =
            sierpinskiSquareHypercubeEquiv r y ⟨2 * p.val + 1, by have := p.isLt; omega⟩) ∨
        (sierpinskiSquareHypercubeEquiv r x ⟨2 * p.val, by have := p.isLt; omega⟩ =
            sierpinskiSquareHypercubeEquiv r y ⟨2 * p.val, by have := p.isLt; omega⟩ ∧
          sierpinskiSquareHypercubeEquiv r x ⟨2 * p.val + 1, by have := p.isLt; omega⟩ ≠
            sierpinskiSquareHypercubeEquiv r y ⟨2 * p.val + 1, by have := p.isLt; omega⟩)) := by
  obtain ⟨p, hlt, hadj, hgt⟩ := hxy
  refine ⟨p, fun j hj ↦ ?_, ?_⟩
  · simp only [sierpinskiSquareHypercubeEquiv_even, sierpinskiSquareHypercubeEquiv_odd]
    rcases lt_or_gt_of_ne hj with hjp | hpj
    · have hxj := hlt j hjp
      by_cases hjz : j.val = 0
      · simp [hjz, hxj]
      · have hjprev : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin r) < p := by
          change j.val - 1 < p.val; have := Fin.lt_def.mp hjp; omega
        simp [hjz, hxj, hlt _ hjprev]
    · have hj_nz : j.val ≠ 0 := by have := Fin.lt_def.mp hpj; omega
      simp only [hj_nz, ↓reduceIte]
      have hxj := hgt j hpj
      by_cases hprev_eq : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin r) = p
      · rw [hprev_eq, hxj.1, hxj.2]; constructor <;> exact Bool.xor_comm _ _
      · have hprev_gt : p < ⟨j.val - 1, by have := j.isLt; omega⟩ := by
          change p.val < j.val - 1
          have hpj' := Fin.lt_def.mp hpj
          have hne' : j.val - 1 ≠ p.val := fun h ↦ hprev_eq (Fin.ext h)
          omega
        have hxprev := hgt _ hprev_gt
        rw [hxprev.1, hxprev.2, hxj.1, hxj.2]
        simp
  · have hgray := (finFourGrayEquiv_cycleGraph_adj_iff (x p) (y p)).mp hadj
    simp only [sierpinskiSquareHypercubeEquiv_even, sierpinskiSquareHypercubeEquiv_odd]
    by_cases hpz : p.val = 0
    · simpa [hpz] using hgray
    · have hprev_lt : (⟨p.val - 1, by have := p.isLt; omega⟩ : Fin r) < p := by
        change p.val - 1 < p.val; omega
      simp only [hpz, ↓reduceIte, hlt _ hprev_lt]
      rcases hgray with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        refine ⟨fun heq ↦ h1 ?_, by rw [h2]⟩
        simpa [bool_xor_cancel_left] using
          congrArg (xor (finFourGrayEquiv (y ⟨p.val - 1, by have := p.isLt; omega⟩)).1) heq
      · right
        refine ⟨by rw [h1], fun heq ↦ h2 ?_⟩
        simpa [bool_xor_cancel_left] using
          congrArg (xor (finFourGrayEquiv (y ⟨p.val - 1, by have := p.isLt; omega⟩)).2) heq

/-- Graph homomorphism `(cycleGraph 4).sierpinskiGraph r →g hypercubeGraph (2 * r)` realized by
the consecutive-XOR Gray-code bijection `SimpleGraph.sierpinskiSquareHypercubeEquiv`. -/
def sierpinskiSquareToHypercubeHom (r : ℕ) :
    (cycleGraph 4).sierpinskiGraph r →g hypercubeGraph (2 * r) where
  toFun := sierpinskiSquareHypercubeEquiv r
  map_rel' {x y} hadj := by
    obtain ⟨p, heq, hdiff⟩ := sierpinskiSquare_adj_block_diff hadj
    have hp_lt := p.isLt
    rw [hypercubeGraph_adj]
    rcases hdiff with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · refine ⟨⟨2 * p.val, by omega⟩, h0, fun i hi ↦ ?_⟩
      have hi_lt := i.isLt
      let j : Fin r := ⟨i.val / 2, by omega⟩
      have hj_lt := j.isLt
      by_cases hjp : j = p
      · have hj_val : i.val / 2 = p.val := by simpa [j] using congrArg Fin.val hjp
        have hi_ne : i.val ≠ 2 * p.val := fun h ↦ hi (Fin.ext h)
        have hi1 : i = ⟨2 * p.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi1]; exact h1
      · have hjeq := heq j hjp
        by_cases him : i.val % 2 = 0
        · have hi0 : i = ⟨2 * j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
          rw [hi0]; exact hjeq.1
        · have hi1 : i = ⟨2 * j.val + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
          rw [hi1]; exact hjeq.2
    · refine ⟨⟨2 * p.val + 1, by omega⟩, h1, fun i hi ↦ ?_⟩
      have hi_lt := i.isLt
      let j : Fin r := ⟨i.val / 2, by omega⟩
      have hj_lt := j.isLt
      by_cases hjp : j = p
      · have hj_val : i.val / 2 = p.val := by simpa [j] using congrArg Fin.val hjp
        have hi_ne : i.val ≠ 2 * p.val + 1 := fun h ↦ hi (Fin.ext h)
        have hi0 : i = ⟨2 * p.val, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi0]; exact h0
      · have hjeq := heq j hjp
        by_cases him : i.val % 2 = 0
        · have hi0 : i = ⟨2 * j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
          rw [hi0]; exact hjeq.1
        · have hi1 : i = ⟨2 * j.val + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
          rw [hi1]; exact hjeq.2

@[simp, grind =]
theorem sierpinskiSquareToHypercubeHom_apply (r : ℕ) (x : Fin r → Fin 4) :
    sierpinskiSquareToHypercubeHom r x = sierpinskiSquareHypercubeEquiv r x := rfl

/-- `(cycleGraph 4).sierpinskiGraph r` embeds as a spanning subgraph of `hypercubeGraph (2 * r)`
via the consecutive-XOR Gray-code bijection `SimpleGraph.sierpinskiSquareHypercubeEquiv`. -/
theorem map_sierpinskiSquareHypercubeEquiv_le_hypercubeGraph (r : ℕ) :
    ((cycleGraph 4).sierpinskiGraph r).map (sierpinskiSquareHypercubeEquiv r).toEmbedding ≤
      hypercubeGraph (2 * r) :=
  (sierpinskiSquareToHypercubeHom r).map_le

end BipartiteAndHypercube

/-! ### 5. Concrete witnesses on $S_{C_4}^2$ -/

section Witnesses

/-- Positive connectedness witness: `(cycleGraph 4).sierpinskiGraph 2` is connected. -/
theorem connected_sierpinskiGraph_cycleGraph_four_two :
    ((cycleGraph 4).sierpinskiGraph 2).Connected :=
  (connected_cycleGraph_add_one (n := 3)).sierpinskiGraph 2

/-- Positive bipartiteness witness: `(cycleGraph 4).sierpinskiGraph 2` is bipartite. -/
theorem isBipartite_sierpinskiGraph_cycleGraph_four_two :
    ((cycleGraph 4).sierpinskiGraph 2).IsBipartite :=
  isBipartite_cycleGraph_four.sierpinskiGraph 2

/-- Triangle-free witness: `(cycleGraph 4).sierpinskiGraph 2` satisfies `CliqueFree 3`. -/
theorem cliqueFree_sierpinskiGraph_cycleGraph_four_two :
    ((cycleGraph 4).sierpinskiGraph 2).CliqueFree 3 :=
  (isBipartite_cycleGraph_four.cliqueFree (by decide)).sierpinskiGraph 2 (by decide)

/-- Exact corner-to-corner distance witness: `dist ![0, 0] ![2, 2] = 6` in
`(cycleGraph 4).sierpinskiGraph 2`. -/
theorem dist_sierpinskiGraph_cycleGraph_four_two_corners :
    ((cycleGraph 4).sierpinskiGraph 2).dist ![0, 0] ![2, 2] = 6 := by
  have h0 : (![0, 0] : Fin 2 → Fin 4) = Fin.cons 0 (Function.const (Fin 1) 0) := by
    ext i; fin_cases i <;> rfl
  have h2 : (![2, 2] : Fin 2 → Fin 4) = Fin.cons (0 + 2 : Fin 4) (Function.const (Fin 1) 2) := by
    ext i; fin_cases i <;> rfl
  have h10 : (cycleGraph 4).Adj 0 1 := TauCeti.cycleGraph_adj_add_one (m := 4) (by decide) 0
  have h12 : (cycleGraph 4).Adj 1 2 := TauCeti.cycleGraph_adj_add_one (m := 4) (by decide) 1
  have h32 : (cycleGraph 4).Adj 3 2 :=
    (TauCeti.cycleGraph_adj_add_one (m := 4) (by decide) 2).symm
  have h03 : (cycleGraph 4).Adj 0 3 :=
    (TauCeti.cycleGraph_adj_add_one (m := 4) (by decide) 3).symm
  have h01 : (0 + 1 : Fin 4) = 1 := rfl
  have h03' : (0 + 3 : Fin 4) = 3 := rfl
  rw [h0, h2, dist_sierpinskiGraph_cycleGraph_four_cons_add_two 1 0 _ _, h01, h03',
    isBipartite_cycleGraph_four.dist_sierpinskiGraph_const_of_adj h10,
    isBipartite_cycleGraph_four.dist_sierpinskiGraph_const_of_adj h12,
    isBipartite_cycleGraph_four.dist_sierpinskiGraph_const_of_adj h03,
    isBipartite_cycleGraph_four.dist_sierpinskiGraph_const_of_adj h32]
  norm_num

/-- Strict spanning-subgraph witness: `(cycleGraph 4).sierpinskiGraph 2` embeds as a proper
spanning subgraph of `hypercubeGraph 4`. -/
theorem map_sierpinskiSquareHypercubeEquiv_two_lt_hypercubeGraph_four :
    ((cycleGraph 4).sierpinskiGraph 2).map (sierpinskiSquareHypercubeEquiv 2).toEmbedding <
      hypercubeGraph 4 := by
  refine lt_of_le_of_ne (map_sierpinskiSquareHypercubeEquiv_le_hypercubeGraph 2) fun heq ↦ ?_
  let x₀ : Fin 2 → Fin 4 := Function.const (Fin 2) 0
  let y₀ : Fin 2 → Fin 4 := ![3, 3]
  have hx₀ : sierpinskiSquareHypercubeEquiv 2 x₀ = fun _ ↦ false :=
    sierpinskiSquareHypercubeEquiv_const_zero 2
  have hy₀ : sierpinskiSquareHypercubeEquiv 2 y₀ =
      Function.update (fun _ : Fin 4 ↦ false) 0 true := by
    ext i; fin_cases i <;> decide
  have hadj_q4 : (hypercubeGraph 4).Adj
      (sierpinskiSquareHypercubeEquiv 2 x₀) (sierpinskiSquareHypercubeEquiv 2 y₀) := by
    rw [hx₀, hy₀]
    exact adj_hypercubeGraph_update (fun _ ↦ false) 0 (by decide)
  rw [← heq, SimpleGraph.map_adj] at hadj_q4
  obtain ⟨a, b, hab, ha, hb⟩ := hadj_q4
  have hax : a = x₀ := (sierpinskiSquareHypercubeEquiv 2).injective ha
  have hby : b = y₀ := (sierpinskiSquareHypercubeEquiv 2).injective hb
  subst hax hby
  rw [sierpinskiGraph_adj_iff] at hab
  obtain ⟨p, hlt, _, hgt⟩ := hab
  fin_cases p
  · have h := (hgt 1 (by decide)).1; revert h; decide
  · have h := hlt 0 (by decide); revert h; decide

end Witnesses

end SimpleGraph

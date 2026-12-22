module

public import PaperLib.Combinatorics.SimpleGraph.BranchingNumber.TreeStructure
public import PaperLib.Combinatorics.SimpleGraph.HalvedGraph
public import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic
public import TauCeti.Combinatorics.SimpleGraph.Bipartite.Components
public import TauCeti.Combinatorics.SimpleGraph.Bipartite.MooreBound

/-!
# Semi-Homogeneous Trees, Parity Colorings, Automorphisms, and Halved Graphs

This module develops bipartite semiregular graphs, semi-homogeneous (bi-regular) trees, tree
parity colorings, canonical models, automorphism transitivity, and halved graph polygonal
structure on `PaperLib.Combinatorics.SimpleGraph.BranchingNumber.TreeStructure`,
`PaperLib.Combinatorics.SimpleGraph.HalvedGraph`, and
`TauCeti.Combinatorics.SimpleGraph.Bipartite`:

1. **Tree parity coloring (`SimpleGraph.IsTree.parityColoring`)**: the canonical proper
   $2$-coloring `v ↦ decide (Odd (G.dist o v))` of a rooted tree `(G, o)`, distance-parity
   characterization via the tree confluent, and uniqueness of `Bool`-colorings up to flip.
2. **Bipartite semiregular graphs & semi-homogeneous trees (`IsBipartiteSemiregular`,
   `IsSemiHomogeneousTree`)**: degree-pair classes, bidirectional equivalence via `parityColoring`,
   child counts, re-rooting invariance, sphere cardinality formulas in `ℕ` and `ℝ`, infinitude for
   positive parameters, and countability.
3. **Canonical model, classification, and transitivity (`semiHomogeneousTree`)**: realization as a
   spherically symmetric tree, rooted isomorphism classification, and `RootedAut` transitivity on
   spheres, downrays, and same-parity vertices.
4. **Halved graph polygonal structure (`halvedGraph`)**: local finiteness, connectedness and halved
   metric on parity classes, unique midpoints at distance `2`, clique decomposition, and exact
   regularity degrees `(qPlus + 1) * qMinus` and `(qMinus + 1) * qPlus`.
5. **Concrete `[Nontrivial]` witnesses**: `semiHomogeneousTree 2 5` (infinite, non-regular),
   `semiHomogeneousTree q q` (`(q + 1)`-regular), `pathGraph 3` (finite `(0, 1)`-tree failing
   `(1, 1)`), and non-semi-homogeneity of `pathGraph 4`.

## Main declarations

- `SimpleGraph.IsTree.parityColoring`, `SimpleGraph.IsTree.parityColoring_def`,
  `SimpleGraph.IsTree.parityColoring_apply`, `SimpleGraph.IsTree.parityColoring_root`,
  `SimpleGraph.IsTree.even_dist_iff_parityColoring_eq`,
  `SimpleGraph.IsTree.eq_or_eq_recolorOfEquiv_boolNot`.
- `SimpleGraph.IsBipartiteSemiregular`, `SimpleGraph.IsSemiHomogeneousTree`,
  `SimpleGraph.IsSemiHomogeneousTree.isBipartiteSemiregular`,
  `SimpleGraph.IsSemiHomogeneousTree.of_isBipartiteSemiregular`,
  `SimpleGraph.IsSemiHomogeneousTree.degAt`, `SimpleGraph.IsSemiHomogeneousTree.oppDegAt`,
  `SimpleGraph.IsSemiHomogeneousTree.card_childrenFinset_root`,
  `SimpleGraph.IsSemiHomogeneousTree.card_childrenFinset_even`,
  `SimpleGraph.IsSemiHomogeneousTree.card_childrenFinset_odd`,
  `SimpleGraph.IsSemiHomogeneousTree.reroot_even`, `SimpleGraph.IsSemiHomogeneousTree.reroot_odd`,
  `SimpleGraph.IsSemiHomogeneousTree.reroot`,
  `SimpleGraph.IsSemiHomogeneousTree.card_levelFinset_zero`,
  `SimpleGraph.IsSemiHomogeneousTree.card_levelFinset_two_mul_add_one`,
  `SimpleGraph.IsSemiHomogeneousTree.card_levelFinset_two_mul_succ`,
  `SimpleGraph.IsSemiHomogeneousTree.card_levelFinset_center_odd_real`,
  `SimpleGraph.IsSemiHomogeneousTree.card_levelFinset_center_even_real`,
  `SimpleGraph.IsSemiHomogeneousTree.infinite`, `SimpleGraph.IsSemiHomogeneousTree.countable`.
- `SimpleGraph.semiHomogeneousDeg`, `SimpleGraph.SemiHomogeneousVertex`,
  `SimpleGraph.semiHomogeneousTree`, `SimpleGraph.isTree_semiHomogeneousTree`,
  `SimpleGraph.instLocallyFiniteSemiHomogeneousTree`,
  `SimpleGraph.isSemiHomogeneousTree_semiHomogeneousTree`,
  `SimpleGraph.exists_rootedIso_sphericallySymmetricTree`,
  `SimpleGraph.IsSemiHomogeneousTree.exists_iso_semiHomogeneousTree`,
  `SimpleGraph.IsSemiHomogeneousTree.exists_rootedAut_map_eq`,
  `SimpleGraph.IsSemiHomogeneousTree.exists_rootedAut_map_downray`,
  `SimpleGraph.IsSemiHomogeneousTree.exists_iso_self_map_eq`.
- `SimpleGraph.instLocallyFiniteHalvedGraph`,
  `SimpleGraph.IsTree.connected_halvedGraph_parityColoring`,
  `SimpleGraph.IsTree.dist_halvedGraph_parityColoring`,
  `SimpleGraph.IsTree.existsUnique_midpoint_of_dist_eq_two`,
  `SimpleGraph.IsTree.halvedGraph_isClique_neighborSet`,
  `SimpleGraph.IsSemiHomogeneousTree.degree_halvedGraph_false`,
  `SimpleGraph.IsSemiHomogeneousTree.degree_halvedGraph_true`.
- `SimpleGraph.isSemiHomogeneousTree_two_five`,
  `SimpleGraph.infinite_semiHomogeneousVertex_two_five`,
  `SimpleGraph.not_isRegularOfDegree_semiHomogeneousTree_two_five`,
  `SimpleGraph.isRegularOfDegree_semiHomogeneousTree_diag`,
  `SimpleGraph.pathGraph_three_not_isSemiHomogeneousTree`,
  `SimpleGraph.isSemiHomogeneousTree_pathGraph_three`,
  `SimpleGraph.not_exists_isSemiHomogeneousTree_pathGraph_four`.

## References

* Enrico Casadio Tarabusi, Massimo A. Picardello, *Spherical functions and spectrum of the
  Laplacian on semi-homogeneous trees*, arXiv:2208.00910 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Tree Parity Coloring and Distance Parity -/

section TreeParityColoring

variable {V : Type*} {G : SimpleGraph V}

/-- In any rooted tree `(G, o)`, adjacent vertices have root distances differing by `1`. -/
theorem IsTree.dist_eq_add_one_or_add_one_eq_of_adj (hG : G.IsTree) (o : V) {u v : V}
    (hadj : G.Adj u v) : G.dist o v = G.dist o u + 1 ∨ G.dist o u = G.dist o v + 1 := by
  rcases (hG.adj_iff_isChild_or_isChild (o := o)).mp hadj with h | h
  · exact Or.inl (hG.isChild_iff_adj_and_dist_eq.mp h).2
  · exact Or.inr (hG.isChild_iff_adj_and_dist_eq.mp h).2

/-- The canonical root-parity `Bool`-coloring of a rooted tree `(G, o)`, assigning `false` (`+`)
to vertices at even distance from `o` and `true` (`-`) to vertices at odd distance from `o`. -/
noncomputable def IsTree.parityColoring (hG : G.IsTree) (o : V) : G.Coloring Bool :=
  Coloring.mk (fun v ↦ decide (Odd (G.dist o v))) fun {u v} hadj hcol ↦ by
    have hiff : Odd (G.dist o u) ↔ Odd (G.dist o v) := by simpa [decide_eq_decide] using hcol
    rcases hG.dist_eq_add_one_or_add_one_eq_of_adj o hadj with h | h <;>
      { simp only [h, Nat.odd_iff] at hiff; omega }

/-- Definitional unfolding of `IsTree.parityColoring`. -/
theorem IsTree.parityColoring_def (hG : G.IsTree) (o : V) :
    ⇑(hG.parityColoring o) = fun v ↦ decide (Odd (G.dist o v)) := rfl

@[simp, grind =]
theorem IsTree.parityColoring_apply (hG : G.IsTree) (o v : V) :
    hG.parityColoring o v = decide (Odd (G.dist o v)) := rfl

theorem IsTree.parityColoring_root (hG : G.IsTree) (o : V) :
    hG.parityColoring o o = false := by simp

theorem IsTree.parityColoring_eq_false_iff (hG : G.IsTree) {o v : V} :
    hG.parityColoring o v = false ↔ Even (G.dist o v) := by
  rw [parityColoring_apply, decide_eq_false_iff_not, Nat.not_odd_iff_even]

theorem IsTree.parityColoring_eq_true_iff (hG : G.IsTree) {o v : V} :
    hG.parityColoring o v = true ↔ Odd (G.dist o v) := by
  rw [parityColoring_apply, decide_eq_true_eq]

/-- In a rooted tree `(G, o)`, two vertices lie at even distance iff they receive the same parity
color. -/
theorem IsTree.even_dist_iff_parityColoring_eq (hG : G.IsTree) (o u v : V) :
    Even (G.dist u v) ↔ hG.parityColoring o u = hG.parityColoring o v := by
  have hconfl := hG.dist_add_two_mul_dist_confluent o u v
  rw [parityColoring_apply, parityColoring_apply, decide_eq_decide]
  simp only [Nat.even_iff, Nat.odd_iff] at hconfl ⊢; omega

/-- Every `Bool`-coloring of a tree either equals `hG.parityColoring o` or its Boolean negation. -/
theorem IsTree.eq_or_eq_recolorOfEquiv_boolNot (hG : G.IsTree) (o : V)
    (c : G.Coloring Bool) :
    c = hG.parityColoring o ∨ c = G.recolorOfEquiv Equiv.boolNot (hG.parityColoring o) :=
  SimpleGraph.Coloring.eq_or_eq_recolorOfEquiv_boolNot hG.connected.preconnected
    (hG.parityColoring o) c

/-- Re-rooting `parityColoring` at an even-distance vertex preserves the coloring. -/
theorem IsTree.parityColoring_reroot_of_even (hG : G.IsTree) {o v : V}
    (hv : Even (G.dist o v)) : hG.parityColoring v = hG.parityColoring o := by
  ext u; have hconfl := hG.dist_add_two_mul_dist_confluent o v u
  rw [parityColoring_apply, parityColoring_apply, decide_eq_decide]
  simp only [Nat.even_iff, Nat.odd_iff] at hv hconfl ⊢; omega

/-- Re-rooting `parityColoring` at an odd-distance vertex flips all colors. -/
theorem IsTree.parityColoring_reroot_of_odd (hG : G.IsTree) {o v : V}
    (hv : Odd (G.dist o v)) :
    hG.parityColoring v = G.recolorOfEquiv Equiv.boolNot (hG.parityColoring o) := by
  ext u; have hconfl := hG.dist_add_two_mul_dist_confluent o v u
  change decide (Odd (G.dist v u)) = !(hG.parityColoring o u); rw [parityColoring_apply]
  have hiff : Odd (G.dist v u) ↔ ¬ Odd (G.dist o u) := by
    simp only [Nat.odd_iff] at hv hconfl ⊢; omega
  rw [Bool.eq_iff_iff, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  exact hiff

end TreeParityColoring

/-! ### 2. Bipartite Semiregular Graphs and Semi-Homogeneous Trees -/

section BipartiteAndSemiHomogeneous

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

/-- A locally finite graph `G` with a `Bool`-coloring `c` is *bipartite semiregular* with degree
pair `(dFalse, dTrue)` if every vertex colored `false` has degree `dFalse` and every vertex colored
`true` has degree `dTrue`. -/
class IsBipartiteSemiregular (G : SimpleGraph V) [G.LocallyFinite] (c : G.Coloring Bool)
    (dFalse dTrue : ℕ) : Prop where
  /-- Every vertex in the `false` color class has degree `dFalse`. -/
  degree_false : ∀ {v : V}, c v = false → G.degree v = dFalse
  /-- Every vertex in the `true` color class has degree `dTrue`. -/
  degree_true : ∀ {v : V}, c v = true → G.degree v = dTrue

theorem isBipartiteSemiregular_iff (c : G.Coloring Bool) (dFalse dTrue : ℕ) :
    G.IsBipartiteSemiregular c dFalse dTrue ↔
      (∀ {v : V}, c v = false → G.degree v = dFalse) ∧
        (∀ {v : V}, c v = true → G.degree v = dTrue) :=
  ⟨fun h ↦ ⟨h.degree_false, h.degree_true⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Flipping the two colors of a bipartite semiregular graph exchanges its degree parameters. -/
theorem IsBipartiteSemiregular.recolor_boolNot {c : G.Coloring Bool} {dFalse dTrue : ℕ}
    (h : G.IsBipartiteSemiregular c dFalse dTrue) :
    G.IsBipartiteSemiregular (G.recolorOfEquiv Equiv.boolNot c) dTrue dFalse where
  degree_false {v} hv := h.degree_true (by simpa using hv)
  degree_true {v} hv := h.degree_false (by simpa using hv)

/-- A bipartite semiregular graph with equal degree parameters `d` is `d`-regular. -/
theorem IsBipartiteSemiregular.isRegularOfDegree_of_eq {c : G.Coloring Bool} {d : ℕ}
    (h : G.IsBipartiteSemiregular c d d) : G.IsRegularOfDegree d := fun v ↦ by
  cases hc : c v; exacts [h.degree_false hc, h.degree_true hc]

/-- Every `d`-regular `2`-colored graph is bipartite semiregular with degree pair `(d, d)`. -/
theorem IsRegularOfDegree.isBipartiteSemiregular {d : ℕ}
    (h : G.IsRegularOfDegree d) (c : G.Coloring Bool) : G.IsBipartiteSemiregular c d d :=
  ⟨fun _ ↦ h.degree_eq _, fun _ ↦ h.degree_eq _⟩

/-- A locally finite graph `G` with distinguished root `o` is a *semi-homogeneous tree* with
outward degree pair `(qPlus, qMinus)` if `G` is a tree, vertices at even distance from `o` have
degree `qPlus + 1`, and vertices at odd distance from `o` have degree `qMinus + 1`. -/
class IsSemiHomogeneousTree (G : SimpleGraph V) [G.LocallyFinite] (o : V)
    (qPlus qMinus : ℕ) : Prop where
  /-- The underlying graph is a tree. -/
  isTree : G.IsTree
  /-- Vertices at even distance from `o` have degree `qPlus + 1`. -/
  degree_even : ∀ {v : V}, Even (G.dist o v) → G.degree v = qPlus + 1
  /-- Vertices at odd distance from `o` have degree `qMinus + 1`. -/
  degree_odd : ∀ {v : V}, Odd (G.dist o v) → G.degree v = qMinus + 1

theorem isSemiHomogeneousTree_iff (o : V) (qPlus qMinus : ℕ) :
    G.IsSemiHomogeneousTree o qPlus qMinus ↔
      G.IsTree ∧ (∀ {v : V}, Even (G.dist o v) → G.degree v = qPlus + 1) ∧
        (∀ {v : V}, Odd (G.dist o v) → G.degree v = qMinus + 1) :=
  ⟨fun h ↦ ⟨h.isTree, h.degree_even, h.degree_odd⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Every semi-homogeneous tree `(G, o, qPlus, qMinus)` is bipartite semiregular with respect to
`h.isTree.parityColoring o` and degree pair `(qPlus + 1, qMinus + 1)`. -/
theorem IsSemiHomogeneousTree.isBipartiteSemiregular {o : V} {qPlus qMinus : ℕ}
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) :
    G.IsBipartiteSemiregular (h.isTree.parityColoring o) (qPlus + 1) (qMinus + 1) :=
  ⟨fun hv ↦ h.degree_even (h.isTree.parityColoring_eq_false_iff.mp hv),
   fun hv ↦ h.degree_odd (h.isTree.parityColoring_eq_true_iff.mp hv)⟩

/-- Conversely, a locally finite bipartite semiregular tree with degree pair
`(qPlus + 1, qMinus + 1)` whose root `o` is colored `false` is a semi-homogeneous tree. -/
theorem IsSemiHomogeneousTree.of_isBipartiteSemiregular (hT : G.IsTree) {c : G.Coloring Bool}
    {o : V} {qPlus qMinus : ℕ} (hbip : G.IsBipartiteSemiregular c (qPlus + 1) (qMinus + 1))
    (ho : c o = false) : G.IsSemiHomogeneousTree o qPlus qMinus := by
  have hc : c = hT.parityColoring o := by
    rcases hT.eq_or_eq_recolorOfEquiv_boolNot o c with rfl | hflip
    · rfl
    · exfalso; have h' := congrArg (fun f : G.Coloring Bool ↦ f o) hflip; simp [ho] at h'
  exact ⟨hT, fun hv ↦ hbip.degree_false (hc ▸ hT.parityColoring_eq_false_iff.mpr hv),
    fun hv ↦ hbip.degree_true (hc ▸ hT.parityColoring_eq_true_iff.mpr hv)⟩

/-- A bipartite semiregular tree with degree pair `(qPlus + 1, qMinus + 1)` whose root `o` is
colored `true` is semi-homogeneous with swapped parameters `(qMinus, qPlus)`. -/
theorem IsSemiHomogeneousTree.of_isBipartiteSemiregular_of_true (hT : G.IsTree)
    {c : G.Coloring Bool} {o : V} {qPlus qMinus : ℕ}
    (hbip : G.IsBipartiteSemiregular c (qPlus + 1) (qMinus + 1)) (ho : c o = true) :
    G.IsSemiHomogeneousTree o qMinus qPlus :=
  IsSemiHomogeneousTree.of_isBipartiteSemiregular hT hbip.recolor_boolNot (by simp [ho])

/-- Transport of `IsSemiHomogeneousTree` across a graph isomorphism `e : G ≃g H`. -/
theorem IsSemiHomogeneousTree.iso {W : Type*} {H : SimpleGraph W} [H.LocallyFinite] {o : V}
    {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus) (e : G ≃g H) :
    H.IsSemiHomogeneousTree (e o) qPlus qMinus where
  isTree := e.isTree_iff.mp h.isTree
  degree_even {w} hw := by
    rw [← e.apply_symm_apply w, e.degree_eq]
    exact h.degree_even (by simpa [← e.dist_eq o (e.symm w)] using hw)
  degree_odd {w} hw := by
    rw [← e.apply_symm_apply w, e.degree_eq]
    exact h.degree_odd (by simpa [← e.dist_eq o (e.symm w)] using hw)

/-- Outward branching parameter `q_v` at vertex `v` (`qPlus` at even depth, `qMinus` at odd). -/
noncomputable def IsSemiHomogeneousTree.degAt {o : V} {qPlus qMinus : ℕ}
    (_h : G.IsSemiHomogeneousTree o qPlus qMinus) (v : V) : ℕ :=
  if Even (G.dist o v) then qPlus else qMinus

/-- Opposite-parity branching parameter `\tilde{q}_v` at vertex `v`. -/
noncomputable def IsSemiHomogeneousTree.oppDegAt {o : V} {qPlus qMinus : ℕ}
    (_h : G.IsSemiHomogeneousTree o qPlus qMinus) (v : V) : ℕ :=
  if Even (G.dist o v) then qMinus else qPlus

theorem IsSemiHomogeneousTree.degAt_def {o : V} {qPlus qMinus : ℕ}
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (v : V) :
    h.degAt v = if Even (G.dist o v) then qPlus else qMinus := rfl

theorem IsSemiHomogeneousTree.oppDegAt_def {o : V} {qPlus qMinus : ℕ}
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (v : V) :
    h.oppDegAt v = if Even (G.dist o v) then qMinus else qPlus := rfl

@[simp] theorem IsSemiHomogeneousTree.degAt_root {o : V} {qPlus qMinus : ℕ}
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) : h.degAt o = qPlus := by simp [degAt_def]

@[simp] theorem IsSemiHomogeneousTree.oppDegAt_root {o : V} {qPlus qMinus : ℕ}
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) : h.oppDegAt o = qMinus := by simp [oppDegAt_def]

theorem IsSemiHomogeneousTree.degAt_of_even {o v : V} {qPlus qMinus : ℕ}
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hv : Even (G.dist o v)) :
    h.degAt v = qPlus := by simp [degAt_def, hv]

theorem IsSemiHomogeneousTree.degAt_of_odd {o v : V} {qPlus qMinus : ℕ}
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hv : Odd (G.dist o v)) :
    h.degAt v = qMinus := by simp [degAt_def, Nat.not_even_iff_odd.mpr hv]

theorem IsSemiHomogeneousTree.oppDegAt_of_even {o v : V} {qPlus qMinus : ℕ}
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hv : Even (G.dist o v)) :
    h.oppDegAt v = qMinus := by simp [oppDegAt_def, hv]

theorem IsSemiHomogeneousTree.oppDegAt_of_odd {o v : V} {qPlus qMinus : ℕ}
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hv : Odd (G.dist o v)) :
    h.oppDegAt v = qPlus := by simp [oppDegAt_def, Nat.not_even_iff_odd.mpr hv]

theorem IsSemiHomogeneousTree.degAt_mul_oppDegAt {o : V} {qPlus qMinus : ℕ}
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (v : V) :
    h.degAt v * h.oppDegAt v = qPlus * qMinus := by
  rw [degAt_def, oppDegAt_def]; split_ifs <;> [rfl; exact Nat.mul_comm qMinus qPlus]

theorem IsSemiHomogeneousTree.degree_eq_degAt_add_one {o : V} {qPlus qMinus : ℕ}
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (v : V) : G.degree v = h.degAt v + 1 := by
  rw [degAt_def]; rcases Nat.even_or_odd (G.dist o v) with hv | hv
  · simp [hv, h.degree_even hv]
  · simp [Nat.not_even_iff_odd.mpr hv, h.degree_odd hv]

theorem IsSemiHomogeneousTree.degree_neighbor_eq_oppDegAt_add_one {o u v : V} {qPlus qMinus : ℕ}
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hadj : G.Adj u v) :
    G.degree v = h.oppDegAt u + 1 := by
  have hstep := h.isTree.dist_eq_add_one_or_add_one_eq_of_adj o hadj
  rcases Nat.even_or_odd (G.dist o u) with hu | hu
  · have ⟨k, hk⟩ := hu
    rw [h.oppDegAt_of_even hu]
    exact h.degree_odd (by rcases hstep with h1 | h1; exacts [⟨k, by omega⟩, ⟨k - 1, by omega⟩])
  · have ⟨k, hk⟩ := hu
    rw [h.oppDegAt_of_odd hu]
    exact h.degree_even (by rcases hstep with h1 | h1; exacts [⟨k + 1, by omega⟩, ⟨k, by omega⟩])

private lemma isTree_neighborFinset_root (hG : G.IsTree) (o : V) :
    G.neighborFinset o = hG.childrenFinset o o := by
  ext w; rw [mem_neighborFinset, hG.mem_childrenFinset_iff, hG.isChild_iff_adj_and_dist_eq]
  exact ⟨fun hadj ↦ ⟨hadj, by rw [dist_self, zero_add, dist_eq_one_iff_adj.mpr hadj]⟩, (·.1)⟩

private lemma isTree_neighborFinset_of_ne (hG : G.IsTree) [DecidableEq V] {o v : V} (hv : v ≠ o) :
    G.neighborFinset v = insert (hG.treeParent o v) (hG.childrenFinset o v) ∧
      hG.treeParent o v ∉ hG.childrenFinset o v := by
  have hnot : hG.treeParent o v ∉ hG.childrenFinset o v := by
    rw [hG.mem_childrenFinset_iff]; intro hc
    have h1 := (hG.isChild_iff_adj_and_dist_eq.mp hc).2
    have h2 := hG.vertexLength_treeParent_add_one hv
    rw [vertexLength_def, vertexLength_def] at h2; omega
  refine ⟨?_, hnot⟩; ext w; rw [mem_neighborFinset, Finset.mem_insert, hG.mem_childrenFinset_iff]
  constructor
  · intro hadj
    rcases (hG.adj_iff_isChild_or_isChild (o := o)).mp hadj with hvw | hwv
    · exact Or.inr hvw
    · exact Or.inl (hwv.unique_parent (hG.isChild_treeParent hv))
  · rintro (rfl | hvw); exacts [(hG.isChild_treeParent hv).adj.symm, hvw.adj]

/-- In a semi-homogeneous tree `(G, o, qPlus, qMinus)`, the root `o` has `qPlus + 1` children. -/
theorem IsSemiHomogeneousTree.card_childrenFinset_root {o : V} {qPlus qMinus : ℕ}
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) :
    (h.isTree.childrenFinset o o).card = qPlus + 1 := by
  rw [← isTree_neighborFinset_root h.isTree o, G.card_neighborFinset_eq_degree]
  exact h.degree_even (by simp)

/-- At any non-root vertex `v ≠ o`, the child count equals `h.degAt v`. -/
theorem IsSemiHomogeneousTree.card_childrenFinset_of_ne {o v : V} {qPlus qMinus : ℕ}
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hv : v ≠ o) :
    (h.isTree.childrenFinset o v).card = h.degAt v := by
  classical
  obtain ⟨hneigh, hnot⟩ := isTree_neighborFinset_of_ne h.isTree hv
  have hcard : G.degree v = (h.isTree.childrenFinset o v).card + 1 := by
    rw [← G.card_neighborFinset_eq_degree, hneigh, Finset.card_insert_of_notMem hnot]
  have hdeg := h.degree_eq_degAt_add_one v; omega

/-- Every non-root vertex at even distance from `o` has `qPlus` children. -/
theorem IsSemiHomogeneousTree.card_childrenFinset_even {o v : V} {qPlus qMinus : ℕ}
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hv : v ≠ o) (heven : Even (G.dist o v)) :
    (h.isTree.childrenFinset o v).card = qPlus := by
  rw [h.card_childrenFinset_of_ne hv, h.degAt_of_even heven]

/-- Every vertex at odd distance from `o` has `qMinus` children. -/
theorem IsSemiHomogeneousTree.card_childrenFinset_odd {o v : V} {qPlus qMinus : ℕ}
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hodd : Odd (G.dist o v)) :
    (h.isTree.childrenFinset o v).card = qMinus := by
  have hv : v ≠ o := fun hvo ↦ by rw [hvo, dist_self] at hodd; exact Nat.not_odd_zero hodd
  rw [h.card_childrenFinset_of_ne hv, h.degAt_of_odd hodd]

/-- Re-rooting a semi-homogeneous tree at an even-distance vertex preserves `(qPlus, qMinus)`. -/
theorem IsSemiHomogeneousTree.reroot_even {o v : V} {qPlus qMinus : ℕ}
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hv : Even (G.dist o v)) :
    G.IsSemiHomogeneousTree v qPlus qMinus :=
  IsSemiHomogeneousTree.of_isBipartiteSemiregular h.isTree h.isBipartiteSemiregular
    (h.isTree.parityColoring_eq_false_iff.mpr hv)

/-- Re-rooting a semi-homogeneous tree at an odd-distance vertex swaps `(qPlus, qMinus)`. -/
theorem IsSemiHomogeneousTree.reroot_odd {o v : V} {qPlus qMinus : ℕ}
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hv : Odd (G.dist o v)) :
    G.IsSemiHomogeneousTree v qMinus qPlus :=
  IsSemiHomogeneousTree.of_isBipartiteSemiregular_of_true h.isTree h.isBipartiteSemiregular
    (h.isTree.parityColoring_eq_true_iff.mpr hv)

/-- Re-rooting invariance at an arbitrary vertex `v`. -/
theorem IsSemiHomogeneousTree.reroot {o : V} {qPlus qMinus : ℕ}
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (v : V) :
    G.IsSemiHomogeneousTree v
      (if Even (G.dist o v) then qPlus else qMinus)
      (if Even (G.dist o v) then qMinus else qPlus) := by
  by_cases hv : Even (G.dist o v)
  · simp only [hv, ↓reduceIte]; exact h.reroot_even hv
  · simp only [hv, ↓reduceIte]; exact h.reroot_odd (Nat.not_even_iff_odd.mp hv)

/-- Level `0` of a semi-homogeneous tree has cardinality `1`. -/
theorem IsSemiHomogeneousTree.card_levelFinset_zero {o : V} {qPlus qMinus : ℕ}
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) : (h.isTree.levelFinset o 0).card = 1 := by
  rw [h.isTree.levelFinset_zero, Finset.card_singleton]

private lemma card_levelFinset_aux {o : V} {qPlus qMinus : ℕ}
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) :
    ∀ k : ℕ,
      (h.isTree.levelFinset o (2 * k + 1)).card = (qPlus + 1) * (qPlus * qMinus) ^ k ∧
      (h.isTree.levelFinset o (2 * (k + 1))).card = (qPlus + 1) * (qPlus * qMinus) ^ k * qMinus
  | 0 => by
    have h1 : (h.isTree.levelFinset o 1).card = qPlus + 1 := by
      rw [h.isTree.card_levelFinset_succ, h.isTree.levelFinset_zero, Finset.sum_singleton,
        h.card_childrenFinset_root]
    have h2 : (h.isTree.levelFinset o 2).card = (qPlus + 1) * qMinus := by
      rw [h.isTree.card_levelFinset_succ, Finset.sum_congr rfl fun w hw ↦
        h.card_childrenFinset_odd ((h.isTree.mem_levelFinset_iff.mp hw).symm ▸ ⟨0, rfl⟩),
        Finset.sum_const, smul_eq_mul, h1]
    exact ⟨by simpa using h1, by simpa using h2⟩
  | k + 1 => by
    obtain ⟨_, ih_even⟩ := card_levelFinset_aux h k
    have h1 : (h.isTree.levelFinset o (2 * (k + 1) + 1)).card =
        (qPlus + 1) * (qPlus * qMinus) ^ (k + 1) := by
      rw [h.isTree.card_levelFinset_succ, Finset.sum_congr rfl fun w hw ↦ by
        have hdist := h.isTree.mem_levelFinset_iff.mp hw
        exact h.card_childrenFinset_even (fun hwo ↦ by rw [hwo, dist_self] at hdist; omega)
          (hdist.symm ▸ ⟨k + 1, by ring⟩),
        Finset.sum_const, smul_eq_mul, ih_even, pow_succ]; ring
    have h2 : (h.isTree.levelFinset o (2 * (k + 2))).card =
        (qPlus + 1) * (qPlus * qMinus) ^ (k + 1) * qMinus := by
      rw [show 2 * (k + 2) = (2 * (k + 1) + 1) + 1 by ring, h.isTree.card_levelFinset_succ,
        Finset.sum_congr rfl fun w hw ↦ h.card_childrenFinset_odd
          ((h.isTree.mem_levelFinset_iff.mp hw).symm ▸ ⟨k + 1, rfl⟩),
        Finset.sum_const, smul_eq_mul, h1]
    exact ⟨h1, h2⟩

/-- Odd-radius sphere cardinality from `o`. -/
theorem IsSemiHomogeneousTree.card_levelFinset_two_mul_add_one {o : V} {qPlus qMinus : ℕ}
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (k : ℕ) :
    (h.isTree.levelFinset o (2 * k + 1)).card = (qPlus + 1) * (qPlus * qMinus) ^ k :=
  (card_levelFinset_aux h k).1

/-- Positive even-radius sphere cardinality from `o`. -/
theorem IsSemiHomogeneousTree.card_levelFinset_two_mul_succ {o : V} {qPlus qMinus : ℕ}
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (k : ℕ) :
    (h.isTree.levelFinset o (2 * (k + 1))).card = (qPlus + 1) * (qPlus * qMinus) ^ k * qMinus :=
  (card_levelFinset_aux h k).2

/-- Sphere cardinality of radius `2k + 1` around an arbitrary center `v : V`. -/
theorem IsSemiHomogeneousTree.card_levelFinset_center_two_mul_add_one {o : V} {qPlus qMinus : ℕ}
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (v : V) (k : ℕ) :
    (h.isTree.levelFinset v (2 * k + 1)).card = (h.degAt v + 1) * (qPlus * qMinus) ^ k := by
  rcases Nat.even_or_odd (G.dist o v) with hv | hv
  · simpa [h.degAt_of_even hv] using (h.reroot_even hv).card_levelFinset_two_mul_add_one k
  · simpa [h.degAt_of_odd hv, Nat.mul_comm qMinus qPlus] using
      (h.reroot_odd hv).card_levelFinset_two_mul_add_one k

/-- Sphere cardinality of positive even radius `2(k + 1)` around an arbitrary center `v : V`. -/
theorem IsSemiHomogeneousTree.card_levelFinset_center_two_mul_succ {o : V} {qPlus qMinus : ℕ}
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (v : V) (k : ℕ) :
    (h.isTree.levelFinset v (2 * (k + 1))).card =
      (h.degAt v + 1) * (qPlus * qMinus) ^ k * h.oppDegAt v := by
  rcases Nat.even_or_odd (G.dist o v) with hv | hv
  · simpa [h.degAt_of_even hv, h.oppDegAt_of_even hv] using
      (h.reroot_even hv).card_levelFinset_two_mul_succ k
  · simpa [h.degAt_of_odd hv, h.oppDegAt_of_odd hv, Nat.mul_comm qMinus qPlus] using
      (h.reroot_odd hv).card_levelFinset_two_mul_succ k

/-- Real square-root sphere cardinality formula for odd radius `n` around any center `v`. -/
theorem IsSemiHomogeneousTree.card_levelFinset_center_odd_real {o : V} {qPlus qMinus : ℕ}
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (v : V) {n : ℕ} (hn : Odd n) :
    ((h.isTree.levelFinset v n).card : ℝ) =
      ((h.degAt v + 1 : ℕ) : ℝ) * (Real.sqrt ((qPlus : ℝ) * qMinus)) ^ (n - 1) := by
  obtain ⟨k, rfl⟩ := hn
  rw [Nat.add_sub_cancel, pow_mul, Real.sq_sqrt (by positivity),
    h.card_levelFinset_center_two_mul_add_one v k]
  push_cast; rfl

/-- Real square-root sphere cardinality formula for positive even radius `n` around any `v`. -/
theorem IsSemiHomogeneousTree.card_levelFinset_center_even_real {o : V} {qPlus qMinus : ℕ}
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (v : V) {n : ℕ} (hpos : 0 < n) (hn : Even n) :
    ((h.isTree.levelFinset v n).card : ℝ) =
      ((h.degAt v + 1 : ℕ) : ℝ) * (Real.sqrt ((qPlus : ℝ) * qMinus)) ^ (n - 2) *
        (h.oppDegAt v : ℝ) := by
  obtain ⟨k, rfl⟩ := hn
  rcases k with _ | k
  · simp at hpos
  · rw [show k + 1 + (k + 1) = 2 * (k + 1) by ring, show 2 * (k + 1) - 2 = 2 * k by omega,
      pow_mul, Real.sq_sqrt (by positivity), h.card_levelFinset_center_two_mul_succ v k]
    push_cast; rfl

/-- Every semi-homogeneous tree with `0 < qPlus` and `0 < qMinus` is infinite. -/
theorem IsSemiHomogeneousTree.infinite {o : V} {qPlus qMinus : ℕ}
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hp : 0 < qPlus) (hm : 0 < qMinus) :
    Infinite V := by
  have hpos : ∀ n : ℕ, (h.isTree.levelFinset o n).Nonempty := fun n ↦ by
    rw [← Finset.card_pos]
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rcases k with _ | k
      · rw [h.isTree.levelFinset_zero]; simp
      · rw [show k + 1 + (k + 1) = 2 * (k + 1) by ring, h.card_levelFinset_two_mul_succ k]
        exact mul_pos (mul_pos (Nat.succ_pos _) (pow_pos (mul_pos hp hm) _)) hm
    · rw [h.card_levelFinset_two_mul_add_one k]
      exact mul_pos (Nat.succ_pos _) (pow_pos (mul_pos hp hm) _)
  let f : ℕ → V := fun n ↦ Classical.choose (hpos n)
  refine Infinite.of_injective f fun m n hmn ↦ ?_
  have hm' : G.dist o (f m) = m :=
    h.isTree.mem_levelFinset_iff.mp (Classical.choose_spec (hpos m))
  have hn' : G.dist o (f n) = n :=
    h.isTree.mem_levelFinset_iff.mp (Classical.choose_spec (hpos n))
  rw [← hm', ← hn', hmn]

omit [G.LocallyFinite] in
private lemma dist_start_getVert_le (hconn : G.Connected) {u v : V} (p : G.Walk u v) (k : ℕ) :
    G.dist u (p.getVert k) ≤ k := by
  induction p generalizing k with
  | nil => simp
  | @cons x y z hadj q ih =>
    cases k with
    | zero => simp
    | succ k =>
      have htri : G.dist x (q.getVert k) ≤ G.dist x y + G.dist y (q.getVert k) :=
        hconn.dist_triangle
      rw [dist_eq_one_iff_adj.mpr hadj] at htri
      simpa [Walk.getVert_cons] using htri.trans (Nat.add_le_add_left (ih k) 1) |>.trans_eq
        (add_comm 1 k)

omit [G.LocallyFinite] in
private lemma dist_uniquePath_getVert (hG : G.IsTree) (o u : V) {k : ℕ} (hk : k ≤ G.dist o u) :
    G.dist o ((hG.uniquePath o u).getVert k) = k := by
  let p := hG.uniquePath o u
  have hlen : p.length = G.dist o u := hG.uniquePath_length_eq_dist o u
  have h1 := dist_start_getVert_le hG.connected p k
  have h2 : G.dist (p.getVert k) u ≤ p.length - k := by
    have hrev := dist_start_getVert_le hG.connected p.reverse (p.length - k)
    rwa [Walk.getVert_reverse, Nat.sub_sub_self (hlen.symm ▸ hk), dist_comm] at hrev
  have hadd := hG.dist_add_dist_eq_of_mem_uniquePath_support (p.getVert_mem_support k)
  change G.dist o (p.getVert k) = k; omega

/-- Sharpness of positivity in `IsSemiHomogeneousTree.infinite`: if `qPlus = 0` or `qMinus = 0`,
then the tree is finite. -/
theorem IsSemiHomogeneousTree.finite_of_eq_zero {o : V} {qPlus qMinus : ℕ}
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hz : qPlus = 0 ∨ qMinus = 0) : Finite V := by
  classical
  have hempty : h.isTree.levelFinset o 3 = ∅ := by
    rw [← Finset.card_eq_zero, show (3 : ℕ) = 2 * 1 + 1 by rfl,
      h.card_levelFinset_two_mul_add_one 1, pow_one]
    rcases hz with rfl | rfl <;> simp
  have hsub : (Set.univ : Set V) ⊆ (h.isTree.ballFinset o 2 : Set V) := fun v _ ↦ by
    rw [Finset.mem_coe, h.isTree.mem_ballFinset_iff, vertexLength_def]
    by_contra hgt
    have hw_mem : (h.isTree.uniquePath o v).getVert 3 ∈ h.isTree.levelFinset o 3 := by
      rw [h.isTree.mem_levelFinset_iff]
      exact dist_uniquePath_getVert h.isTree o v (by omega)
    rw [hempty] at hw_mem; simp at hw_mem
  exact Set.finite_univ_iff.mp ((h.isTree.ballFinset o 2).finite_toSet.subset hsub)

/-- Every semi-homogeneous tree is countable. -/
theorem IsSemiHomogeneousTree.countable {o : V} {qPlus qMinus : ℕ}
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) : Countable V :=
  h.isTree.countable_of_locallyFinite

end BipartiteAndSemiHomogeneous

/-! ### 3. Canonical Model, Classification, and Sphere Transitivity -/

section CanonicalModelAndTransitivity

/-- Alternating branching degree function `semiHomogeneousDeg qPlus qMinus`. -/
def semiHomogeneousDeg (qPlus qMinus n : ℕ) : ℕ :=
  if n = 0 then qPlus + 1 else if Even n then qPlus else qMinus

theorem semiHomogeneousDeg_def (qPlus qMinus n : ℕ) :
    semiHomogeneousDeg qPlus qMinus n =
      if n = 0 then qPlus + 1 else if Even n then qPlus else qMinus := rfl

@[simp] theorem semiHomogeneousDeg_zero (qPlus qMinus : ℕ) :
    semiHomogeneousDeg qPlus qMinus 0 = qPlus + 1 := rfl

theorem semiHomogeneousDeg_even (qPlus qMinus : ℕ) {n : ℕ} (h0 : n ≠ 0) (he : Even n) :
    semiHomogeneousDeg qPlus qMinus n = qPlus := by simp [semiHomogeneousDeg_def, h0, he]

theorem semiHomogeneousDeg_odd (qPlus qMinus : ℕ) {n : ℕ} (ho : Odd n) :
    semiHomogeneousDeg qPlus qMinus n = qMinus := by
  have h0 : n ≠ 0 := fun h ↦ by subst h; exact Nat.not_odd_zero ho
  simp [semiHomogeneousDeg_def, h0, Nat.not_even_iff_odd.mpr ho]

/-- Vertex type of the canonical semi-homogeneous tree `semiHomogeneousTree qPlus qMinus`. -/
abbrev SemiHomogeneousVertex (qPlus qMinus : ℕ) :=
  SphericallySymmetricVertex (semiHomogeneousDeg qPlus qMinus)

/-- The canonical `(qPlus + 1, qMinus + 1)`-semi-homogeneous tree. -/
def semiHomogeneousTree (qPlus qMinus : ℕ) :
    SimpleGraph (SemiHomogeneousVertex qPlus qMinus) :=
  sphericallySymmetricTree (semiHomogeneousDeg qPlus qMinus)

theorem semiHomogeneousTree_def (qPlus qMinus : ℕ) :
    semiHomogeneousTree qPlus qMinus =
      sphericallySymmetricTree (semiHomogeneousDeg qPlus qMinus) := rfl

@[simp, grind =]
theorem semiHomogeneousTree_adj (qPlus qMinus : ℕ) {u v : SemiHomogeneousVertex qPlus qMinus} :
    (semiHomogeneousTree qPlus qMinus).Adj u v ↔
      (sphericallySymmetricTree (semiHomogeneousDeg qPlus qMinus)).Adj u v := Iff.rfl

/-- The canonical graph `semiHomogeneousTree qPlus qMinus` is a tree. -/
theorem isTree_semiHomogeneousTree (qPlus qMinus : ℕ) :
    (semiHomogeneousTree qPlus qMinus).IsTree :=
  isTree_sphericallySymmetricTree (semiHomogeneousDeg qPlus qMinus)

/-- The canonical graph `semiHomogeneousTree qPlus qMinus` is locally finite. -/
noncomputable instance instLocallyFiniteSemiHomogeneousTree (qPlus qMinus : ℕ) :
    (semiHomogeneousTree qPlus qMinus).LocallyFinite :=
  instLocallyFiniteSphericallySymmetricTree (semiHomogeneousDeg qPlus qMinus)

private lemma degree_semiHomogeneousTree_ne_root (qPlus qMinus : ℕ)
    {v : SemiHomogeneousVertex qPlus qMinus}
    (hvo : v ≠ SphericallySymmetricVertex.root (semiHomogeneousDeg qPlus qMinus)) :
    (semiHomogeneousTree qPlus qMinus).degree v =
      semiHomogeneousDeg qPlus qMinus v.val.length + 1 := by
  classical
  let hT := isTree_semiHomogeneousTree qPlus qMinus
  let o := SphericallySymmetricVertex.root (semiHomogeneousDeg qPlus qMinus)
  obtain ⟨hneigh, hnot⟩ := isTree_neighborFinset_of_ne hT hvo
  rw [← (semiHomogeneousTree qPlus qMinus).card_neighborFinset_eq_degree, hneigh,
    Finset.card_insert_of_notMem hnot]
  have hcard : (hT.childrenFinset o v).card = semiHomogeneousDeg qPlus qMinus v.val.length := by
    simpa [semiHomogeneousTree_def, o] using
      card_childrenFinset_sphericallySymmetricTree (semiHomogeneousDeg qPlus qMinus) v
  rw [hcard]

/-- Rooted at `.root _`, `semiHomogeneousTree qPlus qMinus` satisfies `IsSemiHomogeneousTree`. -/
theorem isSemiHomogeneousTree_semiHomogeneousTree (qPlus qMinus : ℕ) :
    (semiHomogeneousTree qPlus qMinus).IsSemiHomogeneousTree
      (SphericallySymmetricVertex.root (semiHomogeneousDeg qPlus qMinus)) qPlus qMinus where
  isTree := isTree_semiHomogeneousTree qPlus qMinus
  degree_even {v} hv := by
    let o := SphericallySymmetricVertex.root (semiHomogeneousDeg qPlus qMinus)
    by_cases hvo : v = o
    · subst hvo
      rw [← (semiHomogeneousTree qPlus qMinus).card_neighborFinset_eq_degree,
        isTree_neighborFinset_root (isTree_semiHomogeneousTree qPlus qMinus) o]
      simpa [semiHomogeneousTree_def, o] using
        card_childrenFinset_sphericallySymmetricTree (semiHomogeneousDeg qPlus qMinus) o
    · rw [degree_semiHomogeneousTree_ne_root qPlus qMinus hvo]
      have hne0 : v.val.length ≠ 0 :=
        fun hlen ↦ hvo (Subtype.ext (List.eq_nil_of_length_eq_zero hlen))
      have hdist : v.val.length = (semiHomogeneousTree qPlus qMinus).dist o v :=
        (dist_root_sphericallySymmetricTree (semiHomogeneousDeg qPlus qMinus) v).symm
      rw [semiHomogeneousDeg_even qPlus qMinus hne0 (hdist ▸ hv)]
  degree_odd {v} hv := by
    let o := SphericallySymmetricVertex.root (semiHomogeneousDeg qPlus qMinus)
    have hdist : v.val.length = (semiHomogeneousTree qPlus qMinus).dist o v :=
      (dist_root_sphericallySymmetricTree (semiHomogeneousDeg qPlus qMinus) v).symm
    have hvo : v ≠ o := fun hvo ↦ by rw [hvo, dist_self] at hv; exact Nat.not_odd_zero hv
    rw [degree_semiHomogeneousTree_ne_root qPlus qMinus hvo,
      semiHomogeneousDeg_odd qPlus qMinus (hdist ▸ hv)]

section SphericallySymmetricIso

variable {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) [G.LocallyFinite] (o : V) (deg : ℕ → ℕ)

section WithChildEquiv

variable (e : ∀ w : V, hG.childrenFinset o w ≃ Fin (deg (G.dist o w)))

private noncomputable def isoToListAux [DecidableEq V] : ℕ → V → List ℕ
  | 0, _ => []
  | n + 1, v =>
    if hv : v = o then [] else
      isoToListAux n (hG.treeParent o v) ++
        [(e (hG.treeParent o v)
          ⟨v, hG.mem_childrenFinset_iff.mpr (hG.isChild_treeParent hv)⟩).val]

private lemma isoToListAux_length [DecidableEq V] :
    ∀ (n : ℕ) (v : V), G.dist o v = n → (isoToListAux hG o deg e n v).length = n
  | 0, _, _ => rfl
  | n + 1, v, hv => by
    have hne : v ≠ o := fun h ↦ by rw [h, dist_self] at hv; omega
    have hpar : G.dist o (hG.treeParent o v) = n := by
      have hlen := hG.vertexLength_treeParent_add_one hne
      rw [vertexLength_def, vertexLength_def] at hlen; omega
    rw [isoToListAux, dite_eq_right_of_eq_false (eq_false hne), List.length_append,
      List.length_singleton, isoToListAux_length n _ hpar]

private lemma isoToListAux_bound [DecidableEq V] :
    ∀ (n : ℕ) (v : V), G.dist o v = n →
      ∀ i (hi : i < (isoToListAux hG o deg e n v).length),
        (isoToListAux hG o deg e n v)[i] < deg i
  | 0, _, _, i, hi => (Nat.not_lt_zero i (by simp [isoToListAux] at hi)).elim
  | n + 1, v, hv, i, hi => by
    have hne : v ≠ o := fun h ↦ by rw [h, dist_self] at hv; omega
    have hpar : G.dist o (hG.treeParent o v) = n := by
      have hlen := hG.vertexLength_treeParent_add_one hne
      rw [vertexLength_def, vertexLength_def] at hlen; omega
    have hlen_par := isoToListAux_length hG o deg e n _ hpar
    have hlen := isoToListAux_length hG o deg e (n + 1) v hv
    by_cases hilt : i < n
    · have hi' : i < (isoToListAux hG o deg e n (hG.treeParent o v)).length := hlen_par.symm ▸ hilt
      simp only [isoToListAux, hne, ↓reduceDIte]
      rw [List.getElem_append_left hi']
      exact isoToListAux_bound n _ hpar i hi'
    · have hieq : i = n := by omega
      subst hieq
      simp only [isoToListAux, hne, ↓reduceDIte]
      rw [List.getElem_append_right hlen_par.le]
      simp only [hlen_par, Nat.sub_self, List.getElem_cons_zero]
      rw [← hpar]
      exact (e (hG.treeParent o v)
        ⟨v, hG.mem_childrenFinset_iff.mpr (hG.isChild_treeParent hne)⟩).isLt

include hG o in
private noncomputable def isoToFun [DecidableEq V] (v : V) : SphericallySymmetricVertex deg :=
  ⟨isoToListAux hG o deg e (G.dist o v) v, isoToListAux_bound hG o deg e (G.dist o v) v rfl⟩

private lemma isoToFun_root [DecidableEq V] : isoToFun hG o deg e o = .root deg := by
  apply Subtype.ext; change isoToListAux hG o deg e (G.dist o o) o = []
  rw [dist_self, isoToListAux]

private lemma isoToFun_child [DecidableEq V] {w v : V} (hwv : hG.IsChild o w v) :
    ∃ hk : (e w ⟨v, hG.mem_childrenFinset_iff.mpr hwv⟩).val <
        deg (isoToFun hG o deg e w).val.length,
      isoToFun hG o deg e v =
        (isoToFun hG o deg e w).snoc (e w ⟨v, hG.mem_childrenFinset_iff.mpr hwv⟩).val hk := by
  have hk : (e w ⟨v, hG.mem_childrenFinset_iff.mpr hwv⟩).val <
      deg (isoToFun hG o deg e w).val.length := by
    change _ < deg (isoToListAux hG o deg e (G.dist o w) w).length
    rw [isoToListAux_length hG o deg e (G.dist o w) w rfl]
    exact (e w ⟨v, hG.mem_childrenFinset_iff.mpr hwv⟩).isLt
  refine ⟨hk, Subtype.ext ?_⟩
  have hdist : G.dist o v = G.dist o w + 1 := (hG.isChild_iff_adj_and_dist_eq.mp hwv).2
  change isoToListAux hG o deg e (G.dist o v) v =
    isoToListAux hG o deg e (G.dist o w) w ++ [(e w ⟨v, hG.mem_childrenFinset_iff.mpr hwv⟩).val]
  rw [hdist, isoToListAux, dite_eq_right_of_eq_false (eq_false hwv.ne_root)]
  have hpair : ∀ (p : V) (_ : p = w) (hvp : hG.IsChild o p v),
      isoToListAux hG o deg e (G.dist o w) p ++ [(e p ⟨v, hG.mem_childrenFinset_iff.mpr hvp⟩).val] =
      isoToListAux hG o deg e (G.dist o w) w ++
        [(e w ⟨v, hG.mem_childrenFinset_iff.mpr hwv⟩).val] := by rintro p rfl _; rfl
  exact hpair (hG.treeParent o v) (hG.isAncestor_treeParent_of_isChild hwv)
    (hG.isChild_treeParent hwv.ne_root)

include hG deg in
private noncomputable def isoStepChild (w : V) (k : ℕ) : V :=
  if hk : k < deg (G.dist o w) then ((e w).symm ⟨k, hk⟩).val else o

include hG deg in
private noncomputable def isoInvList (l : List ℕ) : V :=
  l.foldl (isoStepChild hG o deg e) o

private lemma isoInvList_dist :
    ∀ l : List ℕ, (∀ i (hi : i < l.length), l[i] < deg i) →
      G.dist o (isoInvList hG o deg e l) = l.length := by
  intro l; induction l using List.reverseRecOn with
  | nil => intro _; simp [isoInvList]
  | append_singleton l k ih =>
    intro hbound
    have hl : ∀ i (hi : i < l.length), l[i] < deg i := fun i hi ↦ by
      have h1 := hbound i (by simp; omega); rwa [List.getElem_append_left hi] at h1
    have hdl := ih hl
    have hk : k < deg (G.dist o (isoInvList hG o deg e l)) := by
      rw [hdl]; simpa using hbound l.length (by simp)
    have hstep : isoStepChild hG o deg e (isoInvList hG o deg e l) k =
        ((e (isoInvList hG o deg e l)).symm ⟨k, hk⟩).val := by
      rw [isoStepChild, dite_eq_left_of_eq_true (eq_true hk)]
    rw [isoInvList, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change G.dist o (isoStepChild hG o deg e (isoInvList hG o deg e l) k) = (l ++ [k]).length
    rw [hstep]
    have hch : hG.IsChild o (isoInvList hG o deg e l) ((e _).symm ⟨k, hk⟩).val :=
      hG.mem_childrenFinset_iff.mp ((e _).symm ⟨k, hk⟩).property
    rw [(hG.isChild_iff_adj_and_dist_eq.mp hch).2, hdl, List.length_append, List.length_singleton]

private lemma isoInvFun_snoc (x : SphericallySymmetricVertex deg) (k : ℕ)
    (hk : k < deg x.val.length) :
    ∃ hk' : k < deg (G.dist o (isoInvList hG o deg e x.val)),
      isoInvList hG o deg e (x.snoc k hk).val =
        ((e (isoInvList hG o deg e x.val)).symm ⟨k, hk'⟩).val := by
  have hk' : k < deg (G.dist o (isoInvList hG o deg e x.val)) := by
    rw [isoInvList_dist hG o deg e x.val x.property]; exact hk
  refine ⟨hk', ?_⟩
  rw [SphericallySymmetricVertex.snoc_val, isoInvList, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  change isoStepChild hG o deg e (isoInvList hG o deg e x.val) k = _
  rw [isoStepChild, dite_eq_left_of_eq_true (eq_true hk')]

private lemma isoInvList_isoToFun [DecidableEq V] :
    ∀ n (v : V), G.dist o v = n → isoInvList hG o deg e (isoToFun hG o deg e v).val = v
  | 0, v, hv => by
    have hvo : v = o := (hG.connected.dist_eq_zero_iff.mp hv).symm
    subst hvo; rw [isoToFun_root]; simp [isoInvList]
  | n + 1, v, hv => by
    have hne : v ≠ o := fun h ↦ by rw [h, dist_self] at hv; omega
    let p := hG.treeParent o v
    have hchild := hG.isChild_treeParent hne
    have hp_dist : G.dist o p = n := by
      have hlen := hG.vertexLength_treeParent_add_one hne
      rw [vertexLength_def, vertexLength_def] at hlen; exact Nat.succ_inj.mp (hlen.trans hv)
    obtain ⟨hk, hsnoc⟩ := isoToFun_child hG o deg e hchild
    obtain ⟨hk', hinv⟩ := isoInvFun_snoc hG o deg e (isoToFun hG o deg e p) _ hk
    rw [hsnoc, hinv]
    have hp_ih := isoInvList_isoToFun n p hp_dist
    have hlast : ∀ (q : V) (_ : q = p)
        (h' : (e p ⟨v, hG.mem_childrenFinset_iff.mpr hchild⟩).val < deg (G.dist o q)),
        ((e q).symm ⟨(e p ⟨v, hG.mem_childrenFinset_iff.mpr hchild⟩).val, h'⟩).val = v := by
      rintro q rfl h'
      exact congrArg Subtype.val ((e p).symm_apply_apply ⟨v, hG.mem_childrenFinset_iff.mpr hchild⟩)
    exact hlast _ hp_ih hk'

private noncomputable def rootedIsoOfChildEquiv [DecidableEq V] :
    G ≃g sphericallySymmetricTree deg where
  toFun := isoToFun hG o deg e
  invFun x := isoInvList hG o deg e x.val
  left_inv v := isoInvList_isoToFun hG o deg e (G.dist o v) v rfl
  right_inv x := by
    suffices ∀ n (y : SphericallySymmetricVertex deg), y.val.length = n →
        isoToFun hG o deg e (isoInvList hG o deg e y.val) = y from this x.val.length x rfl
    intro n; induction n with
    | zero =>
      intro y hy; have hyr : y = .root deg := Subtype.ext (List.eq_nil_of_length_eq_zero hy)
      subst hyr; simp [isoInvList, isoToFun_root]
    | succ n ih =>
      intro y hy
      have hyne : y ≠ .root deg := fun h ↦ by
        rw [h, SphericallySymmetricVertex.root_val, List.length_nil] at hy; omega
      obtain ⟨k, hk, hysnoc⟩ := SphericallySymmetricVertex.eq_snoc_parent_iff.mpr ⟨hyne, rfl⟩
      obtain ⟨hk', hinv⟩ := isoInvFun_snoc hG o deg e y.parent k hk
      let w := isoInvList hG o deg e y.parent.val
      let c := (e w).symm ⟨k, hk'⟩
      have hchild : hG.IsChild o w c.val := hG.mem_childrenFinset_iff.mp c.property
      obtain ⟨hk2, hsnoc2⟩ := isoToFun_child hG o deg e hchild
      have hp_ih := ih y.parent (by simp [hy])
      have hk_eq : (e w ⟨c.val, hG.mem_childrenFinset_iff.mpr hchild⟩).val = k :=
        congrArg Fin.val ((e w).apply_symm_apply ⟨k, hk'⟩)
      conv_lhs => rw [hysnoc, hinv]
      change isoToFun hG o deg e c.val = y
      rw [hsnoc2]
      apply Subtype.ext
      rw [SphericallySymmetricVertex.snoc_val, hp_ih, hk_eq]
      exact congrArg Subtype.val hysnoc.symm
  map_rel_iff' {u v} := by
    let f := isoToFun hG o deg e
    have hfg : ∀ w, isoInvList hG o deg e (f w).val = w :=
      fun w ↦ isoInvList_isoToFun hG o deg e (G.dist o w) w rfl
    have hchild_iff : ∀ a b : V,
        (isTree_sphericallySymmetricTree deg).IsChild (.root deg) (f a) (f b) ↔
          hG.IsChild o a b := fun a b ↦ ⟨fun hch ↦ by
      obtain ⟨k, hk, hfb⟩ := (isChild_sphericallySymmetricTree_iff deg).mp hch
      obtain ⟨hk', hinv⟩ := isoInvFun_snoc hG o deg e (f a) k hk
      rw [← hfg b, hfb, hinv]
      simpa [hfg a] using hG.mem_childrenFinset_iff.mp
        ((e (isoInvList hG o deg e (f a).val)).symm ⟨k, hk'⟩).property, fun hch ↦ by
      obtain ⟨hk, hsnoc⟩ := isoToFun_child hG o deg e hch
      exact (isChild_sphericallySymmetricTree_iff deg).mpr ⟨_, hk, hsnoc⟩⟩
    change (sphericallySymmetricTree deg).Adj (f u) (f v) ↔ G.Adj u v
    rw [(isTree_sphericallySymmetricTree deg).adj_iff_isChild_or_isChild (o := .root deg),
      hG.adj_iff_isChild_or_isChild (o := o), hchild_iff u v, hchild_iff v u]

private lemma rootedIsoOfChildEquiv_child_zero [DecidableEq V] {w v : V} (hwv : hG.IsChild o w v)
    (h0 : (e w ⟨v, hG.mem_childrenFinset_iff.mpr hwv⟩).val = 0)
    (hw_rep : (rootedIsoOfChildEquiv hG o deg e w).val = List.replicate (G.dist o w) 0) :
    (rootedIsoOfChildEquiv hG o deg e v).val = List.replicate (G.dist o v) 0 := by
  obtain ⟨_, hsnoc⟩ := isoToFun_child hG o deg e hwv
  have hval : (rootedIsoOfChildEquiv hG o deg e v).val =
      (rootedIsoOfChildEquiv hG o deg e w).val ++ [0] := by
    change (isoToFun hG o deg e v).val = (isoToFun hG o deg e w).val ++ [0]
    rw [hsnoc, SphericallySymmetricVertex.snoc_val, h0]
  rw [hval, hw_rep, (hG.isChild_iff_adj_and_dist_eq.mp hwv).2, List.replicate_succ']

end WithChildEquiv

private noncomputable def childEquivZeroAt
    (hcard : ∀ w : V, (hG.childrenFinset o w).card = deg (G.dist o w))
    (pick : ∀ w : V, Option (hG.childrenFinset o w)) :
    ∀ w : V, hG.childrenFinset o w ≃ Fin (deg (G.dist o w)) := fun w ↦
  let f₀ : hG.childrenFinset o w ≃ Fin (deg (G.dist o w)) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard w])
  match pick w with
  | none => f₀
  | some c =>
    let hpos : 0 < deg (G.dist o w) := lt_of_le_of_lt (Nat.zero_le _) (f₀ c).isLt
    f₀.trans (Equiv.swap (f₀ c) ⟨0, hpos⟩)

private lemma exists_rootedIso_rep_vertex
    (hcard : ∀ w : V, (hG.childrenFinset o w).card = deg (G.dist o w)) (u : V) :
    ∃ φ : G ≃g sphericallySymmetricTree deg,
      φ o = .root deg ∧ (φ u).val = List.replicate (G.dist o u) 0 := by
  classical
  have hplen : (hG.uniquePath o u).length = G.dist o u := hG.uniquePath_length_eq_dist o u
  let pick : ∀ w : V, Option (hG.childrenFinset o w) := fun w ↦
    if hw : hG.IsAncestor o w u ∧ G.dist o w < G.dist o u then
      have hget_w : (hG.uniquePath o u).getVert (G.dist o w) = w := by
        rw [← hG.uniquePath_append_of_mem_support hw.1, Walk.getVert_append]
        simp [hG.uniquePath_length_eq_dist o w]
      have hadj : G.Adj w ((hG.uniquePath o u).getVert (G.dist o w + 1)) :=
        Eq.subst (motive := fun x ↦ G.Adj x _) hget_w
          ((hG.uniquePath o u).adj_getVert_succ (hplen.symm ▸ hw.2))
      some ⟨(hG.uniquePath o u).getVert (G.dist o w + 1), hG.mem_childrenFinset_iff.mpr
        (hG.isChild_iff_adj_and_dist_eq.mpr ⟨hadj, dist_uniquePath_getVert hG o u hw.2⟩)⟩
    else none
  let e' := childEquivZeroAt hG o deg hcard pick
  let φ := rootedIsoOfChildEquiv hG o deg e'
  refine ⟨φ, isoToFun_root hG o deg e', ?_⟩
  have hrep : ∀ k : ℕ, k ≤ G.dist o u →
      (φ ((hG.uniquePath o u).getVert k)).val = List.replicate k 0 := fun k ↦ by
    induction k with
    | zero => intro _; simp [φ, rootedIsoOfChildEquiv, isoToFun_root]
    | succ k ih =>
      intro hk
      let w := (hG.uniquePath o u).getVert k; let c := (hG.uniquePath o u).getVert (k + 1)
      have hw_dist : G.dist o w = k := dist_uniquePath_getVert hG o u (by omega)
      have hc_dist : G.dist o c = k + 1 := dist_uniquePath_getVert hG o u hk
      have hchild : hG.IsChild o w c := hG.isChild_iff_adj_and_dist_eq.mpr
        ⟨(hG.uniquePath o u).adj_getVert_succ (hplen.symm ▸ (by omega)), by rw [hc_dist, hw_dist]⟩
      have hpick : pick w = some ⟨c, hG.mem_childrenFinset_iff.mpr hchild⟩ := by
        dsimp only [pick]
        rw [dite_eq_left_of_eq_true
          (eq_true ⟨(hG.uniquePath o u).getVert_mem_support k, by omega⟩)]
        exact congrArg some (Subtype.ext (by simp [c, hw_dist]))
      have h0 : (e' w ⟨c, hG.mem_childrenFinset_iff.mpr hchild⟩).val = 0 := by
        dsimp only [e', childEquivZeroAt]; rw [hpick]; simp
      simpa [hc_dist] using rootedIsoOfChildEquiv_child_zero hG o deg e' hchild h0
        (by rw [hw_dist]; exact ih (by omega))
  have hpend : (hG.uniquePath o u).getVert (G.dist o u) = u := by
    rw [← hplen, Walk.getVert_length]
  simpa [hpend] using hrep (G.dist o u) le_rfl

private lemma exists_rootedIso_rep_downray
    (hcard : ∀ w : V, (hG.childrenFinset o w).card = deg (G.dist o w))
    {r : ℕ → V} (hr : hG.IsDownray o r) :
    ∃ φ : G ≃g sphericallySymmetricTree deg,
      φ o = .root deg ∧ ∀ n : ℕ, (φ (r n)).val = List.replicate n 0 := by
  classical
  let pick : ∀ w : V, Option (hG.childrenFinset o w) := fun w ↦
    if hw : r (G.dist o w) = w then
      some ⟨r (G.dist o w + 1), hG.mem_childrenFinset_iff.mpr
        (Eq.subst (motive := fun x ↦ hG.IsChild o x (r (G.dist o w + 1))) hw (hr.2 (G.dist o w)))⟩
    else none
  let e' := childEquivZeroAt hG o deg hcard pick
  let φ := rootedIsoOfChildEquiv hG o deg e'
  refine ⟨φ, isoToFun_root hG o deg e', fun n ↦ ?_⟩
  induction n with
  | zero => rw [hr.1]; exact congrArg Subtype.val (isoToFun_root hG o deg e')
  | succ n ih =>
    have hdn : G.dist o (r n) = n := by simpa using hr.dist_root n
    have hdn1 : G.dist o (r (n + 1)) = n + 1 := by simpa using hr.dist_root (n + 1)
    have hpick : pick (r n) = some ⟨r (n + 1), hG.mem_childrenFinset_iff.mpr (hr.2 n)⟩ := by
      simp only [pick, hdn, ↓reduceDIte]
    have h0 : (e' (r n) ⟨r (n + 1), hG.mem_childrenFinset_iff.mpr (hr.2 n)⟩).val = 0 := by
      dsimp only [e', childEquivZeroAt]; rw [hpick]; simp
    simpa [hdn1] using
      rootedIsoOfChildEquiv_child_zero hG o deg e' (hr.2 n) h0 (by rw [hdn]; exact ih)

end SphericallySymmetricIso

private lemma card_childrenFinset_eq_semiHomogeneousDeg {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (v : V) :
    (h.isTree.childrenFinset o v).card = semiHomogeneousDeg qPlus qMinus (G.dist o v) := by
  by_cases hvo : v = o
  · subst hvo; rw [h.card_childrenFinset_root, dist_self, semiHomogeneousDeg_zero]
  · rw [h.card_childrenFinset_of_ne hvo, h.degAt_def]
    have h0 : G.dist o v ≠ 0 := fun hd ↦ hvo (h.isTree.connected.dist_eq_zero_iff.mp hd).symm
    by_cases hv : Even (G.dist o v)
    · simp [hv, semiHomogeneousDeg_even qPlus qMinus h0 hv]
    · simp [hv, semiHomogeneousDeg_odd qPlus qMinus (Nat.not_even_iff_odd.mp hv)]

/-- **Classification of spherically symmetric rooted trees**: any locally finite rooted tree
`(G, o)` whose child counts depend only on depth via `deg n` is rooted-isomorphic to
`sphericallySymmetricTree deg`. -/
theorem exists_rootedIso_sphericallySymmetricTree {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) [G.LocallyFinite] (o : V) (deg : ℕ → ℕ)
    (hcard : ∀ v : V, (hG.childrenFinset o v).card = deg (G.dist o v)) :
    ∃ φ : G ≃g sphericallySymmetricTree deg, φ o = .root deg := by
  classical
  exact ⟨rootedIsoOfChildEquiv hG o deg fun w ↦
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard w]),
    isoToFun_root hG o deg _⟩

/-- Every semi-homogeneous tree `(G, o, qPlus, qMinus)` is rooted-isomorphic to the canonical
model `semiHomogeneousTree qPlus qMinus`. -/
theorem IsSemiHomogeneousTree.exists_iso_semiHomogeneousTree {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ}
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) :
    ∃ φ : G ≃g semiHomogeneousTree qPlus qMinus,
      φ o = SphericallySymmetricVertex.root (semiHomogeneousDeg qPlus qMinus) :=
  exists_rootedIso_sphericallySymmetricTree h.isTree o (semiHomogeneousDeg qPlus qMinus)
    (card_childrenFinset_eq_semiHomogeneousDeg h)

/-- **Sphere transitivity**: in a semi-homogeneous tree `(G, o, qPlus, qMinus)`, any two vertices
at equal distance from `o` are related by a rooted automorphism in `G.RootedAut o`. -/
theorem IsSemiHomogeneousTree.exists_rootedAut_map_eq {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {o u v : V} {qPlus qMinus : ℕ}
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hdist : G.dist o u = G.dist o v) :
    ∃ φ : G.RootedAut o, φ.val u = v := by
  obtain ⟨φ₁, h1o, h1u⟩ := exists_rootedIso_rep_vertex h.isTree o
    (semiHomogeneousDeg qPlus qMinus) (card_childrenFinset_eq_semiHomogeneousDeg h) u
  obtain ⟨φ₂, h2o, h2v⟩ := exists_rootedIso_rep_vertex h.isTree o
    (semiHomogeneousDeg qPlus qMinus) (card_childrenFinset_eq_semiHomogeneousDeg h) v
  refine ⟨⟨φ₁.trans φ₂.symm, by simp [h1o, φ₂.symm_apply_eq.mpr h2o.symm]⟩, ?_⟩
  have heq : φ₁ u = φ₂ v := Subtype.ext (by rw [h1u, h2v, hdist])
  simp [heq]

/-- **Downray transitivity**: in a semi-homogeneous tree `(G, o, qPlus, qMinus)`, any two rooted
geodesic downrays are carried onto one another by a rooted automorphism in `G.RootedAut o`. -/
theorem IsSemiHomogeneousTree.exists_rootedAut_map_downray {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ}
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) {r₁ r₂ : ℕ → V}
    (hr₁ : h.isTree.IsDownray o r₁) (hr₂ : h.isTree.IsDownray o r₂) :
    ∃ φ : G.RootedAut o, ∀ n : ℕ, φ.val (r₁ n) = r₂ n := by
  obtain ⟨φ₁, h1o, h1r⟩ := exists_rootedIso_rep_downray h.isTree o
    (semiHomogeneousDeg qPlus qMinus) (card_childrenFinset_eq_semiHomogeneousDeg h) hr₁
  obtain ⟨φ₂, h2o, h2r⟩ := exists_rootedIso_rep_downray h.isTree o
    (semiHomogeneousDeg qPlus qMinus) (card_childrenFinset_eq_semiHomogeneousDeg h) hr₂
  refine ⟨⟨φ₁.trans φ₂.symm, by simp [h1o, φ₂.symm_apply_eq.mpr h2o.symm]⟩, fun n ↦ ?_⟩
  have heq : φ₁ (r₁ n) = φ₂ (r₂ n) := Subtype.ext (by rw [h1r n, h2r n])
  simp [heq]

/-- **Same-parity vertex transitivity**: in a semi-homogeneous tree, any two vertices `u, v` at
even mutual distance are mapped to each other by a graph automorphism of `G`. -/
theorem IsSemiHomogeneousTree.exists_iso_self_map_eq {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {o u v : V} {qPlus qMinus : ℕ}
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (heven : Even (G.dist u v)) :
    ∃ φ : G ≃g G, φ u = v := by
  have hcol := (h.isTree.even_dist_iff_parityColoring_eq o u v).mp heven
  have hev_iff : Even (G.dist o u) ↔ Even (G.dist o v) := by
    rw [← h.isTree.parityColoring_eq_false_iff, ← h.isTree.parityColoring_eq_false_iff, hcol]
  by_cases hu : Even (G.dist o u)
  · have hv := hev_iff.mp hu
    obtain ⟨φ₁, h1⟩ := (h.reroot_even hu).exists_iso_semiHomogeneousTree
    obtain ⟨φ₂, h2⟩ := (h.reroot_even hv).exists_iso_semiHomogeneousTree
    exact ⟨φ₁.trans φ₂.symm, by simp [h1, φ₂.symm_apply_eq.mpr h2.symm]⟩
  · have hv : ¬ Even (G.dist o v) := fun h' ↦ hu (hev_iff.mpr h')
    obtain ⟨φ₁, h1⟩ := (h.reroot_odd (Nat.not_even_iff_odd.mp hu)).exists_iso_semiHomogeneousTree
    obtain ⟨φ₂, h2⟩ := (h.reroot_odd (Nat.not_even_iff_odd.mp hv)).exists_iso_semiHomogeneousTree
    exact ⟨φ₁.trans φ₂.symm, by simp [h1, φ₂.symm_apply_eq.mpr h2.symm]⟩

/-- Any semi-homogeneous tree with equal parameters `qPlus = qMinus` is `(qPlus + 1)`-regular. -/
theorem IsSemiHomogeneousTree.isRegularOfDegree_of_eq {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {o : V} {q : ℕ} (h : G.IsSemiHomogeneousTree o q q) :
    G.IsRegularOfDegree (q + 1) :=
  h.isBipartiteSemiregular.isRegularOfDegree_of_eq

/-- Every `(q + 1)`-regular tree is semi-homogeneous with parameters `(q, q)` at any root `o`. -/
theorem IsSemiHomogeneousTree.of_isRegularOfDegree {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : G.IsTree) {q : ℕ} (hreg : G.IsRegularOfDegree (q + 1)) (o : V) :
    G.IsSemiHomogeneousTree o q q :=
  ⟨hG, fun _ ↦ hreg.degree_eq _, fun _ ↦ hreg.degree_eq _⟩

end CanonicalModelAndTransitivity

/-! ### 4. Halved Graph Polygonal Structure -/

section HalvedGraphStructure

variable {V : Type*} {G : SimpleGraph V}

/-- Every halved graph `G.halvedGraph S` of a locally finite simple graph `G` is locally finite.
-/
noncomputable instance instLocallyFiniteHalvedGraph (G : SimpleGraph V) [G.LocallyFinite]
    (S : Set V) : (G.halvedGraph S).LocallyFinite := fun u ↦ by
  have hsub : Subtype.val '' (G.halvedGraph S).neighborSet u ⊆
      ⋃ m ∈ G.neighborFinset u.val, G.neighborSet m := by
    rintro _ ⟨v, hv, rfl⟩
    have hed : G.edist u.val v.val = 2 := (halvedGraph_adj G S u v).mp hv
    have hreach : G.Reachable u.val v.val := edist_ne_top_iff_reachable.mp (by rw [hed]; simp)
    have hdist : G.dist u.val v.val = 2 := by
      have hcoe := hreach.coe_dist_eq_edist; rw [hed] at hcoe; exact_mod_cast hcoe
    obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
    have hmid : ∀ a b : V, ∀ q : G.Walk a b, q.length = 2 → ∃ m, G.Adj a m ∧ G.Adj m b := by
      intro a b q hq
      cases q with
      | nil => simp at hq
      | @cons _ m _ ham q1 =>
        cases q1 with
        | nil => simp at hq
        | @cons _ _ _ hmb q2 =>
          cases q2 with
          | nil => exact ⟨m, ham, hmb⟩
          | cons _ _ => simp at hq
    obtain ⟨m, hum, hmv⟩ := hmid u.val v.val p (hp.trans hdist)
    simp only [Set.mem_iUnion, mem_neighborFinset, mem_neighborSet]
    exact ⟨m, hum, hmv⟩
  have hfin : (Subtype.val '' (G.halvedGraph S).neighborSet u).Finite :=
    ((G.neighborFinset u.val).finite_toSet.biUnion fun m _ ↦ Set.toFinite (G.neighborSet m)).subset
      hsub
  exact (hfin.of_finite_image Subtype.val_injective.injOn).fintype

private def boolEquivFinTwo : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := decide (i = 1)
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

private lemma parityColoring_set_eq (hG : G.IsTree) (o : V) (b : Bool) :
    {v : V | hG.parityColoring o v = b} =
      {v : V | (G.recolorOfEquiv boolEquivFinTwo (hG.parityColoring o)) v = boolEquivFinTwo b} := by
  ext v; exact boolEquivFinTwo.injective.eq_iff.symm

/-- In any tree with `[Nontrivial V]`, the halved graph on either parity color class is
connected. -/
theorem IsTree.connected_halvedGraph_parityColoring (hG : G.IsTree) [Nontrivial V]
    (o : V) (b : Bool) :
    (G.halvedGraph {v : V | hG.parityColoring o v = b}).Connected := by
  have hnon : ∃ v : V,
      (G.recolorOfEquiv boolEquivFinTwo (hG.parityColoring o)) v = boolEquivFinTwo b := by
    cases b
    · refine ⟨o, ?_⟩
      change boolEquivFinTwo (hG.parityColoring o o) = boolEquivFinTwo false
      rw [hG.parityColoring_root]
    · obtain ⟨w, hw⟩ := exists_ne o
      let c := (hG.uniquePath o w).snd
      have hadj : G.Adj o c := (hG.uniquePath o w).adj_snd (Walk.not_nil_of_ne hw.symm)
      refine ⟨c, ?_⟩
      change boolEquivFinTwo (hG.parityColoring o c) = boolEquivFinTwo true
      rw [hG.parityColoring_eq_true_iff.mpr (by rw [dist_eq_one_iff_adj.mpr hadj]; exact ⟨0, rfl⟩)]
  rw [parityColoring_set_eq]
  exact connected_halvedGraph_bipartite hG.connected _ (boolEquivFinTwo b) hnon

/-- In any tree, the halved graph on the root's parity class (`false`) is connected without
requiring `[Nontrivial V]`. -/
theorem IsTree.connected_halvedGraph_parityColoring_false (hG : G.IsTree) (o : V) :
    (G.halvedGraph {v : V | hG.parityColoring o v = false}).Connected := by
  rw [parityColoring_set_eq]
  exact connected_halvedGraph_bipartite hG.connected _ (boolEquivFinTwo false)
    ⟨o, by change boolEquivFinTwo (hG.parityColoring o o) = _; rw [hG.parityColoring_root]⟩

/-- Shortest-path distance in the halved graph on a parity class of a tree equals `G.dist / 2`. -/
theorem IsTree.dist_halvedGraph_parityColoring (hG : G.IsTree) (o : V) (b : Bool)
    (u v : {v : V | hG.parityColoring o v = b}) :
    (G.halvedGraph {v : V | hG.parityColoring o v = b}).dist u v = G.dist u.val v.val / 2 := by
  let c2 := G.recolorOfEquiv boolEquivFinTwo (hG.parityColoring o)
  let e : G.halvedGraph {v : V | hG.parityColoring o v = b} ≃g
      G.halvedGraph {v : V | c2 v = boolEquivFinTwo b} :=
    { toEquiv :=
        { toFun := fun x ↦ ⟨x.val, by change boolEquivFinTwo _ = _; rw [x.property]⟩
          invFun := fun x ↦ ⟨x.val, boolEquivFinTwo.injective x.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := fun {x y} ↦ by rw [halvedGraph_adj, halvedGraph_adj]; rfl }
  rw [← e.dist_eq u v, dist_halvedGraph_bipartite hG.connected c2 (boolEquivFinTwo b) (e u) (e v)]
  rfl

/-- Every semi-homogeneous tree has a connected halved graph on both parity classes. -/
theorem IsSemiHomogeneousTree.connected_halvedGraph [G.LocallyFinite] {o : V}
    {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus) (b : Bool) :
    (G.halvedGraph {v : V | h.isTree.parityColoring o v = b}).Connected := by
  have hdeg : G.degree o = qPlus + 1 := h.degree_even (by simp)
  have : Nontrivial V := G.nontrivial_of_degree_ne_zero (by rw [hdeg]; exact Nat.succ_ne_zero qPlus)
  exact h.isTree.connected_halvedGraph_parityColoring o b

/-- In any tree `G`, two vertices at distance `2` have a unique common neighbor. -/
theorem IsTree.existsUnique_midpoint_of_dist_eq_two (hG : G.IsTree) {u v : V}
    (h : G.dist u v = 2) : ∃! m : V, G.Adj u m ∧ G.Adj m v := by
  have hne : u ≠ v := fun huv ↦ by subst huv; simp at h
  let p := hG.uniquePath u v
  have hplen : p.length = 2 := (hG.uniquePath_length_eq_dist u v).trans h
  cases hp : p with
  | nil => simp [hp] at hplen
  | @cons _ m _ hum p1 =>
    cases p1 with
    | nil => simp [hp] at hplen
    | @cons _ w _ hmv p2 =>
      cases p2 with
      | cons _ _ => simp [hp] at hplen
      | nil =>
        refine ⟨m, ⟨hum, hmv⟩, fun m' ⟨hum', hmv'⟩ ↦ ?_⟩
        let q : G.Walk u v := Walk.cons hum' (Walk.cons hmv' Walk.nil)
        have hqpath : q.IsPath := by
          rw [Walk.cons_isPath_iff]
          refine ⟨(Walk.cons_isPath_iff hmv' Walk.nil).mpr ⟨Walk.IsPath.nil, by simp [hmv'.ne]⟩,
            by simp [hne, hum'.ne]⟩
        simpa [q] using congrArg Walk.snd ((hG.uniquePath_eq_of_isPath hqpath).trans hp)

/-- Adjacency in `G.halvedGraph` on a parity class of a tree holds iff `u ≠ v` and `u, v` share
a neighbor in `G`. -/
theorem IsTree.halvedGraph_adj_iff_exists_midpoint (hG : G.IsTree) (o : V) (b : Bool)
    (u v : {v : V | hG.parityColoring o v = b}) :
    (G.halvedGraph {v : V | hG.parityColoring o v = b}).Adj u v ↔
      u ≠ v ∧ ∃ m : V, G.Adj u.val m ∧ G.Adj m v.val := by
  rw [halvedGraph_adj_iff_dist hG.connected]
  constructor
  · intro hd
    have hne : u ≠ v := fun huv ↦ by subst huv; simp at hd
    obtain ⟨m, hm, _⟩ := hG.existsUnique_midpoint_of_dist_eq_two hd
    exact ⟨hne, m, hm⟩
  · rintro ⟨hne, m, hum, hmv⟩
    have hle : G.dist u.val v.val ≤ 2 :=
      (G.dist_le (Walk.cons hum (Walk.cons hmv Walk.nil))).trans_eq rfl
    have hpos : 0 < G.dist u.val v.val :=
      hG.connected.pos_dist_of_ne (fun huv ↦ hne (Subtype.ext huv))
    obtain ⟨k, hk⟩ :=
        (hG.even_dist_iff_parityColoring_eq o u.val v.val).mpr (u.property.trans v.property.symm)
    omega

/-- In the halved graph on a parity class `b` of a tree, the `G`-neighborhood of every
opposite-color vertex `m` forms a clique (polygon). -/
theorem IsTree.halvedGraph_isClique_neighborSet (hG : G.IsTree) (o : V) (b : Bool) (m : V) :
    (G.halvedGraph {v : V | hG.parityColoring o v = b}).IsClique
      {u : {v : V | hG.parityColoring o v = b} | G.Adj m u.val} := fun u hu v hv hne ↦
  (hG.halvedGraph_adj_iff_exists_midpoint o b u v).mpr ⟨hne, m, hu.symm, hv⟩

/-- In a locally finite tree, the degree of `u` in `G.halvedGraph` on its parity class equals
`∑ m ∈ G.neighborFinset u.1, (G.degree m - 1)`. -/
theorem IsTree.degree_halvedGraph_parityColoring (hG : G.IsTree) [G.LocallyFinite]
    (o : V) (b : Bool) (u : {v : V | hG.parityColoring o v = b}) :
    (G.halvedGraph {v : V | hG.parityColoring o v = b}).degree u =
      ∑ m ∈ G.neighborFinset u.val, (G.degree m - 1) := by
  classical
  let H := G.halvedGraph {v : V | hG.parityColoring o v = b}
  rw [← H.card_neighborFinset_eq_degree]
  have hcol_adj : ∀ {x y : V} {c : Bool}, G.Adj x y → hG.parityColoring o x = c →
      hG.parityColoring o y = !c := fun {x y c} hxy hx ↦ by
    have hne := (hG.parityColoring o).valid hxy; rw [hx] at hne
    cases hy : hG.parityColoring o y <;> cases c <;> simp_all
  have hbij : (H.neighborFinset u).card =
      ((G.neighborFinset u.val).sigma fun m ↦ (G.neighborFinset m).erase u.val).card := by
    refine Finset.card_bij
      (fun v hv ↦ ⟨Classical.choose
          (hG.existsUnique_midpoint_of_dist_eq_two
            ((halvedGraph_adj_iff_dist hG.connected _ u v).mp
              ((mem_neighborFinset H u v).mp hv))), v.val⟩)
      (fun v hv ↦ ?_)
      (fun v₁ _ v₂ _ heq ↦ Subtype.ext (congrArg Sigma.snd heq))
      (fun p hp ↦ ?_)
    · have hadj : H.Adj u v := (mem_neighborFinset H u v).mp hv
      have hdist : G.dist u.val v.val = 2 := (halvedGraph_adj_iff_dist hG.connected _ u v).mp hadj
      have hmid := (Classical.choose_spec (hG.existsUnique_midpoint_of_dist_eq_two hdist)).1
      simp only [Finset.mem_sigma, mem_neighborFinset, Finset.mem_erase]
      exact ⟨hmid.1, fun hvu ↦ hadj.ne (Subtype.ext hvu.symm), hmid.2⟩
    · simp only [Finset.mem_sigma, mem_neighborFinset, Finset.mem_erase] at hp
      have hvS : hG.parityColoring o p.2 = b := by
        simpa using hcol_adj hp.2.2 (hcol_adj hp.1 u.property)
      refine ⟨⟨p.2, hvS⟩, ?_, ?_⟩
      · rw [mem_neighborFinset, hG.halvedGraph_adj_iff_exists_midpoint o b]
        exact ⟨fun hsub ↦ hp.2.1 (congrArg Subtype.val hsub).symm, p.1, hp.1, hp.2.2⟩
      · have hadj : H.Adj u ⟨p.2, hvS⟩ := by
          rw [hG.halvedGraph_adj_iff_exists_midpoint o b]
          exact ⟨fun hsub ↦ hp.2.1 (congrArg Subtype.val hsub).symm, p.1, hp.1, hp.2.2⟩
        have hdist : G.dist u.val p.2 = 2 := (halvedGraph_adj_iff_dist hG.connected _ u _).mp hadj
        have huniq := (Classical.choose_spec (hG.existsUnique_midpoint_of_dist_eq_two hdist)).2
        exact Sigma.ext (huniq p.1 ⟨hp.1, hp.2.2⟩).symm (heq_of_eq rfl)
  rw [hbij, Finset.card_sigma]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hum : u.val ∈ G.neighborFinset m := (mem_neighborFinset G m u.val).mpr
    ((mem_neighborFinset G u.val m).mp hm).symm
  rw [Finset.card_erase_of_mem hum, G.card_neighborFinset_eq_degree]

/-- Exact vertex degree `(qPlus + 1) * qMinus` in the halved graph on the `false` (`+`) parity
class of a semi-homogeneous tree. -/
theorem IsSemiHomogeneousTree.degree_halvedGraph_false [G.LocallyFinite] {o : V}
    {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (u : {v : V | h.isTree.parityColoring o v = false}) :
    (G.halvedGraph {v : V | h.isTree.parityColoring o v = false}).degree u =
      (qPlus + 1) * qMinus := by
  rw [h.isTree.degree_halvedGraph_parityColoring o false u]
  have hu_even := h.isTree.parityColoring_eq_false_iff.mp u.property
  have hterm : ∀ m ∈ G.neighborFinset u.val, G.degree m - 1 = qMinus := fun m hm ↦ by
    have hm_deg := h.degree_neighbor_eq_oppDegAt_add_one ((mem_neighborFinset G u.val m).mp hm)
    rw [h.oppDegAt_of_even hu_even] at hm_deg; omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, G.card_neighborFinset_eq_degree,
    h.degree_even hu_even, smul_eq_mul]

/-- Exact vertex degree `(qMinus + 1) * qPlus` in the halved graph on the `true` (`-`) parity
class of a semi-homogeneous tree. -/
theorem IsSemiHomogeneousTree.degree_halvedGraph_true [G.LocallyFinite] {o : V}
    {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (u : {v : V | h.isTree.parityColoring o v = true}) :
    (G.halvedGraph {v : V | h.isTree.parityColoring o v = true}).degree u =
      (qMinus + 1) * qPlus := by
  rw [h.isTree.degree_halvedGraph_parityColoring o true u]
  have hu_odd := h.isTree.parityColoring_eq_true_iff.mp u.property
  have hterm : ∀ m ∈ G.neighborFinset u.val, G.degree m - 1 = qPlus := fun m hm ↦ by
    have hm_deg := h.degree_neighbor_eq_oppDegAt_add_one ((mem_neighborFinset G u.val m).mp hm)
    rw [h.oppDegAt_of_odd hu_odd] at hm_deg; omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, G.card_neighborFinset_eq_degree,
    h.degree_odd hu_odd, smul_eq_mul]

/-- The halved graph on the `false` parity class is `((qPlus + 1) * qMinus)`-regular. -/
theorem IsSemiHomogeneousTree.isRegularOfDegree_halvedGraph_false [G.LocallyFinite] {o : V}
    {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus) :
    (G.halvedGraph {v : V | h.isTree.parityColoring o v = false}).IsRegularOfDegree
      ((qPlus + 1) * qMinus) := fun u ↦ h.degree_halvedGraph_false u

/-- The halved graph on the `true` parity class is `((qMinus + 1) * qPlus)`-regular. -/
theorem IsSemiHomogeneousTree.isRegularOfDegree_halvedGraph_true [G.LocallyFinite] {o : V}
    {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus) :
    (G.halvedGraph {v : V | h.isTree.parityColoring o v = true}).IsRegularOfDegree
      ((qMinus + 1) * qPlus) := fun u ↦ h.degree_halvedGraph_true u

end HalvedGraphStructure

/-! ### 5. Concrete `[Nontrivial]` Positive and Negative Witnesses -/

section Witnesses

/-- Positive strictly semi-homogeneous witness: `semiHomogeneousTree 2 5` is a `(2, 5)`
semi-homogeneous tree. -/
theorem isSemiHomogeneousTree_two_five :
    (semiHomogeneousTree 2 5).IsSemiHomogeneousTree
      (SphericallySymmetricVertex.root (semiHomogeneousDeg 2 5)) 2 5 :=
  isSemiHomogeneousTree_semiHomogeneousTree 2 5

/-- Positive infinite witness: `SemiHomogeneousVertex 2 5` is infinite. -/
theorem infinite_semiHomogeneousVertex_two_five : Infinite (SemiHomogeneousVertex 2 5) :=
  isSemiHomogeneousTree_two_five.infinite (by decide) (by decide)

/-- Non-regularity witness: `semiHomogeneousTree 2 5` is not `d`-regular for any `d : ℕ`. -/
theorem not_isRegularOfDegree_semiHomogeneousTree_two_five (d : ℕ) :
    ¬ (semiHomogeneousTree 2 5).IsRegularOfDegree d := fun hreg ↦ by
  let o := SphericallySymmetricVertex.root (semiHomogeneousDeg 2 5)
  let c : SemiHomogeneousVertex 2 5 := o.snoc 0 (by decide)
  have ho : (semiHomogeneousTree 2 5).degree o = 3 :=
    isSemiHomogeneousTree_two_five.degree_even (by simp [o])
  have hc_dist : (semiHomogeneousTree 2 5).dist o c = 1 :=
    dist_root_sphericallySymmetricTree (semiHomogeneousDeg 2 5) c
  have hc : (semiHomogeneousTree 2 5).degree c = 6 :=
    isSemiHomogeneousTree_two_five.degree_odd (hc_dist ▸ ⟨0, rfl⟩)
  have h1 := (hreg o).trans (hreg c).symm
  omega

/-- Positive regular specialization: `semiHomogeneousTree q q` is `(q + 1)`-regular. -/
theorem isRegularOfDegree_semiHomogeneousTree_diag (q : ℕ) :
    (semiHomogeneousTree q q).IsRegularOfDegree (q + 1) :=
  (isSemiHomogeneousTree_semiHomogeneousTree q q).isRegularOfDegree_of_eq

private lemma pathGraph_degree_fin {n : ℕ} (v : Fin n) (s : Finset (Fin n))
    (hs : ∀ w : Fin n, (pathGraph n).Adj v w ↔ w ∈ s) : (pathGraph n).degree v = s.card := by
  have hset : (pathGraph n).neighborFinset v = s := by ext w; rw [mem_neighborFinset, hs w]
  rw [← (pathGraph n).card_neighborFinset_eq_degree, hset]

private lemma dist_pathGraph_zero_two {m : ℕ} : (pathGraph (m + 3)).dist 0 2 = 2 := by
  have h01 : (pathGraph (m + 3)).Adj 0 1 := by simp [pathGraph_adj]
  have h12 : (pathGraph (m + 3)).Adj 1 2 := by
    simp [pathGraph_adj, Nat.mod_eq_of_lt (by omega : 2 < m + 3)]
  have hle : (pathGraph (m + 3)).dist 0 2 ≤ 2 :=
    ((pathGraph (m + 3)).dist_le (Walk.cons h01 (Walk.cons h12 .nil))).trans_eq rfl
  have h02ne : (0 : Fin (m + 3)) ≠ 2 := fun h ↦ by
    have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (by omega : 2 < m + 3)] at hv
  have hpos := (isTree_pathGraph_add_one (m + 2)).connected.pos_dist_of_ne h02ne
  have hne1 : (pathGraph (m + 3)).dist 0 2 ≠ 1 := fun h1 ↦ by
    have hadj : (pathGraph (m + 3)).Adj 0 2 := dist_eq_one_iff_adj.mp h1
    simp [pathGraph_adj, Nat.mod_eq_of_lt (by omega : 2 < m + 3)] at hadj
  change 0 < (pathGraph (m + 3)).dist 0 2 at hpos
  change (pathGraph (m + 3)).dist 0 2 ≤ 2 at hle
  omega

private lemma dist_pathGraph_three_zero (x : Fin 3) : (pathGraph 3).dist 0 x = x.val := by
  fin_cases x
  · simp
  · exact dist_eq_one_iff_adj.mpr (by simp [pathGraph_adj])
  · exact dist_pathGraph_zero_two (m := 0)

/-- Negative witness on `[Nontrivial (Fin 3)]`: `pathGraph 3` is a tree, yet fails
`IsSemiHomogeneousTree (pathGraph 3) 0 1 1`. -/
theorem pathGraph_three_not_isSemiHomogeneousTree :
    (pathGraph 3).IsTree ∧ ¬ (pathGraph 3).IsSemiHomogeneousTree 0 1 1 := by
  refine ⟨isTree_pathGraph_add_one 2, fun h ↦ ?_⟩
  have hdeg1 : (pathGraph 3).degree 0 = 1 :=
    pathGraph_degree_fin (0 : Fin 3) {1} fun w ↦ by fin_cases w <;> simp [pathGraph_adj]
  have hdeg2 : (pathGraph 3).degree 0 = 2 := h.degree_even (by simp)
  omega

/-- Positive finite witness: `pathGraph 3` rooted at leaf `0` is semi-homogeneous with parameters
`(0, 1)`. -/
theorem isSemiHomogeneousTree_pathGraph_three :
    (pathGraph 3).IsSemiHomogeneousTree 0 0 1 where
  isTree := isTree_pathGraph_add_one 2
  degree_even {v} hv := by
    rw [dist_pathGraph_three_zero] at hv
    fin_cases v
    · exact pathGraph_degree_fin (0 : Fin 3) {1} fun w ↦ by fin_cases w <;> simp [pathGraph_adj]
    · exact absurd hv (by decide)
    · exact pathGraph_degree_fin (2 : Fin 3) {1} fun w ↦ by fin_cases w <;> simp [pathGraph_adj]
  degree_odd {v} hv := by
    rw [dist_pathGraph_three_zero] at hv
    fin_cases v
    · exact absurd hv (by decide)
    · exact pathGraph_degree_fin (1 : Fin 3) {0, 2} fun w ↦ by fin_cases w <;> simp [pathGraph_adj]
    · exact absurd hv (by decide)

/-- Negative witness on `[Nontrivial (Fin 4)]`: `pathGraph 4` is not a semi-homogeneous tree
for any root `o` or parameter pair `(qPlus, qMinus)`. -/
theorem not_exists_isSemiHomogeneousTree_pathGraph_four :
    ¬ ∃ (o : Fin 4) (qPlus qMinus : ℕ), (pathGraph 4).IsSemiHomogeneousTree o qPlus qMinus := by
  rintro ⟨o, qPlus, qMinus, h⟩
  have hdeg0 : (pathGraph 4).degree 0 = 1 :=
    pathGraph_degree_fin (0 : Fin 4) {1} fun w ↦ by fin_cases w <;> simp [pathGraph_adj]
  have hdeg2 : (pathGraph 4).degree 2 = 2 :=
    pathGraph_degree_fin (2 : Fin 4) {1, 3} fun w ↦ by fin_cases w <;> simp [pathGraph_adj]
  have hc02 := (h.isTree.even_dist_iff_parityColoring_eq o 0 2).mp
    ⟨1, dist_pathGraph_zero_two (m := 1)⟩
  by_cases hc0 : h.isTree.parityColoring o 0 = false
  · have hd0 := h.degree_even (h.isTree.parityColoring_eq_false_iff.mp hc0)
    have hd2 := h.degree_even (h.isTree.parityColoring_eq_false_iff.mp (hc02 ▸ hc0))
    omega
  · have hc0' : h.isTree.parityColoring o 0 = true := Bool.eq_true_of_not_eq_false hc0
    have hd0 := h.degree_odd (h.isTree.parityColoring_eq_true_iff.mp hc0')
    have hd2 := h.degree_odd (h.isTree.parityColoring_eq_true_iff.mp (hc02 ▸ hc0'))
    omega

end Witnesses

end SimpleGraph

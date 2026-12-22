module

public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Connected Branch-Set Graph Minors, Clique Minors, and Wagner Planarity

This module develops the theory of connected branch-set graph minors on `SimpleGraph`, finite and
countably infinite clique minors, and Wagner planarity (exclusion of $K_5$ and $K_{3,3}$ as graph
minors), together with planarity of the doubly infinite integer Hasse path graph `SimpleGraph.hasse`
on `ℤ`:

1. **Connected branch-set minor models (`SimpleGraph.IsMinorModel`, `SimpleGraph.IsMinor`)**:
   reflexivity, full transitivity via unions of connected branch sets along witness edges,
   extension of injective adjacency-preserving maps, invariance under graph isomorphisms on both
   sides, and vertex-cardinality monotonicity on finite graphs.
2. **Finite and countably infinite clique minors (`SimpleGraph.HasCliqueMinor`,
   `SimpleGraph.HasInfiniteCliqueMinor`, `SimpleGraph.IsKInfMinorFree`)**: minor monotonicity and
   heredity, embedding of arbitrary finite simple graphs into the countably infinite complete graph
   $K_\infty$ on `ℕ`, and $K_\infty$-minor-freeness of every finite graph and every graph excluding
   some finite minor.
3. **Wagner planarity and the integer Hasse path (`SimpleGraph.IsWagnerPlanar`,
   `SimpleGraph.hasse` on `ℤ`)**: minor heredity and isomorphism invariance of Wagner planarity,
   planarity of all graphs on at most `4` vertices, non-planarity of $K_5$, exclusion of $K_3$ in
   `SimpleGraph.hasse ℤ` via discrete intermediate-value interval convexity, and Wagner planarity
   of `SimpleGraph.hasse ℤ`.

## Main declarations

* `SimpleGraph.IsMinorModel`, `SimpleGraph.IsMinor`: connected branch-set minor models and the
  graph minor relation, together with `SimpleGraph.isMinorModel_def`,
  `SimpleGraph.isMinorModel_iff`, `SimpleGraph.IsMinorModel.nonempty`,
  `SimpleGraph.IsMinorModel.connected`, `SimpleGraph.IsMinorModel.disjoint`,
  `SimpleGraph.IsMinorModel.exists_adj`, `SimpleGraph.IsMinorModel.connected_biUnion`,
  `SimpleGraph.IsMinorModel.comp`, `SimpleGraph.isMinor_def`, `SimpleGraph.isMinor_iff`,
  `SimpleGraph.IsMinor.refl`, `SimpleGraph.IsMinor.trans`,
  `SimpleGraph.IsMinor.of_injective_of_adj`, `SimpleGraph.Iso.isMinor_congr_left`,
  `SimpleGraph.Iso.isMinor_congr_right`, and `SimpleGraph.IsMinor.card_le`.
* `SimpleGraph.HasCliqueMinor`, `SimpleGraph.HasInfiniteCliqueMinor`,
  `SimpleGraph.IsKInfMinorFree`: finite $K_k$-minors, countably infinite $K_\infty$-minors, and
  $K_\infty$-minor-free graphs, together with `SimpleGraph.hasCliqueMinor_def`,
  `SimpleGraph.hasCliqueMinor_iff`, `SimpleGraph.HasCliqueMinor.le_card`,
  `SimpleGraph.hasInfiniteCliqueMinor_def`, `SimpleGraph.hasInfiniteCliqueMinor_iff`,
  `SimpleGraph.isKInfMinorFree_def`, `SimpleGraph.isKInfMinorFree_iff`,
  `SimpleGraph.HasInfiniteCliqueMinor.of_isMinor`, `SimpleGraph.IsKInfMinorFree.of_isMinor`,
  `SimpleGraph.Iso.hasInfiniteCliqueMinor_iff`, `SimpleGraph.Iso.isKInfMinorFree_iff`,
  `SimpleGraph.isMinor_top_nat_of_finite`,
  `SimpleGraph.isKInfMinorFree_of_not_isMinor_of_finite`,
  `SimpleGraph.isKInfMinorFree_of_not_hasCliqueMinor`, `SimpleGraph.isKInfMinorFree_of_finite`,
  `SimpleGraph.hasInfiniteCliqueMinor_top_nat`, and `SimpleGraph.not_isKInfMinorFree_top_nat`.
* `SimpleGraph.IsWagnerPlanar`: Wagner planarity (excluding $K_5$ and $K_{3,3}$ as minors),
  together with `SimpleGraph.isWagnerPlanar_def`, `SimpleGraph.isWagnerPlanar_iff`,
  `SimpleGraph.IsWagnerPlanar.not_isMinor_completeGraph_fin5`,
  `SimpleGraph.IsWagnerPlanar.not_isMinor_completeBipartiteGraph_fin3`,
  `SimpleGraph.IsWagnerPlanar.of_isMinor`, `SimpleGraph.Iso.isWagnerPlanar_iff`,
  `SimpleGraph.IsWagnerPlanar.isKInfMinorFree`, `SimpleGraph.isWagnerPlanar_of_card_le_four`, and
  `SimpleGraph.not_isWagnerPlanar_completeGraph_fin5`.
* `SimpleGraph.adj_hasse_int_iff`, `SimpleGraph.Walk.mem_support_hasse_of_min_le_of_le_max`,
  `SimpleGraph.not_isMinor_completeGraph_fin3_hasse_int`,
  `SimpleGraph.isWagnerPlanar_hasse_int`: adjacency characterization, discrete intermediate value
  property for linear Hasse walks, $K_3$-minor exclusion, and Wagner planarity of the doubly
  infinite integer Hasse path `SimpleGraph.hasse ℤ`.

## References

* Sariel Har-Peled, Kent Quanrud, *Notes on Approximation Algorithms for Polynomial-Expansion
  and Low-Density Graphs*, arXiv:1603.03098 (2016) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

section MinorModel

variable {U W V : Type*}

/-- Let $H$ be a simple graph on $W$ and $G$ a simple graph on $V$. A family of vertex subsets
$B \colon W \to \mathcal{P}(V)$ is a *minor model* of $H$ in $G$ if every branch set $B(u)$ is
nonempty and induces a connected subgraph of $G$, the branch sets are pairwise disjoint, and every
edge $u \sim_H v$ is witnessed by at least one edge of $G$ between $B(u)$ and $B(v)$. -/
def IsMinorModel (H : SimpleGraph W) (G : SimpleGraph V) (B : W → Set V) : Prop :=
  (∀ u, (B u).Nonempty) ∧ (∀ u, (G.induce (B u)).Connected) ∧
    Pairwise (fun u v ↦ Disjoint (B u) (B v)) ∧
    ∀ ⦃u v : W⦄, H.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y

/-- Definitional expansion of `SimpleGraph.IsMinorModel`. -/
lemma isMinorModel_def (H : SimpleGraph W) (G : SimpleGraph V) (B : W → Set V) :
    IsMinorModel H G B =
      ((∀ u, (B u).Nonempty) ∧ (∀ u, (G.induce (B u)).Connected) ∧
        Pairwise (fun u v ↦ Disjoint (B u) (B v)) ∧
        ∀ ⦃u v : W⦄, H.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y) := rfl

/-- Unfolding characterization of `SimpleGraph.IsMinorModel`. -/
@[grind =]
lemma isMinorModel_iff (H : SimpleGraph W) (G : SimpleGraph V) (B : W → Set V) :
    IsMinorModel H G B ↔
      (∀ u, (B u).Nonempty) ∧ (∀ u, (G.induce (B u)).Connected) ∧
        Pairwise (fun u v ↦ Disjoint (B u) (B v)) ∧
        ∀ ⦃u v : W⦄, H.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y := Iff.rfl

/-- Every branch set in a minor model is nonempty. -/
theorem IsMinorModel.nonempty {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V}
    (h : IsMinorModel H G B) (u : W) : (B u).Nonempty :=
  h.1 u

/-- Every branch set in a minor model induces a connected subgraph of the host graph. -/
theorem IsMinorModel.connected {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V}
    (h : IsMinorModel H G B) (u : W) : (G.induce (B u)).Connected :=
  h.2.1 u

/-- Distinct vertices have disjoint branch sets in any minor model. -/
theorem IsMinorModel.disjoint {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V}
    (h : IsMinorModel H G B) {u v : W} (hne : u ≠ v) : Disjoint (B u) (B v) :=
  h.2.2.1 hne

/-- Every edge of the pattern graph is witnessed by an edge between the corresponding branch sets
in the host graph. -/
theorem IsMinorModel.exists_adj {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V}
    (h : IsMinorModel H G B) {u v : W} (hadj : H.Adj u v) :
    ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y :=
  h.2.2.2 hadj

/-- A simple graph $H$ on $W$ is a *minor* of a simple graph $G$ on $V$ if there exists a connected
branch-set minor model $B \colon W \to \mathcal{P}(V)$ of $H$ in $G$. -/
def IsMinor (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ B : W → Set V, IsMinorModel H G B

/-- Definitional expansion of `SimpleGraph.IsMinor`. -/
lemma isMinor_def (H : SimpleGraph W) (G : SimpleGraph V) :
    IsMinor H G = ∃ B : W → Set V, IsMinorModel H G B := rfl

/-- Unfolding characterization of `SimpleGraph.IsMinor`. -/
@[simp, grind =]
lemma isMinor_iff (H : SimpleGraph W) (G : SimpleGraph V) :
    IsMinor H G ↔ ∃ B : W → Set V, IsMinorModel H G B := Iff.rfl

/-- An injective map preserving adjacency exhibits the domain graph as a minor of the codomain
graph via singleton branch sets. -/
theorem IsMinor.of_injective_of_adj {H : SimpleGraph W} {G : SimpleGraph V} {f : W → V}
    (hf : Function.Injective f) (hadj : ∀ ⦃u v : W⦄, H.Adj u v → G.Adj (f u) (f v)) :
    IsMinor H G := by
  refine ⟨fun u ↦ {f u}, fun u ↦ Set.singleton_nonempty (f u), fun u ↦ ?_, ?_, ?_⟩
  · rw [connected_iff]
    exact ⟨Preconnected.of_subsingleton, ⟨⟨f u, Set.mem_singleton (f u)⟩⟩⟩
  · intro u v hne
    exact Set.disjoint_singleton.mpr (hf.ne hne)
  · intro u v huv
    exact ⟨f u, Set.mem_singleton (f u), f v, Set.mem_singleton (f v), hadj huv⟩

/-- Reflexivity of the graph minor relation: every simple graph is a minor of itself. -/
@[refl]
theorem IsMinor.refl (G : SimpleGraph V) : IsMinor G G :=
  IsMinor.of_injective_of_adj Function.injective_id fun _ _ h ↦ h

private lemma reachable_biUnion_of_walk {H : SimpleGraph W} {G : SimpleGraph V}
    {A : Set W} {B : W → Set V} (hB : IsMinorModel H G B)
    {a₁ a₂ : A} (p : (H.induce A).Walk a₁ a₂)
    {x y : V} (hx : x ∈ B a₁.val) (hy : y ∈ B a₂.val) :
    (G.induce (⋃ w ∈ A, B w)).Reachable
      ⟨x, Set.mem_biUnion a₁.property hx⟩ ⟨y, Set.mem_biUnion a₂.property hy⟩ := by
  induction p generalizing x with
  | @nil u =>
    exact ((hB.connected u.val).preconnected ⟨x, hx⟩ ⟨y, hy⟩).map
      (G.induceHomOfLE (Set.subset_biUnion_of_mem u.property)).toHom
  | @cons u v z hadj q ih =>
    obtain ⟨x', hx', y', hy', hadjG⟩ := hB.exists_adj hadj
    have h₁ : (G.induce (⋃ w ∈ A, B w)).Reachable
        ⟨x, Set.mem_biUnion u.property hx⟩ ⟨x', Set.mem_biUnion u.property hx'⟩ :=
      ((hB.connected u.val).preconnected ⟨x, hx⟩ ⟨x', hx'⟩).map
        (G.induceHomOfLE (Set.subset_biUnion_of_mem u.property)).toHom
    have h₂ : (G.induce (⋃ w ∈ A, B w)).Adj
        ⟨x', Set.mem_biUnion u.property hx'⟩ ⟨y', Set.mem_biUnion v.property hy'⟩ := hadjG
    exact (h₁.trans h₂.reachable).trans (ih hy' hy)

/-- The union of branch sets `⋃ w ∈ A, B w` over any connected induced subgraph `H[A]` induces a
connected subgraph of `G`. -/
theorem IsMinorModel.connected_biUnion {H : SimpleGraph W} {G : SimpleGraph V}
    {B : W → Set V} (hB : IsMinorModel H G B) {A : Set W} (hA : (H.induce A).Connected) :
    (G.induce (⋃ w ∈ A, B w)).Connected := by
  rw [connected_iff]
  obtain ⟨⟨w₀, hw₀⟩⟩ := hA.nonempty
  obtain ⟨x₀, hx₀⟩ := hB.nonempty w₀
  refine ⟨fun ⟨x, hxC⟩ ⟨y, hyC⟩ ↦ ?_, ⟨⟨x₀, Set.mem_biUnion hw₀ hx₀⟩⟩⟩
  rcases Set.mem_iUnion₂.mp hxC with ⟨w₁, hw₁, hx⟩
  rcases Set.mem_iUnion₂.mp hyC with ⟨w₂, hw₂, hy⟩
  obtain ⟨p⟩ := hA.preconnected ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
  exact reachable_biUnion_of_walk hB p hx hy

/-- Composition of minor models: if `A` models `F` in `H` and `B` models `H` in `G`, then
`u ↦ ⋃ w ∈ A u, B w` models `F` in `G`. -/
theorem IsMinorModel.comp {F : SimpleGraph U} {H : SimpleGraph W} {G : SimpleGraph V}
    {A : U → Set W} {B : W → Set V} (hA : IsMinorModel F H A) (hB : IsMinorModel H G B) :
    IsMinorModel F G (fun u ↦ ⋃ w ∈ A u, B w) := by
  refine ⟨fun u ↦ ?_, fun u ↦ hB.connected_biUnion (hA.connected u), fun u₁ u₂ hne ↦ ?_,
    fun {_ _} hadjF ↦ ?_⟩
  · obtain ⟨w, hw⟩ := hA.nonempty u
    obtain ⟨x, hx⟩ := hB.nonempty w
    exact ⟨x, Set.mem_biUnion hw hx⟩
  · dsimp only
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rcases Set.mem_iUnion₂.mp hx₁ with ⟨w₁, hw₁, hxw₁⟩
    rcases Set.mem_iUnion₂.mp hx₂ with ⟨w₂, hw₂, hxw₂⟩
    by_cases hw : w₁ = w₂
    · subst hw
      exact Set.disjoint_left.mp (hA.disjoint hne) hw₁ hw₂
    · exact Set.disjoint_left.mp (hB.disjoint hw) hxw₁ hxw₂
  · obtain ⟨w₁, hw₁, w₂, hw₂, hadjH⟩ := hA.exists_adj hadjF
    obtain ⟨x, hx, y, hy, hadjG⟩ := hB.exists_adj hadjH
    exact ⟨x, Set.mem_biUnion hw₁ hx, y, Set.mem_biUnion hw₂ hy, hadjG⟩

/-- Transitivity of the graph minor relation: if $F$ is a minor of $H$ and $H$ is a minor of $G$,
then $F$ is a minor of $G$, witnessed by taking connected unions of branch sets. -/
@[trans]
theorem IsMinor.trans {F : SimpleGraph U} {H : SimpleGraph W} {G : SimpleGraph V}
    (hFH : IsMinor F H) (hHG : IsMinor H G) : IsMinor F G :=
  let ⟨_, hA⟩ := hFH; let ⟨_, hB⟩ := hHG; ⟨_, hA.comp hB⟩

/-- Graph isomorphism invariance of `SimpleGraph.IsMinor` in the left argument. -/
private lemma Iso.isMinor {H : SimpleGraph W} {G : SimpleGraph V} (e : H ≃g G) : IsMinor H G :=
  IsMinor.of_injective_of_adj e.injective fun _ _ hadj ↦ e.map_rel_iff.mpr hadj

/-- Graph isomorphism invariance of `SimpleGraph.IsMinor` in the left argument. -/
theorem Iso.isMinor_congr_left {H₁ : SimpleGraph U} {H₂ : SimpleGraph W} {G : SimpleGraph V}
    (e : H₁ ≃g H₂) : IsMinor H₁ G ↔ IsMinor H₂ G :=
  ⟨e.symm.isMinor.trans, e.isMinor.trans⟩

/-- Graph isomorphism invariance of `SimpleGraph.IsMinor` in the right argument. -/
theorem Iso.isMinor_congr_right {H : SimpleGraph U} {G₁ : SimpleGraph W} {G₂ : SimpleGraph V}
    (e : G₁ ≃g G₂) : IsMinor H G₁ ↔ IsMinor H G₂ :=
  ⟨fun h ↦ h.trans e.isMinor, fun h ↦ h.trans e.symm.isMinor⟩

/-- If $H$ is a minor of $G$ between finite graphs, then $|W| \le |V|$. -/
theorem IsMinor.card_le [Fintype W] [Fintype V] {H : SimpleGraph W} {G : SimpleGraph V}
    (h : IsMinor H G) : Fintype.card W ≤ Fintype.card V := by
  rcases h with ⟨B, hB⟩
  let f : W → V := fun u ↦ (hB.nonempty u).some
  have hf : Function.Injective f := by
    intro u v huv
    by_contra hne
    have hmem : f u ∈ B v := by
      rw [huv]
      exact (hB.nonempty v).some_mem
    exact Set.disjoint_left.mp (hB.disjoint hne) (hB.nonempty u).some_mem hmem
  exact Fintype.card_le_of_injective f hf

end MinorModel

section CliqueMinors

variable {W V : Type*}

/-- A simple graph $G$ *has a $K_k$-minor* (`SimpleGraph.HasCliqueMinor G k`) if the complete
graph `SimpleGraph.completeGraph (Fin k)` is a minor of $G$. -/
def HasCliqueMinor (G : SimpleGraph V) (k : ℕ) : Prop :=
  IsMinor (completeGraph (Fin k)) G

/-- Definitional expansion of `SimpleGraph.HasCliqueMinor`. -/
lemma hasCliqueMinor_def (G : SimpleGraph V) (k : ℕ) :
    G.HasCliqueMinor k = IsMinor (completeGraph (Fin k)) G := rfl

/-- Unfolding characterization of `SimpleGraph.HasCliqueMinor`. -/
@[simp, grind =]
lemma hasCliqueMinor_iff (G : SimpleGraph V) (k : ℕ) :
    G.HasCliqueMinor k ↔ IsMinor (completeGraph (Fin k)) G := Iff.rfl

/-- If a finite graph $G$ has a $K_k$-minor, then $k \le |V|$. -/
theorem HasCliqueMinor.le_card [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : G.HasCliqueMinor k) : k ≤ Fintype.card V := by
  simpa using h.card_le

/-- A simple graph $G$ *has an infinite clique minor* if the countably infinite complete graph
`(⊤ : SimpleGraph ℕ)` is a minor of $G$. -/
def HasInfiniteCliqueMinor (G : SimpleGraph V) : Prop :=
  IsMinor (⊤ : SimpleGraph ℕ) G

/-- Definitional expansion of `SimpleGraph.HasInfiniteCliqueMinor`. -/
lemma hasInfiniteCliqueMinor_def (G : SimpleGraph V) :
    G.HasInfiniteCliqueMinor = IsMinor (⊤ : SimpleGraph ℕ) G := rfl

/-- Unfolding characterization of `SimpleGraph.HasInfiniteCliqueMinor`. -/
@[simp, grind =]
lemma hasInfiniteCliqueMinor_iff (G : SimpleGraph V) :
    G.HasInfiniteCliqueMinor ↔ IsMinor (⊤ : SimpleGraph ℕ) G := Iff.rfl

/-- A simple graph $G$ is *$K_\infty$-minor-free* if it does not contain `(⊤ : SimpleGraph ℕ)` as a
minor. -/
def IsKInfMinorFree (G : SimpleGraph V) : Prop :=
  ¬ G.HasInfiniteCliqueMinor

/-- Definitional expansion of `SimpleGraph.IsKInfMinorFree`. -/
lemma isKInfMinorFree_def (G : SimpleGraph V) :
    G.IsKInfMinorFree = ¬ G.HasInfiniteCliqueMinor := rfl

/-- Unfolding characterization of `SimpleGraph.IsKInfMinorFree`. -/
@[simp, grind =]
lemma isKInfMinorFree_iff (G : SimpleGraph V) :
    G.IsKInfMinorFree ↔ ¬ IsMinor (⊤ : SimpleGraph ℕ) G := Iff.rfl

/-- Minor monotonicity of `SimpleGraph.HasInfiniteCliqueMinor`: if $H$ has an infinite clique minor
and $H$ is a minor of $G$, then $G$ has an infinite clique minor. -/
theorem HasInfiniteCliqueMinor.of_isMinor {H : SimpleGraph W} {G : SimpleGraph V}
    (h : H.HasInfiniteCliqueMinor) (hHG : IsMinor H G) : G.HasInfiniteCliqueMinor :=
  h.trans hHG

/-- Minor heredity of `SimpleGraph.IsKInfMinorFree`: every minor of a $K_\infty$-minor-free graph
is $K_\infty$-minor-free. -/
theorem IsKInfMinorFree.of_isMinor {H : SimpleGraph W} {G : SimpleGraph V}
    (hG : G.IsKInfMinorFree) (hHG : IsMinor H G) : H.IsKInfMinorFree :=
  fun hH ↦ hG (hH.of_isMinor hHG)

/-- Graph isomorphism invariance of `SimpleGraph.HasInfiniteCliqueMinor`. -/
theorem Iso.hasInfiniteCliqueMinor_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) : G₁.HasInfiniteCliqueMinor ↔ G₂.HasInfiniteCliqueMinor :=
  e.isMinor_congr_right

/-- Graph isomorphism invariance of `SimpleGraph.IsKInfMinorFree`. -/
theorem Iso.isKInfMinorFree_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) : G₁.IsKInfMinorFree ↔ G₂.IsKInfMinorFree :=
  not_congr e.hasInfiniteCliqueMinor_iff

/-- Every simple graph on a finite vertex type embeds as a minor into the countably infinite
complete graph `(⊤ : SimpleGraph ℕ)`. -/
theorem isMinor_top_nat_of_finite [Finite W] (H : SimpleGraph W) :
    IsMinor H (⊤ : SimpleGraph ℕ) := by
  cases nonempty_fintype W
  let f : W ↪ ℕ := (Fintype.equivFin W).toEmbedding.trans Fin.valEmbedding
  exact IsMinor.of_injective_of_adj f.injective fun _ _ hadj ↦ f.injective.ne hadj.ne

/-- Every graph that excludes at least one finite simple graph as a minor is
$K_\infty$-minor-free. -/
theorem isKInfMinorFree_of_not_isMinor_of_finite [Finite W] {H : SimpleGraph W}
    {G : SimpleGraph V} (h : ¬ IsMinor H G) : G.IsKInfMinorFree :=
  fun hK ↦ h ((isMinor_top_nat_of_finite H).trans hK)

/-- Every graph that avoids some finite clique $K_k$ as a minor is $K_\infty$-minor-free. -/
theorem isKInfMinorFree_of_not_hasCliqueMinor {G : SimpleGraph V} {k : ℕ}
    (h : ¬ G.HasCliqueMinor k) : G.IsKInfMinorFree :=
  isKInfMinorFree_of_not_isMinor_of_finite h

/-- Every simple graph on a finite vertex type is $K_\infty$-minor-free. -/
theorem isKInfMinorFree_of_finite [Finite V] (G : SimpleGraph V) : G.IsKInfMinorFree := by
  cases nonempty_fintype V
  refine isKInfMinorFree_of_not_hasCliqueMinor (k := Fintype.card V + 1) fun hk ↦ ?_
  have hle := hk.le_card
  omega

/-- Positive witness: the countably infinite complete graph `(⊤ : SimpleGraph ℕ)` contains
$K_\infty$ as a minor. -/
theorem hasInfiniteCliqueMinor_top_nat : (⊤ : SimpleGraph ℕ).HasInfiniteCliqueMinor :=
  IsMinor.refl _

/-- Negative witness: the countably infinite complete graph `(⊤ : SimpleGraph ℕ)` is not
$K_\infty$-minor-free. -/
theorem not_isKInfMinorFree_top_nat : ¬ (⊤ : SimpleGraph ℕ).IsKInfMinorFree :=
  fun h ↦ h hasInfiniteCliqueMinor_top_nat

end CliqueMinors

section WagnerPlanar

variable {W V : Type*}

/-- A simple graph $G$ is *planar* in the sense of Wagner (`SimpleGraph.IsWagnerPlanar`) if neither
the complete graph $K_5$ (`SimpleGraph.completeGraph (Fin 5)`) nor the complete bipartite graph
$K_{3,3}$ (`SimpleGraph.completeBipartiteGraph (Fin 3) (Fin 3)`) is a minor of $G$. -/
def IsWagnerPlanar (G : SimpleGraph V) : Prop :=
  ¬ IsMinor (completeGraph (Fin 5)) G ∧ ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G

/-- Definitional expansion of `SimpleGraph.IsWagnerPlanar`. -/
lemma isWagnerPlanar_def (G : SimpleGraph V) :
    G.IsWagnerPlanar =
      (¬ IsMinor (completeGraph (Fin 5)) G ∧
        ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G) := rfl

/-- Unfolding characterization of `SimpleGraph.IsWagnerPlanar`. -/
@[simp, grind =]
lemma isWagnerPlanar_iff (G : SimpleGraph V) :
    G.IsWagnerPlanar ↔
      ¬ IsMinor (completeGraph (Fin 5)) G ∧
        ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G := Iff.rfl

/-- Every Wagner-planar graph excludes $K_5$ as a minor. -/
theorem IsWagnerPlanar.not_isMinor_completeGraph_fin5 {G : SimpleGraph V}
    (h : G.IsWagnerPlanar) : ¬ IsMinor (completeGraph (Fin 5)) G :=
  h.1

/-- Every Wagner-planar graph excludes $K_{3,3}$ as a minor. -/
theorem IsWagnerPlanar.not_isMinor_completeBipartiteGraph_fin3 {G : SimpleGraph V}
    (h : G.IsWagnerPlanar) : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G :=
  h.2

/-- Minor heredity of Wagner planarity: every minor of a Wagner-planar graph is Wagner-planar. -/
theorem IsWagnerPlanar.of_isMinor {H : SimpleGraph W} {G : SimpleGraph V}
    (hG : G.IsWagnerPlanar) (hHG : IsMinor H G) : H.IsWagnerPlanar :=
  ⟨fun h5 ↦ hG.1 (h5.trans hHG), fun h33 ↦ hG.2 (h33.trans hHG)⟩

/-- Graph isomorphism invariance of `SimpleGraph.IsWagnerPlanar`. -/
theorem Iso.isWagnerPlanar_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) : G₁.IsWagnerPlanar ↔ G₂.IsWagnerPlanar :=
  ⟨fun h ↦ h.of_isMinor e.symm.isMinor, fun h ↦ h.of_isMinor e.isMinor⟩

/-- Every Wagner-planar graph excludes $K_5$ and is therefore $K_\infty$-minor-free. -/
theorem IsWagnerPlanar.isKInfMinorFree {G : SimpleGraph V} (h : G.IsWagnerPlanar) :
    G.IsKInfMinorFree :=
  isKInfMinorFree_of_not_isMinor_of_finite h.not_isMinor_completeGraph_fin5

/-- Every simple graph on a finite vertex type of cardinality at most $4$ is Wagner-planar. -/
theorem isWagnerPlanar_of_card_le_four [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V ≤ 4) : G.IsWagnerPlanar := by
  refine ⟨fun h5 ↦ ?_, fun h33 ↦ ?_⟩
  · have hle := h5.card_le
    simp only [Fintype.card_fin] at hle
    omega
  · have hle := h33.card_le
    simp only [Fintype.card_sum, Fintype.card_fin] at hle
    omega

/-- Negative witness on a nontrivial finite vertex type: the complete graph $K_5$ on `Fin 5` is not
Wagner-planar. -/
theorem not_isWagnerPlanar_completeGraph_fin5 :
    ¬ (completeGraph (Fin 5)).IsWagnerPlanar :=
  fun h ↦ h.not_isMinor_completeGraph_fin5 (IsMinor.refl _)

end WagnerPlanar

section HasseInt

/-- Two integers $m, n \in \mathbb{Z}$ are adjacent in the Hasse path graph `SimpleGraph.hasse ℤ`
if and only if $m + 1 = n$ or $n + 1 = m$. -/
theorem adj_hasse_int_iff {m n : ℤ} :
    (hasse ℤ).Adj m n ↔ m + 1 = n ∨ n + 1 = m := by
  simp only [hasse_adj, covBy_iff_lt_and_eq_or_eq]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h⟩)
    · left
      have hm := h (m + 1) (by omega) (by omega)
      omega
    · right
      have hn := h (n + 1) (by omega) (by omega)
      omega
  · rintro (rfl | rfl)
    · exact Or.inl ⟨by omega, fun _ _ _ ↦ by omega⟩
    · exact Or.inr ⟨by omega, fun _ _ _ ↦ by omega⟩

/-- A discrete intermediate value theorem for unoriented walks in a linear Hasse graph:
every vertex between `min x y` and `max x y` lies in the support of any walk from `x` to `y`. -/
theorem Walk.mem_support_hasse_of_min_le_of_le_max {α : Type*} [LinearOrder α]
    {x y z : α} (p : (hasse α).Walk x y) (hmin : min x y ≤ z) (hmax : z ≤ max x y) :
    z ∈ p.support := by
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy] at hmin; rw [max_eq_right hxy] at hmax
    exact Walk.mem_support_hasse_of_ge_of_le p hmin hmax
  · rw [min_eq_right hyx] at hmin; rw [max_eq_left hyx] at hmax
    have hrev := Walk.mem_support_hasse_of_ge_of_le p.reverse hmin hmax
    rwa [Walk.support_reverse, List.mem_reverse] at hrev

/-- The doubly infinite integer Hasse path graph `SimpleGraph.hasse ℤ` does not contain $K_3$
(`SimpleGraph.completeGraph (Fin 3)`) as a minor. -/
theorem not_isMinor_completeGraph_fin3_hasse_int :
    ¬ IsMinor (completeGraph (Fin 3)) (hasse ℤ) := by
  rintro ⟨B, hB⟩
  have hconv : ∀ (i : Fin 3) {x y : ℤ}, x ∈ B i → y ∈ B i →
      ∀ z : ℤ, min x y ≤ z → z ≤ max x y → z ∈ B i := by
    intro i x y hx hy z hmin hmax
    obtain ⟨p⟩ := (hB.connected i).preconnected ⟨x, hx⟩ ⟨y, hy⟩
    have hmem := (p.map (Embedding.induce (B i)).toHom).mem_support_hasse_of_min_le_of_le_max
      hmin hmax
    rw [Walk.support_map] at hmem
    rcases List.mem_map.mp hmem with ⟨⟨w, hw⟩, _, rfl⟩
    exact hw
  have hlt_or_gt : ∀ {i j : Fin 3}, i ≠ j →
      (∀ x ∈ B i, ∀ y ∈ B j, x < y) ∨ (∀ x ∈ B i, ∀ y ∈ B j, y < x) := by
    intro i j hij
    by_contra! hboth
    rcases hboth with ⟨⟨a₁, ha₁, b₁, hb₁, hba₁⟩, ⟨a₂, ha₂, b₂, hb₂, hab₂⟩⟩
    have hdisj := Set.disjoint_left.mp (hB.disjoint hij)
    have hlt₁ : b₁ < a₁ := lt_of_le_of_ne hba₁ fun h ↦ hdisj ha₁ (h.symm ▸ hb₁)
    have hlt₂ : a₂ < b₂ := lt_of_le_of_ne hab₂ fun h ↦ hdisj ha₂ (h ▸ hb₂)
    by_cases hcmp : a₁ ≤ b₂
    · exact hdisj ha₁ (hconv j hb₁ hb₂ a₁ (by omega) (by omega))
    · exact hdisj (hconv i ha₂ ha₁ b₂ (by omega) (by omega)) hb₂
  have hno_mid : ∀ {i j k : Fin 3}, i ≠ k →
      (∀ x ∈ B i, ∀ y ∈ B j, x < y) → (∀ y ∈ B j, ∀ z ∈ B k, y < z) → False := by
    intro i j k hik h₁ h₂
    obtain ⟨u, hu, v, hv, hadj⟩ := hB.exists_adj hik
    obtain ⟨m, hm⟩ := hB.nonempty j
    have hum := h₁ u hu m hm
    have hmv := h₂ m hm v hv
    rcases adj_hasse_int_iff.mp hadj with h | h <;> omega
  have hgt_flip : ∀ {i j : Fin 3},
      (∀ x ∈ B i, ∀ y ∈ B j, y < x) → (∀ y ∈ B j, ∀ x ∈ B i, y < x) :=
    fun h y hy x hx ↦ h x hx y hy
  obtain ⟨a₀, ha₀⟩ := hB.nonempty 0
  obtain ⟨a₁, ha₁⟩ := hB.nonempty 1
  obtain ⟨a₂, ha₂⟩ := hB.nonempty 2
  rcases hlt_or_gt (by decide : (0 : Fin 3) ≠ 1) with h01 | h10 <;>
  rcases hlt_or_gt (by decide : (1 : Fin 3) ≠ 2) with h12 | h21 <;>
  rcases hlt_or_gt (by decide : (0 : Fin 3) ≠ 2) with h02 | h20
  · exact hno_mid (by decide) h01 h12
  · have h₁ := h01 a₀ ha₀ a₁ ha₁
    have h₂ := h12 a₁ ha₁ a₂ ha₂
    have h₃ := h20 a₀ ha₀ a₂ ha₂
    omega
  · exact hno_mid (by decide) h02 (hgt_flip h21)
  · exact hno_mid (by decide) (hgt_flip h20) h01
  · exact hno_mid (by decide) (hgt_flip h10) h02
  · exact hno_mid (by decide) h12 (hgt_flip h20)
  · have h₁ := h10 a₀ ha₀ a₁ ha₁
    have h₂ := h21 a₁ ha₁ a₂ ha₂
    have h₃ := h02 a₀ ha₀ a₂ ha₂
    omega
  · exact hno_mid (by decide) (hgt_flip h21) (hgt_flip h10)

/-- Positive infinite witness: the doubly infinite integer Hasse path graph `SimpleGraph.hasse ℤ`
is Wagner-planar. -/
theorem isWagnerPlanar_hasse_int : (hasse ℤ).IsWagnerPlanar := by
  have h35 : IsMinor (completeGraph (Fin 3)) (completeGraph (Fin 5)) :=
    IsMinor.of_injective_of_adj (f := Fin.castLE (by decide))
      (Fin.castLE_injective _) fun _ _ hne ↦ (Fin.castLE_injective _).ne hne
  have h33 : IsMinor (completeGraph (Fin 3)) (completeBipartiteGraph (Fin 3) (Fin 3)) := by
    let B : Fin 3 → Set (Fin 3 ⊕ Fin 3) := fun i ↦
      match i with
      | 0 => {Sum.inl 0}
      | 1 => {Sum.inr 0}
      | 2 => {Sum.inl 1, Sum.inr 1}
    refine ⟨B, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [B]
    · intro i
      fin_cases i
      · rw [connected_iff]
        exact ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by simp_all [B], ⟨⟨Sum.inl 0, by simp [B]⟩⟩⟩
      · rw [connected_iff]
        exact ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by simp_all [B], ⟨⟨Sum.inr 0, by simp [B]⟩⟩⟩
      · rw [connected_iff]
        refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, ⟨⟨Sum.inl 1, by simp [B]⟩⟩⟩
        have hadj : ((completeBipartiteGraph (Fin 3) (Fin 3)).induce (B 2)).Adj
            ⟨Sum.inl 1, by simp [B]⟩ ⟨Sum.inr 1, by simp [B]⟩ := by simp
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact .refl _
        · exact hadj.reachable
        · exact hadj.symm.reachable
        · exact .refl _
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [B, Set.disjoint_left]
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact ⟨Sum.inl 0, by simp [B], Sum.inr 0, by simp [B], by simp⟩
      · exact ⟨Sum.inl 0, by simp [B], Sum.inr 1, by simp [B], by simp⟩
      · exact ⟨Sum.inr 0, by simp [B], Sum.inl 0, by simp [B], by simp⟩
      · exact absurd rfl hij
      · exact ⟨Sum.inr 0, by simp [B], Sum.inl 1, by simp [B], by simp⟩
      · exact ⟨Sum.inr 1, by simp [B], Sum.inl 0, by simp [B], by simp⟩
      · exact ⟨Sum.inl 1, by simp [B], Sum.inr 0, by simp [B], by simp⟩
      · exact absurd rfl hij
  exact ⟨fun h5 ↦ not_isMinor_completeGraph_fin3_hasse_int (h35.trans h5),
    fun h33' ↦ not_isMinor_completeGraph_fin3_hasse_int (h33.trans h33')⟩

end HasseInt

end SimpleGraph


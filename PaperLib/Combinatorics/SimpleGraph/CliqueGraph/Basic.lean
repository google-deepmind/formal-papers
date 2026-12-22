module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.CriticalCliqueHomogeneity

/-!
# Clique Graphs, Domination, Dismantlability, Helly Property, and Octahedral Graphs

Foundational combinatorics for maximal cliques, iterated clique graphs $K^n(G)$,
closed-neighborhood vertex domination, twins, dismantlable graphs, parallel domination reductions
$G \xrightarrow{\#} H$, clique-Helly graphs, stars and neckties, Escalante's theorem,
Bandelt–Prisner's theorem, octahedral graphs $O_n$, and concrete separation witnesses on canonical
Mathlib `SimpleGraph` carriers under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.SimpleGraph.IsMaximalClique`: inclusion-maximal nonempty finite cliques.
- `PaperLib.SimpleGraph.MaxCliqueVertex`: vertex type of maximal nonempty cliques of `G`.
- `PaperLib.SimpleGraph.maxCliqueGraph`: the clique graph `K(G)`.
- `PaperLib.SimpleGraph.IterMaxCliqueVertex`, `PaperLib.SimpleGraph.iterMaxCliqueGraph`:
  vertex type and `n`-th iterated clique graph $K^n(G)$.
- `PaperLib.SimpleGraph.IsClosedDominatedBy`: closed-neighborhood vertex domination
  $N_G[x] \subseteq N_G[y]$ (alongside `PaperLib.SimpleGraph.AreClosedTwins` from
  `CriticalCliqueHomogeneity`).
- `PaperLib.SimpleGraph.IsDismantlable`: finite dismantlable graphs.
- `PaperLib.SimpleGraph.HasDominationSubgraph`: parallel domination reduction
  $G \xrightarrow{\#} H$.
- `PaperLib.SimpleGraph.HasHellyProperty`, `PaperLib.SimpleGraph.IsCliqueHelly`:
  Helly property for set families and clique-Helly graphs.
- `PaperLib.SimpleGraph.maxCliqueStar`, `PaperLib.SimpleGraph.IsNormalVertex`,
  `PaperLib.SimpleGraph.IsNecktie`: vertex stars, normal vertices, and neckties.
- `PaperLib.SimpleGraph.octahedralGraph`, `PaperLib.SimpleGraph.IsInducedOctahedronFree`:
  octahedral graphs $O_n$ and induced-$O_3$-freeness.

## Main results

- **Maximal cliques & iterated clique graphs**:
  `PaperLib.SimpleGraph.exists_subset_isMaximalClique`,
  `PaperLib.SimpleGraph.Connected.maxCliqueGraph`,
  `PaperLib.SimpleGraph.Connected.iterMaxCliqueGraph`,
  `PaperLib.SimpleGraph.Iso.maxCliqueGraph`, `PaperLib.SimpleGraph.Iso.iterMaxCliqueGraph`.
- **Domination, twins, dismantlability, parallel domination**:
  `PaperLib.SimpleGraph.IsClosedDominatedBy.mem_isMaximalClique`,
  `PaperLib.SimpleGraph.areClosedTwins_iff_isClosedDominatedBy`,
  `PaperLib.SimpleGraph.isDismantlable_iff`,
  `PaperLib.SimpleGraph.HasDominationSubgraph.isDismantlable_of`,
  `PaperLib.SimpleGraph.HasDominationSubgraph.maxCliqueGraph`
  (Frías-Armenta–Neumann-Lara–Pizaña 2004).
- **Helly property, stars, neckties, Escalante, Bandelt–Prisner**:
  `PaperLib.SimpleGraph.isCliqueHelly_iff_forall_finset`,
  `PaperLib.SimpleGraph.isCliqueHelly_iff_forall_not_isNecktie`,
  `PaperLib.SimpleGraph.IsCliqueHelly.maxCliqueGraph`,
  `PaperLib.SimpleGraph.IsCliqueHelly.iterMaxCliqueGraph` (Escalante 1973),
  `PaperLib.SimpleGraph.IsCliqueHelly.hasDominationSubgraph_maxCliqueGraph_sq`,
  `PaperLib.SimpleGraph.IsCliqueHelly.isDismantlable_of_card_iterMaxCliqueVertex_eq_one`
  (Bandelt–Prisner 1991).
- **Octahedral graphs & witnesses**: `PaperLib.SimpleGraph.octahedralGraph_degree`,
  `PaperLib.SimpleGraph.octahedralGraph_three_maxDegree`,
  `PaperLib.SimpleGraph.isCliqueHelly_top_fin_three`,
  `PaperLib.SimpleGraph.isDismantlable_top_fin_three`,
  `PaperLib.SimpleGraph.isCliqueHelly_cycleGraph_four`,
  `PaperLib.SimpleGraph.not_isDismantlable_cycleGraph_four`,
  `PaperLib.SimpleGraph.not_isCliqueHelly_octahedralGraph_three`.

## References

- H.-J. Bandelt and E. Prisner, "Clique graphs and Helly graphs," *J. Combin. Theory Ser. B* **51**
  (1991), no. 1, 34–45, `doi:10.1016/0095-8956(91)90004-4`.
- F. Escalante, "Über iterierte Clique-Graphen," *Abh. Math. Sem. Univ. Hamburg* **39** (1973),
  59–68, `doi:10.1007/BF02992818`.
- M. E. Frías-Armenta, V. Neumann-Lara, and M. A. Pizaña, "Dismantlings and iterated clique
  graphs," *Discrete Math.* **282** (2004), no. 1–3, 263–265, `doi:10.1016/j.disc.2003.12.011`.
- E. Prisner, "Convergence of iterated clique graphs," *Discrete Math.* **103** (1992), no. 2,
  199–207, `doi:10.1016/0012-365x(92)90270-p`.
- F. S. Roberts and J. H. Spencer, "A characterization of clique graphs," *J. Combin. Theory Ser. B*
  **10** (1971), no. 2, 102–108, `doi:10.1016/0095-8956(71)90070-0`.
* Mauricio Islas-Gómez, Rafael Villarroel-Flores, *On the homotopy type of the iterated clique
  graphs of low degree*, arXiv:2205.09237 (2022) (source licensed under CC BY 4.0).
-/

public section

open SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Maximal Cliques and Iterated Clique Graphs -/

section MaximalCliques

variable {V W : Type*}

/-- A finite vertex set `q : Finset V` is an inclusion-maximal nonempty clique of `G`. -/
def IsMaximalClique (G : SimpleGraph V) (q : Finset V) : Prop :=
  Maximal (fun s : Finset V ↦ s.Nonempty ∧ G.IsClique (s : Set V)) q

/-- Definitional expansion of `PaperLib.SimpleGraph.IsMaximalClique`. -/
lemma isMaximalClique_def (G : SimpleGraph V) (q : Finset V) :
    IsMaximalClique G q = Maximal (fun s : Finset V ↦ s.Nonempty ∧ G.IsClique (s : Set V)) q := by
  rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsMaximalClique`. -/
@[simp, grind =]
theorem IsMaximalClique.iff {G : SimpleGraph V} {q : Finset V} :
    IsMaximalClique G q ↔
      q.Nonempty ∧ G.IsClique (q : Set V) ∧
        ∀ s : Finset V, G.IsClique (s : Set V) → q ⊆ s → s = q := by
  refine ⟨fun h ↦ ⟨h.prop.1, h.prop.2, fun s hs hqs ↦
      Finset.Subset.antisymm (h.le_of_ge ⟨h.prop.1.mono hqs, hs⟩ hqs) hqs⟩,
    fun ⟨hne, hcl, hmax⟩ ↦ ⟨⟨hne, hcl⟩, fun s ⟨_, hs⟩ hqs ↦ (hmax s hs hqs).subset⟩⟩

/-- Every maximal clique is nonempty. -/
theorem IsMaximalClique.nonempty {G : SimpleGraph V} {q : Finset V}
    (hq : IsMaximalClique G q) : q.Nonempty := hq.prop.1

/-- Every maximal clique is a clique. -/
theorem IsMaximalClique.isClique {G : SimpleGraph V} {q : Finset V}
    (hq : IsMaximalClique G q) : G.IsClique (q : Set V) := hq.prop.2

/-- A maximal clique equals any clique containing it. -/
theorem IsMaximalClique.eq_of_subset {G : SimpleGraph V} {q s : Finset V}
    (hq : IsMaximalClique G q) (hs : G.IsClique (s : Set V)) (hqs : q ⊆ s) : s = q :=
  (IsMaximalClique.iff.mp hq).2.2 s hs hqs

/-- Every nonempty finite clique in a finite graph extends to a maximal clique. -/
theorem exists_subset_isMaximalClique (G : SimpleGraph V) [Finite V] {s : Finset V}
    (hne : s.Nonempty) (hs : G.IsClique (s : Set V)) :
    ∃ q : Finset V, IsMaximalClique G q ∧ s ⊆ q := by
  classical
  have hfin : Fintype V := Fintype.ofFinite V
  obtain ⟨q, hqmem, hqmax⟩ :=
    (Finset.univ.filter fun q : Finset V ↦ s ⊆ q ∧ G.IsClique (q : Set V)).exists_max_image
      Finset.card ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.rfl, hs⟩⟩
  obtain ⟨_, hsq, hqcl⟩ := Finset.mem_filter.mp hqmem
  refine ⟨q, IsMaximalClique.iff.mpr ⟨hne.mono hsq, hqcl, fun t ht hqt ↦ ?_⟩, hsq⟩
  exact (Finset.eq_of_subset_of_card_le hqt
    (hqmax t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsq.trans hqt, ht⟩))).symm

/-- Every vertex outside a maximal clique `q` fails to be adjacent to some vertex of `q`. -/
theorem IsMaximalClique.exists_not_adj_of_notMem {G : SimpleGraph V} {q : Finset V}
    (hq : IsMaximalClique G q) {v : V} (hv : v ∉ q) : ∃ w ∈ q, ¬ G.Adj v w := by
  classical
  by_contra! hall
  have hins : G.IsClique ((insert v q : Finset V) : Set V) := by
    rw [Finset.coe_insert, isClique_insert]
    exact ⟨hq.isClique, fun w hw _ ↦ hall w hw⟩
  exact hv (hq.eq_of_subset hins (Finset.subset_insert v q) ▸ Finset.mem_insert_self v q)

/-- A vertex belongs to a maximal clique `q` iff it is adjacent to every other vertex of `q`. -/
theorem IsMaximalClique.mem_iff_forall_adj {G : SimpleGraph V} {q : Finset V}
    (hq : IsMaximalClique G q) {v : V} : v ∈ q ↔ ∀ w ∈ q, v ≠ w → G.Adj v w := by
  refine ⟨fun hv w hw hne ↦ hq.isClique hv hw hne, fun hall ↦ ?_⟩
  by_contra hv
  obtain ⟨w, hw, hnadj⟩ := hq.exists_not_adj_of_notMem hv
  exact hnadj (hall w hw fun heq ↦ hv (heq ▸ hw))

/-- A maximal clique `q` is contained in `G.closedNeighborSet v` if and only if `v ∈ q`. -/
theorem IsMaximalClique.subset_closedNeighborSet_iff {G : SimpleGraph V} {q : Finset V}
    (hq : IsMaximalClique G q) {v : V} : (q : Set V) ⊆ G.closedNeighborSet v ↔ v ∈ q := by
  refine ⟨fun hsub ↦ hq.mem_iff_forall_adj.mpr fun w hw hvw ↦ ?_, fun hv w hw ↦ ?_⟩
  · rcases (G.mem_closedNeighborSet v w).mp (hsub hw) with rfl | hadj
    · exact absurd rfl hvw
    · exact hadj
  · exact (G.mem_closedNeighborSet v w).mpr (by
      by_cases hvw : w = v
      · exact Or.inl hvw
      · exact Or.inr (hq.isClique hv hw (Ne.symm hvw)))

/-- Graph isomorphisms preserve and reflect maximal cliques under `Finset.map`. -/
theorem Iso.isMaximalClique_map_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {q : Finset V} :
    IsMaximalClique H (q.map e.toEquiv.toEmbedding) ↔ IsMaximalClique G q := by
  have hcl_iff : ∀ s : Finset V,
      H.IsClique ((s.map e.toEquiv.toEmbedding : Finset W) : Set W) ↔
        G.IsClique (s : Set V) := by
    intro s
    refine ⟨fun hs a ha b hb hab ↦ ?_, fun hs a ha b hb hab ↦ ?_⟩
    · exact e.map_adj_iff.mp (hs (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨a, ha, rfl⟩))
        (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨b, hb, rfl⟩)) (e.injective.ne hab))
    · obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
      obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
      exact e.map_adj_iff.mpr (hs ha' hb' (e.injective.ne_iff.mp hab))
  simp only [IsMaximalClique.iff, Finset.map_nonempty, hcl_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h s hs hqs ↦ ?_, fun h t ht hqt ↦ ?_⟩
  · exact Finset.map_injective e.toEquiv.toEmbedding
      (h (s.map e.toEquiv.toEmbedding) ((hcl_iff s).mpr hs) (Finset.map_subset_map.mpr hqs))
  · let s : Finset V := t.map e.symm.toEquiv.toEmbedding
    have hsmap : s.map e.toEquiv.toEmbedding = t := by
      ext w
      simp only [s, Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
      exact ⟨fun ⟨_, ⟨b, hb, hab⟩, haw⟩ ↦ haw ▸ hab ▸ (e.apply_symm_apply b).symm ▸ hb,
        fun hw ↦ ⟨e.symm w, ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩⟩
    have hscl : G.IsClique (s : Set V) := by
      intro a ha b hb hab
      obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
      obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
      exact e.symm.map_adj_iff.mpr (ht ha' hb' (e.symm.injective.ne_iff.mp hab))
    have hqs : q ⊆ s := fun v hv ↦ Finset.mem_map.mpr
      ⟨e v, hqt (Finset.mem_map.mpr ⟨v, hv, rfl⟩), e.symm_apply_apply v⟩
    rw [← hsmap, h s hscl hqs]

/-- The vertex type of the clique graph of `G`, consisting of maximal nonempty cliques of `G`. -/
@[expose]
def MaxCliqueVertex (G : SimpleGraph V) : Type _ :=
  {q : Finset V // IsMaximalClique G q}

/-- Extensionality for `PaperLib.SimpleGraph.MaxCliqueVertex`. -/
@[ext]
theorem MaxCliqueVertex.ext {G : SimpleGraph V} {q₁ q₂ : MaxCliqueVertex G} (h : q₁.val = q₂.val) :
    q₁ = q₂ := Subtype.ext h

/-- The underlying finset of a `MaxCliqueVertex` is nonempty. -/
theorem MaxCliqueVertex.nonempty {G : SimpleGraph V} (q : MaxCliqueVertex G) : q.val.Nonempty :=
  q.property.nonempty

/-- The underlying finset of a `MaxCliqueVertex` is a clique in `G`. -/
theorem MaxCliqueVertex.isClique {G : SimpleGraph V} (q : MaxCliqueVertex G) :
    G.IsClique (q.val : Set V) := q.property.isClique

/-- Decidable equality on `MaxCliqueVertex G` when `V` has decidable equality. -/
instance instDecidableEqMaxCliqueVertex [DecidableEq V] (G : SimpleGraph V) :
    DecidableEq (MaxCliqueVertex G) :=
  inferInstanceAs (DecidableEq {q : Finset V // IsMaximalClique G q})

/-- Finiteness of `MaxCliqueVertex G` when `V` is finite. -/
@[expose]
instance instFiniteMaxCliqueVertex [Finite V] (G : SimpleGraph V) :
    Finite (MaxCliqueVertex G) :=
  Finite.of_injective (fun q : MaxCliqueVertex G ↦ (q.val : Set V))
    fun _ _ h ↦ MaxCliqueVertex.ext (Finset.coe_inj.mp h)

/-- `Fintype` instance on `MaxCliqueVertex G` requiring only `[Fintype V]`. -/
noncomputable instance instFintypeMaxCliqueVertex [Fintype V] (G : SimpleGraph V) :
    Fintype (MaxCliqueVertex G) := by
  classical exact inferInstanceAs (Fintype {q : Finset V // IsMaximalClique G q})

/-- The **clique graph** `K(G)` of `G`: vertices are maximal nonempty cliques of `G`, and two
distinct maximal cliques are adjacent iff they share a vertex. -/
def maxCliqueGraph (G : SimpleGraph V) : SimpleGraph (MaxCliqueVertex G) where
  Adj q₁ q₂ := q₁ ≠ q₂ ∧ ∃ v ∈ q₁.val, v ∈ q₂.val
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨v, h₁, h₂⟩ := h.2; ⟨v, h₂, h₁⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `PaperLib.SimpleGraph.maxCliqueGraph` adjacency. -/
lemma maxCliqueGraph_def (G : SimpleGraph V) :
    (maxCliqueGraph G).Adj = fun q₁ q₂ ↦ q₁ ≠ q₂ ∧ ∃ v ∈ q₁.val, v ∈ q₂.val := by rfl

/-- Adjacency characterization for `PaperLib.SimpleGraph.maxCliqueGraph`. -/
@[simp, grind =]
theorem maxCliqueGraph_adj (G : SimpleGraph V) (q₁ q₂ : MaxCliqueVertex G) :
    (maxCliqueGraph G).Adj q₁ q₂ ↔ q₁ ≠ q₂ ∧ ∃ v ∈ q₁.val, v ∈ q₂.val := Iff.rfl

/-- Intersection characterization of `PaperLib.SimpleGraph.maxCliqueGraph` adjacency when
`[DecidableEq V]`. -/
theorem maxCliqueGraph_adj_iff_inter [DecidableEq V] (G : SimpleGraph V)
    (q₁ q₂ : MaxCliqueVertex G) :
    (maxCliqueGraph G).Adj q₁ q₂ ↔ q₁ ≠ q₂ ∧ (q₁.val ∩ q₂.val).Nonempty := by
  simp [Finset.Nonempty, Finset.mem_inter]

/-- Decidability of adjacency in `maxCliqueGraph G` when `V` has decidable equality. -/
instance instDecidableRelMaxCliqueGraphAdj [DecidableEq V] (G : SimpleGraph V) :
    DecidableRel (maxCliqueGraph G).Adj :=
  fun q₁ q₂ ↦ decidable_of_iff' _ (maxCliqueGraph_adj G q₁ q₂)

private lemma maxCliqueGraph_reachable_of_walk {G : SimpleGraph V} [Finite V] {u v : V}
    (p : G.Walk u v) :
    ∀ {q₁ q₂ : MaxCliqueVertex G}, u ∈ q₁.val → v ∈ q₂.val →
        (maxCliqueGraph G).Reachable q₁ q₂ := by
  induction p with
  | nil =>
    intro q₁ q₂ hu₁ hu₂
    by_cases heq : q₁ = q₂
    · exact heq ▸ Reachable.refl q₁
    · exact Adj.reachable ⟨heq, _, hu₁, hu₂⟩
  | @cons a b _ hadj _ ih =>
    intro q₁ q₂ ha₁ hc₂
    classical
    have hcl : G.IsClique (({a, b} : Finset V) : Set V) := by
      rw [Finset.coe_insert, Finset.coe_singleton, isClique_pair]
      exact fun _ ↦ hadj
    obtain ⟨q, hqmax, hsub⟩ :=
      exists_subset_isMaximalClique G (Finset.insert_nonempty a {b}) hcl
    let qv : MaxCliqueVertex G := ⟨q, hqmax⟩
    have h1 : (maxCliqueGraph G).Reachable q₁ qv := by
      by_cases heq : q₁ = qv
      · exact heq ▸ Reachable.refl q₁
      · exact Adj.reachable ⟨heq, a, ha₁, hsub (Finset.mem_insert_self a {b})⟩
    exact h1.trans (ih (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))) hc₂)

/-- The clique graph of a finite connected graph is connected. -/
theorem Connected.maxCliqueGraph {G : SimpleGraph V} [Finite V] (hG : G.Connected) :
    (PaperLib.SimpleGraph.maxCliqueGraph G).Connected := by
  have hpre : (PaperLib.SimpleGraph.maxCliqueGraph G).Preconnected := fun q₁ q₂ ↦ by
    obtain ⟨v₁, hv₁⟩ := q₁.nonempty
    obtain ⟨v₂, hv₂⟩ := q₂.nonempty
    obtain ⟨p⟩ := hG.preconnected v₁ v₂
    exact maxCliqueGraph_reachable_of_walk p hv₁ hv₂
  have hne : Nonempty (MaxCliqueVertex G) := by
    obtain ⟨v⟩ := hG.nonempty
    obtain ⟨q, hq, _⟩ := exists_subset_isMaximalClique G (Finset.singleton_nonempty v) (by simp)
    exact ⟨⟨q, hq⟩⟩
  exact ⟨hpre⟩

/-- Recursive helper packaging the vertex type and graph of the `n`-th iterated clique graph. -/
@[expose]
def iterMaxCliquePair (G : SimpleGraph V) : ℕ → Σ W : Type _, SimpleGraph W
  | 0 => ⟨V, G⟩
  | n + 1 => let p := iterMaxCliquePair G n; ⟨MaxCliqueVertex p.2, maxCliqueGraph p.2⟩

/-- The vertex type of the `n`-th iterated clique graph $K^n(G)$ (`0 ↦ V`, `n+1 ↦
MaxCliqueVertex (iterMaxCliqueGraph G n)`). -/
@[expose]
def IterMaxCliqueVertex (G : SimpleGraph V) (n : ℕ) : Type _ := (iterMaxCliquePair G n).1

/-- The `n`-th iterated clique graph $K^n(G)$ (`K^0(G) = G`, `K^{n+1}(G) = K(K^n(G))`). -/
@[expose]
def iterMaxCliqueGraph (G : SimpleGraph V) (n : ℕ) : SimpleGraph (IterMaxCliqueVertex G n) :=
  (iterMaxCliquePair G n).2

/-- Base case `n = 0` for `PaperLib.SimpleGraph.iterMaxCliqueGraph`. -/
@[simp]
theorem iterMaxCliqueGraph_zero (G : SimpleGraph V) : iterMaxCliqueGraph G 0 = G := rfl

/-- Step case `n + 1` for `PaperLib.SimpleGraph.iterMaxCliqueGraph`. -/
@[simp]
theorem iterMaxCliqueGraph_succ (G : SimpleGraph V) (n : ℕ) :
    iterMaxCliqueGraph G (n + 1) = maxCliqueGraph (iterMaxCliqueGraph G n) := rfl

/-- Recursive `DecidableEq` instance for `IterMaxCliqueVertex G n`. -/
instance instDecidableEqIterMaxCliqueVertex [DecidableEq V] (G : SimpleGraph V) :
    ∀ n : ℕ, DecidableEq (IterMaxCliqueVertex G n)
  | 0 => inferInstanceAs (DecidableEq V)
  | n + 1 =>
    @instDecidableEqMaxCliqueVertex _ (instDecidableEqIterMaxCliqueVertex G n)
      (iterMaxCliqueGraph G n)

/-- Recursive `DecidableRel` instance for `(iterMaxCliqueGraph G n).Adj`. -/
instance instDecidableRelIterMaxCliqueGraphAdj [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ∀ n : ℕ, DecidableRel (iterMaxCliqueGraph G n).Adj
  | 0 => inferInstanceAs (DecidableRel G.Adj)
  | n + 1 =>
    @instDecidableRelMaxCliqueGraphAdj _ (instDecidableEqIterMaxCliqueVertex G n)
      (iterMaxCliqueGraph G n)

/-- Recursive `Finite` instance for `IterMaxCliqueVertex G n`. -/
@[expose]
instance instFiniteIterMaxCliqueVertex [Finite V] (G : SimpleGraph V) :
    ∀ n : ℕ, Finite (IterMaxCliqueVertex G n)
  | 0 => inferInstanceAs (Finite V)
  | n + 1 =>
    @instFiniteMaxCliqueVertex _ (instFiniteIterMaxCliqueVertex G n) (iterMaxCliqueGraph G n)

/-- Recursive `Fintype` instance for `IterMaxCliqueVertex G n`. -/
noncomputable instance instFintypeIterMaxCliqueVertex [Fintype V] (G : SimpleGraph V) :
    ∀ n : ℕ, Fintype (IterMaxCliqueVertex G n)
  | 0 => inferInstanceAs (Fintype V)
  | n + 1 =>
    @instFintypeMaxCliqueVertex _ (instFintypeIterMaxCliqueVertex G n) (iterMaxCliqueGraph G n)

/-- Every iterated clique graph of a finite connected graph is connected. -/
theorem Connected.iterMaxCliqueGraph {G : SimpleGraph V} [Finite V] (hG : G.Connected) :
    ∀ n : ℕ, (iterMaxCliqueGraph G n).Connected
  | 0 => hG
  | n + 1 => by
    rw [iterMaxCliqueGraph_succ]
    exact Connected.maxCliqueGraph (Connected.iterMaxCliqueGraph hG n)

/-- A graph isomorphism induces a bijection between maximal-clique vertex types. -/
def Iso.maxCliqueVertexEquiv {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    MaxCliqueVertex G ≃ MaxCliqueVertex H where
  toFun q := ⟨q.val.map e.toEquiv.toEmbedding, (Iso.isMaximalClique_map_iff e).mpr q.property⟩
  invFun q := ⟨q.val.map e.symm.toEquiv.toEmbedding,
      (Iso.isMaximalClique_map_iff e.symm).mpr q.property⟩
  left_inv q := MaxCliqueVertex.ext <| by
    ext v
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
    exact ⟨fun ⟨_, ⟨a, ha, haw⟩, hwv⟩ ↦ hwv ▸ haw ▸ (e.symm_apply_apply a).symm ▸ ha,
      fun hv ↦ ⟨e v, ⟨v, hv, rfl⟩, e.symm_apply_apply v⟩⟩
  right_inv q := MaxCliqueVertex.ext <| by
    ext w
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
    exact ⟨fun ⟨_, ⟨b, hb, hbv⟩, hvw⟩ ↦ hvw ▸ hbv ▸ (e.apply_symm_apply b).symm ▸ hb,
      fun hw ↦ ⟨e.symm w, ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩⟩

@[simp, grind =]
theorem Iso.maxCliqueVertexEquiv_apply_val {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (q : MaxCliqueVertex G) :
    (Iso.maxCliqueVertexEquiv e q).val = q.val.map e.toEquiv.toEmbedding := by rfl

@[simp, grind =]
theorem Iso.maxCliqueVertexEquiv_symm_apply_val {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (q : MaxCliqueVertex H) :
    ((Iso.maxCliqueVertexEquiv e).symm q).val = q.val.map e.symm.toEquiv.toEmbedding := by rfl

/-- A graph isomorphism induces an isomorphism between clique graphs. -/
def Iso.maxCliqueGraph {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    maxCliqueGraph G ≃g maxCliqueGraph H where
  toEquiv := Iso.maxCliqueVertexEquiv e
  map_rel_iff' {q₁ q₂} := by
    simp only [maxCliqueGraph_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq]
    refine and_congr_right fun _ ↦ ⟨fun ⟨w, hw₁, hw₂⟩ ↦ ?_, fun ⟨v, hv₁, hv₂⟩ ↦ ?_⟩
    · obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_map.mp hw₁
      obtain ⟨v₂, hv₂, hv₂eq⟩ := Finset.mem_map.mp hw₂
      exact ⟨v₁, hv₁, e.injective hv₂eq ▸ hv₂⟩
    · exact ⟨e v, Finset.mem_map.mpr ⟨v, hv₁, rfl⟩, Finset.mem_map.mpr ⟨v, hv₂, rfl⟩⟩

@[simp, grind =]
theorem Iso.maxCliqueGraph_apply_val {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (q : MaxCliqueVertex G) :
    (Iso.maxCliqueGraph e q).val = q.val.map e.toEquiv.toEmbedding := by rfl

/-- A graph isomorphism induces isomorphisms on all iterated clique graphs. -/
def Iso.iterMaxCliqueGraph {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    ∀ n : ℕ, iterMaxCliqueGraph G n ≃g iterMaxCliqueGraph H n
  | 0 => e
  | n + 1 => Iso.maxCliqueGraph (Iso.iterMaxCliqueGraph e n)

/-- Reindexing isomorphism `K^{a + b}(G) ≃g K^b(K^a(G))` for iterated clique graphs. -/
def iterMaxCliqueGraphAddIso (G : SimpleGraph V) (a : ℕ) :
    ∀ b : ℕ, iterMaxCliqueGraph G (a + b) ≃g iterMaxCliqueGraph (iterMaxCliqueGraph G a) b
  | 0 => _root_.SimpleGraph.Iso.refl
  | b + 1 => Iso.maxCliqueGraph (iterMaxCliqueGraphAddIso G a b)

end MaximalCliques

/-! ### 2. Domination, Twins, Dismantlability, and Parallel Domination -/

section DominationAndDismantlability

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Vertex `x` is **dominated** by `y` in `G` if $N_G[x] \subseteq N_G[y]$. -/
def IsClosedDominatedBy (G : SimpleGraph V) (x y : V) : Prop :=
  G.closedNeighborSet x ⊆ G.closedNeighborSet y

/-- Definitional expansion of `PaperLib.SimpleGraph.IsClosedDominatedBy`. -/
lemma isClosedDominatedBy_def (G : SimpleGraph V) (x y : V) :
    IsClosedDominatedBy G x y = (G.closedNeighborSet x ⊆ G.closedNeighborSet y) := by rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsClosedDominatedBy`. -/
@[simp, grind =]
theorem isClosedDominatedBy_iff {x y : V} :
    IsClosedDominatedBy G x y ↔ G.closedNeighborSet x ⊆ G.closedNeighborSet y := Iff.rfl

/-- Domination is reflexive. -/
theorem IsClosedDominatedBy.refl (G : SimpleGraph V) (x : V) :
    IsClosedDominatedBy G x x := Set.Subset.rfl

/-- Domination is transitive. -/
theorem IsClosedDominatedBy.trans {x y z : V} (hxy : IsClosedDominatedBy G x y)
    (hyz : IsClosedDominatedBy G y z) : IsClosedDominatedBy G x z := Set.Subset.trans hxy hyz

/-- Distinct vertices with `x` dominated by `y` must be adjacent. -/
theorem IsClosedDominatedBy.adj_of_ne {x y : V} (hxy : IsClosedDominatedBy G x y) (hne : x ≠ y) :
    G.Adj x y := by
  rcases (G.mem_closedNeighborSet y x).mp (hxy (G.self_mem_closedNeighborSet x)) with h | hadj
  · exact absurd h hne
  · exact hadj.symm

/-- If `x` is dominated by `y` and `x` lies in a maximal clique `q`, then `y ∈ q`. -/
theorem IsClosedDominatedBy.mem_isMaximalClique {q : Finset V} (hq : IsMaximalClique G q)
    {x y : V} (hxy : IsClosedDominatedBy G x y) (hx : x ∈ q) : y ∈ q := by
  refine hq.mem_iff_forall_adj.mpr fun w hw hyw ↦ ?_
  by_cases hwx : w = x
  · subst hwx; exact (hxy.adj_of_ne hyw.symm).symm
  · have hwy : w ∈ G.closedNeighborSet y :=
      hxy ((G.mem_closedNeighborSet x w).mpr (Or.inr (hq.isClique hx hw (Ne.symm hwx))))
    rcases (G.mem_closedNeighborSet y w).mp hwy with rfl | hadj
    · exact absurd rfl hyw
    · exact hadj

/-- Graph isomorphisms preserve and reflect vertex domination. -/
theorem Iso.isClosedDominatedBy_iff (e : G ≃g H) {x y : V} :
    IsClosedDominatedBy H (e x) (e y) ↔ IsClosedDominatedBy G x y := by
  rw [PaperLib.SimpleGraph.isClosedDominatedBy_iff, PaperLib.SimpleGraph.isClosedDominatedBy_iff,
    ← e.image_closedNeighborSet, ← e.image_closedNeighborSet]
  exact ⟨fun hsub w hw ↦ e.injective.mem_set_image.mp (hsub ⟨w, hw, rfl⟩), Set.image_mono⟩

/-- Two vertices are closed twins iff each dominates the other. -/
@[simp, grind =]
theorem areClosedTwins_iff_isClosedDominatedBy {x y : V} :
    AreClosedTwins G x y ↔ IsClosedDominatedBy G x y ∧ IsClosedDominatedBy G y x := by
  rw [areClosedTwins_iff, isClosedDominatedBy_iff, isClosedDominatedBy_iff,
    closedNeighborSet_def, closedNeighborSet_def]
  exact Set.Subset.antisymm_iff

end DominationAndDismantlability

section Dismantlable

private lemma card_compl_singleton {V : Type*} [Fintype V] [DecidableEq V] (x : V) :
    Fintype.card ({x}ᶜ : Set V) = Fintype.card V - 1 := by
  have heq : ({x}ᶜ : Set V) ≃ {y : V // ¬ (y = x)} :=
    Equiv.subtypeEquivRight fun _ ↦ Set.mem_compl_singleton_iff
  have h1 : Fintype.card {y : V // y = x} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨x, rfl⟩, fun ⟨_, hy⟩ ↦ Subtype.ext hy⟩
  rw [Fintype.card_congr heq, Fintype.card_subtype_compl (fun y : V ↦ y = x), h1]

/-- Cardinality-indexed recursion defining dismantlability of a finite simple graph. -/
def IsDismantlableOfCard : ℕ → ∀ {V : Type*} [Fintype V], SimpleGraph V → Prop
  | 0, _, _, _ => False
  | 1, V, _, _ => Fintype.card V = 1
  | n + 2, V, _, G =>
    Fintype.card V = n + 2 ∧
      ∃ x y : V, y ≠ x ∧ IsClosedDominatedBy G x y ∧
        @IsDismantlableOfCard (n + 1) ({x}ᶜ : Set V)
          (by classical exact inferInstance) (G.induce ({x}ᶜ : Set V))

/-- A finite simple graph `G` is **dismantlable** if it has a single vertex or has a dominated
vertex `x` (dominated by `y ≠ x`) whose deletion `G - x` is dismantlable. -/
def IsDismantlable {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  IsDismantlableOfCard (Fintype.card V) G

/-- Definitional expansion of `PaperLib.SimpleGraph.IsDismantlable`. -/
lemma isDismantlable_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsDismantlable G = IsDismantlableOfCard (Fintype.card V) G := by rfl

private lemma isDismantlableOfCard_congr_fintype (n : ℕ) {V : Type*}
    (inst₁ inst₂ : Fintype V) (G : SimpleGraph V) :
    @IsDismantlableOfCard n V inst₁ G ↔ @IsDismantlableOfCard n V inst₂ G := by
  rw [Subsingleton.elim inst₁ inst₂]

private lemma isDismantlableOfCard_congr_iso_fwd :
    ∀ (n : ℕ) {V : Type*} [Fintype V] {W : Type*} [Fintype W]
      {G : SimpleGraph V} {H : SimpleGraph W},
      (G ≃g H) → IsDismantlableOfCard n G → IsDismantlableOfCard n H
  | 0, _, _, _, _, _, _, _, h => h
  | 1, _, _, _, _, _, _, e, h => e.card_eq.symm.trans h
  | n + 2, V, _, W, _, G, H, e, ⟨hcard, x, y, hyx, hdom, hsub⟩ => by
    classical
    have hbij : Set.BijOn e ({x}ᶜ : Set V) ({e x}ᶜ : Set W) :=
      ⟨fun a ha hfa ↦ ha (e.injective hfa), e.injective.injOn, fun b hb ↦
        ⟨e.symm b, fun heq ↦ hb (e.symm_apply_eq.mp heq), e.apply_symm_apply b⟩⟩
    refine ⟨e.card_eq.symm.trans hcard, e x, e y, e.injective.ne hyx,
      (Iso.isClosedDominatedBy_iff e).mpr hdom, ?_⟩
    have hsub' := (isDismantlableOfCard_congr_fintype (n + 1) _ inferInstance _).mp hsub
    exact (isDismantlableOfCard_congr_fintype (n + 1) inferInstance _ _).mp
      (isDismantlableOfCard_congr_iso_fwd (n + 1) (e.induce hbij) hsub')

private lemma isDismantlableOfCard_congr_iso (n : ℕ) {V : Type*} [Fintype V] {W : Type*}
    [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsDismantlableOfCard n G ↔ IsDismantlableOfCard n H :=
  ⟨isDismantlableOfCard_congr_iso_fwd n e, isDismantlableOfCard_congr_iso_fwd n e.symm⟩

/-- Any graph on a single vertex is dismantlable. -/
theorem isDismantlable_of_card_eq_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h : Fintype.card V = 1) : IsDismantlable G := by
  rw [isDismantlable_def, h]; exact h

/-- Dismantlability is invariant under graph isomorphism. -/
theorem Iso.isDismantlable_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsDismantlable G ↔ IsDismantlable H := by
  rw [isDismantlable_def, isDismantlable_def, e.card_eq]
  exact isDismantlableOfCard_congr_iso (Fintype.card W) e

/-- Every dismantlable graph has a nonempty vertex set. -/
theorem IsDismantlable.nonempty {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsDismantlable G) : Nonempty V := by
  by_contra hempty
  rw [not_nonempty_iff] at hempty
  have h0 : Fintype.card V = 0 := Fintype.card_eq_zero
  rw [isDismantlable_def, h0] at hG
  exact hG

/-- Inductive unfolding characterization of `PaperLib.SimpleGraph.IsDismantlable`. -/
theorem isDismantlable_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    IsDismantlable G ↔
      Fintype.card V = 1 ∨
        ∃ x y : V, y ≠ x ∧ IsClosedDominatedBy G x y ∧
          IsDismantlable (G.induce ({x}ᶜ : Set V)) := by
  rcases Nat.lt_trichotomy (Fintype.card V) 1 with h0 | h1 | hgt
  · have h0' : Fintype.card V = 0 := by omega
    have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp h0'
    refine ⟨fun h ↦ absurd h.nonempty (not_nonempty_iff.mpr hempty), fun h ↦ ?_⟩
    rcases h with h1 | ⟨x, _⟩
    · omega
    · exact isEmptyElim x
  · exact ⟨fun _ ↦ Or.inl h1, fun _ ↦ isDismantlable_of_card_eq_one G h1⟩
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, Fintype.card V = n + 2 := ⟨Fintype.card V - 2, by omega⟩
    rw [isDismantlable_def, hn]
    refine ⟨fun ⟨_, x, y, hyx, hdom, hsub⟩ ↦ Or.inr ⟨x, y, hyx, hdom, ?_⟩, fun h ↦ ?_⟩
    · rw [isDismantlable_def, card_compl_singleton, hn]
      exact (isDismantlableOfCard_congr_fintype (n + 1) _ _ _).mp hsub
    · rcases h with h1 | ⟨x, y, hyx, hdom, hsub⟩
      · omega
      · refine ⟨hn, x, y, hyx, hdom, ?_⟩
        rw [isDismantlable_def, card_compl_singleton, hn] at hsub
        exact (isDismantlableOfCard_congr_fintype (n + 1) _ _ _).mp hsub

end Dismantlable

section DominationSubgraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Parallel domination reduction $G \xrightarrow{\#} H$: `H` is isomorphic to an induced
subgraph `G.induce S` such that every vertex outside `S` is dominated by some vertex inside `S`. -/
def HasDominationSubgraph (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ S : Set V, Nonempty (H ≃g G.induce S) ∧ ∀ v : V, v ∉ S → ∃ h ∈ S, IsClosedDominatedBy G v h

/-- Definitional expansion of `PaperLib.SimpleGraph.HasDominationSubgraph`. -/
lemma hasDominationSubgraph_def (G : SimpleGraph V) (H : SimpleGraph W) :
    HasDominationSubgraph G H =
      (∃ S : Set V, Nonempty (H ≃g G.induce S) ∧
        ∀ v : V, v ∉ S → ∃ h ∈ S, IsClosedDominatedBy G v h) := by rfl

/-- Logical characterization of `PaperLib.SimpleGraph.HasDominationSubgraph`. -/
@[grind =]
theorem hasDominationSubgraph_iff {G : SimpleGraph V} {H : SimpleGraph W} :
    HasDominationSubgraph G H ↔
      ∃ S : Set V, Nonempty (H ≃g G.induce S) ∧
        ∀ v : V, v ∉ S → ∃ h ∈ S, IsClosedDominatedBy G v h :=
  Iff.rfl

/-- Every graph has itself as a domination subgraph. -/
theorem HasDominationSubgraph.refl (G : SimpleGraph V) : HasDominationSubgraph G G :=
  ⟨Set.univ, ⟨G.induceUnivIso.symm⟩, fun v hv ↦ absurd (Set.mem_univ v) hv⟩

private lemma hasDominationSubgraph_congr_fwd {A B C D : Type*}
    {GA : SimpleGraph A} {GB : SimpleGraph B} {HC : SimpleGraph C} {HD : SimpleGraph D}
    (fG : GA ≃g GB) (fH : HC ≃g HD) (h : HasDominationSubgraph GA HC) :
    HasDominationSubgraph GB HD := by
  obtain ⟨S, ⟨e⟩, hdom⟩ := h
  have hbij : Set.BijOn fG S (fG '' S) :=
    ⟨Set.mapsTo_image fG S, fG.injective.injOn, Set.surjOn_image fG S⟩
  refine ⟨fG '' S, ⟨fH.symm.trans (e.trans (fG.induce hbij))⟩, fun v hv ↦ ?_⟩
  have hv' : fG.symm v ∉ S := fun hs ↦ hv ⟨fG.symm v, hs, fG.apply_symm_apply v⟩
  obtain ⟨h₀, hh₀, hvh₀⟩ := hdom (fG.symm v) hv'
  refine ⟨fG h₀, ⟨h₀, hh₀, rfl⟩, ?_⟩
  simpa [RelIso.apply_symm_apply] using (Iso.isClosedDominatedBy_iff fG).mpr hvh₀

/-- Parallel domination is invariant under graph isomorphism on both sides. -/
theorem Iso.hasDominationSubgraph_congr {V₁ V₂ W₁ W₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (eG : G₁ ≃g G₂) (eH : H₁ ≃g H₂) :
    HasDominationSubgraph G₁ H₁ ↔ HasDominationSubgraph G₂ H₂ :=
  ⟨hasDominationSubgraph_congr_fwd eG eH, hasDominationSubgraph_congr_fwd eG.symm eH.symm⟩

private lemma hasDominationSubgraph_isDismantlable_aux {W : Type*} [Fintype W]
    {H : SimpleGraph W} (hH : IsDismantlable H) :
    ∀ (n : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → HasDominationSubgraph G H → IsDismantlable G := by
  intro n
  induction n with
  | zero =>
    intro V _ G hcard ⟨S, ⟨e⟩, _⟩
    obtain ⟨w⟩ := hH.nonempty
    have hV : Nonempty V := ⟨(e w).val⟩
    have hpos := Fintype.card_pos (α := V)
    omega
  | succ n ih =>
    intro V _ G hcard ⟨S, ⟨e⟩, hdom⟩
    classical
    by_cases hS : ∀ v : V, v ∈ S
    · have hSU : S = Set.univ := Set.eq_univ_iff_forall.mpr hS
      have hbij : Set.BijOn id S Set.univ := by rw [hSU]; exact Set.bijOn_id Set.univ
      exact (Iso.isDismantlable_iff
        (e.trans ((_root_.SimpleGraph.Iso.refl.induce hbij).trans G.induceUnivIso))).mp hH
    · push Not at hS
      obtain ⟨x, hx⟩ := hS
      obtain ⟨y, hy, hxy⟩ := hdom x hx
      have hyx : y ≠ x := fun heq ↦ hx (heq ▸ hy)
      let S' : Set ({x}ᶜ : Set V) := Subtype.val ⁻¹' S
      let gSub : (G.induce ({x}ᶜ : Set V)).induce S' ≃g G.induce S :=
        { toEquiv :=
            { toFun := fun z ↦ ⟨z.val.val, z.property⟩
              invFun := fun z ↦ ⟨⟨z.val, fun hzx ↦ hx (hzx ▸ z.property)⟩, z.property⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          map_rel_iff' := Iff.rfl }
      have hdom' : HasDominationSubgraph (G.induce ({x}ᶜ : Set V)) H := by
        refine ⟨S', ⟨e.trans gSub.symm⟩, fun u hu ↦ ?_⟩
        obtain ⟨h, hhS, huh⟩ := hdom u.val hu
        have hhx : h ≠ x := fun heq ↦ hx (heq ▸ hhS)
        refine ⟨⟨h, hhx⟩, hhS, fun w hw ↦ ?_⟩
        have hwu : w.val ∈ G.closedNeighborSet u.val := by
          rcases ((G.induce ({x}ᶜ : Set V)).mem_closedNeighborSet u w).mp hw with hwu | hadj
          · exact (G.mem_closedNeighborSet u.val w.val).mpr (Or.inl (congrArg Subtype.val hwu))
          · exact (G.mem_closedNeighborSet u.val w.val).mpr (Or.inr hadj)
        rcases (G.mem_closedNeighborSet h w.val).mp (huh hwu) with heq | hadjh
        · exact ((G.induce ({x}ᶜ : Set V)).mem_closedNeighborSet ⟨h, hhx⟩ w).mpr
            (Or.inl (Subtype.ext heq))
        · exact ((G.induce ({x}ᶜ : Set V)).mem_closedNeighborSet ⟨h, hhx⟩ w).mpr (Or.inr hadjh)
      have hcard' : Fintype.card ({x}ᶜ : Set V) = n := by
        rw [card_compl_singleton, hcard]; omega
      exact (isDismantlable_iff G).mpr
        (Or.inr ⟨x, y, hyx, hxy, ih (G.induce ({x}ᶜ : Set V)) hcard' hdom'⟩)

/-- If `G` reduces to `H` by parallel domination and `H` is dismantlable, then `G` is
dismantlable. -/
theorem HasDominationSubgraph.isDismantlable_of [Fintype V] [Fintype W]
    (hGH : HasDominationSubgraph G H) (hH : IsDismantlable H) : IsDismantlable G :=
  hasDominationSubgraph_isDismantlable_aux hH (Fintype.card V) G rfl hGH

/-- Frías-Armenta–Neumann-Lara–Pizaña (2004, Theorem 3): parallel domination $G \xrightarrow{\#} H$
is preserved by the clique-graph operator, $K(G) \xrightarrow{\#} K(H)$. -/
theorem HasDominationSubgraph.maxCliqueGraph [Finite V]
    (h : HasDominationSubgraph G H) :
    HasDominationSubgraph (PaperLib.SimpleGraph.maxCliqueGraph G)
      (PaperLib.SimpleGraph.maxCliqueGraph H) := by
  classical
  obtain ⟨S, ⟨e⟩, hdom⟩ := h
  suffices hsub :
      HasDominationSubgraph (PaperLib.SimpleGraph.maxCliqueGraph G)
        (PaperLib.SimpleGraph.maxCliqueGraph (G.induce S)) by
    exact (Iso.hasDominationSubgraph_congr _root_.SimpleGraph.Iso.refl
      (Iso.maxCliqueGraph e)).mpr hsub
  let G' := G.induce S
  have _ : Finite S := Subtype.finite
  have _ : Fintype V := Fintype.ofFinite V
  have _ : Fintype S := Fintype.ofFinite S
  have hex_ext : ∀ q' : MaxCliqueVertex G', ∃ q : MaxCliqueVertex G,
      q'.val.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ q.val := by
    intro q'
    let qs : Finset V := q'.val.map ⟨Subtype.val, Subtype.val_injective⟩
    have hqsn : qs.Nonempty := by
      obtain ⟨⟨v, hvS⟩, hv⟩ := q'.nonempty
      exact ⟨v, Finset.mem_map.mpr ⟨⟨v, hvS⟩, hv, rfl⟩⟩
    have hqscl : G.IsClique (qs : Set V) := by
      intro a ha b hb hab
      obtain ⟨⟨a', ha'S⟩, ha'q, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
      obtain ⟨⟨b', hb'S⟩, hb'q, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
      exact q'.isClique ha'q hb'q (fun heq ↦ hab (congrArg Subtype.val heq))
    obtain ⟨q, hqmax, hsub⟩ := exists_subset_isMaximalClique G hqsn hqscl
    exact ⟨⟨q, hqmax⟩, hsub⟩
  let φFun : MaxCliqueVertex G' → MaxCliqueVertex G := fun q' ↦ Classical.choose (hex_ext q')
  have hφ_sub : ∀ (q' : MaxCliqueVertex G') {s : S}, s ∈ q'.val → s.val ∈ (φFun q').val :=
    fun q' _ hs ↦ (Classical.choose_spec (hex_ext q')) (Finset.mem_map.mpr ⟨_, hs, rfl⟩)
  have hφ_inter_S : ∀ (q' : MaxCliqueVertex G') {s : S}, s.val ∈ (φFun q').val → s ∈ q'.val :=
    fun q' _ hs ↦ q'.property.mem_iff_forall_adj.mpr fun _ ht hst ↦
      (φFun q').isClique hs (hφ_sub q' ht) (fun heq ↦ hst (Subtype.ext heq))
  have hφ_inj : Function.Injective φFun := fun q₁' q₂' heq ↦ MaxCliqueVertex.ext <| Finset.ext
    fun s ↦ ⟨fun hs ↦ hφ_inter_S q₂' (heq ▸ hφ_sub q₁' hs),
      fun hs ↦ hφ_inter_S q₁' (heq.symm ▸ hφ_sub q₂' hs)⟩
  let φ :
      PaperLib.SimpleGraph.maxCliqueGraph G' ↪g PaperLib.SimpleGraph.maxCliqueGraph G :=
    { toFun := φFun
      inj' := hφ_inj
      map_rel_iff' := fun {q₁' q₂'} ↦ by
        simp only [maxCliqueGraph_adj, ne_eq]
        refine ⟨fun ⟨hne, x, hx₁, hx₂⟩ ↦ ⟨fun heq ↦ hne (congrArg φFun heq), ?_⟩,
          fun ⟨hne, s, hs₁, hs₂⟩ ↦ ⟨hφ_inj.ne hne, s.val, hφ_sub q₁' hs₁, hφ_sub q₂' hs₂⟩⟩
        by_cases hxS : x ∈ S
        · exact ⟨⟨x, hxS⟩, hφ_inter_S q₁' hx₁, hφ_inter_S q₂' hx₂⟩
        · obtain ⟨h, hhS, hxh⟩ := hdom x hxS
          exact ⟨⟨h, hhS⟩, hφ_inter_S q₁' (hxh.mem_isMaximalClique (φFun q₁').property hx₁),
            hφ_inter_S q₂' (hxh.mem_isMaximalClique (φFun q₂').property hx₂)⟩ }
  refine ⟨Set.range φ, ⟨φ.isoInduceRange⟩, fun q _ ↦ ?_⟩
  let qS : Finset S := Finset.univ.filter fun s : S ↦ s.val ∈ q.val
  have hqSne : qS.Nonempty := by
    obtain ⟨v, hv⟩ := q.nonempty
    by_cases hvS : v ∈ S
    · exact ⟨⟨v, hvS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    · obtain ⟨h, hhS, hvh⟩ := hdom v hvS
      exact ⟨⟨h, hhS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvh.mem_isMaximalClique
          q.property hv⟩⟩
  have hqScl : G'.IsClique (qS : Set S) := fun a ha b hb hab ↦ q.isClique
    (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
    (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2 (Subtype.coe_ne_coe.mpr hab)
  obtain ⟨q', hq'max, hq'sub⟩ := exists_subset_isMaximalClique G' hqSne hqScl
  let q'v : MaxCliqueVertex G' := ⟨q', hq'max⟩
  refine ⟨φ q'v, ⟨q'v, rfl⟩, fun r hr ↦ ?_⟩
  have hex_x : ∃ x : V, x ∈ q.val ∧ x ∈ r.val := by
    rcases ((PaperLib.SimpleGraph.maxCliqueGraph G).mem_closedNeighborSet q r).mp hr with
      hqr | hadj
    · subst hqr; obtain ⟨x, hx⟩ := r.nonempty; exact ⟨x, hx, hx⟩
    · exact ((maxCliqueGraph_adj G q r).mp hadj).2
  obtain ⟨x, hxq, hxr⟩ := hex_x
  have hex_y : ∃ y : V, y ∈ (φ q'v).val ∧ y ∈ r.val := by
    by_cases hxS : x ∈ S
    · have hxS' : (⟨x, hxS⟩ : S) ∈ qS := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxq⟩
      exact ⟨x, hφ_sub q'v (hq'sub hxS'), hxr⟩
    · obtain ⟨h, hhS, hxh⟩ := hdom x hxS
      have hhS' : (⟨h, hhS⟩ : S) ∈ qS :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxh.mem_isMaximalClique q.property hxq⟩
      exact ⟨h, hφ_sub q'v (hq'sub hhS'), hxh.mem_isMaximalClique r.property hxr⟩
  obtain ⟨y, hyφ, hyr⟩ := hex_y
  exact ((PaperLib.SimpleGraph.maxCliqueGraph G).mem_closedNeighborSet (φ q'v) r).mpr (by
    by_cases heq : r = φ q'v
    · exact Or.inl heq
    · exact Or.inr ((maxCliqueGraph_adj G (φ q'v) r).mpr ⟨Ne.symm heq, y, hyφ, hyr⟩))

end DominationSubgraph

/-! ### 3. Helly Property, Stars, Neckties, Escalante, and Bandelt–Prisner -/

section HellyAndBandeltPrisner

variable {V W : Type*}

/-- A family `F : Set (Set α)` has the **Helly property** if every nonempty pairwise-intersecting
subfamily `S ⊆ F` has nonempty total intersection $\bigcap_{A \in S} A \neq \emptyset$. -/
def HasHellyProperty {α : Type*} (F : Set (Set α)) : Prop :=
  ∀ S ⊆ F, S.Nonempty → (∀ A ∈ S, ∀ B ∈ S, (A ∩ B).Nonempty) → (⋂ A ∈ S, A).Nonempty

/-- Definitional expansion of `PaperLib.SimpleGraph.HasHellyProperty`. -/
lemma hasHellyProperty_def {α : Type*} (F : Set (Set α)) :
    HasHellyProperty F =
      (∀ S ⊆ F, S.Nonempty → (∀ A ∈ S, ∀ B ∈ S, (A ∩ B).Nonempty) →
        (⋂ A ∈ S, A).Nonempty) := by rfl

/-- Logical characterization of `PaperLib.SimpleGraph.HasHellyProperty`. -/
@[grind =]
theorem hasHellyProperty_iff {α : Type*} (F : Set (Set α)) :
    HasHellyProperty F ↔
      ∀ S ⊆ F, S.Nonempty → (∀ A ∈ S, ∀ B ∈ S, (A ∩ B).Nonempty) →
        (⋂ A ∈ S, A).Nonempty := Iff.rfl

/-- A simple graph `G` is **clique-Helly** (or **Helly**) if the family of its maximal nonempty
cliques has the Helly property. -/
def IsCliqueHelly (G : SimpleGraph V) : Prop :=
  HasHellyProperty {s : Set V | ∃ q : Finset V, IsMaximalClique G q ∧ (q : Set V) = s}

/-- Definitional expansion of `PaperLib.SimpleGraph.IsCliqueHelly`. -/
lemma isCliqueHelly_def (G : SimpleGraph V) :
    IsCliqueHelly G =
      HasHellyProperty {s : Set V | ∃ q : Finset V, IsMaximalClique G q ∧ (q : Set V) = s} := by
  rfl

/-- On finite graphs, `IsCliqueHelly G` is equivalent to the `Finset (MaxCliqueVertex G)` Helly
condition. -/
theorem isCliqueHelly_iff_forall_finset {G : SimpleGraph V} [Finite V] :
    IsCliqueHelly G ↔
      ∀ S : Finset (MaxCliqueVertex G), S.Nonempty →
        (∀ q₁ ∈ S, ∀ q₂ ∈ S, ∃ w : V, w ∈ q₁.val ∧ w ∈ q₂.val) →
          ∃ v : V, ∀ q ∈ S, v ∈ q.val := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  refine ⟨fun hG S hSne hpair ↦ ?_, fun hF S hSF hSne hpair ↦ ?_⟩
  · let F : Set (Set V) :=
      (fun q : MaxCliqueVertex G ↦ (q.val : Set V)) '' (S : Set (MaxCliqueVertex G))
    have hFsub : F ⊆ {s : Set V | ∃ q : Finset V, IsMaximalClique G q ∧ (q : Set V) = s} := by
      rintro _ ⟨q, _, rfl⟩; exact ⟨q.val, q.property, rfl⟩
    have hFpair : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty := by
      rintro _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩
      obtain ⟨w, hw₁, hw₂⟩ := hpair q₁ hq₁ q₂ hq₂
      exact ⟨w, hw₁, hw₂⟩
    obtain ⟨v, hv⟩ := hG F hFsub (hSne.to_set.image _) hFpair
    exact ⟨v, fun q hq ↦ (Set.mem_iInter₂.mp hv) (q.val : Set V) ⟨q, hq, rfl⟩⟩
  · have hSfin : S.Finite := Set.toFinite S
    let Sf : Finset (Set V) := hSfin.toFinset
    have hSf_sub : ∀ A ∈ Sf, ∃ q : MaxCliqueVertex G, (q.val : Set V) = A := fun A hA ↦ by
      obtain ⟨q, hq, hqA⟩ := hSF (hSfin.mem_toFinset.mp hA)
      exact ⟨⟨q, hq⟩, hqA⟩
    let Q : Finset (MaxCliqueVertex G) :=
      Sf.attach.image fun A ↦ Classical.choose (hSf_sub A.val A.property)
    have hQ_mem : ∀ A ∈ S, ∃ q ∈ Q, (q.val : Set V) = A := fun A hA ↦ by
      have hA' : A ∈ Sf := hSfin.mem_toFinset.mpr hA
      exact ⟨Classical.choose (hSf_sub A hA'),
        Finset.mem_image.mpr ⟨⟨A, hA'⟩, Finset.mem_attach _ _, rfl⟩,
        Classical.choose_spec (hSf_sub A hA')⟩
    have hQne : Q.Nonempty := by
      obtain ⟨A, hA⟩ := hSne; obtain ⟨q, hqQ, _⟩ := hQ_mem A hA; exact ⟨q, hqQ⟩
    have hQpair : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, ∃ w : V, w ∈ q₁.val ∧ w ∈ q₂.val := by
      intro q₁ hq₁ q₂ hq₂
      obtain ⟨⟨A, hA⟩, _, rfl⟩ := Finset.mem_image.mp hq₁
      obtain ⟨⟨B, hB⟩, _, rfl⟩ := Finset.mem_image.mp hq₂
      obtain ⟨w, hwA, hwB⟩ := hpair A (hSfin.mem_toFinset.mp hA) B (hSfin.mem_toFinset.mp hB)
      rw [← Classical.choose_spec (hSf_sub A hA)] at hwA
      rw [← Classical.choose_spec (hSf_sub B hB)] at hwB
      exact ⟨w, hwA, hwB⟩
    obtain ⟨v, hv⟩ := hF Q hQne hQpair
    refine ⟨v, Set.mem_iInter₂.mpr fun A hA ↦ ?_⟩
    obtain ⟨q, hqQ, hqA⟩ := hQ_mem A hA
    exact hqA ▸ hv q hqQ

/-- `Finset.inter` formulation of `PaperLib.SimpleGraph.isCliqueHelly_iff_forall_finset`
when `[DecidableEq V]`. -/
theorem isCliqueHelly_iff_forall_finset_inter {G : SimpleGraph V} [Finite V] [DecidableEq V] :
    IsCliqueHelly G ↔
      ∀ S : Finset (MaxCliqueVertex G), S.Nonempty →
        (∀ q₁ ∈ S, ∀ q₂ ∈ S, (q₁.val ∩ q₂.val).Nonempty) → ∃ v : V, ∀ q ∈ S, v ∈ q.val := by
  rw [isCliqueHelly_iff_forall_finset]
  simp [Finset.Nonempty, Finset.mem_inter]

private lemma isHelly_of_iso {A B : Type*} {GA : SimpleGraph A} {GB : SimpleGraph B}
    (f : GA ≃g GB) (hGA : IsCliqueHelly GA) : IsCliqueHelly GB := by
  intro S hSF hSne hpair
  let S' : Set (Set A) := (fun T : Set B ↦ f.symm '' T) '' S
  have hS'sub : S' ⊆ {s : Set A | ∃ q : Finset A, IsMaximalClique GA q ∧ (q : Set A) = s} := by
    rintro _ ⟨T, hT, rfl⟩
    obtain ⟨q, hq, rfl⟩ := hSF hT
    refine ⟨q.map f.symm.toEquiv.toEmbedding, (Iso.isMaximalClique_map_iff f.symm).mpr hq, ?_⟩
    ext a
    simp only [Finset.mem_coe, Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv,
      Set.mem_image]
  have hS'pair : ∀ U ∈ S', ∀ V' ∈ S', (U ∩ V').Nonempty := by
    rintro _ ⟨T₁, hT₁, rfl⟩ _ ⟨T₂, hT₂, rfl⟩
    obtain ⟨b, hb₁, hb₂⟩ := hpair T₁ hT₁ T₂ hT₂
    exact ⟨f.symm b, ⟨b, hb₁, rfl⟩, ⟨b, hb₂, rfl⟩⟩
  obtain ⟨a, ha⟩ := hGA S' hS'sub (hSne.image _) hS'pair
  refine ⟨f a, Set.mem_iInter₂.mpr fun T hT ↦ ?_⟩
  rcases (Set.mem_iInter₂.mp ha) (f.symm '' T) ⟨T, hT, rfl⟩ with ⟨b, hbT, hba⟩
  have heq : f a = b := by rw [← hba, f.apply_symm_apply]
  exact heq ▸ hbT

/-- Graph isomorphisms preserve and reflect the clique-Helly property. -/
theorem Iso.isCliqueHelly_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsCliqueHelly G ↔ IsCliqueHelly H :=
  ⟨isHelly_of_iso e, isHelly_of_iso e.symm⟩

/-- The **star** $x^*$ of a vertex `x` in `G`: the finset of all maximal cliques containing `x`. -/
noncomputable def maxCliqueStar (G : SimpleGraph V) [Fintype V] [DecidableEq V] (x : V) :
    Finset (MaxCliqueVertex G) :=
  Finset.univ.filter fun q ↦ x ∈ q.val

/-- Membership characterization for `PaperLib.SimpleGraph.maxCliqueStar`. -/
@[simp, grind =]
theorem mem_maxCliqueStar_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) (x : V)
    (q : MaxCliqueVertex G) : q ∈ maxCliqueStar G x ↔ x ∈ q.val := by simp [maxCliqueStar]

private lemma isClique_maxCliqueStar [Fintype V] [DecidableEq V] (G : SimpleGraph V) (x : V) :
    (maxCliqueGraph G).IsClique (maxCliqueStar G x : Set (MaxCliqueVertex G)) := by
  intro q₁ hq₁ q₂ hq₂ hne
  rw [Finset.mem_coe, mem_maxCliqueStar_iff] at hq₁ hq₂
  exact (maxCliqueGraph_adj G q₁ q₂).mpr ⟨hne, x, hq₁, hq₂⟩

private lemma maxCliqueStar_nonempty [Fintype V] [DecidableEq V] (G : SimpleGraph V) (x : V) :
    (maxCliqueStar G x).Nonempty := by
  obtain ⟨q, hq, hxq⟩ := exists_subset_isMaximalClique G (Finset.singleton_nonempty x) (by simp)
  exact ⟨⟨q, hq⟩, (mem_maxCliqueStar_iff G x ⟨q, hq⟩).mpr (hxq (Finset.mem_singleton_self x))⟩

private lemma isDominatedBy_iff_maxCliqueStar_subset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x y : V) :
    IsClosedDominatedBy G x y ↔ maxCliqueStar G x ⊆ maxCliqueStar G y := by
  refine ⟨fun hxy q hq ↦ ?_, fun hsub w hw ↦ ?_⟩
  · rw [mem_maxCliqueStar_iff] at hq ⊢; exact hxy.mem_isMaximalClique q.property hq
  · have hcl : G.IsClique (({x, w} : Finset V) : Set V) := by
      rw [Finset.coe_insert, Finset.coe_singleton, isClique_pair]
      rintro _
      rcases (G.mem_closedNeighborSet x w).mp hw with rfl | hadj
      · contradiction
      · exact hadj
    obtain ⟨q, hqmax, hqsub⟩ := exists_subset_isMaximalClique G (Finset.insert_nonempty x {w}) hcl
    let qv : MaxCliqueVertex G := ⟨q, hqmax⟩
    have hyq : y ∈ q := (mem_maxCliqueStar_iff G y qv).mp
      (hsub ((mem_maxCliqueStar_iff G x qv).mpr (hqsub (Finset.mem_insert_self x {w}))))
    have hwq : w ∈ q := hqsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
    exact (G.mem_closedNeighborSet y w).mpr (by
      by_cases hwy : w = y
      · exact Or.inl hwy
      · exact Or.inr (hqmax.isClique hyq hwq (Ne.symm hwy)))

/-- A vertex `x` is **normal** in `G` if its star `maxCliqueStar G x` is a maximal clique in
`maxCliqueGraph G`. -/
def IsNormalVertex (G : SimpleGraph V) [Fintype V] [DecidableEq V] (x : V) : Prop :=
  IsMaximalClique (maxCliqueGraph G) (maxCliqueStar G x)

/-- Definitional expansion of `PaperLib.SimpleGraph.IsNormalVertex`. -/
lemma isNormalVertex_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (x : V) :
    IsNormalVertex G x = IsMaximalClique (maxCliqueGraph G) (maxCliqueStar G x) := by rfl

/-- A **necktie** of `G` is a maximal clique `Q` of `maxCliqueGraph G` with empty common
intersection $\bigcap_{q \in Q} q = \emptyset$. -/
def IsNecktie (G : SimpleGraph V) (Q : Finset (MaxCliqueVertex G)) : Prop :=
  IsMaximalClique (maxCliqueGraph G) Q ∧ ¬ ∃ v : V, ∀ q ∈ Q, v ∈ q.val

/-- Definitional expansion of `PaperLib.SimpleGraph.IsNecktie`. -/
lemma isNecktie_def (G : SimpleGraph V) (Q : Finset (MaxCliqueVertex G)) :
    IsNecktie G Q = (IsMaximalClique (maxCliqueGraph G) Q ∧ ¬ ∃ v : V, ∀ q ∈ Q, v ∈ q.val) := by
  rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsNecktie`. -/
@[grind =]
theorem isNecktie_iff {G : SimpleGraph V} {Q : Finset (MaxCliqueVertex G)} :
    IsNecktie G Q ↔ IsMaximalClique (maxCliqueGraph G) Q ∧ ¬ ∃ v : V, ∀ q ∈ Q, v ∈ q.val :=
  Iff.rfl

/-- A finite graph is clique-Helly if and only if it has no neckties. -/
theorem isCliqueHelly_iff_forall_not_isNecktie {G : SimpleGraph V} [Finite V] :
    IsCliqueHelly G ↔ ∀ Q : Finset (MaxCliqueVertex G), ¬ IsNecktie G Q := by
  rw [isCliqueHelly_iff_forall_finset]
  refine ⟨fun hG Q ⟨hQmax, hQno⟩ ↦ hQno (hG Q hQmax.nonempty fun q₁ hq₁ q₂ hq₂ ↦ ?_),
    fun hno S hSne hSpair ↦ ?_⟩
  · by_cases heq : q₁ = q₂
    · subst heq; obtain ⟨w, hw⟩ := q₁.nonempty; exact ⟨w, hw, hw⟩
    · exact ((maxCliqueGraph_adj G q₁ q₂).mp (hQmax.isClique hq₁ hq₂ heq)).2
  · have hScl : (maxCliqueGraph G).IsClique (S : Set (MaxCliqueVertex G)) :=
      fun q₁ _ q₂ _ hne ↦ (maxCliqueGraph_adj G q₁ q₂).mpr ⟨hne, hSpair q₁ ‹_› q₂ ‹_›⟩
    obtain ⟨Q, hQmax, hSQ⟩ := exists_subset_isMaximalClique (maxCliqueGraph G) hSne hScl
    have hnot := hno Q
    rw [isNecktie_iff, not_and, not_not] at hnot
    obtain ⟨v, hv⟩ := hnot hQmax
    exact ⟨v, fun q hqS ↦ hv q (hSQ hqS)⟩

private lemma exists_maxCliqueStar_eq_of_isHelly {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    (hG : IsCliqueHelly G) (Q : MaxCliqueVertex (maxCliqueGraph G)) :
    ∃ x : V, Q.val = maxCliqueStar G x := by
  have hno := (isCliqueHelly_iff_forall_not_isNecktie (G := G)).mp hG Q.val
  rw [isNecktie_iff, not_and, not_not] at hno
  obtain ⟨x, hx⟩ := hno Q.property
  exact ⟨x, (Q.property.eq_of_subset (isClique_maxCliqueStar G x) fun q hq ↦
    (mem_maxCliqueStar_iff G x q).mpr (hx q hq)).symm⟩

/-- Escalante (1973): the clique graph of a finite Helly graph is Helly. -/
theorem IsCliqueHelly.maxCliqueGraph {G : SimpleGraph V} [Finite V] (hG : IsCliqueHelly G) :
    IsCliqueHelly (PaperLib.SimpleGraph.maxCliqueGraph G) := by
  classical
  have hfinV : Fintype V := Fintype.ofFinite V
  rw [isCliqueHelly_iff_forall_finset]
  intro 𝒬 h𝒬ne h𝒬pair
  let rep : MaxCliqueVertex (PaperLib.SimpleGraph.maxCliqueGraph G) → V :=
    fun Q ↦ Classical.choose (exists_maxCliqueStar_eq_of_isHelly hG Q)
  have hrep : ∀ Q, Q.val = maxCliqueStar G (rep Q) :=
    fun Q ↦ Classical.choose_spec (exists_maxCliqueStar_eq_of_isHelly hG Q)
  let C : Finset V := 𝒬.image rep
  have hCcl : G.IsClique (C : Set V) := by
    intro v₁ hv₁ v₂ hv₂ hne
    obtain ⟨Q₁, hQ₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv₁)
    obtain ⟨Q₂, hQ₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv₂)
    obtain ⟨q, hq₁, hq₂⟩ := h𝒬pair Q₁ hQ₁ Q₂ hQ₂
    rw [hrep Q₁, mem_maxCliqueStar_iff] at hq₁
    rw [hrep Q₂, mem_maxCliqueStar_iff] at hq₂
    exact q.isClique hq₁ hq₂ hne
  obtain ⟨q₀, hq₀max, hCsub⟩ := exists_subset_isMaximalClique G (h𝒬ne.image rep) hCcl
  refine ⟨⟨q₀, hq₀max⟩, fun Q hQ ↦ ?_⟩
  rw [hrep Q]
  exact (mem_maxCliqueStar_iff G (rep Q) ⟨q₀, hq₀max⟩).mpr
    (hCsub (Finset.mem_image_of_mem rep hQ))

/-- Every iterated clique graph of a finite Helly graph is Helly. -/
theorem IsCliqueHelly.iterMaxCliqueGraph {G : SimpleGraph V} [Finite V] (hG : IsCliqueHelly G) :
    ∀ n : ℕ, IsCliqueHelly (iterMaxCliqueGraph G n)
  | 0 => hG
  | n + 1 => (hG.iterMaxCliqueGraph n).maxCliqueGraph

/-- Helly twin-quotient reduction: for every finite Helly graph `G`,
$G \xrightarrow{\#} K^2(G)$. -/
theorem IsCliqueHelly.hasDominationSubgraph_maxCliqueGraph_sq {G : SimpleGraph V} [Finite V]
    (hG : IsCliqueHelly G) :
    HasDominationSubgraph G
      (PaperLib.SimpleGraph.maxCliqueGraph (PaperLib.SimpleGraph.maxCliqueGraph G)) := by
  classical
  have hfinV : Fintype V := Fintype.ofFinite V
  let rep : MaxCliqueVertex (PaperLib.SimpleGraph.maxCliqueGraph G) → V :=
    fun Q ↦ Classical.choose (exists_maxCliqueStar_eq_of_isHelly hG Q)
  have hrep : ∀ Q, Q.val = maxCliqueStar G (rep Q) :=
    fun Q ↦ Classical.choose_spec (exists_maxCliqueStar_eq_of_isHelly hG Q)
  have hrep_inj : Function.Injective rep := fun Q₁ Q₂ heq ↦
    MaxCliqueVertex.ext (by rw [hrep Q₁, hrep Q₂, heq])
  let φ :
      PaperLib.SimpleGraph.maxCliqueGraph (PaperLib.SimpleGraph.maxCliqueGraph G) ≃g
        G.induce (Set.range rep) :=
    { toEquiv := Equiv.ofInjective rep hrep_inj
      map_rel_iff' := fun {Q₁ Q₂} ↦ by
        simp only [Equiv.ofInjective_apply, induce_adj, maxCliqueGraph_adj, ne_eq]
        refine ⟨fun hadj ↦ ⟨fun heq ↦ G.ne_of_adj hadj (congrArg rep heq), ?_⟩,
          fun ⟨hne, q, hq₁, hq₂⟩ ↦ ?_⟩
        · have hcl : G.IsClique (({rep Q₁, rep Q₂} : Finset V) : Set V) := by
            rw [Finset.coe_insert, Finset.coe_singleton, isClique_pair]
            exact fun _ ↦ hadj
          obtain ⟨q, hqmax, hqsub⟩ :=
            exists_subset_isMaximalClique G (Finset.insert_nonempty _ _) hcl
          let qv : MaxCliqueVertex G := ⟨q, hqmax⟩
          refine ⟨qv, ?_, ?_⟩
          · rw [hrep Q₁, mem_maxCliqueStar_iff]; exact hqsub (Finset.mem_insert_self _ _)
          · rw [hrep Q₂, mem_maxCliqueStar_iff]
            exact hqsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        · rw [hrep Q₁, mem_maxCliqueStar_iff] at hq₁
          rw [hrep Q₂, mem_maxCliqueStar_iff] at hq₂
          exact q.isClique hq₁ hq₂ (hrep_inj.ne hne) }
  refine ⟨Set.range rep, ⟨φ⟩, fun v _ ↦ ?_⟩
  obtain ⟨Q, hQmax, hsub⟩ := exists_subset_isMaximalClique (PaperLib.SimpleGraph.maxCliqueGraph G)
    (maxCliqueStar_nonempty G v) (fun q₁ hq₁ q₂ hq₂ hne ↦ by
      simp only [Finset.mem_coe] at hq₁ hq₂
      exact (maxCliqueGraph_adj G q₁ q₂).mpr ⟨hne, v,
        (mem_maxCliqueStar_iff G v q₁).mp hq₁, (mem_maxCliqueStar_iff G v q₂).mp hq₂⟩)
  let Qv : MaxCliqueVertex (PaperLib.SimpleGraph.maxCliqueGraph G) := ⟨Q, hQmax⟩
  refine ⟨rep Qv, ⟨Qv, rfl⟩, ?_⟩
  rw [isDominatedBy_iff_maxCliqueStar_subset G v (rep Qv), ← hrep Qv]
  exact hsub

private lemma isDismantlable_top_step :
    ∀ (n : ℕ) {W : Type*} [Fintype W],
      1 ≤ Fintype.card W → Fintype.card W = n → IsDismantlable (⊤ : SimpleGraph W)
  | 0, _, _, hpos, h0 => by omega
  | n + 1, W, _, hpos, hcard => by
    classical
    by_cases hn : n = 0
    · exact isDismantlable_of_card_eq_one (⊤ : SimpleGraph W) (by omega)
    · obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp (by omega : 2 ≤ Fintype.card W)
      have hdom : IsClosedDominatedBy (⊤ : SimpleGraph W) x y := fun w _ ↦ by simp
      have hsub_iso : (⊤ : SimpleGraph W).induce ({x}ᶜ : Set W) ≃g
          (⊤ : SimpleGraph ({x}ᶜ : Set W)) :=
        { toEquiv := Equiv.refl _
          map_rel_iff' := fun {a b} ↦ by simp [Subtype.ext_iff] }
      have hcard' : Fintype.card ({x}ᶜ : Set W) = n := by
        rw [card_compl_singleton, hcard]; omega
      have hdism' : IsDismantlable ((⊤ : SimpleGraph W).induce ({x}ᶜ : Set W)) :=
        (Iso.isDismantlable_iff hsub_iso).mpr
          (isDismantlable_top_step n (W := ({x}ᶜ : Set W)) (by omega) hcard')
      exact (isDismantlable_iff (⊤ : SimpleGraph W)).mpr (Or.inr ⟨x, y, hxy.symm, hdom, hdism'⟩)

private lemma isDismantlable_top_of_nonempty {V : Type*} [Fintype V] [Nonempty V] :
    IsDismantlable (⊤ : SimpleGraph V) :=
  isDismantlable_top_step (Fintype.card V) Fintype.card_pos rfl

private lemma isDismantlable_of_isHelly_of_card_iter_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V),
      IsCliqueHelly G → Fintype.card (IterMaxCliqueVertex G n) = 1 → IsDismantlable G
  | 0, _, _, G, _, hn => isDismantlable_of_card_eq_one G hn
  | 1, V, _, G, _, hn => by
    classical
    have hsub : Subsingleton (MaxCliqueVertex G) :=
      Fintype.card_le_one_iff_subsingleton.mp hn.le
    obtain ⟨q₀⟩ := Fintype.card_eq_one_iff.mp hn
    have hVne : Nonempty V := ⟨(q₀ : MaxCliqueVertex G).nonempty.choose⟩
    have htop : G = ⊤ := by
      ext u v
      refine ⟨fun hadj ↦ G.ne_of_adj hadj, fun huv ↦ ?_⟩
      obtain ⟨qu, hqu, hu⟩ :=
        exists_subset_isMaximalClique G (Finset.singleton_nonempty u) (by simp)
      obtain ⟨qv, hqv, hv⟩ :=
        exists_subset_isMaximalClique G (Finset.singleton_nonempty v) (by simp)
      have hqu_eq : (⟨qu, hqu⟩ : MaxCliqueVertex G) = q₀ := hsub.elim _ _
      have hqv_eq : (⟨qv, hqv⟩ : MaxCliqueVertex G) = q₀ := hsub.elim _ _
      exact (q₀ : MaxCliqueVertex G).isClique
        (hqu_eq ▸ hu (Finset.mem_singleton_self u))
        (hqv_eq ▸ hv (Finset.mem_singleton_self v)) huv
    subst htop
    exact isDismantlable_top_of_nonempty
  | n + 2, _, _, G, hG, hn => by
    have hadd : n + 2 = 2 + n := Nat.add_comm n 2
    let H := maxCliqueGraph (maxCliqueGraph G)
    have hIso : iterMaxCliqueGraph G (2 + n) ≃g iterMaxCliqueGraph H n :=
      iterMaxCliqueGraphAddIso G 2 n
    have hH_card : Fintype.card (IterMaxCliqueVertex H n) = 1 := by
      rw [hadd] at hn
      exact hIso.symm.card_eq.trans hn
    have hH_dism : IsDismantlable H :=
      isDismantlable_of_isHelly_of_card_iter_aux n H hG.maxCliqueGraph.maxCliqueGraph hH_card
    exact (hG.hasDominationSubgraph_maxCliqueGraph_sq).isDismantlable_of hH_dism

/-- Bandelt–Prisner (1991, Theorem 2.2): if `G` is a finite Helly graph such that $K^n(G)$ has a
unique vertex for some `n`, then `G` is dismantlable. -/
theorem IsCliqueHelly.isDismantlable_of_card_iterMaxCliqueVertex_eq_one
    {G : SimpleGraph V} [Fintype V]
    (hG : IsCliqueHelly G) {n : ℕ} (hn : Fintype.card (IterMaxCliqueVertex G n) = 1) :
    IsDismantlable G :=
  isDismantlable_of_isHelly_of_card_iter_aux n G hG hn

end HellyAndBandeltPrisner

/-! ### 4. Octahedral Graphs -/

section OctahedralGraph

/-- The **$n$-dimensional octahedral graph** $O_n = \overline{n K_2}$, realized as the complete
equipartite graph with `n` parts of size `2`. -/
@[expose]
def octahedralGraph (n : ℕ) : SimpleGraph (Fin n × Fin 2) := completeEquipartiteGraph n 2

/-- Definitional expansion of `PaperLib.SimpleGraph.octahedralGraph`. -/
lemma octahedralGraph_def (n : ℕ) : octahedralGraph n = completeEquipartiteGraph n 2 := rfl

/-- Adjacency characterization for `PaperLib.SimpleGraph.octahedralGraph`. -/
@[simp, grind =]
theorem octahedralGraph_adj (n : ℕ) (u v : Fin n × Fin 2) :
    (octahedralGraph n).Adj u v ↔ u.1 ≠ v.1 := Iff.rfl

/-- Decidability of adjacency in `octahedralGraph n`. -/
instance instDecidableRelOctahedralGraphAdj (n : ℕ) : DecidableRel (octahedralGraph n).Adj :=
  fun u v ↦ decidable_of_iff' _ (octahedralGraph_adj n u v)

/-- Every vertex of $O_n$ has degree `2 * (n - 1)`. -/
theorem octahedralGraph_degree (n : ℕ) (v : Fin n × Fin 2) :
    (octahedralGraph n).degree v = 2 * (n - 1) := by
  have hnb : (octahedralGraph n).neighborFinset v = {v.1}ᶜ ×ˢ Finset.univ := by
    ext w; simp [ne_comm]
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_product, Finset.card_compl,
    Finset.card_singleton, Fintype.card_fin, Finset.card_univ, Fintype.card_fin, mul_comm]

/-- The 3-octahedron graph $O_3$ has maximum degree `4`. -/
theorem octahedralGraph_three_maxDegree : (octahedralGraph 3).maxDegree = 4 := by
  have hreg : (octahedralGraph 3).IsRegularOfDegree 4 := fun v ↦ by rw [octahedralGraph_degree]
  exact hreg.maxDegree_eq

/-- A simple graph `G` is **induced-$O_3$-free** if it contains no induced copy of the octahedron
$O_3$. -/
def IsInducedOctahedronFree {V : Type*} (G : SimpleGraph V) : Prop :=
  IsEmpty (octahedralGraph 3 ↪g G)

/-- Definitional expansion of `PaperLib.SimpleGraph.IsInducedOctahedronFree`. -/
lemma isInducedOctahedronFree_def {V : Type*} (G : SimpleGraph V) :
    IsInducedOctahedronFree G = IsEmpty (octahedralGraph 3 ↪g G) := by rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsInducedOctahedronFree`. -/
@[simp, grind =]
theorem isInducedOctahedronFree_iff {V : Type*} {G : SimpleGraph V} :
    IsInducedOctahedronFree G ↔ IsEmpty (octahedralGraph 3 ↪g G) := Iff.rfl

/-- Induced-$O_3$-freeness is invariant under graph isomorphism. -/
theorem Iso.isInducedOctahedronFree_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsInducedOctahedronFree G ↔ IsInducedOctahedronFree H :=
  ⟨fun h ↦ ⟨fun f ↦ h.false (f.trans e.symm.toEmbedding)⟩,
    fun h ↦ ⟨fun f ↦ h.false (f.trans e.toEmbedding)⟩⟩

/-- Induced-$O_3$-freeness is hereditary for induced subgraphs. -/
theorem IsInducedOctahedronFree.induce {V : Type*} {G : SimpleGraph V}
    (hG : IsInducedOctahedronFree G) (S : Set V) : IsInducedOctahedronFree (G.induce S) :=
  ⟨fun f ↦ hG.false (f.trans (Embedding.induce S))⟩

end OctahedralGraph

/-! ### 5. Concrete Witnesses -/

section Witnesses

/-- Every finite complete graph is clique-Helly. -/
theorem isCliqueHelly_top {V : Type*} [Finite V] : IsCliqueHelly (⊤ : SimpleGraph V) := by
  classical
  have hfin : Fintype V := Fintype.ofFinite V
  rw [isCliqueHelly_iff_forall_finset]
  intro S hSne _
  obtain ⟨q₀, _⟩ := hSne
  have hall : ∀ q ∈ S, q = q₀ := fun q _ ↦ MaxCliqueVertex.ext
    ((q.property.eq_of_subset (by simp) (Finset.subset_univ _)).symm.trans
      (q₀.property.eq_of_subset (by simp) (Finset.subset_univ _)))
  obtain ⟨v, hv⟩ := q₀.nonempty
  exact ⟨v, fun q hq ↦ (hall q hq) ▸ hv⟩

/-- Every finite nonempty complete graph is dismantlable. -/
theorem isDismantlable_top {V : Type*} [Fintype V] [Nonempty V] :
    IsDismantlable (⊤ : SimpleGraph V) :=
  isDismantlable_top_of_nonempty

/-- Positive witness: the triangle $K_3$ is clique-Helly. -/
theorem isCliqueHelly_top_fin_three : IsCliqueHelly (⊤ : SimpleGraph (Fin 3)) :=
  isCliqueHelly_top

/-- Positive witness: the triangle $K_3$ is dismantlable. -/
theorem isDismantlable_top_fin_three : IsDismantlable (⊤ : SimpleGraph (Fin 3)) :=
  isDismantlable_top

private lemma finset_fin4_maximal_clique_cases :
    ∀ q : Finset (Fin 4), q.Nonempty →
      (∀ a ∈ q, ∀ b ∈ q, a ≠ b → (cycleGraph 4).Adj a b) →
      (∀ v : Fin 4, (∀ w ∈ q, v ≠ w → (cycleGraph 4).Adj v w) → v ∈ q) →
      q = {0, 1} ∨ q = {1, 2} ∨ q = {2, 3} ∨ q = {3, 0} := by
  decide

private lemma cycleGraph_four_clique_mem_edges {q : Finset (Fin 4)}
    (hq : IsMaximalClique (cycleGraph 4) q) :
    q = {0, 1} ∨ q = {1, 2} ∨ q = {2, 3} ∨ q = {3, 0} :=
  finset_fin4_maximal_clique_cases q hq.nonempty
    (fun _ ha _ hb ↦ hq.isClique ha hb) (fun _ hv ↦ hq.mem_iff_forall_adj.mpr hv)

/-- Positive witness: the 4-cycle $C_4$ is clique-Helly. -/
theorem isCliqueHelly_cycleGraph_four : IsCliqueHelly (cycleGraph 4) := by
  rw [isCliqueHelly_iff_forall_finset]
  intro S _ hpair
  have hmem : ∀ q ∈ S,
      q.val = {0, 1} ∨ q.val = {1, 2} ∨ q.val = {2, 3} ∨ q.val = {3, 0} :=
    fun q _ ↦ cycleGraph_four_clique_mem_edges q.property
  have hno : ∀ {a b : Finset (Fin 4)}, Disjoint a b →
      ¬ ((∃ q₁ ∈ S, q₁.val = a) ∧ (∃ q₂ ∈ S, q₂.val = b)) := by
    rintro a b hdisj ⟨⟨q₁, hq₁, h1⟩, ⟨q₂, hq₂, h2⟩⟩
    obtain ⟨w, hw₁, hw₂⟩ := hpair q₁ hq₁ q₂ hq₂
    exact Finset.disjoint_left.mp hdisj (h1 ▸ hw₁) (h2 ▸ hw₂)
  have hno_01_23 := hno (by decide : Disjoint ({0, 1} : Finset (Fin 4)) {2, 3})
  have hno_12_30 := hno (by decide : Disjoint ({1, 2} : Finset (Fin 4)) {3, 0})
  by_cases h01 : ∃ q ∈ S, q.val = {0, 1}
  · by_cases h12 : ∃ q ∈ S, q.val = {1, 2}
    · refine ⟨1, fun q hq ↦ ?_⟩
      rcases hmem q hq with h | h | h | h
      · simp [h]
      · simp [h]
      · exact absurd ⟨h01, q, hq, h⟩ hno_01_23
      · exact absurd ⟨h12, q, hq, h⟩ hno_12_30
    · refine ⟨0, fun q hq ↦ ?_⟩
      rcases hmem q hq with h | h | h | h
      · simp [h]
      · exact absurd ⟨q, hq, h⟩ h12
      · exact absurd ⟨h01, q, hq, h⟩ hno_01_23
      · simp [h]
  · by_cases h23 : ∃ q ∈ S, q.val = {2, 3}
    · by_cases h12 : ∃ q ∈ S, q.val = {1, 2}
      · refine ⟨2, fun q hq ↦ ?_⟩
        rcases hmem q hq with h | h | h | h
        · exact absurd ⟨q, hq, h⟩ h01
        · simp [h]
        · simp [h]
        · exact absurd ⟨h12, q, hq, h⟩ hno_12_30
      · refine ⟨3, fun q hq ↦ ?_⟩
        rcases hmem q hq with h | h | h | h
        · exact absurd ⟨q, hq, h⟩ h01
        · exact absurd ⟨q, hq, h⟩ h12
        · simp [h]
        · simp [h]
    · by_cases h12 : ∃ q ∈ S, q.val = {1, 2}
      · refine ⟨1, fun q hq ↦ ?_⟩
        rcases hmem q hq with h | h | h | h
        · exact absurd ⟨q, hq, h⟩ h01
        · simp [h]
        · exact absurd ⟨q, hq, h⟩ h23
        · exact absurd ⟨h12, q, hq, h⟩ hno_12_30
      · refine ⟨0, fun q hq ↦ ?_⟩
        rcases hmem q hq with h | h | h | h
        · exact absurd ⟨q, hq, h⟩ h01
        · exact absurd ⟨q, hq, h⟩ h12
        · exact absurd ⟨q, hq, h⟩ h23
        · simp [h]

/-- Negative witness: the 4-cycle $C_4$ is not dismantlable. -/
theorem not_isDismantlable_cycleGraph_four : ¬ IsDismantlable (cycleGraph 4) := by
  intro hdism
  rw [isDismantlable_iff] at hdism
  rcases hdism with hcard | ⟨x, y, hyx, hdom, _⟩
  · simp at hcard
  · have hadj : (cycleGraph 4).Adj x y := hdom.adj_of_ne hyx.symm
    have hother : (cycleGraph 4).Adj x (x + 1) ∧ (cycleGraph 4).Adj x (x - 1) := by
      fin_cases x <;> exact ⟨by decide, by decide⟩
    have h1 : x + 1 ∈ (cycleGraph 4).closedNeighborSet y :=
      hdom (((cycleGraph 4).mem_closedNeighborSet x (x + 1)).mpr (Or.inr hother.1))
    have h2 : x - 1 ∈ (cycleGraph 4).closedNeighborSet y :=
      hdom (((cycleGraph 4).mem_closedNeighborSet x (x - 1)).mpr (Or.inr hother.2))
    rw [mem_closedNeighborSet] at h1 h2
    fin_cases x <;> fin_cases y <;> revert hyx hadj h1 h2 <;> decide

private lemma octahedralGraph_three_maximal_clique_triple (a b c : Fin 2) :
    IsMaximalClique (octahedralGraph 3) ({(0, a), (1, b), (2, c)} : Finset (Fin 3 × Fin 2)) := by
  rw [IsMaximalClique.iff]
  refine ⟨Finset.insert_nonempty _ _, ?_, fun s hs hsub ↦ ?_⟩
  · intro u hu v hv huv
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | exact absurd rfl huv | simp
  · refine Finset.Subset.antisymm (fun u hu ↦ ?_) hsub
    rcases u with ⟨i, j⟩
    fin_cases i
    · by_contra hna
      have hadj := hs hu (hsub (Finset.mem_insert_self (0, a) _))
        fun h ↦ hna (by simpa [Prod.ext_iff] using h)
      simp at hadj
    · by_contra hnb
      have hadj := hs hu (hsub (Finset.mem_insert_of_mem (Finset.mem_insert_self (1, b) _)))
        fun h ↦ hnb (by simpa [Prod.ext_iff] using h)
      simp at hadj
    · by_contra hnc
      have hadj := hs hu (hsub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self (2, c))))) fun h ↦ hnc (by simpa [Prod.ext_iff] using h)
      simp at hadj

/-- Negative witness: the 3-octahedron graph $O_3$ is not clique-Helly. -/
theorem not_isCliqueHelly_octahedralGraph_three : ¬ IsCliqueHelly (octahedralGraph 3) := by
  rw [isCliqueHelly_iff_forall_finset]
  intro hHelly
  let q₁ : MaxCliqueVertex (octahedralGraph 3) :=
    ⟨{(0, 0), (1, 0), (2, 1)}, octahedralGraph_three_maximal_clique_triple 0 0 1⟩
  let q₂ : MaxCliqueVertex (octahedralGraph 3) :=
    ⟨{(0, 0), (1, 1), (2, 0)}, octahedralGraph_three_maximal_clique_triple 0 1 0⟩
  let q₃ : MaxCliqueVertex (octahedralGraph 3) :=
    ⟨{(0, 1), (1, 0), (2, 0)}, octahedralGraph_three_maximal_clique_triple 1 0 0⟩
  have hS : ∀ p₁ ∈ ({q₁, q₂, q₃} : Finset (MaxCliqueVertex (octahedralGraph 3))),
      ∀ p₂ ∈ ({q₁, q₂, q₃} : Finset (MaxCliqueVertex (octahedralGraph 3))),
      ∃ w : Fin 3 × Fin 2, w ∈ p₁.val ∧ w ∈ p₂.val := by
    intro p₁ hp₁ p₂ hp₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp₁ hp₂
    rcases hp₁ with rfl | rfl | rfl <;> rcases hp₂ with rfl | rfl | rfl
    · exact ⟨(0, 0), by simp [q₁], by simp [q₁]⟩
    · exact ⟨(0, 0), by simp [q₁], by simp [q₂]⟩
    · exact ⟨(1, 0), by simp [q₁], by simp [q₃]⟩
    · exact ⟨(0, 0), by simp [q₂], by simp [q₁]⟩
    · exact ⟨(0, 0), by simp [q₂], by simp [q₂]⟩
    · exact ⟨(2, 0), by simp [q₂], by simp [q₃]⟩
    · exact ⟨(1, 0), by simp [q₃], by simp [q₁]⟩
    · exact ⟨(2, 0), by simp [q₃], by simp [q₂]⟩
    · exact ⟨(0, 1), by simp [q₃], by simp [q₃]⟩
  obtain ⟨v, hv⟩ := hHelly {q₁, q₂, q₃} (Finset.insert_nonempty _ _) hS
  have hv₁ : v ∈ q₁.val := hv q₁ (by simp)
  have hv₂ : v ∈ q₂.val := hv q₂ (by simp)
  have hv₃ : v ∈ q₃.val := hv q₃ (by simp)
  rcases v with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [q₁, q₂, q₃] at hv₁ hv₂ hv₃

end Witnesses

end PaperLib.SimpleGraph

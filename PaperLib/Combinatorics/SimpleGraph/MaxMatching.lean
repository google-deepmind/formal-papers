module

public import PaperLib.Combinatorics.SimpleGraph.CliqueCover
public import PaperLib.Combinatorics.SimpleGraph.MatchingNumber
public import PaperLib.Combinatorics.StructuralDecomposition.Twin
public import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# Maximum Matchings, Triangle-Free Clique-Cover Duality, and False-Twin Colorings

This module develops maximum matchings and the matching number `ν(G)` of simple graphs
`SimpleGraph V` (factored onto the canonical `SimpleGraph.matchingNumber` from
`PaperLib.Combinatorics.SimpleGraph.MatchingNumber`), proves the universal matching-induced
clique-cover bound and exact triangle-free duality `θ(G) + ν(G) = |V|`, and establishes
Grundy-monotone normalization of proper complement colorings along false-twin partitions on finite
linearly ordered vertex types:

1. **Maximum matchings and matching number (`def:sg_max_matching`, `prop:sg_max_matching_basic`)**:
   - `SimpleGraph.MaxMatching.IsMaxMatching`: matchings `M : G.Subgraph` maximizing
     `M.edgeSet.ncard`.
   - `SimpleGraph.MaxMatching.matchingNumber`: defined directly as the canonical
     `SimpleGraph.matchingNumber G : ℕ` (preserving the subgraph-supremum characterization
     `matchingNumber_def` and bridge `matchingNumber_eq`), with
     `matchingNumber (⊥ : SimpleGraph V) = 0` and isomorphism invariance
     `SimpleGraph.MaxMatching.matchingNumber_eq_of_iso` on arbitrary vertex types.
   - Finite graph identities and attainment: `2 * M.edgeSet.ncard = M.verts.ncard`,
     `2 * matchingNumber G ≤ Fintype.card V`, attainment of `matchingNumber G` by a maximum
     matching, equivalence `IsMaxMatching M ↔ M.IsMatching ∧ M.edgeSet.ncard = matchingNumber G`,
     perfect-matching optimality, and subgraph monotonicity
     `SimpleGraph.MaxMatching.matchingNumber_mono`.
2. **Matching-induced clique covers and triangle-free duality
   (`thm:sg_triangle_free_clique_cover_matching`)**:
   - Every matching `M` on `[Fintype V]` partitions `V` into `M.edgeSet.ncard` matched edges and
     `Fintype.card V - 2 * M.edgeSet.ncard` unmatched singletons, giving
     `G.IsCliqueCoverable (Fintype.card V - M.edgeSet.ncard)` and
     `G.cliqueCoverNumber ≤ (Fintype.card V - matchingNumber G : ℕ)`.
   - When `G.CliqueFree 3`, every clique in a `k`-clique partition has size at most `2`, yielding a
     matching of size equal to the number of `2`-element cliques and proving the exact duality
     `G.cliqueCoverNumber = (Fintype.card V - matchingNumber G : ℕ)` and
     `G.cliqueCoverNumber.toNat + matchingNumber G = Fintype.card V`.
3. **False-twin partitions and Grundy-monotone complement colorings
   (`def:sg_false_twin_partition`, `prop:sg_false_twin_partition_aut_swap`,
   `thm:sg_false_twin_monotone_coloring`)**:
   - `SimpleGraph.MaxMatching.IsFalseTwinPartition`: labelings `π : V → L` whose fibers consist
     pairwise of false twins in `G`.
   - Cross-swap of edges across false twins (`SimpleGraph.MaxMatching.adj_cross_of_isFalseTwin`) and
     automorphisms from fiber-preserving permutations
     (`SimpleGraph.MaxMatching.IsFalseTwinPartition.isoOfFiberEquiv`).
   - `SimpleGraph.MaxMatching.IsFalseTwinPartition.exists_monotone_grundy_compl_coloring`: on
     `[Fintype V] [LinearOrder V]`, every `k`-clique-coverable graph `G` with false-twin partition
     `π` admits a proper coloring `c : Gᶜ.Coloring (Fin k)` that is both strictly monotone on every
     `π`-fiber and Grundy downward complete.
4. **Concrete `[Nontrivial]` witnesses (`prop:sg_max_matching_witnesses`)**:
   - Positive triangle-free duality witness on `pathGraph 4` (`ν(P₄) = 2`, `θ(P₄) = 2 = 4 - 2`).
   - Sharpness counterexample on `(⊤ : SimpleGraph (Fin 3))` (`K₃`: `¬ K₃.CliqueFree 3`,
     `ν(K₃) = 1`, `θ(K₃) = 1 < 3 - 1 = 2`).
   - Nontrivial two-fiber false-twin partition and Grundy-monotone complement coloring on
     `cycleGraph 4`.

## Main declarations

* `SimpleGraph.MaxMatching.IsMaxMatching`, `SimpleGraph.MaxMatching.matchingNumber`,
  `SimpleGraph.MaxMatching.matchingNumber_eq`
* `SimpleGraph.MaxMatching.two_mul_ncard_edgeSet_eq_ncard_verts`,
  `SimpleGraph.MaxMatching.exists_isMatching_ncard_edgeSet_eq_matchingNumber`,
  `SimpleGraph.MaxMatching.exists_isMaxMatching`,
  `SimpleGraph.MaxMatching.isMaxMatching_iff_ncard_edgeSet_eq_matchingNumber`,
  `SimpleGraph.MaxMatching.matchingNumber_mono`,
  `SimpleGraph.MaxMatching.matchingNumber_eq_of_iso`
* `SimpleGraph.MaxMatching.isCliqueCoverable_card_sub_of_isMatching`,
  `SimpleGraph.MaxMatching.isCliqueCoverable_card_sub_matchingNumber`,
  `SimpleGraph.MaxMatching.cliqueCoverNumber_le_card_sub_matchingNumber`,
  `SimpleGraph.MaxMatching.card_sub_matchingNumber_le_of_isCliqueCoverable`,
  `SimpleGraph.MaxMatching.cliqueCoverNumber_eq_card_sub_matchingNumber`,
  `SimpleGraph.MaxMatching.toNat_cliqueCoverNumber_add_matchingNumber`
* `SimpleGraph.MaxMatching.IsFalseTwinPartition`,
  `SimpleGraph.MaxMatching.adj_cross_of_isFalseTwin`,
  `SimpleGraph.MaxMatching.IsFalseTwinPartition.isoOfFiberEquiv`,
  `SimpleGraph.MaxMatching.IsFalseTwinPartition.exists_monotone_grundy_compl_coloring`
* `SimpleGraph.MaxMatching.matchingNumber_pathGraph_four`,
  `SimpleGraph.MaxMatching.cliqueCoverNumber_pathGraph_four`,
  `SimpleGraph.MaxMatching.cliqueCoverNumber_lt_card_sub_matchingNumber_top_fin_three`,
  `SimpleGraph.MaxMatching.isFalseTwinPartition_cycleGraph_four`

## References

* Chaoyi Chen, Qing Xu, Mengchi Cai, Jiawei Wang, Biao Xu, et al., *A Graph-based Conflict-free
  Cooperation Method for Intelligent Electric Vehicles at Unsignalized Intersections*,
  arXiv:2103.14290 (2021) (source licensed under CC BY 4.0).
-/

public section

open SimpleGraph
open PaperLib.SimpleGraph (IsCliqueCoverable isCliqueCoverable_iff cliqueCoverNumber
  cliqueCoverNumber_def cliqueCoverNumber_le_iff_isCliqueCoverable
  cliqueCoverNumber_ne_top_of_finite isCliqueCoverable_toNat_cliqueCoverNumber)

namespace SimpleGraph.MaxMatching

/-! ### 1. Maximum Matchings and Matching Number -/

section MaxMatching

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A subgraph `M` of `G` is a *maximum matching* if `M` is a matching of `G` whose edge-set
cardinality `M.edgeSet.ncard` is at least that of every matching `M'` of `G`. -/
@[expose] def IsMaxMatching (M : G.Subgraph) : Prop :=
  M.IsMatching ∧ ∀ M' : G.Subgraph, M'.IsMatching → M'.edgeSet.ncard ≤ M.edgeSet.ncard

/-- Definitional expansion of `SimpleGraph.MaxMatching.IsMaxMatching`. -/
lemma isMaxMatching_def (M : G.Subgraph) :
    IsMaxMatching M =
      (M.IsMatching ∧ ∀ M' : G.Subgraph, M'.IsMatching → M'.edgeSet.ncard ≤ M.edgeSet.ncard) := rfl

/-- Logical characterization of `SimpleGraph.MaxMatching.IsMaxMatching`. -/
@[grind =]
theorem isMaxMatching_iff {M : G.Subgraph} :
    IsMaxMatching M ↔
      M.IsMatching ∧ ∀ M' : G.Subgraph, M'.IsMatching → M'.edgeSet.ncard ≤ M.edgeSet.ncard :=
  Iff.rfl

/-- Every maximum matching of `G` is a matching of `G`. -/
theorem IsMaxMatching.isMatching {M : G.Subgraph} (hM : IsMaxMatching M) : M.IsMatching := hM.1

/-- A maximum matching of `G` has edge-set `ncard` at least that of any matching of `G`. -/
theorem IsMaxMatching.ncard_edgeSet_le {M M' : G.Subgraph} (hM : IsMaxMatching M)
    (hM' : M'.IsMatching) : M'.edgeSet.ncard ≤ M.edgeSet.ncard :=
  hM.2 M' hM'

/-- The empty subgraph `⊥` is a matching of every simple graph `G`. -/
@[simp]
theorem isMatching_bot (G : SimpleGraph V) : (⊥ : G.Subgraph).IsMatching := fun _ hv ↦ hv.elim

/-- The *matching number* `ν(G)` of a simple graph `G`, factored directly onto the canonical
`SimpleGraph.matchingNumber`. -/
@[expose] noncomputable def matchingNumber (G : SimpleGraph V) : ℕ :=
  SimpleGraph.matchingNumber G

/-- `SimpleGraph.MaxMatching.matchingNumber` agrees definitionally with
`SimpleGraph.matchingNumber`. -/
theorem matchingNumber_eq (G : SimpleGraph V) :
    matchingNumber G = SimpleGraph.matchingNumber G :=
  rfl

/-- Definitional characterization of `SimpleGraph.MaxMatching.matchingNumber` as the supremum of
`M.edgeSet.ncard` over all matchings `M : G.Subgraph`. -/
lemma matchingNumber_def (G : SimpleGraph V) :
    matchingNumber G = sSup {k : ℕ | ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = k} := by
  rw [matchingNumber_eq, SimpleGraph.matchingNumber_def]
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq]
  rw [cliqueUnion_two_isContained_iff_exists_isMatching]
  constructor
  · rintro ⟨M, hM, -, hcard⟩
    refine ⟨M, hM, ?_⟩
    rw [← M.image_coe_edgeSet_coe,
      Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective), hcard]
  · rintro ⟨M, hM, hcard⟩
    by_cases hfin : M.edgeSet.Finite
    · have hverts_fin : M.verts.Finite := by
        rw [hM.verts_eq_biUnion_edgeSet]
        refine hfin.biUnion fun e _ ↦ ?_
        induction e using Sym2.ind with | _ a b =>
        have hsub : (s(a, b) : Set V) = {a, b} := by ext x; simp
        rw [hsub]
        exact (Set.finite_singleton b).insert a
      refine ⟨M, hM, hverts_fin, ?_⟩
      rw [← M.image_coe_edgeSet_coe,
        Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)] at hcard
      exact hcard
    · have hk0 : k = 0 := by rw [← hcard, Set.Infinite.ncard hfin]
      subst hk0
      exact ⟨⊥, isMatching_bot G, Set.finite_empty, by simp⟩

/-- On the edgeless graph `⊥`, the matching number is `0`. -/
@[simp]
theorem matchingNumber_bot : matchingNumber (⊥ : SimpleGraph V) = 0 :=
  SimpleGraph.matchingNumber_bot V

private lemma ncard_edgeSet_map_iso (e : G ≃g H) (M : G.Subgraph) :
    (M.map e.toHom).edgeSet.ncard = M.edgeSet.ncard := by
  have himg : (M.map e.toHom).edgeSet = Sym2.map e '' M.edgeSet := by
    ext s
    induction s using Sym2.ind with
    | _ x y =>
      simp only [Subgraph.mem_edgeSet, Subgraph.map_adj, Set.mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨u, v, huv, rfl, rfl⟩
        exact ⟨s(u, v), huv, rfl⟩
      · rintro ⟨t, ht, hEq⟩
        induction t using Sym2.ind with
        | _ u v =>
          change s(e u, e v) = s(x, y) at hEq
          rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨u, v, ht, rfl, rfl⟩
          · exact ⟨v, u, ht.symm, rfl, rfl⟩
  rw [himg, Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)]

/-- Graph isomorphisms preserve and reflect maximum matchings on arbitrary vertex types. -/
@[simp]
theorem isMaxMatching_map (e : G ≃g H) {M : G.Subgraph} :
    IsMaxMatching (M.map e.toHom) ↔ IsMaxMatching M := by
  simp only [isMaxMatching_iff, Subgraph.Iso.isMatching_map, ncard_edgeSet_map_iso]
  refine ⟨fun ⟨hM, hmax⟩ ↦ ⟨hM, fun M' hM' ↦ ?_⟩, fun ⟨hM, hmax⟩ ↦ ⟨hM, fun M' hM' ↦ ?_⟩⟩
  · rw [← ncard_edgeSet_map_iso e M']
    exact hmax (M'.map e.toHom) ((Subgraph.Iso.isMatching_map e).mpr hM')
  · have hpull := hmax (M'.map e.symm.toHom) ((Subgraph.Iso.isMatching_map e.symm).mpr hM')
    rwa [ncard_edgeSet_map_iso e.symm M'] at hpull

/-- Graph isomorphisms preserve the matching number on arbitrary vertex types. -/
theorem matchingNumber_eq_of_iso (e : G ≃g H) : matchingNumber G = matchingNumber H :=
  e.matchingNumber_eq

/-- Double-counting identity for finite matchings: twice the number of edges in a matching `M`
equals the number of vertices saturated by `M`. -/
theorem two_mul_ncard_edgeSet_eq_ncard_verts [Finite V] {M : G.Subgraph}
    (hM : M.IsMatching) : 2 * M.edgeSet.ncard = M.verts.ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let D : Finset (V × V) := (Finset.univ ×ˢ Finset.univ).filter fun p ↦ M.Adj p.1 p.2
  let Vm : Finset V := M.verts.toFinite.toFinset
  let Em : Finset (Sym2 V) := M.edgeSet.toFinite.toFinset
  have hD_fst : D.card = Vm.card := by
    have hmap : ∀ p ∈ D, p.1 ∈ Vm := fun p hp ↦
      M.verts.toFinite.mem_toFinset.mpr (M.edge_vert (Finset.mem_filter.mp hp).2)
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    have hfib : ∀ u ∈ Vm, (D.filter fun p ↦ p.1 = u).card = 1 := fun u hu ↦ by
      obtain ⟨w, hAdj, hUniq⟩ := hM (M.verts.toFinite.mem_toFinset.mp hu)
      rw [Finset.card_eq_one]
      refine ⟨(u, w), ?_⟩
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_singleton, Prod.mk.injEq, D]
      refine ⟨fun ⟨hab, hau⟩ ↦ ⟨hau, hUniq b (hau ▸ hab)⟩, ?_⟩
      rintro ⟨rfl, rfl⟩
      exact ⟨hAdj, rfl⟩
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_one]
  have hD_sym : D.card = 2 * Em.card := by
    have hmap : ∀ p ∈ D, s(p.1, p.2) ∈ Em := fun p hp ↦
      M.edgeSet.toFinite.mem_toFinset.mpr (Finset.mem_filter.mp hp).2
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    have hfib : ∀ e ∈ Em, (D.filter fun p ↦ s(p.1, p.2) = e).card = 2 := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : M.Adj u v := M.edgeSet.toFinite.mem_toFinset.mp he
        have hne : u ≠ v := (M.adj_sub huv).ne
        have hEq : (D.filter fun p ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Sym2.eq_iff,
            Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, D]
          refine ⟨fun ⟨_, h⟩ ↦ h, ?_⟩
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨huv, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨huv.symm, Or.inr ⟨rfl, rfl⟩⟩
        rw [hEq, Finset.card_pair (fun h ↦ hne (Prod.mk.inj h).1)]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  have hVm : M.verts.ncard = Vm.card := Set.ncard_eq_toFinset_card M.verts M.verts.toFinite
  have hEm : M.edgeSet.ncard = Em.card := Set.ncard_eq_toFinset_card M.edgeSet M.edgeSet.toFinite
  omega

/-- Every matching `M` of a finite graph satisfies `2 * M.edgeSet.ncard ≤ Fintype.card V`. -/
theorem two_mul_ncard_edgeSet_le_card [Fintype V] {M : G.Subgraph}
    (hM : M.IsMatching) : 2 * M.edgeSet.ncard ≤ Fintype.card V := by
  rw [two_mul_ncard_edgeSet_eq_ncard_verts hM]
  exact (Set.ncard_le_ncard (Set.subset_univ M.verts)).trans_eq
    ((Set.ncard_univ V).trans (Nat.card_eq_fintype_card (α := V)))

/-- On a finite vertex type, every matching has at most `matchingNumber G` edges. -/
theorem ncard_edgeSet_le_matchingNumber [Finite V] {M : G.Subgraph}
    (hM : M.IsMatching) : M.edgeSet.ncard ≤ matchingNumber G := by
  rw [matchingNumber_eq, ← M.image_coe_edgeSet_coe,
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  exact hM.ncard_coe_edgeSet_le_matchingNumber

/-- Twice the matching number of a finite graph is at most `Fintype.card V`. -/
theorem two_mul_matchingNumber_le_card [Fintype V] (G : SimpleGraph V) :
    2 * matchingNumber G ≤ Fintype.card V := by
  simpa [matchingNumber_eq, Nat.card_eq_fintype_card] using G.matchingNumber_le_card_div_two

/-- Every finite simple graph `G` admits a matching whose edge set has cardinality
`matchingNumber G`. -/
theorem exists_isMatching_ncard_edgeSet_eq_matchingNumber [Finite V] (G : SimpleGraph V) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = matchingNumber G := by
  obtain ⟨M, hM, -, hcard⟩ :=
    cliqueUnion_two_isContained_iff_exists_isMatching.mp
      (cliqueUnion_two_isContained_matchingNumber G)
  refine ⟨M, hM, ?_⟩
  rw [← M.image_coe_edgeSet_coe,
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective), hcard,
    matchingNumber_eq]

/-- Every finite simple graph `G` admits a maximum matching. -/
theorem exists_isMaxMatching [Finite V] (G : SimpleGraph V) :
    ∃ M : G.Subgraph, IsMaxMatching M := by
  obtain ⟨M, hM, hEq⟩ := exists_isMatching_ncard_edgeSet_eq_matchingNumber G
  exact ⟨M, hM, fun _ hM' ↦ hEq ▸ ncard_edgeSet_le_matchingNumber hM'⟩

/-- On a finite vertex type, a subgraph `M` is a maximum matching of `G` if and only if `M` is a
matching of `G` and `M.edgeSet.ncard = matchingNumber G`. -/
theorem isMaxMatching_iff_ncard_edgeSet_eq_matchingNumber [Finite V] {M : G.Subgraph} :
    IsMaxMatching M ↔ M.IsMatching ∧ M.edgeSet.ncard = matchingNumber G := by
  refine ⟨fun hM ↦ ⟨hM.isMatching, le_antisymm (ncard_edgeSet_le_matchingNumber hM.isMatching) ?_⟩,
    fun ⟨hM, hEq⟩ ↦ ⟨hM, fun _ hM' ↦ hEq ▸ ncard_edgeSet_le_matchingNumber hM'⟩⟩
  obtain ⟨M₀, hM₀, hEq₀⟩ := exists_isMatching_ncard_edgeSet_eq_matchingNumber G
  exact hEq₀ ▸ hM.ncard_edgeSet_le hM₀

/-- The edge-set cardinality of any maximum matching on a finite vertex type equals
`matchingNumber G`. -/
theorem IsMaxMatching.ncard_edgeSet_eq_matchingNumber [Finite V] {M : G.Subgraph}
    (hM : IsMaxMatching M) : M.edgeSet.ncard = matchingNumber G :=
  (isMaxMatching_iff_ncard_edgeSet_eq_matchingNumber.mp hM).2

/-- Every perfect matching on a finite vertex type is a maximum matching. -/
theorem isMaxMatching_of_isPerfectMatching [Finite V] {M : G.Subgraph}
    (hM : M.IsPerfectMatching) : IsMaxMatching M := by
  let _ : Fintype V := Fintype.ofFinite V
  refine ⟨hM.1, fun M' hM' ↦ ?_⟩
  have h1 : 2 * M.edgeSet.ncard = Fintype.card V := by
    rw [two_mul_ncard_edgeSet_eq_ncard_verts hM.1, hM.2.verts_eq_univ, Set.ncard_univ,
      Nat.card_eq_fintype_card]
  have h2 := two_mul_ncard_edgeSet_le_card hM'
  omega

/-- If `G` admits a perfect matching on `[Fintype V]`, then `2 * matchingNumber G = Fintype.card V`.
-/
theorem two_mul_matchingNumber_eq_card_of_isPerfectMatching [Fintype V] {M : G.Subgraph}
    (hM : M.IsPerfectMatching) : 2 * matchingNumber G = Fintype.card V := by
  rw [← (isMaxMatching_of_isPerfectMatching hM).ncard_edgeSet_eq_matchingNumber,
    two_mul_ncard_edgeSet_eq_ncard_verts hM.1, hM.2.verts_eq_univ, Set.ncard_univ,
    Nat.card_eq_fintype_card]

/-- Monotonicity of the matching number under subgraph inclusion `G₁ ≤ G₂` on a finite vertex type.
-/
theorem matchingNumber_mono [Finite V] {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    matchingNumber G₁ ≤ matchingNumber G₂ := by
  obtain ⟨M, hM, hEq⟩ := exists_isMatching_ncard_edgeSet_eq_matchingNumber G₁
  let M' : G₂.Subgraph := M.map (Hom.ofLE h)
  have hM' : M'.IsMatching := hM.map_ofLE h
  have hedge : M'.edgeSet = M.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ u v => simp [M']
  rw [← hEq, ← hedge]
  exact ncard_edgeSet_le_matchingNumber hM'

end MaxMatching

/-! ### 2. Matching-Induced Clique Covers and Exact Triangle-Free Duality -/

section CliqueCoverDuality

variable {V : Type*} [Fintype V]

/-- Every matching `M` of `G` on `[Fintype V]` induces a clique cover of `G` with
`Fintype.card V - M.edgeSet.ncard` cliques, consisting of the `M.edgeSet.ncard` matched pairs and
the `Fintype.card V - 2 * M.edgeSet.ncard` unmatched singleton vertices. -/
theorem isCliqueCoverable_card_sub_of_isMatching {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) : IsCliqueCoverable G (Fintype.card V - M.edgeSet.ncard) := by
  classical
  let E : Finset (Sym2 V) := M.edgeSet.toFinite.toFinset
  let U : Finset V := Finset.univ.filter fun v ↦ v ∉ M.verts
  have hE : E.card = M.edgeSet.ncard :=
    (Set.ncard_eq_toFinset_card M.edgeSet M.edgeSet.toFinite).symm
  have hV : (Finset.univ.filter fun v ↦ v ∈ M.verts).card = 2 * M.edgeSet.ncard := by
    have hnc : M.verts.ncard = (Finset.univ.filter fun v ↦ v ∈ M.verts).card := by
      rw [Set.ncard_eq_toFinset_card M.verts M.verts.toFinite]
      congr 1; ext v; simp
    have h2 := two_mul_ncard_edgeSet_eq_ncard_verts hM
    omega
  have hpart : (Finset.univ.filter fun v ↦ v ∈ M.verts).card + U.card = Fintype.card V := by
    simpa only [Finset.card_univ] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
        (p := fun v ↦ v ∈ M.verts)
  have hcard_sum : Fintype.card (↥E ⊕ ↥U) = Fintype.card V - M.edgeSet.ncard := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    omega
  let eFin : (↥E ⊕ ↥U) ≃ Fin (Fintype.card V - M.edgeSet.ncard) :=
    Fintype.equivFinOfCardEq hcard_sum
  let f : V → ↥E ⊕ ↥U := fun v ↦
    if hv : v ∈ M.verts then
      Sum.inl ⟨s(v, (hM hv).choose), M.edgeSet.toFinite.mem_toFinset.mpr (hM hv).choose_spec.1⟩
    else
      Sum.inr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
  rw [isCliqueCoverable_iff]
  refine ⟨Coloring.mk (eFin ∘ f) ?_⟩
  intro x y hxy heq
  have hf : f x = f y := eFin.injective heq
  rcases hxy with ⟨hne, hnadj⟩
  by_cases hx : x ∈ M.verts <;> by_cases hy : y ∈ M.verts <;>
    simp only [f, hx, hy, ↓reduceDIte] at hf
  · injection hf with hsub
    have hsym : s(x, (hM hx).choose) = s(y, (hM hy).choose) := congrArg Subtype.val hsub
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨rfl, -⟩ | ⟨-, hchoose⟩
    · exact hne rfl
    · have hadj : M.Adj x y := hchoose ▸ (hM hx).choose_spec.1
      exact hnadj (M.adj_sub hadj)
  · cases hf
  · cases hf
  · injection hf with hsub
    exact hne (congrArg Subtype.val hsub)

/-- Every finite simple graph `G` is clique-coverable by `Fintype.card V - matchingNumber G`
cliques. -/
theorem isCliqueCoverable_card_sub_matchingNumber (G : SimpleGraph V) :
    IsCliqueCoverable G (Fintype.card V - matchingNumber G) := by
  obtain ⟨M, hM, hEq⟩ := exists_isMatching_ncard_edgeSet_eq_matchingNumber G
  rw [← hEq]
  exact isCliqueCoverable_card_sub_of_isMatching hM

/-- For every finite simple graph `G`, `G.cliqueCoverNumber ≤ Fintype.card V - matchingNumber G`.
-/
theorem cliqueCoverNumber_le_card_sub_matchingNumber (G : SimpleGraph V) :
    cliqueCoverNumber G ≤ (Fintype.card V - matchingNumber G : ℕ) :=
  cliqueCoverNumber_le_iff_isCliqueCoverable.mpr (isCliqueCoverable_card_sub_matchingNumber G)

/-- Natural-number form of the matching upper bound on the clique cover number:
`G.cliqueCoverNumber.toNat ≤ Fintype.card V - matchingNumber G`. -/
theorem toNat_cliqueCoverNumber_le_card_sub_matchingNumber (G : SimpleGraph V) :
    (cliqueCoverNumber G).toNat ≤ Fintype.card V - matchingNumber G := by
  have hle := cliqueCoverNumber_le_card_sub_matchingNumber G
  rw [← ENat.natCast_toNat (cliqueCoverNumber_ne_top_of_finite G)] at hle
  exact Nat.cast_le.mp hle

/-- Triangle-free clique-cover lower bound: if `G` is triangle-free (`G.CliqueFree 3`) and
`k`-clique-coverable, then `Fintype.card V - matchingNumber G ≤ k`. -/
theorem card_sub_matchingNumber_le_of_isCliqueCoverable {G : SimpleGraph V}
    (hcf : G.CliqueFree 3) {k : ℕ} (hc : IsCliqueCoverable G k) :
    Fintype.card V - matchingNumber G ≤ k := by
  classical
  obtain ⟨c⟩ := isCliqueCoverable_iff.mp hc
  let F : Fin k → Finset V := fun i ↦ Finset.univ.filter fun v ↦ c v = i
  have hF_clique : ∀ i : Fin k, G.IsClique (F i : Set V) := by
    intro i x hx y hy hne
    have hcx : c x = i := (Finset.mem_filter.mp hx).2
    have hcy : c y = i := (Finset.mem_filter.mp hy).2
    by_contra hnadj
    exact c.valid ⟨hne, hnadj⟩ (hcx.trans hcy.symm)
  have hF_le_two : ∀ i : Fin k, (F i).card ≤ 2 := by
    intro i
    by_contra! hlt
    obtain ⟨t, htF, htcard⟩ := Finset.exists_subset_card_eq hlt
    exact hcf t ⟨(hF_clique i).subset (Finset.coe_subset.mpr htF), htcard⟩
  let P : Finset (Fin k) := Finset.univ.filter fun i ↦ (F i).card = 2
  have hV_sum : Fintype.card V = ∑ i : Fin k, (F i).card := by
    rw [← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  have hterm_le : ∀ i : Fin k, (F i).card ≤ 1 + if i ∈ P then 1 else 0 := by
    intro i
    have hle := hF_le_two i
    by_cases hi : i ∈ P
    · simp only [hi, ↓reduceIte]
      omega
    · have hne2 : (F i).card ≠ 2 := fun h2 ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h2⟩)
      simp only [hi, ↓reduceIte, add_zero]
      omega
  have hV_le : Fintype.card V ≤ k + P.card := by
    calc Fintype.card V = ∑ i : Fin k, (F i).card := hV_sum
      _ ≤ ∑ i : Fin k, (1 + if i ∈ P then 1 else 0) :=
          Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = k + P.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one, Finset.sum_boole, Nat.cast_id]
          have hP_filt : (Finset.univ.filter fun i ↦ i ∈ P) = P := by
            ext i; simp
          rw [hP_filt]
  let M : G.Subgraph :=
    { verts := {v : V | (F (c v)).card = 2}
      Adj := fun u v ↦ u ≠ v ∧ c u = c v ∧ (F (c u)).card = 2
      adj_sub := fun {u v} ⟨hne, hcv, _⟩ ↦
        hF_clique (c u) (Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hcv.symm⟩) hne
      edge_vert := fun {_ _} h ↦ h.2.2
      symm := ⟨fun _ _ ⟨hne, hcv, hcard⟩ ↦ ⟨hne.symm, hcv.symm, hcv ▸ hcard⟩⟩ }
  have hM : M.IsMatching := by
    intro v hv
    have hv2 : (F (c v)).card = 2 := hv
    obtain ⟨a, b, hab, hFab⟩ := Finset.card_eq_two.mp hv2
    have hv_mem : v ∈ F (c v) := Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩
    rw [hFab, Finset.mem_insert, Finset.mem_singleton] at hv_mem
    rcases hv_mem with rfl | rfl
    · refine ⟨b, ⟨hab, ?_, hv2⟩, fun y ⟨hvy, hcy, _⟩ ↦ ?_⟩
      · have hb : b ∈ F (c v) := by rw [hFab]; simp
        exact (Finset.mem_filter.mp hb).2.symm
      · have hy : y ∈ F (c v) := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hcy.symm⟩
        rw [hFab, Finset.mem_insert, Finset.mem_singleton] at hy
        exact hy.resolve_left hvy.symm
    · refine ⟨a, ⟨hab.symm, ?_, hv2⟩, fun y ⟨hvy, hcy, _⟩ ↦ ?_⟩
      · have ha : a ∈ F (c v) := by rw [hFab]; simp
        exact (Finset.mem_filter.mp ha).2.symm
      · have hy : y ∈ F (c v) := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hcy.symm⟩
        rw [hFab, Finset.mem_insert, Finset.mem_singleton] at hy
        exact hy.resolve_right hvy.symm
  have hverts_eq : M.verts.toFinite.toFinset = P.biUnion F := by
    ext v
    simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, P, F]
    change (F (c v)).card = 2 ↔ _
    exact ⟨fun h ↦ ⟨c v, h, rfl⟩, fun ⟨i, hi, hci⟩ ↦ hci.symm ▸ hi⟩
  have hdisj : (P : Set (Fin k)).PairwiseDisjoint F := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun v hvi hvj ↦ hij ?_
    exact (Finset.mem_filter.mp hvi).2.symm.trans (Finset.mem_filter.mp hvj).2
  have hverts_card : M.verts.ncard = 2 * P.card := by
    rw [Set.ncard_eq_toFinset_card M.verts M.verts.toFinite, hverts_eq, Finset.card_biUnion hdisj]
    have hsum2 : ∀ i ∈ P, (F i).card = 2 := fun i hi ↦ (Finset.mem_filter.mp hi).2
    rw [Finset.sum_congr rfl hsum2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hP_eq : P.card = M.edgeSet.ncard := by
    have h2 := two_mul_ncard_edgeSet_eq_ncard_verts hM
    omega
  have hP_le : P.card ≤ matchingNumber G := hP_eq ▸ ncard_edgeSet_le_matchingNumber hM
  omega

/-- Exact clique-cover / matching duality for finite triangle-free graphs (`ℕ∞`-valued): if
`G.CliqueFree 3`, then `G.cliqueCoverNumber = Fintype.card V - matchingNumber G`. -/
theorem cliqueCoverNumber_eq_card_sub_matchingNumber {G : SimpleGraph V}
    (hcf : G.CliqueFree 3) :
    cliqueCoverNumber G = (Fintype.card V - matchingNumber G : ℕ) := by
  refine le_antisymm (cliqueCoverNumber_le_card_sub_matchingNumber G) ?_
  rw [← ENat.natCast_toNat (cliqueCoverNumber_ne_top_of_finite G), Nat.cast_le]
  exact card_sub_matchingNumber_le_of_isCliqueCoverable hcf
    (isCliqueCoverable_toNat_cliqueCoverNumber G)

/-- Exact `ENat.toNat` clique-cover / matching duality for finite triangle-free graphs: if
`G.CliqueFree 3`, then `G.cliqueCoverNumber.toNat = Fintype.card V - matchingNumber G`. -/
theorem toNat_cliqueCoverNumber_eq_card_sub_matchingNumber {G : SimpleGraph V}
    (hcf : G.CliqueFree 3) :
    (cliqueCoverNumber G).toNat = Fintype.card V - matchingNumber G := by
  rw [cliqueCoverNumber_eq_card_sub_matchingNumber hcf, ENat.toNat_natCast]

/-- Gallai-type additive identity for finite triangle-free graphs:
`G.cliqueCoverNumber.toNat + matchingNumber G = Fintype.card V`. -/
theorem toNat_cliqueCoverNumber_add_matchingNumber {G : SimpleGraph V}
    (hcf : G.CliqueFree 3) :
    (cliqueCoverNumber G).toNat + matchingNumber G = Fintype.card V := by
  rw [toNat_cliqueCoverNumber_eq_card_sub_matchingNumber hcf]
  have hle := two_mul_matchingNumber_le_card G
  omega

end CliqueCoverDuality

/-! ### 3. False-Twin Partitions and Grundy-Monotone Complement Colorings -/

section FalseTwinPartition

variable {V L : Type*}

/-- A labeling `π : V → L` is a *false-twin partition* of `G` if any two distinct vertices sharing
the same `π`-label are false twins in `G`. -/
@[expose] def IsFalseTwinPartition (G : SimpleGraph V) (π : V → L) : Prop :=
  ∀ ⦃u v : V⦄, π u = π v → u ≠ v → G.IsFalseTwin u v

/-- Definitional expansion of `SimpleGraph.MaxMatching.IsFalseTwinPartition`. -/
lemma isFalseTwinPartition_def (G : SimpleGraph V) (π : V → L) :
    IsFalseTwinPartition G π = (∀ ⦃u v : V⦄, π u = π v → u ≠ v → G.IsFalseTwin u v) := rfl

/-- Logical characterization of `SimpleGraph.MaxMatching.IsFalseTwinPartition`. -/
@[grind =]
theorem isFalseTwinPartition_iff {G : SimpleGraph V} {π : V → L} :
    IsFalseTwinPartition G π ↔ ∀ ⦃u v : V⦄, π u = π v → u ≠ v → G.IsFalseTwin u v := Iff.rfl

/-- Cross-swap edge lemma for false twins: if `G.Adj i j`, `G.Adj n m`, and `m` and `j` are false
twins in `G`, then swapping `j` and `m` preserves adjacency in both pairs, giving
`G.Adj i m ∧ G.Adj j n`. -/
theorem adj_cross_of_isFalseTwin {G : SimpleGraph V} {i j n m : V}
    (hmj : G.IsFalseTwin m j) (hij : G.Adj i j) (hnm : G.Adj n m) :
    G.Adj i m ∧ G.Adj j n := by
  have him : i ≠ m := fun h ↦ hmj.not_adj (h ▸ hij)
  have hij_ne : i ≠ j := hij.ne
  have hnj : n ≠ j := fun h ↦ hmj.symm.not_adj (h ▸ hnm)
  have hnm_ne : n ≠ m := hnm.ne
  exact ⟨((hmj.adj_iff him hij_ne).mpr hij.symm).symm,
    (hmj.adj_iff hnm_ne hnj).mp hnm.symm⟩

private lemma IsFalseTwinPartition.not_adj {G : SimpleGraph V} {π : V → L}
    (hπ : IsFalseTwinPartition G π) {u v : V} (huv : π u = π v) : ¬ G.Adj u v := by
  by_cases hne : u = v
  · subst hne; exact G.irrefl
  · exact (hπ huv hne).not_adj

private lemma IsFalseTwinPartition.compl_adj {G : SimpleGraph V} {π : V → L}
    (hπ : IsFalseTwinPartition G π) {u v : V} (huv : π u = π v) (hne : u ≠ v) :
    Gᶜ.Adj u v :=
  ⟨hne, hπ.not_adj huv⟩

private lemma IsFalseTwinPartition.adj_congr_left {G : SimpleGraph V} {π : V → L}
    (hπ : IsFalseTwinPartition G π) {a a' b : V} (haa' : π a' = π a) (hab : π a ≠ π b) :
    G.Adj a' b ↔ G.Adj a b := by
  by_cases hEq : a' = a
  · rw [hEq]
  · have hba' : b ≠ a' := fun h ↦ hab (haa'.symm.trans (congrArg π h.symm))
    have hba : b ≠ a := fun h ↦ hab (congrArg π h.symm)
    exact (hπ haa' hEq).adj_iff hba' hba

/-- Any permutation `σ : V ≃ V` preserving the fibers of a false-twin partition `π` induces a
graph automorphism `G ≃g G`. -/
@[expose] def IsFalseTwinPartition.isoOfFiberEquiv {G : SimpleGraph V} {π : V → L}
    (hπ : IsFalseTwinPartition G π) (σ : V ≃ V) (hσ : ∀ v : V, π (σ v) = π v) : G ≃g G where
  toEquiv := σ
  map_rel_iff' := by
    intro x y
    by_cases hxy : π x = π y
    · have hσxy : π (σ x) = π (σ y) := (hσ x).trans (hxy.trans (hσ y).symm)
      exact iff_of_false (hπ.not_adj hσxy) (hπ.not_adj hxy)
    · have hxy' : π x ≠ π (σ y) := fun h ↦ hxy (h.trans (hσ y))
      calc G.Adj (σ x) (σ y) ↔ G.Adj x (σ y) := hπ.adj_congr_left (hσ x) hxy'
        _ ↔ G.Adj (σ y) x := G.adj_comm x (σ y)
        _ ↔ G.Adj y x := hπ.adj_congr_left (hσ y) (Ne.symm hxy)
        _ ↔ G.Adj x y := G.adj_comm y x

/-- Evaluation of `SimpleGraph.MaxMatching.IsFalseTwinPartition.isoOfFiberEquiv` on a vertex. -/
@[simp, grind =]
theorem IsFalseTwinPartition.isoOfFiberEquiv_apply {G : SimpleGraph V} {π : V → L}
    (hπ : IsFalseTwinPartition G π) (σ : V ≃ V) (hσ : ∀ v : V, π (σ v) = π v) (v : V) :
    hπ.isoOfFiberEquiv σ hσ v = σ v := rfl

/-- Evaluation of the inverse of `SimpleGraph.MaxMatching.IsFalseTwinPartition.isoOfFiberEquiv` on
a vertex. -/
@[simp, grind =]
theorem IsFalseTwinPartition.isoOfFiberEquiv_symm_apply {G : SimpleGraph V} {π : V → L}
    (hπ : IsFalseTwinPartition G π) (σ : V ≃ V) (hσ : ∀ v : V, π (σ v) = π v) (v : V) :
    (hπ.isoOfFiberEquiv σ hσ).symm v = σ.symm v := rfl

private lemma exists_fiber_monotone_compl_coloring [Finite V] [LinearOrder V]
    {G : SimpleGraph V} {π : V → L} (hπ : IsFalseTwinPartition G π) {k : ℕ}
    (hk : IsCliqueCoverable G k) :
    ∃ c₀ : Gᶜ.Coloring (Fin k), ∀ ⦃u v : V⦄, π u = π v → u < v → c₀ u < c₀ v := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨c₁⟩ := isCliqueCoverable_iff.mp hk
  let _ : DecidableEq L := Classical.decEq L
  let F : L → Finset V := fun ℓ ↦ Finset.univ.filter fun x ↦ π x = ℓ
  let C : L → Finset (Fin k) := fun ℓ ↦ (F ℓ).image c₁
  have hc₁_inj : ∀ ℓ : L, Set.InjOn c₁ (F ℓ : Set V) := by
    intro ℓ x hx y hy hEq
    by_contra hne
    have hxπ : π x = ℓ := (Finset.mem_filter.mp hx).2
    have hyπ : π y = ℓ := (Finset.mem_filter.mp hy).2
    exact c₁.valid (hπ.compl_adj (hxπ.trans hyπ.symm) hne) hEq
  have hcard : ∀ ℓ : L, (C ℓ).card = (F ℓ).card := fun ℓ ↦
    Finset.card_image_of_injOn (hc₁_inj ℓ)
  let eC : ∀ ℓ : L, F ℓ ≃ C ℓ := fun ℓ ↦
    Equiv.ofBijective (fun x ↦ ⟨c₁ x.val, Finset.mem_image_of_mem c₁ x.property⟩)
      ⟨fun x y h ↦ Subtype.ext (hc₁_inj ℓ x.property y.property (congrArg Subtype.val h)),
       fun y ↦ by
         obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp y.property
         exact ⟨⟨x, hx⟩, Subtype.ext hEq⟩⟩
  let oF : ∀ ℓ : L, Fin (F ℓ).card ≃o F ℓ := fun ℓ ↦ (F ℓ).orderIsoOfFin rfl
  let oC : ∀ ℓ : L, Fin (F ℓ).card ≃o C ℓ := fun ℓ ↦ (C ℓ).orderIsoOfFin (hcard ℓ)
  let eSub : ∀ ℓ : L, {v : V // π v = ℓ} ≃ F ℓ := fun ℓ ↦
    { toFun := fun x ↦ ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ x.val, x.property⟩⟩
      invFun := fun x ↦ ⟨x.val, (Finset.mem_filter.mp x.property).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let τ : ∀ ℓ : L, {v : V // π v = ℓ} ≃ {v : V // π v = ℓ} := fun ℓ ↦
    (eSub ℓ).trans ((oF ℓ).symm.toEquiv.trans
      ((oC ℓ).toEquiv.trans ((eC ℓ).symm.trans (eSub ℓ).symm)))
  let σ : V ≃ V :=
    (Equiv.sigmaFiberEquiv π).symm.trans
      ((Equiv.sigmaCongrRight τ).trans (Equiv.sigmaFiberEquiv π))
  have hσ_apply : ∀ (ℓ : L) (x : V) (hx : π x = ℓ), σ x = (τ ℓ ⟨x, hx⟩).val := by
    intro ℓ x hx; subst hx; rfl
  have hσ_fiber : ∀ v : V, π (σ v) = π v := fun v ↦ (τ (π v) ⟨v, rfl⟩).property
  let c₀ : Gᶜ.Coloring (Fin k) := c₁.comp (hπ.isoOfFiberEquiv σ hσ_fiber).compl.toHom
  refine ⟨c₀, fun u v huv hlt ↦ ?_⟩
  let ℓ : L := π v
  have hc₀_eval : ∀ (x : V) (hx : π x = ℓ),
      c₀ x = (oC ℓ ((oF ℓ).symm (eSub ℓ ⟨x, hx⟩))).val := by
    intro x hx
    change c₁ ((hπ.isoOfFiberEquiv σ hσ_fiber).compl x) = _
    rw [Iso.compl_apply, IsFalseTwinPartition.isoOfFiberEquiv_apply, hσ_apply ℓ x hx]
    have hτ : (τ ℓ ⟨x, hx⟩).val =
        ((eC ℓ).symm (oC ℓ ((oF ℓ).symm (eSub ℓ ⟨x, hx⟩)))).val := rfl
    rw [hτ]
    exact congrArg Subtype.val ((eC ℓ).apply_symm_apply (oC ℓ ((oF ℓ).symm (eSub ℓ ⟨x, hx⟩))))
  rw [hc₀_eval u huv, hc₀_eval v rfl]
  have hlt_sub : eSub ℓ ⟨u, huv⟩ < eSub ℓ ⟨v, rfl⟩ := hlt
  exact (oC ℓ).strictMono ((oF ℓ).symm.strictMono hlt_sub)

/-- Grundy-monotone complement coloring theorem: on a finite linearly ordered vertex type `V`, if
`π : V → L` is a false-twin partition of `G` and `G` is `k`-clique-coverable, then `Gᶜ` admits a
proper `Fin k`-coloring `c` that is both
(a) strictly monotone along every `π`-fiber (`π u = π v → u < v → c u < c v`), and
(b) Grundy downward complete (`∀ v d, d < c v → ∃ u, Gᶜ.Adj u v ∧ c u = d`). -/
theorem IsFalseTwinPartition.exists_monotone_grundy_compl_coloring [Finite V] [LinearOrder V]
    {G : SimpleGraph V} {π : V → L} (hπ : IsFalseTwinPartition G π) {k : ℕ}
    (hk : IsCliqueCoverable G k) :
    ∃ c : Gᶜ.Coloring (Fin k),
      (∀ ⦃u v : V⦄, π u = π v → u < v → c u < c v) ∧
      (∀ (v : V) (d : Fin k), d < c v → ∃ u : V, Gᶜ.Adj u v ∧ c u = d) := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨c₀, hc₀_mono⟩ := exists_fiber_monotone_compl_coloring hπ hk
  let _ : DecidableRel Gᶜ.Adj := Classical.decRel Gᶜ.Adj
  let rel : V → V → Prop := fun u v ↦ c₀ u < c₀ v
  have wf : WellFounded rel := InvImage.wf (fun v : V ↦ (c₀ v).val) wellFounded_lt
  let step : ∀ v : V, (∀ u : V, rel u v → {d : Fin k // d ≤ c₀ u}) → {d : Fin k // d ≤ c₀ v} :=
    fun v rec ↦
      let S : Finset (Fin k) :=
        Finset.univ.filter fun d : Fin k ↦
          d ≤ c₀ v ∧ ∀ (u : V) (hu : rel u v), Gᶜ.Adj u v → (rec u hu).val ≠ d
      have hc₀_mem : c₀ v ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl,
          fun u hu _ ↦ ((rec u hu).property.trans_lt hu).ne⟩
      ⟨S.min' ⟨c₀ v, hc₀_mem⟩, (Finset.mem_filter.mp (S.min'_mem ⟨c₀ v, hc₀_mem⟩)).2.1⟩
  let cPack : ∀ v : V, {d : Fin k // d ≤ c₀ v} := WellFounded.fix wf step
  let cFun : V → Fin k := fun v ↦ (cPack v).val
  let candSet : V → Finset (Fin k) := fun v ↦
    Finset.univ.filter fun d : Fin k ↦
      d ≤ c₀ v ∧ ∀ u : V, c₀ u < c₀ v → Gᶜ.Adj u v → cFun u ≠ d
  have hcFun_eq : ∀ v : V, ∃ hne : (candSet v).Nonempty, cFun v = (candSet v).min' hne := by
    intro v
    have hfix : cPack v = step v (fun u _ ↦ cPack u) := WellFounded.fix_eq wf step v
    have hval : cFun v = (step v (fun u _ ↦ cPack u)).val := congrArg Subtype.val hfix
    have hS : (Finset.univ.filter fun d : Fin k ↦
        d ≤ c₀ v ∧ ∀ (u : V) (hu : rel u v), Gᶜ.Adj u v → (cPack u).val ≠ d) = candSet v := rfl
    dsimp only [step] at hval
    refine ⟨⟨c₀ v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl,
      fun u hu _ ↦ ((cPack u).property.trans_lt hu).ne⟩⟩, ?_⟩
    exact hval
  have hc_le : ∀ v : V, cFun v ≤ c₀ v := fun v ↦ (cPack v).property
  have hc_avoid : ∀ {u v : V}, c₀ u < c₀ v → Gᶜ.Adj u v → cFun u ≠ cFun v := by
    intro u v huv hadj
    obtain ⟨hne, hEq⟩ := hcFun_eq v
    have hmem : cFun v ∈ candSet v := hEq ▸ (candSet v).min'_mem hne
    exact (Finset.mem_filter.mp hmem).2.2 u huv hadj
  have hc_valid : ∀ {x y : V}, Gᶜ.Adj x y → cFun x ≠ cFun y := by
    intro x y hadj
    rcases lt_or_gt_of_ne (c₀.valid hadj) with hlt | hgt
    · exact hc_avoid hlt hadj
    · exact (hc_avoid hgt hadj.symm).symm
  have hc_grundy_aux : ∀ (v : V) (d : Fin k), d < cFun v →
      ∃ u : V, c₀ u < c₀ v ∧ Gᶜ.Adj u v ∧ cFun u = d := by
    intro v d hd
    obtain ⟨hne, hEq⟩ := hcFun_eq v
    have hd_notMem : d ∉ candSet v := fun hmem ↦ hd.not_ge (hEq ▸ Finset.min'_le _ d hmem)
    have hd_le : d ≤ c₀ v := hd.le.trans (hc_le v)
    simp only [candSet, Finset.mem_filter, Finset.mem_univ, true_and, hd_le] at hd_notMem
    push Not at hd_notMem
    exact hd_notMem
  let c : Gᶜ.Coloring (Fin k) := Coloring.mk cFun fun {x y} hadj ↦ hc_valid hadj
  refine ⟨c, ?_, fun v d hd ↦ ?_⟩
  · intro x y hxy hlt
    change cFun x < cFun y
    have hadj_xy : Gᶜ.Adj x y := hπ.compl_adj hxy hlt.ne
    have hne_c : cFun x ≠ cFun y := hc_valid hadj_xy
    by_contra hnot_lt
    have hyx_c : cFun y < cFun x := lt_of_le_of_ne (le_of_not_gt hnot_lt) hne_c.symm
    obtain ⟨u, hu_lt_x, hu_adj_x, hu_eq_y⟩ := hc_grundy_aux x (cFun y) hyx_c
    have hu_lt_y : c₀ u < c₀ y := hu_lt_x.trans (hc₀_mono hxy hlt)
    have huy_ne : u ≠ y := fun h ↦ hu_lt_y.ne (congrArg c₀ h)
    have hux_ne : u ≠ x := hu_adj_x.ne
    have hu_adj_y : Gᶜ.Adj u y := by
      refine ⟨huy_ne, fun hadjG ↦ hu_adj_x.2 ?_⟩
      exact (((hπ hxy hlt.ne).adj_iff hux_ne huy_ne).mpr hadjG.symm).symm
    exact hc_avoid hu_lt_y hu_adj_y hu_eq_y
  · obtain ⟨u, _, hadj, hEq⟩ := hc_grundy_aux v d hd
    exact ⟨u, hadj, hEq⟩

end FalseTwinPartition

/-! ### 4. Concrete `[Nontrivial]` Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- Positive triangle-free witness: `pathGraph 4` has no `3`-cliques. -/
theorem cliqueFree_three_pathGraph_four : (pathGraph 4).CliqueFree 3 := by
  intro t ⟨hcl, hcard⟩
  have hfin : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → (pathGraph 4).Adj x y :=
    fun x hx y hy hne ↦ hcl hx hy hne
  revert hcard hfin
  revert t
  decide

/-- On `pathGraph 4`, the matching number is `2` (attained by the disjoint edges `{0, 1}` and
`{2, 3}`). -/
theorem matchingNumber_pathGraph_four : matchingNumber (pathGraph 4) = 2 :=
  SimpleGraph.matchingNumber_pathGraph_four

/-- On `pathGraph 4`, the clique cover number equals `2` (`4 - 2 = 2`). -/
theorem cliqueCoverNumber_pathGraph_four : cliqueCoverNumber (pathGraph 4) = 2 := by
  rw [cliqueCoverNumber_eq_card_sub_matchingNumber cliqueFree_three_pathGraph_four,
    matchingNumber_pathGraph_four, Fintype.card_fin]
  rfl

/-- Sharpness witness: the complete graph `(⊤ : SimpleGraph (Fin 3))` (`K₃`) is not triangle-free.
-/
theorem not_cliqueFree_three_top_fin_three : ¬ (⊤ : SimpleGraph (Fin 3)).CliqueFree 3 := by
  intro hcf
  exact hcf Finset.univ ⟨fun _ _ _ _ hne ↦ hne, Finset.card_fin 3⟩

/-- On `(⊤ : SimpleGraph (Fin 3))` (`K₃`), the matching number is `1`. -/
theorem matchingNumber_top_fin_three : matchingNumber (⊤ : SimpleGraph (Fin 3)) = 1 :=
  SimpleGraph.matchingNumber_completeGraph_fin3

/-- On `(⊤ : SimpleGraph (Fin 3))` (`K₃`), the clique cover number is `1`. -/
theorem cliqueCoverNumber_top_fin_three : cliqueCoverNumber (⊤ : SimpleGraph (Fin 3)) = 1 := by
  rw [cliqueCoverNumber_def, compl_top, chromaticNumber_bot]

/-- Hypothesis-sharpness counterexample to `CliqueFree 3`: on `(⊤ : SimpleGraph (Fin 3))` (`K₃`),
`θ(K₃) = 1 < 2 = 3 - ν(K₃)`. -/
theorem cliqueCoverNumber_lt_card_sub_matchingNumber_top_fin_three :
    cliqueCoverNumber (⊤ : SimpleGraph (Fin 3)) <
      (Fintype.card (Fin 3) - matchingNumber (⊤ : SimpleGraph (Fin 3)) : ℕ) := by
  rw [cliqueCoverNumber_top_fin_three, matchingNumber_top_fin_three, Fintype.card_fin]
  decide

/-- Positive nontrivial witness for `SimpleGraph.MaxMatching.IsFalseTwinPartition`: on
`cycleGraph 4`, the parity map `v ↦ v.val % 2` partitions `Fin 4` into two `2`-element
false-twin fibers `{0, 2}` and `{1, 3}`. -/
theorem isFalseTwinPartition_cycleGraph_four :
    IsFalseTwinPartition (cycleGraph 4) (fun v : Fin 4 ↦ v.val % 2) := by
  intro u v huv hne
  fin_cases u <;> fin_cases v <;> revert huv hne <;> decide

/-- Positive nontrivial witness for Grundy-monotone complement coloring on `cycleGraph 4` with its
two-fiber false-twin parity partition. -/
theorem exists_monotone_grundy_compl_coloring_cycleGraph_four :
    ∃ c : (cycleGraph 4)ᶜ.Coloring (Fin 2),
      (∀ ⦃u v : Fin 4⦄, u.val % 2 = v.val % 2 → u < v → c u < c v) ∧
      (∀ (v : Fin 4) (d : Fin 2), d < c v → ∃ u : Fin 4, (cycleGraph 4)ᶜ.Adj u v ∧ c u = d) := by
  have hk : IsCliqueCoverable (cycleGraph 4) 2 := by
    rw [isCliqueCoverable_iff]
    refine ⟨Coloring.mk (fun v : Fin 4 ↦ ⟨v.val / 2, by omega⟩) ?_⟩
    intro u v huv
    fin_cases u <;> fin_cases v <;> revert huv <;> decide
  exact isFalseTwinPartition_cycleGraph_four.exists_monotone_grundy_compl_coloring hk

end Witnesses

end SimpleGraph.MaxMatching

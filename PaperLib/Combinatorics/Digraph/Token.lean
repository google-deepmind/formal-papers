module

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.SimpleGraph.Kneser

/-!
# Token Digraphs, Dualities, Johnson Bridges, and Strong Connectivity

This module develops the theory of `k`-token digraphs `Digraph.tokenDigraph D k` on
`{S : Finset V // S.card = k}`, following Fernandes, Lintzmayer, Peña, Santos, Trujillo-Negrete,
and Zamora (*Discrete Mathematics* 349 (2026), Paper No. 114951):

1. **Decidable-free core definitions and finite-set characterizations**:
   `Digraph.tokenDigraph` defined on arbitrary universe-polymorphic vertex types `V` without
   `[DecidableEq V]`, together with decidable adjacency instances and `insert`-`erase` /
   `sdiff`-`union` characterizations when `[DecidableEq V]` is present.
2. **Boolean algebra, dualities, and functoriality**:
   looplessness, invariance under loopless truncation (`D.loopless.tokenDigraph k =
   D.tokenDigraph k`), collapses at `⊥`, `k = 0`, `k = Fintype.card V`, and `Fintype.card V < k`,
   monotonicity, commutation with global converse `Digraph.reverse`, symmetry and asymmetry
   transfer (with exact equivalence `(D.tokenDigraph k).IsSymmetric ↔ D.IsSymmetric` for
   `1 ≤ k < Fintype.card V`), functorial lifts of `Digraph.Embedding` and `Digraph.Iso`, the
   singleton isomorphism `Digraph.tokenDigraphOneIso : (D.tokenDigraph 1).Iso D.loopless`, and the
   complement duality `Digraph.tokenDigraphComplIso : (D.tokenDigraph k).Iso
   (D.reverse.tokenDigraph (Fintype.card V - k))` without `[DecidableEq V]`.
3. **Johnson-graph bridges**:
   exact identification of `(⊤ : Digraph V).tokenDigraph k` with
   `(SimpleGraph.johnsonGraph V k).toDigraph` and of its inclusive underlying simple graph with
   `SimpleGraph.johnsonGraph V k`.
4. **Strong connectivity of token digraphs (Fernandes et al. 2026)**:
   single-token exchange along duplicate-free directed paths across arbitrary spectator sets
   (`Digraph.reflTransGen_tokenDigraph_insert_of_nodup_isChain`), unconditional forward lifting
   `Digraph.IsStronglyConnected.tokenDigraph` over arbitrary `V` and `k`, converse reflection
   `Digraph.isStronglyConnected_of_tokenDigraph` via out-closed reachability cuts for finite `V`
   and `1 ≤ k < Fintype.card V`, and the exact equivalence
   `Digraph.isStronglyConnected_tokenDigraph_iff`.

### Boundary regimes
At `k = 0`, `k = Fintype.card V`, and `Fintype.card V < k`, the vertex type
`{S : Finset V // S.card = k}` is a subsingleton (empty when `Fintype.card V < k`), so
`D.tokenDigraph k` is vacuously strongly connected for every digraph `D`; on `Fin 2`, `⊥` refutes
the converse at both endpoints `k = 0` and `k = 2`. On `Fin 3` at `k = 2`, the directed `3`-cycle
`0 → 1 → 2 → 0` induces the nontrivial asymmetric strongly connected `3`-cycle
`{0, 1} → {0, 2} → {1, 2} → {0, 1}`.

## Main declarations

- `Digraph.tokenDigraph`, `Digraph.instDecidableRelTokenDigraphAdj`,
  `Digraph.tokenDigraph_adj_iff_insert_erase`, `Digraph.tokenDigraph_adj_iff_sdiff_union`
- `Digraph.isLoopless_tokenDigraph`, `Digraph.tokenDigraph_loopless`, `Digraph.tokenDigraph_bot`,
  `Digraph.tokenDigraph_zero`, `Digraph.tokenDigraph_card`, `Digraph.tokenDigraph_mono`,
  `Digraph.reverse_tokenDigraph`, `Digraph.IsSymmetric.tokenDigraph`,
  `Digraph.isSymmetric_tokenDigraph_iff`, `Digraph.IsOriented.tokenDigraph`
- `Digraph.Embedding.tokenDigraph`, `Digraph.Iso.tokenDigraph`, `Digraph.tokenDigraphOneIso`,
  `Digraph.tokenDigraphComplIso`
- `Digraph.tokenDigraph_top`, `Digraph.toSimpleGraphInclusive_tokenDigraph_top`
- `Digraph.reflTransGen_tokenDigraph_insert_of_nodup_isChain`,
  `Digraph.IsStronglyConnected.tokenDigraph`, `Digraph.isStronglyConnected_of_tokenDigraph`,
  `Digraph.isStronglyConnected_tokenDigraph_iff`
- `Digraph.isStronglyConnected_tokenDigraph_bot_fin_two_zero`,
  `Digraph.isStronglyConnected_tokenDigraph_bot_fin_two_two`,
  `Digraph.isStronglyConnected_tokenDigraph_directedCycle_fin_three_two`

## References

* Bo Chen, Jinbo Geng, Zerui Wu, *Reachability under arc crossing changes*, arXiv:2608.07319
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset Function Relation

namespace Digraph
section DefsAndBasicAlgebra
variable {V W U : Type*}

/-- The `k`-token digraph `D.tokenDigraph k` of a digraph `D` on `V`, whose vertices are the
`k`-element finite subsets `{S : Finset V // S.card = k}` and whose arcs `S → T` slide a single
token `x ∈ S` along a directed arc `D.Adj x y` to an unoccupied vertex `y ∉ S`. -/
def tokenDigraph (D : Digraph V) (k : ℕ) : Digraph {S : Finset V // S.card = k} where
  Adj S T := ∃ x ∈ S.val, ∃ y ∉ S.val, D.Adj x y ∧
    ∀ z : V, z ∈ T.val ↔ z = y ∨ (z ∈ S.val ∧ z ≠ x)

/-- Definitional unfolding of `Digraph.tokenDigraph`. -/
lemma tokenDigraph_def (D : Digraph V) (k : ℕ) :
    D.tokenDigraph k = ⟨fun S T ↦ ∃ x ∈ S.val, ∃ y ∉ S.val, D.Adj x y ∧
      ∀ z : V, z ∈ T.val ↔ z = y ∨ (z ∈ S.val ∧ z ≠ x)⟩ := by rfl

/-- Adjacency characterization for `Digraph.tokenDigraph`. -/
theorem tokenDigraph_adj (D : Digraph V) (k : ℕ)
    (S T : {S : Finset V // S.card = k}) :
    (D.tokenDigraph k).Adj S T ↔ ∃ x ∈ S.val, ∃ y ∉ S.val, D.Adj x y ∧
      ∀ z : V, z ∈ T.val ↔ z = y ∨ (z ∈ S.val ∧ z ≠ x) := .rfl

private lemma token_step_symm_mem {S T : Finset V} {x y : V} (hxS : x ∈ S) (hyS : y ∉ S)
    (hT : ∀ z : V, z ∈ T ↔ z = y ∨ (z ∈ S ∧ z ≠ x)) :
    y ∈ T ∧ x ∉ T ∧ ∀ z : V, z ∈ S ↔ z = x ∨ (z ∈ T ∧ z ≠ y) := by
  refine ⟨(hT y).mpr (.inl rfl), fun hxT ↦ ?_, fun z ↦ ⟨fun hzS ↦ ?_, fun hz ↦ ?_⟩⟩
  · rcases (hT x).mp hxT with rfl | ⟨_, hne⟩; exacts [hyS hxS, hne rfl]
  · by_cases hzx : z = x
    exacts [.inl hzx, .inr ⟨(hT z).mpr (.inr ⟨hzS, hzx⟩), fun hzy ↦ hyS (hzy ▸ hzS)⟩]
  · rcases hz with rfl | ⟨hzT, hzy⟩; exacts [hxS, (((hT z).mp hzT).resolve_left hzy).1]

private lemma token_step_unique {S T : Finset V} {x y x' y' : V}
    (hT : ∀ z : V, z ∈ T ↔ z = y ∨ (z ∈ S ∧ z ≠ x))
    (hx'T : x' ∈ T) (hy'T : y' ∉ T) (hS : ∀ z : V, z ∈ S ↔ z = y' ∨ (z ∈ T ∧ z ≠ x')) :
    x' = y ∧ y' = x := by
  have hx'S : x' ∉ S := fun h ↦ by
    rcases (hS x').mp h with rfl | ⟨_, hne⟩; exacts [hy'T hx'T, hne rfl]
  have hy'S : y' ∈ S := (hS y').mpr (.inl rfl)
  exact ⟨((hT x').mp hx'T).resolve_right fun h ↦ hx'S h.1,
    by_contra fun hne ↦ hy'T ((hT y').mpr (.inr ⟨hy'S, hne⟩))⟩

/-- When `V` has decidable equality, adjacency in `D.tokenDigraph k` is characterized by
`T.val = insert y (S.val.erase x)`. -/
theorem tokenDigraph_adj_iff_insert_erase [DecidableEq V] {D : Digraph V} {k : ℕ}
    {S T : {S : Finset V // S.card = k}} :
    (D.tokenDigraph k).Adj S T ↔
      ∃ x ∈ S.val, ∃ y ∉ S.val, D.Adj x y ∧ T.val = insert y (S.val.erase x) := by
  simp only [tokenDigraph_adj, Finset.ext_iff, Finset.mem_insert, Finset.mem_erase, and_comm]

/-- When `V` has decidable equality, adjacency in `D.tokenDigraph k` is characterized by
`T.val = S.val \ {x} ∪ {y}`. -/
theorem tokenDigraph_adj_iff_sdiff_union [DecidableEq V] {D : Digraph V} {k : ℕ}
    {S T : {S : Finset V // S.card = k}} :
    (D.tokenDigraph k).Adj S T ↔
      ∃ x ∈ S.val, ∃ y ∉ S.val, D.Adj x y ∧ T.val = S.val \ {x} ∪ {y} := by
  simp only [tokenDigraph_adj, Finset.ext_iff, Finset.mem_union, Finset.mem_sdiff,
    Finset.mem_singleton, or_comm]

/-- Decidability of adjacency in `D.tokenDigraph k` when `V` has decidable equality and `D.Adj` is
decidable (without requiring finiteness of `V`). -/
instance instDecidableRelTokenDigraphAdj [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (k : ℕ) : DecidableRel (D.tokenDigraph k).Adj := fun S T ↦
  decidable_of_iff
    (∃ x ∈ S.val, ∃ y ∈ T.val, y ∉ S.val ∧ D.Adj x y ∧ T.val = insert y (S.val.erase x)) <| by
      rw [tokenDigraph_adj_iff_insert_erase]
      exact exists_congr fun x ↦ and_congr_right fun _ ↦
        ⟨fun ⟨y, _, hyS, hxy, hT⟩ ↦ ⟨y, hyS, hxy, hT⟩,
         fun ⟨y, hyS, hxy, hT⟩ ↦ ⟨y, hT ▸ Finset.mem_insert_self y _, hyS, hxy, hT⟩⟩

/-- Every token digraph `D.tokenDigraph k` is loopless, even if `D` contains self-loops. -/
theorem isLoopless_tokenDigraph (D : Digraph V) (k : ℕ) : (D.tokenDigraph k).IsLoopless :=
  isLoopless_iff.mpr fun _ ⟨_, _, y, hyS, _, hS⟩ ↦ hyS ((hS y).mpr (.inl rfl))

/-- Deleting self-loops from `D` leaves `D.tokenDigraph k` unchanged. -/
@[simp] theorem tokenDigraph_loopless (D : Digraph V) (k : ℕ) :
    D.loopless.tokenDigraph k = D.tokenDigraph k := by
  ext S T; simp only [tokenDigraph_adj, loopless_adj]
  exact exists_congr fun x ↦ and_congr_right fun hxS ↦
    exists_congr fun y ↦ and_congr_right fun hyS ↦
      and_congr_left fun _ ↦ ⟨And.left, fun h ↦ ⟨h, fun heq ↦ hyS (heq ▸ hxS)⟩⟩

/-- The `k`-token digraph of the empty digraph `⊥` is `⊥`. -/
@[simp] theorem tokenDigraph_bot (k : ℕ) : (⊥ : Digraph V).tokenDigraph k = ⊥ := by
  ext; simp [tokenDigraph_adj]

/-- At `k = 0`, `D.tokenDigraph 0` is the empty digraph `⊥`. -/
@[simp] theorem tokenDigraph_zero (D : Digraph V) : D.tokenDigraph 0 = ⊥ := by
  ext S T; simp only [tokenDigraph_adj, bot_adj, iff_false, not_exists, not_and]
  intro x hxS; rw [Finset.card_eq_zero.mp S.property] at hxS
  exact absurd hxS (Finset.notMem_empty x)

/-- At `k = Fintype.card V`, `D.tokenDigraph (Fintype.card V)` is the empty digraph `⊥`. -/
@[simp] theorem tokenDigraph_card [Fintype V] (D : Digraph V) :
    D.tokenDigraph (Fintype.card V) = ⊥ := by
  classical ext S T; simp only [tokenDigraph_adj, bot_adj, iff_false, not_exists, not_and]
  intro _ _ y hyS; rw [Finset.eq_univ_of_card S.val S.property] at hyS
  exact absurd (Finset.mem_univ y) hyS

/-- Whenever `Fintype.card V < k`, the vertex type `{S : Finset V // S.card = k}` is empty and
`D.tokenDigraph k = ⊥`. -/
theorem tokenDigraph_eq_bot_of_card_lt [Fintype V] (D : Digraph V) {k : ℕ}
    (hk : Fintype.card V < k) : D.tokenDigraph k = ⊥ := by
  ext S T; have hle := S.val.card_le_univ; have hs := S.property; omega

/-- Forming the `k`-token digraph is monotone with respect to spanning subdigraph inclusion. -/
@[gcongr, mono] theorem tokenDigraph_mono {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) (k : ℕ) :
    D₁.tokenDigraph k ≤ D₂.tokenDigraph k :=
  fun _ _ ⟨x, hxS, y, hyS, hxy, hT⟩ ↦ ⟨x, hxS, y, hyS, h hxy, hT⟩

/-- Taking the `k`-token digraph commutes with global arc reversal `Digraph.reverse`. -/
@[simp, grind =] theorem reverse_tokenDigraph (D : Digraph V) (k : ℕ) :
    (D.tokenDigraph k).reverse = D.reverse.tokenDigraph k := by
  ext S T; simp only [reverse_adj, tokenDigraph_adj]
  exact ⟨fun ⟨y, hyT, x, hxT, hyx, hS⟩ ↦
      let ⟨hxS, hyS, hT⟩ := token_step_symm_mem hyT hxT hS; ⟨x, hxS, y, hyS, hyx, hT⟩,
    fun ⟨x, hxS, y, hyS, hyx, hT⟩ ↦
      let ⟨hyT, hxT, hS⟩ := token_step_symm_mem hxS hyS hT; ⟨y, hyT, x, hxT, hyx, hS⟩⟩

/-- The `k`-token digraph of a symmetric digraph is symmetric. -/
theorem IsSymmetric.tokenDigraph {D : Digraph V} (h : D.IsSymmetric) (k : ℕ) :
    (D.tokenDigraph k).IsSymmetric := by
  rw [isSymmetric_iff_reverse_eq, reverse_tokenDigraph, isSymmetric_iff_reverse_eq.mp h]

/-- On a finite vertex type `V` with `1 ≤ k < Fintype.card V`, `D.tokenDigraph k` is symmetric if
and only if `D` is symmetric. -/
theorem isSymmetric_tokenDigraph_iff [Fintype V] {D : Digraph V} {k : ℕ}
    (hk₁ : 1 ≤ k) (hk₂ : k < Fintype.card V) :
    (D.tokenDigraph k).IsSymmetric ↔ D.IsSymmetric := by
  refine ⟨fun hsymm ↦ isSymmetric_iff.mpr fun u v huv ↦ ?_, fun h ↦ h.tokenDigraph k⟩
  by_cases hne : u = v
  · exact hne ▸ huv
  · classical
    have hcard_rest : k - 1 ≤ (Finset.univ \ ({u, v} : Finset V)).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_pair hne]
      omega
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hcard_rest
    have huA : u ∉ A := fun hu ↦ (Finset.mem_sdiff.mp (hAsub hu)).2 (by simp)
    have hvA : v ∉ A := fun hv ↦ (Finset.mem_sdiff.mp (hAsub hv)).2 (by simp)
    let S : {S : Finset V // S.card = k} :=
      ⟨insert u A, by rw [Finset.card_insert_of_notMem huA, hAcard]; omega⟩
    let T : {S : Finset V // S.card = k} :=
      ⟨insert v A, by rw [Finset.card_insert_of_notMem hvA, hAcard]; omega⟩
    have hTmem : ∀ z : V, z ∈ T.val ↔ z = v ∨ (z ∈ S.val ∧ z ≠ u) := fun z ↦ by
      simp only [S, T, Finset.mem_insert]
      exact ⟨fun h ↦ h.elim .inl fun hzA ↦ .inr ⟨.inr hzA, fun hzu ↦ huA (hzu ▸ hzA)⟩,
        fun h ↦ h.elim .inl fun ⟨hz, hzu⟩ ↦ .inr (hz.resolve_left hzu)⟩
    have hST : (D.tokenDigraph k).Adj S T :=
      ⟨u, Finset.mem_insert_self u A, v, by simp [S, Ne.symm hne, hvA], huv, hTmem⟩
    rcases isSymmetric_iff.mp hsymm hST with ⟨x', hx'T, y', hy'T, hx'y', hS⟩
    obtain ⟨rfl, rfl⟩ := token_step_unique hTmem hx'T hy'T hS
    exact hx'y'

/-- The `k`-token digraph of an oriented (asymmetric) digraph is oriented. -/
theorem IsOriented.tokenDigraph {D : Digraph V} (h : D.IsOriented) (k : ℕ) :
    (D.tokenDigraph k).IsOriented := by
  rw [isOriented_iff]
  rintro S T ⟨x, _, y, _, hxy, hT⟩ ⟨x', hx'T, y', hy'T, hx'y', hS⟩
  obtain ⟨rfl, rfl⟩ := token_step_unique hT hx'T hy'T hS
  exact isOriented_iff.mp h hxy hx'y'

/-- Functorial lift of a digraph embedding `ι : D.Embedding E` to a digraph embedding
`(D.tokenDigraph k).Embedding (E.tokenDigraph k)`. -/
def Embedding.tokenDigraph {D : Digraph V} {E : Digraph W} (ι : D.Embedding E) (k : ℕ) :
    (D.tokenDigraph k).Embedding (E.tokenDigraph k) where
  toFun S := ⟨S.val.map ι.toEmbedding, by rw [Finset.card_map, S.property]⟩
  inj' S₁ S₂ h := Subtype.ext (Finset.map_injective ι.toEmbedding (congrArg Subtype.val h))
  map_rel_iff' {S T} := by
    change (E.tokenDigraph k).Adj ⟨S.val.map ι.toEmbedding, _⟩ ⟨T.val.map ι.toEmbedding, _⟩ ↔
      (D.tokenDigraph k).Adj S T
    simp only [tokenDigraph_adj]
    constructor
    · rintro ⟨x', hx'S, y', hy'S, hx'y', hT'⟩
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_map.mp hx'S
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp ((hT' y').mpr (.inl rfl))
      refine ⟨x, hxS, y, fun hy ↦ hy'S (Finset.mem_map_of_mem ι.toEmbedding hy),
        ι.map_rel_iff.mp hx'y', fun z ↦ ?_⟩
      simpa only [Finset.mem_map, RelEmbedding.coe_toEmbedding, Embedding.coeFn_mk,
        EmbeddingLike.apply_eq_iff_eq, exists_eq_right, ne_eq] using hT' (ι z)
    · rintro ⟨x, hxS, y, hyS, hxy, hT⟩
      refine ⟨ι x, Finset.mem_map_of_mem ι.toEmbedding hxS, ι y, ?_, ι.map_rel_iff.mpr hxy,
        fun w ↦ ?_⟩
      · rintro hy'
        obtain ⟨z, hzS, hzy⟩ := Finset.mem_map.mp hy'
        exact hyS (ι.injective hzy ▸ hzS)
      · refine ⟨fun hwT ↦ ?_, fun hw ↦ ?_⟩
        · obtain ⟨z, hzT, rfl⟩ := Finset.mem_map.mp hwT
          rcases (hT z).mp hzT with rfl | ⟨hzS, hzx⟩
          exacts [.inl rfl, .inr ⟨Finset.mem_map_of_mem ι.toEmbedding hzS, ι.injective.ne hzx⟩]
        · rcases hw with rfl | ⟨hwS, hwx⟩
          · exact Finset.mem_map_of_mem ι.toEmbedding ((hT y).mpr (.inl rfl))
          · obtain ⟨z, hzS, rfl⟩ := Finset.mem_map.mp hwS
            exact Finset.mem_map_of_mem ι.toEmbedding
              ((hT z).mpr (.inr ⟨hzS, fun h ↦ hwx (congrArg ι h)⟩))

/-- Underlying `Finset` evaluation of `Embedding.tokenDigraph`. -/
@[simp, grind =] theorem Embedding.val_tokenDigraph_apply {D : Digraph V} {E : Digraph W}
    (ι : D.Embedding E) (k : ℕ) (S : {S : Finset V // S.card = k}) :
    (ι.tokenDigraph k S).val = S.val.map ι.toEmbedding := by rfl

/-- Functorial lift of a digraph isomorphism `φ : D.Iso E` to a digraph isomorphism
`(D.tokenDigraph k).Iso (E.tokenDigraph k)`. -/
def Iso.tokenDigraph {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (k : ℕ) :
    (D.tokenDigraph k).Iso (E.tokenDigraph k) where
  toFun S := ⟨S.val.map φ.toEquiv.toEmbedding, by rw [Finset.card_map, S.property]⟩
  invFun T := ⟨T.val.map φ.toEquiv.symm.toEmbedding, by rw [Finset.card_map, T.property]⟩
  left_inv S := Subtype.ext <| Finset.ext fun x ↦ by
    simp only [Finset.mem_map_equiv, Equiv.symm_symm]
    exact (congrArg (· ∈ S.val) (φ.toEquiv.symm_apply_apply x)).to_iff
  right_inv T := by ext y; simp
  map_rel_iff' := (Embedding.tokenDigraph φ.toRelEmbedding k).map_rel_iff'

/-- Forward `Finset` evaluation of `Iso.tokenDigraph`. -/
@[simp, grind =] theorem Iso.val_tokenDigraph_apply {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (k : ℕ) (S : {S : Finset V // S.card = k}) :
    (φ.tokenDigraph k S).val = S.val.map φ.toEquiv.toEmbedding := by rfl

/-- Inverse `Finset` evaluation of `Iso.tokenDigraph`. -/
@[simp, grind =] theorem Iso.val_tokenDigraph_symm_apply {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (k : ℕ) (T : {T : Finset W // T.card = k}) :
    ((φ.tokenDigraph k).symm T).val = T.val.map φ.toEquiv.symm.toEmbedding := by rfl

/-- Lifting the identity isomorphism on `D` yields the identity isomorphism on `D.tokenDigraph k`.
-/
@[simp] theorem Iso.tokenDigraph_refl (D : Digraph V) (k : ℕ) :
    Iso.tokenDigraph (RelIso.refl D.Adj) k = RelIso.refl (D.tokenDigraph k).Adj :=
  RelIso.ext fun S ↦ Subtype.ext <| Finset.ext fun x ↦ by
    simp only [Iso.val_tokenDigraph_apply, RelIso.refl_apply, Finset.mem_map_equiv]
    exact Iff.rfl

/-- Lifting the inverse isomorphism `φ.symm` equals `(φ.tokenDigraph k).symm`. -/
@[simp] theorem Iso.tokenDigraph_symm {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (k : ℕ) :
    Iso.tokenDigraph φ.symm k = (φ.tokenDigraph k).symm := by rfl

/-- Lifting a composite isomorphism agrees with composing the lifted token-digraph isomorphisms. -/
theorem Iso.tokenDigraph_trans {D : Digraph V} {E : Digraph W} {F : Digraph U}
    (φ : D.Iso E) (ψ : E.Iso F) (k : ℕ) :
    Iso.tokenDigraph (φ.trans ψ) k = (φ.tokenDigraph k).trans (ψ.tokenDigraph k) := by
  ext S u; simp only [Iso.val_tokenDigraph_apply, RelIso.trans_apply, Finset.mem_map,
    Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
  exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨φ v, ⟨v, hv, rfl⟩, h⟩, fun ⟨_, ⟨v, hv, rfl⟩, h⟩ ↦ ⟨v, hv, h⟩⟩

/-- Canonical digraph isomorphism `(D.tokenDigraph 1).Iso D.loopless` sending `{v}` to `v`. -/
noncomputable def tokenDigraphOneIso (D : Digraph V) : (D.tokenDigraph 1).Iso D.loopless where
  toFun S := (Finset.card_eq_one.mp S.property).choose
  invFun v := ⟨{v}, Finset.card_singleton v⟩
  left_inv S := Subtype.ext (Finset.card_eq_one.mp S.property).choose_spec.symm
  right_inv v := Finset.singleton_injective
    (Finset.card_eq_one.mp (Finset.card_singleton v)).choose_spec.symm
  map_rel_iff' {S T} := by
    have hS := (Finset.card_eq_one.mp S.property).choose_spec
    have hT := (Finset.card_eq_one.mp T.property).choose_spec
    set u := (Finset.card_eq_one.mp S.property).choose
    set v := (Finset.card_eq_one.mp T.property).choose
    change D.loopless.Adj u v ↔ (D.tokenDigraph 1).Adj S T
    rw [loopless_adj, tokenDigraph_adj]
    refine ⟨fun ⟨huv, hne⟩ ↦ ⟨u, hS ▸ Finset.mem_singleton_self u, v, ?_, huv, fun z ↦ ?_⟩,
      fun ⟨x, hxS, y, hyS, hxy, hz⟩ ↦ ?_⟩
    · rw [hS, Finset.mem_singleton]; exact hne.symm
    · rw [hS, hT]; simp only [Finset.mem_singleton]
      exact ⟨fun h ↦ .inl h, fun h ↦ h.elim id fun ⟨h1, h2⟩ ↦ (h2 h1).elim⟩
    · have hxu : x = u := Finset.mem_singleton.mp (hS ▸ hxS)
      have hyv : y = v := Finset.mem_singleton.mp (hT ▸ (hz y).mpr (.inl rfl))
      subst hxu hyv
      exact ⟨hxy, fun heq ↦ hyS (heq ▸ hxS)⟩

/-- Inverse evaluation of `tokenDigraphOneIso`: `v` maps to the singleton `{v}`. -/
@[simp] theorem tokenDigraphOneIso_symm_apply (D : Digraph V) (v : V) :
    D.tokenDigraphOneIso.symm v = ⟨{v}, Finset.card_singleton v⟩ := by rfl

/-- Forward evaluation of `tokenDigraphOneIso` on a singleton token set `{v}`. -/
@[simp] theorem tokenDigraphOneIso_apply (D : Digraph V) (v : V) :
    D.tokenDigraphOneIso ⟨{v}, Finset.card_singleton v⟩ = v :=
  D.tokenDigraphOneIso.apply_symm_apply v

/-- For every `1`-element subset `S`, `{D.tokenDigraphOneIso S}` recovers `S.val`. -/
@[simp] theorem singleton_tokenDigraphOneIso_apply (D : Digraph V)
    (S : {S : Finset V // S.card = 1}) :
    ({D.tokenDigraphOneIso S} : Finset V) = S.val :=
  (Finset.card_eq_one.mp S.property).choose_spec.symm

/-- **Complement duality for token digraphs**: on a finite vertex type `V` with
`k ≤ Fintype.card V`, complementation `S ↦ V \ S` defines a canonical digraph isomorphism
`(D.tokenDigraph k).Iso (D.reverse.tokenDigraph (Fintype.card V - k))` without requiring
`[DecidableEq V]`. -/
noncomputable def tokenDigraphComplIso [Fintype V] (D : Digraph V) {k : ℕ}
    (hk : k ≤ Fintype.card V) :
    (D.tokenDigraph k).Iso (D.reverse.tokenDigraph (Fintype.card V - k)) := by
  classical
  have hstep : ∀ (E : Digraph V) {r s : ℕ} {A B : Finset V}
      (hAr : A.card = r) (hBr : B.card = r) (hAc : Aᶜ.card = s) (hBc : Bᶜ.card = s),
      (E.tokenDigraph r).Adj ⟨A, hAr⟩ ⟨B, hBr⟩ →
      (E.reverse.tokenDigraph s).Adj ⟨Aᶜ, hAc⟩ ⟨Bᶜ, hBc⟩ := by
    rintro E r s A B _ _ _ _ ⟨x, hxA, y, hyA, hxy, hB⟩
    refine ⟨y, Finset.mem_compl.mpr hyA, x, by simp [hxA], hxy, fun z ↦ ?_⟩
    simp only [Finset.mem_compl, hB z]
    refine ⟨fun hnot ↦ ?_, ?_⟩
    · by_cases hA : z ∈ A
      exacts [.inl (by_contra fun hzx ↦ hnot (.inr ⟨hA, hzx⟩)),
        .inr ⟨hA, fun hzy ↦ hnot (.inl hzy)⟩]
    · rintro (rfl | ⟨hzA, hzy⟩) (hxy_eq | ⟨hA, hne⟩)
      exacts [hyA (hxy_eq ▸ hxA), hne rfl, hzy hxy_eq, hzA hA]
  exact
    { toFun := fun S ↦ ⟨S.valᶜ, by rw [Finset.card_compl, S.property]⟩
      invFun := fun T ↦ ⟨T.valᶜ, by rw [Finset.card_compl, T.property]; omega⟩
      left_inv := fun S ↦ Subtype.ext (compl_compl S.val)
      right_inv := fun T ↦ Subtype.ext (compl_compl T.val)
      map_rel_iff' := fun {S T} ↦
        ⟨fun h ↦ by
          have h' := hstep D.reverse
            (by rw [Finset.card_compl, S.property]) (by rw [Finset.card_compl, T.property])
            (by rw [compl_compl, S.property]) (by rw [compl_compl, T.property]) h
          simpa only [reverse_reverse, compl_compl] using h',
         fun h ↦ hstep D S.property T.property
          (by rw [Finset.card_compl, S.property]) (by rw [Finset.card_compl, T.property]) h⟩ }

/-- Membership characterization of `tokenDigraphComplIso D hk S` (without `[DecidableEq V]`). -/
@[simp, grind =] theorem mem_tokenDigraphComplIso_apply [Fintype V] (D : Digraph V) {k : ℕ}
    (hk : k ≤ Fintype.card V) (S : {S : Finset V // S.card = k}) (v : V) :
    v ∈ (D.tokenDigraphComplIso hk S).val ↔ v ∉ S.val := by classical simp [tokenDigraphComplIso]

/-- Membership characterization of `(tokenDigraphComplIso D hk).symm T` (without
`[DecidableEq V]`). -/
@[simp, grind =] theorem mem_tokenDigraphComplIso_symm_apply [Fintype V] (D : Digraph V) {k : ℕ}
    (hk : k ≤ Fintype.card V) (T : {T : Finset V // T.card = Fintype.card V - k}) (v : V) :
    v ∈ ((D.tokenDigraphComplIso hk).symm T).val ↔ v ∉ T.val := by
  classical simp [tokenDigraphComplIso]

/-- Explicit `Finset.compl` formula for `tokenDigraphComplIso` when `[DecidableEq V]` is present. -/
theorem val_tokenDigraphComplIso_apply [Fintype V] [DecidableEq V] (D : Digraph V) {k : ℕ}
    (hk : k ≤ Fintype.card V) (S : {S : Finset V // S.card = k}) :
    (D.tokenDigraphComplIso hk S).val = S.valᶜ := by ext; simp

/-- Explicit `Finset.compl` formula for `(tokenDigraphComplIso D hk).symm` when `[DecidableEq V]`
is present. -/
theorem val_tokenDigraphComplIso_symm_apply [Fintype V] [DecidableEq V] (D : Digraph V) {k : ℕ}
    (hk : k ≤ Fintype.card V) (T : {T : Finset V // T.card = Fintype.card V - k}) :
    ((D.tokenDigraphComplIso hk).symm T).val = T.valᶜ := by ext; simp

end DefsAndBasicAlgebra

section JohnsonGraphBridges
variable {V : Type*}

/-- The `k`-token digraph of the complete digraph `⊤` is the bidirected Johnson graph
`(SimpleGraph.johnsonGraph V k).toDigraph`. -/
theorem tokenDigraph_top [DecidableEq V] (k : ℕ) :
    (⊤ : Digraph V).tokenDigraph k = (SimpleGraph.johnsonGraph V k).toDigraph := by
  ext S T
  rw [tokenDigraph_adj_iff_insert_erase, SimpleGraph.toDigraph_adj, SimpleGraph.johnsonGraph_adj]
  constructor
  · rintro ⟨x, hxS, y, hyS, -, hT⟩
    have hinter : S.val ∩ T.val = S.val.erase x := by
      ext z; rw [hT]; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun ⟨hzS, hz⟩ ↦ ⟨(hz.resolve_left fun hzy ↦ hyS (hzy ▸ hzS)).1, hzS⟩,
        fun ⟨hzx, hzS⟩ ↦ ⟨hzS, .inr ⟨hzx, hzS⟩⟩⟩
    rw [hinter, Finset.card_erase_add_one hxS, S.property]
  · intro hcard
    have hdiffS : (S.val \ T.val).card = 1 := by
      have h := Finset.card_sdiff_add_card_inter S.val T.val; rw [S.property] at h; omega
    have hdiffT : (T.val \ S.val).card = 1 := by
      have h := Finset.card_sdiff_add_card_inter T.val S.val
      rw [T.property, Finset.inter_comm] at h; omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hdiffS
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hdiffT
    have hx_mem : x ∈ S.val \ T.val := hx ▸ Finset.mem_singleton_self x
    have hy_mem : y ∈ T.val \ S.val := hy ▸ Finset.mem_singleton_self y
    have hxS : x ∈ S.val := (Finset.mem_sdiff.mp hx_mem).1
    have hyS : y ∉ S.val := (Finset.mem_sdiff.mp hy_mem).2
    refine ⟨x, hxS, y, hyS, trivial, ?_⟩
    ext z; simp only [Finset.mem_insert, Finset.mem_erase]
    refine ⟨fun hzT ↦ ?_, ?_⟩
    · by_cases hzS : z ∈ S.val
      · exact .inr ⟨fun hzx ↦ (Finset.mem_sdiff.mp (hzx ▸ hx_mem)).2 hzT, hzS⟩
      · exact .inl (Finset.mem_singleton.mp (hy ▸ Finset.mem_sdiff.mpr ⟨hzT, hzS⟩))
    · rintro (rfl | ⟨hzx, hzS⟩)
      · exact (Finset.mem_sdiff.mp hy_mem).1
      · exact by_contra fun hzT ↦
          hzx (Finset.mem_singleton.mp (hx ▸ Finset.mem_sdiff.mpr ⟨hzS, hzT⟩))

/-- The inclusive underlying simple graph of `(⊤ : Digraph V).tokenDigraph k` is the Johnson graph
`SimpleGraph.johnsonGraph V k`. -/
theorem toSimpleGraphInclusive_tokenDigraph_top [DecidableEq V] (k : ℕ) :
    ((⊤ : Digraph V).tokenDigraph k).toSimpleGraphInclusive = SimpleGraph.johnsonGraph V k := by
  rw [tokenDigraph_top, SimpleGraph.toSimpleGraphInclusive_toDigraph]

end JohnsonGraphBridges

section StrongConnectivity
variable {V : Type*}

private lemma list_head?_eq_getElem? (L : List V) : L.head? = L[0]? := by cases L <;> rfl

private lemma exists_nodup_isChain_of_reflTransGen {D : Digraph V} {u v : V}
    (h : ReflTransGen D.Adj u v) :
    ∃ P : List V, P ≠ [] ∧ P.Nodup ∧ P.IsChain D.Adj ∧
      P.head? = some u ∧ P.getLast? = some v := by
  classical
  induction h with
  | refl =>
    exact ⟨[u], List.cons_ne_nil _ _, List.nodup_singleton u, List.isChain_singleton u, rfl, rfl⟩
  | @tail x y _ hxy ih =>
    obtain ⟨L, hLne, hLnd, hLch, hLhead, hLlast⟩ := ih
    by_cases hy : y ∈ L
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      let P := L.take (i + 1)
      have hPlen : P.length = i + 1 := List.length_take_of_le (Nat.succ_le_of_lt hi)
      have hPne : P ≠ [] := List.length_pos_iff.mp (by omega)
      refine ⟨P, hPne, hLnd.sublist (List.take_sublist _ _), hLch.take _, ?_, ?_⟩
      · rw [list_head?_eq_getElem?, List.getElem?_take_of_lt (Nat.zero_lt_succ i),
          ← list_head?_eq_getElem?, hLhead]
      · rw [List.getLast?_eq_some_getLast hPne, Option.some_inj, List.getLast_eq_getElem]
        simp only [P, hPlen, Nat.add_sub_cancel, List.getElem_take]
    · refine ⟨L ++ [y], by simp,
        List.nodup_append.mpr ⟨hLnd, List.nodup_singleton y, fun a ha b hb hab ↦ ?_⟩,
        List.isChain_append.mpr ⟨hLch, List.isChain_singleton y, fun a ha b hb ↦ ?_⟩,
        by rw [List.head?_append_of_ne_nil _ hLne, hLhead], by simp⟩
      · exact hy (List.mem_singleton.mp hb ▸ hab ▸ ha)
      · have ha' : x = a := by simpa [hLlast] using ha
        have hb' : y = b := by simpa using hb
        rwa [← ha', ← hb']

private lemma reflTransGen_tokenDigraph_insert_step [DecidableEq V] {D : Digraph V} {k : ℕ}
    {u w : V} {A : Finset V} (hu : u ∉ A) (hw : w ∉ A) (hk : A.card + 1 = k) (hadj : D.Adj u w) :
    ReflTransGen (D.tokenDigraph k).Adj
      ⟨insert u A, by rw [Finset.card_insert_of_notMem hu, hk]⟩
      ⟨insert w A, by rw [Finset.card_insert_of_notMem hw, hk]⟩ := by
  by_cases hne : u = w
  · subst hne; exact .refl
  · exact .single (tokenDigraph_adj_iff_insert_erase.mpr ⟨u, Finset.mem_insert_self u A, w,
      by simp [Ne.symm hne, hw], hadj, by simp [Finset.erase_insert hu]⟩)

private lemma reflTransGen_tokenDigraph_insert_of_disjoint [DecidableEq V] {D : Digraph V}
    {k : ℕ} {P : List V} {u v : V} {A : Finset V}
    (hch : P.IsChain D.Adj) (hhead : P.head? = some u) (hlast : P.getLast? = some v)
    (hdisj : ∀ z ∈ P, z ∉ A) (hu : u ∉ A) (hv : v ∉ A) (hk : A.card + 1 = k) :
    ReflTransGen (D.tokenDigraph k).Adj
      ⟨insert u A, by rw [Finset.card_insert_of_notMem hu, hk]⟩
      ⟨insert v A, by rw [Finset.card_insert_of_notMem hv, hk]⟩ := by
  induction P generalizing u with
  | nil => simp at hhead
  | cons x rest ih =>
    have hxu : x = u := by simpa using hhead
    subst hxu
    cases rest with
    | nil => have hxv : x = v := by simpa using hlast
             subst hxv; exact .refl
    | cons w rest' =>
      have hw : w ∉ A := hdisj w (List.mem_cons_of_mem x (List.mem_cons_self ..))
      have hstep := List.isChain_cons_cons.mp hch
      exact (reflTransGen_tokenDigraph_insert_step hu hw hk hstep.1).trans
        (ih hstep.2 rfl (by simpa [List.getLast?_cons_cons] using hlast)
          (fun z hz ↦ hdisj z (List.mem_cons_of_mem x hz)) hw)

/-- **Single-token exchange along a duplicate-free directed path**: if `P` is a duplicate-free
directed path from `u` to `v` in `D` and `A` is a finite spectator set of size `k - 1` avoiding
both `u` and `v`, then `insert u A` reaches `insert v A` in `D.tokenDigraph k` (Fernandes et al.
2026). -/
theorem reflTransGen_tokenDigraph_insert_of_nodup_isChain [DecidableEq V] {D : Digraph V}
    {k : ℕ} {P : List V} {u v : V} {A : Finset V}
    (hPne : P ≠ []) (hnd : P.Nodup) (hch : P.IsChain D.Adj)
    (hhead : P.head? = some u) (hlast : P.getLast? = some v)
    (hu : u ∉ A) (hv : v ∉ A) (hk : A.card + 1 = k) :
    ReflTransGen (D.tokenDigraph k).Adj
      ⟨insert u A, by rw [Finset.card_insert_of_notMem hu, hk]⟩
      ⟨insert v A, by rw [Finset.card_insert_of_notMem hv, hk]⟩ := by
  suffices key : ∀ (n : ℕ) {P : List V} {u v : V} {A : Finset V},
      P.length = n → P ≠ [] → P.Nodup → P.IsChain D.Adj →
      P.head? = some u → P.getLast? = some v →
      (hu : u ∉ A) → (hv : v ∉ A) → (hk : A.card + 1 = k) →
      ReflTransGen (D.tokenDigraph k).Adj
        ⟨insert u A, by rw [Finset.card_insert_of_notMem hu, hk]⟩
        ⟨insert v A, by rw [Finset.card_insert_of_notMem hv, hk]⟩ from
    key P.length rfl hPne hnd hch hhead hlast hu hv hk
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P u v A hlen hPne hnd hch hhead hlast hu hv hk
    by_cases hdisj : ∀ z ∈ P, z ∉ A
    · exact reflTransGen_tokenDigraph_insert_of_disjoint hch hhead hlast hdisj hu hv hk
    · push Not at hdisj
      obtain ⟨z₀, hz₀P, hz₀A⟩ := hdisj
      have hlen_pos : 0 < P.length := List.length_pos_iff.mpr hPne
      have hP0 : P[0]'hlen_pos = u := by
        have h0 := list_head?_eq_getElem? P
        rw [hhead, List.getElem?_eq_getElem hlen_pos, Option.some_inj] at h0; exact h0.symm
      have hPlast : P[P.length - 1]'(Nat.sub_lt hlen_pos Nat.one_pos) = v := by
        rw [← List.getLast_eq_getElem hPne, ← Option.some_inj, ← List.getLast?_eq_some_getLast hPne]
        exact hlast
      let F : Finset (Fin P.length) := Finset.univ.filter fun i ↦ P[i.val] ∈ A
      have hFne : F.Nonempty := by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz₀P
        exact ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz₀A⟩⟩
      let r : Fin P.length := F.max' hFne
      let x : V := P[r.val]
      have hxA : x ∈ A := (Finset.mem_filter.mp (F.max'_mem hFne)).2
      have hr_pos : 0 < r.val := by
        by_contra hr0; have hr_eq : r.val = 0 := by omega
        exact hu ((by simp only [x, hr_eq, hP0] : x = u) ▸ hxA)
      have hr_lt : r.val + 1 < P.length := by
        have hr_bound := r.isLt; by_contra hr_ge; have hr_eq : r.val = P.length - 1 := by omega
        exact hv ((by simp only [x, hr_eq, hPlast] : x = v) ▸ hxA)
      have hnd_inj := List.nodup_iff_injective_getElem.mp hnd
      have huv_ne : u ≠ v := fun huv ↦ by
        have heq : (⟨0, hlen_pos⟩ : Fin P.length) =
            ⟨P.length - 1, Nat.sub_lt hlen_pos Nat.one_pos⟩ :=
          hnd_inj (by simp only [hP0, hPlast, huv])
        have hval := congrArg Fin.val heq; dsimp only at hval; omega
      have hmax : ∀ (j : ℕ) (hj : j < P.length), r.val < j → P[j]'hj ∉ A := fun j hj hrj hmem ↦ by
        have hle : j ≤ r.val := Fin.le_iff_val_le_val.mp
          (F.le_max' ⟨j, hj⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩))
        omega
      let A₁ : Finset V := insert u (A.erase x)
      have hu_er : u ∉ A.erase x := fun h ↦ hu (Finset.mem_of_mem_erase h)
      have hA₁_card : A₁.card + 1 = k := by
        rw [Finset.card_insert_of_notMem hu_er, Finset.card_erase_add_one hxA, hk]
      have hxA₁ : x ∉ A₁ := by
        simp only [A₁, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
        exact ⟨fun hxu ↦ hu (hxu ▸ hxA), fun hne ↦ (hne rfl).elim⟩
      have hvA₁ : v ∉ A₁ := by
        simp only [A₁, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
        exact ⟨huv_ne.symm, fun _ hv' ↦ hv hv'⟩
      let Psuf : List V := P.drop r.val
      have hPsuf_len : Psuf.length = P.length - r.val := List.length_drop
      have hPsuf_pos : 0 < Psuf.length := by omega
      have hPsuf_ne : Psuf ≠ [] := List.length_pos_iff.mp hPsuf_pos
      have hPsuf_head : Psuf.head? = some x := by
        rw [list_head?_eq_getElem?, List.getElem?_eq_getElem hPsuf_pos]; simp [Psuf, x]
      have hPsuf_last : Psuf.getLast? = some v := by
        rw [List.getLast?_eq_some_getLast hPsuf_ne, Option.some_inj, List.getLast_eq_getElem]
        simp only [Psuf, List.getElem_drop, hPsuf_len]; convert hPlast using 2; omega
      have hPsuf_disj : ∀ z ∈ Psuf, z ∉ A₁ := by
        intro z hz hzA₁; obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hz
        have hj : r.val + t < P.length := by rw [hPsuf_len] at ht; omega
        rw [show Psuf[t]'ht = P[r.val + t]'hj from List.getElem_drop] at hzA₁
        simp only [A₁, Finset.mem_insert, Finset.mem_erase] at hzA₁
        rcases hzA₁ with hPu | ⟨hne_x, hPA⟩
        · have heq : (⟨r.val + t, hj⟩ : Fin P.length) = ⟨0, hlen_pos⟩ :=
            hnd_inj (by simp only [hP0, hPu])
          have hval := congrArg Fin.val heq; dsimp only at hval; omega
        · by_cases ht0 : t = 0
          · subst ht0; exact hne_x rfl
          · exact hmax (r.val + t) hj (by omega) hPA
      have hwalk₁ := reflTransGen_tokenDigraph_insert_of_disjoint (hch.drop r.val)
        hPsuf_head hPsuf_last hPsuf_disj hxA₁ hvA₁ hA₁_card
      let A₂ : Finset V := insert v (A.erase x)
      have hv_er : v ∉ A.erase x := fun h ↦ hv (Finset.mem_of_mem_erase h)
      have hA₂_card : A₂.card + 1 = k := by
        rw [Finset.card_insert_of_notMem hv_er, Finset.card_erase_add_one hxA, hk]
      have huA₂ : u ∉ A₂ := by
        simp only [A₂, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
        exact ⟨huv_ne, fun _ hu' ↦ hu hu'⟩
      have hxA₂ : x ∉ A₂ := by
        simp only [A₂, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
        exact ⟨fun hxv ↦ hv (hxv ▸ hxA), fun hne ↦ (hne rfl).elim⟩
      let Ppre : List V := P.take (r.val + 1)
      have hPpre_len : Ppre.length = r.val + 1 := List.length_take_of_le (Nat.le_of_lt hr_lt)
      have hPpre_pos : 0 < Ppre.length := by omega
      have hPpre_ne : Ppre ≠ [] := List.length_pos_iff.mp hPpre_pos
      have hPpre_head : Ppre.head? = some u := by
        rw [list_head?_eq_getElem?, List.getElem?_eq_getElem hPpre_pos]; simp [Ppre, hP0]
      have hPpre_last : Ppre.getLast? = some x := by
        rw [List.getLast?_eq_some_getLast hPpre_ne, Option.some_inj, List.getLast_eq_getElem]
        simp [Ppre, hPpre_len, x]
      have hwalk₂ := ih (r.val + 1) (hlen ▸ hr_lt) hPpre_len hPpre_ne
        (hnd.sublist (List.take_sublist _ _)) (hch.take _) hPpre_head hPpre_last huA₂ hxA₂ hA₂_card
      have hstart : (⟨insert u A, by rw [Finset.card_insert_of_notMem hu, hk]⟩ :
          {S : Finset V // S.card = k}) =
          ⟨insert x A₁, by rw [Finset.card_insert_of_notMem hxA₁, hA₁_card]⟩ :=
        Subtype.ext
          ((Finset.insert_comm x u (A.erase x)).trans
            (congrArg (insert u) (Finset.insert_erase hxA))).symm
      have hmid : (⟨insert v A₁, by rw [Finset.card_insert_of_notMem hvA₁, hA₁_card]⟩ :
          {S : Finset V // S.card = k}) =
          ⟨insert u A₂, by rw [Finset.card_insert_of_notMem huA₂, hA₂_card]⟩ :=
        Subtype.ext (Finset.insert_comm v u (A.erase x))
      have hend : (⟨insert x A₂, by rw [Finset.card_insert_of_notMem hxA₂, hA₂_card]⟩ :
          {S : Finset V // S.card = k}) =
          ⟨insert v A, by rw [Finset.card_insert_of_notMem hv, hk]⟩ :=
        Subtype.ext
          ((Finset.insert_comm x v (A.erase x)).trans
            (congrArg (insert v) (Finset.insert_erase hxA)))
      rw [hstart, ← hend]; rw [hmid] at hwalk₁
      exact hwalk₁.trans hwalk₂

/-- **Strong connectivity of token digraphs (sufficiency)**: for any vertex type `V` (possibly
infinite or empty), any strongly connected digraph `D` on `V`, and any `k : ℕ`, the `k`-token
digraph `D.tokenDigraph k` is strongly connected (Fernandes et al. 2026). -/
theorem IsStronglyConnected.tokenDigraph {D : Digraph V} (hD : D.IsStronglyConnected) (k : ℕ) :
    (D.tokenDigraph k).IsStronglyConnected := by
  classical
  rw [isStronglyConnected_iff_forall_reflTransGen]
  intro S T
  suffices hdiff : ∀ (d : ℕ) (S : {S : Finset V // S.card = k}),
      (S.val \ T.val).card = d → ReflTransGen (D.tokenDigraph k).Adj S T from
    hdiff (S.val \ T.val).card S rfl
  intro d
  induction d with
  | zero =>
    intro S hd
    have hsub : S.val ⊆ T.val := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hd)
    exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [S.property, T.property])) ▸ .refl
  | succ m ih =>
    intro S hd
    obtain ⟨u, hu_diff⟩ := Finset.card_pos.mp (by omega : 0 < (S.val \ T.val).card)
    have hdT : 0 < (T.val \ S.val).card := by
      have h1 := Finset.card_sdiff_add_card_inter S.val T.val
      have h2 := Finset.card_sdiff_add_card_inter T.val S.val
      rw [S.property] at h1; rw [T.property, Finset.inter_comm] at h2; omega
    obtain ⟨v, hv_diff⟩ := Finset.card_pos.mp hdT
    have huS : u ∈ S.val := (Finset.mem_sdiff.mp hu_diff).1
    have hvT : v ∈ T.val := (Finset.mem_sdiff.mp hv_diff).1
    have hvS : v ∉ S.val := (Finset.mem_sdiff.mp hv_diff).2
    let A : Finset V := S.val.erase u
    have huA : u ∉ A := Finset.notMem_erase u S.val
    have hvA : v ∉ A := fun h ↦ hvS (Finset.mem_of_mem_erase h)
    have hk : A.card + 1 = k := by rw [Finset.card_erase_add_one huS, S.property]
    obtain ⟨P, hPne, hnd, hch, hhead, hlast⟩ :=
      exists_nodup_isChain_of_reflTransGen (hD.reflTransGen u v)
    let S' : {S : Finset V // S.card = k} :=
      ⟨insert v A, by rw [Finset.card_insert_of_notMem hvA, hk]⟩
    have hS_eq : S = ⟨insert u A, by rw [Finset.card_insert_of_notMem huA, hk]⟩ :=
      Subtype.ext (Finset.insert_erase huS).symm
    have hwalk₁ : ReflTransGen (D.tokenDigraph k).Adj S S' := by
      rw [hS_eq]
      exact reflTransGen_tokenDigraph_insert_of_nodup_isChain
        hPne hnd hch hhead hlast huA hvA hk
    have hdiff_S' : S'.val \ T.val = (S.val \ T.val).erase u := by
      ext z
      simp only [S', A, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun ⟨hz, hzT⟩ ↦
        ⟨(hz.resolve_left fun hzv ↦ hzT (hzv ▸ hvT)).1,
         ⟨(hz.resolve_left fun hzv ↦ hzT (hzv ▸ hvT)).2, hzT⟩⟩,
        fun ⟨hzu, hzS, hzT⟩ ↦ ⟨.inr ⟨hzu, hzS⟩, hzT⟩⟩
    have hd' : (S'.val \ T.val).card = m := by
      have hcard := Finset.card_erase_add_one hu_diff
      rw [← hdiff_S'] at hcard; omega
    exact hwalk₁.trans (ih S' hd')

/-- **Strong connectivity of token digraphs (necessity)**: on a finite vertex type `V`, if
`1 ≤ k < Fintype.card V` and `D.tokenDigraph k` is strongly connected, then `D` is strongly
connected (Fernandes et al. 2026). -/
theorem isStronglyConnected_of_tokenDigraph [Fintype V] {D : Digraph V} {k : ℕ}
    (hk₁ : 1 ≤ k) (hk₂ : k < Fintype.card V)
    (hT : (D.tokenDigraph k).IsStronglyConnected) : D.IsStronglyConnected := by
  classical
  rw [isStronglyConnected_iff_forall_reflTransGen]
  intro u₀ v₀
  by_contra hnot
  let R : Finset V := Finset.univ.filter fun w ↦ ReflTransGen D.Adj u₀ w
  have hu₀ : u₀ ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, .refl⟩
  have hv₀ : v₀ ∈ Rᶜ := Finset.mem_compl.mpr fun h ↦ hnot (Finset.mem_filter.mp h).2
  have hR_pos : 1 ≤ R.card := Finset.one_le_card.mpr ⟨u₀, hu₀⟩
  have hRc_pos : 1 ≤ (Rᶜ).card := Finset.one_le_card.mpr ⟨v₀, hv₀⟩
  have hsum : R.card + (Rᶜ).card = Fintype.card V := Finset.card_add_card_compl R
  have hout : ∀ {x y : V}, x ∈ R → D.Adj x y → y ∈ R := fun hx hxy ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hx).2).tail hxy⟩
  have hstep : ∀ {S T : {S : Finset V // S.card = k}},
      (D.tokenDigraph k).Adj S T → (S.val ∩ R).card ≤ (T.val ∩ R).card := by
    intro S T hadj
    obtain ⟨x, hxS, y, hyS, hxy, hTeq⟩ := tokenDigraph_adj_iff_insert_erase.mp hadj
    by_cases hxR : x ∈ R
    · have hyR : y ∈ R := hout hxR hxy
      have hsub : insert y ((S.val ∩ R).erase x) ⊆ T.val ∩ R := by
        intro z hz; rw [hTeq]
        simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_inter] at hz ⊢
        rcases hz with rfl | ⟨hzx, hzS, hzR⟩
        exacts [⟨.inl rfl, hyR⟩, ⟨.inr ⟨hzx, hzS⟩, hzR⟩]
      have hy_not : y ∉ (S.val ∩ R).erase x := fun h ↦
        hyS (Finset.mem_inter.mp (Finset.mem_of_mem_erase h)).1
      have hxSR : x ∈ S.val ∩ R := Finset.mem_inter.mpr ⟨hxS, hxR⟩
      calc
        (S.val ∩ R).card = ((S.val ∩ R).erase x).card + 1 :=
          (Finset.card_erase_add_one hxSR).symm
        _ = (insert y ((S.val ∩ R).erase x)).card :=
          (Finset.card_insert_of_notMem hy_not).symm
        _ ≤ (T.val ∩ R).card := Finset.card_le_card hsub
    · refine Finset.card_le_card fun z hz ↦ ?_
      rw [hTeq]
      obtain ⟨hzS, hzR⟩ := Finset.mem_inter.mp hz
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun hzx ↦ hxR (hzx ▸ hzR), hzS⟩), hzR⟩
  have hwalk_mono : ∀ {S T : {S : Finset V // S.card = k}},
      ReflTransGen (D.tokenDigraph k).Adj S T → (S.val ∩ R).card ≤ (T.val ∩ R).card := by
    intro S T hw
    induction hw with
    | refl => exact le_rfl
    | tail _ hadj ih => exact ih.trans (hstep hadj)
  let a : ℕ := min k R.card
  let b : ℕ := min k (Rᶜ).card
  obtain ⟨A₁, hA₁R, hA₁_card⟩ := Finset.exists_subset_card_eq (Nat.min_le_right k R.card)
  obtain ⟨B₁, hB₁Rc, hB₁_card⟩ := Finset.exists_subset_card_eq (by omega : k - a ≤ (Rᶜ).card)
  let Smax : {S : Finset V // S.card = k} :=
    ⟨A₁ ∪ B₁, by
      rw [Finset.card_union_of_disjoint (Disjoint.mono hA₁R hB₁Rc disjoint_compl_right),
        hA₁_card, hB₁_card]; omega⟩
  have hSmax_ge : a ≤ (Smax.val ∩ R).card := by
    dsimp only [a]; rw [← hA₁_card]
    exact Finset.card_le_card (Finset.subset_inter Finset.subset_union_left hA₁R)
  obtain ⟨B₂, hB₂Rc, hB₂_card⟩ := Finset.exists_subset_card_eq (Nat.min_le_right k (Rᶜ).card)
  obtain ⟨A₂, hA₂R, hA₂_card⟩ := Finset.exists_subset_card_eq (by omega : k - b ≤ R.card)
  let Smin : {S : Finset V // S.card = k} :=
    ⟨A₂ ∪ B₂, by
      rw [Finset.card_union_of_disjoint (Disjoint.mono hA₂R hB₂Rc disjoint_compl_right),
        hA₂_card, hB₂_card]; omega⟩
  have hSmin_le : (Smin.val ∩ R).card ≤ k - b := by
    rw [← hA₂_card]; refine Finset.card_le_card fun z hz ↦ ?_
    obtain ⟨hzU, hzR⟩ := Finset.mem_inter.mp hz
    exact (Finset.mem_union.mp hzU).resolve_right fun hzB₂ ↦
      (Finset.mem_compl.mp (hB₂Rc hzB₂)) hzR
  have hle : a ≤ k - b :=
    hSmax_ge.trans ((hwalk_mono (hT.reflTransGen Smax Smin)).trans hSmin_le)
  omega

/-- **Strong connectivity characterization for token digraphs**: for any finite vertex type `V`,
any digraph `D` on `V`, and any `1 ≤ k < Fintype.card V`, the `k`-token digraph `D.tokenDigraph k`
is strongly connected if and only if `D` is strongly connected (Fernandes et al. 2026). -/
theorem isStronglyConnected_tokenDigraph_iff [Fintype V] {D : Digraph V} {k : ℕ}
    (hk₁ : 1 ≤ k) (hk₂ : k < Fintype.card V) :
    (D.tokenDigraph k).IsStronglyConnected ↔ D.IsStronglyConnected :=
  ⟨isStronglyConnected_of_tokenDigraph hk₁ hk₂, fun h ↦ h.tokenDigraph k⟩

end StrongConnectivity

section Witnesses
variable {V : Type*}

/-- At `k = 0`, `D.tokenDigraph 0` is vacuously strongly connected for every digraph `D` (the
unique `0`-subset is `∅`). -/
theorem isStronglyConnected_tokenDigraph_zero (D : Digraph V) :
    (D.tokenDigraph 0).IsStronglyConnected := by
  have : Subsingleton {S : Finset V // S.card = 0} :=
    ⟨fun S T ↦ Subtype.ext ((Finset.card_eq_zero.mp S.property).trans
      (Finset.card_eq_zero.mp T.property).symm)⟩
  exact isStronglyConnected_of_subsingleton _

/-- At `k = Fintype.card V`, `D.tokenDigraph (Fintype.card V)` is vacuously strongly connected for
every digraph `D` (the unique `|V|`-subset is `Finset.univ`). -/
theorem isStronglyConnected_tokenDigraph_card [Fintype V] (D : Digraph V) :
    (D.tokenDigraph (Fintype.card V)).IsStronglyConnected := by
  classical
  have : Subsingleton {S : Finset V // S.card = Fintype.card V} :=
    ⟨fun S T ↦ Subtype.ext ((Finset.eq_univ_of_card S.val S.property).trans
      (Finset.eq_univ_of_card T.val T.property).symm)⟩
  exact isStronglyConnected_of_subsingleton _

/-- Whenever `Fintype.card V < k`, `D.tokenDigraph k` has an empty vertex set and is vacuously
strongly connected. -/
theorem isStronglyConnected_tokenDigraph_of_card_lt [Fintype V] (D : Digraph V) {k : ℕ}
    (hk : Fintype.card V < k) : (D.tokenDigraph k).IsStronglyConnected := by
  have : Subsingleton {S : Finset V // S.card = k} :=
    ⟨fun S _ ↦ by have hle := S.val.card_le_univ; have hs := S.property; omega⟩
  exact isStronglyConnected_of_subsingleton _

/-- Lower-bound sharpness (`1 ≤ k`) in `isStronglyConnected_tokenDigraph_iff`: on `Fin 2`,
`(⊥ : Digraph (Fin 2)).tokenDigraph 0` is strongly connected whereas `(⊥ : Digraph (Fin 2))` is not
strongly connected. -/
theorem isStronglyConnected_tokenDigraph_bot_fin_two_zero :
    ((⊥ : Digraph (Fin 2)).tokenDigraph 0).IsStronglyConnected ∧
      ¬ (⊥ : Digraph (Fin 2)).IsStronglyConnected :=
  ⟨isStronglyConnected_tokenDigraph_zero ⊥, not_isStronglyConnected_bot_of_nontrivial⟩

/-- Upper-bound sharpness (`k < Fintype.card V`) in `isStronglyConnected_tokenDigraph_iff`: on
`Fin 2`, `(⊥ : Digraph (Fin 2)).tokenDigraph 2` is strongly connected whereas
`(⊥ : Digraph (Fin 2))` is not strongly connected. -/
theorem isStronglyConnected_tokenDigraph_bot_fin_two_two :
    ((⊥ : Digraph (Fin 2)).tokenDigraph 2).IsStronglyConnected ∧
      ¬ (⊥ : Digraph (Fin 2)).IsStronglyConnected :=
  ⟨by have h := isStronglyConnected_tokenDigraph_card (⊥ : Digraph (Fin 2))
      rwa [Fintype.card_fin] at h,
   not_isStronglyConnected_bot_of_nontrivial⟩

/-- Concrete nontrivial positive witness on `Fin 3` at `k = 2`: the directed `3`-cycle
`0 → 1 → 2 → 0` is oriented, non-symmetric, and strongly connected, and its `2`-token digraph is
oriented, non-symmetric, and strongly connected with the explicit `3`-cycle of arcs
`{0, 1} → {0, 2} → {1, 2} → {0, 1}`. -/
theorem isStronglyConnected_tokenDigraph_directedCycle_fin_three_two :
    let C₃ : Digraph (Fin 3) := ofArcSet {(0, 1), (1, 2), (2, 0)}
    C₃.IsOriented ∧ ¬ C₃.IsSymmetric ∧ C₃.IsStronglyConnected ∧
      (C₃.tokenDigraph 2).IsOriented ∧ ¬ (C₃.tokenDigraph 2).IsSymmetric ∧
      (C₃.tokenDigraph 2).IsStronglyConnected ∧
      (C₃.tokenDigraph 2).Adj ⟨{0, 1}, by decide⟩ ⟨{0, 2}, by decide⟩ ∧
      (C₃.tokenDigraph 2).Adj ⟨{0, 2}, by decide⟩ ⟨{1, 2}, by decide⟩ ∧
      (C₃.tokenDigraph 2).Adj ⟨{1, 2}, by decide⟩ ⟨{0, 1}, by decide⟩ := by
  intro C₃
  have hadj_dec : ∀ u v : Fin 3,
      C₃.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := fun u v ↦ by
    simp only [C₃, ofArcSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  have hor : C₃.IsOriented := by
    rw [isOriented_iff]; intro u v huv hvu; rw [hadj_dec] at huv hvu; omega
  have hnsymm : ¬ C₃.IsSymmetric := fun hsymm ↦ by
    have h10 : C₃.Adj 1 0 := isSymmetric_iff.mp hsymm ((hadj_dec 0 1).mpr (.inl ⟨rfl, rfl⟩))
    rw [hadj_dec] at h10; omega
  have hsc : C₃.IsStronglyConnected := by
    rw [isStronglyConnected_iff_forall_reflTransGen]
    have h01 : C₃.Adj 0 1 := (hadj_dec 0 1).mpr (.inl ⟨rfl, rfl⟩)
    have h12 : C₃.Adj 1 2 := (hadj_dec 1 2).mpr (.inr (.inl ⟨rfl, rfl⟩))
    have h20 : C₃.Adj 2 0 := (hadj_dec 2 0).mpr (.inr (.inr ⟨rfl, rfl⟩))
    intro u v; fin_cases u <;> fin_cases v
    exacts [.refl, .single h01, (ReflTransGen.single h01).tail h12,
      (ReflTransGen.single h12).tail h20, .refl, .single h12, .single h20,
      (ReflTransGen.single h20).tail h01, .refl]
  have hntsymm : ¬ (C₃.tokenDigraph 2).IsSymmetric := by
    rw [isSymmetric_tokenDigraph_iff (by omega) (by simp)]; exact hnsymm
  exact ⟨hor, hnsymm, hsc, hor.tokenDigraph 2, hntsymm, hsc.tokenDigraph 2,
    tokenDigraph_adj_iff_insert_erase.mpr
      ⟨1, by decide, 2, by decide, (hadj_dec 1 2).mpr (.inr (.inl ⟨rfl, rfl⟩)), by decide⟩,
    tokenDigraph_adj_iff_insert_erase.mpr
      ⟨0, by decide, 1, by decide, (hadj_dec 0 1).mpr (.inl ⟨rfl, rfl⟩), by decide⟩,
    tokenDigraph_adj_iff_insert_erase.mpr
      ⟨2, by decide, 0, by decide, (hadj_dec 2 0).mpr (.inr (.inr ⟨rfl, rfl⟩)), by decide⟩⟩

end Witnesses
end Digraph

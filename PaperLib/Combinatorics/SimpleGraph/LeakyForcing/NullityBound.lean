module

public import PaperLib.Combinatorics.GrundyDomination.ZeroForcing
public import PaperLib.Combinatorics.SimpleGraph.MinimumRank

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Maximum Nullity, Subgraph Edge-Covering Bounds, and the Zero Forcing Bound

This module develops reusable linear-algebraic and combinatorial theory connecting the symmetric
matrix pattern class `SimpleGraph.symmPattern`, the minimum rank `SimpleGraph.minRank`, subgraph
edge coverings, and the zero forcing number `SimpleGraph.zeroForcingNumber`:

1. **Maximum nullity (`PaperLib.SimpleGraph.maxNullity`)**: the maximum kernel dimension of
   `A.mulVecLin` over `A ∈ G.symmPattern K`, the exact rank-nullity identity
   `G.minRank K + PaperLib.SimpleGraph.maxNullity G K = Fintype.card V`, isomorphism invariance,
   and closed-form evaluations on empty, complete, and path graphs.
2. **Exact minimum rank and maximum nullity of $C_4$**: field-independent evaluations
   `(cycleGraph 4).minRank K = 2` and `PaperLib.SimpleGraph.maxNullity (cycleGraph 4) K = 2`
   valid over every field `K` (including $\mathbb{F}_2$).
3. **Fallat-Hogben subgraph edge-covering subadditivity**: zero-padded matrix extension
   `PaperLib.SimpleGraph.Subgraph.padMatrix` preserving symmetry, off-diagonal support, and matrix
   rank, yielding `G.minRank K ≤ ∑ i, (H i).coe.minRank K` for edge-disjoint subgraph covers over
   any field `K` and for arbitrary (possibly overlapping) subgraph edge covers over any infinite
   field `K`.
4. **AIM Minimum Rank - Special Graphs Work Group bound**: every zero forcing set `B` bounds the
   nullity of every `A ∈ G.symmPattern K` by `B.ncard`, giving
   `PaperLib.SimpleGraph.maxNullity G K ≤ G.zeroForcingNumber` and
   `Fintype.card V ≤ G.minRank K + G.zeroForcingNumber`.
5. **Concrete witnesses**: exact zero forcing number `(cycleGraph 4).zeroForcingNumber = 2`,
   equality witnesses on `cycleGraph 4` and `pathGraph 3`, and edge-cover witnesses.

## Main definitions

- `PaperLib.SimpleGraph.maxNullity`: maximum kernel dimension of `A.mulVecLin` over
  `A ∈ G.symmPattern K`.
- `PaperLib.SimpleGraph.IsSubgraphEdgeCover`: predicate that a family of subgraphs covers all edges
  of `G`.
- `PaperLib.SimpleGraph.Subgraph.padMatrix`: zero-padded extension of a matrix on `H'.verts` to
  `V × V`.
- `PaperLib.SimpleGraph.kerRestrictLinearMap`: coordinate restriction from `ker A.mulVecLin` to
  `B → K`.
- `PaperLib.SimpleGraph.pathGraphThreeEdgeCover`: two-edge subgraph cover of `pathGraph 3`.

## Main results

- **Maximum nullity**: `PaperLib.SimpleGraph.maxNullity_def`,
  `PaperLib.SimpleGraph.bddAbove_symmPattern_nullity`, `PaperLib.SimpleGraph.le_maxNullity`,
  `PaperLib.SimpleGraph.maxNullity_le_iff`, `PaperLib.SimpleGraph.le_maxNullity_iff`,
  `PaperLib.SimpleGraph.exists_mem_symmPattern_nullity_eq`,
  `PaperLib.SimpleGraph.maxNullity_le_card`, `PaperLib.SimpleGraph.maxNullity_isEmpty`,
  `PaperLib.SimpleGraph.minRank_add_maxNullity_eq_card`,
  `PaperLib.SimpleGraph.finrank_ker_eq_maxNullity_iff_rank_eq_minRank`,
  `PaperLib.SimpleGraph.maxNullity_iso_eq`, `PaperLib.SimpleGraph.maxNullity_equiv_eq`,
  `PaperLib.SimpleGraph.one_le_maxNullity_of_pos`, `PaperLib.SimpleGraph.maxNullity_eq_zero_iff`,
  `PaperLib.SimpleGraph.maxNullity_bot`, `PaperLib.SimpleGraph.maxNullity_top`,
  `PaperLib.SimpleGraph.maxNullity_top_of_card_le_one`,
  `PaperLib.SimpleGraph.maxNullity_pathGraph`, `PaperLib.SimpleGraph.maxNullity_pathGraph_of_pos`,
  `PaperLib.SimpleGraph.IsTree.maxNullity_eq_one_of_degree_le_two`.
- **Four-cycle evaluations**: `PaperLib.SimpleGraph.minRank_cycleGraph_four`,
  `PaperLib.SimpleGraph.maxNullity_cycleGraph_four`.
- **Subgraph edge covers, zero-padding, and Fallat-Hogben subadditivity**:
  `PaperLib.SimpleGraph.isSubgraphEdgeCover_def`, `PaperLib.SimpleGraph.isSubgraphEdgeCover_iff`,
  `PaperLib.SimpleGraph.isSubgraphEdgeCover_iff_adj`,
  `PaperLib.SimpleGraph.IsSubgraphEdgeCover.of_iUnion_eq`,
  `PaperLib.SimpleGraph.IsSubgraphEdgeCover.iUnion_eq`,
  `PaperLib.SimpleGraph.Subgraph.padMatrix_def`,
  `PaperLib.SimpleGraph.Subgraph.padMatrix_apply_coe`,
  `PaperLib.SimpleGraph.Subgraph.padMatrix_apply_of_mem`,
  `PaperLib.SimpleGraph.Subgraph.padMatrix_apply_of_notMem_left`,
  `PaperLib.SimpleGraph.Subgraph.padMatrix_apply_of_notMem_right`,
  `PaperLib.SimpleGraph.Subgraph.isSymm_padMatrix`,
  `PaperLib.SimpleGraph.Subgraph.padMatrix_ne_zero_iff_adj`,
  `PaperLib.SimpleGraph.Subgraph.padMatrix_mem_symmPattern_spanningCoe`,
  `PaperLib.SimpleGraph.Subgraph.rank_padMatrix`,
  `PaperLib.SimpleGraph.Subgraph.finrank_ker_padMatrix`,
  `PaperLib.SimpleGraph.Subgraph.minRank_spanningCoe`,
  `PaperLib.SimpleGraph.Subgraph.maxNullity_spanningCoe`,
  `PaperLib.SimpleGraph.sum_padMatrix_mem_symmPattern_of_pairwise_disjoint_edgeSet`,
  `PaperLib.SimpleGraph.minRank_le_sum_of_pairwise_disjoint_edgeSet`,
  `PaperLib.SimpleGraph.card_le_maxNullity_add_sum_minRank_of_pairwise_disjoint_edgeSet`,
  `PaperLib.SimpleGraph.exists_finset_sum_pow_smul_padMatrix_mem_symmPattern`,
  `PaperLib.SimpleGraph.exists_sum_pow_smul_padMatrix_mem_symmPattern`,
  `PaperLib.SimpleGraph.minRank_le_sum_of_isSubgraphEdgeCover`,
  `PaperLib.SimpleGraph.card_le_maxNullity_add_sum_minRank_of_isSubgraphEdgeCover`.
- **AIM nullity / zero forcing bound**:
  `PaperLib.SimpleGraph.eq_zero_on_zeroForcingStep_of_mulVec_eq_zero`,
  `PaperLib.SimpleGraph.eq_zero_on_zeroForcingClosure_of_mulVec_eq_zero`,
  `PaperLib.SimpleGraph.kerRestrictLinearMap_def`,
  `PaperLib.SimpleGraph.kerRestrictLinearMap_apply`,
  `PaperLib.SimpleGraph.kerRestrictLinearMap_injective_of_isZeroForcingSet`,
  `PaperLib.SimpleGraph.finrank_ker_le_ncard_of_isZeroForcingSet`,
  `PaperLib.SimpleGraph.maxNullity_le_zeroForcingNumber`,
  `PaperLib.SimpleGraph.card_le_minRank_add_zeroForcingNumber`,
  `PaperLib.SimpleGraph.maxNullity_eq_zeroForcingNumber_of_isZeroForcingSet_of_ncard_le`.
- **Concrete witnesses**: `PaperLib.SimpleGraph.isZeroForcingSet_cycleGraph_four_pair`,
  `PaperLib.SimpleGraph.zeroForcingNumber_cycleGraph_four`,
  `PaperLib.SimpleGraph.not_isZeroForcingSet_cycleGraph_four_singleton`,
  `PaperLib.SimpleGraph.maxNullity_cycleGraph_four_eq_zeroForcingNumber`,
  `PaperLib.SimpleGraph.maxNullity_pathGraph_three`,
  `PaperLib.SimpleGraph.zeroForcingNumber_pathGraph_three`,
  `PaperLib.SimpleGraph.maxNullity_pathGraph_three_eq_zeroForcingNumber`,
  `PaperLib.SimpleGraph.isSubgraphEdgeCover_pathGraph_three_edges`,
  `PaperLib.SimpleGraph.pairwise_disjoint_pathGraphThreeEdgeCover`,
  `PaperLib.SimpleGraph.minRank_pathGraph_three_eq_sum_edgeCover`,
  `PaperLib.SimpleGraph.not_isSubgraphEdgeCover_pathGraph_three_single_edge`.

## References

- R. B. Bapat, *Graphs and Matrices*, Universitext, Springer London, 2010.
  DOI: `10.1007/978-1-4471-6569-9`.
- L. Hogben, J. Lin, and B. Shader, *Inverse Problems and Zero Forcing for Graphs*,
  Mathematical Surveys and Monographs, vol. 270, American Mathematical Society, 2022.
  DOI: `10.1090/surv/270`.
- L.-H. Huang, G. J. Chang, and H.-G. Yeh, *On minimum rank and zero forcing sets of a graph*,
  Linear Algebra and its Applications (2010). DOI: `10.1016/j.laa.2010.01.001`.
- F. Barioli, W. Barrett, S. M. Fallat, H. T. Hall, L. Hogben, B. Shader, P. van den Driessche,
  and H. van der Holst, *Parameters Related to Tree-Width, Zero Forcing, and Maximum Nullity of a
  Graph*, Journal of Graph Theory (2012). DOI: `10.1002/jgt.21637`.
- D. D. Row, *A technique for computing the zero forcing number of a graph with a cut-vertex*,
  Linear Algebra and its Applications (2011). DOI: `10.1016/j.laa.2011.05.012`.
* Ryan Moruzzi Jr, Sagar Shah, Aaditeya Tripathi, *Leaky Zero Forcing on Subgraphs of
  $d$-dimensional Grid Graphs with an Application to Diamond Rectangles*, arXiv:2509.21529
  (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph _root_.Matrix

/-! ### 1. Maximum Nullity and Rank-Nullity Duality -/

section MaxNullity

variable {V : Type*}

/-- The **maximum nullity** $M(G; K)$ of a finite simple graph `G` over a field `K`: the maximum
dimension of `LinearMap.ker A.mulVecLin` attained by a symmetric matrix `A ∈ G.symmPattern K`. -/
noncomputable def maxNullity (G : SimpleGraph V) (K : Type*) [Fintype V] [Field K] : ℕ :=
  sSup { n : ℕ | ∃ A ∈ G.symmPattern K, Module.finrank K (LinearMap.ker A.mulVecLin) = n }

/-- Definitional expansion of `PaperLib.SimpleGraph.maxNullity`. -/
theorem maxNullity_def (G : SimpleGraph V) (K : Type*) [Fintype V] [Field K] :
    maxNullity G K =
      sSup { n : ℕ | ∃ A ∈ G.symmPattern K, Module.finrank K (LinearMap.ker A.mulVecLin) = n } := by
  rfl

/-- The set of nullities of matrices in `G.symmPattern K` is bounded above by `Fintype.card V`. -/
theorem bddAbove_symmPattern_nullity (G : SimpleGraph V) (K : Type*) [Fintype V] [Field K] :
    BddAbove
      { n : ℕ | ∃ A ∈ G.symmPattern K, Module.finrank K (LinearMap.ker A.mulVecLin) = n } := by
  refine ⟨Fintype.card V, fun n ⟨A, _, hn⟩ ↦ hn ▸ ?_⟩
  exact _root_.Matrix.finrank_ker_mulVecLin_le_card A

/-- Every matrix `A ∈ G.symmPattern K` lower-bounds `PaperLib.SimpleGraph.maxNullity G K` by the
nullity of `A.mulVecLin`. -/
theorem le_maxNullity {G : SimpleGraph V} {K : Type*} [Fintype V] [Field K]
    {A : Matrix V V K} (hA : A ∈ G.symmPattern K) :
    Module.finrank K (LinearMap.ker A.mulVecLin) ≤ maxNullity G K :=
  le_csSup (bddAbove_symmPattern_nullity G K) ⟨A, hA, rfl⟩

/-- `PaperLib.SimpleGraph.maxNullity G K ≤ k` holds if and only if every matrix in
`G.symmPattern K` has kernel dimension at most `k`. -/
theorem maxNullity_le_iff {G : SimpleGraph V} {K : Type*} [Fintype V] [Field K] {k : ℕ} :
    maxNullity G K ≤ k ↔
      ∀ A ∈ G.symmPattern K, Module.finrank K (LinearMap.ker A.mulVecLin) ≤ k := by
  refine ⟨fun hk A hA ↦ (le_maxNullity hA).trans hk, fun hk ↦ ?_⟩
  obtain ⟨A₀, hA₀⟩ := G.nonempty_symmPattern K
  exact csSup_le ⟨_, A₀, hA₀, rfl⟩ fun n ⟨A, hA, hn⟩ ↦ hn ▸ hk A hA

/-- Every finite simple graph admits a symmetric realization `A ∈ G.symmPattern K` attaining
`Module.finrank K (LinearMap.ker A.mulVecLin) = PaperLib.SimpleGraph.maxNullity G K`. -/
theorem exists_mem_symmPattern_nullity_eq (G : SimpleGraph V) (K : Type*) [Fintype V] [Field K] :
    ∃ A ∈ G.symmPattern K, Module.finrank K (LinearMap.ker A.mulVecLin) = maxNullity G K := by
  obtain ⟨A₀, hA₀⟩ := G.nonempty_symmPattern K
  exact Nat.sSup_mem
    (s := { n : ℕ | ∃ A ∈ G.symmPattern K, Module.finrank K (LinearMap.ker A.mulVecLin) = n })
    ⟨_, A₀, hA₀, rfl⟩ (bddAbove_symmPattern_nullity G K)

/-- `k ≤ PaperLib.SimpleGraph.maxNullity G K` holds if and only if some matrix in
`G.symmPattern K` has kernel dimension at least `k`. -/
theorem le_maxNullity_iff {G : SimpleGraph V} {K : Type*} [Fintype V] [Field K] {k : ℕ} :
    k ≤ maxNullity G K ↔
      ∃ A ∈ G.symmPattern K, k ≤ Module.finrank K (LinearMap.ker A.mulVecLin) := by
  refine ⟨fun hk ↦ ?_, fun ⟨A, hA, hle⟩ ↦ hle.trans (le_maxNullity hA)⟩
  obtain ⟨A, hA, hnull⟩ := exists_mem_symmPattern_nullity_eq G K
  exact ⟨A, hA, hnull ▸ hk⟩

/-- The maximum nullity of `G` never exceeds `Fintype.card V`. -/
theorem maxNullity_le_card (G : SimpleGraph V) (K : Type*) [Fintype V] [Field K] :
    maxNullity G K ≤ Fintype.card V :=
  maxNullity_le_iff.mpr fun A _ ↦ _root_.Matrix.finrank_ker_mulVecLin_le_card A

/-- On an empty vertex type, every graph has maximum nullity `0`. -/
@[simp]
theorem maxNullity_isEmpty [IsEmpty V] (G : SimpleGraph V) (K : Type*) [Fintype V] [Field K] :
    maxNullity G K = 0 :=
  Nat.eq_zero_of_le_zero ((maxNullity_le_card G K).trans_eq Fintype.card_eq_zero)

/-- **Minimum Rank - Maximum Nullity Identity**: for every finite simple graph `G` and every field
`K`, $\mathrm{mr}(G; K) + M(G; K) = |V(G)|$. -/
theorem minRank_add_maxNullity_eq_card (G : SimpleGraph V) (K : Type*) [Fintype V] [Field K] :
    G.minRank K + maxNullity G K = Fintype.card V := by
  refine le_antisymm ?_ ?_
  · obtain ⟨A, hA, hnull⟩ := exists_mem_symmPattern_nullity_eq G K
    have hrn := _root_.Matrix.finrank_ker_mulVecLin A
    have hcard := _root_.Matrix.rank_le_card_width A
    have hle := minRank_le hA
    omega
  · obtain ⟨A, hA, hrank⟩ := G.exists_mem_symmPattern_rank_eq K
    have hrn := _root_.Matrix.finrank_ker_mulVecLin A
    have hcard := _root_.Matrix.rank_le_card_width A
    have hle := le_maxNullity hA
    omega

/-- For a symmetric matrix `A ∈ G.symmPattern K`, `A.mulVecLin` attains maximum nullity
`PaperLib.SimpleGraph.maxNullity G K` if and only if `A` attains minimum rank `G.minRank K`. -/
theorem finrank_ker_eq_maxNullity_iff_rank_eq_minRank {G : SimpleGraph V} {K : Type*}
    [Fintype V] [Field K] {A : Matrix V V K} (hA : A ∈ G.symmPattern K) :
    Module.finrank K (LinearMap.ker A.mulVecLin) = maxNullity G K ↔ A.rank = G.minRank K := by
  have hmin := minRank_le hA
  have hmax := le_maxNullity hA
  have hrn := _root_.Matrix.finrank_ker_mulVecLin A
  have hcard := _root_.Matrix.rank_le_card_width A
  have hgm := minRank_add_maxNullity_eq_card G K
  omega

/-- Isomorphic finite simple graphs have equal maximum nullity over every field `K`. -/
theorem maxNullity_iso_eq {W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (K : Type*) [Field K] :
    maxNullity G K = maxNullity H K := by
  have hG := minRank_add_maxNullity_eq_card G K
  have hH := minRank_add_maxNullity_eq_card H K
  have hmr := minRank_iso_eq e K
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  omega

/-- Reindexing along a vertex equivalence `e : V ≃ W` preserves
`PaperLib.SimpleGraph.maxNullity`. -/
theorem maxNullity_equiv_eq {W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V) (e : V ≃ W)
    (K : Type*) [Field K] :
    maxNullity (e.simpleGraph G) K = maxNullity G K := by
  let iso : G ≃g e.simpleGraph G :=
    { toEquiv := e
      map_rel_iff' := by simp }
  exact (maxNullity_iso_eq iso K).symm

/-- Every finite simple graph on at least `1` vertex has maximum nullity at least `1` over every
field `K`. -/
theorem one_le_maxNullity_of_pos [Fintype V] (G : SimpleGraph V) (K : Type*) [Field K]
    (hV : 1 ≤ Fintype.card V) :
    1 ≤ maxNullity G K := by
  have hrn := minRank_add_maxNullity_eq_card G K
  have hmr := G.minRank_le_card_sub_one_of_pos K hV
  omega

/-- A finite simple graph has maximum nullity `0` over a field `K` if and only if its vertex
type is empty. -/
theorem maxNullity_eq_zero_iff (G : SimpleGraph V) (K : Type*) [Fintype V] [Field K] :
    maxNullity G K = 0 ↔ IsEmpty V := by
  refine ⟨fun h ↦ ?_, fun _ ↦ maxNullity_isEmpty G K⟩
  by_contra hne
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr (not_isEmpty_iff.mp hne)
  have h1 := one_le_maxNullity_of_pos G K hpos
  omega

/-- The edgeless graph `⊥` on `V` has maximum nullity `Fintype.card V` over every field `K`. -/
@[simp]
theorem maxNullity_bot (V : Type*) [Fintype V] (K : Type*) [Field K] :
    maxNullity (⊥ : SimpleGraph V) K = Fintype.card V := by
  have hrn := minRank_add_maxNullity_eq_card (⊥ : SimpleGraph V) K
  rw [minRank_bot] at hrn
  omega

/-- The complete graph `⊤` on at least `2` vertices has maximum nullity `Fintype.card V - 1` over
every field `K`. -/
theorem maxNullity_top [Fintype V] (K : Type*) [Field K] (hV : 2 ≤ Fintype.card V) :
    maxNullity (⊤ : SimpleGraph V) K = Fintype.card V - 1 := by
  have hrn := minRank_add_maxNullity_eq_card (⊤ : SimpleGraph V) K
  rw [minRank_top K hV] at hrn
  omega

/-- On at most `1` vertex, the complete graph has maximum nullity `Fintype.card V`. -/
theorem maxNullity_top_of_card_le_one [Fintype V] (K : Type*) [Field K]
    (hV : Fintype.card V ≤ 1) :
    maxNullity (⊤ : SimpleGraph V) K = Fintype.card V := by
  have hrn := minRank_add_maxNullity_eq_card (⊤ : SimpleGraph V) K
  rw [minRank_top_of_card_le_one K hV] at hrn
  omega

/-- Over any field `K`, the path graph `SimpleGraph.pathGraph n` has maximum nullity `min n 1`. -/
@[simp]
theorem maxNullity_pathGraph (n : ℕ) (K : Type*) [Field K] :
    maxNullity (pathGraph n) K = min n 1 := by
  have hrn := minRank_add_maxNullity_eq_card (pathGraph n) K
  rw [minRank_pathGraph, Fintype.card_fin] at hrn
  omega

/-- Over any field `K`, every nonempty path graph `SimpleGraph.pathGraph n` (`1 ≤ n`) has maximum
nullity `1`. -/
theorem maxNullity_pathGraph_of_pos {n : ℕ} (hn : 1 ≤ n) (K : Type*) [Field K] :
    maxNullity (pathGraph n) K = 1 := by
  rw [maxNullity_pathGraph, min_eq_right hn]

/-- Every finite tree of maximum degree at most `2` has maximum nullity `1` over every field
`K`. -/
theorem IsTree.maxNullity_eq_one_of_degree_le_two [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] (hG : G.IsTree) (hdeg : ∀ x, G.degree x ≤ 2) (K : Type*) [Field K] :
    maxNullity G K = 1 := by
  have : Nonempty V := hG.connected.nonempty
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hrn := minRank_add_maxNullity_eq_card G K
  have hmr := hG.minRank_eq_card_sub_one_of_degree_le_two hdeg K
  omega

end MaxNullity

/-! ### 2. Exact Minimum Rank and Maximum Nullity of $C_4$ -/

section CycleFour

/-- Over every field `K` (including fields of characteristic `2`), the `4`-cycle
`SimpleGraph.cycleGraph 4` has minimum rank `2`. -/
@[simp]
theorem minRank_cycleGraph_four (K : Type*) [Field K] :
    (cycleGraph 4).minRank K = 2 := by
  refine le_antisymm ?_ ?_
  · let P : Matrix (Fin 4) (Fin 2) K :=
      _root_.Matrix.of fun i j ↦ if i.val % 2 = j.val then 1 else 0
    let Q : Matrix (Fin 2) (Fin 4) K :=
      _root_.Matrix.of fun j k ↦ if j.val ≠ k.val % 2 then 1 else 0
    have hadj : ∀ i k : Fin 4, (cycleGraph 4).Adj i k ↔ i.val % 2 ≠ k.val % 2 := by
      intro i k
      fin_cases i <;> fin_cases k <;> decide
    have hfac : (cycleGraph 4).adjMatrix K = P * Q := by
      ext i k
      fin_cases i <;> fin_cases k <;>
        simp [P, Q, _root_.Matrix.mul_apply, Fin.sum_univ_two, _root_.SimpleGraph.adjMatrix_apply,
          hadj]
    have hrank : ((cycleGraph 4).adjMatrix K).rank ≤ 2 := by
      rw [hfac]
      exact (_root_.Matrix.rank_mul_le_left P Q).trans (_root_.Matrix.rank_le_width P)
    exact (minRank_le ((cycleGraph 4).adjMatrix_mem_symmPattern K)).trans hrank
  · rw [le_minRank_iff]
    intro A hA
    have hpat := ((cycleGraph 4).mem_symmPattern_iff K).mp hA
    let B : Matrix (Fin 2) (Fin 2) K := A.submatrix ![0, 1] ![1, 2]
    have h01 : A 0 1 ≠ 0 := (hpat.2 0 1 (by decide)).mpr (by decide)
    have h02 : A 0 2 = 0 := not_ne_iff.mp ((hpat.2 0 2 (by decide)).not.mpr (by decide))
    have h12 : A 1 2 ≠ 0 := (hpat.2 1 2 (by decide)).mpr (by decide)
    have hdet : B.det ≠ 0 := by
      rw [_root_.Matrix.det_fin_two]
      simpa [B, h02] using mul_ne_zero h01 h12
    have hBrank : B.rank = 2 := by
      simpa [Fintype.card_fin] using _root_.Matrix.rank_of_det_ne_zero hdet
    rw [← hBrank]
    exact _root_.Matrix.rank_submatrix_le A ![0, 1] ![1, 2]

/-- Over every field `K`, the `4`-cycle `SimpleGraph.cycleGraph 4` has maximum nullity `2`. -/
@[simp]
theorem maxNullity_cycleGraph_four (K : Type*) [Field K] :
    maxNullity (cycleGraph 4) K = 2 := by
  have hrn := minRank_add_maxNullity_eq_card (cycleGraph 4) K
  rw [minRank_cycleGraph_four, Fintype.card_fin] at hrn
  omega

end CycleFour

/-! ### 3. Fallat-Hogben Subgraph Edge-Covering Subadditivity of Minimum Rank -/

section EdgeCover

/-- An indexed family `H : ι → G.Subgraph` of subgraphs of `G` **covers the edges** of `G` if every
edge of `G` belongs to `(H i).edgeSet` for at least one `i : ι`. -/
def IsSubgraphEdgeCover {V : Type*} (G : SimpleGraph V) {ι : Type*} (H : ι → G.Subgraph) : Prop :=
  G.edgeSet ⊆ ⋃ i, (H i).edgeSet

/-- Definitional expansion of `PaperLib.SimpleGraph.IsSubgraphEdgeCover`. -/
theorem isSubgraphEdgeCover_def {V : Type*} (G : SimpleGraph V) {ι : Type*}
    (H : ι → G.Subgraph) :
    IsSubgraphEdgeCover G H = (G.edgeSet ⊆ ⋃ i, (H i).edgeSet) := by
  rfl

@[simp, grind =]
theorem isSubgraphEdgeCover_iff {V : Type*} {G : SimpleGraph V} {ι : Type*}
    {H : ι → G.Subgraph} :
    IsSubgraphEdgeCover G H ↔ G.edgeSet ⊆ ⋃ i, (H i).edgeSet :=
  Iff.rfl

/-- Adjacency characterization of `PaperLib.SimpleGraph.IsSubgraphEdgeCover`: every adjacent pair in
`G` is adjacent in at least one subgraph `H i`. -/
theorem isSubgraphEdgeCover_iff_adj {V : Type*} {G : SimpleGraph V} {ι : Type*}
    {H : ι → G.Subgraph} :
    IsSubgraphEdgeCover G H ↔ ∀ ⦃u v : V⦄, G.Adj u v → ∃ i, (H i).Adj u v := by
  rw [isSubgraphEdgeCover_iff, Set.subset_def]
  refine ⟨fun h u v huv ↦ ?_, fun h e he ↦ ?_⟩
  · simpa using h s(u, v) huv
  · induction e using Sym2.ind with | mk u v =>
    simpa using h he

/-- If the union of `(H i).edgeSet` equals `G.edgeSet`, then `H` is a subgraph edge cover of `G`. -/
theorem IsSubgraphEdgeCover.of_iUnion_eq {V : Type*} {G : SimpleGraph V} {ι : Type*}
    {H : ι → G.Subgraph} (h : (⋃ i, (H i).edgeSet) = G.edgeSet) :
    IsSubgraphEdgeCover G H :=
  h.ge

/-- Every subgraph edge cover of `G` has edge-set union equal to `G.edgeSet`. -/
theorem IsSubgraphEdgeCover.iUnion_eq {V : Type*} {G : SimpleGraph V} {ι : Type*}
    {H : ι → G.Subgraph} (h : IsSubgraphEdgeCover G H) :
    (⋃ i, (H i).edgeSet) = G.edgeSet :=
  Set.Subset.antisymm (Set.iUnion_subset fun i ↦ (H i).edgeSet_subset) h

/-- Zero-padded extension of a matrix `B : Matrix H'.verts H'.verts K` on the vertex set of a
subgraph `H' : G.Subgraph` to a `V × V` matrix over `K`, placing `0` outside `H'.verts`. -/
noncomputable def Subgraph.padMatrix {V : Type*} {G : SimpleGraph V} (H' : G.Subgraph)
    {K : Type*} [Zero K] (B : Matrix H'.verts H'.verts K) : Matrix V V K :=
  let _ := Classical.propDecidable
  _root_.Matrix.of fun i j ↦
    if hi : i ∈ H'.verts then if hj : j ∈ H'.verts then B ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0

/-- Definitional expansion of `PaperLib.SimpleGraph.Subgraph.padMatrix`. -/
theorem Subgraph.padMatrix_def {V : Type*} {G : SimpleGraph V} (H' : G.Subgraph)
    {K : Type*} [Zero K] (B : Matrix H'.verts H'.verts K) :
    Subgraph.padMatrix H' B =
      let _ := Classical.propDecidable
      _root_.Matrix.of fun i j ↦
        if hi : i ∈ H'.verts then if hj : j ∈ H'.verts then B ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0 := by
  rfl

@[simp, grind =]
theorem Subgraph.padMatrix_apply_coe {V : Type*} {G : SimpleGraph V} (H' : G.Subgraph)
    {K : Type*} [Zero K] (B : Matrix H'.verts H'.verts K) (i j : H'.verts) :
    Subgraph.padMatrix H' B i j = B i j := by
  simp [Subgraph.padMatrix, i.property, j.property]

theorem Subgraph.padMatrix_apply_of_mem {V : Type*} {G : SimpleGraph V} (H' : G.Subgraph)
    {K : Type*} [Zero K] (B : Matrix H'.verts H'.verts K) {i j : V}
    (hi : i ∈ H'.verts) (hj : j ∈ H'.verts) :
    Subgraph.padMatrix H' B i j = B ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [Subgraph.padMatrix, hi, hj]

theorem Subgraph.padMatrix_apply_of_notMem_left {V : Type*} {G : SimpleGraph V}
    (H' : G.Subgraph) {K : Type*} [Zero K] (B : Matrix H'.verts H'.verts K) {i j : V}
    (hi : i ∉ H'.verts) :
    Subgraph.padMatrix H' B i j = 0 := by
  simp [Subgraph.padMatrix, hi]

theorem Subgraph.padMatrix_apply_of_notMem_right {V : Type*} {G : SimpleGraph V}
    (H' : G.Subgraph) {K : Type*} [Zero K] (B : Matrix H'.verts H'.verts K) {i j : V}
    (hj : j ∉ H'.verts) :
    Subgraph.padMatrix H' B i j = 0 := by
  simp [Subgraph.padMatrix, hj]

/-- Zero-padding a symmetric matrix on `H'.verts` yields a symmetric `V × V` matrix. -/
theorem Subgraph.isSymm_padMatrix {V : Type*} {G : SimpleGraph V} (H' : G.Subgraph)
    {K : Type*} [Zero K] {B : Matrix H'.verts H'.verts K} (hB : B.IsSymm) :
    (Subgraph.padMatrix H' B).IsSymm := by
  refine _root_.Matrix.IsSymm.ext fun i j ↦ ?_
  by_cases hi : i ∈ H'.verts
  · by_cases hj : j ∈ H'.verts
    · rw [Subgraph.padMatrix_apply_of_mem H' B hi hj, Subgraph.padMatrix_apply_of_mem H' B hj hi]
      exact hB.apply ⟨i, hi⟩ ⟨j, hj⟩
    · rw [Subgraph.padMatrix_apply_of_notMem_right H' B hj,
        Subgraph.padMatrix_apply_of_notMem_left H' B hj]
  · rw [Subgraph.padMatrix_apply_of_notMem_left H' B hi,
      Subgraph.padMatrix_apply_of_notMem_right H' B hi]

/-- If `B ∈ H'.coe.symmPattern K`, then the off-diagonal nonzero entries of
`PaperLib.SimpleGraph.Subgraph.padMatrix H' B` match the adjacency relation of `H'`. -/
theorem Subgraph.padMatrix_ne_zero_iff_adj {V : Type*} {G : SimpleGraph V} (H' : G.Subgraph)
    {K : Type*} [Zero K] {B : Matrix H'.verts H'.verts K} (hB : B ∈ H'.coe.symmPattern K)
    {i j : V} (hij : i ≠ j) :
    Subgraph.padMatrix H' B i j ≠ 0 ↔ H'.Adj i j := by
  obtain ⟨_, hpat⟩ := (H'.coe.mem_symmPattern_iff K).mp hB
  refine ⟨fun hne ↦ ?_, fun hadj ↦ ?_⟩
  · by_cases hi : i ∈ H'.verts
    · by_cases hj : j ∈ H'.verts
      · rw [Subgraph.padMatrix_apply_of_mem H' B hi hj] at hne
        exact (hpat ⟨i, hi⟩ ⟨j, hj⟩ (Subtype.coe_ne_coe.mp hij)).mp hne
      · exact absurd (Subgraph.padMatrix_apply_of_notMem_right H' B hj) hne
    · exact absurd (Subgraph.padMatrix_apply_of_notMem_left H' B hi) hne
  · have hi : i ∈ H'.verts := H'.edge_vert hadj
    have hj : j ∈ H'.verts := H'.edge_vert hadj.symm
    rw [Subgraph.padMatrix_apply_of_mem H' B hi hj]
    exact (hpat ⟨i, hi⟩ ⟨j, hj⟩ (Subtype.coe_ne_coe.mp hij)).mpr hadj

/-- Zero-padding a matrix in `H'.coe.symmPattern K` produces a matrix in
`H'.spanningCoe.symmPattern K`. -/
theorem Subgraph.padMatrix_mem_symmPattern_spanningCoe {V : Type*} {G : SimpleGraph V}
    (H' : G.Subgraph) {K : Type*} [Zero K] {B : Matrix H'.verts H'.verts K}
    (hB : B ∈ H'.coe.symmPattern K) :
    Subgraph.padMatrix H' B ∈ H'.spanningCoe.symmPattern K :=
  (H'.spanningCoe.mem_symmPattern_iff K).mpr
    ⟨Subgraph.isSymm_padMatrix H' ((H'.coe.mem_symmPattern_iff K).mp hB).1,
      fun _ _ hij ↦ Subgraph.padMatrix_ne_zero_iff_adj H' hB hij⟩

/-- Zero-padding a matrix on `H'.verts` to `V × V` preserves its rank. -/
@[simp]
theorem Subgraph.rank_padMatrix {V : Type*} [Finite V] {G : SimpleGraph V} (H' : G.Subgraph)
    {K : Type*} [CommSemiring K] [StrongRankCondition K]
    (B : Matrix H'.verts H'.verts K) :
    (Subgraph.padMatrix H' B).rank = B.rank := by
  have : Fintype V := Fintype.ofFinite V
  have : Fintype H'.verts := Fintype.ofFinite H'.verts
  let _ : DecidableEq V := Classical.decEq V
  refine le_antisymm ?_ ?_
  · let P : Matrix V H'.verts K := _root_.Matrix.of fun i a ↦ if (a : V) = i then 1 else 0
    let Q : Matrix H'.verts V K := _root_.Matrix.of fun b j ↦ if (b : V) = j then 1 else 0
    have hfac : Subgraph.padMatrix H' B = P * B * Q := by
      ext i j
      simp only [_root_.Matrix.mul_apply, P, Q, _root_.Matrix.of_apply]
      by_cases hi : i ∈ H'.verts
      · have hinner : ∀ b : H'.verts,
            (∑ a : H'.verts, (if (a : V) = i then (1 : K) else 0) * B a b) = B ⟨i, hi⟩ b := by
          intro b
          rw [Fintype.sum_eq_single (⟨i, hi⟩ : H'.verts)]
          · simp
          · intro a ha
            have hne : (a : V) ≠ i := fun heq ↦ ha (Subtype.ext heq)
            simp [hne]
        simp_rw [hinner]
        by_cases hj : j ∈ H'.verts
        · rw [Subgraph.padMatrix_apply_of_mem H' B hi hj,
            Fintype.sum_eq_single (⟨j, hj⟩ : H'.verts)]
          · simp
          · intro b hb
            have hne : (b : V) ≠ j := fun heq ↦ hb (Subtype.ext heq)
            simp [hne]
        · rw [Subgraph.padMatrix_apply_of_notMem_right H' B hj]
          symm
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          have hne : (b : V) ≠ j := fun heq ↦ hj (heq ▸ b.property)
          simp [hne]
      · rw [Subgraph.padMatrix_apply_of_notMem_left H' B hi]
        symm
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        have hzero : (∑ a : H'.verts, (if (a : V) = i then (1 : K) else 0) * B a b) = 0 := by
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          have hne : (a : V) ≠ i := fun heq ↦ hi (heq ▸ a.property)
          simp [hne]
        rw [hzero, zero_mul]
    rw [hfac]
    exact (_root_.Matrix.rank_mul_le_left (P * B) Q).trans (_root_.Matrix.rank_mul_le_right P B)
  · have hsub : (Subgraph.padMatrix H' B).submatrix Subtype.val Subtype.val = B := by
      ext i j
      exact Subgraph.padMatrix_apply_coe H' B i j
    have hle := _root_.Matrix.rank_submatrix_le (Subgraph.padMatrix H' B)
      (Subtype.val : H'.verts → V) (Subtype.val : H'.verts → V)
    rwa [hsub] at hle

private lemma card_verts_add_ncard_compl {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H' : G.Subgraph) [Fintype H'.verts] :
    Fintype.card H'.verts + (H'.vertsᶜ : Set V).ncard = Fintype.card V := by
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
    ← Set.ncard_union_eq disjoint_compl_right (Set.toFinite _) (Set.toFinite _),
    Set.union_compl_self, Set.ncard_univ, Nat.card_eq_fintype_card]

/-- Zero-padding a matrix on `H'.verts` to `V × V` increases its kernel dimension by the number
of vertices outside `H'.verts`. -/
theorem Subgraph.finrank_ker_padMatrix {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H' : G.Subgraph) [Fintype H'.verts] {K : Type*} [Field K]
    (B : Matrix H'.verts H'.verts K) :
    Module.finrank K (LinearMap.ker (Subgraph.padMatrix H' B).mulVecLin) =
      Module.finrank K (LinearMap.ker B.mulVecLin) + (H'.vertsᶜ : Set V).ncard := by
  have h1 := _root_.Matrix.finrank_ker_mulVecLin (Subgraph.padMatrix H' B)
  have h1le := _root_.Matrix.rank_le_card_width (Subgraph.padMatrix H' B)
  have h2 := _root_.Matrix.finrank_ker_mulVecLin B
  have h2le := _root_.Matrix.rank_le_card_width B
  have hr := Subgraph.rank_padMatrix H' B
  have hc := card_verts_add_ncard_compl H'
  omega

/-- The spanning extension `H'.spanningCoe` of a subgraph `H'` has the same minimum rank as the
induced graph `H'.coe` over any field `K`. -/
theorem Subgraph.minRank_spanningCoe {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H' : G.Subgraph) [Fintype H'.verts] (K : Type*) [Field K] :
    H'.spanningCoe.minRank K = H'.coe.minRank K := by
  refine le_antisymm ?_ ?_
  · obtain ⟨B, hB, hBrank⟩ := H'.coe.exists_mem_symmPattern_rank_eq K
    have hle := minRank_le (Subgraph.padMatrix_mem_symmPattern_spanningCoe H' hB)
    rwa [Subgraph.rank_padMatrix H' B, hBrank] at hle
  · rw [le_minRank_iff]
    intro A hA
    obtain ⟨hAsymm, hApat⟩ := (H'.spanningCoe.mem_symmPattern_iff K).mp hA
    let B : Matrix H'.verts H'.verts K := A.submatrix Subtype.val Subtype.val
    have hB : B ∈ H'.coe.symmPattern K := by
      rw [H'.coe.mem_symmPattern_iff]
      refine ⟨_root_.Matrix.IsSymm.ext fun i j ↦ hAsymm.apply i.val j.val, fun i j hij ↦ ?_⟩
      simpa [B, H'.coe_adj, H'.spanningCoe_adj] using hApat i.val j.val (Subtype.coe_ne_coe.mpr hij)
    exact (minRank_le hB).trans (_root_.Matrix.rank_submatrix_le A Subtype.val Subtype.val)

/-- The spanning extension `H'.spanningCoe` of a subgraph `H'` has maximum nullity equal to
`PaperLib.SimpleGraph.maxNullity H'.coe K + (H'.vertsᶜ : Set V).ncard`. -/
theorem Subgraph.maxNullity_spanningCoe {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H' : G.Subgraph) [Fintype H'.verts] (K : Type*) [Field K] :
    maxNullity H'.spanningCoe K = maxNullity H'.coe K + (H'.vertsᶜ : Set V).ncard := by
  have h1 := minRank_add_maxNullity_eq_card H'.spanningCoe K
  have h2 := minRank_add_maxNullity_eq_card H'.coe K
  have hmr := Subgraph.minRank_spanningCoe H' K
  have hc := card_verts_add_ncard_compl H'
  omega

private lemma matrix_rank_finset_sum_le {V ι K : Type*} [Finite V] [Field K]
    (s : Finset ι) (f : ι → Matrix V V K) :
    (∑ i ∈ s, f i).rank ≤ ∑ i ∈ s, (f i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    exact (_root_.Matrix.rank_add_le _ _).trans (Nat.add_le_add_left ih _)

private lemma matrix_rank_smul_le {V K : Type*} [Finite V] [Field K]
    (c : K) (A : Matrix V V K) :
    (c • A).rank ≤ A.rank := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [_root_.Matrix.rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero hc)]

/-- For an edge-disjoint subgraph edge cover `H : ι → G.Subgraph` and realizations
`A i ∈ (H i).coe.symmPattern K`, the sum of zero-padded extensions lies in `G.symmPattern K`
over any additive commutative monoid `K`. -/
theorem sum_padMatrix_mem_symmPattern_of_pairwise_disjoint_edgeSet {V ι : Type*} [Fintype ι]
    {G : SimpleGraph V} {H : ι → G.Subgraph} (hcov : IsSubgraphEdgeCover G H)
    (hdisj : Pairwise fun i j ↦ Disjoint (H i).edgeSet (H j).edgeSet)
    {K : Type*} [AddCommMonoid K] {A : ∀ i, Matrix (H i).verts (H i).verts K}
    (hA : ∀ i, A i ∈ (H i).coe.symmPattern K) :
    (∑ i, Subgraph.padMatrix (H i) (A i)) ∈ G.symmPattern K := by
  rw [mem_symmPattern_iff]
  refine ⟨_root_.Matrix.IsSymm.ext fun u v ↦ ?_, fun u v huv ↦ ?_⟩
  · simp only [_root_.Matrix.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦
      (Subgraph.isSymm_padMatrix (H i) (((H i).coe.mem_symmPattern_iff K).mp (hA i)).1).apply u v
  · by_cases hadj : G.Adj u v
    · obtain ⟨i₀, hi₀⟩ := isSubgraphEdgeCover_iff_adj.mp hcov hadj
      have hsum : (∑ i, Subgraph.padMatrix (H i) (A i)) u v =
          Subgraph.padMatrix (H i₀) (A i₀) u v := by
        let _ : DecidableEq ι := Classical.decEq ι
        simp only [_root_.Matrix.sum_apply]
        refine Fintype.sum_eq_single i₀ fun j hj ↦ ?_
        have hnot : ¬ (H j).Adj u v := fun hju ↦
          Set.disjoint_left.mp (hdisj hj)
            (_root_.SimpleGraph.Subgraph.mem_edgeSet.mpr hju)
            (_root_.SimpleGraph.Subgraph.mem_edgeSet.mpr hi₀)
        exact not_ne_iff.mp ((Subgraph.padMatrix_ne_zero_iff_adj (H j) (hA j) huv).not.mpr hnot)
      rw [hsum]
      exact ⟨fun _ ↦ hadj, fun _ ↦ (Subgraph.padMatrix_ne_zero_iff_adj (H i₀) (hA i₀) huv).mpr hi₀⟩
    · have hzero : (∑ i, Subgraph.padMatrix (H i) (A i)) u v = 0 := by
        simp only [_root_.Matrix.sum_apply]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hnot : ¬ (H i).Adj u v := fun hi ↦ hadj ((H i).adj_sub hi)
        exact not_ne_iff.mp ((Subgraph.padMatrix_ne_zero_iff_adj (H i) (hA i) huv).not.mpr hnot)
      simp [hzero, hadj]

/-- **Fallat-Hogben Edge-Disjoint Subgraph Cover Bound**: if `H : ι → G.Subgraph` covers the edges
of `G` with pairwise disjoint edge sets, then over **every** field `K` (finite or infinite),
$\mathrm{mr}(G; K) \le \sum_{i} \mathrm{mr}(H_i; K)$. -/
theorem minRank_le_sum_of_pairwise_disjoint_edgeSet {V ι : Type*} [Fintype V] [Fintype ι]
    {G : SimpleGraph V} {H : ι → G.Subgraph} (hcov : IsSubgraphEdgeCover G H)
    (hdisj : Pairwise fun i j ↦ Disjoint (H i).edgeSet (H j).edgeSet)
    (K : Type*) [Field K] [∀ i, Fintype (H i).verts] :
    G.minRank K ≤ ∑ i, (H i).coe.minRank K := by
  let B : ∀ i, Matrix (H i).verts (H i).verts K := fun i ↦
    Classical.choose (((H i).coe).exists_mem_symmPattern_rank_eq K)
  have hB_mem : ∀ i, B i ∈ (H i).coe.symmPattern K := fun i ↦
    (Classical.choose_spec (((H i).coe).exists_mem_symmPattern_rank_eq K)).1
  have hB_rank : ∀ i, (B i).rank = (H i).coe.minRank K := fun i ↦
    (Classical.choose_spec (((H i).coe).exists_mem_symmPattern_rank_eq K)).2
  have hM := sum_padMatrix_mem_symmPattern_of_pairwise_disjoint_edgeSet hcov hdisj hB_mem
  calc
    G.minRank K ≤ (∑ i, Subgraph.padMatrix (H i) (B i)).rank := minRank_le hM
    _ ≤ ∑ i, (Subgraph.padMatrix (H i) (B i)).rank := matrix_rank_finset_sum_le Finset.univ _
    _ = ∑ i, (H i).coe.minRank K := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Subgraph.rank_padMatrix (H i) (B i), hB_rank i]

/-- Nullity-form **Fallat-Hogben Edge-Disjoint Subgraph Cover Bound**: if `H : ι → G.Subgraph`
covers the edges of `G` with pairwise disjoint edge sets, then over every field `K`,
$|V(G)| \le M(G; K) + \sum_{i} \mathrm{mr}(H_i; K)$. -/
theorem card_le_maxNullity_add_sum_minRank_of_pairwise_disjoint_edgeSet {V ι : Type*}
    [Fintype V] [Fintype ι] {G : SimpleGraph V} {H : ι → G.Subgraph}
    (hcov : IsSubgraphEdgeCover G H)
    (hdisj : Pairwise fun i j ↦ Disjoint (H i).edgeSet (H j).edgeSet)
    (K : Type*) [Field K] [∀ i, Fintype (H i).verts] :
    Fintype.card V ≤ maxNullity G K + ∑ i, (H i).coe.minRank K := by
  have hrn := minRank_add_maxNullity_eq_card G K
  have hmr := minRank_le_sum_of_pairwise_disjoint_edgeSet hcov hdisj K
  omega

/-- **Fallat-Hogben Polynomial Realization**: for any finite subgraph edge cover
`H : Fin m → G.Subgraph` of a finite simple graph `G` and any realizations
`A k ∈ (H k).coe.symmPattern K` over an arbitrary field `K`, there exists a finite exceptional
set `R : Finset K` with `R.card ≤ m * G.edgeSet.ncard` such that for every `t ∉ R`,
`∑ k : Fin m, t ^ (k.val + 1) • PaperLib.SimpleGraph.Subgraph.padMatrix (H k) (A k)` belongs to
`G.symmPattern K` and has rank at most `∑ k : Fin m, (A k).rank`. -/
theorem exists_finset_sum_pow_smul_padMatrix_mem_symmPattern {V : Type*} [Finite V]
    {G : SimpleGraph V} {m : ℕ} {H : Fin m → G.Subgraph} (hcov : IsSubgraphEdgeCover G H)
    {K : Type*} [Field K]
    {A : ∀ k : Fin m, Matrix (H k).verts (H k).verts K}
    (hA : ∀ k, A k ∈ (H k).coe.symmPattern K) :
    ∃ R : Finset K, R.card ≤ m * G.edgeSet.ncard ∧
      ∀ t : K, t ∉ R →
        (∑ k : Fin m, t ^ (k.val + 1) • Subgraph.padMatrix (H k) (A k)) ∈ G.symmPattern K ∧
          (∑ k : Fin m, t ^ (k.val + 1) • Subgraph.padMatrix (H k) (A k)).rank ≤
            ∑ k : Fin m, (A k).rank := by
  let _ : DecidableEq K := Classical.decEq K
  have hEfin : G.edgeSet.Finite := Set.toFinite G.edgeSet
  let E : Finset (Sym2 V) := hEfin.toFinset
  have hEcard : E.card = G.edgeSet.ncard := (Set.ncard_eq_toFinset_card G.edgeSet hEfin).symm
  let f : V → V → Polynomial K := fun u v ↦
    ∑ k : Fin m, Polynomial.monomial (k.val + 1) (Subgraph.padMatrix (H k) (A k) u v)
  have hfsym : ∀ u v : V, f u v = f v u := by
    intro u v
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsym := Subgraph.isSymm_padMatrix (H k) (((H k).coe.mem_symmPattern_iff K).mp (hA k)).1
    rw [hsym.apply u v]
  let p : Sym2 V → Polynomial K := Sym2.lift ⟨f, hfsym⟩
  have hpeval : ∀ (t : K) (u v : V),
      (p s(u, v)).eval t =
        (∑ k : Fin m, t ^ (k.val + 1) • Subgraph.padMatrix (H k) (A k)) u v := by
    intro t u v
    simp only [p, Sym2.lift_mk, f, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
      _root_.Matrix.sum_apply, _root_.Matrix.smul_apply, smul_eq_mul, mul_comm]
  have hpne : ∀ {u v : V}, G.Adj u v → p s(u, v) ≠ 0 := by
    intro u v hadj hp0
    have huv : u ≠ v := G.ne_of_adj hadj
    obtain ⟨k₀, hk₀⟩ := isSubgraphEdgeCover_iff_adj.mp hcov hadj
    have hcoeff : (p s(u, v)).coeff (k₀.val + 1) = Subgraph.padMatrix (H k₀) (A k₀) u v := by
      simp only [p, Sym2.lift_mk, f, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      rw [Fintype.sum_eq_single k₀]
      · simp
      · intro k hk
        simp only [Finsupp.single_apply, Nat.add_right_cancel_iff, ite_eq_right_iff]
        exact fun heq ↦ absurd (Fin.ext heq).symm hk
    have hAne : Subgraph.padMatrix (H k₀) (A k₀) u v ≠ 0 :=
      (Subgraph.padMatrix_ne_zero_iff_adj (H k₀) (hA k₀) huv).mpr hk₀
    rw [hp0, Polynomial.coeff_zero] at hcoeff
    exact hAne hcoeff.symm
  have hpdeg : ∀ u v : V, (p s(u, v)).natDegree ≤ m := by
    intro u v
    simp only [p, Sym2.lift_mk, f]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦ ?_
    exact (Polynomial.natDegree_monomial_le _).trans (by omega)
  let R : Finset K := E.biUnion fun e ↦ (p e).roots.toFinset
  refine ⟨R, ?_, fun t ht ↦ ⟨?_, ?_⟩⟩
  · have hroot_card : ∀ e ∈ E, ((p e).roots.toFinset).card ≤ m := by
      intro e _
      induction e using Sym2.ind with | mk u v =>
      exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (hpdeg u v))
    calc
      R.card ≤ ∑ e ∈ E, ((p e).roots.toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ E, m := Finset.sum_le_sum hroot_card
      _ = E.card * m := by simp
      _ = m * G.edgeSet.ncard := by rw [hEcard, mul_comm]
  · rw [mem_symmPattern_iff]
    refine ⟨_root_.Matrix.IsSymm.ext fun u v ↦ ?_, fun u v huv ↦ ?_⟩
    · simp only [_root_.Matrix.sum_apply, _root_.Matrix.smul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      exact (Subgraph.isSymm_padMatrix (H k)
        (((H k).coe.mem_symmPattern_iff K).mp (hA k)).1).apply u v
    · by_cases hadj : G.Adj u v
      · have hne : (∑ k : Fin m, t ^ (k.val + 1) • Subgraph.padMatrix (H k) (A k)) u v ≠ 0 := by
          intro hzero
          have hroot : t ∈ (p s(u, v)).roots :=
            (Polynomial.mem_roots (hpne hadj)).mpr (by rw [Polynomial.IsRoot, hpeval, hzero])
          exact ht (Finset.mem_biUnion.mpr ⟨s(u, v), hEfin.mem_toFinset.mpr hadj,
            Multiset.mem_toFinset.mpr hroot⟩)
        exact ⟨fun _ ↦ hadj, fun _ ↦ hne⟩
      · have hzero : (∑ k : Fin m, t ^ (k.val + 1) • Subgraph.padMatrix (H k) (A k)) u v = 0 := by
          simp only [_root_.Matrix.sum_apply, _root_.Matrix.smul_apply, smul_eq_mul]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hnot : ¬ (H k).Adj u v := fun hk ↦ hadj ((H k).adj_sub hk)
          have hAk : Subgraph.padMatrix (H k) (A k) u v = 0 :=
            not_ne_iff.mp ((Subgraph.padMatrix_ne_zero_iff_adj (H k) (hA k) huv).not.mpr hnot)
          rw [hAk, mul_zero]
        simp [hzero, hadj]
  · calc
      (∑ k : Fin m, t ^ (k.val + 1) • Subgraph.padMatrix (H k) (A k)).rank
          ≤ ∑ k : Fin m, (t ^ (k.val + 1) • Subgraph.padMatrix (H k) (A k)).rank :=
            matrix_rank_finset_sum_le Finset.univ _
      _ ≤ ∑ k : Fin m, (Subgraph.padMatrix (H k) (A k)).rank :=
            Finset.sum_le_sum fun k _ ↦ matrix_rank_smul_le _ _
      _ = ∑ k : Fin m, (A k).rank := by
            refine Finset.sum_congr rfl fun k _ ↦ Subgraph.rank_padMatrix (H k) (A k)

/-- Over an infinite field `K`, for any finite subgraph edge cover `H : Fin m → G.Subgraph`
and realizations `A k ∈ (H k).coe.symmPattern K`, there exists `t : K` such that
`∑ k : Fin m, t ^ (k.val + 1) • PaperLib.SimpleGraph.Subgraph.padMatrix (H k) (A k)` belongs to
`G.symmPattern K` and has rank at most `∑ k : Fin m, (A k).rank`. -/
theorem exists_sum_pow_smul_padMatrix_mem_symmPattern {V : Type*} [Finite V]
    {G : SimpleGraph V} {m : ℕ} {H : Fin m → G.Subgraph} (hcov : IsSubgraphEdgeCover G H)
    {K : Type*} [Field K] [Infinite K]
    {A : ∀ k : Fin m, Matrix (H k).verts (H k).verts K}
    (hA : ∀ k, A k ∈ (H k).coe.symmPattern K) :
    ∃ t : K,
      (∑ k : Fin m, t ^ (k.val + 1) • Subgraph.padMatrix (H k) (A k)) ∈ G.symmPattern K ∧
        (∑ k : Fin m, t ^ (k.val + 1) • Subgraph.padMatrix (H k) (A k)).rank ≤
          ∑ k : Fin m, (A k).rank := by
  obtain ⟨R, _, hR⟩ := exists_finset_sum_pow_smul_padMatrix_mem_symmPattern hcov hA
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset R
  exact ⟨t, hR t ht⟩

/-- **Fallat-Hogben General Subgraph Edge-Cover Bound**: if `H : ι → G.Subgraph` covers the edges
of `G` (allowing arbitrary edge overlaps), then over every **infinite** field `K` (and in
particular over `ℝ`), $\mathrm{mr}(G; K) \le \sum_{i} \mathrm{mr}(H_i; K)$. -/
theorem minRank_le_sum_of_isSubgraphEdgeCover {V ι : Type*} [Fintype V] [Fintype ι]
    {G : SimpleGraph V} {H : ι → G.Subgraph} (hcov : IsSubgraphEdgeCover G H)
    (K : Type*) [Field K] [Infinite K] [∀ i, Fintype (H i).verts] :
    G.minRank K ≤ ∑ i, (H i).coe.minRank K := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let H' : Fin (Fintype.card ι) → G.Subgraph := fun k ↦ H (e k)
  have hcov' : IsSubgraphEdgeCover G H' := by
    rw [isSubgraphEdgeCover_iff_adj] at hcov ⊢
    intro u v huv
    obtain ⟨i, hi⟩ := hcov huv
    exact ⟨e.symm i, by simpa [H'] using hi⟩
  let B : ∀ k, Matrix (H' k).verts (H' k).verts K := fun k ↦
    Classical.choose (((H' k).coe).exists_mem_symmPattern_rank_eq K)
  have hB_mem : ∀ k, B k ∈ (H' k).coe.symmPattern K := fun k ↦
    (Classical.choose_spec (((H' k).coe).exists_mem_symmPattern_rank_eq K)).1
  have hB_rank : ∀ k, (B k).rank = (H' k).coe.minRank K := fun k ↦
    (Classical.choose_spec (((H' k).coe).exists_mem_symmPattern_rank_eq K)).2
  obtain ⟨t, hM, hMrank⟩ := exists_sum_pow_smul_padMatrix_mem_symmPattern hcov' hB_mem
  calc
    G.minRank K ≤ (∑ k, t ^ (k.val + 1) • Subgraph.padMatrix (H' k) (B k)).rank := minRank_le hM
    _ ≤ ∑ k, (B k).rank := hMrank
    _ = ∑ k, (H (e k)).coe.minRank K := Finset.sum_congr rfl fun k _ ↦ hB_rank k
    _ = ∑ i : ι, (H i).coe.minRank K := Equiv.sum_comp e fun i ↦ (H i).coe.minRank K

/-- Nullity-form **Fallat-Hogben General Subgraph Edge-Cover Bound**: if `H : ι → G.Subgraph`
covers the edges of `G` (allowing arbitrary edge overlaps), then over every **infinite** field `K`,
$|V(G)| \le M(G; K) + \sum_{i} \mathrm{mr}(H_i; K)$. -/
theorem card_le_maxNullity_add_sum_minRank_of_isSubgraphEdgeCover {V ι : Type*}
    [Fintype V] [Fintype ι] {G : SimpleGraph V} {H : ι → G.Subgraph}
    (hcov : IsSubgraphEdgeCover G H) (K : Type*) [Field K] [Infinite K]
    [∀ i, Fintype (H i).verts] :
    Fintype.card V ≤ maxNullity G K + ∑ i, (H i).coe.minRank K := by
  have hrn := minRank_add_maxNullity_eq_card G K
  have hmr := minRank_le_sum_of_isSubgraphEdgeCover hcov K
  omega

end EdgeCover

/-! ### 4. AIM Minimum Rank - Special Graphs Work Group Bound ($M(G; K) \le Z(G)$) -/

section AimZeroForcingBound

private lemma eq_zero_of_zeroForces_of_mulVec_eq_zero {V K : Type*} [Fintype V] [Field K]
    {G : SimpleGraph V} {A : Matrix V V K} (hA : A ∈ G.symmPattern K) {x : V → K}
    (hAx : A *ᵥ x = 0) {C : Set V} (hCx : ∀ c ∈ C, x c = 0) {u v : V}
    (hzf : G.ZeroForces C u v) :
    x v = 0 := by
  let _ : DecidableEq V := Classical.decEq V
  obtain ⟨huC, _, hadj, huniq⟩ := (G.zeroForces_iff C u v).mp hzf
  have hpat := ((G.mem_symmPattern_iff K).mp hA).2
  have hrow : ∑ w : V, A u w * x w = 0 := by
    simpa [_root_.Matrix.mulVec, dotProduct] using congr_fun hAx u
  have hsingle : (∑ w : V, A u w * x w) = A u v * x v := by
    refine Fintype.sum_eq_single v fun w hwv ↦ ?_
    by_cases hwC : w ∈ C
    · rw [hCx w hwC, mul_zero]
    · have huw : u ≠ w := fun heq ↦ hwC (heq ▸ huC)
      have hnadj : ¬ G.Adj u w := fun haw ↦ hwv (huniq w haw hwC)
      have hAuw : A u w = 0 := not_ne_iff.mp ((hpat u w huw).not.mpr hnadj)
      rw [hAuw, zero_mul]
  rw [hsingle] at hrow
  have hAuv : A u v ≠ 0 := (hpat u v (G.ne_of_adj hadj)).mpr hadj
  exact (mul_eq_zero.mp hrow).resolve_left hAuv

/-- If `A ∈ G.symmPattern K` and `x` lies in the right kernel of `A` and vanishes on `B`, then
`x` vanishes on the one-step zero forcing extension `G.zeroForcingStep B`. -/
theorem eq_zero_on_zeroForcingStep_of_mulVec_eq_zero {V K : Type*} [Fintype V] [Field K]
    {G : SimpleGraph V} {A : Matrix V V K} (hA : A ∈ G.symmPattern K) {B : Set V}
    {x : V → K} (hAx : A *ᵥ x = 0) (hBx : ∀ u ∈ B, x u = 0) :
    ∀ v ∈ G.zeroForcingStep B, x v = 0 := by
  intro v hv
  rw [mem_zeroForcingStep] at hv
  exact hv.elim (hBx v) fun ⟨u, hzf⟩ ↦ eq_zero_of_zeroForces_of_mulVec_eq_zero hA hAx hBx hzf

/-- If `A ∈ G.symmPattern K` and `x` lies in the right kernel of `A` and vanishes on `B`, then
`x` vanishes on the zero forcing closure `G.zeroForcingClosure B`. -/
theorem eq_zero_on_zeroForcingClosure_of_mulVec_eq_zero {V K : Type*} [Fintype V] [Field K]
    {G : SimpleGraph V} {A : Matrix V V K} (hA : A ∈ G.symmPattern K) {B : Set V}
    {x : V → K} (hAx : A *ᵥ x = 0) (hBx : ∀ u ∈ B, x u = 0) :
    ∀ v ∈ G.zeroForcingClosure B, x v = 0 := by
  have hiter : ∀ (n : ℕ), ∀ w ∈ (G.zeroForcingStep)^[n] B, x w = 0 := by
    intro n
    induction n with
    | zero => exact hBx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact eq_zero_on_zeroForcingStep_of_mulVec_eq_zero hA hAx ih
  intro v hv
  obtain ⟨n, hn⟩ := (G.mem_zeroForcingClosure B v).mp hv
  exact hiter n v hn

/-- The $K$-linear coordinate restriction map from `LinearMap.ker A.mulVecLin` to `B → K`. -/
def kerRestrictLinearMap {V : Type*} [Fintype V] (K : Type*) [CommSemiring K]
    (A : Matrix V V K) (B : Set V) : LinearMap.ker A.mulVecLin →ₗ[K] (B → K) where
  toFun x b := x.val b.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional expansion of `PaperLib.SimpleGraph.kerRestrictLinearMap`. -/
theorem kerRestrictLinearMap_def {V : Type*} [Fintype V] (K : Type*) [CommSemiring K]
    (A : Matrix V V K) (B : Set V) :
    kerRestrictLinearMap K A B =
      { toFun := fun x b ↦ x.val b.val
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } := by
  rfl

@[simp, grind =]
theorem kerRestrictLinearMap_apply {V : Type*} [Fintype V] (K : Type*) [CommSemiring K]
    (A : Matrix V V K) (B : Set V) (x : LinearMap.ker A.mulVecLin) (b : B) :
    kerRestrictLinearMap K A B x b = x.val b.val := by
  rfl

/-- If `A ∈ G.symmPattern K` and `B` is a zero forcing set of `G`, then the coordinate
restriction map `PaperLib.SimpleGraph.kerRestrictLinearMap K A B` is injective. -/
theorem kerRestrictLinearMap_injective_of_isZeroForcingSet {V K : Type*} [Fintype V] [Field K]
    {G : SimpleGraph V} {A : Matrix V V K} (hA : A ∈ G.symmPattern K) {B : Set V}
    (hB : G.IsZeroForcingSet B) :
    Function.Injective (kerRestrictLinearMap K A B) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  have hAx : A *ᵥ x.val = 0 := LinearMap.mem_ker.mp x.property
  have hBx : ∀ u ∈ B, x.val u = 0 := fun u hu ↦ congr_fun hx ⟨u, hu⟩
  refine Subtype.ext (funext fun v ↦ ?_)
  have hv : v ∈ G.zeroForcingClosure B := by
    rw [(G.isZeroForcingSet_iff B).mp hB]
    exact Set.mem_univ v
  exact eq_zero_on_zeroForcingClosure_of_mulVec_eq_zero hA hAx hBx v hv

/-- **AIM Nullity Bound for a Zero Forcing Set**: for every symmetric matrix `A ∈ G.symmPattern K`
and every zero forcing set `B` of `G`, the nullity of `A.mulVecLin` is at most `B.ncard`. -/
theorem finrank_ker_le_ncard_of_isZeroForcingSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    {K : Type*} [Field K] {A : Matrix V V K} (hA : A ∈ G.symmPattern K) {B : Set V}
    (hB : G.IsZeroForcingSet B) :
    Module.finrank K (LinearMap.ker A.mulVecLin) ≤ B.ncard := by
  classical
  have hinj := kerRestrictLinearMap_injective_of_isZeroForcingSet hA hB
  have hcard : Fintype.card B = B.ncard :=
    (Nat.card_eq_fintype_card (α := B)).symm.trans (Nat.card_coe_set_eq B)
  calc
    Module.finrank K (LinearMap.ker A.mulVecLin)
      = Module.finrank K (LinearMap.range (kerRestrictLinearMap K A B)) :=
        (LinearMap.finrank_range_of_inj hinj).symm
    _ ≤ Module.finrank K (B → K) := Submodule.finrank_le _
    _ = Fintype.card B := Module.finrank_fintype_fun_eq_card K
    _ = B.ncard := hcard

/-- **AIM Maximum Nullity - Zero Forcing Theorem**: for every finite simple graph `G` and every
field `K`, $M(G; K) \le Z(G)$. -/
theorem maxNullity_le_zeroForcingNumber {V : Type*} [Fintype V] (G : SimpleGraph V)
    (K : Type*) [Field K] :
    maxNullity G K ≤ G.zeroForcingNumber := by
  obtain ⟨B, hB, hBcard⟩ := G.exists_isZeroForcingSet_ncard_eq
  rw [← hBcard, maxNullity_le_iff]
  exact fun A hA ↦ finrank_ker_le_ncard_of_isZeroForcingSet hA hB

/-- Rank-form corollary of the AIM theorem: for every finite simple graph `G` and every field `K`,
$|V(G)| \le \mathrm{mr}(G; K) + Z(G)$. -/
theorem card_le_minRank_add_zeroForcingNumber {V : Type*} [Fintype V] (G : SimpleGraph V)
    (K : Type*) [Field K] :
    Fintype.card V ≤ G.minRank K + G.zeroForcingNumber := by
  have hrn := minRank_add_maxNullity_eq_card G K
  have hzf := maxNullity_le_zeroForcingNumber G K
  omega

/-- **Equality Certificate for the AIM Bound**: if a zero forcing set `B` of `G` satisfies
`B.ncard ≤ PaperLib.SimpleGraph.maxNullity G K`, then
`PaperLib.SimpleGraph.maxNullity G K = G.zeroForcingNumber = B.ncard` and
`G.minRank K = Fintype.card V - B.ncard`. -/
theorem maxNullity_eq_zeroForcingNumber_of_isZeroForcingSet_of_ncard_le {V : Type*}
    [Fintype V] {G : SimpleGraph V} {K : Type*} [Field K] {B : Set V}
    (hB : G.IsZeroForcingSet B) (hle : B.ncard ≤ maxNullity G K) :
    maxNullity G K = G.zeroForcingNumber ∧ G.zeroForcingNumber = B.ncard ∧
      G.minRank K = Fintype.card V - B.ncard := by
  have hzf := maxNullity_le_zeroForcingNumber G K
  have hBzf := G.zeroForcingNumber_le_of_isZeroForcingSet hB
  have hrn := minRank_add_maxNullity_eq_card G K
  omega

end AimZeroForcingBound

/-! ### 5. Concrete Nontrivial Witnesses on $C_4$ and $P_3$ -/

section Witnesses

/-- Adjacent pair `{0, 1}` is a zero forcing set of the `4`-cycle `SimpleGraph.cycleGraph 4`. -/
theorem isZeroForcingSet_cycleGraph_four_pair :
    (cycleGraph 4).IsZeroForcingSet {0, 1} := by
  rw [isZeroForcingSet_iff]
  refine Set.eq_univ_iff_forall.mpr fun v ↦
    (cycleGraph 4).zeroForcingStep_subset_zeroForcingClosure {0, 1} ?_
  fin_cases v
  · exact Or.inl (by simp)
  · exact Or.inl (by simp)
  · refine Or.inr ⟨1, ((cycleGraph 4).zeroForces_iff {0, 1} 1 2).mpr
      ⟨by simp, by decide, by decide, ?_⟩⟩
    intro w hadj hw
    fin_cases w <;> revert hadj hw <;> decide
  · refine Or.inr ⟨0, ((cycleGraph 4).zeroForces_iff {0, 1} 0 3).mpr
      ⟨by simp, by decide, by decide, ?_⟩⟩
    intro w hadj hw
    fin_cases w <;> revert hadj hw <;> decide

/-- Exact zero forcing number of the `4`-cycle: $Z(C_4) = 2$. -/
@[simp]
theorem zeroForcingNumber_cycleGraph_four :
    (cycleGraph 4).zeroForcingNumber = 2 := by
  refine le_antisymm ?_ ?_
  · have hle :=
      (cycleGraph 4).zeroForcingNumber_le_of_isZeroForcingSet
        isZeroForcingSet_cycleGraph_four_pair
    have hcard : ({0, 1} : Set (Fin 4)).ncard = 2 := Set.ncard_pair (by decide)
    omega
  · simpa [maxNullity_cycleGraph_four] using
      maxNullity_le_zeroForcingNumber (cycleGraph 4) ℝ

/-- Negative witness on $C_4$: a single vertex `{0}` is not a zero forcing set of
`SimpleGraph.cycleGraph 4`. -/
theorem not_isZeroForcingSet_cycleGraph_four_singleton :
    ¬ (cycleGraph 4).IsZeroForcingSet {0} := by
  intro h
  have hle := (cycleGraph 4).zeroForcingNumber_le_of_isZeroForcingSet h
  rw [zeroForcingNumber_cycleGraph_four, Set.ncard_singleton] at hle
  omega

/-- Equality benchmark for the AIM bound on $C_4$: over every field `K`,
$M(C_4; K) = Z(C_4) = 2$. -/
theorem maxNullity_cycleGraph_four_eq_zeroForcingNumber (K : Type*) [Field K] :
    maxNullity (cycleGraph 4) K = (cycleGraph 4).zeroForcingNumber := by
  rw [maxNullity_cycleGraph_four, zeroForcingNumber_cycleGraph_four]

/-- Exact maximum nullity of `pathGraph 3` over any field `K`: $M(P_3; K) = 1$. -/
theorem maxNullity_pathGraph_three (K : Type*) [Field K] :
    maxNullity (pathGraph 3) K = 1 :=
  maxNullity_pathGraph_of_pos (by decide) K

/-- Exact zero forcing number of `pathGraph 3`: $Z(P_3) = 1$. -/
theorem zeroForcingNumber_pathGraph_three :
    (pathGraph 3).zeroForcingNumber = 1 :=
  zeroForcingNumber_pathGraph (by decide)

/-- Equality benchmark for the AIM bound on $P_3$: over every field `K`,
$M(P_3; K) = Z(P_3) = 1$. -/
theorem maxNullity_pathGraph_three_eq_zeroForcingNumber (K : Type*) [Field K] :
    maxNullity (pathGraph 3) K = (pathGraph 3).zeroForcingNumber := by
  rw [maxNullity_pathGraph_three, zeroForcingNumber_pathGraph_three]

/-- The two single-edge subgraphs of `SimpleGraph.pathGraph 3` indexed by `Fin 2`. -/
def pathGraphThreeEdgeCover (i : Fin 2) : (pathGraph 3).Subgraph :=
  if i = 0 then (pathGraph 3).subgraphOfAdj (v := 0) (w := 1) (by decide)
  else (pathGraph 3).subgraphOfAdj (v := 1) (w := 2) (by decide)

/-- Definitional expansion of `PaperLib.SimpleGraph.pathGraphThreeEdgeCover`. -/
theorem pathGraphThreeEdgeCover_def (i : Fin 2) :
    pathGraphThreeEdgeCover i =
      if i = 0 then (pathGraph 3).subgraphOfAdj (v := 0) (w := 1) (by decide)
      else (pathGraph 3).subgraphOfAdj (v := 1) (w := 2) (by decide) := by
  rfl

/-- Decidable vertex membership on each subgraph in
`PaperLib.SimpleGraph.pathGraphThreeEdgeCover`. -/
instance instDecidablePredPathGraphThreeEdgeCoverVerts (i : Fin 2) :
    DecidablePred (· ∈ (pathGraphThreeEdgeCover i).verts) := by
  rw [pathGraphThreeEdgeCover_def]
  split_ifs <;> rw [subgraphOfAdj_verts] <;> infer_instance

/-- Non-vacuity witness for `PaperLib.SimpleGraph.IsSubgraphEdgeCover`: the two edges `{0, 1}`
and `{1, 2}` cover `SimpleGraph.pathGraph 3`. -/
theorem isSubgraphEdgeCover_pathGraph_three_edges :
    IsSubgraphEdgeCover (pathGraph 3) pathGraphThreeEdgeCover := by
  rw [isSubgraphEdgeCover_iff_adj]
  intro u v hadj
  fin_cases u <;> fin_cases v
  · exact absurd hadj (by decide)
  · exact ⟨0, by simp [pathGraphThreeEdgeCover]⟩
  · exact absurd hadj (by decide)
  · exact ⟨0, by simp [pathGraphThreeEdgeCover]⟩
  · exact absurd hadj (by decide)
  · exact ⟨1, by simp [pathGraphThreeEdgeCover]⟩
  · exact absurd hadj (by decide)
  · exact ⟨1, by simp [pathGraphThreeEdgeCover]⟩
  · exact absurd hadj (by decide)

/-- Non-vacuity witness for the disjointness hypothesis of
`PaperLib.SimpleGraph.minRank_le_sum_of_pairwise_disjoint_edgeSet`: the two single-edge subgraphs
in `PaperLib.SimpleGraph.pathGraphThreeEdgeCover` have disjoint edge sets. -/
theorem pairwise_disjoint_pathGraphThreeEdgeCover :
    Pairwise fun i j ↦
      Disjoint (pathGraphThreeEdgeCover i).edgeSet (pathGraphThreeEdgeCover j).edgeSet := by
  intro i j hij
  rw [Set.disjoint_left]
  intro e hi hj
  induction e using Sym2.ind with | mk u v =>
  rw [_root_.SimpleGraph.Subgraph.mem_edgeSet] at hi hj
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · fin_cases u <;> fin_cases v <;> revert hi hj <;> simp [pathGraphThreeEdgeCover]
  · fin_cases u <;> fin_cases v <;> revert hi hj <;> simp [pathGraphThreeEdgeCover]
  · exact hij rfl

/-- Tightness witness for the Fallat-Hogben edge-covering bound on `SimpleGraph.pathGraph 3`:
$\mathrm{mr}(P_3; K) = \mathrm{mr}(e_0; K) + \mathrm{mr}(e_1; K) = 2$. -/
theorem minRank_pathGraph_three_eq_sum_edgeCover (K : Type*) [Field K] :
    (pathGraph 3).minRank K =
      ∑ i : Fin 2, (pathGraphThreeEdgeCover i).coe.minRank K := by
  have htop : ∀ i : Fin 2, (pathGraphThreeEdgeCover i).coe = ⊤ := by
    intro i
    ext ⟨a, ha⟩ ⟨b, hb⟩
    rw [_root_.SimpleGraph.top_adj, ne_eq, Subtype.mk.injEq]
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      revert ha hb <;> simp [pathGraphThreeEdgeCover]
  have hcard : ∀ i : Fin 2, 2 ≤ Fintype.card (pathGraphThreeEdgeCover i).verts := by
    intro i
    rw [(Nat.card_eq_fintype_card (α := (pathGraphThreeEdgeCover i).verts)).symm.trans
      (Nat.card_coe_set_eq _)]
    fin_cases i <;>
      simp [pathGraphThreeEdgeCover, Set.ncard_pair (by decide : (0 : Fin 3) ≠ 1),
        Set.ncard_pair (by decide : (1 : Fin 3) ≠ 2)]
  rw [minRank_pathGraph_three, Fin.sum_univ_two]
  have h0 : (pathGraphThreeEdgeCover 0).coe.minRank K = 1 := by
    rw [htop 0, minRank_top K (hcard 0)]
  have h1 : (pathGraphThreeEdgeCover 1).coe.minRank K = 1 := by
    rw [htop 1, minRank_top K (hcard 1)]
  omega

/-- Non-tautology witness for `PaperLib.SimpleGraph.IsSubgraphEdgeCover`: a single edge of
`SimpleGraph.pathGraph 3` does not cover `SimpleGraph.pathGraph 3`. -/
theorem not_isSubgraphEdgeCover_pathGraph_three_single_edge :
    ¬ IsSubgraphEdgeCover (pathGraph 3)
      (fun _ : Unit ↦ (pathGraph 3).subgraphOfAdj (v := 0) (w := 1) (by decide)) := by
  rw [isSubgraphEdgeCover_iff_adj]
  intro h
  obtain ⟨⟨⟩, hadj⟩ := h (u := 1) (v := 2) (by decide)
  simp [subgraphOfAdj] at hadj

end Witnesses

end PaperLib.SimpleGraph

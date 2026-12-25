module

public import PaperLib.Algebra.Lie.Generation
public import PaperLib.Combinatorics.SimpleGraph.Energy
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.Combinatorics.TopologicalIndex.Degree

import PaperLib.Combinatorics.WeightedSpectrum.Equitable
import PaperLib.LinearAlgebra.Charpoly.SylvesterResultant.Splits

/-!
# Graph Singularity, Simple Adjacency Spectra, and Energetic Classes

Adjacency singularity and nonsingularity, simple adjacency spectra (absence of repeated
eigenvalues), unweighted false-twin and true-twin eigenvalue multiplicity bounds, the
maximum-degree upper bound and connected equality characterization for `SimpleGraph.spectralRadius`,
complete-graph energy formulas on arbitrary finite vertex types, Gutman's energetic graph classes
(`IsHyperenergetic`, `IsNonHyperenergetic`, `IsBorderenergetic`, `IsHypoenergetic`), and exact
characteristic polynomials and energies of rook graphs `K_m □ K_m` providing non-complete
borderenergetic and hyperenergetic witnesses.

## Main declarations

- **Singularity, nonsingularity, and simple adjacency spectra**:
  `SimpleGraph.IsSingular`, `SimpleGraph.IsNonsingular`,
  `SimpleGraph.not_isSingular_iff_isNonsingular`, `SimpleGraph.not_isNonsingular_iff_isSingular`,
  `SimpleGraph.isSingular_iff_det_adjMatrix_int_eq_zero`,
  `SimpleGraph.isNonsingular_iff_det_adjMatrix_int_ne_zero`,
  `SimpleGraph.isSingular_iff_exists_adjEigenvalues_eq_zero`,
  `SimpleGraph.isNonsingular_iff_forall_adjEigenvalues_ne_zero`,
  `SimpleGraph.isSingular_iff_zero_mem_roots_charpoly`,
  `SimpleGraph.isSingular_iff_pos_rootMultiplicity_zero`,
  `SimpleGraph.isSingular_of_pos_rootMultiplicity_zero`,
  `SimpleGraph.Iso.isSingular_iff`, `SimpleGraph.Iso.isNonsingular_iff`,
  `SimpleGraph.HasSimpleSpectrum`,
  `SimpleGraph.hasSimpleSpectrum_iff_forall_rootMultiplicity_le_one`,
  `SimpleGraph.hasSimpleSpectrum_iff_injective_adjEigenvalues`,
  `SimpleGraph.hasSimpleSpectrum_iff_strictAnti_adjEigenvalues`,
  `SimpleGraph.not_hasSimpleSpectrum_of_two_le_rootMultiplicity`,
  `SimpleGraph.Iso.hasSimpleSpectrum_iff`.
- **Unweighted false-twin and true-twin eigenvalue multiplicities**:
  `SimpleGraph.le_rootMultiplicity_zero_charpoly_adjMatrix_of_falseTwins`,
  `SimpleGraph.le_count_zero_roots_charpoly_adjMatrix_of_falseTwins`,
  `SimpleGraph.X_pow_sub_one_dvd_charpoly_adjMatrix_of_falseTwins`,
  `SimpleGraph.le_rootMultiplicity_zero_charpoly_adjMatrix_of_neighborSet_eq`,
  `SimpleGraph.le_count_zero_roots_charpoly_adjMatrix_of_neighborSet_eq`,
  `SimpleGraph.adj_of_insert_neighborSet_eq`,
  `SimpleGraph.neighborFinset_sdiff_singleton_eq_of_insert_neighborSet_eq`,
  `SimpleGraph.le_rootMultiplicity_neg_one_charpoly_adjMatrix_of_trueTwins`,
  `SimpleGraph.le_rootMultiplicity_neg_one_charpoly_adjMatrix_of_closedNeighbor_eq`,
  `SimpleGraph.le_count_neg_one_roots_charpoly_adjMatrix_of_closedNeighbor_eq`,
  `SimpleGraph.X_add_one_pow_sub_one_dvd_charpoly_adjMatrix_of_closedNeighbor_eq`.
- **Maximum-degree spectral-radius bound and complete-graph energy**:
  `SimpleGraph.neighborDegreeSum_le_maxDegree_sq`,
  `SimpleGraph.maxNeighborDegreeSum_le_maxDegree_sq`,
  `SimpleGraph.spectralRadius_le_maxDegree`, `SimpleGraph.spectralRadius_eq_adjSpectralRadius`,
  `SimpleGraph.IsRegularOfDegree.spectralRadius_eq`,
  `SimpleGraph.IsRegular.spectralRadius_eq_maxDegree`,
  `SimpleGraph.Connected.spectralRadius_eq_maxDegree_iff_isRegular`,
  `SimpleGraph.adjMatrix_completeGraph_eq_onesSubOne`,
  `SimpleGraph.adjMatrix_top_real_eq_onesSubOne`, `SimpleGraph.charpoly_adjMatrix_top_real`,
  `SimpleGraph.energy_completeGraph`, `SimpleGraph.energy_top_of_nonempty`.
- **Gutman's energetic graph classes (`Gutman 1999, 2011`)**:
  `SimpleGraph.IsHyperenergetic`, `SimpleGraph.IsNonHyperenergetic`,
  `SimpleGraph.IsBorderenergetic`, `SimpleGraph.IsHypoenergetic`,
  `SimpleGraph.isHyperenergetic_iff_of_nonempty`, `SimpleGraph.isNonHyperenergetic_iff_of_nonempty`,
  `SimpleGraph.isBorderenergetic_iff_of_nonempty`, `SimpleGraph.Iso.isHyperenergetic_iff`,
  `SimpleGraph.Iso.isNonHyperenergetic_iff`, `SimpleGraph.Iso.isBorderenergetic_iff`,
  `SimpleGraph.Iso.isHypoenergetic_iff`, `SimpleGraph.energetic_trichotomy_of_nonempty`,
  `SimpleGraph.isBorderenergetic_top`, `SimpleGraph.isHypoenergetic_bot`,
  `SimpleGraph.isNonHyperenergetic_bot`, `SimpleGraph.IsHypoenergetic.isNonHyperenergetic`.
- **Rook-graph spectra and concrete non-degenerate witnesses**:
  `SimpleGraph.charpoly_adjMatrix_boxProd_top_fin_prod`,
  `SimpleGraph.charpoly_adjMatrix_boxProd_top_fin`, `SimpleGraph.boxProd_top_fin_ne_top`,
  `SimpleGraph.energy_boxProd_top_fin`, `SimpleGraph.isHyperenergetic_boxProd_top_fin`,
  `SimpleGraph.isNonsingular_top_fin_three`, `SimpleGraph.isSingular_pathGraph_of_odd`,
  `SimpleGraph.isSingular_pathGraph_three`, `SimpleGraph.hasSimpleSpectrum_pathGraph`,
  `SimpleGraph.hasSimpleSpectrum_pathGraph_three`,
  `SimpleGraph.not_hasSimpleSpectrum_top_of_three_le_card`,
  `SimpleGraph.not_hasSimpleSpectrum_top_fin_three`, `SimpleGraph.energy_pathGraph_three`,
  `SimpleGraph.isHypoenergetic_pathGraph_three`, `SimpleGraph.not_isHypoenergetic_top_fin_three`,
  `SimpleGraph.isNonHyperenergetic_pathGraph_three`, `SimpleGraph.boxProd_top_fin_three_ne_top`,
  `SimpleGraph.energy_boxProd_top_fin_three`, `SimpleGraph.isBorderenergetic_boxProd_top_fin_three`,
  `SimpleGraph.energy_boxProd_top_fin_four`, `SimpleGraph.isHyperenergetic_boxProd_top_fin_four`.

## References

* Bilal Ahmad Rather, *A note on the eigenvalues of zero divisor graphs associated with
  commutative rings*, arXiv:2401.02554 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix Polynomial

namespace SimpleGraph

/-! ### 1. Graph Singularity and Simple Adjacency Spectra -/

section SingularityAndSimpleSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite simple graph `G` is **singular** if its real adjacency matrix has determinant `0`. -/
def IsSingular (G : SimpleGraph V) [DecidableRel G.Adj] : Prop := (G.adjMatrix ℝ).det = 0

theorem isSingular_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsSingular ↔ (G.adjMatrix ℝ).det = 0 := Iff.rfl

@[simp, grind =] theorem isSingular_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsSingular ↔ (G.adjMatrix ℝ).det = 0 := Iff.rfl

/-- A finite simple graph `G` is **nonsingular** if `(G.adjMatrix ℝ).det ≠ 0`. -/
def IsNonsingular (G : SimpleGraph V) [DecidableRel G.Adj] : Prop := (G.adjMatrix ℝ).det ≠ 0

theorem isNonsingular_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsNonsingular ↔ (G.adjMatrix ℝ).det ≠ 0 := Iff.rfl

@[simp, grind =] theorem isNonsingular_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsNonsingular ↔ (G.adjMatrix ℝ).det ≠ 0 := Iff.rfl

/-- A finite simple graph is not singular if and only if it is nonsingular. -/
theorem not_isSingular_iff_isNonsingular (G : SimpleGraph V) [DecidableRel G.Adj] :
    ¬ G.IsSingular ↔ G.IsNonsingular := by simp

/-- A finite simple graph is not nonsingular if and only if it is singular. -/
theorem not_isNonsingular_iff_isSingular (G : SimpleGraph V) [DecidableRel G.Adj] :
    ¬ G.IsNonsingular ↔ G.IsSingular := by simp

/-- A singular finite simple graph is not nonsingular. -/
theorem IsSingular.not_isNonsingular {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.IsSingular) : ¬ G.IsNonsingular := (not_isNonsingular_iff_isSingular G).mpr h

/-- A nonsingular finite simple graph is not singular. -/
theorem IsNonsingular.not_isSingular {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.IsNonsingular) : ¬ G.IsSingular := (not_isSingular_iff_isNonsingular G).mpr h

/-- `G` is singular if and only if `(G.adjMatrix ℤ).det = 0`. -/
theorem isSingular_iff_det_adjMatrix_int_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsSingular ↔ (G.adjMatrix ℤ).det = 0 := by
  rw [isSingular_iff, ← G.map_det_adjMatrix (Int.castRingHom ℝ)]
  exact Int.cast_eq_zero

/-- `G` is nonsingular if and only if `(G.adjMatrix ℤ).det ≠ 0`. -/
theorem isNonsingular_iff_det_adjMatrix_int_ne_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsNonsingular ↔ (G.adjMatrix ℤ).det ≠ 0 :=
  (not_isSingular_iff_isNonsingular G).symm.trans G.isSingular_iff_det_adjMatrix_int_eq_zero.not

/-- `G` is singular if and only if at least one ordered real adjacency eigenvalue vanishes. -/
theorem isSingular_iff_exists_adjEigenvalues_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsSingular ↔ ∃ i : Fin (Fintype.card V), G.adjEigenvalues i = 0 := by
  rw [isSingular_iff, G.det_adjMatrix_real_eq_prod_adjEigenvalues, Finset.prod_eq_zero_iff]; simp

/-- `G` is nonsingular if and only if every ordered real adjacency eigenvalue is nonzero. -/
theorem isNonsingular_iff_forall_adjEigenvalues_ne_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsNonsingular ↔ ∀ i : Fin (Fintype.card V), G.adjEigenvalues i ≠ 0 := by
  rw [← not_isSingular_iff_isNonsingular, isSingular_iff_exists_adjEigenvalues_eq_zero, not_exists]

/-- `G` is singular if and only if `0` belongs to `(G.adjMatrix ℝ).charpoly.roots`. -/
theorem isSingular_iff_zero_mem_roots_charpoly (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsSingular ↔ (0 : ℝ) ∈ (G.adjMatrix ℝ).charpoly.roots := by
  rw [isSingular_iff_exists_adjEigenvalues_eq_zero, G.roots_charpoly_adjMatrix_real]; simp

/-- `G` is singular if and only if `0` has positive multiplicity in `(G.adjMatrix ℝ).charpoly`. -/
theorem isSingular_iff_pos_rootMultiplicity_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsSingular ↔ 0 < (G.adjMatrix ℝ).charpoly.rootMultiplicity 0 := by
  rw [isSingular_iff_zero_mem_roots_charpoly, ← Multiset.count_pos, Polynomial.count_roots]

/-- Positive algebraic multiplicity of `0` in `(G.adjMatrix ℝ).charpoly` implies `G.IsSingular`. -/
theorem isSingular_of_pos_rootMultiplicity_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : 0 < (G.adjMatrix ℝ).charpoly.rootMultiplicity 0) : G.IsSingular :=
  G.isSingular_iff_pos_rootMultiplicity_zero.mpr h

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsSingular`. -/
theorem Iso.isSingular_iff {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : G.IsSingular ↔ H.IsSingular := by
  rw [SimpleGraph.isSingular_iff, SimpleGraph.isSingular_iff, e.det_adjMatrix_eq ℝ]

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsNonsingular`. -/
theorem Iso.isNonsingular_iff {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : G.IsNonsingular ↔ H.IsNonsingular := by
  rw [SimpleGraph.isNonsingular_iff, SimpleGraph.isNonsingular_iff, e.det_adjMatrix_eq ℝ]

/-- A finite simple graph `G` has **simple adjacency spectrum** (no repeated eigenvalues) if the
root multiset of `(G.adjMatrix ℝ).charpoly` is duplicate-free. -/
def HasSimpleSpectrum (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (G.adjMatrix ℝ).charpoly.roots.Nodup

theorem hasSimpleSpectrum_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.HasSimpleSpectrum ↔ (G.adjMatrix ℝ).charpoly.roots.Nodup := Iff.rfl

@[simp, grind =] theorem hasSimpleSpectrum_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.HasSimpleSpectrum ↔ (G.adjMatrix ℝ).charpoly.roots.Nodup := Iff.rfl

/-- `G` has simple adjacency spectrum iff every `r : ℝ` has root multiplicity `≤ 1` in
`(G.adjMatrix ℝ).charpoly`. -/
theorem hasSimpleSpectrum_iff_forall_rootMultiplicity_le_one (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.HasSimpleSpectrum ↔ ∀ r : ℝ, (G.adjMatrix ℝ).charpoly.rootMultiplicity r ≤ 1 := by
  rw [hasSimpleSpectrum_iff, Multiset.nodup_iff_count_le_one]
  exact forall_congr' fun r ↦ by rw [Polynomial.count_roots]

/-- `G` has simple adjacency spectrum if and only if `G.adjEigenvalues` is injective. -/
theorem hasSimpleSpectrum_iff_injective_adjEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.HasSimpleSpectrum ↔ Function.Injective G.adjEigenvalues := by
  rw [hasSimpleSpectrum_iff, G.roots_charpoly_adjMatrix_real, Fin.univ_val_map,
    Multiset.coe_nodup, List.nodup_ofFn]

/-- `G` has simple adjacency spectrum if and only if `G.adjEigenvalues` is strictly antitone. -/
theorem hasSimpleSpectrum_iff_strictAnti_adjEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.HasSimpleSpectrum ↔ StrictAnti G.adjEigenvalues := by
  rw [hasSimpleSpectrum_iff_injective_adjEigenvalues]
  exact ⟨fun hinj i j hij ↦ lt_of_le_of_ne (G.adjEigenvalues_antitone hij.le)
    (fun h ↦ hij.ne' (hinj h)), StrictAnti.injective⟩

/-- Any root of `(G.adjMatrix ℝ).charpoly` of multiplicity at least `2` refutes
`G.HasSimpleSpectrum`. -/
theorem not_hasSimpleSpectrum_of_two_le_rootMultiplicity {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℝ} (h : 2 ≤ (G.adjMatrix ℝ).charpoly.rootMultiplicity r) : ¬ G.HasSimpleSpectrum := by
  intro hs
  have h1 := G.hasSimpleSpectrum_iff_forall_rootMultiplicity_le_one.mp hs r
  omega

/-- Graph isomorphisms preserve and reflect `SimpleGraph.HasSimpleSpectrum`. -/
theorem Iso.hasSimpleSpectrum_iff {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : G.HasSimpleSpectrum ↔ H.HasSimpleSpectrum := by
  rw [SimpleGraph.hasSimpleSpectrum_iff, SimpleGraph.hasSimpleSpectrum_iff,
    e.charpoly_adjMatrix_eq ℝ]

end SingularityAndSimpleSpectrum

/-! ### 2. Unweighted Twin Eigenvalue Multiplicity Lemmas -/

/-- Distinct vertices with equal closed neighborhoods `insert u (G.neighborSet u)` are adjacent. -/
theorem adj_of_insert_neighborSet_eq {V : Type*} (G : SimpleGraph V) {u v : V}
    (h : insert u (G.neighborSet u) = insert v (G.neighborSet v)) (huv : u ≠ v) :
    G.Adj u v := by
  have hu : u ∈ insert v (G.neighborSet v) := h ▸ Set.mem_insert u _
  rcases Set.mem_insert_iff.mp hu with rfl | hv
  · exact absurd rfl huv
  · exact ((G.mem_neighborSet v u).mp hv).symm

section UnweightedTwins

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Unweighted false-twin zero-eigenvalue multiplicity**: if all vertices in `S : Finset V`
share the same open neighborhood finset in `G`, then
`S.card - 1 ≤ (G.adjMatrix ℝ).charpoly.rootMultiplicity 0`. -/
theorem le_rootMultiplicity_zero_charpoly_adjMatrix_of_falseTwins {S : Finset V}
    (hS : ∀ u ∈ S, ∀ v ∈ S, G.neighborFinset u = G.neighborFinset v) :
    S.card - 1 ≤ (G.adjMatrix ℝ).charpoly.rootMultiplicity 0 := by
  rw [← G.weightedAdjMatrix_adjWeight_eq_adjMatrix]
  exact G.le_rootMultiplicity_zero_charpoly_weightedAdjMatrix_of_falseTwins adjWeight hS

/-- Root-count form of `le_rootMultiplicity_zero_charpoly_adjMatrix_of_falseTwins`. -/
theorem le_count_zero_roots_charpoly_adjMatrix_of_falseTwins {S : Finset V}
    (hS : ∀ u ∈ S, ∀ v ∈ S, G.neighborFinset u = G.neighborFinset v) :
    S.card - 1 ≤ Multiset.count 0 (G.adjMatrix ℝ).charpoly.roots := by
  rw [Polynomial.count_roots]
  exact G.le_rootMultiplicity_zero_charpoly_adjMatrix_of_falseTwins hS

/-- Characteristic-polynomial divisibility for unweighted false twins:
`X ^ (S.card - 1) ∣ (G.adjMatrix ℝ).charpoly`. -/
theorem X_pow_sub_one_dvd_charpoly_adjMatrix_of_falseTwins {S : Finset V}
    (hS : ∀ u ∈ S, ∀ v ∈ S, G.neighborFinset u = G.neighborFinset v) :
    Polynomial.X ^ (S.card - 1) ∣ (G.adjMatrix ℝ).charpoly := by
  rw [← G.weightedAdjMatrix_adjWeight_eq_adjMatrix]
  exact G.X_pow_sub_one_dvd_charpoly_weightedAdjMatrix_of_falseTwins adjWeight hS

/-- `neighborSet` form of unweighted false-twin zero-eigenvalue multiplicity. -/
theorem le_rootMultiplicity_zero_charpoly_adjMatrix_of_neighborSet_eq {S : Finset V}
    (hS : ∀ u ∈ S, ∀ v ∈ S, G.neighborSet u = G.neighborSet v) :
    S.card - 1 ≤ (G.adjMatrix ℝ).charpoly.rootMultiplicity 0 := by
  refine G.le_rootMultiplicity_zero_charpoly_adjMatrix_of_falseTwins fun u hu v hv ↦ ?_
  ext w; simp only [mem_neighborFinset, ← mem_neighborSet, hS u hu v hv]

/-- Root-count `neighborSet` form of unweighted false-twin multiplicity. -/
theorem le_count_zero_roots_charpoly_adjMatrix_of_neighborSet_eq {S : Finset V}
    (hS : ∀ u ∈ S, ∀ v ∈ S, G.neighborSet u = G.neighborSet v) :
    S.card - 1 ≤ Multiset.count 0 (G.adjMatrix ℝ).charpoly.roots := by
  rw [Polynomial.count_roots]
  exact G.le_rootMultiplicity_zero_charpoly_adjMatrix_of_neighborSet_eq hS

/-- Vertices with equal closed neighborhoods satisfy
`G.neighborFinset u \ {v} = G.neighborFinset v \ {u}`. -/
theorem neighborFinset_sdiff_singleton_eq_of_insert_neighborSet_eq {u v : V}
    (h : insert u (G.neighborSet u) = insert v (G.neighborSet v)) :
    G.neighborFinset u \ {v} = G.neighborFinset v \ {u} := by
  ext w
  simp only [Finset.mem_sdiff, Finset.mem_singleton, mem_neighborFinset]
  refine ⟨fun ⟨huw, hwv⟩ ↦ ?_, fun ⟨hvw, hwu⟩ ↦ ?_⟩
  · have hmem : w ∈ insert v (G.neighborSet v) :=
      h ▸ Set.mem_insert_of_mem u ((G.mem_neighborSet u w).mpr huw)
    exact ⟨(G.mem_neighborSet v w).mp (hmem.resolve_left hwv), (G.ne_of_adj huw).symm⟩
  · have hmem : w ∈ insert u (G.neighborSet u) :=
      h.symm ▸ Set.mem_insert_of_mem v ((G.mem_neighborSet v w).mpr hvw)
    exact ⟨(G.mem_neighborSet u w).mp (hmem.resolve_left hwu), (G.ne_of_adj hvw).symm⟩

/-- **Unweighted true-twin `(-1)`-eigenvalue multiplicity** (punctured-neighborhood form, valid
even when `S = ∅`). -/
theorem le_rootMultiplicity_neg_one_charpoly_adjMatrix_of_trueTwins {S : Finset V}
    (hclique : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v)
    (htwin : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.neighborFinset u \ {v} = G.neighborFinset v \ {u}) :
    S.card - 1 ≤ (G.adjMatrix ℝ).charpoly.rootMultiplicity (-1) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · simp
  · rw [← G.weightedAdjMatrix_adjWeight_eq_adjMatrix]
    simpa only [adjWeight_def] using
      G.le_rootMultiplicity_neg_charpoly_weightedAdjMatrix_of_trueTwins adjWeight hu₀ hclique htwin

/-- **Unweighted true-twin `(-1)`-eigenvalue multiplicity** (closed-neighborhood form, valid even
when `S = ∅`): if all vertices in `S : Finset V` share the same closed neighborhood
`insert u (G.neighborSet u)`, then `S.card - 1 ≤ (G.adjMatrix ℝ).charpoly.rootMultiplicity (-1)`.
-/
theorem le_rootMultiplicity_neg_one_charpoly_adjMatrix_of_closedNeighbor_eq {S : Finset V}
    (hS : ∀ u ∈ S, ∀ v ∈ S, insert u (G.neighborSet u) = insert v (G.neighborSet v)) :
    S.card - 1 ≤ (G.adjMatrix ℝ).charpoly.rootMultiplicity (-1) :=
  G.le_rootMultiplicity_neg_one_charpoly_adjMatrix_of_trueTwins
    (fun u hu v hv huv ↦ G.adj_of_insert_neighborSet_eq (hS u hu v hv) huv)
    (fun u hu v hv _ ↦ G.neighborFinset_sdiff_singleton_eq_of_insert_neighborSet_eq (hS u hu v hv))

/-- Root-count form of `le_rootMultiplicity_neg_one_charpoly_adjMatrix_of_closedNeighbor_eq`. -/
theorem le_count_neg_one_roots_charpoly_adjMatrix_of_closedNeighbor_eq {S : Finset V}
    (hS : ∀ u ∈ S, ∀ v ∈ S, insert u (G.neighborSet u) = insert v (G.neighborSet v)) :
    S.card - 1 ≤ Multiset.count (-1) (G.adjMatrix ℝ).charpoly.roots := by
  rw [Polynomial.count_roots]
  exact G.le_rootMultiplicity_neg_one_charpoly_adjMatrix_of_closedNeighbor_eq hS

/-- Characteristic-polynomial divisibility for unweighted closed-neighborhood true twins:
`(X + 1) ^ (S.card - 1) ∣ (G.adjMatrix ℝ).charpoly`. -/
theorem X_add_one_pow_sub_one_dvd_charpoly_adjMatrix_of_closedNeighbor_eq {S : Finset V}
    (hS : ∀ u ∈ S, ∀ v ∈ S, insert u (G.neighborSet u) = insert v (G.neighborSet v)) :
    (Polynomial.X + 1) ^ (S.card - 1) ∣ (G.adjMatrix ℝ).charpoly := by
  have hdvd := (Polynomial.le_rootMultiplicity_iff
    (G.adjMatrix ℝ).charpoly_monic.ne_zero).mp
    (G.le_rootMultiplicity_neg_one_charpoly_adjMatrix_of_closedNeighbor_eq hS)
  simpa only [map_neg, map_one, sub_neg_eq_add] using hdvd

end UnweightedTwins

/-! ### 3. Maximum-Degree Spectral-Radius Bound and Complete-Graph Energy -/

section MaxDegreeAndCompleteEnergy

variable {V : Type*} [Fintype V]

/-- Every vertex `v` satisfies `G.neighborDegreeSum v ≤ G.maxDegree ^ 2`. -/
theorem neighborDegreeSum_le_maxDegree_sq (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.neighborDegreeSum v ≤ G.maxDegree ^ 2 := by
  rw [neighborDegreeSum_def, sq]
  calc
    ∑ u ∈ G.neighborFinset v, G.degree u
        ≤ ∑ _u ∈ G.neighborFinset v, G.maxDegree :=
          Finset.sum_le_sum fun u _ ↦ G.degree_le_maxDegree u
    _ = G.degree v * G.maxDegree := by
        rw [Finset.sum_const, smul_eq_mul, G.card_neighborFinset_eq_degree]
    _ ≤ G.maxDegree * G.maxDegree := Nat.mul_le_mul_right G.maxDegree (G.degree_le_maxDegree v)

/-- The maximum neighbor-degree sum satisfies `G.maxNeighborDegreeSum ≤ G.maxDegree ^ 2`. -/
theorem maxNeighborDegreeSum_le_maxDegree_sq (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.maxNeighborDegreeSum ≤ G.maxDegree ^ 2 := by
  rw [maxNeighborDegreeSum_def]
  exact Finset.sup_le fun v _ ↦ G.neighborDegreeSum_le_maxDegree_sq v

/-- **Maximum-degree upper bound on `SimpleGraph.spectralRadius`**:
`G.spectralRadius ≤ G.maxDegree`. -/
theorem spectralRadius_le_maxDegree [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.spectralRadius ≤ (G.maxDegree : ℝ) := by
  calc
    G.spectralRadius ≤ Real.sqrt (G.maxNeighborDegreeSum : ℝ) :=
      G.spectralRadius_le_sqrt_maxNeighborDegreeSum
    _ ≤ Real.sqrt ((G.maxDegree : ℝ) ^ 2) :=
      Real.sqrt_le_sqrt (by exact_mod_cast G.maxNeighborDegreeSum_le_maxDegree_sq)
    _ = (G.maxDegree : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)

/-- `SimpleGraph.spectralRadius` coincides unconditionally with `SimpleGraph.adjSpectralRadius`. -/
theorem spectralRadius_eq_adjSpectralRadius [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.spectralRadius = G.adjSpectralRadius := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [adjSpectralRadius_isEmpty, spectralRadius_def, norm_eq_zero]
    ext i
    exact False.elim (hV.false ((Fintype.equivFin V).symm i))
  · rw [G.spectralRadius_eq_adjEigenvalues_zero, G.adjSpectralRadius_eq_adjEigenvalues_zero]

/-- On a nonempty finite vertex type, a `d`-regular graph has `G.spectralRadius = d`. -/
theorem IsRegularOfDegree.spectralRadius_eq [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hd : G.IsRegularOfDegree d) : G.spectralRadius = (d : ℝ) := by
  rw [G.spectralRadius_eq_adjSpectralRadius]
  have hnn : ∀ i j : V, 0 ≤ G.adjMatrix ℝ i j := fun i j ↦ by
    simp only [adjMatrix_apply]; split_ifs <;> norm_num
  have hAv : G.adjMatrix ℝ *ᵥ (1 : V → ℝ) = (d : ℝ) • (1 : V → ℝ) := by
    ext v; simp [adjMatrix_mulVec_apply, Finset.sum_const, nsmul_eq_mul,
      card_neighborFinset_eq_degree, hd v]
  exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hnn (fun _ ↦ zero_lt_one) hAv

/-- On a nonempty finite vertex type, every regular graph satisfies
`G.spectralRadius = G.maxDegree`. -/
theorem IsRegular.spectralRadius_eq_maxDegree [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : G.IsRegular) : G.spectralRadius = (G.maxDegree : ℝ) := by
  obtain ⟨d, hd⟩ := h; rw [hd.spectralRadius_eq, hd.maxDegree_eq]

/-- **Connected equality characterization for `spectralRadius_le_maxDegree`**: for a connected
finite simple graph `G`, `G.spectralRadius = G.maxDegree` if and only if `G` is regular. -/
theorem Connected.spectralRadius_eq_maxDegree_iff_isRegular [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    G.spectralRadius = (G.maxDegree : ℝ) ↔ G.IsRegular := by
  have : Nonempty V := hG.nonempty
  refine ⟨fun heq ↦ ?_, fun hreg ↦ hreg.spectralRadius_eq_maxDegree⟩
  obtain ⟨x, hx_pos, -, heig⟩ := hG.exists_pos_unit_eigenvector_adjSpectralRadius
  rw [← G.spectralRadius_eq_adjSpectralRadius, heq] at heig
  obtain ⟨v₀, -, hv₀_max⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  have hstep : ∀ {u w : V}, x u = x v₀ → G.Adj u w → x w = x v₀ := by
    intro u w hu hadj
    have hrow := congrFun heig u
    simp only [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, hu] at hrow
    have hsum_nonneg : ∀ y ∈ G.neighborFinset u, 0 ≤ x v₀ - x y := fun y _ ↦
      sub_nonneg.mpr (hv₀_max y (Finset.mem_univ y))
    have hsum_le : ∑ y ∈ G.neighborFinset u, (x v₀ - x y) ≤ 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        G.card_neighborFinset_eq_degree, hrow]
      have hdeg : (G.degree u : ℝ) ≤ (G.maxDegree : ℝ) :=
        Nat.cast_le.mpr (G.degree_le_maxDegree u)
      nlinarith [hx_pos v₀]
    have hsum_zero : ∑ y ∈ G.neighborFinset u, (x v₀ - x y) = 0 :=
      le_antisymm hsum_le (Finset.sum_nonneg hsum_nonneg)
    have hw_zero := (Finset.sum_eq_zero_iff_of_nonneg hsum_nonneg).mp hsum_zero w
      ((G.mem_neighborFinset u w).mpr hadj)
    linarith
  have hwalk : ∀ {a b : V}, G.Walk a b → x a = x v₀ → x b = x v₀ := by
    intro a b wk
    induction wk with
    | nil => exact id
    | @cons a b c hab _ ih => exact fun ha ↦ ih (hstep ha hab)
  have hx_eq : ∀ u : V, x u = x v₀ := fun u ↦ hwalk (hG v₀ u).some rfl
  refine ⟨G.maxDegree, fun w ↦ ?_⟩
  have hrow := congrFun heig w
  simp only [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hrow
  have hsum_w : ∑ y ∈ G.neighborFinset w, x y = (G.degree w : ℝ) * x v₀ := by
    rw [Finset.sum_congr rfl fun y _ ↦ hx_eq y, Finset.sum_const, nsmul_eq_mul,
      G.card_neighborFinset_eq_degree]
  rw [hsum_w, hx_eq w] at hrow
  exact_mod_cast mul_right_cancel₀ (hx_pos v₀).ne' hrow

/-- Over any ring `R`, the adjacency matrix of `⊤ : SimpleGraph W` equals `Matrix.onesSubOne W R`.
-/
theorem adjMatrix_completeGraph_eq_onesSubOne {W : Type*} [DecidableEq W] (R : Type*) [Ring R] :
    (⊤ : SimpleGraph W).adjMatrix R = Matrix.onesSubOne W R := by
  ext i j; by_cases hij : i = j <;> simp [adjMatrix_apply, hij]

/-- Over `ℝ`, the adjacency matrix of `⊤ : SimpleGraph W` equals `Matrix.onesSubOne W ℝ`. -/
theorem adjMatrix_top_real_eq_onesSubOne {W : Type*} [DecidableEq W] :
    (⊤ : SimpleGraph W).adjMatrix ℝ = Matrix.onesSubOne W ℝ :=
  adjMatrix_completeGraph_eq_onesSubOne ℝ

/-- For any nonempty finite vertex type `V`, the characteristic polynomial of
`(⊤ : SimpleGraph V).adjMatrix ℝ` is `(X - C (|V| - 1)) * (X + 1) ^ (|V| - 1)`. -/
theorem charpoly_adjMatrix_top_real [DecidableEq V] [Nonempty V] :
    ((⊤ : SimpleGraph V).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C ((Fintype.card V : ℝ) - 1)) *
        (Polynomial.X + 1) ^ (Fintype.card V - 1) := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hre : Matrix.reindex e e ((⊤ : SimpleGraph V).adjMatrix ℝ) =
      (1 : ℝ) • Matrix.onesSubOne (Fin (Fintype.card V)) ℝ := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hcard : 1 ≤ Fintype.card V := Fintype.card_pos
  rw [← Matrix.charpoly_reindex e ((⊤ : SimpleGraph V).adjMatrix ℝ), hre,
    Matrix.charpoly_smul_onesSubOne hcard 1, mul_one, Nat.cast_sub hcard, Nat.cast_one, map_one]

/-- On any finite vertex type `V` (empty or nonempty), `(⊤ : SimpleGraph V).energy` equals
`2 * ((Fintype.card V - 1 : ℕ) : ℝ)`. -/
theorem energy_completeGraph [DecidableEq V] :
    (⊤ : SimpleGraph V).energy = 2 * ((Fintype.card V - 1 : ℕ) : ℝ) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [energy_def, Fintype.card_eq_zero]
  · let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    have hre : Matrix.reindex e e ((⊤ : SimpleGraph V).adjMatrix ℝ) =
        (1 : ℝ) • Matrix.onesSubOne (Fin (Fintype.card V)) ℝ := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [(⊤ : SimpleGraph V).energy_eq_charpolyEnergy,
      ← Matrix.charpolyEnergy_reindex e ((⊤ : SimpleGraph V).adjMatrix ℝ), hre,
      Matrix.charpolyEnergy_smul_onesSubOne Fintype.card_pos 1, abs_one, mul_one]

/-- On any nonempty finite vertex type `V`, `(⊤ : SimpleGraph V).energy = 2 * (|V| - 1)`. -/
theorem energy_top_of_nonempty [DecidableEq V] [Nonempty V] :
    (⊤ : SimpleGraph V).energy = 2 * ((Fintype.card V : ℝ) - 1) := by
  rw [energy_completeGraph, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

end MaxDegreeAndCompleteEnergy

/-! ### 4. Gutman's Energetic Graph Classes (`Gutman 1999, 2011`) -/

section EnergeticClasses

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Following Gutman (1999), a finite simple graph `G` on `n = Fintype.card V ≥ 1` vertices is
**hyperenergetic** if `2 * (n - 1) < G.energy`. -/
def IsHyperenergetic (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  1 ≤ Fintype.card V ∧ 2 * ((Fintype.card V : ℝ) - 1) < G.energy

theorem isHyperenergetic_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsHyperenergetic ↔ 1 ≤ Fintype.card V ∧ 2 * ((Fintype.card V : ℝ) - 1) < G.energy := Iff.rfl

@[simp, grind =] theorem isHyperenergetic_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsHyperenergetic ↔ 1 ≤ Fintype.card V ∧ 2 * ((Fintype.card V : ℝ) - 1) < G.energy := Iff.rfl

/-- A finite simple graph `G` on `n = Fintype.card V ≥ 1` vertices is **non-hyperenergetic** if
`G.energy < 2 * (n - 1)`. -/
def IsNonHyperenergetic (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  1 ≤ Fintype.card V ∧ G.energy < 2 * ((Fintype.card V : ℝ) - 1)

theorem isNonHyperenergetic_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsNonHyperenergetic ↔ 1 ≤ Fintype.card V ∧ G.energy < 2 * ((Fintype.card V : ℝ) - 1) :=
  Iff.rfl

@[simp, grind =] theorem isNonHyperenergetic_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsNonHyperenergetic ↔ 1 ≤ Fintype.card V ∧ G.energy < 2 * ((Fintype.card V : ℝ) - 1) :=
  Iff.rfl

/-- A finite simple graph `G` on `n = Fintype.card V ≥ 1` vertices is **borderenergetic** (Gong et
al. 2015) if `G.energy = 2 * (n - 1)`. -/
def IsBorderenergetic (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  1 ≤ Fintype.card V ∧ G.energy = 2 * ((Fintype.card V : ℝ) - 1)

theorem isBorderenergetic_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsBorderenergetic ↔ 1 ≤ Fintype.card V ∧ G.energy = 2 * ((Fintype.card V : ℝ) - 1) := Iff.rfl

@[simp, grind =] theorem isBorderenergetic_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsBorderenergetic ↔ 1 ≤ Fintype.card V ∧ G.energy = 2 * ((Fintype.card V : ℝ) - 1) := Iff.rfl

/-- Following Gutman and Radenković (2007) / Gutman (2011), a finite simple graph `G` is
**hypoenergetic** if `G.energy < Fintype.card V`. -/
def IsHypoenergetic (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.energy < (Fintype.card V : ℝ)

theorem isHypoenergetic_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsHypoenergetic ↔ G.energy < (Fintype.card V : ℝ) := Iff.rfl

@[simp, grind =] theorem isHypoenergetic_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsHypoenergetic ↔ G.energy < (Fintype.card V : ℝ) := Iff.rfl

/-- On a nonempty finite vertex type, `G.IsHyperenergetic ↔ 2 * (|V| - 1) < G.energy`. -/
theorem isHyperenergetic_iff_of_nonempty [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsHyperenergetic ↔ 2 * ((Fintype.card V : ℝ) - 1) < G.energy := and_iff_right Fintype.card_pos

/-- On a nonempty finite vertex type, `G.IsNonHyperenergetic ↔ G.energy < 2 * (|V| - 1)`. -/
theorem isNonHyperenergetic_iff_of_nonempty [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsNonHyperenergetic ↔ G.energy < 2 * ((Fintype.card V : ℝ) - 1) :=
  and_iff_right Fintype.card_pos

/-- On a nonempty finite vertex type, `G.IsBorderenergetic ↔ G.energy = 2 * (|V| - 1)`. -/
theorem isBorderenergetic_iff_of_nonempty [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsBorderenergetic ↔ G.energy = 2 * ((Fintype.card V : ℝ) - 1) :=
  and_iff_right Fintype.card_pos

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsHyperenergetic`. -/
theorem Iso.isHyperenergetic_iff {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : G.IsHyperenergetic ↔ H.IsHyperenergetic := by
  rw [SimpleGraph.isHyperenergetic_iff, SimpleGraph.isHyperenergetic_iff,
    Fintype.card_congr e.toEquiv, e.energy_eq]

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsNonHyperenergetic`. -/
theorem Iso.isNonHyperenergetic_iff {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : G.IsNonHyperenergetic ↔ H.IsNonHyperenergetic := by
  rw [SimpleGraph.isNonHyperenergetic_iff, SimpleGraph.isNonHyperenergetic_iff,
    Fintype.card_congr e.toEquiv, e.energy_eq]

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsBorderenergetic`. -/
theorem Iso.isBorderenergetic_iff {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : G.IsBorderenergetic ↔ H.IsBorderenergetic := by
  rw [SimpleGraph.isBorderenergetic_iff, SimpleGraph.isBorderenergetic_iff,
    Fintype.card_congr e.toEquiv, e.energy_eq]

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsHypoenergetic`. -/
theorem Iso.isHypoenergetic_iff {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : G.IsHypoenergetic ↔ H.IsHypoenergetic := by
  rw [SimpleGraph.isHypoenergetic_iff, SimpleGraph.isHypoenergetic_iff,
    Fintype.card_congr e.toEquiv, e.energy_eq]

/-- A hyperenergetic graph is not non-hyperenergetic. -/
theorem IsHyperenergetic.not_isNonHyperenergetic {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.IsHyperenergetic) : ¬ G.IsNonHyperenergetic := fun hn ↦ (lt_asymm h.2 hn.2).elim

/-- A hyperenergetic graph is not borderenergetic. -/
theorem IsHyperenergetic.not_isBorderenergetic {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.IsHyperenergetic) : ¬ G.IsBorderenergetic := fun hb ↦ h.2.ne' hb.2

/-- A non-hyperenergetic graph is not hyperenergetic. -/
theorem IsNonHyperenergetic.not_isHyperenergetic {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.IsNonHyperenergetic) : ¬ G.IsHyperenergetic := fun hh ↦ hh.not_isNonHyperenergetic h

/-- A non-hyperenergetic graph is not borderenergetic. -/
theorem IsNonHyperenergetic.not_isBorderenergetic {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.IsNonHyperenergetic) : ¬ G.IsBorderenergetic := fun hb ↦ h.2.ne hb.2

/-- A borderenergetic graph is not hyperenergetic. -/
theorem IsBorderenergetic.not_isHyperenergetic {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.IsBorderenergetic) : ¬ G.IsHyperenergetic := fun hh ↦ hh.not_isBorderenergetic h

/-- A borderenergetic graph is not non-hyperenergetic. -/
theorem IsBorderenergetic.not_isNonHyperenergetic {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.IsBorderenergetic) : ¬ G.IsNonHyperenergetic := fun hn ↦ hn.not_isBorderenergetic h

/-- **Energetic trichotomy**: every finite simple graph on a nonempty vertex type is
non-hyperenergetic, borderenergetic, or hyperenergetic. -/
theorem energetic_trichotomy_of_nonempty [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsNonHyperenergetic ∨ G.IsBorderenergetic ∨ G.IsHyperenergetic := by
  rcases lt_trichotomy G.energy (2 * ((Fintype.card V : ℝ) - 1)) with hlt | heq | hgt
  · exact Or.inl ⟨Fintype.card_pos, hlt⟩
  · exact Or.inr (Or.inl ⟨Fintype.card_pos, heq⟩)
  · exact Or.inr (Or.inr ⟨Fintype.card_pos, hgt⟩)

/-- The complete graph `⊤ : SimpleGraph V` on any nonempty finite vertex type is
borderenergetic. -/
theorem isBorderenergetic_top [Nonempty V] : (⊤ : SimpleGraph V).IsBorderenergetic :=
  ⟨Fintype.card_pos, energy_top_of_nonempty⟩

/-- The edgeless graph `⊥ : SimpleGraph V` on any nonempty finite vertex type is hypoenergetic. -/
theorem isHypoenergetic_bot [Nonempty V] : (⊥ : SimpleGraph V).IsHypoenergetic := by
  rw [isHypoenergetic_iff, energy_bot]; exact Nat.cast_pos.mpr Fintype.card_pos

/-- On at least `2` vertices, the edgeless graph `⊥ : SimpleGraph V` is non-hyperenergetic. -/
theorem isNonHyperenergetic_bot (h : 2 ≤ Fintype.card V) :
    (⊥ : SimpleGraph V).IsNonHyperenergetic := by
  refine ⟨by omega, ?_⟩
  rw [energy_bot]
  have hcast : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h
  linarith

/-- Every hypoenergetic graph has at least `1` vertex. -/
theorem IsHypoenergetic.one_le_card {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.IsHypoenergetic) : 1 ≤ Fintype.card V :=
  Nat.succ_le_of_lt (Nat.cast_pos.mp (G.energy_nonneg.trans_lt h))

/-- Every hypoenergetic graph has a nonempty vertex type. -/
theorem IsHypoenergetic.nonempty {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.IsHypoenergetic) : Nonempty V := Fintype.card_pos_iff.mp h.one_le_card

/-- On at least `2` vertices, every hypoenergetic graph is non-hyperenergetic. -/
theorem IsHypoenergetic.isNonHyperenergetic {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.IsHypoenergetic) (hcard : 2 ≤ Fintype.card V) : G.IsNonHyperenergetic := by
  refine ⟨by omega, ?_⟩
  have hcast : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
  have hlt : G.energy < (Fintype.card V : ℝ) := h
  linarith

/-- Sharpness of `2 ≤ Fintype.card V` in `IsHypoenergetic.isNonHyperenergetic`: on `Fin 1`, `⊥` is
hypoenergetic. -/
theorem isHypoenergetic_bot_fin_one : (⊥ : SimpleGraph (Fin 1)).IsHypoenergetic :=
  isHypoenergetic_bot

/-- Sharpness of `2 ≤ Fintype.card V` in `IsHypoenergetic.isNonHyperenergetic`: on `Fin 1`, `⊥` is
not non-hyperenergetic (`E = 0 = 2 * (1 - 1)`). -/
theorem not_isNonHyperenergetic_bot_fin_one : ¬ (⊥ : SimpleGraph (Fin 1)).IsNonHyperenergetic := by
  simp [energy_bot]

end EnergeticClasses

/-! ### 5. Rook-Graph Spectra and Non-Degenerate Separation Witnesses -/

section RookSpectraAndWitnesses

private lemma roots_X_add_C_pow_real (c : ℝ) (k : ℕ) :
    ((Polynomial.X + Polynomial.C c) ^ k).roots = Multiset.replicate k (-c) := by
  rw [show Polynomial.X + Polynomial.C c = Polynomial.X - Polynomial.C (-c) by
    rw [map_neg, sub_neg_eq_add], Polynomial.roots_pow, Polynomial.roots_X_sub_C,
    Multiset.nsmul_singleton]

private lemma multiset_singleton_product_singleton {α β : Type*} (a : α) (b : β) :
    ({a} : Multiset α) ×ˢ ({b} : Multiset β) = {(a, b)} := by
  change (a ::ₘ 0) ×ˢ (b ::ₘ 0) = _; simp

private lemma multiset_singleton_product_replicate {α β : Type*} (a : α) (l : ℕ) (b : β) :
    ({a} : Multiset α) ×ˢ Multiset.replicate l b = Multiset.replicate l (a, b) := by
  rw [← Multiset.cons_zero, Multiset.cons_product, Multiset.zero_product, add_zero,
    Multiset.map_replicate]

private lemma multiset_replicate_product_singleton {α β : Type*} (k : ℕ) (a : α) (b : β) :
    Multiset.replicate k a ×ˢ ({b} : Multiset β) = Multiset.replicate k (a, b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Multiset.replicate_succ, ← Multiset.singleton_add, Multiset.add_product, ih,
      multiset_singleton_product_singleton, Multiset.replicate_succ, Multiset.singleton_add]

private lemma multiset_replicate_product {α β : Type*} (k l : ℕ) (a : α) (b : β) :
    Multiset.replicate k a ×ˢ Multiset.replicate l b = Multiset.replicate (k * l) (a, b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Multiset.replicate_succ, ← Multiset.singleton_add, Multiset.add_product, ih,
      multiset_singleton_product_replicate, Nat.succ_mul, add_comm (k * l), Multiset.replicate_add]

private lemma splits_charpoly_adjMatrix_real {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : (G.adjMatrix ℝ).charpoly.Splits := by
  rw [G.charpoly_adjMatrix_real_eq_prod]
  exact Polynomial.Splits.prod fun i _ ↦ Polynomial.Splits.X_sub_C (G.adjEigenvalues i)

private lemma roots_charpoly_adjMatrix_top_fin {m : ℕ} (hm : 1 ≤ m) :
    ((⊤ : SimpleGraph (Fin m)).adjMatrix ℝ).charpoly.roots =
      {(m : ℝ) - 1} + Multiset.replicate (m - 1) (-1 : ℝ) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [charpoly_adjMatrix_top_real, Fintype.card_fin]
  have h1 : Polynomial.X - Polynomial.C ((m : ℝ) - 1) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have h2 : (Polynomial.X + (1 : ℝ[X])) ^ (m - 1) ≠ 0 := by
    simpa only [map_one] using ((Polynomial.monic_X_add_C (1 : ℝ)).pow (m - 1)).ne_zero
  rw [Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_X_sub_C]
  simpa only [map_one] using congrArg ({(m : ℝ) - 1} + ·) (roots_X_add_C_pow_real 1 (m - 1))

/-- For `1 ≤ m` and `1 ≤ n`, the real adjacency characteristic polynomial of the rook graph
`(⊤ : SimpleGraph (Fin m)) □ (⊤ : SimpleGraph (Fin n))` factors as
`(X - C (m + n - 2)) * (X - C (n - 2)) ^ (m - 1) * (X - C (m - 2)) ^ (n - 1) *
(X + 2) ^ ((m - 1) * (n - 1))`. -/
theorem charpoly_adjMatrix_boxProd_top_fin_prod {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (((⊤ : SimpleGraph (Fin m)) □ (⊤ : SimpleGraph (Fin n))).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C ((m : ℝ) + (n : ℝ) - 2)) *
        (Polynomial.X - Polynomial.C ((n : ℝ) - 2)) ^ (m - 1) *
        (Polynomial.X - Polynomial.C ((m : ℝ) - 2)) ^ (n - 1) *
        (Polynomial.X + 2) ^ ((m - 1) * (n - 1)) := by
  rw [adjMatrix_boxProd, ← Matrix.kroneckerSum_def, Matrix.charpoly_kroneckerSum_of_splits
    (splits_charpoly_adjMatrix_real _) (splits_charpoly_adjMatrix_real _),
    roots_charpoly_adjMatrix_top_fin hm, roots_charpoly_adjMatrix_top_fin hn]
  rw [Multiset.add_product, Multiset.product_add, Multiset.product_add,
    multiset_singleton_product_singleton, multiset_singleton_product_replicate,
    multiset_replicate_product_singleton, multiset_replicate_product]
  simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_singleton, Multiset.prod_singleton,
    Multiset.map_replicate, Multiset.prod_replicate]
  have h1 : Polynomial.C ((m : ℝ) - 1 + ((n : ℝ) - 1)) =
      Polynomial.C ((m : ℝ) + (n : ℝ) - 2) := by congr 1; ring
  have h2 : Polynomial.C ((m : ℝ) - 1 + -1) = Polynomial.C ((m : ℝ) - 2) := by congr 1; ring
  have h3 : Polynomial.C (-1 + ((n : ℝ) - 1)) = Polynomial.C ((n : ℝ) - 2) := by congr 1; ring
  have h4 : Polynomial.X - Polynomial.C ((-1 : ℝ) + -1) = Polynomial.X + 2 := by
    rw [show (-1 : ℝ) + -1 = -2 by norm_num, map_neg, map_ofNat, sub_neg_eq_add]
  rw [h1, h2, h3, h4]; ring

/-- For `1 ≤ m`, the real adjacency characteristic polynomial of the square rook graph
`(⊤ : SimpleGraph (Fin m)) □ (⊤ : SimpleGraph (Fin m))` is
`(X - C (2 * m - 2)) * (X - C (m - 2)) ^ (2 * (m - 1)) * (X + 2) ^ ((m - 1) ^ 2)`. -/
theorem charpoly_adjMatrix_boxProd_top_fin {m : ℕ} (hm : 1 ≤ m) :
    (((⊤ : SimpleGraph (Fin m)) □ (⊤ : SimpleGraph (Fin m))).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C (2 * (m : ℝ) - 2)) *
        (Polynomial.X - Polynomial.C ((m : ℝ) - 2)) ^ (2 * (m - 1)) *
        (Polynomial.X + 2) ^ ((m - 1) ^ 2) := by
  rw [charpoly_adjMatrix_boxProd_top_fin_prod hm hm,
    show (m : ℝ) + (m : ℝ) - 2 = 2 * (m : ℝ) - 2 by ring,
    show (m - 1) * (m - 1) = (m - 1) ^ 2 from (sq (m - 1)).symm, Nat.two_mul (m - 1), pow_add]
  ring

/-- Whenever `2 ≤ m`, `(⊤ : SimpleGraph (Fin m)) □ (⊤ : SimpleGraph (Fin m)) ≠ ⊤`. -/
theorem boxProd_top_fin_ne_top {m : ℕ} (hm : 2 ≤ m) :
    (⊤ : SimpleGraph (Fin m)) □ (⊤ : SimpleGraph (Fin m)) ≠ ⊤ := by
  intro heq
  let u : Fin m × Fin m := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let v : Fin m × Fin m := (⟨1, by omega⟩, ⟨1, by omega⟩)
  have huv : (⊤ : SimpleGraph (Fin m × Fin m)).Adj u v := by simp [u, v, Fin.ext_iff]
  rw [← heq, boxProd_adj] at huv
  simp [u, v, Fin.ext_iff] at huv

/-- For `2 ≤ m`, `(⊤ : SimpleGraph (Fin m)) □ (⊤ : SimpleGraph (Fin m))` has exact graph energy
`4 * ((m : ℝ) - 1) ^ 2`. -/
theorem energy_boxProd_top_fin {m : ℕ} (hm : 2 ≤ m) :
    ((⊤ : SimpleGraph (Fin m)) □ (⊤ : SimpleGraph (Fin m))).energy =
      4 * ((m : ℝ) - 1) ^ 2 := by
  let p₁ : ℝ[X] := Polynomial.X - Polynomial.C (2 * (m : ℝ) - 2)
  let p₂ : ℝ[X] := (Polynomial.X - Polynomial.C ((m : ℝ) - 2)) ^ (2 * (m - 1))
  let p₃ : ℝ[X] := (Polynomial.X + Polynomial.C (2 : ℝ)) ^ ((m - 1) ^ 2)
  have hp₁ : p₁ ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have hp₂ : p₂ ≠ 0 := ((Polynomial.monic_X_sub_C _).pow _).ne_zero
  have hp₃ : p₃ ≠ 0 := ((Polynomial.monic_X_add_C _).pow _).ne_zero
  have hcp :
      (((⊤ : SimpleGraph (Fin m)) □ (⊤ : SimpleGraph (Fin m))).adjMatrix ℝ).charpoly =
        p₁ * p₂ * p₃ := by
    simpa only [p₁, p₂, p₃, map_ofNat] using charpoly_adjMatrix_boxProd_top_fin (by omega : 1 ≤ m)
  rw [((⊤ : SimpleGraph (Fin m)) □ (⊤ : SimpleGraph (Fin m))).energy_eq_charpolyEnergy,
    Matrix.charpolyEnergy_eq_add_of_charpoly_eq_mul (mul_ne_zero hp₁ hp₂) hp₃ hcp,
    Matrix.sum_abs_roots_mul hp₁ hp₂]
  simp only [p₁, p₂, p₃, Polynomial.roots_X_sub_C, Multiset.map_singleton,
    Multiset.sum_singleton, Matrix.sum_map_abs_roots_X_sub_C_pow,
    Matrix.sum_map_abs_roots_X_add_C_pow]
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hcast1 : ((2 * (m - 1) : ℕ) : ℝ) = 2 * ((m : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hcast2 : (((m - 1) ^ 2 : ℕ) : ℝ) = ((m : ℝ) - 1) ^ 2 := by
    rw [Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  rw [abs_of_nonneg (by linarith : 0 ≤ 2 * (m : ℝ) - 2),
    abs_of_nonneg (by linarith : 0 ≤ (m : ℝ) - 2), show |(2 : ℝ)| = 2 by norm_num, hcast1, hcast2]
  ring

/-- For every `4 ≤ m`, `(⊤ : SimpleGraph (Fin m)) □ (⊤ : SimpleGraph (Fin m))` is
hyperenergetic. -/
theorem isHyperenergetic_boxProd_top_fin {m : ℕ} (hm : 4 ≤ m) :
    ((⊤ : SimpleGraph (Fin m)) □ (⊤ : SimpleGraph (Fin m))).IsHyperenergetic := by
  have : Nonempty (Fin m × Fin m) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  rw [isHyperenergetic_iff_of_nonempty, energy_boxProd_top_fin (by omega), Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul]
  have hm_real : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  nlinarith

/-- On `Fin 3`, the complete graph `⊤` (`K₃`) is nonsingular (`det A(K₃) = 2 ≠ 0`). -/
theorem isNonsingular_top_fin_three : (⊤ : SimpleGraph (Fin 3)).IsNonsingular := by
  rw [isNonsingular_iff_det_adjMatrix_int_ne_zero, ← eval_zero_signedAdjCharpoly]
  change ((completeGraph (Fin 3)).signedAdjCharpoly ℤ).eval 0 ≠ 0
  rw [signedAdjCharpoly_completeGraph_fin_three]; norm_num

/-- Every odd-order path graph `pathGraph n` (`Odd n`) is singular. -/
theorem isSingular_pathGraph_of_odd {n : ℕ} (hn : Odd n) : (pathGraph n).IsSingular := by
  rw [isSingular_iff, ← eval_zero_signedAdjCharpoly]
  exact (isOdd_signedAdjCharpoly_pathGraph ℝ hn).eval_zero

/-- On `Fin 3`, `pathGraph 3` (`P₃`) is singular (`det A(P₃) = 0`). -/
theorem isSingular_pathGraph_three : (pathGraph 3).IsSingular :=
  isSingular_pathGraph_of_odd (by decide)

/-- Every finite path graph `pathGraph n` has simple adjacency spectrum. -/
theorem hasSimpleSpectrum_pathGraph (n : ℕ) : (pathGraph n).HasSimpleSpectrum := by
  rw [hasSimpleSpectrum_iff_strictAnti_adjEigenvalues]
  intro i j hij
  have hi : i = Fin.cast (Fintype.card_fin n).symm (Fin.cast (Fintype.card_fin n) i) := rfl
  have hj : j = Fin.cast (Fintype.card_fin n).symm (Fin.cast (Fintype.card_fin n) j) := rfl
  rw [hi, hj, adjEigenvalues_pathGraph_eq_pathAdjEigenvalue,
    adjEigenvalues_pathGraph_eq_pathAdjEigenvalue]
  exact pathAdjEigenvalue_strictAnti n hij

/-- On `Fin 3`, `pathGraph 3` (`P₃`) has simple adjacency spectrum. -/
theorem hasSimpleSpectrum_pathGraph_three : (pathGraph 3).HasSimpleSpectrum :=
  hasSimpleSpectrum_pathGraph 3

/-- Every complete graph `⊤ : SimpleGraph W` on at least `3` vertices fails to have simple
adjacency spectrum (`rootMultiplicity (-1) ≥ 2`). -/
theorem not_hasSimpleSpectrum_top_of_three_le_card {W : Type*} [Fintype W] [DecidableEq W]
    (hW : 3 ≤ Fintype.card W) : ¬ (⊤ : SimpleGraph W).HasSimpleSpectrum := by
  have hclosed : ∀ u ∈ (Finset.univ : Finset W), ∀ v ∈ (Finset.univ : Finset W),
      insert u ((⊤ : SimpleGraph W).neighborSet u) =
        insert v ((⊤ : SimpleGraph W).neighborSet v) := by
    have huniv : ∀ x : W, insert x ((⊤ : SimpleGraph W).neighborSet x) = Set.univ := fun x ↦ by
      ext y; by_cases hyx : y = x <;> simp [hyx]
    intro u _ v _; rw [huniv u, huniv v]
  have hmult :=
    (⊤ : SimpleGraph W).le_rootMultiplicity_neg_one_charpoly_adjMatrix_of_closedNeighbor_eq hclosed
  rw [Finset.card_univ] at hmult
  exact not_hasSimpleSpectrum_of_two_le_rootMultiplicity
    ((by omega : 2 ≤ Fintype.card W - 1).trans hmult)

/-- On `Fin 3`, `⊤` (`K₃`) does not have simple adjacency spectrum. -/
theorem not_hasSimpleSpectrum_top_fin_three : ¬ (⊤ : SimpleGraph (Fin 3)).HasSimpleSpectrum :=
  not_hasSimpleSpectrum_top_of_three_le_card (by decide)

/-- On `Fin 3`, `pathGraph 3` (`P₃`) has exact graph energy `2 * √2`. -/
theorem energy_pathGraph_three : (pathGraph 3).energy = 2 * Real.sqrt 2 := by
  have hcp :
      ((pathGraph 3).adjMatrix ℝ).charpoly =
        Polynomial.X * (Polynomial.X - Polynomial.C (Real.sqrt 2)) *
          (Polynomial.X + Polynomial.C (Real.sqrt 2)) := by
    rw [charpoly_adjMatrix_eq_neg_one_pow_mul_signedAdjCharpoly, Fintype.card_fin,
      ← (pathGraph 3).signedAdjCharpoly_map (Int.castRingHom ℝ), signedAdjCharpoly_pathGraph_three]
    simp only [Polynomial.map_add, Polynomial.map_neg, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_ofNat, Polynomial.map_X]
    have hneg : (-1 : ℝ[X]) ^ 3 = -1 := by ring
    have hsq : Polynomial.C (Real.sqrt 2) * Polynomial.C (Real.sqrt 2) = (2 : ℝ[X]) := by
      rw [← map_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), map_ofNat]
    rw [hneg]
    linear_combination Polynomial.X * hsq
  let p₁ : ℝ[X] := Polynomial.X
  let p₂ : ℝ[X] := Polynomial.X - Polynomial.C (Real.sqrt 2)
  let p₃ : ℝ[X] := Polynomial.X + Polynomial.C (Real.sqrt 2)
  have hp₁ : p₁ ≠ 0 := Polynomial.X_ne_zero
  have hp₂ : p₂ ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have hp₃ : p₃ ≠ 0 := Polynomial.X_add_C_ne_zero _
  rw [(pathGraph 3).energy_eq_charpolyEnergy,
    Matrix.charpolyEnergy_eq_add_of_charpoly_eq_mul (mul_ne_zero hp₁ hp₂) hp₃ hcp,
    Matrix.sum_abs_roots_mul hp₁ hp₂]
  have hp₃_eq : p₃ = Polynomial.X - Polynomial.C (-Real.sqrt 2) := by simp [p₃, sub_neg_eq_add]
  simp only [p₁, p₂, hp₃_eq, Polynomial.roots_X, Polynomial.roots_X_sub_C,
    Multiset.map_singleton, Multiset.sum_singleton, abs_neg,
    abs_of_nonneg (Real.sqrt_nonneg 2)]
  ring

/-- On `Fin 3`, `pathGraph 3` (`P₃`) is hypoenergetic (`2 * √2 < 3`). -/
theorem isHypoenergetic_pathGraph_three : (pathGraph 3).IsHypoenergetic := by
  rw [isHypoenergetic_iff, energy_pathGraph_three, Fintype.card_fin, Nat.cast_ofNat]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

/-- On `Fin 3`, `⊤` (`K₃`) has energy `4 ≥ 3` and is not hypoenergetic. -/
theorem not_isHypoenergetic_top_fin_three : ¬ (⊤ : SimpleGraph (Fin 3)).IsHypoenergetic := by
  rw [isHypoenergetic_iff, energy_top_of_nonempty, Fintype.card_fin]; norm_num

/-- On `Fin 3`, `pathGraph 3` (`P₃`) is non-hyperenergetic. -/
theorem isNonHyperenergetic_pathGraph_three : (pathGraph 3).IsNonHyperenergetic :=
  isHypoenergetic_pathGraph_three.isNonHyperenergetic (by decide)

/-- The `9`-vertex rook graph `(⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))` (`K₃ □ K₃`)
is non-complete (`≠ ⊤`). -/
theorem boxProd_top_fin_three_ne_top :
    (⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3)) ≠ ⊤ :=
  boxProd_top_fin_ne_top (by decide)

/-- `(⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))` (`K₃ □ K₃`) has energy `16`. -/
theorem energy_boxProd_top_fin_three :
    ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))).energy = 16 := by
  rw [energy_boxProd_top_fin (by decide)]; norm_num

/-- Non-complete borderenergetic witness: `(⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))`
(`K₃ □ K₃`, `9` vertices, `≠ ⊤`) is borderenergetic (`16 = 2 * (9 - 1)`). -/
theorem isBorderenergetic_boxProd_top_fin_three :
    ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))).IsBorderenergetic := by
  rw [isBorderenergetic_iff_of_nonempty, energy_boxProd_top_fin_three, Fintype.card_prod,
    Fintype.card_fin]; norm_num

/-- `(⊤ : SimpleGraph (Fin 4)) □ (⊤ : SimpleGraph (Fin 4))` (`K₄ □ K₄`) has energy `36`. -/
theorem energy_boxProd_top_fin_four :
    ((⊤ : SimpleGraph (Fin 4)) □ (⊤ : SimpleGraph (Fin 4))).energy = 36 := by
  rw [energy_boxProd_top_fin (by decide)]; norm_num

/-- Hyperenergetic witness: `(⊤ : SimpleGraph (Fin 4)) □ (⊤ : SimpleGraph (Fin 4))` (`K₄ □ K₄`,
`16` vertices) is hyperenergetic (`36 > 30 = 2 * (16 - 1)`). -/
theorem isHyperenergetic_boxProd_top_fin_four :
    ((⊤ : SimpleGraph (Fin 4)) □ (⊤ : SimpleGraph (Fin 4))).IsHyperenergetic :=
  isHyperenergetic_boxProd_top_fin (by decide)

end RookSpectraAndWitnesses

end SimpleGraph

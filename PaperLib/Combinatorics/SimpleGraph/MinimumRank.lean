module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.UniformSpace.Real

import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Counting
import TauCeti.Combinatorics.SimpleGraph.PathGraph.LapSpectrum

/-!
# Minimum Rank of Simple Graphs

This module develops the theory of the minimum rank of a finite simple graph over an arbitrary
field `K` and over `ℝ`, built directly on Mathlib's `SimpleGraph`, `Matrix.IsSymm`, and
`Matrix.rank`.

## Main declarations

- **Symmetric matrix pattern class**:
  - `SimpleGraph.symmPattern`: symmetric matrices `A : Matrix V V K` satisfying
    `A i j ≠ 0 ↔ G.Adj i j` for all `i ≠ j`.
  - `SimpleGraph.symmPattern_def`, `SimpleGraph.mem_symmPattern_iff`,
    `SimpleGraph.adjMatrix_mem_symmPattern`, `SimpleGraph.nonempty_symmPattern`,
    `SimpleGraph.neg_mem_symmPattern`, `SimpleGraph.smul_mem_symmPattern`,
    `SimpleGraph.add_diagonal_mem_symmPattern`, `SimpleGraph.reindex_mem_symmPattern_iff`,
    `SimpleGraph.symmPattern_iso_congr`, `SimpleGraph.reindex_mem_symmPattern_equiv_iff`,
    `SimpleGraph.mem_symmPattern_top_iff`, `SimpleGraph.mem_symmPattern_bot_iff`,
    `SimpleGraph.lapMatrix_mem_symmPattern`.
- **Minimum rank**:
  - `SimpleGraph.minRank`: the minimum of `A.rank` over all `A ∈ G.symmPattern K`.
  - `SimpleGraph.minRank_def`, `SimpleGraph.minRank_le`, `SimpleGraph.le_minRank_iff`,
    `SimpleGraph.exists_mem_symmPattern_rank_eq`, `SimpleGraph.minRank_le_card`,
    `SimpleGraph.minRank_isEmpty`, `SimpleGraph.minRank_iso_eq`, `SimpleGraph.minRank_equiv_eq`.
- **Core structural theorems**:
  - `SimpleGraph.minRank_bot`: `(⊥ : SimpleGraph V).minRank K = 0`.
  - `SimpleGraph.minRank_top`: `(⊤ : SimpleGraph V).minRank K = 1` when `2 ≤ Fintype.card V`.
  - `SimpleGraph.minRank_le_card_sub_one_of_pos`: `G.minRank K ≤ Fintype.card V - 1` over any
    field `K` when `1 ≤ Fintype.card V` (via `G.lapMatrix K`).
  - `SimpleGraph.exists_sub_smul_one_rank_le_card_sub_one`: shifting any `A ∈ G.symmPattern ℝ`
    by a real eigenvalue produces `A - μ • 1 ∈ G.symmPattern ℝ` of rank `≤ Fintype.card V - 1`.
  - `SimpleGraph.minRank_le_card_sub_one`: `G.minRank ℝ ≤ Fintype.card V - 1` when
    `1 ≤ Fintype.card V`.
  - `SimpleGraph.minRank_pathGraph`: `(SimpleGraph.pathGraph n).minRank K = n - 1` over any
    field `K`.
  - `SimpleGraph.IsTree.minRank_eq_card_sub_one_of_degree_le_two`: a finite tree of maximum
    degree at most `2` has minimum rank `Fintype.card V - 1`.
  - `SimpleGraph.exists_seq_mem_symmPattern_tendsto`: real supergraph approximation by sequences
    in `G₁.symmPattern ℝ` converging entrywise to a given `C ∈ G.symmPattern ℝ`.
- **Concrete witnesses on `Fin 2` and `Fin 3`**: `SimpleGraph.symmPattern_fin2_top_witness`,
  `SimpleGraph.zero_notMem_symmPattern_fin2_top`, `SimpleGraph.minRank_pathGraph_three`,
  `SimpleGraph.minRank_top_three`, `SimpleGraph.minRank_bot_lt_minRank_top_three`, and sharpness
  witnesses.

## References

* Gábor Bacsó, Boštjan Brešar, Kirsti Kuenzel, Douglas F. Rall, *Graphs with equal Grundy
  domination and independence number*, arXiv:2212.01335 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Matrix
open scoped Topology

namespace SimpleGraph

/-! ### 1. Symmetric Matrix Pattern Class -/

section SymmPattern

variable {V : Type*} (G : SimpleGraph V) (K : Type*)

/-- The set of symmetric `V × V` matrices over `K` whose off-diagonal nonzero entries match the
adjacency relation of `G`: `Aᵀ = A` and `A i j ≠ 0 ↔ G.Adj i j` for all `i ≠ j`. -/
def symmPattern [Zero K] : Set (Matrix V V K) :=
  { A : Matrix V V K | A.IsSymm ∧ ∀ i j, i ≠ j → (A i j ≠ 0 ↔ G.Adj i j) }

/-- Definitional expansion of `SimpleGraph.symmPattern`. -/
theorem symmPattern_def [Zero K] :
    G.symmPattern K =
      { A : Matrix V V K | A.IsSymm ∧ ∀ i j, i ≠ j → (A i j ≠ 0 ↔ G.Adj i j) } :=
  rfl

@[simp, grind =]
theorem mem_symmPattern_iff [Zero K] {A : Matrix V V K} :
    A ∈ G.symmPattern K ↔ A.IsSymm ∧ ∀ i j, i ≠ j → (A i j ≠ 0 ↔ G.Adj i j) :=
  Iff.rfl

/-- The adjacency matrix `G.adjMatrix K` belongs to `G.symmPattern K` over any nontrivial
`MulZeroOneClass K`. -/
theorem adjMatrix_mem_symmPattern [DecidableRel G.Adj] [MulZeroOneClass K] [Nontrivial K] :
    G.adjMatrix K ∈ G.symmPattern K := by
  refine ⟨G.isSymm_adjMatrix, fun i j _ ↦ ?_⟩
  simp

/-- The pattern class `G.symmPattern K` is always nonempty over any nontrivial
`MulZeroOneClass K`. -/
theorem nonempty_symmPattern [MulZeroOneClass K] [Nontrivial K] : (G.symmPattern K).Nonempty := by
  classical
  exact ⟨G.adjMatrix K, G.adjMatrix_mem_symmPattern K⟩

theorem neg_mem_symmPattern_iff [AddGroup K] {A : Matrix V V K} :
    -A ∈ G.symmPattern K ↔ A ∈ G.symmPattern K := by
  simp only [mem_symmPattern_iff, Matrix.isSymm_neg_iff, Matrix.neg_apply, ne_eq, neg_eq_zero]

/-- Negation preserves `G.symmPattern K` over any additive group `K`. -/
theorem neg_mem_symmPattern [AddGroup K] {A : Matrix V V K} (hA : A ∈ G.symmPattern K) :
    -A ∈ G.symmPattern K :=
  (neg_mem_symmPattern_iff G K).mpr hA

/-- Scaling by a nonzero scalar preserves `G.symmPattern K` when `K` has no zero divisors. -/
theorem smul_mem_symmPattern [MulZeroClass K] [NoZeroDivisors K] {c : K} (hc : c ≠ 0)
    {A : Matrix V V K} (hA : A ∈ G.symmPattern K) :
    c • A ∈ G.symmPattern K := by
  refine ⟨hA.1.smul c, fun i j hij ↦ ?_⟩
  simpa [Matrix.smul_apply, smul_eq_mul, mul_ne_zero_iff, hc] using hA.2 i j hij

theorem smul_mem_symmPattern_iff [Field K] {c : K} (hc : c ≠ 0) {A : Matrix V V K} :
    c • A ∈ G.symmPattern K ↔ A ∈ G.symmPattern K :=
  ⟨fun h ↦ by simpa [hc] using smul_mem_symmPattern G K (inv_ne_zero hc) h,
    smul_mem_symmPattern G K hc⟩

theorem add_diagonal_mem_symmPattern_iff [DecidableEq V] [AddZeroClass K]
    {A : Matrix V V K} (d : V → K) :
    A + Matrix.diagonal d ∈ G.symmPattern K ↔ A ∈ G.symmPattern K := by
  constructor
  · intro h
    refine ⟨Matrix.IsSymm.ext fun i j ↦ ?_, fun i j hij ↦ ?_⟩
    · rcases eq_or_ne i j with rfl | hij
      · rfl
      · simpa [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij.symm] using
          h.1.apply i j
    · simpa [Matrix.diagonal_apply_ne _ hij] using h.2 i j hij
  · intro h
    refine ⟨h.1.add (Matrix.isSymm_diagonal d), fun i j hij ↦ ?_⟩
    simpa [Matrix.diagonal_apply_ne _ hij] using h.2 i j hij

/-- Adding an arbitrary diagonal matrix preserves `G.symmPattern K`. -/
theorem add_diagonal_mem_symmPattern [DecidableEq V] [AddZeroClass K]
    {A : Matrix V V K} (hA : A ∈ G.symmPattern K) (d : V → K) :
    A + Matrix.diagonal d ∈ G.symmPattern K :=
  (add_diagonal_mem_symmPattern_iff G K d).mpr hA

/-- Subtracting an arbitrary diagonal matrix preserves `G.symmPattern K`. -/
theorem sub_diagonal_mem_symmPattern [DecidableEq V] [AddGroup K]
    {A : Matrix V V K} (hA : A ∈ G.symmPattern K) (d : V → K) :
    A - Matrix.diagonal d ∈ G.symmPattern K := by
  have hneg : -Matrix.diagonal d = Matrix.diagonal (-d) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [sub_eq_add_neg, hneg]
  exact add_diagonal_mem_symmPattern G K hA (-d)

/-- Reindexing a matrix by a graph isomorphism `e : G ≃g H` preserves and reflects membership in
`symmPattern`. -/
theorem reindex_mem_symmPattern_iff {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (K : Type*) [Zero K] (e : G ≃g H) {A : Matrix V V K} :
    A.reindex e e ∈ H.symmPattern K ↔ A ∈ G.symmPattern K := by
  rw [mem_symmPattern_iff, mem_symmPattern_iff, Matrix.isSymm_reindex_iff]
  refine and_congr Iff.rfl ⟨fun h i j hij ↦ ?_, fun h i j hij ↦ ?_⟩
  · have h' := h (e i) (e j) (e.injective.ne hij)
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply, e.symm_apply_apply, e.map_rel_iff]
      using h'
  · have h' := h (e.symm i) (e.symm j) (e.symm.injective.ne hij)
    rw [e.symm.map_rel_iff] at h'
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    exact h'

/-- A graph isomorphism `e : G ≃g H` identifies `G.symmPattern K` with `H.symmPattern K` via
matrix reindexing. -/
theorem symmPattern_iso_congr {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (K : Type*) [Zero K] (e : G ≃g H) :
    (fun A : Matrix V V K ↦ A.reindex e e) '' G.symmPattern K = H.symmPattern K := by
  ext B
  refine ⟨?_, fun hB ↦ ⟨B.reindex e.symm e.symm, ?_, ?_⟩⟩
  · rintro ⟨A, hA, rfl⟩
    exact (reindex_mem_symmPattern_iff K e).mpr hA
  · exact (reindex_mem_symmPattern_iff K e.symm).mpr hB
  · ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    change B (e (e.symm i)) (e (e.symm j)) = B i j
    simp

/-- Reindexing a matrix by a vertex equivalence `e : V ≃ W` preserves and reflects membership
relative to `e.simpleGraph G`. -/
theorem reindex_mem_symmPattern_equiv_iff {W : Type*} {G : SimpleGraph V}
    (K : Type*) [Zero K] (e : V ≃ W) {A : Matrix V V K} :
    A.reindex e e ∈ (e.simpleGraph G).symmPattern K ↔ A ∈ G.symmPattern K := by
  let iso : G ≃g e.simpleGraph G :=
    { toEquiv := e
      map_rel_iff' := by simp }
  exact reindex_mem_symmPattern_iff K iso

/-- Membership in `(⊤ : SimpleGraph V).symmPattern K` means symmetry together with non-vanishing
of every off-diagonal entry. -/
theorem mem_symmPattern_top_iff [Zero K] {A : Matrix V V K} :
    A ∈ (⊤ : SimpleGraph V).symmPattern K ↔ A.IsSymm ∧ ∀ i j, i ≠ j → A i j ≠ 0 := by
  simp only [mem_symmPattern_iff, top_adj, and_congr_right_iff]
  intro _
  exact ⟨fun h i j hij ↦ (h i j hij).mpr hij, fun h i j hij ↦ ⟨fun _ ↦ hij, fun _ ↦ h i j hij⟩⟩

/-- Membership in `(⊥ : SimpleGraph V).symmPattern K` means that every off-diagonal entry is
zero. -/
theorem mem_symmPattern_bot_iff [Zero K] {A : Matrix V V K} :
    A ∈ (⊥ : SimpleGraph V).symmPattern K ↔ ∀ i j, i ≠ j → A i j = 0 := by
  refine ⟨fun h i j hij ↦ not_ne_iff.mp ((h.2 i j hij).not.mpr (by simp)), fun h ↦ ⟨?_, ?_⟩⟩
  · refine Matrix.IsSymm.ext fun i j ↦ ?_
    rcases eq_or_ne i j with rfl | hij
    · rfl
    · rw [h j i hij.symm, h i j hij]
  · intro i j hij
    simp [h i j hij]

/-- The zero matrix belongs to `(⊥ : SimpleGraph V).symmPattern K`. -/
theorem zero_mem_symmPattern_bot [Zero K] :
    (0 : Matrix V V K) ∈ (⊥ : SimpleGraph V).symmPattern K :=
  (mem_symmPattern_bot_iff K).mpr fun _ _ _ ↦ rfl

/-- The Laplacian matrix `G.lapMatrix K` belongs to `G.symmPattern K` over any nontrivial ring
`K`. -/
theorem lapMatrix_mem_symmPattern [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [Ring K] [Nontrivial K] :
    G.lapMatrix K ∈ G.symmPattern K := by
  rw [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, sub_eq_add_neg, add_comm]
  exact add_diagonal_mem_symmPattern G K
    (neg_mem_symmPattern G K (G.adjMatrix_mem_symmPattern K)) _

end SymmPattern

/-! ### 2. Minimum Rank of a Simple Graph -/

section MinRank

variable {V : Type*}

/-- The **minimum rank** of a finite simple graph `G` over a field `K`: the minimum rank attained
by a symmetric matrix `A : Matrix V V K` whose off-diagonal nonzero pattern matches `G`. -/
noncomputable def minRank (G : SimpleGraph V) (K : Type*) [Fintype V] [Field K] : ℕ :=
  sInf { n : ℕ | ∃ A ∈ G.symmPattern K, A.rank = n }

/-- Definitional expansion of `SimpleGraph.minRank`. -/
theorem minRank_def (G : SimpleGraph V) (K : Type*) [Fintype V] [Field K] :
    G.minRank K = sInf { n : ℕ | ∃ A ∈ G.symmPattern K, A.rank = n } :=
  rfl

/-- Every matrix `A ∈ G.symmPattern K` upper-bounds `G.minRank K` by `A.rank`. -/
theorem minRank_le {G : SimpleGraph V} {K : Type*} [Fintype V] [Field K]
    {A : Matrix V V K} (hA : A ∈ G.symmPattern K) :
    G.minRank K ≤ A.rank :=
  Nat.sInf_le ⟨A, hA, rfl⟩

/-- `k ≤ G.minRank K` holds if and only if every matrix in `G.symmPattern K` has rank at least
`k`. -/
theorem le_minRank_iff {G : SimpleGraph V} {K : Type*} [Fintype V] [Field K] {k : ℕ} :
    k ≤ G.minRank K ↔ ∀ A ∈ G.symmPattern K, k ≤ A.rank := by
  refine ⟨fun hk A hA ↦ hk.trans (minRank_le hA), fun hk ↦ ?_⟩
  obtain ⟨A₀, hA₀⟩ := G.nonempty_symmPattern K
  exact le_csInf ⟨A₀.rank, A₀, hA₀, rfl⟩ fun n ⟨A, hA, hn⟩ ↦ hn ▸ hk A hA

/-- There exists a symmetric realization `A ∈ G.symmPattern K` attaining `A.rank = G.minRank K`. -/
theorem exists_mem_symmPattern_rank_eq (G : SimpleGraph V) (K : Type*) [Fintype V] [Field K] :
    ∃ A ∈ G.symmPattern K, A.rank = G.minRank K := by
  obtain ⟨A₀, hA₀⟩ := G.nonempty_symmPattern K
  exact Nat.sInf_mem (s := { n : ℕ | ∃ A ∈ G.symmPattern K, A.rank = n }) ⟨A₀.rank, A₀, hA₀, rfl⟩

/-- The minimum rank of `G` never exceeds the number of vertices `Fintype.card V`. -/
theorem minRank_le_card (G : SimpleGraph V) (K : Type*) [Fintype V] [Field K] :
    G.minRank K ≤ Fintype.card V := by
  obtain ⟨A, hA⟩ := G.nonempty_symmPattern K
  exact (minRank_le hA).trans A.rank_le_card_width

/-- On an empty vertex type, every graph has minimum rank `0`. -/
@[simp]
theorem minRank_isEmpty [IsEmpty V] (G : SimpleGraph V) (K : Type*) [Fintype V] [Field K] :
    G.minRank K = 0 :=
  Nat.eq_zero_of_le_zero ((G.minRank_le_card K).trans_eq Fintype.card_eq_zero)

/-- Isomorphic finite simple graphs have equal minimum rank over every field `K`. -/
theorem minRank_iso_eq {W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (K : Type*) [Field K] :
    G.minRank K = H.minRank K := by
  refine le_antisymm ?_ ?_
  · rw [le_minRank_iff]
    intro B hB
    have hB' : B.reindex e.symm e.symm ∈ G.symmPattern K :=
      (reindex_mem_symmPattern_iff K e.symm).mpr hB
    have hle := minRank_le hB'
    rwa [Matrix.rank_reindex] at hle
  · rw [le_minRank_iff]
    intro A hA
    have hA' : A.reindex e e ∈ H.symmPattern K :=
      (reindex_mem_symmPattern_iff K e).mpr hA
    have hle := minRank_le hA'
    rwa [Matrix.rank_reindex] at hle

/-- Reindexing along a vertex equivalence `e : V ≃ W` preserves `minRank`. -/
theorem minRank_equiv_eq {W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V) (e : V ≃ W)
    (K : Type*) [Field K] :
    (e.simpleGraph G).minRank K = G.minRank K := by
  let iso : G ≃g e.simpleGraph G :=
    { toEquiv := e
      map_rel_iff' := by simp }
  exact (minRank_iso_eq iso K).symm

end MinRank

/-! ### 3. Core Structural Theorems -/

section Structural

private lemma rank_pos_of_ne_zero {V K : Type*} [Finite V] [Field K]
    {A : Matrix V V K} (hA : A ≠ 0) :
    0 < A.rank := by
  classical
  let : Fintype V := Fintype.ofFinite V
  rw [Nat.pos_iff_ne_zero, ← Matrix.finrank_range_mulVecLin]
  intro hfin
  rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at hfin
  apply hA
  ext i j
  have hcol : A.mulVecLin (Pi.single j 1) = 0 := by simp [hfin]
  have hij := congr_fun hcol i
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] using hij

private lemma rank_le_card_sub_one_of_mulVec_eq_zero {V K : Type*} [Fintype V] [Field K]
    {A : Matrix V V K} {v : V → K} (hv : v ≠ 0) (hAv : A *ᵥ v = 0) :
    A.rank ≤ Fintype.card V - 1 := by
  have hker_ne : Module.finrank K (LinearMap.ker A.mulVecLin) ≠ 0 := by
    intro hzero
    rw [Submodule.finrank_eq_zero] at hzero
    have hvmem : v ∈ LinearMap.ker A.mulVecLin := by
      simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hAv
    rw [hzero, Submodule.mem_bot] at hvmem
    exact hv hvmem
  have hrn := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Matrix.finrank_range_mulVecLin] at hrn
  omega

/-- The edgeless graph `⊥` on any finite vertex set has minimum rank `0` over every field `K`. -/
@[simp]
theorem minRank_bot (V : Type*) [Fintype V] (K : Type*) [Field K] :
    (⊥ : SimpleGraph V).minRank K = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  simpa [Matrix.rank_zero] using
    minRank_le (G := (⊥ : SimpleGraph V)) (zero_mem_symmPattern_bot K)

/-- The complete graph `⊤` on at least `2` vertices has minimum rank `1` over every field `K`. -/
theorem minRank_top {V : Type*} [Fintype V] (K : Type*) [Field K] (hV : 2 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).minRank K = 1 := by
  refine le_antisymm ?_ ?_
  · let J : Matrix V V K := Matrix.of fun _ _ ↦ 1
    have hJ : J ∈ (⊤ : SimpleGraph V).symmPattern K := by
      refine ⟨Matrix.IsSymm.ext fun _ _ ↦ rfl, fun i j hij ↦ ?_⟩
      simp [J, hij]
    have hJ_rank : J.rank ≤ 1 := by
      have hvec : J = Matrix.vecMulVec (fun _ ↦ (1 : K)) (fun _ ↦ (1 : K)) := by
        ext i j
        simp [J, Matrix.vecMulVec]
      rw [hvec]
      exact Matrix.rank_vecMulVec_le _ _
    exact (minRank_le hJ).trans hJ_rank
  · rw [le_minRank_iff]
    intro A hA
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨i, j, hij⟩ := exists_pair_ne V
    have hAij : A i j ≠ 0 := (hA.2 i j hij).mpr hij
    have hAne : A ≠ 0 := fun h ↦ hAij (by simp [h])
    exact rank_pos_of_ne_zero hAne

/-- On at most `1` vertex, the complete graph coincides with the edgeless graph and has minimum
rank `0`. -/
theorem minRank_top_of_card_le_one {V : Type*} [Fintype V] (K : Type*) [Field K]
    (hV : Fintype.card V ≤ 1) :
    (⊤ : SimpleGraph V).minRank K = 0 := by
  have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hV
  have htop : (⊤ : SimpleGraph V) = ⊥ := by
    ext i j
    simp [Subsingleton.elim i j]
  rw [htop, minRank_bot]

/-- Over any field `K`, every finite simple graph on `Fintype.card V ≥ 1` vertices has minimum
rank at most `Fintype.card V - 1`, witnessed by its Laplacian matrix. -/
theorem minRank_le_card_sub_one_of_pos {V : Type*} [Fintype V] (G : SimpleGraph V) (K : Type*)
    [Field K] (hV : 1 ≤ Fintype.card V) :
    G.minRank K ≤ Fintype.card V - 1 := by
  classical
  have hnonempty : Nonempty V := Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hV)
  have h1ne : (1 : V → K) ≠ 0 := by
    obtain ⟨v⟩ := hnonempty
    intro h
    have hv := congr_fun h v
    simp at hv
  exact (minRank_le (G.lapMatrix_mem_symmPattern K)).trans
    (rank_le_card_sub_one_of_mulVec_eq_zero h1ne (G.lapMatrix_mulVec_one_eq_zero K))

/-- Every real symmetric matrix `A ∈ G.symmPattern ℝ` on a nonempty finite vertex set admits a
real eigenvalue `μ` such that `A - μ • 1 ∈ G.symmPattern ℝ` has rank at most
`Fintype.card V - 1`. -/
theorem exists_sub_smul_one_rank_le_card_sub_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hV : 1 ≤ Fintype.card V) {A : Matrix V V ℝ}
    (hA : A ∈ G.symmPattern ℝ) :
    ∃ μ : ℝ, A - μ • (1 : Matrix V V ℝ) ∈ G.symmPattern ℝ ∧
      (A - μ • (1 : Matrix V V ℝ)).rank ≤ Fintype.card V - 1 := by
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hV)
  have hHerm : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hA.1.eq
  let μ : ℝ := hHerm.eigenvalues v₀
  let v : V → ℝ := ⇑(hHerm.eigenvectorBasis v₀)
  have hv_ne : v ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hHerm.eigenvectorBasis.orthonormal.ne_zero v₀)
  have hmul : (A - μ • (1 : Matrix V V ℝ)) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      hHerm.mulVec_eigenvectorBasis v₀, sub_self]
  have hmem : A - μ • (1 : Matrix V V ℝ) ∈ G.symmPattern ℝ := by
    rw [Matrix.smul_one_eq_diagonal]
    exact sub_diagonal_mem_symmPattern G ℝ hA (fun _ ↦ μ)
  exact ⟨μ, hmem, rank_le_card_sub_one_of_mulVec_eq_zero hv_ne hmul⟩

/-- Over `ℝ`, every finite simple graph on `Fintype.card V ≥ 1` vertices satisfies
`G.minRank ℝ ≤ Fintype.card V - 1`. -/
theorem minRank_le_card_sub_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hV : 1 ≤ Fintype.card V) :
    G.minRank ℝ ≤ Fintype.card V - 1 := by
  classical
  obtain ⟨A, hA⟩ := G.nonempty_symmPattern ℝ
  obtain ⟨μ, hmem, hrank⟩ := exists_sub_smul_one_rank_le_card_sub_one hV hA
  exact (minRank_le hmem).trans hrank

private lemma pathGraph_submatrix_isUpperTriangular {m : ℕ} {K : Type*} [Zero K]
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) K} (hA : A ∈ (pathGraph (m + 1)).symmPattern K) :
    (A.submatrix Fin.succ Fin.castSucc).IsUpperTriangular := by
  intro i j hji
  have hlt : j.val < i.val := hji
  have hne : i.succ ≠ j.castSucc := by
    intro heq
    have hval := congrArg Fin.val heq
    simp only [Fin.val_succ, Fin.val_castSucc] at hval
    omega
  have hnadj : ¬ (pathGraph (m + 1)).Adj i.succ j.castSucc := by
    rw [pathGraph_adj]
    simp only [Fin.val_succ, Fin.val_castSucc]
    omega
  exact not_ne_iff.mp ((hA.2 i.succ j.castSucc hne).not.mpr hnadj)

/-- Over any field `K`, the path graph `SimpleGraph.pathGraph n` on `n` vertices has minimum
rank `n - 1`. -/
@[simp]
theorem minRank_pathGraph (n : ℕ) (K : Type*) [Field K] :
    (SimpleGraph.pathGraph n).minRank K = n - 1 := by
  cases n with
  | zero => exact minRank_isEmpty _ _
  | succ m =>
    refine le_antisymm ?_ ?_
    · simpa [Fintype.card_fin] using
        minRank_le_card_sub_one_of_pos (pathGraph (m + 1)) K (by simp)
    · rw [le_minRank_iff]
      intro A hA
      let B : Matrix (Fin m) (Fin m) K := A.submatrix Fin.succ Fin.castSucc
      have htri : B.IsUpperTriangular := pathGraph_submatrix_isUpperTriangular hA
      have hdiag : ∀ i : Fin m, B i i ≠ 0 := by
        intro i
        have hne : i.succ ≠ i.castSucc := by
          intro heq
          have hval := congrArg Fin.val heq
          simp only [Fin.val_succ, Fin.val_castSucc] at hval
          omega
        have hadj : (pathGraph (m + 1)).Adj i.succ i.castSucc := by
          rw [pathGraph_adj]
          simp
        exact (hA.2 i.succ i.castSucc hne).mpr hadj
      have hdet : B.det ≠ 0 := by
        rw [Matrix.det_of_isUpperTriangular htri, Finset.prod_ne_zero_iff]
        intro i _
        exact hdiag i
      have hBrank : B.rank = m := by
        simpa [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet
      have hle := Matrix.rank_submatrix_le A Fin.succ Fin.castSucc
      rw [hBrank] at hle
      simpa using hle

/-- Every finite tree of maximum degree at most `2` has minimum rank `Fintype.card V - 1` over
every field `K`. -/
theorem IsTree.minRank_eq_card_sub_one_of_degree_le_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] (hG : G.IsTree) (hdeg : ∀ x, G.degree x ≤ 2)
    (K : Type*) [Field K] :
    G.minRank K = Fintype.card V - 1 := by
  obtain ⟨e⟩ := hG.nonempty_iso_pathGraph_of_degree_le_two hdeg
  rw [minRank_iso_eq e K, minRank_pathGraph]

/-- Over `ℝ`, if `G ≤ G₁` and `C ∈ G.symmPattern ℝ`, then adding `((k : ℝ) + 1)⁻¹` on the edges
of `G₁` absent from `G` yields a sequence in `G₁.symmPattern ℝ` converging entrywise to `C`. -/
theorem exists_seq_mem_symmPattern_tendsto {V : Type*} {G G₁ : SimpleGraph V} (hG : G ≤ G₁)
    {C : Matrix V V ℝ} (hC : C ∈ G.symmPattern ℝ) :
    ∃ C_seq : ℕ → Matrix V V ℝ,
      (∀ k, C_seq k ∈ G₁.symmPattern ℝ) ∧ Filter.Tendsto C_seq Filter.atTop (𝓝 C) := by
  classical
  let f : ℕ → V → V → ℝ := fun k i j ↦
    if G₁.Adj i j ∧ ¬ G.Adj i j then ((k : ℝ) + 1)⁻¹ else C i j
  let C_seq : ℕ → Matrix V V ℝ := fun k ↦ Matrix.of (f k)
  refine ⟨C_seq, fun k ↦ ?_, ?_⟩
  · refine ⟨Matrix.IsSymm.ext fun i j ↦ ?_, fun i j hij ↦ ?_⟩
    · simp only [C_seq, f, Matrix.of_apply, G₁.adj_comm j i, G.adj_comm j i, hC.1.apply i j]
    · simp only [C_seq, f, Matrix.of_apply]
      split_ifs with hdiff
      · exact ⟨fun _ ↦ hdiff.1, fun _ ↦ by positivity⟩
      · exact ⟨fun hCij ↦ hG ((hC.2 i j hij).mp hCij),
          fun hG₁ ↦ (hC.2 i j hij).mpr (by tauto)⟩
  · have hpi : Filter.Tendsto f Filter.atTop (𝓝 fun i j ↦ C i j) := by
      rw [tendsto_pi_nhds]
      intro i
      rw [tendsto_pi_nhds]
      intro j
      by_cases hdiff : G₁.Adj i j ∧ ¬ G.Adj i j
      · have hij : i ≠ j := G₁.ne_of_adj hdiff.1
        have hCij : C i j = 0 := not_ne_iff.mp ((hC.2 i j hij).not.mpr hdiff.2)
        have hconst : (fun k : ℕ ↦ f k i j) = fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ := by
          ext k
          simp [f, hdiff]
        rw [hconst, hCij]
        exact tendsto_inv_atTop_zero.comp
          (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
      · have hconst : (fun k : ℕ ↦ f k i j) = fun _ ↦ C i j := by
          ext k
          simp [f, hdiff]
        rw [hconst]
        exact tendsto_const_nhds
    exact (Continuous.matrixOf continuous_id).continuousAt.tendsto.comp hpi

end Structural

/-! ### 4. Concrete Witnesses on `Fin 2` and `Fin 3` -/

section Witnesses

/-- Non-vacuity witness: the adjacency matrix of `⊤ : SimpleGraph (Fin 2)` lies in
`(⊤ : SimpleGraph (Fin 2)).symmPattern K` over any field `K`. -/
theorem symmPattern_fin2_top_witness (K : Type*) [Field K] :
    ∃ A : Matrix (Fin 2) (Fin 2) K, A ∈ (⊤ : SimpleGraph (Fin 2)).symmPattern K :=
  (⊤ : SimpleGraph (Fin 2)).nonempty_symmPattern K

/-- Non-tautology witness: the zero matrix does not belong to
`(⊤ : SimpleGraph (Fin 2)).symmPattern K` over any field `K`. -/
theorem zero_notMem_symmPattern_fin2_top (K : Type*) [Field K] :
    (0 : Matrix (Fin 2) (Fin 2) K) ∉ (⊤ : SimpleGraph (Fin 2)).symmPattern K := by
  intro h
  have h01 : (0 : Matrix (Fin 2) (Fin 2) K) 0 1 ≠ 0 := (h.2 0 1 (by decide)).mpr (by decide)
  exact h01 rfl

/-- Exact minimum rank of `P₂` over any field `K`: `minRank (pathGraph 2) K = 1`. -/
theorem minRank_pathGraph_two (K : Type*) [Field K] :
    (SimpleGraph.pathGraph 2).minRank K = 1 := by
  simp

/-- Exact minimum rank of `P₃` over any field `K`: `minRank (pathGraph 3) K = 2`. -/
theorem minRank_pathGraph_three (K : Type*) [Field K] :
    (SimpleGraph.pathGraph 3).minRank K = 2 := by
  simp

/-- Exact minimum rank of `K₂` over any field `K`: `minRank (⊤ : SimpleGraph (Fin 2)) K = 1`. -/
theorem minRank_top_two (K : Type*) [Field K] :
    (⊤ : SimpleGraph (Fin 2)).minRank K = 1 :=
  minRank_top K (by simp)

/-- Exact minimum rank of `K₃` over any field `K`: `minRank (⊤ : SimpleGraph (Fin 3)) K = 1`. -/
theorem minRank_top_three (K : Type*) [Field K] :
    (⊤ : SimpleGraph (Fin 3)).minRank K = 1 :=
  minRank_top K (by simp)

/-- Exact minimum rank of the edgeless graph `K̄₃` over any field `K`:
`minRank (⊥ : SimpleGraph (Fin 3)) K = 0`. -/
theorem minRank_bot_three (K : Type*) [Field K] :
    (⊥ : SimpleGraph (Fin 3)).minRank K = 0 :=
  minRank_bot _ K

/-- Strict separation between the edgeless graph and the complete graph on `Fin 3`. -/
theorem minRank_bot_lt_minRank_top_three (K : Type*) [Field K] :
    (⊥ : SimpleGraph (Fin 3)).minRank K < (⊤ : SimpleGraph (Fin 3)).minRank K := by
  rw [minRank_bot_three, minRank_top_three]
  decide

/-- Strict separation between the complete graph `K₃` and the path graph `P₃` on `Fin 3`. -/
theorem minRank_top_lt_minRank_pathGraph_three (K : Type*) [Field K] :
    (⊤ : SimpleGraph (Fin 3)).minRank K < (SimpleGraph.pathGraph 3).minRank K := by
  rw [minRank_top_three, minRank_pathGraph_three]
  decide

/-- Sharpness witness for `SimpleGraph.minRank_top`: on `Fin 1`, the hypothesis
`2 ≤ Fintype.card V` fails and `(⊤ : SimpleGraph (Fin 1)).minRank K = 0 ≠ 1`. -/
theorem minRank_top_fin1_ne_one (K : Type*) [Field K] :
    (⊤ : SimpleGraph (Fin 1)).minRank K ≠ 1 := by
  rw [minRank_top_of_card_le_one K (by simp)]
  decide

end Witnesses

end SimpleGraph

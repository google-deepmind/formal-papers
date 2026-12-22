module

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Structured Matrix Families, Generic Controllability Rank, and the Fixed Controllable Subspace

This module develops the foundational algebraic and Zariski-generic theory of structural
controllability, generic controllability dimension, and Commault–Dion fixed controllable subspaces
for linear time-invariant networks over arbitrary and infinite fields, building on
`PaperLib.Combinatorics.Digraph.Basic` and
`PaperLib.LinearAlgebra.KalmanObservability.Decomposition`:

1. **Zero/non-zero pattern classes, influence digraphs, and structured realizations**:
   `PaperLib.Matrix.samePattern`, `PaperLib.Matrix.influenceDigraph` (`j → i ↔ A i j ≠ 0`),
   `PaperLib.Digraph.structuredMatrices`,
   `PaperLib.Matrix.samePattern_eq_structuredMatrices_influenceDigraph`, and
   `PaperLib.Digraph.indicatorMatrix` witnessing nonemptiness of
   `PaperLib.Digraph.structuredMatrices D R`.
2. **Dedicated leader inputs, influenceability, generic rank, and fixed subspaces**:
   `PaperLib.Digraph.leaderInputMatrix`, column-span and leader-insertion controllability bridges,
   `PaperLib.Digraph.IsInfluenceable`, `PaperLib.Digraph.genericControllabilityRank` with
   `BddAbove` and `Nonempty` guards, and `PaperLib.Digraph.fixedControllableSubspace` and
   `PaperLib.Digraph.IsFixedNode`.
3. **Single-matrix augmentation, Zariski joint genericity, and the Commault–Dion theorem**:
   single-matrix subspace and rank-augmentation equivalences for `[B | e_k]` and `insert k L`;
   multivariate-polynomial Zariski joint genericity over infinite fields; the Commault–Dion
   augmentation theorem `PaperLib.Digraph.isFixedNode_iff_genericControllabilityRank_insert_eq`
   over infinite fields; leader fixedness and walk-reachability necessity over arbitrary fields;
   and a concrete `Fin 3` bidirectional path witness (`0 ↔ 1 ↔ 2`, leader `{1}`) separating fixed
   from non-fixed nodes over every infinite field and over `ℝ`.

## Main declarations

- `PaperLib.Matrix.samePattern`, `PaperLib.Matrix.influenceDigraph`,
  `PaperLib.Digraph.structuredMatrices`,
  `PaperLib.Matrix.samePattern_eq_structuredMatrices_influenceDigraph`,
  `PaperLib.Digraph.indicatorMatrix`, `PaperLib.Digraph.indicatorMatrix_mem_structuredMatrices`,
  `PaperLib.Digraph.structuredMatrices_nonempty`
- `PaperLib.Digraph.leaderInputMatrix`,
  `PaperLib.Digraph.controllabilitySubspace_leaderInputMatrix_insert`,
  `PaperLib.Digraph.controllabilityRank_leaderInputMatrix_insert`,
  `PaperLib.Digraph.IsInfluenceable`
- `PaperLib.Digraph.genericControllabilityRank`,
  `PaperLib.Digraph.controllabilityRank_le_genericControllabilityRank`,
  `PaperLib.Digraph.exists_mem_structuredMatrices_controllabilityRank_eq`,
  `PaperLib.Digraph.fixedControllableSubspace`, `PaperLib.Digraph.IsFixedNode`
- `PaperLib.Matrix.controllabilitySubspace_fromCols`,
  `PaperLib.Matrix.single_mem_controllabilitySubspace_iff_controllabilitySubspace_fromCols_eq`,
  `PaperLib.Matrix.single_mem_controllabilitySubspace_iff_controllabilityRank_fromCols_eq`
- `PaperLib.Digraph.exists_mem_structuredMatrices_forall_controllabilityRank_ge`,
  `PaperLib.Digraph.exists_mem_structuredMatrices_forall_controllabilityRank_eq_sSup`,
  `PaperLib.Digraph.exists_mem_structuredMatrices_controllabilityRank_ge_of_support_le`
- `PaperLib.Digraph.isFixedNode_of_mem`,
  `PaperLib.Digraph.apply_eq_zero_of_mem_controllabilitySubspace_of_not_reflTransGen`,
  `PaperLib.Digraph.not_isFixedNode_of_not_reflTransGen`,
  `PaperLib.Digraph.isFixedNode_iff_genericControllabilityRank_insert_eq`,
  `PaperLib.Digraph.isFixedNode_iff_sSup_controllabilityRank_fromCols_eq`
- `PaperLib.Digraph.bidirStarFinThree`

## References

- C.-T. Lin, *Structural controllability*, IEEE Transactions on Automatic Control 19 (1974),
  no. 3, 201–208, `doi:10.1109/tac.1974.1100557`.
- R. W. Shields and J. B. Pearson, *Structural controllability of multiinput linear systems*,
  IEEE Transactions on Automatic Control 21 (1976), no. 2, 203–212,
  `doi:10.1109/tac.1976.1101198`.
- S. Hosoe, *Determination of generic dimensions of controllable subspaces and its application*,
  IEEE Transactions on Automatic Control 25 (1980), no. 6, 1192–1196,
  `doi:10.1109/tac.1980.1102521`.
- K. Murota, *Matrices and Matroids for Systems Analysis*, Algorithms and Combinatorics, vol. 20,
  Springer, Berlin, Heidelberg, 2009, `doi:10.1007/978-3-642-03994-2`.
- C. Commault and J.-M. Dion, *A graph-theoretic approach to the characterization of fixed
  controllable nodes in structured systems*, IEEE Transactions on Automatic Control 62 (2017),
  no. 4, 1749–1760, `doi:10.1109/tac.2016.2584184`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  `doi:10.1017/cbo9781139020411`.
* Nam-jin Park, Yeong-Ung Kim, Hyo-Sung Ahn, *Fixed Node Determination and Analysis in Directed
  Acyclic Graphs of Structured Networks*, arXiv:2405.06236 (2024) (source licensed under CC BY
  4.0).
-/

public section

open scoped Matrix

namespace PaperLib.Matrix
section PatternAndInfluenceDigraph
variable {V R : Type*} [Zero R]

/-- The zero/non-zero pattern equivalence class `Q(A)` of a square matrix `A : Matrix V V R`,
consisting of all matrices `B : Matrix V V R` having the same non-zero entry support as `A`. -/
@[expose] def samePattern (A : Matrix V V R) : Set (Matrix V V R) :=
  {B | ∀ i j, B i j ≠ 0 ↔ A i j ≠ 0}

/-- Definitional unfolding of `PaperLib.Matrix.samePattern`. -/
theorem samePattern_def (A : Matrix V V R) :
    samePattern A = {B | ∀ i j, B i j ≠ 0 ↔ A i j ≠ 0} := rfl

/-- Membership characterization for `PaperLib.Matrix.samePattern`. -/
@[grind =] theorem mem_samePattern_iff {A B : Matrix V V R} :
    B ∈ samePattern A ↔ ∀ i j, B i j ≠ 0 ↔ A i j ≠ 0 := Iff.rfl

/-- Every square matrix belongs to its own zero/non-zero pattern class. -/
theorem self_mem_samePattern (A : Matrix V V R) : A ∈ samePattern A := fun _ _ ↦ Iff.rfl

/-- Symmetry of membership in `PaperLib.Matrix.samePattern`. -/
theorem samePattern_symm {A B : Matrix V V R} (h : B ∈ samePattern A) : A ∈ samePattern B :=
  fun i j ↦ (h i j).symm

/-- Symmetric equivalence form of membership in `PaperLib.Matrix.samePattern`. -/
theorem mem_samePattern_comm {A B : Matrix V V R} : B ∈ samePattern A ↔ A ∈ samePattern B :=
  ⟨samePattern_symm, samePattern_symm⟩

/-- Transitivity of membership in `PaperLib.Matrix.samePattern`. -/
theorem samePattern_trans {A B C : Matrix V V R} (hAB : A ∈ samePattern B)
    (hBC : B ∈ samePattern C) : A ∈ samePattern C := fun i j ↦ (hAB i j).trans (hBC i j)

/-- Two matrices with the same zero/non-zero pattern have identical pattern classes. -/
theorem samePattern_eq_of_mem {A B : Matrix V V R} (h : B ∈ samePattern A) :
    samePattern B = samePattern A := by
  ext C
  exact ⟨fun hCB ↦ samePattern_trans hCB h, fun hCA ↦ samePattern_trans hCA (samePattern_symm h)⟩

/-- The pattern class of the zero matrix is `{0}`. -/
@[simp] theorem samePattern_zero : samePattern (0 : Matrix V V R) = {0} := by
  ext B; rw [mem_samePattern_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ _root_.Matrix.ext fun i j ↦ ?_, fun h _ _ ↦ by rw [h]⟩
  by_contra hne; exact (h i j).mp hne rfl

/-- The influence digraph `G(A)` of a square matrix `A : Matrix V V R`, with a directed arc
`j → i` precisely when `A i j ≠ 0` (so state `j` directly influences state `i` under `A *ᵥ ·`). -/
@[expose] def influenceDigraph (A : Matrix V V R) : Digraph V where Adj j i := A i j ≠ 0

/-- Definitional unfolding of `PaperLib.Matrix.influenceDigraph`. -/
theorem influenceDigraph_def (A : Matrix V V R) :
    influenceDigraph A = ⟨fun j i ↦ A i j ≠ 0⟩ := rfl

/-- Adjacency characterization for `PaperLib.Matrix.influenceDigraph`. -/
@[simp, grind =] theorem influenceDigraph_adj (A : Matrix V V R) (j i : V) :
    (influenceDigraph A).Adj j i ↔ A i j ≠ 0 := Iff.rfl

/-- The influence digraph of the zero matrix is `⊥`. -/
@[simp] theorem influenceDigraph_zero : influenceDigraph (0 : Matrix V V R) = ⊥ := by ext; simp

/-- Matrices in the same zero/non-zero pattern class induce the same influence digraph. -/
theorem influenceDigraph_eq_of_mem_samePattern {A B : Matrix V V R} (h : B ∈ samePattern A) :
    influenceDigraph B = influenceDigraph A := by ext j i; exact h i j

end PatternAndInfluenceDigraph
end PaperLib.Matrix

namespace PaperLib.Digraph
section StructuredMatrices
variable {V : Type*}

/-- The structured matrix class `Q(D; R)` of a digraph `D : Digraph V` over `R`, consisting of all
matrices `A : Matrix V V R` whose non-zero entries match the influence arcs of `D`
(`A i j ≠ 0 ↔ D.Adj j i`). -/
@[expose] def structuredMatrices (D : Digraph V) (R : Type*) [Zero R] : Set (Matrix V V R) :=
  {A | ∀ i j, A i j ≠ 0 ↔ D.Adj j i}

/-- Definitional unfolding of `PaperLib.Digraph.structuredMatrices`. -/
theorem structuredMatrices_def (D : Digraph V) (R : Type*) [Zero R] :
    structuredMatrices D R = {A | ∀ i j, A i j ≠ 0 ↔ D.Adj j i} := rfl

/-- Membership characterization for `PaperLib.Digraph.structuredMatrices`. -/
@[grind =] theorem mem_structuredMatrices_iff {D : Digraph V} {R : Type*} [Zero R]
    {A : Matrix V V R} : A ∈ structuredMatrices D R ↔ ∀ i j, A i j ≠ 0 ↔ D.Adj j i := Iff.rfl

/-- A matrix belongs to `structuredMatrices D R` if and only if its influence digraph is `D`. -/
theorem mem_structuredMatrices_iff_influenceDigraph_eq {D : Digraph V} {R : Type*} [Zero R]
    {A : Matrix V V R} :
    A ∈ structuredMatrices D R ↔ PaperLib.Matrix.influenceDigraph A = D :=
  ⟨fun h ↦ by ext j i; exact h i j, fun h _ _ ↦ by rw [← h]; rfl⟩

/-- Over the empty digraph `⊥`, the structured matrix class consists solely of `0`. -/
@[simp] theorem structuredMatrices_bot (R : Type*) [Zero R] :
    structuredMatrices (⊥ : Digraph V) R = {0} := by
  ext A; rw [mem_structuredMatrices_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ _root_.Matrix.ext fun i j ↦ ?_, fun h i j ↦ by rw [h]; simp⟩
  by_contra hne; exact (h i j).mp hne

/-- The `0`-`1` indicator matrix of a digraph `D : Digraph V` over `R`, with `(i, j)`-entry `1`
when `D.Adj j i` and `0` otherwise. -/
noncomputable def indicatorMatrix (D : Digraph V) (R : Type*) [Zero R] [One R] : Matrix V V R := by
  classical exact _root_.Matrix.of fun i j ↦ if D.Adj j i then 1 else 0

/-- Characterizing implications for `PaperLib.Digraph.indicatorMatrix` without decidability. -/
theorem indicatorMatrix_def (D : Digraph V) (R : Type*) [Zero R] [One R] (i j : V) :
    (D.Adj j i → indicatorMatrix D R i j = 1) ∧
      (¬ D.Adj j i → indicatorMatrix D R i j = 0) := by
  dsimp [indicatorMatrix]; exact ⟨fun h ↦ by simp [h], fun h ↦ by simp [h]⟩

/-- On an arc `j → i` of `D`, `indicatorMatrix D R i j = 1`. -/
theorem indicatorMatrix_apply_of_adj (D : Digraph V) (R : Type*) [Zero R] [One R] {i j : V}
    (h : D.Adj j i) : indicatorMatrix D R i j = 1 := (indicatorMatrix_def D R i j).1 h

/-- In the absence of an arc `j → i` in `D`, `indicatorMatrix D R i j = 0`. -/
theorem indicatorMatrix_apply_of_not_adj (D : Digraph V) (R : Type*) [Zero R] [One R] {i j : V}
    (h : ¬ D.Adj j i) : indicatorMatrix D R i j = 0 := (indicatorMatrix_def D R i j).2 h

/-- Entrywise evaluation of `PaperLib.Digraph.indicatorMatrix` when `D.Adj` is decidable. -/
@[simp, grind =] theorem indicatorMatrix_apply (D : Digraph V) [DecidableRel D.Adj] (R : Type*)
    [Zero R] [One R] (i j : V) : indicatorMatrix D R i j = if D.Adj j i then 1 else 0 := by
  by_cases h : D.Adj j i
  · rw [indicatorMatrix_apply_of_adj D R h]; simp [h]
  · rw [indicatorMatrix_apply_of_not_adj D R h]; simp [h]

/-- Whenever `1 ≠ 0` in `R`, the `0`-`1` indicator matrix belongs to `structuredMatrices D R`. -/
theorem indicatorMatrix_mem_structuredMatrices (D : Digraph V) (R : Type*) [Zero R] [One R]
    [NeZero (1 : R)] : indicatorMatrix D R ∈ structuredMatrices D R := fun i j ↦ by
  by_cases h : D.Adj j i
  · rw [indicatorMatrix_apply_of_adj D R h]; exact ⟨fun _ ↦ h, fun _ ↦ one_ne_zero⟩
  · rw [indicatorMatrix_apply_of_not_adj D R h]
    exact ⟨fun h0 ↦ (h0 rfl).elim, fun ha ↦ (h ha).elim⟩

/-- Over any nontrivial type `R` with zero, `structuredMatrices D R` is nonempty. -/
theorem structuredMatrices_nonempty (D : Digraph V) (R : Type*) [Zero R] [Nontrivial R] :
    (structuredMatrices D R).Nonempty := by
  classical
  obtain ⟨c, hc⟩ := exists_ne (0 : R)
  exact ⟨_root_.Matrix.of fun i j ↦ if D.Adj j i then c else 0, fun i j ↦ by simp [hc]⟩

end StructuredMatrices
end PaperLib.Digraph

namespace PaperLib.Matrix

/-- The pattern equivalence class `samePattern A` coincides with the structured matrix class of
its influence digraph `influenceDigraph A`. -/
theorem samePattern_eq_structuredMatrices_influenceDigraph {V R : Type*} [Zero R]
    (A : Matrix V V R) :
    samePattern A = PaperLib.Digraph.structuredMatrices (influenceDigraph A) R := rfl

section InputConcatenation
open _root_.Matrix
variable {V U U₁ U₂ : Type*} [Fintype V] [DecidableEq V]

/-- Finite-column input matrices over a commutative ring `R` having equal column spaces generate
equal Kalman controllability subspaces under any state matrix `A`. -/
theorem controllabilitySubspace_eq_of_range_mulVecLin_eq {R : Type*} [CommRing R] [Fintype U₁]
    [Fintype U₂] (A : Matrix V V R) (B₁ : Matrix V U₁ R) (B₂ : Matrix V U₂ R)
    (hrange : LinearMap.range B₁.mulVecLin = LinearMap.range B₂.mulVecLin) :
    controllabilitySubspace A B₁ = controllabilitySubspace A B₂ := by
  rw [controllabilitySubspace_eq_reachableSubmodule, controllabilitySubspace_eq_reachableSubmodule,
    reachableSubmodule_def, reachableSubmodule_def]
  refine iSup_congr fun t ↦ ?_
  rw [mulVecLin_mul, LinearMap.range_comp, mulVecLin_mul, LinearMap.range_comp, hrange]

/-- Over a commutative ring `R`, the Kalman controllability subspace of `fromCols B₁ B₂` is the
supremum of the individual controllability subspaces. -/
theorem controllabilitySubspace_fromCols {R : Type*} [CommRing R] [Fintype U₁] [Fintype U₂]
    (A : Matrix V V R) (B₁ : Matrix V U₁ R) (B₂ : Matrix V U₂ R) :
    controllabilitySubspace A (fromCols B₁ B₂) =
      controllabilitySubspace A B₁ ⊔ controllabilitySubspace A B₂ := by
  rw [controllabilitySubspace_eq_reachableSubmodule, controllabilitySubspace_eq_reachableSubmodule,
    controllabilitySubspace_eq_reachableSubmodule, reachableSubmodule_def, reachableSubmodule_def,
    reachableSubmodule_def, ← iSup_sup_eq]
  refine iSup_congr fun t ↦ ?_
  ext x
  simp only [LinearMap.mem_range, mulVecLin_apply, Submodule.mem_sup, mul_fromCols]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨(A ^ t * B₁) *ᵥ (u ∘ Sum.inl), ⟨u ∘ Sum.inl, rfl⟩,
      (A ^ t * B₂) *ᵥ (u ∘ Sum.inr), ⟨u ∘ Sum.inr, rfl⟩, (fromCols_mulVec _ _ u).symm⟩
  · rintro ⟨_, ⟨u₁, rfl⟩, _, ⟨u₂, rfl⟩, rfl⟩
    exact ⟨Sum.elim u₁ u₂, by simp [fromCols_mulVec]⟩

/-- Appending additional input columns can only enlarge the Kalman controllability subspace. -/
theorem controllabilitySubspace_le_controllabilitySubspace_fromCols {R : Type*} [CommRing R]
    [Fintype U₁] [Fintype U₂] (A : Matrix V V R) (B₁ : Matrix V U₁ R) (B₂ : Matrix V U₂ R) :
    controllabilitySubspace A B₁ ≤ controllabilitySubspace A (fromCols B₁ B₂) := by
  rw [controllabilitySubspace_fromCols]; exact le_sup_left

/-- Over a field `K`, appending input columns does not decrease the Kalman controllability rank. -/
theorem controllabilityRank_le_controllabilityRank_fromCols {K : Type*} [Field K] [Fintype U₁]
    [Fintype U₂] (A : Matrix V V K) (B₁ : Matrix V U₁ K) (B₂ : Matrix V U₂ K) :
    controllabilityRank A B₁ ≤ controllabilityRank A (fromCols B₁ B₂) := by
  rw [controllabilityRank_def, controllabilityRank_def]
  exact Submodule.finrank_mono (controllabilitySubspace_le_controllabilitySubspace_fromCols A B₁ B₂)

/-- Over any commutative ring `R`, `b ∈ controllabilitySubspace A B` if and only if appending
`replicateCol Unit b` to `B` leaves `controllabilitySubspace A B` unchanged. -/
theorem mem_controllabilitySubspace_iff_controllabilitySubspace_fromCols_eq {R : Type*}
    [CommRing R] [Fintype U] (A : Matrix V V R) (B : Matrix V U R) (b : V → R) :
    b ∈ controllabilitySubspace A B ↔
      controllabilitySubspace A (fromCols B (replicateCol Unit b)) =
        controllabilitySubspace A B := by
  rw [controllabilitySubspace_fromCols, sup_eq_left,
    controllabilitySubspace_eq_reachableSubmodule, controllabilitySubspace_eq_reachableSubmodule]
  constructor
  · intro hb
    have hpow : ∀ t : ℕ, (A ^ t) *ᵥ b ∈ reachableSubmodule A B := fun t ↦ by
      induction t with
      | zero => simpa using hb
      | succ t ih =>
        simpa [pow_succ', mulVec_mulVec] using
          map_mulVecLin_reachableSubmodule_le A B ⟨(A ^ t) *ᵥ b, ih, rfl⟩
    rw [reachableSubmodule_def]
    refine iSup_le fun t ↦ ?_
    rintro _ ⟨u, rfl⟩
    have hu : (A ^ t * replicateCol Unit b) *ᵥ u = u () • ((A ^ t) *ᵥ b) := by
      ext i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
    rw [mulVecLin_apply, hu]; exact Submodule.smul_mem _ (u ()) (hpow t)
  · intro hle
    have hb1 : replicateCol Unit b *ᵥ (fun _ ↦ (1 : R)) = b := by
      ext i; simp [Matrix.mulVec, dotProduct]
    have hmem := mulVec_mem_reachableSubmodule A (replicateCol Unit b) (fun _ ↦ (1 : R))
    rw [hb1] at hmem; exact hle hmem

/-- **Single-matrix coordinate-input subspace equivalence.** Over any commutative ring `R`,
`Pi.single k 1 ∈ controllabilitySubspace A B` if and only if appending
`replicateCol Unit (Pi.single k 1)` leaves `controllabilitySubspace A B` unchanged. -/
theorem single_mem_controllabilitySubspace_iff_controllabilitySubspace_fromCols_eq {R : Type*}
    [CommRing R] [Fintype U] (A : Matrix V V R) (B : Matrix V U R) (k : V) :
    Pi.single k (1 : R) ∈ controllabilitySubspace A B ↔
      controllabilitySubspace A (fromCols B (replicateCol Unit (Pi.single k 1))) =
        controllabilitySubspace A B :=
  mem_controllabilitySubspace_iff_controllabilitySubspace_fromCols_eq A B (Pi.single k 1)

/-- Over a field `K`, appending `replicateCol Unit (Pi.single k 1)` preserves the controllability
subspace of `(A, B)` if and only if it preserves the controllability rank of `(A, B)`. -/
theorem controllabilitySubspace_fromCols_replicateCol_eq_iff_controllabilityRank_eq {K : Type*}
    [Field K] [Fintype U] (A : Matrix V V K) (B : Matrix V U K) (k : V) :
    controllabilitySubspace A (fromCols B (replicateCol Unit (Pi.single k 1))) =
        controllabilitySubspace A B ↔
      controllabilityRank A (fromCols B (replicateCol Unit (Pi.single k 1))) =
        controllabilityRank A B := by
  rw [controllabilityRank_def, controllabilityRank_def]
  exact ⟨fun h ↦ by rw [h], fun h ↦ (Submodule.eq_of_le_of_finrank_eq
    (controllabilitySubspace_le_controllabilitySubspace_fromCols A B _) h.symm).symm⟩

/-- **Single-matrix coordinate-input rank equivalence.** Over a field `K`, `Pi.single k 1` belongs
to `controllabilitySubspace A B` if and only if appending `replicateCol Unit (Pi.single k 1)`
preserves `controllabilityRank A B`. -/
theorem single_mem_controllabilitySubspace_iff_controllabilityRank_fromCols_eq {K : Type*}
    [Field K] [Fintype U] (A : Matrix V V K) (B : Matrix V U K) (k : V) :
    Pi.single k (1 : K) ∈ controllabilitySubspace A B ↔
      controllabilityRank A (fromCols B (replicateCol Unit (Pi.single k 1))) =
        controllabilityRank A B :=
  (single_mem_controllabilitySubspace_iff_controllabilitySubspace_fromCols_eq A B k).trans
    (controllabilitySubspace_fromCols_replicateCol_eq_iff_controllabilityRank_eq A B k)

end InputConcatenation
end PaperLib.Matrix

namespace PaperLib.Digraph
section LeaderInputAndInfluenceability
variable {V : Type*}

/-- The dedicated leader input matrix `B_L : Matrix V L R` of a finite leader set `L : Finset V`,
whose column indexed by `ℓ : L` is the coordinate basis vector at `ℓ.1`. -/
@[expose] def leaderInputMatrix (R : Type*) [Zero R] [One R] [DecidableEq V] (L : Finset V) :
    Matrix V L R := _root_.Matrix.of fun i ℓ ↦ if i = ℓ.val then 1 else 0

/-- Definitional unfolding of `PaperLib.Digraph.leaderInputMatrix`. -/
theorem leaderInputMatrix_def (R : Type*) [Zero R] [One R] [DecidableEq V] (L : Finset V) :
    leaderInputMatrix R L = _root_.Matrix.of fun i ℓ ↦ if i = ℓ.val then 1 else 0 := rfl

/-- Entrywise evaluation of `PaperLib.Digraph.leaderInputMatrix`. -/
@[simp, grind =] theorem leaderInputMatrix_apply (R : Type*) [Zero R] [One R] [DecidableEq V]
    (L : Finset V) (i : V) (ℓ : L) :
    leaderInputMatrix R L i ℓ = if i = ℓ.val then 1 else 0 := rfl

/-- On an empty leader set, `leaderInputMatrix R ∅` is the zero matrix. -/
@[simp] theorem leaderInputMatrix_empty (R : Type*) [Zero R] [One R] [DecidableEq V] :
    leaderInputMatrix R (∅ : Finset V) = 0 := by
  ext _ ⟨_, h⟩; exact (Finset.notMem_empty _ h).elim

/-- Multiplying `leaderInputMatrix R L` by the basis vector at `⟨k, hk⟩` gives `Pi.single k 1`. -/
theorem leaderInputMatrix_mulVec_single {R : Type*} [NonAssocSemiring R] [DecidableEq V]
    {L : Finset V} {k : V} (hk : k ∈ L) :
    leaderInputMatrix R L *ᵥ Pi.single (⟨k, hk⟩ : L) (1 : R) = Pi.single k 1 := by
  ext i; simp [_root_.Matrix.mulVec_single, Pi.single_apply]

/-- The column space of `leaderInputMatrix R L` is the `R`-span of `{Pi.single v 1 | v ∈ L}`. -/
theorem range_mulVecLin_leaderInputMatrix {R : Type*} [CommSemiring R] [DecidableEq V]
    (L : Finset V) :
    LinearMap.range (leaderInputMatrix R L).mulVecLin =
      Submodule.span R ((fun v : V ↦ Pi.single v (1 : R)) '' (L : Set V)) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨u, rfl⟩
    have hexp : leaderInputMatrix R L *ᵥ u = ∑ ℓ : L, u ℓ • Pi.single ℓ.val (1 : R) := by
      ext i; simp [_root_.Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply, mul_comm]
    rw [_root_.Matrix.mulVecLin_apply, hexp]
    exact Submodule.sum_mem _ fun ℓ _ ↦
      Submodule.smul_mem _ (u ℓ) (Submodule.subset_span ⟨ℓ.val, ℓ.property, rfl⟩)
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨Pi.single ⟨v, hv⟩ 1, leaderInputMatrix_mulVec_single hv⟩

/-- Monotonicity of `controllabilitySubspace A (leaderInputMatrix R L)` in the leader set `L`. -/
theorem controllabilitySubspace_leaderInputMatrix_mono [Fintype V] [DecidableEq V]
    {R : Type*} [CommRing R] (A : Matrix V V R) {L₁ L₂ : Finset V} (hL : L₁ ⊆ L₂) :
    _root_.Matrix.controllabilitySubspace A (leaderInputMatrix R L₁) ≤
      _root_.Matrix.controllabilitySubspace A (leaderInputMatrix R L₂) := by
  rw [_root_.Matrix.controllabilitySubspace_eq_reachableSubmodule,
    _root_.Matrix.controllabilitySubspace_eq_reachableSubmodule,
      _root_.Matrix.reachableSubmodule_def,
    _root_.Matrix.reachableSubmodule_def]
  refine iSup_mono fun t ↦ ?_
  rw [_root_.Matrix.mulVecLin_mul, LinearMap.range_comp, _root_.Matrix.mulVecLin_mul,
    LinearMap.range_comp]
  refine Submodule.map_mono ?_
  rw [range_mulVecLin_leaderInputMatrix, range_mulVecLin_leaderInputMatrix]
  exact Submodule.span_mono (Set.image_mono hL)

/-- Over a field `K`, `controllabilityRank A (leaderInputMatrix K L)` is monotone in `L`. -/
theorem controllabilityRank_leaderInputMatrix_mono [Fintype V] [DecidableEq V]
    {K : Type*} [Field K] (A : Matrix V V K) {L₁ L₂ : Finset V} (hL : L₁ ⊆ L₂) :
    _root_.Matrix.controllabilityRank A (leaderInputMatrix K L₁) ≤
      _root_.Matrix.controllabilityRank A (leaderInputMatrix K L₂) := by
  rw [_root_.Matrix.controllabilityRank_def, _root_.Matrix.controllabilityRank_def]
  exact Submodule.finrank_mono (controllabilitySubspace_leaderInputMatrix_mono A hL)

/-- With zero input matrix `0`, the controllability subspace of `(A, 0)` is `⊥`. -/
@[simp] theorem controllabilitySubspace_zero_right [Fintype V] [DecidableEq V]
    {R U : Type*} [CommRing R] [Fintype U] (A : Matrix V V R) :
    _root_.Matrix.controllabilitySubspace A (0 : Matrix V U R) = ⊥ := by
  rw [_root_.Matrix.controllabilitySubspace_eq_reachableSubmodule,
    _root_.Matrix.reachableSubmodule_def]
  refine eq_bot_iff.mpr (iSup_le fun t ↦ ?_); rintro _ ⟨u, rfl⟩; simp

/-- Over a nontrivial commutative ring `R`, `controllabilityRank A 0 = 0`. -/
@[simp] theorem controllabilityRank_zero_right [Fintype V] [DecidableEq V]
    {R U : Type*} [CommRing R] [Nontrivial R] [Fintype U] (A : Matrix V V R) :
    _root_.Matrix.controllabilityRank A (0 : Matrix V U R) = 0 := by
  rw [_root_.Matrix.controllabilityRank_def, controllabilitySubspace_zero_right, finrank_bot]

/-- With an empty leader set, `controllabilitySubspace A (leaderInputMatrix R ∅) = ⊥`. -/
theorem controllabilitySubspace_leaderInputMatrix_empty [Fintype V] [DecidableEq V]
    {R : Type*} [CommRing R] (A : Matrix V V R) :
    _root_.Matrix.controllabilitySubspace A (leaderInputMatrix R (∅ : Finset V)) = ⊥ := by simp

/-- Over a nontrivial commutative ring `R`, `controllabilityRank A (leaderInputMatrix R ∅) = 0`. -/
theorem controllabilityRank_leaderInputMatrix_empty [Fintype V] [DecidableEq V]
    {R : Type*} [CommRing R] [Nontrivial R] (A : Matrix V V R) :
    _root_.Matrix.controllabilityRank A (leaderInputMatrix R (∅ : Finset V)) = 0 := by simp

/-- Inserting a leader `k` into `L` yields the exact same controllability subspace as appending
the coordinate column `replicateCol Unit (Pi.single k 1)` to `leaderInputMatrix R L`. -/
theorem controllabilitySubspace_leaderInputMatrix_insert [Fintype V] [DecidableEq V]
    {R : Type*} [CommRing R] (A : Matrix V V R) (L : Finset V) (k : V) :
    _root_.Matrix.controllabilitySubspace A (leaderInputMatrix R (insert k L)) =
      _root_.Matrix.controllabilitySubspace A
        (_root_.Matrix.fromCols (leaderInputMatrix R L)
          (_root_.Matrix.replicateCol Unit (Pi.single k 1))) := by
  refine PaperLib.Matrix.controllabilitySubspace_eq_of_range_mulVecLin_eq A _ _ ?_
  have hcol : LinearMap.range
      (_root_.Matrix.fromCols (leaderInputMatrix R L)
        (_root_.Matrix.replicateCol Unit (Pi.single k (1 : R)))).mulVecLin =
      LinearMap.range (leaderInputMatrix R L).mulVecLin ⊔
        Submodule.span R {Pi.single k (1 : R)} := by
    ext x
    simp only [LinearMap.mem_range, _root_.Matrix.mulVecLin_apply, Submodule.mem_sup,
      Submodule.mem_span_singleton]
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨leaderInputMatrix R L *ᵥ (u ∘ Sum.inl), ⟨u ∘ Sum.inl, rfl⟩,
        u (Sum.inr ()) • Pi.single k 1, ⟨u (Sum.inr ()), rfl⟩, ?_⟩
      ext i; simp [_root_.Matrix.mulVec, dotProduct, mul_comm]
    · rintro ⟨_, ⟨u, rfl⟩, _, ⟨c, rfl⟩, rfl⟩
      refine ⟨Sum.elim u (fun _ ↦ c), ?_⟩
      ext i; simp [_root_.Matrix.mulVec, dotProduct, mul_comm]
  rw [hcol, range_mulVecLin_leaderInputMatrix, range_mulVecLin_leaderInputMatrix, Finset.coe_insert,
    Set.image_insert_eq, Submodule.span_insert, sup_comm]

/-- Inserting a leader `k` into `L` yields the same controllability rank as appending the
coordinate column `replicateCol Unit (Pi.single k 1)` to `leaderInputMatrix R L`. -/
theorem controllabilityRank_leaderInputMatrix_insert [Fintype V] [DecidableEq V]
    {R : Type*} [CommRing R] (A : Matrix V V R) (L : Finset V) (k : V) :
    _root_.Matrix.controllabilityRank A (leaderInputMatrix R (insert k L)) =
      _root_.Matrix.controllabilityRank A
        (_root_.Matrix.fromCols (leaderInputMatrix R L)
          (_root_.Matrix.replicateCol Unit (Pi.single k 1))) := by
  rw [_root_.Matrix.controllabilityRank_def, _root_.Matrix.controllabilityRank_def,
    controllabilitySubspace_leaderInputMatrix_insert]

/-- Over a commutative ring `R`, `Pi.single k 1` lies in the controllability subspace of
`(A, leaderInputMatrix R L)` if and only if inserting `k` into `L` preserves that subspace. -/
theorem single_mem_controllabilitySubspace_leaderInputMatrix_iff_subspace_insert_eq
    [Fintype V] [DecidableEq V] {R : Type*} [CommRing R] (A : Matrix V V R) (L : Finset V)
    (k : V) :
    Pi.single k (1 : R) ∈ _root_.Matrix.controllabilitySubspace A (leaderInputMatrix R L) ↔
      _root_.Matrix.controllabilitySubspace A (leaderInputMatrix R (insert k L)) =
        _root_.Matrix.controllabilitySubspace A (leaderInputMatrix R L) := by
  rw [controllabilitySubspace_leaderInputMatrix_insert]
  exact PaperLib.Matrix.single_mem_controllabilitySubspace_iff_controllabilitySubspace_fromCols_eq
    A _ k

/-- Over a field `K`, `Pi.single k 1` lies in the controllability subspace of
`(A, leaderInputMatrix K L)` if and only if inserting `k` into `L` preserves the controllability
rank. -/
theorem single_mem_controllabilitySubspace_leaderInputMatrix_iff_rank_insert_eq
    [Fintype V] [DecidableEq V] {K : Type*} [Field K] (A : Matrix V V K) (L : Finset V) (k : V) :
    Pi.single k (1 : K) ∈ _root_.Matrix.controllabilitySubspace A (leaderInputMatrix K L) ↔
      _root_.Matrix.controllabilityRank A (leaderInputMatrix K (insert k L)) =
        _root_.Matrix.controllabilityRank A (leaderInputMatrix K L) := by
  rw [controllabilityRank_leaderInputMatrix_insert]
  exact PaperLib.Matrix.single_mem_controllabilitySubspace_iff_controllabilityRank_fromCols_eq
    A _ k

/-- A digraph `D : Digraph V` is influenceable (input-reachable) from a finite leader set
`L : Finset V` if every vertex `v : V` is reachable from some `ℓ ∈ L` along `D.Adj`. -/
@[expose] def IsInfluenceable (D : Digraph V) (L : Finset V) : Prop :=
  ∀ v : V, ∃ ℓ ∈ L, Relation.ReflTransGen D.Adj ℓ v

/-- Definitional unfolding of `PaperLib.Digraph.IsInfluenceable`. -/
theorem isInfluenceable_def (D : Digraph V) (L : Finset V) :
    IsInfluenceable D L = ∀ v : V, ∃ ℓ ∈ L, Relation.ReflTransGen D.Adj ℓ v := rfl

/-- Characterization of `PaperLib.Digraph.IsInfluenceable`. -/
@[grind =] theorem isInfluenceable_iff {D : Digraph V} {L : Finset V} :
    IsInfluenceable D L ↔ ∀ v : V, ∃ ℓ ∈ L, Relation.ReflTransGen D.Adj ℓ v := Iff.rfl

/-- Influenceability is monotone in the leader subset `L`. -/
theorem IsInfluenceable.mono {D : Digraph V} {L₁ L₂ : Finset V} (hL : L₁ ⊆ L₂)
    (h : IsInfluenceable D L₁) : IsInfluenceable D L₂ :=
  fun v ↦ let ⟨ℓ, hℓ, hreach⟩ := h v; ⟨ℓ, hL hℓ, hreach⟩

/-- Influenceability is upward monotone with respect to spanning subdigraph inclusion. -/
theorem IsInfluenceable.mono_digraph {D₁ D₂ : Digraph V} {L : Finset V} (hD : D₁ ≤ D₂)
    (h : IsInfluenceable D₁ L) : IsInfluenceable D₂ L := fun v ↦ by
  obtain ⟨ℓ, hℓ, hreach⟩ := h v
  refine ⟨ℓ, hℓ, ?_⟩
  induction hreach with
  | refl => exact .refl
  | tail _ hadj ih => exact ih.tail (hD hadj)

/-- Every digraph on a finite vertex type is influenceable from `Finset.univ`. -/
theorem isInfluenceable_univ [Fintype V] (D : Digraph V) :
    IsInfluenceable D (Finset.univ : Finset V) := fun v ↦ ⟨v, Finset.mem_univ v, .refl⟩

/-- A digraph is influenceable from `∅` if and only if its vertex type is empty. -/
theorem isInfluenceable_empty_iff {D : Digraph V} :
    IsInfluenceable D ∅ ↔ IsEmpty V :=
  ⟨fun h ↦ ⟨fun v ↦ let ⟨_, hℓ, _⟩ := h v; Finset.notMem_empty _ hℓ⟩,
    fun h v ↦ (h.false v).elim⟩

end LeaderInputAndInfluenceability

section GenericRankAndFixedSubspace
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For any finite-column input matrix `B`, the set of controllability ranks attained across
`structuredMatrices D K` is bounded above by `Fintype.card V`. -/
theorem bddAbove_image_controllabilityRank_structuredMatrices (D : Digraph V) (K : Type*)
    [Field K] {U : Type*} [Fintype U] (B : Matrix V U K) :
    BddAbove ((fun A ↦ _root_.Matrix.controllabilityRank A B) '' structuredMatrices D K) :=
  ⟨Fintype.card V, by rintro _ ⟨A, -, rfl⟩; exact _root_.Matrix.controllabilityRank_le A B⟩

/-- For any finite-column input matrix `B` over a field `K`, the set of controllability ranks
attained across `structuredMatrices D K` is nonempty (witnessed by `indicatorMatrix D K`). -/
theorem nonempty_image_controllabilityRank_structuredMatrices (D : Digraph V) (K : Type*)
    [Field K] {U : Type*} [Fintype U] (B : Matrix V U K) :
    ((fun A ↦ _root_.Matrix.controllabilityRank A B) '' structuredMatrices D K).Nonempty :=
  ⟨_root_.Matrix.controllabilityRank (indicatorMatrix D K) B, indicatorMatrix D K,
    indicatorMatrix_mem_structuredMatrices D K, rfl⟩

/-- The generic controllability rank `d_gen(D, L; K)` of `(D, L)` over a field `K`, defined as the
maximum of `_root_.Matrix.controllabilityRank A (leaderInputMatrix K L)` over
`structuredMatrices D K`. -/
@[expose] noncomputable def genericControllabilityRank (D : Digraph V) (K : Type*) [Field K]
    (L : Finset V) : ℕ :=
  sSup ((fun A ↦ _root_.Matrix.controllabilityRank A (leaderInputMatrix K L)) ''
    structuredMatrices D K)

/-- Definitional unfolding of `PaperLib.Digraph.genericControllabilityRank`. -/
theorem genericControllabilityRank_def (D : Digraph V) (K : Type*) [Field K] (L : Finset V) :
    genericControllabilityRank D K L =
      sSup ((fun A ↦ _root_.Matrix.controllabilityRank A (leaderInputMatrix K L)) ''
        structuredMatrices D K) := rfl

/-- Every structured realization `A ∈ structuredMatrices D K` has controllability rank at most
`genericControllabilityRank D K L`. -/
theorem controllabilityRank_le_genericControllabilityRank {D : Digraph V} {K : Type*} [Field K]
    {L : Finset V} {A : Matrix V V K} (hA : A ∈ structuredMatrices D K) :
    _root_.Matrix.controllabilityRank A (leaderInputMatrix K L) ≤
      genericControllabilityRank D K L :=
  le_csSup (bddAbove_image_controllabilityRank_structuredMatrices D K (leaderInputMatrix K L))
    ⟨A, hA, rfl⟩

/-- Some structured realization `A ∈ structuredMatrices D K` attains
`genericControllabilityRank D K L`. -/
theorem exists_mem_structuredMatrices_controllabilityRank_eq (D : Digraph V) (K : Type*) [Field K]
    (L : Finset V) :
    ∃ A ∈ structuredMatrices D K,
      _root_.Matrix.controllabilityRank A (leaderInputMatrix K L) =
        genericControllabilityRank D K L := by
  rcases Nat.sSup_mem
    (nonempty_image_controllabilityRank_structuredMatrices D K (leaderInputMatrix K L))
    (bddAbove_image_controllabilityRank_structuredMatrices D K (leaderInputMatrix K L)) with
    ⟨A, hA, hEq⟩
  exact ⟨A, hA, hEq⟩

/-- Upper-bound characterization of `genericControllabilityRank D K L`. -/
theorem genericControllabilityRank_le_iff {D : Digraph V} {K : Type*} [Field K] {L : Finset V}
    {m : ℕ} :
    genericControllabilityRank D K L ≤ m ↔
      ∀ A ∈ structuredMatrices D K,
        _root_.Matrix.controllabilityRank A (leaderInputMatrix K L) ≤ m := by
  rw [genericControllabilityRank_def, csSup_le_iff
    (bddAbove_image_controllabilityRank_structuredMatrices D K (leaderInputMatrix K L))
    (nonempty_image_controllabilityRank_structuredMatrices D K (leaderInputMatrix K L))]
  simp

/-- The generic controllability rank is bounded above by the state dimension `Fintype.card V`. -/
theorem genericControllabilityRank_le_card (D : Digraph V) (K : Type*) [Field K] (L : Finset V) :
    genericControllabilityRank D K L ≤ Fintype.card V :=
  genericControllabilityRank_le_iff.mpr fun A _ ↦ _root_.Matrix.controllabilityRank_le A _

/-- Monotonicity of `genericControllabilityRank D K L` in the leader set `L`. -/
theorem genericControllabilityRank_mono (D : Digraph V) (K : Type*) [Field K] {L₁ L₂ : Finset V}
    (hL : L₁ ⊆ L₂) :
    genericControllabilityRank D K L₁ ≤ genericControllabilityRank D K L₂ :=
  genericControllabilityRank_le_iff.mpr fun A hA ↦
    (controllabilityRank_leaderInputMatrix_mono A hL).trans
      (controllabilityRank_le_genericControllabilityRank hA)

/-- With an empty leader set, the generic controllability rank is `0`. -/
@[simp] theorem genericControllabilityRank_empty (D : Digraph V) (K : Type*) [Field K] :
    genericControllabilityRank D K ∅ = 0 :=
  Nat.eq_zero_of_le_zero <| genericControllabilityRank_le_iff.mpr fun _ _ ↦ by simp

/-- The Commault–Dion fixed controllable subspace `R_fix(D, L; K)`, defined as the intersection of
`_root_.Matrix.controllabilitySubspace A (leaderInputMatrix K L)` over all realizations
`A ∈ structuredMatrices D K` achieving `genericControllabilityRank D K L`. -/
@[expose] noncomputable def fixedControllableSubspace (D : Digraph V) (K : Type*) [Field K]
    (L : Finset V) : Submodule K (V → K) :=
  ⨅ (A : Matrix V V K) (_ : A ∈ structuredMatrices D K)
    (_ : _root_.Matrix.controllabilityRank A (leaderInputMatrix K L) =
      genericControllabilityRank D K L),
    _root_.Matrix.controllabilitySubspace A (leaderInputMatrix K L)

/-- Definitional unfolding of `PaperLib.Digraph.fixedControllableSubspace`. -/
theorem fixedControllableSubspace_def (D : Digraph V) (K : Type*) [Field K] (L : Finset V) :
    fixedControllableSubspace D K L =
      ⨅ (A : Matrix V V K) (_ : A ∈ structuredMatrices D K)
        (_ : _root_.Matrix.controllabilityRank A (leaderInputMatrix K L) =
          genericControllabilityRank D K L),
        _root_.Matrix.controllabilitySubspace A (leaderInputMatrix K L) := rfl

/-- Membership characterization for `PaperLib.Digraph.fixedControllableSubspace`. -/
@[grind =] theorem mem_fixedControllableSubspace_iff {D : Digraph V} {K : Type*} [Field K]
    {L : Finset V} {x : V → K} :
    x ∈ fixedControllableSubspace D K L ↔
      ∀ A ∈ structuredMatrices D K,
        _root_.Matrix.controllabilityRank A (leaderInputMatrix K L) =
          genericControllabilityRank D K L →
        x ∈ _root_.Matrix.controllabilitySubspace A (leaderInputMatrix K L) := by
  simp [fixedControllableSubspace]

/-- Every generically maximizing realization contains `fixedControllableSubspace D K L` in its
controllability subspace. -/
theorem fixedControllableSubspace_le_of_controllabilityRank_eq {D : Digraph V} {K : Type*}
    [Field K] {L : Finset V} {A : Matrix V V K} (hA : A ∈ structuredMatrices D K)
    (hrank : _root_.Matrix.controllabilityRank A (leaderInputMatrix K L) =
      genericControllabilityRank D K L) :
    fixedControllableSubspace D K L ≤
      _root_.Matrix.controllabilitySubspace A (leaderInputMatrix K L) :=
  fun _ hx ↦ mem_fixedControllableSubspace_iff.mp hx A hA hrank

/-- The dimension of `fixedControllableSubspace D K L` is at most
`genericControllabilityRank D K L`. -/
theorem finrank_fixedControllableSubspace_le_genericControllabilityRank (D : Digraph V)
    (K : Type*) [Field K] (L : Finset V) :
    Module.finrank K (fixedControllableSubspace D K L) ≤
      genericControllabilityRank D K L := by
  obtain ⟨A, hA, hrank⟩ := exists_mem_structuredMatrices_controllabilityRank_eq D K L
  exact (Submodule.finrank_mono (fixedControllableSubspace_le_of_controllabilityRank_eq hA hrank))
    |>.trans_eq ((_root_.Matrix.controllabilityRank_def A _).symm.trans hrank)

/-- A vertex `k : V` is a fixed node of `(D, L)` over `K` if its standard coordinate vector
`Pi.single k 1` belongs to `fixedControllableSubspace D K L`. -/
@[expose] def IsFixedNode (D : Digraph V) (K : Type*) [Field K] (L : Finset V) (k : V) : Prop :=
  Pi.single k (1 : K) ∈ fixedControllableSubspace D K L

/-- Definitional unfolding of `PaperLib.Digraph.IsFixedNode`. -/
theorem isFixedNode_def (D : Digraph V) (K : Type*) [Field K] (L : Finset V) (k : V) :
    IsFixedNode D K L k = (Pi.single k (1 : K) ∈ fixedControllableSubspace D K L) := rfl

/-- Subspace-membership form of `PaperLib.Digraph.IsFixedNode`. -/
theorem isFixedNode_iff_mem_fixedControllableSubspace {D : Digraph V} {K : Type*} [Field K]
    {L : Finset V} {k : V} :
    IsFixedNode D K L k ↔ Pi.single k (1 : K) ∈ fixedControllableSubspace D K L := Iff.rfl

/-- Realization-wise characterization of `PaperLib.Digraph.IsFixedNode`. -/
@[grind =] theorem isFixedNode_iff {D : Digraph V} {K : Type*} [Field K] {L : Finset V} {k : V} :
    IsFixedNode D K L k ↔
      ∀ A ∈ structuredMatrices D K,
        _root_.Matrix.controllabilityRank A (leaderInputMatrix K L) =
          genericControllabilityRank D K L →
        Pi.single k (1 : K) ∈ _root_.Matrix.controllabilitySubspace A (leaderInputMatrix K L) :=
  mem_fixedControllableSubspace_iff

end GenericRankAndFixedSubspace

section ZariskiJointGenericity
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma map_controllabilityMatrix {W R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (M : Matrix V V R) (N : Matrix V W R) :
    (_root_.Matrix.controllabilityMatrix M N).map φ =
      _root_.Matrix.controllabilityMatrix (M.map φ) (N.map φ) := by
  ext i p
  simp only [_root_.Matrix.map_apply, _root_.Matrix.controllabilityMatrix_apply]
  have hpow : (M ^ (p.1 : ℕ)).map φ = (M.map φ) ^ (p.1 : ℕ) := by
    simpa only [RingHom.mapMatrix_apply] using map_pow (RingHom.mapMatrix φ) M (p.1 : ℕ)
  simp [_root_.Matrix.mul_apply, map_sum, map_mul, ← hpow]

private theorem exists_mem_structuredMatrices_forall_controllabilityRank_ge_of_family_support_le
    (D : Digraph V) (K : Type*) [Field K] [Infinite K] {ι : Type*} [Finite ι]
    {U : ι → Type*} [∀ i, Fintype (U i)] (A₀ : ι → Matrix V V K)
    (hsupp : ∀ i u v, A₀ i u v ≠ 0 → D.Adj v u) (B : ∀ i, Matrix V (U i) K) :
    ∃ A ∈ structuredMatrices D K, ∀ i : ι,
      _root_.Matrix.controllabilityRank (A₀ i) (B i) ≤
        _root_.Matrix.controllabilityRank A (B i) := by
  classical
  cases nonempty_fintype ι
  let σ : Type _ := {p : V × V // D.Adj p.2 p.1}
  let Apoly : Matrix V V (MvPolynomial σ K) :=
    _root_.Matrix.of fun u v ↦ if h : D.Adj v u then MvPolynomial.X ⟨(u, v), h⟩ else 0
  have heval_eq (M : Matrix V V K) (hM : ∀ u v, M u v ≠ 0 → D.Adj v u) :
      Apoly.map (MvPolynomial.eval fun e : σ ↦ M e.val.1 e.val.2) = M := by
    ext u v
    simp only [Apoly, _root_.Matrix.map_apply, _root_.Matrix.of_apply]
    by_cases h : D.Adj v u
    · simp [h]
    · simp only [h, ↓reduceDIte, map_zero]
      symm; by_contra hne; exact h (hM u v hne)
  let r : ι → ℕ := fun i ↦ _root_.Matrix.controllabilityRank (A₀ i) (B i)
  have hminor : ∀ i : ι, ∃ (ρ : Fin (r i) ↪ V) (γ : Fin (r i) ↪ Fin (Fintype.card V) × U i),
      ((_root_.Matrix.controllabilityMatrix (A₀ i) (B i)).submatrix ρ γ).det ≠ 0 := fun i ↦
    _root_.Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp
      (le_of_eq (_root_.Matrix.controllabilityRank_eq_rank (A₀ i) (B i)))
  choose ρ γ hdet using hminor
  let P : ι → MvPolynomial σ K := fun i ↦
    ((_root_.Matrix.controllabilityMatrix Apoly ((B i).map MvPolynomial.C)).submatrix
      (ρ i) (γ i)).det
  have hP_eval (i : ι) (w : σ → K) :
      MvPolynomial.eval w (P i) =
        ((_root_.Matrix.controllabilityMatrix (Apoly.map (MvPolynomial.eval w)) (B i)).submatrix
          (ρ i) (γ i)).det := by
    have hBmap : ((B i).map MvPolynomial.C).map (MvPolynomial.eval w) = B i := by ext; simp
    dsimp only [P]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, ← _root_.Matrix.submatrix_map,
      map_controllabilityMatrix, hBmap]
  have hP_ne (i : ι) : P i ≠ 0 := fun hzero ↦ by
    have hev := hP_eval i (fun e : σ ↦ A₀ i e.val.1 e.val.2)
    rw [hzero, map_zero, heval_eq (A₀ i) (hsupp i)] at hev
    exact hdet i hev.symm
  let F : MvPolynomial σ K := (∏ e : σ, MvPolynomial.X e) * (∏ i : ι, P i)
  have hF_ne : F ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun e _ ↦ MvPolynomial.X_ne_zero e)
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hP_ne i)
  have hex_w : ∃ w : σ → K, MvPolynomial.eval w F ≠ 0 := by
    by_contra hall; push Not at hall
    exact hF_ne (MvPolynomial.funext fun w ↦ by simp [hall w])
  obtain ⟨w, hw⟩ := hex_w
  rw [map_mul, map_prod, map_prod] at hw
  have hwX : ∀ e : σ, w e ≠ 0 := fun e ↦ by
    simpa using (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hw)) e (Finset.mem_univ e)
  have hwP : ∀ i : ι, MvPolynomial.eval w (P i) ≠ 0 := fun i ↦
    (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hw)) i (Finset.mem_univ i)
  let A : Matrix V V K := Apoly.map (MvPolynomial.eval w)
  have hA_mem : A ∈ structuredMatrices D K := fun u v ↦ by
    simp only [A, Apoly, _root_.Matrix.map_apply, _root_.Matrix.of_apply]
    by_cases h : D.Adj v u
    · simp [h, hwX ⟨(u, v), h⟩]
    · simp [h]
  refine ⟨A, hA_mem, fun i ↦ ?_⟩
  rw [_root_.Matrix.controllabilityRank_eq_rank A (B i)]
  exact _root_.Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨ρ i, γ i, hP_eval i w ▸ hwP i⟩

/-- **Zariski joint genericity of structured controllability ranks.** Over an infinite field `K`,
for any finite family of input matrices `B i` (`i : ι`), there exists a single structured matrix
`A ∈ structuredMatrices D K` that simultaneously maximizes
`_root_.Matrix.controllabilityRank A (B i)` across `structuredMatrices D K` for all `i : ι`. -/
theorem exists_mem_structuredMatrices_forall_controllabilityRank_ge (D : Digraph V) (K : Type*)
    [Field K] [Infinite K] {ι : Type*} [Finite ι] {U : ι → Type*} [∀ i, Fintype (U i)]
    (B : ∀ i, Matrix V (U i) K) :
    ∃ A ∈ structuredMatrices D K, ∀ i : ι, ∀ A' ∈ structuredMatrices D K,
      _root_.Matrix.controllabilityRank A' (B i) ≤ _root_.Matrix.controllabilityRank A (B i) := by
  have hex : ∀ i : ι, ∃ Aᵢ ∈ structuredMatrices D K,
      _root_.Matrix.controllabilityRank Aᵢ (B i) =
        sSup ((fun A' ↦ _root_.Matrix.controllabilityRank A' (B i)) ''
          structuredMatrices D K) := by
    intro i
    rcases Nat.sSup_mem (nonempty_image_controllabilityRank_structuredMatrices D K (B i))
      (bddAbove_image_controllabilityRank_structuredMatrices D K (B i)) with ⟨Aᵢ, hAᵢ, hEq⟩
    exact ⟨Aᵢ, hAᵢ, hEq⟩
  choose A₀ hA₀ hEq using hex
  obtain ⟨A, hA, hge⟩ :=
    exists_mem_structuredMatrices_forall_controllabilityRank_ge_of_family_support_le D K A₀
      (fun i u v huv ↦ (hA₀ i u v).mp huv) B
  refine ⟨A, hA, fun i A' hA' ↦ ?_⟩
  have hle_sup : _root_.Matrix.controllabilityRank A' (B i) ≤
      sSup ((fun M ↦ _root_.Matrix.controllabilityRank M (B i)) '' structuredMatrices D K) :=
    le_csSup (bddAbove_image_controllabilityRank_structuredMatrices D K (B i)) ⟨A', hA', rfl⟩
  exact (hle_sup.trans_eq (hEq i).symm).trans (hge i)

/-- `sSup` formulation of Zariski joint genericity: over an infinite field `K`, a single
realization `A ∈ structuredMatrices D K` simultaneously attains the `sSup` controllability rank
for every input matrix in a finite family `B : ∀ i : ι, Matrix V (U i) K`. -/
theorem exists_mem_structuredMatrices_forall_controllabilityRank_eq_sSup (D : Digraph V)
    (K : Type*) [Field K] [Infinite K] {ι : Type*} [Finite ι] {U : ι → Type*}
    [∀ i, Fintype (U i)] (B : ∀ i, Matrix V (U i) K) :
    ∃ A ∈ structuredMatrices D K, ∀ i : ι,
      _root_.Matrix.controllabilityRank A (B i) =
        sSup ((fun A' ↦ _root_.Matrix.controllabilityRank A' (B i)) ''
          structuredMatrices D K) := by
  obtain ⟨A, hA, hmax⟩ := exists_mem_structuredMatrices_forall_controllabilityRank_ge D K B
  refine ⟨A, hA, fun i ↦ le_antisymm ?_ ?_⟩
  · exact le_csSup (bddAbove_image_controllabilityRank_structuredMatrices D K (B i)) ⟨A, hA, rfl⟩
  · rw [csSup_le_iff (bddAbove_image_controllabilityRank_structuredMatrices D K (B i))
      (nonempty_image_controllabilityRank_structuredMatrices D K (B i))]
    rintro _ ⟨A', hA', rfl⟩; exact hmax i A' hA'

/-- **Zariski-density rank lifting.** Over an infinite field `K`, if `A₀ : Matrix V V K` has
support contained in `D` (`A₀ u v ≠ 0 → D.Adj v u`), then for any finite-column input matrix `B`
there exists `A ∈ structuredMatrices D K` with
`_root_.Matrix.controllabilityRank A₀ B ≤ _root_.Matrix.controllabilityRank A B`. -/
theorem exists_mem_structuredMatrices_controllabilityRank_ge_of_support_le (D : Digraph V)
    (K : Type*) [Field K] [Infinite K] {A₀ : Matrix V V K}
    (hsupp : ∀ u v, A₀ u v ≠ 0 → D.Adj v u) {U : Type*} [Fintype U] (B : Matrix V U K) :
    ∃ A ∈ structuredMatrices D K,
      _root_.Matrix.controllabilityRank A₀ B ≤ _root_.Matrix.controllabilityRank A B := by
  obtain ⟨A, hA, hge⟩ :=
    exists_mem_structuredMatrices_forall_controllabilityRank_ge_of_family_support_le D K
      (fun _ : Unit ↦ A₀) (fun _ ↦ hsupp) (fun _ ↦ B)
  exact ⟨A, hA, hge ()⟩

/-- Over an infinite field `K`, every matrix `A₀` whose support is contained in `D` satisfies
`_root_.Matrix.controllabilityRank A₀ (leaderInputMatrix K L) ≤ genericControllabilityRank D K L`.
-/
theorem controllabilityRank_le_genericControllabilityRank_of_support_le (D : Digraph V)
    (K : Type*) [Field K] [Infinite K] {A₀ : Matrix V V K}
    (hsupp : ∀ u v, A₀ u v ≠ 0 → D.Adj v u) (L : Finset V) :
    _root_.Matrix.controllabilityRank A₀ (leaderInputMatrix K L) ≤
      genericControllabilityRank D K L := by
  obtain ⟨A, hA, hle⟩ :=
    exists_mem_structuredMatrices_controllabilityRank_ge_of_support_le D K hsupp
      (leaderInputMatrix K L)
  exact hle.trans (controllabilityRank_le_genericControllabilityRank hA)

end ZariskiJointGenericity

section CommaultDionTheorem
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every leader vertex `k ∈ L` has `Pi.single k 1` in the controllability subspace of
`(A, leaderInputMatrix R L)` for every `A : Matrix V V R`. -/
theorem single_mem_controllabilitySubspace_leaderInputMatrix_of_mem {R : Type*} [CommRing R]
    (A : Matrix V V R) {L : Finset V} {k : V} (hk : k ∈ L) :
    Pi.single k (1 : R) ∈ _root_.Matrix.controllabilitySubspace A (leaderInputMatrix R L) := by
  rw [_root_.Matrix.controllabilitySubspace_eq_reachableSubmodule,
    ← leaderInputMatrix_mulVec_single hk]
  exact _root_.Matrix.mulVec_mem_reachableSubmodule A (leaderInputMatrix R L) _

/-- **Leader fixedness.** Over any field `K`, every leader vertex `k ∈ L` is a fixed node of
`(D, L)`. -/
theorem isFixedNode_of_mem (D : Digraph V) (K : Type*) [Field K] {L : Finset V} {k : V}
    (hk : k ∈ L) : IsFixedNode D K L k :=
  isFixedNode_iff.mpr fun A _ _ ↦ single_mem_controllabilitySubspace_leaderInputMatrix_of_mem A hk

/-- **Walk-reachability necessity for controllability coordinates.** Over any commutative ring `R`,
if vertex `k` is not reachable from `L` in `D` along any directed walk, and `A : Matrix V V R` has
support contained in `D` (`A u v ≠ 0 → D.Adj v u`), then every vector
`x ∈ _root_.Matrix.controllabilitySubspace A (leaderInputMatrix R L)` satisfies `x k = 0`. -/
theorem apply_eq_zero_of_mem_controllabilitySubspace_of_support_le_of_not_reflTransGen
    (D : Digraph V) {R : Type*} [CommRing R] {L : Finset V} {k : V}
    (hreach : ¬ ∃ ℓ ∈ L, Relation.ReflTransGen D.Adj ℓ k) {A : Matrix V V R}
    (hsupp : ∀ u v, A u v ≠ 0 → D.Adj v u) {x : V → R}
    (hx : x ∈ _root_.Matrix.controllabilitySubspace A (leaderInputMatrix R L)) : x k = 0 := by
  let U : Submodule R (V → R) :=
    { carrier := {y : V → R | ∀ v : V, (¬ ∃ ℓ ∈ L, Relation.ReflTransGen D.Adj ℓ v) → y v = 0}
      add_mem' := fun ha hb v hv ↦ by simp [ha v hv, hb v hv]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun c _ ha v hv ↦ by simp [ha v hv] }
  suffices hle : _root_.Matrix.controllabilitySubspace A (leaderInputMatrix R L) ≤ U from
    hle hx k hreach
  rw [_root_.Matrix.controllabilitySubspace_eq_reachableSubmodule,
    _root_.Matrix.reachableSubmodule_def]
  refine iSup_le fun t ↦ ?_
  rintro _ ⟨u, rfl⟩
  change ∀ v : V, (¬ ∃ ℓ ∈ L, Relation.ReflTransGen D.Adj ℓ v) →
    ((A ^ t * leaderInputMatrix R L) *ᵥ u) v = 0
  induction t with
  | zero =>
    intro v hv
    simp only [pow_zero, _root_.Matrix.one_mul, _root_.Matrix.mulVec, dotProduct,
      leaderInputMatrix_apply]
    refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
    have hne : v ≠ ℓ.val := fun heq ↦ hv ⟨ℓ.val, ℓ.property, heq ▸ .refl⟩
    simp [hne]
  | succ t ih =>
    intro v hv
    have hstep : (A ^ (t + 1) * leaderInputMatrix R L) *ᵥ u =
        A *ᵥ ((A ^ t * leaderInputMatrix R L) *ᵥ u) := by
      rw [pow_succ', _root_.Matrix.mul_assoc, _root_.Matrix.mulVec_mulVec]
    rw [hstep, _root_.Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hAvw : A v w = 0
    · simp [hAvw]
    · have hw : ¬ ∃ ℓ ∈ L, Relation.ReflTransGen D.Adj ℓ w := fun ⟨ℓ, hℓ, hℓw⟩ ↦
        hv ⟨ℓ, hℓ, hℓw.tail (hsupp v w hAvw)⟩
      simp [ih w hw]

/-- **Walk-reachability necessity on structured realizations.** Over any field `K`, if `k` is not
reachable from `L` in `D`, then every `A ∈ structuredMatrices D K` and every
`x ∈ _root_.Matrix.controllabilitySubspace A (leaderInputMatrix K L)` satisfy `x k = 0`. -/
theorem apply_eq_zero_of_mem_controllabilitySubspace_of_not_reflTransGen (D : Digraph V)
    (K : Type*) [Field K] {L : Finset V} {k : V}
    (hreach : ¬ ∃ ℓ ∈ L, Relation.ReflTransGen D.Adj ℓ k) {A : Matrix V V K}
    (hA : A ∈ structuredMatrices D K) {x : V → K}
    (hx : x ∈ _root_.Matrix.controllabilitySubspace A (leaderInputMatrix K L)) : x k = 0 :=
  apply_eq_zero_of_mem_controllabilitySubspace_of_support_le_of_not_reflTransGen D hreach
    (fun u v huv ↦ (hA u v).mp huv) hx

/-- **Unreachable vertices are never fixed nodes.** Over any field `K`, if `k` is not reachable
from `L` in `D`, then `¬ IsFixedNode D K L k`. -/
theorem not_isFixedNode_of_not_reflTransGen (D : Digraph V) (K : Type*) [Field K] {L : Finset V}
    {k : V} (hreach : ¬ ∃ ℓ ∈ L, Relation.ReflTransGen D.Adj ℓ k) :
    ¬ IsFixedNode D K L k := fun hfix ↦ by
  obtain ⟨A, hA, hrank⟩ := exists_mem_structuredMatrices_controllabilityRank_eq D K L
  have hzero := apply_eq_zero_of_mem_controllabilitySubspace_of_not_reflTransGen D K hreach hA
    (isFixedNode_iff.mp hfix A hA hrank)
  simp at hzero

/-- Every fixed node `k` of `(D, L)` over a field `K` is reachable along a directed walk from some
leader `ℓ ∈ L`. -/
theorem IsFixedNode.exists_mem_reflTransGen {D : Digraph V} {K : Type*} [Field K] {L : Finset V}
    {k : V} (hk : IsFixedNode D K L k) :
    ∃ ℓ ∈ L, Relation.ReflTransGen D.Adj ℓ k := by
  by_contra hreach; exact not_isFixedNode_of_not_reflTransGen D K hreach hk

private def LeaderInsertCol (L : Finset V) (k : V) : Bool → Type _
  | false => ↥L
  | true => ↥(insert k L)

private instance instFintypeLeaderInsertCol (L : Finset V) (k : V) (b : Bool) :
    Fintype (LeaderInsertCol L k b) := by
  cases b <;> dsimp [LeaderInsertCol] <;> infer_instance

/-- **Commault–Dion Fixed-Node Augmentation Theorem (leader-insertion form).** Over an infinite
field `K`, a vertex `k : V` is a fixed node of `(D, L)` if and only if adjoining `k` to the leader
set `L` leaves the generic controllability rank unchanged:
`genericControllabilityRank D K (insert k L) = genericControllabilityRank D K L`. -/
theorem isFixedNode_iff_genericControllabilityRank_insert_eq (D : Digraph V) (K : Type*)
    [Field K] [Infinite K] (L : Finset V) (k : V) :
    IsFixedNode D K L k ↔
      genericControllabilityRank D K (insert k L) = genericControllabilityRank D K L := by
  constructor
  · intro hfix
    let Bfam : ∀ b : Bool, Matrix V (LeaderInsertCol L k b) K
      | false => leaderInputMatrix K L
      | true => leaderInputMatrix K (insert k L)
    obtain ⟨A, hA, hEq⟩ :=
      exists_mem_structuredMatrices_forall_controllabilityRank_eq_sSup D K
        (U := LeaderInsertCol L k) Bfam
    have hAL : _root_.Matrix.controllabilityRank A (leaderInputMatrix K L) =
        genericControllabilityRank D K L := hEq false
    have hAins : _root_.Matrix.controllabilityRank A (leaderInputMatrix K (insert k L)) =
        genericControllabilityRank D K (insert k L) := hEq true
    have hmem : Pi.single k (1 : K) ∈
        _root_.Matrix.controllabilitySubspace A (leaderInputMatrix K L) :=
      isFixedNode_iff.mp hfix A hA hAL
    have hrank_eq : _root_.Matrix.controllabilityRank A (leaderInputMatrix K (insert k L)) =
        _root_.Matrix.controllabilityRank A (leaderInputMatrix K L) :=
      (single_mem_controllabilitySubspace_leaderInputMatrix_iff_rank_insert_eq A L k).mp hmem
    rw [← hAins, hrank_eq, hAL]
  · intro hgen
    refine isFixedNode_iff.mpr fun A hA hAL ↦ ?_
    have hle₁ := controllabilityRank_leaderInputMatrix_mono A (Finset.subset_insert k L)
    have hle₂ := controllabilityRank_le_genericControllabilityRank (L := insert k L) hA
    exact (single_mem_controllabilitySubspace_leaderInputMatrix_iff_rank_insert_eq A L k).mpr
      (by omega)

/-- **Commault–Dion Fixed-Node Augmentation Theorem (column-append form).** Over an infinite field
`K`, `k` is a fixed node of `(D, L)` if and only if appending `replicateCol Unit (Pi.single k 1)`
to `leaderInputMatrix K L` leaves the maximum structured controllability rank equal to
`genericControllabilityRank D K L`. -/
theorem isFixedNode_iff_sSup_controllabilityRank_fromCols_eq (D : Digraph V) (K : Type*)
    [Field K] [Infinite K] (L : Finset V) (k : V) :
    IsFixedNode D K L k ↔
      sSup ((fun A ↦ _root_.Matrix.controllabilityRank A
        (_root_.Matrix.fromCols (leaderInputMatrix K L)
          (_root_.Matrix.replicateCol Unit (Pi.single k 1)))) ''
          structuredMatrices D K) = genericControllabilityRank D K L := by
  have himg :
      ((fun A ↦ _root_.Matrix.controllabilityRank A
        (_root_.Matrix.fromCols (leaderInputMatrix K L)
          (_root_.Matrix.replicateCol Unit (Pi.single k 1)))) ''
          structuredMatrices D K) =
      ((fun A ↦ _root_.Matrix.controllabilityRank A (leaderInputMatrix K (insert k L))) ''
        structuredMatrices D K) := by
    ext r; simp only [Set.mem_image]
    refine ⟨fun ⟨A, hA, hr⟩ ↦ ⟨A, hA, ?_⟩, fun ⟨A, hA, hr⟩ ↦ ⟨A, hA, ?_⟩⟩
    · rwa [controllabilityRank_leaderInputMatrix_insert]
    · rwa [← controllabilityRank_leaderInputMatrix_insert]
  rw [himg, ← genericControllabilityRank_def]
  exact isFixedNode_iff_genericControllabilityRank_insert_eq D K L k

end CommaultDionTheorem

section FinThreeWitness

/-- The `3`-vertex bidirectional path (star) digraph `0 ↔ 1 ↔ 2` on `Fin 3`, with directed arcs
`(0, 1)`, `(1, 0)`, `(1, 2)`, and `(2, 1)`. -/
@[expose] def bidirStarFinThree : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)

/-- Definitional unfolding of `PaperLib.Digraph.bidirStarFinThree`. -/
theorem bidirStarFinThree_def :
    bidirStarFinThree =
      ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)⟩ := rfl

/-- Adjacency characterization for `PaperLib.Digraph.bidirStarFinThree`. -/
@[simp, grind =] theorem bidirStarFinThree_adj (u v : Fin 3) :
    bidirStarFinThree.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := Iff.rfl

/-- Decidability of adjacency in `PaperLib.Digraph.bidirStarFinThree`. -/
instance instDecidableRelBidirStarFinThreeAdj : DecidableRel bidirStarFinThree.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)))

/-- `bidirStarFinThree` is influenceable from the center leader `{1}`. -/
theorem bidirStarFinThree_isInfluenceable : IsInfluenceable bidirStarFinThree {1} := fun v ↦ by
  refine ⟨1, Finset.mem_singleton_self 1, ?_⟩
  fin_cases v
  · exact .single (by decide)
  · exact .refl
  · exact .single (by decide)

private lemma mulVec_single_one_apply {K : Type*} [Field K] (A : Matrix (Fin 3) (Fin 3) K)
    (i : Fin 3) : (A *ᵥ Pi.single 1 (1 : K)) i = A i 1 := by
  simp [_root_.Matrix.mulVec_single]

private lemma exists_ne_zero_ne_one (K : Type*) [Field K] [Infinite K] :
    ∃ c : K, c ≠ 0 ∧ c ≠ 1 := by
  classical
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  exact ⟨c, fun h ↦ hc (by simp [h]), fun h ↦ hc (by simp [h])⟩

private theorem bidirStarFinThree_controllabilitySubspace_eq {K : Type*} [Field K]
    {A : Matrix (Fin 3) (Fin 3) K} (hA : A ∈ structuredMatrices bidirStarFinThree K) :
    _root_.Matrix.controllabilitySubspace A (leaderInputMatrix K ({1} : Finset (Fin 3))) =
      Submodule.span K
        ({Pi.single 1 (1 : K), A *ᵥ Pi.single 1 (1 : K)} : Set (Fin 3 → K)) := by
  have hA00 : A 0 0 = 0 := not_not.mp ((hA 0 0).not.mpr (by decide))
  have hA02 : A 0 2 = 0 := not_not.mp ((hA 0 2).not.mpr (by decide))
  have hA11 : A 1 1 = 0 := not_not.mp ((hA 1 1).not.mpr (by decide))
  have hA20 : A 2 0 = 0 := not_not.mp ((hA 2 0).not.mpr (by decide))
  have hA22 : A 2 2 = 0 := not_not.mp ((hA 2 2).not.mpr (by decide))
  let b₁ : Fin 3 → K := Pi.single 1 1
  let b₂ : Fin 3 → K := A *ᵥ b₁
  let W : Submodule K (Fin 3 → K) := Submodule.span K ({b₁, b₂} : Set (Fin 3 → K))
  have hb₁_mem : b₁ ∈ _root_.Matrix.controllabilitySubspace A (leaderInputMatrix K {1}) :=
    single_mem_controllabilitySubspace_leaderInputMatrix_of_mem A (Finset.mem_singleton_self 1)
  have hb₂_mem : b₂ ∈ _root_.Matrix.controllabilitySubspace A (leaderInputMatrix K {1}) := by
    rw [_root_.Matrix.controllabilitySubspace_eq_reachableSubmodule] at hb₁_mem ⊢
    exact _root_.Matrix.map_mulVecLin_reachableSubmodule_le A _ ⟨b₁, hb₁_mem, rfl⟩
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · have hAb₁ : A *ᵥ b₁ ∈ W := Submodule.subset_span (by simp [b₂])
    have hAb₂ : A *ᵥ b₂ = (A 1 0 * A 0 1 + A 1 2 * A 2 1) • b₁ := by
      ext i
      rw [_root_.Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      simp only [b₂, b₁, mulVec_single_one_apply, Pi.smul_apply, smul_eq_mul, hA11, mul_zero,
        add_zero]
      fin_cases i <;> simp [hA00, hA02, hA20, hA22]
    have hinv : ∀ x ∈ W, A *ᵥ x ∈ W := fun x hx ↦
      Submodule.span_induction
        (p := fun y _ ↦ A *ᵥ y ∈ W)
        (fun y hy ↦ by
          rcases hy with rfl | rfl
          · exact hAb₁
          · rw [hAb₂]; exact Submodule.smul_mem W _ (Submodule.subset_span (by simp)))
        (by simp)
        (fun _ _ _ _ hy₁ hy₂ ↦ by rw [_root_.Matrix.mulVec_add]; exact add_mem hy₁ hy₂)
        (fun c _ _ hy ↦ by rw [_root_.Matrix.mulVec_smul]; exact Submodule.smul_mem W c hy)
        hx
    have hpow : ∀ t : ℕ, ∀ x ∈ W, (A ^ t) *ᵥ x ∈ W := fun t ↦ by
      induction t with
      | zero => intro x hx; simpa using hx
      | succ t ih =>
        intro x hx; rw [pow_succ', ← _root_.Matrix.mulVec_mulVec]; exact hinv _ (ih x hx)
    rw [_root_.Matrix.controllabilitySubspace_eq_reachableSubmodule,
      _root_.Matrix.reachableSubmodule_def]
    refine iSup_le fun t ↦ ?_
    rintro _ ⟨u, rfl⟩
    have hu : leaderInputMatrix K ({1} : Finset (Fin 3)) *ᵥ u ∈ W := by
      have hmem : leaderInputMatrix K ({1} : Finset (Fin 3)) *ᵥ u ∈
          LinearMap.range (leaderInputMatrix K ({1} : Finset (Fin 3))).mulVecLin := ⟨u, rfl⟩
      rw [range_mulVecLin_leaderInputMatrix] at hmem
      refine Submodule.span_mono ?_ hmem
      rintro _ ⟨v, hv, rfl⟩
      rw [Finset.mem_coe, Finset.mem_singleton] at hv
      subst hv; exact Set.mem_insert b₁ _
    change (A ^ t * leaderInputMatrix K ({1} : Finset (Fin 3))) *ᵥ u ∈ W
    rw [← _root_.Matrix.mulVec_mulVec]
    exact hpow t _ hu
  · rintro y (rfl | rfl); exacts [hb₁_mem, hb₂_mem]

private lemma mem_controllabilitySubspace_bidirStarFinThree_coords {K : Type*} [Field K]
    {A : Matrix (Fin 3) (Fin 3) K} (hA : A ∈ structuredMatrices bidirStarFinThree K)
    {x : Fin 3 → K}
    (hx : x ∈ _root_.Matrix.controllabilitySubspace A
      (leaderInputMatrix K ({1} : Finset (Fin 3)))) :
    ∃ c : K, c * A 0 1 = x 0 ∧ c * A 2 1 = x 2 := by
  rw [bidirStarFinThree_controllabilitySubspace_eq hA, Submodule.mem_span_pair] at hx
  rcases hx with ⟨_, c₂, hEq⟩
  refine ⟨c₂, ?_, ?_⟩
  · simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec_single_one_apply] using congrFun hEq 0
  · simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec_single_one_apply] using congrFun hEq 2

/-- Every structured realization `A ∈ structuredMatrices bidirStarFinThree K` over any field `K`
has controllability rank `2` from `{1}`. -/
theorem bidirStarFinThree_controllabilityRank {K : Type*} [Field K]
    {A : Matrix (Fin 3) (Fin 3) K} (hA : A ∈ structuredMatrices bidirStarFinThree K) :
    _root_.Matrix.controllabilityRank A (leaderInputMatrix K ({1} : Finset (Fin 3))) = 2 := by
  have hA01 : A 0 1 ≠ 0 := (hA 0 1).mpr (by decide)
  have hA11 : A 1 1 = 0 := not_not.mp ((hA 1 1).not.mpr (by decide))
  let b₁ : Fin 3 → K := Pi.single 1 1
  let b₂ : Fin 3 → K := A *ᵥ b₁
  rw [_root_.Matrix.controllabilityRank_def, bidirStarFinThree_controllabilitySubspace_eq hA]
  have hli : LinearIndependent K ![b₁, b₂] := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    have h1 := congrFun hc 1
    have h0 := congrFun hc 0
    simp only [Fin.sum_univ_two, _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, b₁, b₂, mulVec_single_one_apply]
      at h1 h0
    have hc0 : c 0 = 0 := by simpa [hA11] using h1
    have hc1 : c 1 = 0 := by
      have h0' : c 1 * A 0 1 = 0 := by simpa [hc0] using h0
      exact (mul_eq_zero.mp h0').resolve_right hA01
    fin_cases i; exacts [hc0, hc1]
  have hrange : Set.range ![b₁, b₂] = ({b₁, b₂} : Set (Fin 3 → K)) := by ext; simp [or_comm]
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]

/-- Over every field `K`, `genericControllabilityRank bidirStarFinThree K {1} = 2`. -/
@[simp] theorem bidirStarFinThree_genericControllabilityRank (K : Type*) [Field K] :
    genericControllabilityRank bidirStarFinThree K {1} = 2 := by
  obtain ⟨A, hA, hEq⟩ :=
    exists_mem_structuredMatrices_controllabilityRank_eq bidirStarFinThree K {1}
  rw [← hEq, bidirStarFinThree_controllabilityRank hA]

/-- Over every field `K`, the leader vertex `1` is a fixed node of `(bidirStarFinThree, {1})`. -/
theorem bidirStarFinThree_isFixedNode_one (K : Type*) [Field K] :
    IsFixedNode bidirStarFinThree K {1} 1 :=
  isFixedNode_of_mem bidirStarFinThree K (Finset.mem_singleton_self 1)

/-- Over every field `K`, vertex `0` is not a fixed node of `(bidirStarFinThree, {1})`. -/
theorem bidirStarFinThree_not_isFixedNode_zero (K : Type*) [Field K] :
    ¬ IsFixedNode bidirStarFinThree K {1} 0 := fun hfix ↦ by
  have hA := indicatorMatrix_mem_structuredMatrices bidirStarFinThree K
  have hmem := isFixedNode_iff.mp hfix _ hA
    (by rw [bidirStarFinThree_controllabilityRank hA, bidirStarFinThree_genericControllabilityRank])
  obtain ⟨c, hc0, hc2⟩ := mem_controllabilitySubspace_bidirStarFinThree_coords hA hmem
  have h01 : indicatorMatrix bidirStarFinThree K 0 1 = 1 :=
    indicatorMatrix_apply_of_adj bidirStarFinThree K (by decide)
  have h21 : indicatorMatrix bidirStarFinThree K 2 1 = 1 :=
    indicatorMatrix_apply_of_adj bidirStarFinThree K (by decide)
  rw [h01, mul_one] at hc0
  rw [h21, mul_one] at hc2
  exact one_ne_zero ((by simpa using hc0.symm : (1 : K) = c).trans (by simpa using hc2))

/-- Over every field `K`, vertex `2` is not a fixed node of `(bidirStarFinThree, {1})`. -/
theorem bidirStarFinThree_not_isFixedNode_two (K : Type*) [Field K] :
    ¬ IsFixedNode bidirStarFinThree K {1} 2 := fun hfix ↦ by
  have hA := indicatorMatrix_mem_structuredMatrices bidirStarFinThree K
  have hmem := isFixedNode_iff.mp hfix _ hA
    (by rw [bidirStarFinThree_controllabilityRank hA, bidirStarFinThree_genericControllabilityRank])
  obtain ⟨c, hc0, hc2⟩ := mem_controllabilitySubspace_bidirStarFinThree_coords hA hmem
  have h01 : indicatorMatrix bidirStarFinThree K 0 1 = 1 :=
    indicatorMatrix_apply_of_adj bidirStarFinThree K (by decide)
  have h21 : indicatorMatrix bidirStarFinThree K 2 1 = 1 :=
    indicatorMatrix_apply_of_adj bidirStarFinThree K (by decide)
  rw [h01, mul_one] at hc0
  rw [h21, mul_one] at hc2
  exact one_ne_zero ((by simpa using hc2.symm : (1 : K) = c).trans (by simpa using hc0))

/-- Over any infinite field `K`, the fixed controllable subspace of `(bidirStarFinThree, {1})` is
`Submodule.span K {Pi.single 1 1}` of dimension `1 < 2`. -/
theorem bidirStarFinThree_fixedControllableSubspace (K : Type*) [Field K] [Infinite K] :
    fixedControllableSubspace bidirStarFinThree K {1} =
      Submodule.span K ({Pi.single (1 : Fin 3) (1 : K)} : Set (Fin 3 → K)) := by
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    (bidirStarFinThree_isFixedNode_one K)))
  obtain ⟨c, hc0, hc1⟩ := exists_ne_zero_ne_one K
  let A₁ : Matrix (Fin 3) (Fin 3) K := indicatorMatrix bidirStarFinThree K
  let A₂ : Matrix (Fin 3) (Fin 3) K :=
    _root_.Matrix.of fun i j ↦
      if i = 2 ∧ j = 1 then c else if bidirStarFinThree.Adj j i then 1 else 0
  have hA₁ : A₁ ∈ structuredMatrices bidirStarFinThree K :=
    indicatorMatrix_mem_structuredMatrices bidirStarFinThree K
  have hA₂ : A₂ ∈ structuredMatrices bidirStarFinThree K := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [A₂, hc0]
  obtain ⟨b₁, hx0_1, hx2_1⟩ := mem_controllabilitySubspace_bidirStarFinThree_coords hA₁
    (mem_fixedControllableSubspace_iff.mp hx A₁ hA₁
      (by rw [bidirStarFinThree_controllabilityRank hA₁,
        bidirStarFinThree_genericControllabilityRank]))
  obtain ⟨b₂, hx0_2, hx2_2⟩ := mem_controllabilitySubspace_bidirStarFinThree_coords hA₂
    (mem_fixedControllableSubspace_iff.mp hx A₂ hA₂
      (by rw [bidirStarFinThree_controllabilityRank hA₂,
        bidirStarFinThree_genericControllabilityRank]))
  have hA₁01 : A₁ 0 1 = 1 := indicatorMatrix_apply_of_adj bidirStarFinThree K (by decide)
  have hA₁21 : A₁ 2 1 = 1 := indicatorMatrix_apply_of_adj bidirStarFinThree K (by decide)
  have hA₂01 : A₂ 0 1 = 1 := by simp [A₂]
  have hA₂21 : A₂ 2 1 = c := by simp [A₂]
  rw [hA₁01, mul_one] at hx0_1
  rw [hA₁21, mul_one] at hx2_1
  rw [hA₂01, mul_one] at hx0_2
  rw [hA₂21] at hx2_2
  have hrel : (c - 1) * x 0 = 0 := by
    have h12 : x 2 = x 0 := hx2_1.symm.trans hx0_1
    have h2c : x 0 * c = x 2 := by rwa [← hx0_2]
    rw [sub_mul, one_mul, mul_comm c (x 0), h2c, h12, sub_self]
  have hx0 : x 0 = 0 := (mul_eq_zero.mp hrel).resolve_left (sub_ne_zero.mpr hc1)
  have hx2 : x 2 = 0 := hx2_1.symm.trans (hx0_1.trans hx0)
  rw [Submodule.mem_span_singleton]
  refine ⟨x 1, ?_⟩
  ext i; fin_cases i <;> simp [hx0, hx2]

private theorem bidirStarFinThree_witness (K : Type*) [Field K] [Infinite K] :
    IsInfluenceable bidirStarFinThree {1} ∧
      genericControllabilityRank bidirStarFinThree K {1} = 2 ∧
      fixedControllableSubspace bidirStarFinThree K {1} =
        Submodule.span K ({Pi.single (1 : Fin 3) (1 : K)} : Set (Fin 3 → K)) ∧
      IsFixedNode bidirStarFinThree K {1} 1 ∧
      ¬ IsFixedNode bidirStarFinThree K {1} 0 ∧
      ¬ IsFixedNode bidirStarFinThree K {1} 2 :=
  ⟨bidirStarFinThree_isInfluenceable,
    bidirStarFinThree_genericControllabilityRank K,
    bidirStarFinThree_fixedControllableSubspace K,
    bidirStarFinThree_isFixedNode_one K,
    bidirStarFinThree_not_isFixedNode_zero K,
    bidirStarFinThree_not_isFixedNode_two K⟩

private theorem bidirStarFinThree_real_witness :
    IsInfluenceable bidirStarFinThree {1} ∧
      genericControllabilityRank bidirStarFinThree ℝ {1} = 2 ∧
      fixedControllableSubspace bidirStarFinThree ℝ {1} =
        Submodule.span ℝ ({Pi.single (1 : Fin 3) (1 : ℝ)} : Set (Fin 3 → ℝ)) ∧
      IsFixedNode bidirStarFinThree ℝ {1} 1 ∧
      ¬ IsFixedNode bidirStarFinThree ℝ {1} 0 ∧
      ¬ IsFixedNode bidirStarFinThree ℝ {1} 2 :=
  bidirStarFinThree_witness ℝ

end FinThreeWitness
end PaperLib.Digraph

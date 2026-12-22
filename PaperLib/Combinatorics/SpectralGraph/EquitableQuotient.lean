/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Topology.Instances.Matrix

import PaperLib.LinearAlgebra.Matrix.NonnegEquitable
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Equitable Graph Partitions, Quotient Spectral Reduction, and `2 × 2` Spectra

Equitable partitions of finite simple graphs and block-weighted adjacency matrices,
row-stochasticity of normalized partition-weighted matrices and quotients, spectral radius
preservation for nonnegative equitable quotients and diagonal scalings, upper semicontinuity
of `Matrix.realSpectralRadius`, and closed-form `2 × 2` characteristic polynomial and spectral
radius formulas, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Graph equitable partitions and weighted quotients (`PaperLib.SimpleGraph`)**:
  `PaperLib.SimpleGraph.partitionWeightMatrix`, `PaperLib.SimpleGraph.IsEquitablePartition`,
  `PaperLib.SimpleGraph.isEquitablePartition_iff`,
  `PaperLib.SimpleGraph.equitableQuotientCount`,
  `PaperLib.SimpleGraph.equitableQuotientMatrix`,
  `PaperLib.SimpleGraph.partitionWeightQuotient`,
  `PaperLib.SimpleGraph.partitionRowWeightSum`,
  `PaperLib.SimpleGraph.normalizedPartitionWeightMatrix`,
  `PaperLib.SimpleGraph.normalizedPartitionWeightQuotient`,
  `PaperLib.SimpleGraph.IsEquitablePartition.isEquitablePartition_adjMatrix`,
  `PaperLib.SimpleGraph.IsEquitablePartition.isEquitablePartition_partitionWeightMatrix`,
  `PaperLib.SimpleGraph.IsEquitablePartition.isEquitablePartition_normalizedPartitionWeightMatrix`,
  `PaperLib.SimpleGraph.IsEquitablePartition.sum_partitionWeightMatrix_row`,
  `PaperLib.SimpleGraph.IsEquitablePartition.sum_normalizedPartitionWeightMatrix_row`,
  `PaperLib.SimpleGraph.IsEquitablePartition.normalizedPartitionWeightMatrix_mem_rowStochastic`,
  `PaperLib.SimpleGraph.sum_normalizedPartitionWeightQuotient_row`,
  `PaperLib.SimpleGraph.normalizedPartitionWeightQuotient_mem_rowStochastic`, and
  `PaperLib.SimpleGraph.IsEquitablePartition.sum_inv_smul_partitionWeightMatrix_row`.
* **Quotient spectral radius reduction and `2 × 2` spectra (`PaperLib.Matrix`)**:
  `PaperLib.Matrix.isEquitablePartition_mul_diagonal`,
  `PaperLib.Matrix.realSpectralRadius_mul_comm`,
  `PaperLib.Matrix.realSpectralRadius_eq_quotient`,
  `PaperLib.Matrix.realSpectralRadius_mul_diagonal_eq_quotient`,
  `PaperLib.Matrix.eventually_realSpectralRadius_lt_of_tendsto`,
  `PaperLib.Matrix.twoByTwoSymm`, `PaperLib.Matrix.charpoly_twoByTwoSymm`,
  `PaperLib.Matrix.isRoot_charpoly_twoByTwoSymm_add`,
  `PaperLib.Matrix.isRoot_charpoly_twoByTwoSymm_sub`,
  `PaperLib.Matrix.charpoly_fin_two_of`, `PaperLib.Matrix.realSpectralRadius_fin_two`, and
  `PaperLib.Matrix.realSpectralRadius_of_fin_two`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2011,
  `doi:10.1007/978-1-4614-1939-6`.
* R. B. Bapat, *Graphs and Matrices*, Springer, 2010,
  `doi:10.1007/978-1-4471-6569-9`.
* C. D. Godsil, *Compact graphs and equitable partitions*, Linear Algebra Appl. **255** (1997),
  259–266, `doi:10.1016/s0024-3795(97)83595-1`.
* W. H. Haemers, *Interlacing eigenvalues and graphs*, Linear Algebra Appl. **226–228** (1995),
  593–616, `doi:10.1016/0024-3795(95)00199-2`.
* A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, SIAM, 1994,
  `doi:10.1137/1.9781611971262`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge Univ. Press, 2013,
  `doi:10.1017/cbo9781139020411`.
* Joshua W. Moore, Trevor C. Dale, Thomas E. Woolley, *Algebraic framework for determining
  laminar pattern bifurcations by lateral-inhibition in 2D and 3D bilayer geometries*,
  arXiv:2104.12142 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Topology
open scoped Matrix NNReal ENNReal

/-! ### 1. Equitable Graph Partitions and Weighted Quotient Matrices -/

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section PartitionWeights

variable {V ι : Type*}

/-- Partition-weighted adjacency matrix `W` of `G` with block weights `w : ι → ι → ℝ`. -/
@[expose] def partitionWeightMatrix (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (P : V → ι)
    (w : ι → ι → ℝ) : _root_.Matrix V V ℝ :=
  _root_.Matrix.of fun i j ↦ if G.Adj i j then w (P i) (P j) else 0

/-- Entrywise evaluation of `PaperLib.SimpleGraph.partitionWeightMatrix`. -/
@[simp, grind =]
theorem partitionWeightMatrix_apply (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (P : V → ι)
    (w : ι → ι → ℝ) (i j : V) :
    partitionWeightMatrix G P w i j = if G.Adj i j then w (P i) (P j) else 0 := rfl

/-- If the block weight matrix `w` is symmetric, then `partitionWeightMatrix G P w` is symmetric. -/
theorem isSymm_partitionWeightMatrix (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (P : V → ι)
    {w : ι → ι → ℝ} (hw : ∀ a b, w a b = w b a) :
    (partitionWeightMatrix G P w).IsSymm := by
  ext i j; simp only [_root_.Matrix.transpose_apply, partitionWeightMatrix_apply]
  by_cases hij : G.Adj i j
  · simp [hij, hij.symm, hw (P j) (P i)]
  · have hji : ¬ G.Adj j i := fun h ↦ hij h.symm; simp [hij, hji]

/-- If all block weights `w a b` are nonnegative, then `partitionWeightMatrix G P w` has
nonnegative entries. -/
theorem partitionWeightMatrix_nonneg (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (P : V → ι)
    {w : ι → ι → ℝ} (hw : ∀ a b, 0 ≤ w a b) (i j : V) :
    0 ≤ partitionWeightMatrix G P w i j := by
  rw [partitionWeightMatrix_apply]; split_ifs; exacts [hw (P i) (P j), le_rfl]

end PartitionWeights

section EquitableGraph

variable {V ι : Type*}

/-- A partition `P : V → ι` of `G` is **equitable** when any two vertices in the same part `a`
have the same number of neighbors in every part `b`. -/
@[expose] def IsEquitablePartition [Fintype V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq ι] (P : V → ι) : Prop :=
  ∀ a b : ι, ∀ u v : V, P u = a → P v = a →
    (Finset.univ.filter fun w ↦ G.Adj u w ∧ P w = b).card =
      (Finset.univ.filter fun w ↦ G.Adj v w ∧ P w = b).card

/-- Characterization of `PaperLib.SimpleGraph.IsEquitablePartition`. -/
theorem isEquitablePartition_iff [Fintype V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq ι] (P : V → ι) :
    IsEquitablePartition G P ↔
      ∀ a b : ι, ∀ u v : V, P u = a → P v = a →
        (Finset.univ.filter fun w ↦ G.Adj u w ∧ P w = b).card =
          (Finset.univ.filter fun w ↦ G.Adj v w ∧ P w = b).card :=
  Iff.rfl

/-- Quotient neighbor count `n_{a, b}` of a partition `P : V → ι` of `G`. -/
@[expose] noncomputable def equitableQuotientCount [Finite V] (G : _root_.SimpleGraph V)
    (P : V → ι) (a b : ι) : ℕ :=
  let _ : Fintype V := Fintype.ofFinite V
  (∑ u ∈ @Finset.filter V (fun u ↦ P u = a) (Classical.decPred _) Finset.univ,
    (@Finset.filter V (fun w ↦ G.Adj u w ∧ P w = b) (Classical.decPred _) Finset.univ).card) /
    (@Finset.filter V (fun u ↦ P u = a) (Classical.decPred _) Finset.univ).card

/-- For an equitable partition `P`, `equitableQuotientCount G P a b` equals the number of neighbors
in fiber `b` of any representative vertex `u` with `P u = a`. -/
theorem IsEquitablePartition.equitableQuotientCount_eq [Fintype V] {G : _root_.SimpleGraph V}
    [DecidableRel G.Adj] [DecidableEq ι] {P : V → ι} (hP : IsEquitablePartition G P)
    {a : ι} {u : V} (hu : P u = a) (b : ι) :
    equitableQuotientCount G P a b =
      (Finset.univ.filter fun w ↦ G.Adj u w ∧ P w = b).card := by
  let S : Finset V := Finset.univ.filter (fun x ↦ P x = a)
  have hsum : ∑ x ∈ S, (Finset.univ.filter fun w ↦ G.Adj x w ∧ P w = b).card =
      S.card * (Finset.univ.filter fun w ↦ G.Adj u w ∧ P w = b).card := by
    rw [Finset.sum_congr rfl fun x hx ↦ hP a b x u (Finset.mem_filter.mp hx).2 hu,
      Finset.sum_const, smul_eq_mul]
  have hpos : 0 < S.card :=
    Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
  rw [equitableQuotientCount]
  convert Nat.mul_div_cancel_left (Finset.univ.filter fun w ↦ G.Adj u w ∧ P w = b).card hpos
  rw [← hsum]
  exact Finset.sum_congr (by ext x; simp [S]) fun x _ ↦ congrArg Finset.card (by ext w; simp)

/-- Real quotient adjacency matrix of `G` along `P`. -/
@[expose] noncomputable def equitableQuotientMatrix [Finite V] (G : _root_.SimpleGraph V)
    (P : V → ι) : _root_.Matrix ι ι ℝ :=
  _root_.Matrix.of fun a b ↦ (equitableQuotientCount G P a b : ℝ)

/-- Entrywise evaluation of `PaperLib.SimpleGraph.equitableQuotientMatrix`. -/
@[simp, grind =]
theorem equitableQuotientMatrix_apply [Finite V] (G : _root_.SimpleGraph V)
    (P : V → ι) (a b : ι) :
    equitableQuotientMatrix G P a b = (equitableQuotientCount G P a b : ℝ) := rfl

/-- Every equitable graph partition `P` of `G` induces a matrix-equitable partition of
`G.adjMatrix ℝ` with quotient `equitableQuotientMatrix G P`. -/
theorem IsEquitablePartition.isEquitablePartition_adjMatrix [Fintype V] [DecidableEq ι]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {P : V → ι}
    (hP : IsEquitablePartition G P) :
    _root_.Matrix.IsEquitablePartition P (equitableQuotientMatrix G P) (G.adjMatrix ℝ) := by
  rw [_root_.Matrix.isEquitablePartition_iff]; intro i b
  simp only [equitableQuotientMatrix_apply, adjMatrix_apply]
  rw [hP.equitableQuotientCount_eq rfl b, Finset.sum_boole, Finset.filter_filter]
  congr 1; congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]

/-- Quotient matrix `Wbar` of `partitionWeightMatrix G P w` with entries `n_{a, b} * w a b`. -/
@[expose] noncomputable def partitionWeightQuotient [Finite V] (G : _root_.SimpleGraph V)
    (P : V → ι) (w : ι → ι → ℝ) : _root_.Matrix ι ι ℝ :=
  _root_.Matrix.of fun a b ↦ (equitableQuotientCount G P a b : ℝ) * w a b

/-- Entrywise evaluation of `PaperLib.SimpleGraph.partitionWeightQuotient`. -/
@[simp, grind =]
theorem partitionWeightQuotient_apply [Finite V] (G : _root_.SimpleGraph V) (P : V → ι)
    (w : ι → ι → ℝ) (a b : ι) :
    partitionWeightQuotient G P w a b = (equitableQuotientCount G P a b : ℝ) * w a b := rfl

/-- Every equitable graph partition `P` of `G` is matrix-equitable for
`partitionWeightMatrix G P w` with quotient `partitionWeightQuotient G P w`. -/
theorem IsEquitablePartition.isEquitablePartition_partitionWeightMatrix [Fintype V] [DecidableEq ι]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {P : V → ι} (hP : IsEquitablePartition G P)
    (w : ι → ι → ℝ) :
    _root_.Matrix.IsEquitablePartition P (partitionWeightQuotient G P w)
      (partitionWeightMatrix G P w) := by
  rw [_root_.Matrix.isEquitablePartition_iff]; intro i b
  simp only [partitionWeightQuotient_apply]
  rw [hP.equitableQuotientCount_eq rfl b]
  have hcongr : ∀ j ∈ Finset.univ.filter (fun j : V ↦ P j = b),
      partitionWeightMatrix G P w i j = if G.Adj i j then w (P i) b else 0 := fun j hj ↦ by
    rw [partitionWeightMatrix_apply, (Finset.mem_filter.mp hj).2]
  rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.filter_filter]
  rw [show (Finset.univ.filter fun j : V ↦ P j = b ∧ G.Adj i j) =
      (Finset.univ.filter fun j : V ↦ G.Adj i j ∧ P j = b) from by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]]

/-- Total outgoing weight `N_w(a) = ∑ b, n_{a, b} * w a b` from a vertex in part `a`. -/
@[expose] noncomputable def partitionRowWeightSum [Finite V] [Fintype ι] (G : _root_.SimpleGraph V)
    (P : V → ι) (w : ι → ι → ℝ) (a : ι) : ℝ :=
  ∑ b : ι, (equitableQuotientCount G P a b : ℝ) * w a b

/-- Entrywise evaluation of `PaperLib.SimpleGraph.partitionRowWeightSum`. -/
@[simp, grind =]
theorem partitionRowWeightSum_apply [Finite V] [Fintype ι] (G : _root_.SimpleGraph V)
    (P : V → ι) (w : ι → ι → ℝ) (a : ι) :
    partitionRowWeightSum G P w a =
      ∑ b : ι, (equitableQuotientCount G P a b : ℝ) * w a b := rfl

/-- Row-normalized partition weight matrix `(N_w(P i))⁻¹ * W i j`. -/
@[expose] noncomputable def normalizedPartitionWeightMatrix [Finite V] [Fintype ι]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (P : V → ι) (w : ι → ι → ℝ) :
    _root_.Matrix V V ℝ :=
  _root_.Matrix.of fun i j ↦ (partitionRowWeightSum G P w (P i))⁻¹ * partitionWeightMatrix G P w i j

/-- Entrywise evaluation of `PaperLib.SimpleGraph.normalizedPartitionWeightMatrix`. -/
@[simp, grind =]
theorem normalizedPartitionWeightMatrix_apply [Finite V] [Fintype ι] (G : _root_.SimpleGraph V)
    [DecidableRel G.Adj] (P : V → ι) (w : ι → ι → ℝ) (i j : V) :
    normalizedPartitionWeightMatrix G P w i j =
      (partitionRowWeightSum G P w (P i))⁻¹ * partitionWeightMatrix G P w i j := rfl

/-- Row-normalized quotient weight matrix `(N_w(a))⁻¹ * n_{a, b} * w a b`. -/
@[expose] noncomputable def normalizedPartitionWeightQuotient [Finite V] [Fintype ι]
    (G : _root_.SimpleGraph V) (P : V → ι) (w : ι → ι → ℝ) : _root_.Matrix ι ι ℝ :=
  _root_.Matrix.of fun a b ↦
    (partitionRowWeightSum G P w a)⁻¹ * ((equitableQuotientCount G P a b : ℝ) * w a b)

/-- Entrywise evaluation of `PaperLib.SimpleGraph.normalizedPartitionWeightQuotient`. -/
@[simp, grind =]
theorem normalizedPartitionWeightQuotient_apply [Finite V] [Fintype ι] (G : _root_.SimpleGraph V)
    (P : V → ι) (w : ι → ι → ℝ) (a b : ι) :
    normalizedPartitionWeightQuotient G P w a b =
      (partitionRowWeightSum G P w a)⁻¹ * ((equitableQuotientCount G P a b : ℝ) * w a b) := rfl

/-- Every equitable graph partition `P` of `G` is matrix-equitable for
`normalizedPartitionWeightMatrix G P w` with quotient
`normalizedPartitionWeightQuotient G P w`. -/
theorem IsEquitablePartition.isEquitablePartition_normalizedPartitionWeightMatrix [Fintype V]
    [Fintype ι] [DecidableEq ι] {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {P : V → ι}
    (hP : IsEquitablePartition G P) (w : ι → ι → ℝ) :
    _root_.Matrix.IsEquitablePartition P (normalizedPartitionWeightQuotient G P w)
      (normalizedPartitionWeightMatrix G P w) := by
  rw [_root_.Matrix.isEquitablePartition_iff]; intro i b
  simp only [normalizedPartitionWeightMatrix_apply, normalizedPartitionWeightQuotient_apply,
    ← Finset.mul_sum]
  rw [(_root_.Matrix.isEquitablePartition_iff P (partitionWeightQuotient G P w)
    (partitionWeightMatrix G P w)).mp (hP.isEquitablePartition_partitionWeightMatrix w) i b]
  rfl

/-- For an equitable partition `P`, the row sum of `partitionWeightMatrix G P w` at vertex `i`
equals `partitionRowWeightSum G P w (P i)`. -/
theorem IsEquitablePartition.sum_partitionWeightMatrix_row [Fintype V] [Fintype ι] [DecidableEq ι]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {P : V → ι}
    (hP : IsEquitablePartition G P) (w : ι → ι → ℝ) (i : V) :
    ∑ j : V, partitionWeightMatrix G P w i j = partitionRowWeightSum G P w (P i) := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset ι))
    (fun j _ ↦ Finset.mem_univ (P j)), partitionRowWeightSum]
  exact Finset.sum_congr rfl fun b _ ↦ (_root_.Matrix.isEquitablePartition_iff P
    (partitionWeightQuotient G P w) (partitionWeightMatrix G P w)).mp
    (hP.isEquitablePartition_partitionWeightMatrix w) i b

/-- Whenever `partitionRowWeightSum G P w (P i) ≠ 0`, row `i` of
`normalizedPartitionWeightMatrix G P w` sums to `1`. -/
theorem IsEquitablePartition.sum_normalizedPartitionWeightMatrix_row [Fintype V] [Fintype ι]
    [DecidableEq ι] {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {P : V → ι}
    (hP : IsEquitablePartition G P) (w : ι → ι → ℝ) {i : V}
    (hne : partitionRowWeightSum G P w (P i) ≠ 0) :
    ∑ j : V, normalizedPartitionWeightMatrix G P w i j = 1 := by
  simp only [normalizedPartitionWeightMatrix_apply, ← Finset.mul_sum,
    hP.sum_partitionWeightMatrix_row w i, inv_mul_cancel₀ hne]

/-- If all block weights `w a b` are nonnegative and every vertex has nonzero row weight sum
`partitionRowWeightSum G P w (P i) ≠ 0`, then `normalizedPartitionWeightMatrix G P w` is
row-stochastic. -/
theorem IsEquitablePartition.normalizedPartitionWeightMatrix_mem_rowStochastic [Fintype V]
    [DecidableEq V] [Fintype ι] [DecidableEq ι] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
    {P : V → ι} (hP : IsEquitablePartition G P) {w : ι → ι → ℝ} (hw : ∀ a b, 0 ≤ w a b)
    (hne : ∀ i, partitionRowWeightSum G P w (P i) ≠ 0) :
    normalizedPartitionWeightMatrix G P w ∈ _root_.Matrix.rowStochastic ℝ V := by
  refine ⟨fun i j ↦ ?_, funext fun i ↦ ?_⟩
  · rw [normalizedPartitionWeightMatrix_apply]
    refine mul_nonneg (inv_nonneg.mpr ?_) (partitionWeightMatrix_nonneg G P hw i j)
    rw [← hP.sum_partitionWeightMatrix_row w i]
    exact Finset.sum_nonneg fun k _ ↦ partitionWeightMatrix_nonneg G P hw i k
  · simpa only [_root_.Matrix.mulVec, dotProduct, Pi.one_apply, mul_one] using
      hP.sum_normalizedPartitionWeightMatrix_row w (hne i)

/-- Whenever `partitionRowWeightSum G P w a ≠ 0`, row `a` of
`normalizedPartitionWeightQuotient G P w` sums to `1`. -/
theorem sum_normalizedPartitionWeightQuotient_row [Finite V] [Fintype ι]
    (G : _root_.SimpleGraph V) (P : V → ι) (w : ι → ι → ℝ) {a : ι}
    (hne : partitionRowWeightSum G P w a ≠ 0) :
    ∑ b : ι, normalizedPartitionWeightQuotient G P w a b = 1 := by
  simp only [normalizedPartitionWeightQuotient_apply, ← Finset.mul_sum,
    ← partitionRowWeightSum_apply, inv_mul_cancel₀ hne]

/-- If all block weights `w a b` are nonnegative and every part `a` has nonzero row weight sum
`partitionRowWeightSum G P w a ≠ 0`, then `normalizedPartitionWeightQuotient G P w` is
row-stochastic. -/
theorem normalizedPartitionWeightQuotient_mem_rowStochastic [Finite V] [Fintype ι]
    [DecidableEq ι] (G : _root_.SimpleGraph V) (P : V → ι) {w : ι → ι → ℝ}
    (hw : ∀ a b, 0 ≤ w a b) (hne : ∀ a, partitionRowWeightSum G P w a ≠ 0) :
    normalizedPartitionWeightQuotient G P w ∈ _root_.Matrix.rowStochastic ℝ ι := by
  refine ⟨fun a b ↦ ?_, funext fun a ↦ ?_⟩
  · rw [normalizedPartitionWeightQuotient_apply]
    refine mul_nonneg (inv_nonneg.mpr (Finset.sum_nonneg fun c _ ↦ ?_))
      (mul_nonneg (Nat.cast_nonneg _) (hw a b))
    exact mul_nonneg (Nat.cast_nonneg _) (hw a c)
  · simpa only [_root_.Matrix.mulVec, dotProduct, Pi.one_apply, mul_one] using
      sum_normalizedPartitionWeightQuotient_row G P w (hne a)

/-- If every fiber `a` has constant positive row weight sum `N_w`, then each row of
`N_w⁻¹ • partitionWeightMatrix G P w` sums to `1`. -/
theorem IsEquitablePartition.sum_inv_smul_partitionWeightMatrix_row [Fintype V] [Fintype ι]
    [DecidableEq ι] {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {P : V → ι}
    (hP : IsEquitablePartition G P) (w : ι → ι → ℝ) {N_w : ℝ} (hpos : 0 < N_w)
    (hN : ∀ a : ι, partitionRowWeightSum G P w a = N_w) (i : V) :
    ∑ j : V, (N_w⁻¹ • partitionWeightMatrix G P w) i j = 1 := by
  simp only [_root_.Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    hP.sum_partitionWeightMatrix_row w i, hN (P i), inv_mul_cancel₀ hpos.ne']

end EquitableGraph

end PaperLib.SimpleGraph

/-! ### 2. Spectral Radius Reduction and `2 × 2` Spectra -/

namespace PaperLib.Matrix

open _root_.Matrix

section SpectralRadiusReduction

/-- Right multiplication by a partition-constant diagonal matrix `Matrix.diagonal (q ∘ P)` preserves
matrix equitability with quotient `Mbar * Matrix.diagonal q`. -/
theorem isEquitablePartition_mul_diagonal {V ι R : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] [Semiring R] {M : _root_.Matrix V V R} {P : V → ι}
    {Mbar : _root_.Matrix ι ι R} (h : _root_.Matrix.IsEquitablePartition P Mbar M) (q : ι → R) :
    _root_.Matrix.IsEquitablePartition P (Mbar * _root_.Matrix.diagonal q)
      (M * _root_.Matrix.diagonal (q ∘ P)) := by
  rw [_root_.Matrix.isEquitablePartition_iff] at h ⊢; intro i b
  have hcongr : ∀ j ∈ Finset.univ.filter (fun j : V ↦ P j = b),
      (M * _root_.Matrix.diagonal (q ∘ P)) i j = M i j * q b := fun j hj ↦ by
    simp [_root_.Matrix.mul_diagonal, (Finset.mem_filter.mp hj).2]
  rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul, h i b, _root_.Matrix.mul_diagonal]

/-- Commutativity of `Matrix.realSpectralRadius` under matrix multiplication:
`(A * B).realSpectralRadius = (B * A).realSpectralRadius`. -/
theorem realSpectralRadius_mul_comm {V : Type*} [Fintype V] (A B : _root_.Matrix V V ℝ) :
    (A * B).realSpectralRadius = (B * A).realSpectralRadius := by
  classical
  rw [_root_.Matrix.realSpectralRadius_def, _root_.Matrix.realSpectralRadius_def]
  have hspec : spectrum ℂ ((A * B).map Complex.ofRealHom : _root_.Matrix V V ℂ) =
      spectrum ℂ ((B * A).map Complex.ofRealHom : _root_.Matrix V V ℂ) := by
    ext μ; rw [_root_.Matrix.mem_spectrum_iff_isRoot_charpoly,
      _root_.Matrix.mem_spectrum_iff_isRoot_charpoly]
    have hAB : ((A * B).map Complex.ofRealHom : _root_.Matrix V V ℂ) =
        (A.map Complex.ofRealHom) * (B.map Complex.ofRealHom) := by
      ext i j; simp [_root_.Matrix.mul_apply]
    have hBA : ((B * A).map Complex.ofRealHom : _root_.Matrix V V ℂ) =
        (B.map Complex.ofRealHom) * (A.map Complex.ofRealHom) := by
      ext i j; simp [_root_.Matrix.mul_apply]
    rw [hAB, hBA, _root_.Matrix.charpoly_mul_comm]
  exact congrArg ENNReal.toReal (by
    simp only [spectralRadius, quasispectrum_eq_spectrum_union_zero, hspec])

/-- **Equitable quotient spectral radius theorem**: for any entrywise nonnegative matrix `M` with a
surjective matrix-equitable partition `P : V → ι` and quotient `Mbar`,
`M.realSpectralRadius = Mbar.realSpectralRadius`. -/
theorem realSpectralRadius_eq_quotient {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    {M : _root_.Matrix V V ℝ} {P : V → ι} {Mbar : _root_.Matrix ι ι ℝ}
    (hMnn : ∀ i j, 0 ≤ M i j) (hP : _root_.Matrix.IsEquitablePartition P Mbar M)
    (hsurj : Function.Surjective P) :
    M.realSpectralRadius = Mbar.realSpectralRadius := by
  rw [← _root_.Matrix.perronRoot_eq_realSpectralRadius M,
    ← _root_.Matrix.perronRoot_eq_realSpectralRadius Mbar]
  exact hP.perronRoot_eq hsurj hMnn

/-- **Spectral radius preservation for diagonal-scaled equitable partitions**: for entrywise
nonnegative `M` with surjective equitable partition `P : V → ι` and quotient `Mbar`, and
nonnegative `q : ι → ℝ`,
`(M * Matrix.diagonal (q ∘ P)).realSpectralRadius = (Mbar * Matrix.diagonal q).realSpectralRadius`.
-/
theorem realSpectralRadius_mul_diagonal_eq_quotient {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] {M : _root_.Matrix V V ℝ} {P : V → ι}
    {Mbar : _root_.Matrix ι ι ℝ} (hMnn : ∀ i j, 0 ≤ M i j)
    (hP : _root_.Matrix.IsEquitablePartition P Mbar M) (hsurj : Function.Surjective P)
    {q : ι → ℝ} (hq : ∀ a, 0 ≤ q a) :
    (M * _root_.Matrix.diagonal (q ∘ P)).realSpectralRadius =
      (Mbar * _root_.Matrix.diagonal q).realSpectralRadius :=
  realSpectralRadius_eq_quotient
    (fun i j ↦ by
      simp only [_root_.Matrix.mul_diagonal, Function.comp_apply]
      exact mul_nonneg (hMnn i j) (hq (P j)))
    (isEquitablePartition_mul_diagonal hP q) hsurj

private theorem continuous_linfty_opNorm_map_ofReal_pow {V : Type*} [Fintype V]
    [DecidableEq V] (k : ℕ) :
    let _ : NormedRing (_root_.Matrix V V ℂ) := _root_.Matrix.linftyOpNormedRing
    Continuous (fun B : _root_.Matrix V V ℝ ↦ ‖(B.map Complex.ofReal) ^ k‖) := by
  let _ : NormedRing (_root_.Matrix V V ℂ) := _root_.Matrix.linftyOpNormedRing
  have hmap : Continuous (fun B : _root_.Matrix V V ℝ ↦ B.map Complex.ofReal) :=
    continuous_id.matrix_map Complex.continuous_ofReal
  have hpow : Continuous (fun B : _root_.Matrix V V ℝ ↦ (B.map Complex.ofReal) ^ k) := hmap.pow k
  have hnorm : Continuous (fun M : _root_.Matrix V V ℂ ↦ ‖M‖) := by
    have hsup : Continuous (Finset.univ.sup fun (i : V) (M : _root_.Matrix V V ℂ) ↦
        ∑ j : V, ‖M i j‖₊) :=
      Continuous.finset_sup fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
        continuous_nnNorm.comp ((continuous_apply j).comp (continuous_apply i))
    have heq : (fun M : _root_.Matrix V V ℂ ↦ ‖M‖) =
        fun M ↦ ((Finset.univ.sup (fun (i : V) (N : _root_.Matrix V V ℂ) ↦
          ∑ j : V, ‖N i j‖₊) M : ℝ≥0) : ℝ) := by
      ext M; rw [Finset.sup_apply]; exact _root_.Matrix.linfty_opNorm_def M
    rw [heq]; exact NNReal.continuous_coe.comp hsup
  exact hnorm.comp hpow

/-- Upper semicontinuity of `Matrix.realSpectralRadius`. -/
theorem eventually_realSpectralRadius_lt_of_tendsto {V ι : Type*} [Fintype V] {l : Filter ι}
    {M : ι → _root_.Matrix V V ℝ} {A : _root_.Matrix V V ℝ} {c : ℝ}
    (hM : Tendsto M l (𝓝 A)) (hc : A.realSpectralRadius < c) :
    ∀ᶠ k in l, (M k).realSpectralRadius < c := by
  classical
  let _ : NormedRing (_root_.Matrix V V ℂ) := _root_.Matrix.linftyOpNormedRing
  have hA_lt : _root_.Matrix.perronRoot A < c := by
    rwa [_root_.Matrix.perronRoot_eq_realSpectralRadius]
  have hc_pos : 0 < c := (_root_.Matrix.perronRoot_nonneg A).trans_lt hA_lt
  have hlim : Tendsto (fun k : ℕ ↦ ‖(A.map Complex.ofReal) ^ k‖ ^ (k : ℝ)⁻¹) atTop
      (𝓝 (_root_.Matrix.perronRoot A)) := by
    rw [_root_.Matrix.perronRoot_eq_gelfandRadius]
    exact tendsto_gelfandRadius (A.map Complex.ofReal)
  obtain ⟨k, hlt, _⟩ :=
    ((hlim.eventually (gt_mem_nhds hA_lt)).and (eventually_ge_atTop 1)).exists
  have hk0 : k ≠ 0 := by
    by_contra hk; subst hk
    simp only [Nat.cast_zero, _root_.inv_zero, Real.rpow_zero] at hlt
    exact absurd hlt (not_lt.mpr (by linarith [_root_.Matrix.perronRoot_nonneg A]))
  have hpow_lt : ‖(A.map Complex.ofReal) ^ k‖ < c ^ k := by
    have h1 := Real.rpow_lt_rpow (by positivity) hlt (by positivity : (0 : ℝ) < (k : ℝ))
    rw [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk0),
      Real.rpow_one, Real.rpow_natCast] at h1
    exact h1
  have hcont := continuous_linfty_opNorm_map_ofReal_pow (V := V) k
  filter_upwards [(hcont.tendsto A).comp hM |>.eventually (gt_mem_nhds hpow_lt)] with m hm
  rw [← _root_.Matrix.perronRoot_eq_realSpectralRadius]
  have hg : _root_.Matrix.perronRoot (M m) ^ k ≤ ‖((M m).map Complex.ofReal) ^ k‖ := by
    rw [_root_.Matrix.perronRoot_eq_gelfandRadius]
    exact gelfandRadius_pow_le_norm_pow ((M m).map Complex.ofReal) hk0
  exact (pow_lt_pow_iff_left₀ (_root_.Matrix.perronRoot_nonneg (M m)) hc_pos.le hk0).mp
    (hg.trans_lt hm)

end SpectralRadiusReduction

section TwoByTwoSpectra

/-- Explicit `2 × 2` bisymmetric matrix `![![a, b], ![b, a]]`. -/
@[expose] def twoByTwoSymm {R : Type*} (a b : R) : _root_.Matrix (Fin 2) (Fin 2) R :=
  _root_.Matrix.of ![![a, b], ![b, a]]

/-- Entrywise evaluation of `PaperLib.Matrix.twoByTwoSymm`. -/
@[simp, grind =]
theorem twoByTwoSymm_apply {R : Type*} (a b : R) (i j : Fin 2) :
    twoByTwoSymm a b i j = ![![a, b], ![b, a]] i j := rfl

/-- Characteristic polynomial `(X - C (a + b)) * (X - C (a - b))` of
`PaperLib.Matrix.twoByTwoSymm a b`. -/
theorem charpoly_twoByTwoSymm {R : Type*} [CommRing R] (a b : R) :
    (twoByTwoSymm a b).charpoly =
      (Polynomial.X - Polynomial.C (a + b)) * (Polynomial.X - Polynomial.C (a - b)) := by
  nontriviality R
  rw [_root_.Matrix.charpoly_fin_two, _root_.Matrix.trace_fin_two, _root_.Matrix.det_fin_two]
  simp only [twoByTwoSymm_apply, _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one,
    _root_.Matrix.cons_val_fin_one, Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul]
  ring

/-- The symmetric eigenvalue `a + b` is a root of `(PaperLib.Matrix.twoByTwoSymm a b).charpoly`. -/
theorem isRoot_charpoly_twoByTwoSymm_add {R : Type*} [CommRing R] (a b : R) :
    (twoByTwoSymm a b).charpoly.IsRoot (a + b) := by
  rw [Polynomial.IsRoot.def, charpoly_twoByTwoSymm]; simp

/-- The anti-symmetric eigenvalue `a - b` is a root of
`(PaperLib.Matrix.twoByTwoSymm a b).charpoly`. -/
theorem isRoot_charpoly_twoByTwoSymm_sub {R : Type*} [CommRing R] (a b : R) :
    (twoByTwoSymm a b).charpoly.IsRoot (a - b) := by
  rw [Polynomial.IsRoot.def, charpoly_twoByTwoSymm]; simp

/-- Characteristic polynomial `X² - C (a + d) * X + C (a * d - b * c)` of an explicit `2 × 2`
matrix `![![a, b], ![c, d]]`. -/
theorem charpoly_fin_two_of {R : Type*} [CommRing R] (a b c d : R) :
    (_root_.Matrix.of ![![a, b], ![c, d]]).charpoly =
      Polynomial.X ^ 2 - Polynomial.C (a + d) * Polynomial.X + Polynomial.C (a * d - b * c) := by
  nontriviality R
  rw [_root_.Matrix.charpoly_fin_two, _root_.Matrix.trace_fin_two, _root_.Matrix.det_fin_two]
  simp only [_root_.Matrix.of_apply, _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one,
    _root_.Matrix.cons_val_fin_one]

/-- **Exact spectral radius of a `2 × 2` real matrix with nonnegative discriminant**: if
`0 ≤ (A 0 0 - A 1 1) ^ 2 + 4 * A 0 1 * A 1 0`, then
`A.realSpectralRadius = (|A.trace| + Real.sqrt ((A 0 0 - A 1 1) ^ 2 + 4 * A 0 1 * A 1 0)) / 2`.
-/
theorem realSpectralRadius_fin_two {A : _root_.Matrix (Fin 2) (Fin 2) ℝ}
    (hdisc : 0 ≤ (A 0 0 - A 1 1) ^ 2 + 4 * A 0 1 * A 1 0) :
    A.realSpectralRadius =
      (|A.trace| + Real.sqrt ((A 0 0 - A 1 1) ^ 2 + 4 * A 0 1 * A 1 0)) / 2 := by
  let Δ : ℝ := (A 0 0 - A 1 1) ^ 2 + 4 * A 0 1 * A 1 0
  let r₁ : ℝ := (A.trace + Real.sqrt Δ) / 2
  let r₂ : ℝ := (A.trace - Real.sqrt Δ) / 2
  let R : ℝ := (|A.trace| + Real.sqrt Δ) / 2
  have hR_nonneg : 0 ≤ R := by dsimp only [R]; positivity
  have hsum : r₁ + r₂ = A.trace := by dsimp only [r₁, r₂]; ring
  have hprod : r₁ * r₂ = A.det := by
    have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hdisc
    have htr : A.trace = A 0 0 + A 1 1 := _root_.Matrix.trace_fin_two A
    have hdet : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := _root_.Matrix.det_fin_two A
    dsimp only [r₁, r₂, Δ] at hsq ⊢
    rw [htr, hdet]
    linear_combination -hsq / 4
  have hcharR :
      A.charpoly = (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) := by
    rw [_root_.Matrix.charpoly_fin_two, ← hsum, ← hprod]
    simp only [Polynomial.C_add, Polynomial.C_mul]
    ring
  have hchar : (A.map Complex.ofRealHom : _root_.Matrix (Fin 2) (Fin 2) ℂ).charpoly =
      (Polynomial.X - Polynomial.C (r₁ : ℂ)) * (Polynomial.X - Polynomial.C (r₂ : ℂ)) := by
    have hm := congrArg (Polynomial.map Complex.ofRealHom) hcharR
    rw [_root_.Matrix.charpoly_map, hm]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; rfl
  have hr₁_le : |r₁| ≤ R := by
    rw [abs_le]; dsimp only [r₁, R]
    constructor <;> linarith [neg_abs_le A.trace, le_abs_self A.trace, Real.sqrt_nonneg Δ]
  have hr₂_le : |r₂| ≤ R := by
    rw [abs_le]; dsimp only [r₂, R]
    constructor <;> linarith [neg_abs_le A.trace, le_abs_self A.trace, Real.sqrt_nonneg Δ]
  have hle : spectralRadius ℂ (A.map Complex.ofRealHom : _root_.Matrix (Fin 2) (Fin 2) ℂ) ≤
      ENNReal.ofReal R := by
    rw [spectralRadius_eq_of_unital]; refine iSup₂_le fun μ hμ ↦ ?_
    rw [_root_.Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hchar,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_C, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hμ
    rw [← ofReal_norm μ]
    rcases hμ with rfl | rfl
    · rw [Complex.norm_real, Real.norm_eq_abs]; exact ENNReal.ofReal_le_ofReal hr₁_le
    · rw [Complex.norm_real, Real.norm_eq_abs]; exact ENNReal.ofReal_le_ofReal hr₂_le
  have hge : ENNReal.ofReal R ≤
      spectralRadius ℂ (A.map Complex.ofRealHom : _root_.Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [spectralRadius_eq_of_unital]
    rcases le_total 0 A.trace with htr | htr
    · have hmem : (r₁ : ℂ) ∈
          spectrum ℂ (A.map Complex.ofRealHom : _root_.Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [_root_.Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hchar]; simp
      have hR_eq : R = r₁ := by dsimp only [R, r₁]; rw [abs_of_nonneg htr]
      refine le_iSup₂_of_le (r₁ : ℂ) hmem ?_
      rw [← ofReal_norm (r₁ : ℂ), Complex.norm_real, Real.norm_eq_abs, hR_eq,
        abs_of_nonneg (hR_eq ▸ hR_nonneg)]
    · have hmem : (r₂ : ℂ) ∈
          spectrum ℂ (A.map Complex.ofRealHom : _root_.Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [_root_.Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hchar]; simp
      have hR_eq : R = -r₂ := by dsimp only [R, r₂]; rw [abs_of_nonpos htr]; ring
      refine le_iSup₂_of_le (r₂ : ℂ) hmem ?_
      rw [← ofReal_norm (r₂ : ℂ), Complex.norm_real, Real.norm_eq_abs, ← abs_neg,
        ← hR_eq, abs_of_nonneg hR_nonneg]
  rw [_root_.Matrix.realSpectralRadius_def]
  change (spectralRadius ℂ (A.map Complex.ofRealHom : _root_.Matrix (Fin 2) (Fin 2) ℂ)).toReal = R
  rw [le_antisymm hle hge, ENNReal.toReal_ofReal hR_nonneg]

/-- **Exact spectral radius of `![![a, b], ![c, d]]`**: for `0 ≤ a + d` and
`0 ≤ (a - d) ^ 2 + 4 * b * c`,
`(Matrix.of ![![a, b], ![c, d]]).realSpectralRadius =
  (a + d + Real.sqrt ((a - d) ^ 2 + 4 * b * c)) / 2`. -/
theorem realSpectralRadius_of_fin_two {a b c d : ℝ} (htr : 0 ≤ a + d)
    (hdisc : 0 ≤ (a - d) ^ 2 + 4 * b * c) :
    (_root_.Matrix.of ![![a, b], ![c, d]]).realSpectralRadius =
      (a + d + Real.sqrt ((a - d) ^ 2 + 4 * b * c)) / 2 := by
  have h := realSpectralRadius_fin_two (A := _root_.Matrix.of ![![a, b], ![c, d]]) (by
    simpa only [_root_.Matrix.of_apply, _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one,
      _root_.Matrix.cons_val_fin_one] using hdisc)
  rw [_root_.Matrix.trace_fin_two] at h
  simpa only [_root_.Matrix.of_apply, _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one,
    _root_.Matrix.cons_val_fin_one, abs_of_nonneg htr] using h

end TwoByTwoSpectra

end PaperLib.Matrix

section Witnesses

example : ∃ (P : Fin 3 → Bool) (w : Bool → Bool → ℝ),
    let G : _root_.SimpleGraph (Fin 3) :=
      _root_.SimpleGraph.fromRel (fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2))
    PaperLib.SimpleGraph.IsEquitablePartition G P ∧
      Function.Surjective P ∧
      (∀ a b, 0 ≤ w a b) ∧
      (∀ i, PaperLib.SimpleGraph.partitionRowWeightSum G P w (P i) ≠ 0) ∧
      PaperLib.SimpleGraph.normalizedPartitionWeightMatrix G P w ∈
        _root_.Matrix.rowStochastic ℝ (Fin 3) := by
  let G : _root_.SimpleGraph (Fin 3) :=
    _root_.SimpleGraph.fromRel (fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2))
  let P : Fin 3 → Bool := fun i ↦ decide (i = 1)
  let w : Bool → Bool → ℝ := fun a b ↦ if a then (if b then 1 else 2) else (if b then 3 else 1)
  have hP : PaperLib.SimpleGraph.IsEquitablePartition G P := by
    intro a b u v hu hv
    fin_cases a <;> fin_cases b <;> fin_cases u <;> fin_cases v <;>
      simp only [P, G] at hu hv ⊢ <;> first | contradiction | decide
  have hsurj : Function.Surjective P := fun b ↦ by
    cases b
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
  have hw : ∀ a b, 0 ≤ w a b := fun a b ↦ by cases a <;> cases b <;> norm_num [w]
  have hne : ∀ i, PaperLib.SimpleGraph.partitionRowWeightSum G P w (P i) ≠ 0 := by
    intro i
    fin_cases i
    · have hc0' : PaperLib.SimpleGraph.equitableQuotientCount G P (P 0) false = 0 := by
        rw [hP.equitableQuotientCount_eq (u := (0 : Fin 3)) rfl false]; decide
      have hc1' : PaperLib.SimpleGraph.equitableQuotientCount G P (P 0) true = 1 := by
        rw [hP.equitableQuotientCount_eq (u := (0 : Fin 3)) rfl true]; decide
      dsimp; rw [Finset.sum_pair (by decide), hc1', hc0']
      norm_num [P, w]
    · have hc0' : PaperLib.SimpleGraph.equitableQuotientCount G P (P 1) false = 2 := by
        rw [hP.equitableQuotientCount_eq (u := (1 : Fin 3)) rfl false]; decide
      have hc1' : PaperLib.SimpleGraph.equitableQuotientCount G P (P 1) true = 0 := by
        rw [hP.equitableQuotientCount_eq (u := (1 : Fin 3)) rfl true]; decide
      dsimp; rw [Finset.sum_pair (by decide), hc1', hc0']
      norm_num [P, w]
    · have hc0' : PaperLib.SimpleGraph.equitableQuotientCount G P (P 2) false = 0 := by
        rw [hP.equitableQuotientCount_eq (u := (2 : Fin 3)) rfl false]; decide
      have hc1' : PaperLib.SimpleGraph.equitableQuotientCount G P (P 2) true = 1 := by
        rw [hP.equitableQuotientCount_eq (u := (2 : Fin 3)) rfl true]; decide
      dsimp; rw [Finset.sum_pair (by decide), hc1', hc0']
      norm_num [P, w]
  exact ⟨P, w, hP, hsurj, hw, hne,
    hP.normalizedPartitionWeightMatrix_mem_rowStochastic hw hne⟩

example : (_root_.Matrix.of ![![(1 : ℝ), 2], ![3, 1]]).realSpectralRadius =
    (2 + Real.sqrt 24) / 2 := by
  have h := PaperLib.Matrix.realSpectralRadius_of_fin_two (a := (1 : ℝ)) (b := 2) (c := 3)
    (d := 1) (by norm_num) (by norm_num)
  norm_num at h
  exact h

end Witnesses

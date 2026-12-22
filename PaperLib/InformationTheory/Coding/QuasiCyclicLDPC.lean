module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.InformationTheory.Hamming
public import PaperLib.InformationTheory.Coding.TannerGraph.Regular
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Tactic.FinCases
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Quasi-Cyclic LDPC Base Matrices, Protograph Neighborhoods, and Cyclic Liftings

This module develops paper-independent foundational infrastructure for quasi-cyclic
low-density parity-check (QC-LDPC) codes obtained by lifting protograph base matrices over
$\mathbb{F}_2$:

1. **Protograph base matrices**: defines `PaperLib.InformationTheory.QCBaseMatrix` of dimensions
   $m \times n$ with integer entries $\ge -1$ (where $-1$ denotes a zero block and $s \ge 0$
   denotes a cyclic shift), together with regularity
   `PaperLib.InformationTheory.QCBaseMatrix.IsRegular`.
2. **Protograph edges, neighborhoods, degrees, and handshaking**: defines active base edges
   `PaperLib.InformationTheory.QCBaseMatrix.edges`, variable-node and check-node incident edge
   neighborhoods `PaperLib.InformationTheory.QCBaseMatrix.vnHood` and
   `PaperLib.InformationTheory.QCBaseMatrix.cnHood`, node degrees
   `PaperLib.InformationTheory.QCBaseMatrix.vnDeg` and
   `PaperLib.InformationTheory.QCBaseMatrix.cnDeg`, extrinsic message-passing neighborhoods
   `PaperLib.InformationTheory.QCBaseMatrix.extrinsicVNHood` and
   `PaperLib.InformationTheory.QCBaseMatrix.extrinsicCNHood`, double-counting handshaking
   identities `PaperLib.InformationTheory.QCBaseMatrix.sum_vnDeg_eq_card_edges` and
   `PaperLib.InformationTheory.QCBaseMatrix.sum_cnDeg_eq_card_edges`, and extrinsic degree formulas
   `PaperLib.InformationTheory.QCBaseMatrix.card_extrinsicVNHood` and
   `PaperLib.InformationTheory.QCBaseMatrix.card_extrinsicCNHood`.
3. **Cyclic shift permutation matrices**: defines `PaperLib.InformationTheory.cyclicShiftMatrix` of
   size $Z \times Z$ over `ZMod 2`, proving matrix-vector shift action
   `PaperLib.InformationTheory.cyclicShiftMatrix_mulVec`, multiplicative shift composition
   `PaperLib.InformationTheory.cyclicShiftMatrix_add`, and unit row and column Hamming weights.
4. **Lifted parity-check matrices and QC-LDPC codes**: defines the block-circulant lifted
   parity-check matrix `PaperLib.InformationTheory.QCBaseMatrix.liftedParityCheck` and binary
   linear code `PaperLib.InformationTheory.QCBaseMatrix.liftedCode` via `Matrix.checkedBy`,
   establishes `PaperLib.InformationTheory.QCBaseMatrix.isParityCheckMatrix_liftedParityCheck`,
   dual generator identifications, the protograph parity-check syndrome characterization
   `PaperLib.InformationTheory.QCBaseMatrix.mem_liftedCode_iff`, quasi-cyclic block-shift
   invariance, row/column Hamming weight formulas matching check/variable degrees,
   Tanner-graph biregularity preservation under lifting
   (`PaperLib.InformationTheory.isTannerBiregular_liftedParityCheck`), and the
   rank-nullity dimension lower bound $(n - m) Z \le \mathrm{dim}(C)$
   (`PaperLib.InformationTheory.QCBaseMatrix.sub_mul_le_finrank_liftedCode`).
5. **Regular QC-LDPC example**: constructs the non-degenerate $(2, 4)$-regular base matrix
   `PaperLib.InformationTheory.stdRegularBaseMatrix` lifted by $Z = 4$
   (`PaperLib.InformationTheory.stdRegularLiftedCode`), certifies positive dimension, and exhibits
   an explicit nonzero codeword `PaperLib.InformationTheory.stdRegularCodeword`.

## Main declarations

* `PaperLib.InformationTheory.QCBaseMatrix`, `PaperLib.InformationTheory.QCBaseMatrix.IsRegular`:
  protograph base matrices with entries in $\{-1\} \cup \mathbb{N}$ and $(d_v, d_c)$-regularity.
* `PaperLib.InformationTheory.QCBaseMatrix.edges`,
  `PaperLib.InformationTheory.QCBaseMatrix.vnHood`,
  `PaperLib.InformationTheory.QCBaseMatrix.cnHood`,
  `PaperLib.InformationTheory.QCBaseMatrix.vnDeg`,
  `PaperLib.InformationTheory.QCBaseMatrix.cnDeg`,
  `PaperLib.InformationTheory.QCBaseMatrix.extrinsicVNHood`,
  `PaperLib.InformationTheory.QCBaseMatrix.extrinsicCNHood`: protograph incidence sets and degrees.
* `PaperLib.InformationTheory.QCBaseMatrix.sum_vnDeg_eq_card_edges`,
  `PaperLib.InformationTheory.QCBaseMatrix.sum_cnDeg_eq_card_edges`,
  `PaperLib.InformationTheory.QCBaseMatrix.card_extrinsicVNHood`,
  `PaperLib.InformationTheory.QCBaseMatrix.card_extrinsicCNHood`: protograph handshaking and
  extrinsic degree identities.
* `PaperLib.InformationTheory.cyclicShiftMatrix`,
  `PaperLib.InformationTheory.cyclicShiftMatrix_mulVec`,
  `PaperLib.InformationTheory.cyclicShiftMatrix_add`: $Z \times Z$ binary cyclic shift permutation
  matrices.
* `PaperLib.InformationTheory.QCBaseMatrix.liftedParityCheck`,
  `PaperLib.InformationTheory.QCBaseMatrix.liftedCode`,
  `PaperLib.InformationTheory.QCBaseMatrix.isParityCheckMatrix_liftedParityCheck`,
  `PaperLib.InformationTheory.QCBaseMatrix.mem_liftedCode_iff`,
  `PaperLib.InformationTheory.isTannerBiregular_liftedParityCheck`,
  `PaperLib.InformationTheory.QCBaseMatrix.sub_mul_le_finrank_liftedCode`: lifted QC-LDPC codes,
  syndrome checks, row/column weights, Tanner-graph biregularity, and dimension lower bound.
* `PaperLib.InformationTheory.stdRegularBaseMatrix`,
  `PaperLib.InformationTheory.stdRegularLiftedCode`,
  `PaperLib.InformationTheory.stdRegularCodeword`: concrete $(2, 4)$-regular QC-LDPC example lifted
  by $Z = 4$.

## References

* Koki Okada, Kenta Kasai, *Random Construction of Quantum LDPC Codes*, arXiv:2511.04634 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open Matrix Finset

namespace PaperLib.InformationTheory

/-! ### 1. Protograph Base Matrices and Neighborhoods -/

/-- A protograph base matrix of size `m × n` for a quasi-cyclic LDPC code. Entries equal to `-1`
represent absent edges (zero blocks of size `Z × Z`), while nonnegative entries `s ≥ 0` represent
cyclic permutation blocks with shift `s mod Z`. -/
@[ext]
structure QCBaseMatrix (m n : ℕ) where
  /-- Base-matrix integer entry at check node `i` and variable node `j`. -/
  entry : Fin m → Fin n → ℤ
  /-- Every base-matrix entry satisfies `-1 ≤ entry i j`. -/
  valid : ∀ i j, -1 ≤ entry i j

namespace QCBaseMatrix

section Protograph

variable {m n : ℕ}

/-- Projection of `QCBaseMatrix.entry` on a constructor term. -/
@[simp]
theorem entry_mk (entry : Fin m → Fin n → ℤ) (valid : ∀ i j, -1 ≤ entry i j) :
    (QCBaseMatrix.mk entry valid).entry = entry := by
  rfl

/-- Pointwise extensionality characterization for `QCBaseMatrix`. -/
theorem ext_iff_apply {H₁ H₂ : QCBaseMatrix m n} :
    H₁ = H₂ ↔ ∀ i j, H₁.entry i j = H₂.entry i j := by
  rw [QCBaseMatrix.ext_iff, funext_iff]
  simp only [funext_iff]

/-- The finset of active edges `(i, j) : Fin m × Fin n` in the protograph `H`, consisting of
positions with nonnegative shift entry `0 ≤ H.entry i j`. -/
def edges (H : QCBaseMatrix m n) : Finset (Fin m × Fin n) :=
  Finset.univ.filter (fun e ↦ 0 ≤ H.entry e.1 e.2)

/-- Definitional unfolding of `QCBaseMatrix.edges`. -/
theorem edges_def (H : QCBaseMatrix m n) :
    H.edges = Finset.univ.filter (fun e ↦ 0 ≤ H.entry e.1 e.2) := by
  rfl

/-- Membership characterization for `QCBaseMatrix.edges`. -/
@[simp, grind =]
theorem mem_edges_iff {H : QCBaseMatrix m n} {e : Fin m × Fin n} :
    e ∈ H.edges ↔ 0 ≤ H.entry e.1 e.2 := by
  simp [edges_def]

/-- A position `e : Fin m × Fin n` is absent from `H.edges` if and only if `H.entry e.1 e.2 = -1`.
-/
theorem not_mem_edges_iff_eq_neg_one {H : QCBaseMatrix m n} {e : Fin m × Fin n} :
    e ∉ H.edges ↔ H.entry e.1 e.2 = -1 := by
  have hv := H.valid e.1 e.2
  rw [mem_edges_iff]
  omega

/-- The variable-node edge neighborhood of variable `j : Fin n`, consisting of all active edges
incident to `j`. -/
def vnHood (H : QCBaseMatrix m n) (j : Fin n) : Finset (Fin m × Fin n) :=
  H.edges.filter (fun e ↦ e.2 = j)

/-- Definitional unfolding of `QCBaseMatrix.vnHood`. -/
theorem vnHood_def (H : QCBaseMatrix m n) (j : Fin n) :
    H.vnHood j = H.edges.filter (fun e ↦ e.2 = j) := by
  rfl

/-- Membership characterization for `QCBaseMatrix.vnHood`. -/
@[simp, grind =]
theorem mem_vnHood_iff {H : QCBaseMatrix m n} {j : Fin n} {e : Fin m × Fin n} :
    e ∈ H.vnHood j ↔ 0 ≤ H.entry e.1 e.2 ∧ e.2 = j := by
  simp [vnHood_def]

/-- Edge-membership form of `QCBaseMatrix.mem_vnHood_iff`. -/
theorem mem_vnHood_iff_mem_edges {H : QCBaseMatrix m n} {j : Fin n} {e : Fin m × Fin n} :
    e ∈ H.vnHood j ↔ e ∈ H.edges ∧ e.2 = j := by
  simp [vnHood_def]

/-- The check-node edge neighborhood of check `i : Fin m`, consisting of all active edges
incident to `i`. -/
def cnHood (H : QCBaseMatrix m n) (i : Fin m) : Finset (Fin m × Fin n) :=
  H.edges.filter (fun e ↦ e.1 = i)

/-- Definitional unfolding of `QCBaseMatrix.cnHood`. -/
theorem cnHood_def (H : QCBaseMatrix m n) (i : Fin m) :
    H.cnHood i = H.edges.filter (fun e ↦ e.1 = i) := by
  rfl

/-- Membership characterization for `QCBaseMatrix.cnHood`. -/
@[simp, grind =]
theorem mem_cnHood_iff {H : QCBaseMatrix m n} {i : Fin m} {e : Fin m × Fin n} :
    e ∈ H.cnHood i ↔ 0 ≤ H.entry e.1 e.2 ∧ e.1 = i := by
  simp [cnHood_def]

/-- Edge-membership form of `QCBaseMatrix.mem_cnHood_iff`. -/
theorem mem_cnHood_iff_mem_edges {H : QCBaseMatrix m n} {i : Fin m} {e : Fin m × Fin n} :
    e ∈ H.cnHood i ↔ e ∈ H.edges ∧ e.1 = i := by
  simp [cnHood_def]

/-- The variable-node degree `d_v(j)` of variable `j : Fin n` in `H`. -/
def vnDeg (H : QCBaseMatrix m n) (j : Fin n) : ℕ :=
  (H.vnHood j).card

/-- Definitional unfolding of `QCBaseMatrix.vnDeg`. -/
theorem vnDeg_def (H : QCBaseMatrix m n) (j : Fin n) :
    H.vnDeg j = (H.vnHood j).card := by
  rfl

/-- Variable-node degree as the number of check indices `i` with `0 ≤ H.entry i j`. -/
theorem vnDeg_eq_card_filter (H : QCBaseMatrix m n) (j : Fin n) :
    H.vnDeg j = (Finset.univ.filter (fun i : Fin m ↦ 0 ≤ H.entry i j)).card := by
  rw [vnDeg_def]
  refine Finset.card_bij (fun e _ ↦ e.1) ?_ ?_ ?_
  · intro e he
    rcases mem_vnHood_iff.mp he with ⟨hnonneg, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnonneg⟩
  · intro e₁ he₁ e₂ he₂ hfst
    exact Prod.ext hfst ((mem_vnHood_iff.mp he₁).2.trans (mem_vnHood_iff.mp he₂).2.symm)
  · intro i hi
    exact ⟨(i, j), mem_vnHood_iff.mpr ⟨(Finset.mem_filter.mp hi).2, rfl⟩, rfl⟩

/-- Every variable-node degree is bounded above by the number of check rows `m`. -/
theorem vnDeg_le (H : QCBaseMatrix m n) (j : Fin n) : H.vnDeg j ≤ m := by
  rw [vnDeg_eq_card_filter]
  exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin m)

/-- The check-node degree `d_c(i)` of check `i : Fin m` in `H`. -/
def cnDeg (H : QCBaseMatrix m n) (i : Fin m) : ℕ :=
  (H.cnHood i).card

/-- Definitional unfolding of `QCBaseMatrix.cnDeg`. -/
theorem cnDeg_def (H : QCBaseMatrix m n) (i : Fin m) :
    H.cnDeg i = (H.cnHood i).card := by
  rfl

/-- Check-node degree as the number of variable indices `j` with `0 ≤ H.entry i j`. -/
theorem cnDeg_eq_card_filter (H : QCBaseMatrix m n) (i : Fin m) :
    H.cnDeg i = (Finset.univ.filter (fun j : Fin n ↦ 0 ≤ H.entry i j)).card := by
  rw [cnDeg_def]
  refine Finset.card_bij (fun e _ ↦ e.2) ?_ ?_ ?_
  · intro e he
    rcases mem_cnHood_iff.mp he with ⟨hnonneg, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnonneg⟩
  · intro e₁ he₁ e₂ he₂ hsnd
    exact Prod.ext ((mem_cnHood_iff.mp he₁).2.trans (mem_cnHood_iff.mp he₂).2.symm) hsnd
  · intro j hj
    exact ⟨(i, j), mem_cnHood_iff.mpr ⟨(Finset.mem_filter.mp hj).2, rfl⟩, rfl⟩

/-- Every check-node degree is bounded above by the number of variable columns `n`. -/
theorem cnDeg_le (H : QCBaseMatrix m n) (i : Fin m) : H.cnDeg i ≤ n := by
  rw [cnDeg_eq_card_filter]
  exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)

/-- The extrinsic variable-node neighborhood of an edge `e = (i, j)`, obtained by removing `e`
from `H.vnHood e.2`. -/
def extrinsicVNHood (H : QCBaseMatrix m n) (e : Fin m × Fin n) : Finset (Fin m × Fin n) :=
  (H.vnHood e.2).erase e

/-- Definitional unfolding of `QCBaseMatrix.extrinsicVNHood`. -/
theorem extrinsicVNHood_def (H : QCBaseMatrix m n) (e : Fin m × Fin n) :
    H.extrinsicVNHood e = (H.vnHood e.2).erase e := by
  rfl

/-- Membership characterization for `QCBaseMatrix.extrinsicVNHood`. -/
@[grind =]
theorem mem_extrinsicVNHood_iff {H : QCBaseMatrix m n} {e e' : Fin m × Fin n} :
    e' ∈ H.extrinsicVNHood e ↔ e' ≠ e ∧ 0 ≤ H.entry e'.1 e'.2 ∧ e'.2 = e.2 := by
  simp [extrinsicVNHood_def, Finset.mem_erase]

/-- Edge-membership form of `QCBaseMatrix.mem_extrinsicVNHood_iff`. -/
theorem mem_extrinsicVNHood_iff_mem_edges {H : QCBaseMatrix m n} {e e' : Fin m × Fin n} :
    e' ∈ H.extrinsicVNHood e ↔ e' ∈ H.edges ∧ e'.2 = e.2 ∧ e' ≠ e := by
  simp only [extrinsicVNHood_def, Finset.mem_erase, mem_vnHood_iff_mem_edges]
  tauto

/-- The extrinsic check-node neighborhood of an edge `e = (i, j)`, obtained by removing `e`
from `H.cnHood e.1`. -/
def extrinsicCNHood (H : QCBaseMatrix m n) (e : Fin m × Fin n) : Finset (Fin m × Fin n) :=
  (H.cnHood e.1).erase e

/-- Definitional unfolding of `QCBaseMatrix.extrinsicCNHood`. -/
theorem extrinsicCNHood_def (H : QCBaseMatrix m n) (e : Fin m × Fin n) :
    H.extrinsicCNHood e = (H.cnHood e.1).erase e := by
  rfl

/-- Membership characterization for `QCBaseMatrix.extrinsicCNHood`. -/
@[grind =]
theorem mem_extrinsicCNHood_iff {H : QCBaseMatrix m n} {e e' : Fin m × Fin n} :
    e' ∈ H.extrinsicCNHood e ↔ e' ≠ e ∧ 0 ≤ H.entry e'.1 e'.2 ∧ e'.1 = e.1 := by
  simp [extrinsicCNHood_def, Finset.mem_erase]

/-- Edge-membership form of `QCBaseMatrix.mem_extrinsicCNHood_iff`. -/
theorem mem_extrinsicCNHood_iff_mem_edges {H : QCBaseMatrix m n} {e e' : Fin m × Fin n} :
    e' ∈ H.extrinsicCNHood e ↔ e' ∈ H.edges ∧ e'.1 = e.1 ∧ e' ≠ e := by
  simp only [extrinsicCNHood_def, Finset.mem_erase, mem_cnHood_iff_mem_edges]
  tauto

/-- Protograph handshaking identity on variable nodes: the sum of all variable-node degrees equals
the total number of active base edges. -/
theorem sum_vnDeg_eq_card_edges (H : QCBaseMatrix m n) :
    ∑ j : Fin n, H.vnDeg j = H.edges.card := by
  simp only [vnDeg_def, vnHood_def]
  exact (Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := H.edges)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm

/-- Protograph handshaking identity on check nodes: the sum of all check-node degrees equals
the total number of active base edges. -/
theorem sum_cnDeg_eq_card_edges (H : QCBaseMatrix m n) :
    ∑ i : Fin m, H.cnDeg i = H.edges.card := by
  simp only [cnDeg_def, cnHood_def]
  exact (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := H.edges)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm

/-- Equality of variable-side and check-side degree sums in a protograph base matrix. -/
theorem sum_vnDeg_eq_sum_cnDeg (H : QCBaseMatrix m n) :
    ∑ j : Fin n, H.vnDeg j = ∑ i : Fin m, H.cnDeg i :=
  H.sum_vnDeg_eq_card_edges.trans H.sum_cnDeg_eq_card_edges.symm

/-- Extrinsic variable-node degree formula: for an active edge `e ∈ H.edges`, the extrinsic
variable neighborhood has cardinality `H.vnDeg e.2 - 1`. -/
theorem card_extrinsicVNHood {H : QCBaseMatrix m n} {e : Fin m × Fin n} (he : e ∈ H.edges) :
    (H.extrinsicVNHood e).card = H.vnDeg e.2 - 1 := by
  rw [extrinsicVNHood_def, vnDeg_def]
  exact Finset.card_erase_of_mem (mem_vnHood_iff_mem_edges.mpr ⟨he, rfl⟩)

/-- Additive form of `QCBaseMatrix.card_extrinsicVNHood`. -/
theorem card_extrinsicVNHood_add_one {H : QCBaseMatrix m n} {e : Fin m × Fin n}
    (he : e ∈ H.edges) :
    (H.extrinsicVNHood e).card + 1 = H.vnDeg e.2 := by
  rw [extrinsicVNHood_def, vnDeg_def]
  exact Finset.card_erase_add_one (mem_vnHood_iff_mem_edges.mpr ⟨he, rfl⟩)

/-- Extrinsic check-node degree formula: for an active edge `e ∈ H.edges`, the extrinsic check
neighborhood has cardinality `H.cnDeg e.1 - 1`. -/
theorem card_extrinsicCNHood {H : QCBaseMatrix m n} {e : Fin m × Fin n} (he : e ∈ H.edges) :
    (H.extrinsicCNHood e).card = H.cnDeg e.1 - 1 := by
  rw [extrinsicCNHood_def, cnDeg_def]
  exact Finset.card_erase_of_mem (mem_cnHood_iff_mem_edges.mpr ⟨he, rfl⟩)

/-- Additive form of `QCBaseMatrix.card_extrinsicCNHood`. -/
theorem card_extrinsicCNHood_add_one {H : QCBaseMatrix m n} {e : Fin m × Fin n}
    (he : e ∈ H.edges) :
    (H.extrinsicCNHood e).card + 1 = H.cnDeg e.1 := by
  rw [extrinsicCNHood_def, cnDeg_def]
  exact Finset.card_erase_add_one (mem_cnHood_iff_mem_edges.mpr ⟨he, rfl⟩)

/-- A protograph base matrix `H : QCBaseMatrix m n` is `(dv, dc)`-regular if every variable node
has degree `dv` and every check node has degree `dc`. -/
def IsRegular (H : QCBaseMatrix m n) (dv dc : ℕ) : Prop :=
  (∀ j : Fin n, H.vnDeg j = dv) ∧ (∀ i : Fin m, H.cnDeg i = dc)

/-- Definitional unfolding of `QCBaseMatrix.IsRegular`. -/
theorem isRegular_def (H : QCBaseMatrix m n) (dv dc : ℕ) :
    H.IsRegular dv dc = ((∀ j : Fin n, H.vnDeg j = dv) ∧ (∀ i : Fin m, H.cnDeg i = dc)) := by
  rfl

/-- Logical characterization of `QCBaseMatrix.IsRegular`. -/
@[grind =]
theorem isRegular_iff {H : QCBaseMatrix m n} {dv dc : ℕ} :
    H.IsRegular dv dc ↔ (∀ j : Fin n, H.vnDeg j = dv) ∧ (∀ i : Fin m, H.cnDeg i = dc) := by
  rfl

/-- In a `(dv, dc)`-regular base matrix, the active edge count equals `n * dv`. -/
theorem IsRegular.card_edges_eq_mul_vn {H : QCBaseMatrix m n} {dv dc : ℕ}
    (hreg : H.IsRegular dv dc) : H.edges.card = n * dv := by
  rw [← H.sum_vnDeg_eq_card_edges]
  simp [hreg.1]

/-- In a `(dv, dc)`-regular base matrix, the active edge count equals `m * dc`. -/
theorem IsRegular.card_edges_eq_mul_cn {H : QCBaseMatrix m n} {dv dc : ℕ}
    (hreg : H.IsRegular dv dc) : H.edges.card = m * dc := by
  rw [← H.sum_cnDeg_eq_card_edges]
  simp [hreg.2]

end Protograph

end QCBaseMatrix

/-! ### 2. Cyclic Shift Permutation Matrices -/

section CyclicShift

private lemma fin_zmod_cast_eq_iff {Z : ℕ} (a b : Fin Z) :
    (a : ZMod Z) = (b : ZMod Z) ↔ a = b := by
  rw [ZMod.natCast_eq_natCast_iff]
  change a.val % Z = b.val % Z ↔ a = b
  rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt, Fin.ext_iff]

private lemma fin_zmod_add_natCast_eq {Z : ℕ} [NeZero Z] (r : Fin Z) (s : ℕ) :
    ((⟨(r.val + s) % Z, Nat.mod_lt _ (NeZero.pos Z)⟩ : Fin Z) : ZMod Z) =
      (r : ZMod Z) + (s : ZMod Z) := by
  simp [ZMod.natCast_mod, Nat.cast_add]

private lemma fin_zmod_sub_natCast_eq {Z : ℕ} [NeZero Z] (c : Fin Z) (s : ℕ) :
    ((⟨((c : ZMod Z) - (s : ZMod Z)).val, ZMod.val_lt _⟩ : Fin Z) : ZMod Z) =
      (c : ZMod Z) - (s : ZMod Z) :=
  ZMod.natCast_zmod_val _

/-- The `Z × Z` cyclic shift permutation matrix over `ZMod 2` with shift `s`, having entry `1` at
`(r, c)` whenever `c ≡ r + s [ZMOD Z]` and `0` otherwise. -/
def cyclicShiftMatrix (Z : ℕ) (s : ℕ) : Matrix (Fin Z) (Fin Z) (ZMod 2) :=
  Matrix.of fun r c : Fin Z ↦
    if (c : ZMod Z) = (r : ZMod Z) + (s : ZMod Z) then 1 else 0

/-- Definitional unfolding of `cyclicShiftMatrix`. -/
theorem cyclicShiftMatrix_def (Z : ℕ) (s : ℕ) :
    cyclicShiftMatrix Z s =
      Matrix.of fun r c : Fin Z ↦
        if (c : ZMod Z) = (r : ZMod Z) + (s : ZMod Z) then 1 else 0 := by
  rfl

/-- Entry evaluation of `cyclicShiftMatrix`. -/
@[simp]
theorem cyclicShiftMatrix_apply (Z : ℕ) (s : ℕ) (r c : Fin Z) :
    cyclicShiftMatrix Z s r c =
      if (c : ZMod Z) = (r : ZMod Z) + (s : ZMod Z) then 1 else 0 := by
  rfl

/-- Nonzero entries in row `r` of `cyclicShiftMatrix Z s` occur uniquely at column
`⟨(r.val + s) % Z, _⟩`. -/
theorem cyclicShiftMatrix_ne_zero_iff (Z : ℕ) [NeZero Z] (s : ℕ) (r c : Fin Z) :
    cyclicShiftMatrix Z s r c ≠ 0 ↔
      c = ⟨(r.val + s) % Z, Nat.mod_lt _ (NeZero.pos Z)⟩ := by
  have hiff : (c : ZMod Z) = (r : ZMod Z) + (s : ZMod Z) ↔
      c = ⟨(r.val + s) % Z, Nat.mod_lt _ (NeZero.pos Z)⟩ := by
    rw [← fin_zmod_add_natCast_eq r s, fin_zmod_cast_eq_iff]
  rw [cyclicShiftMatrix_apply]
  split_ifs with hcond
  · simp [hiff.mp hcond]
  · simp [mt hiff.mpr hcond]

/-- Nonzero entries in column `c` of `cyclicShiftMatrix Z s` occur uniquely at row
`⟨((c : ZMod Z) - (s : ZMod Z)).val, _⟩`. -/
theorem cyclicShiftMatrix_col_ne_zero_iff (Z : ℕ) [NeZero Z] (s : ℕ) (r c : Fin Z) :
    cyclicShiftMatrix Z s r c ≠ 0 ↔
      r = ⟨((c : ZMod Z) - (s : ZMod Z)).val, ZMod.val_lt _⟩ := by
  have hiff : (c : ZMod Z) = (r : ZMod Z) + (s : ZMod Z) ↔
      r = ⟨((c : ZMod Z) - (s : ZMod Z)).val, ZMod.val_lt _⟩ := by
    rw [eq_comm, ← eq_sub_iff_add_eq]
    conv_lhs => rw [← fin_zmod_sub_natCast_eq c s]
    exact fin_zmod_cast_eq_iff _ _
  rw [cyclicShiftMatrix_apply]
  split_ifs with hcond
  · simp [hiff.mp hcond]
  · simp [mt hiff.mpr hcond]

/-- Zero cyclic shift yields the identity matrix. -/
@[simp]
theorem cyclicShiftMatrix_zero (Z : ℕ) :
    cyclicShiftMatrix Z 0 = 1 := by
  ext r c
  rw [cyclicShiftMatrix_apply, Matrix.one_apply]
  have hiff : (c : ZMod Z) = (r : ZMod Z) + ((0 : ℕ) : ZMod Z) ↔ r = c := by
    rw [Nat.cast_zero, add_zero, eq_comm, fin_zmod_cast_eq_iff]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd (hiff.mp h₁) h₂
  · exact absurd (hiff.mpr h₂) h₁
  · rfl

/-- Cyclic shift matrices depend only on the shift modulo `Z`. -/
theorem cyclicShiftMatrix_mod (Z : ℕ) (s : ℕ) :
    cyclicShiftMatrix Z (s % Z) = cyclicShiftMatrix Z s := by
  ext r c
  simp only [cyclicShiftMatrix_apply, ZMod.natCast_mod]

/-- Pointwise action of `cyclicShiftMatrix Z s` on a vector `v : Fin Z → ZMod 2` shifts indices
cyclically by `s mod Z`. -/
@[simp]
theorem cyclicShiftMatrix_mulVec_apply (Z : ℕ) [NeZero Z] (s : ℕ)
    (v : Fin Z → ZMod 2) (r : Fin Z) :
    (cyclicShiftMatrix Z s *ᵥ v) r =
      v ⟨(r.val + s) % Z, Nat.mod_lt _ (NeZero.pos Z)⟩ := by
  simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply]
  let c₀ : Fin Z := ⟨(r.val + s) % Z, Nat.mod_lt _ (NeZero.pos Z)⟩
  rw [Finset.sum_eq_single c₀]
  · have hc₀ : cyclicShiftMatrix Z s r c₀ = 1 := by
      have hne := (cyclicShiftMatrix_ne_zero_iff Z s r c₀).mpr rfl
      rw [cyclicShiftMatrix_apply] at hne ⊢
      split_ifs at hne ⊢ <;> simp_all
    rw [hc₀, one_mul]
  · intro c _ hc
    have hzero : cyclicShiftMatrix Z s r c = 0 :=
      not_ne_iff.mp ((cyclicShiftMatrix_ne_zero_iff Z s r c).not.mpr hc)
    rw [hzero, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ c₀) hmem

/-- Matrix-vector multiplication by `cyclicShiftMatrix Z s`. -/
theorem cyclicShiftMatrix_mulVec (Z : ℕ) [NeZero Z] (s : ℕ) (v : Fin Z → ZMod 2) :
    cyclicShiftMatrix Z s *ᵥ v =
      fun r ↦ v ⟨(r.val + s) % Z, Nat.mod_lt _ (NeZero.pos Z)⟩ :=
  funext (cyclicShiftMatrix_mulVec_apply Z s v)

/-- Multiplicative homomorphism property of cyclic shift permutation matrices:
`cyclicShiftMatrix Z (s₁ + s₂) = cyclicShiftMatrix Z s₁ * cyclicShiftMatrix Z s₂`. -/
theorem cyclicShiftMatrix_add (Z : ℕ) [NeZero Z] (s₁ s₂ : ℕ) :
    cyclicShiftMatrix Z (s₁ + s₂) = cyclicShiftMatrix Z s₁ * cyclicShiftMatrix Z s₂ := by
  ext r c
  have hmul : (cyclicShiftMatrix Z s₁ * cyclicShiftMatrix Z s₂) r c =
      (cyclicShiftMatrix Z s₁ *ᵥ fun k ↦ cyclicShiftMatrix Z s₂ k c) r := by
    rw [Matrix.mul_apply, Matrix.mulVec_apply, dotProduct]
    rfl
  rw [hmul, cyclicShiftMatrix_mulVec_apply, cyclicShiftMatrix_apply, cyclicShiftMatrix_apply]
  congr 1
  simp only [ZMod.natCast_mod, Nat.cast_add, add_assoc]

/-- The support of row `r` of `cyclicShiftMatrix Z s` is a singleton. -/
theorem filter_cyclicShiftMatrix_row_ne_zero (Z : ℕ) [NeZero Z] (s : ℕ) (r : Fin Z) :
    Finset.univ.filter (fun c : Fin Z ↦ cyclicShiftMatrix Z s r c ≠ 0) =
      {⟨(r.val + s) % Z, Nat.mod_lt _ (NeZero.pos Z)⟩} := by
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact cyclicShiftMatrix_ne_zero_iff Z s r c

/-- Every row of `cyclicShiftMatrix Z s` has support cardinality `1`. -/
theorem card_filter_cyclicShiftMatrix_row_ne_zero (Z : ℕ) [NeZero Z] (s : ℕ) (r : Fin Z) :
    (Finset.univ.filter (fun c : Fin Z ↦ cyclicShiftMatrix Z s r c ≠ 0)).card = 1 := by
  rw [filter_cyclicShiftMatrix_row_ne_zero, Finset.card_singleton]

/-- Every row of `cyclicShiftMatrix Z s` has Hamming weight `1`. -/
@[simp]
theorem hammingNorm_row_cyclicShiftMatrix (Z : ℕ) [NeZero Z] (s : ℕ) (r : Fin Z) :
    hammingNorm ((cyclicShiftMatrix Z s).row r) = 1 :=
  card_filter_cyclicShiftMatrix_row_ne_zero Z s r

/-- The support of column `c` of `cyclicShiftMatrix Z s` is a singleton. -/
theorem filter_cyclicShiftMatrix_col_ne_zero (Z : ℕ) [NeZero Z] (s : ℕ) (c : Fin Z) :
    Finset.univ.filter (fun r : Fin Z ↦ cyclicShiftMatrix Z s r c ≠ 0) =
      {⟨((c : ZMod Z) - (s : ZMod Z)).val, ZMod.val_lt _⟩} := by
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact cyclicShiftMatrix_col_ne_zero_iff Z s r c

/-- Every column of `cyclicShiftMatrix Z s` has support cardinality `1`. -/
theorem card_filter_cyclicShiftMatrix_col_ne_zero (Z : ℕ) [NeZero Z] (s : ℕ) (c : Fin Z) :
    (Finset.univ.filter (fun r : Fin Z ↦ cyclicShiftMatrix Z s r c ≠ 0)).card = 1 := by
  rw [filter_cyclicShiftMatrix_col_ne_zero, Finset.card_singleton]

/-- Every column of `cyclicShiftMatrix Z s` has Hamming weight `1`. -/
@[simp]
theorem hammingNorm_col_cyclicShiftMatrix (Z : ℕ) [NeZero Z] (s : ℕ) (c : Fin Z) :
    hammingNorm ((cyclicShiftMatrix Z s).col c) = 1 :=
  card_filter_cyclicShiftMatrix_col_ne_zero Z s c

end CyclicShift

/-! ### 3. Lifted Parity-Check Matrices and Binary QC-LDPC Codes -/

namespace QCBaseMatrix

section Lifting

variable {m n : ℕ}

/-- The lifted parity-check matrix of `H : QCBaseMatrix m n` with lifting factor `Z`, replacing
each `-1` entry by a `Z × Z` zero block and each nonnegative entry `s` by
`cyclicShiftMatrix Z s.toNat`. -/
def liftedParityCheck (H : QCBaseMatrix m n) (Z : ℕ) :
    Matrix (Fin m × Fin Z) (Fin n × Fin Z) (ZMod 2) :=
  Matrix.of fun ir jc ↦
    if 0 ≤ H.entry ir.1 jc.1 then
      cyclicShiftMatrix Z (H.entry ir.1 jc.1).toNat ir.2 jc.2
    else 0

/-- Definitional unfolding of `QCBaseMatrix.liftedParityCheck`. -/
theorem liftedParityCheck_def (H : QCBaseMatrix m n) (Z : ℕ) :
    H.liftedParityCheck Z =
      Matrix.of fun ir jc ↦
        if 0 ≤ H.entry ir.1 jc.1 then
          cyclicShiftMatrix Z (H.entry ir.1 jc.1).toNat ir.2 jc.2
        else 0 := by
  rfl

/-- Block-circulant cyclic-shift form of `QCBaseMatrix.liftedParityCheck`. -/
theorem liftedParityCheck_apply_eq_cyclicShiftMatrix (H : QCBaseMatrix m n) (Z : ℕ)
    (i : Fin m) (r : Fin Z) (j : Fin n) (c : Fin Z) :
    H.liftedParityCheck Z (i, r) (j, c) =
      if 0 ≤ H.entry i j then
        cyclicShiftMatrix Z (H.entry i j).toNat r c
      else 0 := by
  rfl

/-- Simplified entry evaluation of `QCBaseMatrix.liftedParityCheck`. -/
@[simp]
theorem liftedParityCheck_apply (H : QCBaseMatrix m n) (Z : ℕ)
    (ir : Fin m × Fin Z) (jc : Fin n × Fin Z) :
    H.liftedParityCheck Z ir jc =
      if 0 ≤ H.entry ir.1 jc.1 then
        if (jc.2 : ZMod Z) = (ir.2 : ZMod Z) + ((H.entry ir.1 jc.1).toNat : ZMod Z) then
          1
        else 0
      else 0 := by
  rfl

/-- Entries of `H.liftedParityCheck Z` in blocks with `H.entry i j = -1` vanish identically. -/
theorem liftedParityCheck_apply_of_eq_neg_one {H : QCBaseMatrix m n} (Z : ℕ)
    {i : Fin m} {j : Fin n} (hij : H.entry i j = -1) (r c : Fin Z) :
    H.liftedParityCheck Z (i, r) (j, c) = 0 := by
  simp [liftedParityCheck_apply, hij]

/-- The binary quasi-cyclic LDPC linear code obtained by lifting `H : QCBaseMatrix m n` with
lifting factor `Z`, defined as the kernel `(H.liftedParityCheck Z).checkedBy`. -/
def liftedCode (H : QCBaseMatrix m n) (Z : ℕ) :
    TauCeti.LinearCode (ZMod 2) (Fin n × Fin Z) :=
  (H.liftedParityCheck Z).checkedBy

/-- Definitional unfolding of `QCBaseMatrix.liftedCode`. -/
theorem liftedCode_def (H : QCBaseMatrix m n) (Z : ℕ) :
    H.liftedCode Z = (H.liftedParityCheck Z).checkedBy := by
  rfl

/-- `H.liftedParityCheck Z` is a parity-check matrix for `H.liftedCode Z`. -/
theorem isParityCheckMatrix_liftedParityCheck (H : QCBaseMatrix m n) (Z : ℕ) :
    (H.liftedCode Z).IsParityCheckMatrix (H.liftedParityCheck Z) :=
  Matrix.isParityCheckMatrix_checkedBy (H.liftedParityCheck Z)

/-- The Euclidean dual of `H.liftedCode Z` equals the row space generated by
`H.liftedParityCheck Z`. -/
theorem euclideanDual_liftedCode_eq_generatedBy (H : QCBaseMatrix m n) (Z : ℕ) :
    (H.liftedCode Z).euclideanDual = (H.liftedParityCheck Z).generatedBy := by
  rw [liftedCode_def, Matrix.checkedBy_eq_euclideanDual_generatedBy,
    Submodule.euclideanDual_euclideanDual]

/-- `H.liftedParityCheck Z` is a generator matrix for the Euclidean dual of `H.liftedCode Z`. -/
theorem isGeneratorMatrix_euclideanDual_liftedParityCheck (H : QCBaseMatrix m n) (Z : ℕ) :
    TauCeti.LinearCode.IsGeneratorMatrix (H.liftedCode Z).euclideanDual
      (H.liftedParityCheck Z) :=
  TauCeti.LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual.mp
    (H.isParityCheckMatrix_liftedParityCheck Z)

private lemma liftedParityCheck_mulVec_apply (H : QCBaseMatrix m n) (Z : ℕ) [NeZero Z]
    (b : Fin n × Fin Z → ZMod 2) (i : Fin m) (r : Fin Z) :
    ((H.liftedParityCheck Z) *ᵥ b) (i, r) =
      ∑ e ∈ H.cnHood i,
        b (e.2, ⟨(r.val + (H.entry e.1 e.2).toNat) % Z, Nat.mod_lt _ (NeZero.pos Z)⟩) := by
  simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply]
  rw [Fintype.sum_prod_type]
  have hcol : ∀ j : Fin n,
      (∑ c : Fin Z, H.liftedParityCheck Z (i, r) (j, c) * b (j, c)) =
        if 0 ≤ H.entry i j then
          b (j, ⟨(r.val + (H.entry i j).toNat) % Z, Nat.mod_lt _ (NeZero.pos Z)⟩)
        else 0 := by
    intro j
    split_ifs with hnonneg
    · have hrow : (∑ c : Fin Z, H.liftedParityCheck Z (i, r) (j, c) * b (j, c)) =
          (cyclicShiftMatrix Z (H.entry i j).toNat *ᵥ fun c ↦ b (j, c)) r := by
        simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [liftedParityCheck_apply_eq_cyclicShiftMatrix]
        split_ifs
        rfl
      rw [hrow, cyclicShiftMatrix_mulVec_apply]
    · simp [hnonneg]
  simp_rw [hcol, ← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ ↦ (i, j)) ?_ ?_ ?_ ?_
  · intro j hj
    exact mem_cnHood_iff.mpr ⟨(Finset.mem_filter.mp hj).2, rfl⟩
  · intro j₁ _ j₂ _ hj
    exact (Prod.ext_iff.mp hj).2
  · intro e he
    rcases mem_cnHood_iff.mp he with ⟨hnonneg, rfl⟩
    exact ⟨e.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnonneg⟩, rfl⟩
  · intro j _
    rfl

/-- Protograph parity-check characterization of `H.liftedCode Z`: a lifted word `b` belongs to
`H.liftedCode Z` if and only if for every check node `(i, r)`, the parity sum over active edges
`e ∈ H.cnHood i` of the cyclically shifted bits `b (e.2, (r + shift(e)) mod Z)` vanishes. -/
theorem mem_liftedCode_iff {H : QCBaseMatrix m n} {Z : ℕ} [NeZero Z]
    {b : Fin n × Fin Z → ZMod 2} :
    b ∈ H.liftedCode Z ↔
      ∀ (i : Fin m) (r : Fin Z),
        ∑ e ∈ H.cnHood i,
          b (e.2, ⟨(r.val + (H.entry e.1 e.2).toNat) % Z, Nat.mod_lt _ (NeZero.pos Z)⟩) = 0 := by
  rw [liftedCode_def, Matrix.mem_checkedBy_iff, funext_iff, Prod.forall]
  refine forall₂_congr fun i r ↦ ?_
  rw [liftedParityCheck_mulVec_apply, Pi.zero_apply]

/-- Quasi-cyclic symmetry: shifting every variable block of a codeword `b ∈ H.liftedCode Z`
cyclically by `k` yields another codeword in `H.liftedCode Z`. -/
theorem mem_liftedCode_blockShift {H : QCBaseMatrix m n} {Z : ℕ} [NeZero Z]
    {b : Fin n × Fin Z → ZMod 2} (hb : b ∈ H.liftedCode Z) (k : ℕ) :
    (fun jc : Fin n × Fin Z ↦
      b (jc.1, ⟨(jc.2.val + k) % Z, Nat.mod_lt _ (NeZero.pos Z)⟩)) ∈ H.liftedCode Z := by
  rw [mem_liftedCode_iff] at hb ⊢
  intro i r
  let r' : Fin Z := ⟨(r.val + k) % Z, Nat.mod_lt _ (NeZero.pos Z)⟩
  have hshift : ∀ e : Fin m × Fin n,
      (⟨(((r.val + (H.entry e.1 e.2).toNat) % Z + k) % Z),
        Nat.mod_lt _ (NeZero.pos Z)⟩ : Fin Z) =
        ⟨(r'.val + (H.entry e.1 e.2).toNat) % Z, Nat.mod_lt _ (NeZero.pos Z)⟩ := by
    intro e
    ext
    dsimp [r']
    rw [Nat.mod_add_mod, Nat.mod_add_mod, add_right_comm]
  simpa only [hshift] using hb i r'

/-- The support of row `ir` of `H.liftedParityCheck Z` has cardinality equal to the base
check-node degree `H.cnDeg ir.1`. -/
theorem card_filter_liftedParityCheck_row_ne_zero (H : QCBaseMatrix m n) (Z : ℕ) [NeZero Z]
    (ir : Fin m × Fin Z) :
    (Finset.univ.filter (fun jc : Fin n × Fin Z ↦ H.liftedParityCheck Z ir jc ≠ 0)).card =
      H.cnDeg ir.1 := by
  rw [cnDeg_def]
  symm
  refine Finset.card_bij
    (fun e _ ↦ (e.2, ⟨(ir.2.val + (H.entry e.1 e.2).toNat) % Z, Nat.mod_lt _ (NeZero.pos Z)⟩))
    ?_ ?_ ?_
  · intro e he
    rcases mem_cnHood_iff.mp he with ⟨hnonneg, he1⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hmat : H.liftedParityCheck Z ir
        (e.2, ⟨(ir.2.val + (H.entry e.1 e.2).toNat) % Z, Nat.mod_lt _ (NeZero.pos Z)⟩) =
        cyclicShiftMatrix Z (H.entry ir.1 e.2).toNat ir.2
          ⟨(ir.2.val + (H.entry ir.1 e.2).toNat) % Z, Nat.mod_lt _ (NeZero.pos Z)⟩ := by
      rcases ir with ⟨i, r⟩
      dsimp at he1
      subst he1
      rw [liftedParityCheck_apply_eq_cyclicShiftMatrix]
      split_ifs
      rfl
    rw [hmat]
    exact (cyclicShiftMatrix_ne_zero_iff Z (H.entry ir.1 e.2).toNat ir.2 _).mpr rfl
  · intro e₁ he₁ e₂ he₂ heq
    exact Prod.ext ((mem_cnHood_iff.mp he₁).2.trans (mem_cnHood_iff.mp he₂).2.symm)
      (Prod.ext_iff.mp heq).1
  · intro jc hjc
    have hne : H.liftedParityCheck Z ir jc ≠ 0 := (Finset.mem_filter.mp hjc).2
    rcases ir with ⟨i, r⟩
    rcases jc with ⟨j, c⟩
    rw [liftedParityCheck_apply_eq_cyclicShiftMatrix] at hne
    split_ifs at hne with hnonneg
    · have hc : c = ⟨(r.val + (H.entry i j).toNat) % Z, Nat.mod_lt _ (NeZero.pos Z)⟩ :=
        (cyclicShiftMatrix_ne_zero_iff Z (H.entry i j).toNat r c).mp hne
      refine ⟨(i, j), mem_cnHood_iff.mpr ⟨hnonneg, rfl⟩, ?_⟩
      exact Prod.ext rfl hc.symm
    · exact absurd rfl hne

/-- Every row `(i, r)` of `H.liftedParityCheck Z` has Hamming weight equal to `H.cnDeg i`. -/
@[simp]
theorem hammingNorm_row_liftedParityCheck (H : QCBaseMatrix m n) (Z : ℕ) [NeZero Z]
    (ir : Fin m × Fin Z) :
    hammingNorm ((H.liftedParityCheck Z).row ir) = H.cnDeg ir.1 :=
  card_filter_liftedParityCheck_row_ne_zero H Z ir

/-- The support of column `jc` of `H.liftedParityCheck Z` has cardinality equal to the base
variable-node degree `H.vnDeg jc.1`. -/
theorem card_filter_liftedParityCheck_col_ne_zero (H : QCBaseMatrix m n) (Z : ℕ) [NeZero Z]
    (jc : Fin n × Fin Z) :
    (Finset.univ.filter (fun ir : Fin m × Fin Z ↦ H.liftedParityCheck Z ir jc ≠ 0)).card =
      H.vnDeg jc.1 := by
  rw [vnDeg_def]
  symm
  refine Finset.card_bij
    (fun e _ ↦ (e.1,
      ⟨((jc.2 : ZMod Z) - ((H.entry e.1 e.2).toNat : ZMod Z)).val, ZMod.val_lt _⟩))
    ?_ ?_ ?_
  · intro e he
    rcases mem_vnHood_iff.mp he with ⟨hnonneg, he2⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hmat : H.liftedParityCheck Z
        (e.1, ⟨((jc.2 : ZMod Z) - ((H.entry e.1 e.2).toNat : ZMod Z)).val, ZMod.val_lt _⟩) jc =
        cyclicShiftMatrix Z (H.entry e.1 jc.1).toNat
          ⟨((jc.2 : ZMod Z) - ((H.entry e.1 jc.1).toNat : ZMod Z)).val, ZMod.val_lt _⟩ jc.2 := by
      rcases jc with ⟨j, c⟩
      dsimp at he2
      subst he2
      rw [liftedParityCheck_apply_eq_cyclicShiftMatrix]
      split_ifs
      rfl
    rw [hmat]
    exact (cyclicShiftMatrix_col_ne_zero_iff Z (H.entry e.1 jc.1).toNat _ jc.2).mpr rfl
  · intro e₁ he₁ e₂ he₂ heq
    exact Prod.ext (Prod.ext_iff.mp heq).1
      ((mem_vnHood_iff.mp he₁).2.trans (mem_vnHood_iff.mp he₂).2.symm)
  · intro ir hir
    have hne : H.liftedParityCheck Z ir jc ≠ 0 := (Finset.mem_filter.mp hir).2
    rcases ir with ⟨i, r⟩
    rcases jc with ⟨j, c⟩
    rw [liftedParityCheck_apply_eq_cyclicShiftMatrix] at hne
    split_ifs at hne with hnonneg
    · have hr : r = ⟨((c : ZMod Z) - ((H.entry i j).toNat : ZMod Z)).val, ZMod.val_lt _⟩ :=
        (cyclicShiftMatrix_col_ne_zero_iff Z (H.entry i j).toNat r c).mp hne
      refine ⟨(i, j), mem_vnHood_iff.mpr ⟨hnonneg, rfl⟩, ?_⟩
      exact Prod.ext rfl hr.symm
    · exact absurd rfl hne

/-- Every column `(j, c)` of `H.liftedParityCheck Z` has Hamming weight equal to `H.vnDeg j`. -/
@[simp]
theorem hammingNorm_col_liftedParityCheck (H : QCBaseMatrix m n) (Z : ℕ) [NeZero Z]
    (jc : Fin n × Fin Z) :
    hammingNorm ((H.liftedParityCheck Z).col jc) = H.vnDeg jc.1 :=
  card_filter_liftedParityCheck_col_ne_zero H Z jc

/-- The total number of nonzero entries in `H.liftedParityCheck Z` equals `Z * H.edges.card`. -/
theorem card_filter_liftedParityCheck_ne_zero (H : QCBaseMatrix m n) (Z : ℕ) [NeZero Z] :
    (Finset.univ.filter (fun p : (Fin m × Fin Z) × (Fin n × Fin Z) ↦
      H.liftedParityCheck Z p.1 p.2 ≠ 0)).card = Z * H.edges.card := by
  let S : Finset ((Fin m × Fin Z) × (Fin n × Fin Z)) :=
    Finset.univ.filter (fun p ↦ H.liftedParityCheck Z p.1 p.2 ≠ 0)
  have hfib : S.card = ∑ ir : Fin m × Fin Z, (S.filter (fun p ↦ p.1 = ir)).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
  have hrow : ∀ ir : Fin m × Fin Z, (S.filter (fun p ↦ p.1 = ir)).card = H.cnDeg ir.1 := by
    intro ir
    rw [← card_filter_liftedParityCheck_row_ne_zero H Z ir]
    refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpS, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hpS).2⟩
    · intro p₁ hp₁ p₂ hp₂ hsnd
      exact Prod.ext
        ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) hsnd
    · intro jc hjc
      exact ⟨(ir, jc), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hjc).2⟩, rfl⟩, rfl⟩
  rw [hfib]
  simp_rw [hrow]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    ← Finset.mul_sum, H.sum_cnDeg_eq_card_edges]

/-- Rank-nullity dimension lower bound for lifted QC-LDPC codes:
`(n - m) * Z ≤ Module.finrank (ZMod 2) (H.liftedCode Z)`. -/
theorem sub_mul_le_finrank_liftedCode (H : QCBaseMatrix m n) (Z : ℕ) :
    (n - m) * Z ≤ Module.finrank (ZMod 2) (H.liftedCode Z) := by
  rw [liftedCode_def, Matrix.finrank_checkedBy, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]
  have hle : (H.liftedParityCheck Z).rank ≤ m * Z := by
    simpa [Fintype.card_prod] using (H.liftedParityCheck Z).rank_le_card_height
  rw [Nat.sub_mul]
  omega

end Lifting

end QCBaseMatrix

/-- Lifting any `(dv, dc)`-regular protograph base matrix `H : QCBaseMatrix m n` by `0 < Z`
produces a `(dv, dc)`-biregular parity-check matrix `H.liftedParityCheck Z`. -/
theorem isTannerBiregular_liftedParityCheck {m n dv dc Z : ℕ}
    (H : QCBaseMatrix m n) (hreg : H.IsRegular dv dc) (hZ : 0 < Z) :
    PaperLib.Matrix.IsTannerBiregular (H.liftedParityCheck Z) dv dc := by
  have : NeZero Z := ⟨Nat.ne_of_gt hZ⟩
  rw [QCBaseMatrix.isRegular_iff] at hreg
  rw [PaperLib.Matrix.isTannerBiregular_iff]
  simp_rw [PaperLib.Matrix.tannerVarNeighbors_def, PaperLib.Matrix.tannerChkNeighbors_def]
  exact ⟨fun jc ↦ (H.card_filter_liftedParityCheck_col_ne_zero Z jc).trans (hreg.1 jc.1),
    fun ir ↦ (H.card_filter_liftedParityCheck_row_ne_zero Z ir).trans (hreg.2 ir.1)⟩

/-! ### 4. Concrete Non-Degenerate `(2, 4)`-Regular QC-LDPC Example -/

section RegularExample

/-- A standard `(2, 4)`-regular protograph base matrix `[[0, 1, 2, 3], [1, 2, 3, 0]]` of size
`2 × 4` with entry `(i + j) mod 4`. -/
def stdRegularBaseMatrix : QCBaseMatrix 2 4 where
  entry i j := ((i.val + j.val) % 4 : ℤ)
  valid i j := by omega

/-- Definitional unfolding of `stdRegularBaseMatrix`. -/
theorem stdRegularBaseMatrix_def :
    stdRegularBaseMatrix =
      ⟨fun i j ↦ ((i.val + j.val) % 4 : ℤ), fun i j ↦ by omega⟩ := by
  rfl

/-- Entry evaluation of `stdRegularBaseMatrix`. -/
@[simp]
theorem stdRegularBaseMatrix_apply (i : Fin 2) (j : Fin 4) :
    stdRegularBaseMatrix.entry i j = ((i.val + j.val) % 4 : ℤ) := by
  rfl

/-- `stdRegularBaseMatrix` is `(2, 4)`-regular: every variable node has degree `2` and every
check node has degree `4`. -/
theorem isRegular_stdRegularBaseMatrix : stdRegularBaseMatrix.IsRegular 2 4 := by
  rw [QCBaseMatrix.isRegular_iff]
  constructor
  · intro j
    fin_cases j <;> decide
  · intro i
    fin_cases i <;> decide

/-- The `(2, 4)`-regular binary QC-LDPC code of block length `16` obtained by lifting
`stdRegularBaseMatrix` with lifting factor `Z = 4`. -/
def stdRegularLiftedCode : TauCeti.LinearCode (ZMod 2) (Fin 4 × Fin 4) :=
  stdRegularBaseMatrix.liftedCode 4

/-- Definitional unfolding of `stdRegularLiftedCode`. -/
theorem stdRegularLiftedCode_def :
    stdRegularLiftedCode = stdRegularBaseMatrix.liftedCode 4 := by
  rfl

/-- Dimension lower bound `8 ≤ Module.finrank (ZMod 2) stdRegularLiftedCode`. -/
theorem le_finrank_stdRegularLiftedCode :
    8 ≤ Module.finrank (ZMod 2) stdRegularLiftedCode := by
  rw [stdRegularLiftedCode_def]
  exact stdRegularBaseMatrix.sub_mul_le_finrank_liftedCode 4

/-- `stdRegularLiftedCode` has strictly positive $\mathbb{F}_2$-dimension. -/
theorem finrank_stdRegularLiftedCode_pos :
    0 < Module.finrank (ZMod 2) stdRegularLiftedCode :=
  lt_of_lt_of_le (by decide) le_finrank_stdRegularLiftedCode

/-- An explicit weight-`4` nonzero codeword in `stdRegularLiftedCode`, supported on
`{(0, 0), (1, 1), (0, 2), (1, 3)}`. -/
def stdRegularCodeword : Fin 4 × Fin 4 → ZMod 2 :=
  fun jc ↦ if jc.1.val < 2 ∧ (jc.1.val + jc.2.val) % 2 = 0 then 1 else 0

/-- Definitional unfolding of `stdRegularCodeword`. -/
theorem stdRegularCodeword_def :
    stdRegularCodeword = fun jc : Fin 4 × Fin 4 ↦
      if jc.1.val < 2 ∧ (jc.1.val + jc.2.val) % 2 = 0 then 1 else 0 := by
  rfl

/-- `stdRegularCodeword` has Hamming weight `4`. -/
theorem hammingNorm_stdRegularCodeword : hammingNorm stdRegularCodeword = 4 := by
  decide

/-- `stdRegularCodeword` is nonzero. -/
theorem stdRegularCodeword_ne_zero : stdRegularCodeword ≠ 0 := by
  intro hzero
  have h00 : stdRegularCodeword (0, 0) = 0 := congrFun hzero (0, 0)
  have h10 : stdRegularCodeword (0, 0) = 1 := by decide
  exact one_ne_zero (h10.symm.trans h00)

/-- `stdRegularCodeword` satisfies all parity-check equations of `stdRegularLiftedCode`. -/
theorem stdRegularCodeword_mem_stdRegularLiftedCode :
    stdRegularCodeword ∈ stdRegularLiftedCode := by
  rw [stdRegularLiftedCode_def, QCBaseMatrix.mem_liftedCode_iff]
  decide

/-- Existence of an explicit nonzero codeword in `stdRegularLiftedCode`. -/
theorem exists_ne_zero_mem_stdRegularLiftedCode :
    ∃ b ∈ stdRegularLiftedCode, b ≠ 0 :=
  ⟨stdRegularCodeword, stdRegularCodeword_mem_stdRegularLiftedCode, stdRegularCodeword_ne_zero⟩

end RegularExample

end PaperLib.InformationTheory

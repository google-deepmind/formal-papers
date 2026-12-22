module

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.Analysis.Polynomial.Order

/-!
# Gershgorin Discs and the Isolated-Disc Multiplicity Theorem

This module develops row and column Gershgorin discs for finite square matrices, their exact
center-separation disjointness criterion over normed real vector spaces, Gershgorin's spectral
union theorem over arbitrary normed fields, and Horn–Johnson's isolated-disc multiplicity theorem
over `ℂ` and `ℝ` via Rouché's theorem along a linear off-diagonal homotopy:

1. **Row and column Gershgorin discs**: `Matrix.gershgorinDisc` and `Matrix.gershgorinColDisc` as
   closed metric balls around `A i i` of radii `A.offDiagRowSum i` and `A.offDiagColSum i`, with
   center membership, closedness, compactness in proper spaces, reindexing, and diagonal collapse.
2. **Disjointness criterion and Gershgorin union inclusion**: exact equivalence
   `Disjoint (A.gershgorinDisc i) (A.gershgorinDisc j) ↔
   A.offDiagRowSum i + A.offDiagRowSum j < ‖A i i - A j j‖` over `[NormedSpace ℝ 𝕜]`, and
   localization of eigenvalues, characteristic-polynomial roots, and `spectrum 𝕜 A` inside
   `⋃ i, A.gershgorinDisc i` and `⋃ j, A.gershgorinColDisc j` over `[NormedField 𝕜]`.
3. **Isolated-disc multiplicity theorem (`ℂ` and `ℝ`)**: when `A.gershgorinDisc i` is disjoint from
   every `A.gershgorinDisc j` (`j ≠ i`), Rouché zero-count invariance along the homotopy
   `t ↦ diag(A) + t • offDiag(A)` proves that `A.gershgorinDisc i` contains a unique root of
   `A.charpoly` (and unique eigenvalue of `Matrix.toLin' A`), of algebraic multiplicity `1`, with
   column-disc, pairwise-disjoint simple-spectrum, and real isolated-interval corollaries.
4. **Two-dimensional witnesses and sharpness**: `2 × 2` disjoint-disc witness `(0, 1; 1, 4)` and
   overlapping-disc sharpness witnesses `(0, 1; -1, 0)` (two distinct eigenvalues `±I` in one
   coinciding disc) and `(0, 1; 0, 0)` (multiplicity `2 > 1` at `0`).

## Main declarations

- `Matrix.gershgorinDisc`, `Matrix.gershgorinColDisc`, `Matrix.mem_gershgorinDisc_iff`,
  `Matrix.mem_gershgorinColDisc_iff`, `Matrix.isCompact_gershgorinDisc`,
  `Matrix.disjoint_gershgorinDisc_iff`, `Matrix.disjoint_gershgorinColDisc_iff`.
- `Matrix.eigenvalue_mem_iUnion_gershgorinDisc`,
  `Matrix.isRoot_charpoly_mem_iUnion_gershgorinDisc`,
  `Matrix.spectrum_subset_iUnion_gershgorinDisc`,
  `Matrix.spectrum_subset_iUnion_gershgorinDisc_inter_colDisc`.
- `Matrix.existsUnique_isRoot_charpoly_mem_gershgorinDisc_of_disjoint`,
  `Matrix.existsUnique_eigenvalue_mem_gershgorinDisc_of_disjoint`,
  `Matrix.rootMultiplicity_charpoly_eq_one_of_disjoint_gershgorinDisc`,
  `Matrix.separable_charpoly_of_pairwise_disjoint_gershgorinDisc`,
  `Matrix.existsUnique_isRoot_charpoly_mem_gershgorinDisc_real_of_disjoint`,
  `Matrix.existsUnique_eigenvalue_mem_gershgorinDisc_real_of_disjoint`,
  `Matrix.rootMultiplicity_charpoly_eq_one_of_disjoint_gershgorinDisc_real`.
- `Matrix.gershgorinDisc_isolated_twoByTwo_witness`,
  `Matrix.gershgorinDisc_coincident_skew_twoByTwo_witness`,
  `Matrix.gershgorinDisc_jordan_multiplicity_twoByTwo_witness`.

## References

* Metrose Metsidik, *A Unified Spectral Framework for Weighted Adjacency-Degree Matrices of
  Dendrimer and Bethe Trees*, arXiv:2610.10107 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### Row and column Gershgorin discs -/

section SeminormedAddCommGroup

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [SeminormedAddCommGroup 𝕜]

/-- The `i`-th (row) Gershgorin disc `Metric.closedBall (A i i) (A.offDiagRowSum i)` of a square
matrix `A : Matrix n n 𝕜`. -/
noncomputable def gershgorinDisc (A : Matrix n n 𝕜) (i : n) : Set 𝕜 :=
  Metric.closedBall (A i i) (A.offDiagRowSum i)

/-- Definitional expansion of `Matrix.gershgorinDisc` as a closed metric ball. -/
theorem gershgorinDisc_def (A : Matrix n n 𝕜) (i : n) :
    A.gershgorinDisc i = Metric.closedBall (A i i) (A.offDiagRowSum i) := rfl

/-- Membership characterization for `Matrix.gershgorinDisc`: `μ ∈ A.gershgorinDisc i` iff
`‖μ - A i i‖ ≤ A.offDiagRowSum i`. -/
@[simp, grind =] theorem mem_gershgorinDisc_iff {A : Matrix n n 𝕜} {i : n} {μ : 𝕜} :
    μ ∈ A.gershgorinDisc i ↔ ‖μ - A i i‖ ≤ A.offDiagRowSum i := by
  rw [gershgorinDisc_def, Metric.mem_closedBall, dist_eq_norm]

/-- Every row Gershgorin disc contains its diagonal center `A i i`. -/
theorem self_mem_gershgorinDisc (A : Matrix n n 𝕜) (i : n) : A i i ∈ A.gershgorinDisc i :=
  Metric.mem_closedBall_self (A.offDiagRowSum_nonneg i)

/-- Every row Gershgorin disc is closed. -/
theorem isClosed_gershgorinDisc (A : Matrix n n 𝕜) (i : n) : IsClosed (A.gershgorinDisc i) :=
  Metric.isClosed_closedBall

/-- Over a proper seminormed additive group, every row Gershgorin disc is compact. -/
theorem isCompact_gershgorinDisc [ProperSpace 𝕜] (A : Matrix n n 𝕜) (i : n) :
    IsCompact (A.gershgorinDisc i) :=
  isCompact_closedBall (A i i) (A.offDiagRowSum i)

/-- The `i`-th column Gershgorin disc `Aᵀ.gershgorinDisc i` of `A : Matrix n n 𝕜`. -/
noncomputable def gershgorinColDisc (A : Matrix n n 𝕜) (i : n) : Set 𝕜 := Aᵀ.gershgorinDisc i

/-- Definitional expansion of `Matrix.gershgorinColDisc` in terms of `Aᵀ`. -/
theorem gershgorinColDisc_def (A : Matrix n n 𝕜) (i : n) :
    A.gershgorinColDisc i = Aᵀ.gershgorinDisc i := rfl

/-- The `i`-th column Gershgorin disc equals `Metric.closedBall (A i i) (A.offDiagColSum i)`. -/
theorem gershgorinColDisc_eq_closedBall (A : Matrix n n 𝕜) (i : n) :
    A.gershgorinColDisc i = Metric.closedBall (A i i) (A.offDiagColSum i) := rfl

/-- Membership characterization for `Matrix.gershgorinColDisc`: `μ ∈ A.gershgorinColDisc i` iff
`‖μ - A i i‖ ≤ A.offDiagColSum i`. -/
@[simp, grind =] theorem mem_gershgorinColDisc_iff {A : Matrix n n 𝕜} {i : n} {μ : 𝕜} :
    μ ∈ A.gershgorinColDisc i ↔ ‖μ - A i i‖ ≤ A.offDiagColSum i := by
  rw [gershgorinColDisc_def, mem_gershgorinDisc_iff, transpose_apply, offDiagRowSum_transpose]

/-- The `i`-th column Gershgorin disc of `Aᵀ` is the `i`-th row Gershgorin disc of `A`. -/
@[simp, grind =] theorem gershgorinColDisc_transpose (A : Matrix n n 𝕜) (i : n) :
    Aᵀ.gershgorinColDisc i = A.gershgorinDisc i := rfl

/-- Every column Gershgorin disc contains its diagonal center `A i i`. -/
theorem self_mem_gershgorinColDisc (A : Matrix n n 𝕜) (i : n) : A i i ∈ A.gershgorinColDisc i :=
  Aᵀ.self_mem_gershgorinDisc i

/-- Every column Gershgorin disc is closed. -/
theorem isClosed_gershgorinColDisc (A : Matrix n n 𝕜) (i : n) :
    IsClosed (A.gershgorinColDisc i) :=
  Metric.isClosed_closedBall

/-- Over a proper seminormed additive group, every column Gershgorin disc is compact. -/
theorem isCompact_gershgorinColDisc [ProperSpace 𝕜] (A : Matrix n n 𝕜) (i : n) :
    IsCompact (A.gershgorinColDisc i) :=
  Aᵀ.isCompact_gershgorinDisc i

end SeminormedAddCommGroup

section ReindexAndDiagonal

variable {m n 𝕜 : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Simultaneous row-column reindexing along `e : m ≃ n` transports row Gershgorin discs. -/
@[simp, grind =] theorem gershgorinDisc_submatrix_equiv [SeminormedAddCommGroup 𝕜]
    (A : Matrix n n 𝕜) (e : m ≃ n) (i : m) :
    (A.submatrix e e).gershgorinDisc i = A.gershgorinDisc (e i) := by ext μ; simp

/-- Simultaneous row-column reindexing along `e : m ≃ n` transports column Gershgorin discs. -/
@[simp, grind =] theorem gershgorinColDisc_submatrix_equiv [SeminormedAddCommGroup 𝕜]
    (A : Matrix n n 𝕜) (e : m ≃ n) (i : m) :
    (A.submatrix e e).gershgorinColDisc i = A.gershgorinColDisc (e i) := by ext μ; simp

/-- Over a normed additive group, the `i`-th row Gershgorin disc of `diagonal d` is `{d i}`. -/
@[simp, grind =] theorem gershgorinDisc_diagonal [NormedAddCommGroup 𝕜] (d : n → 𝕜) (i : n) :
    (diagonal d).gershgorinDisc i = {d i} := by
  rw [gershgorinDisc_def, offDiagRowSum_diagonal, diagonal_apply_eq, Metric.closedBall_zero]

/-- Over a normed additive group, the `i`-th column Gershgorin disc of `diagonal d` is `{d i}`. -/
@[simp, grind =] theorem gershgorinColDisc_diagonal [NormedAddCommGroup 𝕜] (d : n → 𝕜) (i : n) :
    (diagonal d).gershgorinColDisc i = {d i} := by
  rw [gershgorinColDisc_def, diagonal_transpose, gershgorinDisc_diagonal]

end ReindexAndDiagonal

/-! ### Exact center-separation disjointness and Gershgorin union inclusion -/

section Disjointness

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [SeminormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜]

/-- Over a seminormed real vector space, two row Gershgorin discs `A.gershgorinDisc i` and
`A.gershgorinDisc j` are disjoint if and only if the sum of their radii is strictly smaller than
`‖A i i - A j j‖`. -/
theorem disjoint_gershgorinDisc_iff {A : Matrix n n 𝕜} {i j : n} :
    Disjoint (A.gershgorinDisc i) (A.gershgorinDisc j) ↔
      A.offDiagRowSum i + A.offDiagRowSum j < ‖A i i - A j j‖ := by
  rw [gershgorinDisc_def, gershgorinDisc_def,
    disjoint_closedBall_closedBall_iff (A.offDiagRowSum_nonneg i) (A.offDiagRowSum_nonneg j),
    dist_eq_norm]

/-- Over a seminormed real vector space, two column Gershgorin discs `A.gershgorinColDisc i` and
`A.gershgorinColDisc j` are disjoint if and only if
`A.offDiagColSum i + A.offDiagColSum j < ‖A i i - A j j‖`. -/
theorem disjoint_gershgorinColDisc_iff {A : Matrix n n 𝕜} {i j : n} :
    Disjoint (A.gershgorinColDisc i) (A.gershgorinColDisc j) ↔
      A.offDiagColSum i + A.offDiagColSum j < ‖A i i - A j j‖ := by
  simpa only [gershgorinColDisc_def, transpose_apply, offDiagRowSum_transpose] using
    (disjoint_gershgorinDisc_iff (A := Aᵀ) (i := i) (j := j))

end Disjointness

section UnionInclusion

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [NormedField 𝕜]

private lemma hasEigenvalue_toLin'_iff_isRoot_charpoly {K : Type*} [Field K]
    (A : Matrix n n K) (μ : K) :
    Module.End.HasEigenvalue (Matrix.toLin' A) μ ↔ A.charpoly.IsRoot μ :=
  Module.End.hasEigenvalue_iff_mem_spectrum.trans
    ((congrArg (μ ∈ ·) A.spectrum_mulVecLin).to_iff.trans A.mem_spectrum_iff_isRoot_charpoly)

/-- **Gershgorin's circle theorem (existential row-disc form)**: every eigenvalue `μ` of
`Matrix.toLin' A` over a normed field belongs to `A.gershgorinDisc i` for some `i : n`. -/
theorem exists_mem_gershgorinDisc_of_hasEigenvalue {A : Matrix n n 𝕜} {μ : 𝕜}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) μ) :
    ∃ i : n, μ ∈ A.gershgorinDisc i := by
  obtain ⟨i, hi⟩ := eigenvalue_mem_ball hμ
  exact ⟨i, by rwa [gershgorinDisc_def, offDiagRowSum_def]⟩

/-- **Gershgorin's union theorem (eigenvalue form)**: every eigenvalue `μ` of `Matrix.toLin' A`
over a normed field lies in `⋃ i : n, A.gershgorinDisc i`. -/
theorem eigenvalue_mem_iUnion_gershgorinDisc {A : Matrix n n 𝕜} {μ : 𝕜}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) μ) :
    μ ∈ ⋃ i : n, A.gershgorinDisc i :=
  Set.mem_iUnion.mpr (exists_mem_gershgorinDisc_of_hasEigenvalue hμ)

/-- Every root `μ` of `A.charpoly` over a normed field lies in `A.gershgorinDisc i` for some
`i : n`. -/
theorem exists_mem_gershgorinDisc_of_isRoot_charpoly {A : Matrix n n 𝕜} {μ : 𝕜}
    (hμ : A.charpoly.IsRoot μ) :
    ∃ i : n, μ ∈ A.gershgorinDisc i :=
  exists_mem_gershgorinDisc_of_hasEigenvalue ((hasEigenvalue_toLin'_iff_isRoot_charpoly A μ).mpr hμ)

/-- **Gershgorin's union theorem (characteristic-polynomial form)**: every root `μ` of
`A.charpoly` over a normed field lies in `⋃ i : n, A.gershgorinDisc i`. -/
theorem isRoot_charpoly_mem_iUnion_gershgorinDisc {A : Matrix n n 𝕜} {μ : 𝕜}
    (hμ : A.charpoly.IsRoot μ) :
    μ ∈ ⋃ i : n, A.gershgorinDisc i :=
  Set.mem_iUnion.mpr (exists_mem_gershgorinDisc_of_isRoot_charpoly hμ)

/-- Over a normed field, the spectrum `spectrum 𝕜 A` is contained in the union of the row
Gershgorin discs of `A`. -/
theorem spectrum_subset_iUnion_gershgorinDisc (A : Matrix n n 𝕜) :
    spectrum 𝕜 A ⊆ ⋃ i : n, A.gershgorinDisc i :=
  fun _ hμ ↦ isRoot_charpoly_mem_iUnion_gershgorinDisc (A.mem_spectrum_iff_isRoot_charpoly.mp hμ)

/-- **Gershgorin's circle theorem (existential column-disc form)**: every eigenvalue `μ` of
`Matrix.toLin' A` over a normed field belongs to `A.gershgorinColDisc j` for some `j : n`. -/
theorem exists_mem_gershgorinColDisc_of_hasEigenvalue {A : Matrix n n 𝕜} {μ : 𝕜}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) μ) :
    ∃ j : n, μ ∈ A.gershgorinColDisc j := by
  have hroot : Aᵀ.charpoly.IsRoot μ := by
    rw [charpoly_transpose]; exact (hasEigenvalue_toLin'_iff_isRoot_charpoly A μ).mp hμ
  exact exists_mem_gershgorinDisc_of_isRoot_charpoly hroot

/-- **Gershgorin's column union theorem (eigenvalue form)**: every eigenvalue `μ` of
`Matrix.toLin' A` over a normed field lies in `⋃ j : n, A.gershgorinColDisc j`. -/
theorem eigenvalue_mem_iUnion_gershgorinColDisc {A : Matrix n n 𝕜} {μ : 𝕜}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) μ) :
    μ ∈ ⋃ j : n, A.gershgorinColDisc j :=
  Set.mem_iUnion.mpr (exists_mem_gershgorinColDisc_of_hasEigenvalue hμ)

/-- Every root `μ` of `A.charpoly` over a normed field lies in `⋃ j : n, A.gershgorinColDisc j`. -/
theorem isRoot_charpoly_mem_iUnion_gershgorinColDisc {A : Matrix n n 𝕜} {μ : 𝕜}
    (hμ : A.charpoly.IsRoot μ) :
    μ ∈ ⋃ j : n, A.gershgorinColDisc j :=
  eigenvalue_mem_iUnion_gershgorinColDisc ((hasEigenvalue_toLin'_iff_isRoot_charpoly A μ).mpr hμ)

/-- Over a normed field, `spectrum 𝕜 A` is contained in the union of the column Gershgorin discs
of `A`. -/
theorem spectrum_subset_iUnion_gershgorinColDisc (A : Matrix n n 𝕜) :
    spectrum 𝕜 A ⊆ ⋃ j : n, A.gershgorinColDisc j :=
  fun _ hμ ↦ isRoot_charpoly_mem_iUnion_gershgorinColDisc (A.mem_spectrum_iff_isRoot_charpoly.mp hμ)

/-- Over a normed field, `spectrum 𝕜 A` lies in the intersection of the row-disc union and the
column-disc union of `A`. -/
theorem spectrum_subset_iUnion_gershgorinDisc_inter_colDisc (A : Matrix n n 𝕜) :
    spectrum 𝕜 A ⊆ (⋃ i : n, A.gershgorinDisc i) ∩ (⋃ j : n, A.gershgorinColDisc j) :=
  Set.subset_inter A.spectrum_subset_iUnion_gershgorinDisc
    A.spectrum_subset_iUnion_gershgorinColDisc

end UnionInclusion

/-! ### Gershgorin isolated-disc multiplicity theorem over `ℂ` and `ℝ` -/

section IsolatedDiscComplex

open Polynomial Metric

section HomotopyEntrywise

variable {n : Type*} [DecidableEq n]

private def gershgorinHomotopy (A : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  Matrix.of fun r s ↦ if r = s then A r r else (t : ℂ) * A r s

private lemma gershgorinHomotopy_zero (A : Matrix n n ℂ) :
    gershgorinHomotopy A 0 = diagonal fun r ↦ A r r := by
  ext r s; by_cases hrs : r = s <;> simp [gershgorinHomotopy, hrs]

private lemma gershgorinHomotopy_one (A : Matrix n n ℂ) :
    gershgorinHomotopy A 1 = A := by
  ext r s; by_cases hrs : r = s <;> simp [gershgorinHomotopy, hrs]

private lemma gershgorinHomotopy_diag (A : Matrix n n ℂ) (t : ℝ) (r : n) :
    gershgorinHomotopy A t r r = A r r := by simp [gershgorinHomotopy]

end HomotopyEntrywise

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma offDiagRowSum_gershgorinHomotopy (A : Matrix n n ℂ) (t : ℝ) (r : n) :
    (gershgorinHomotopy A t).offDiagRowSum r = |t| * A.offDiagRowSum r := by
  rw [offDiagRowSum_def, offDiagRowSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  simp [gershgorinHomotopy, (Finset.mem_erase.mp hs).1.symm, Complex.norm_real]

private lemma gershgorinDisc_gershgorinHomotopy_subset {A : Matrix n n ℂ} {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (r : n) :
    (gershgorinHomotopy A t).gershgorinDisc r ⊆ A.gershgorinDisc r := by
  intro z hz
  rw [mem_gershgorinDisc_iff, gershgorinHomotopy_diag, offDiagRowSum_gershgorinHomotopy,
    abs_of_nonneg ht.1] at hz
  exact mem_gershgorinDisc_iff.mpr
    (hz.trans (mul_le_of_le_one_left (A.offDiagRowSum_nonneg r) ht.2))

private lemma continuous_eval_charpoly_gershgorinHomotopy (A : Matrix n n ℂ) :
    Continuous fun q : ℝ × ℂ ↦ (gershgorinHomotopy A q.1).charpoly.eval q.2 := by
  have heq : (fun q : ℝ × ℂ ↦ (gershgorinHomotopy A q.1).charpoly.eval q.2) =
      fun q : ℝ × ℂ ↦ (Matrix.scalar n q.2 - gershgorinHomotopy A q.1).det :=
    funext fun q ↦ Matrix.eval_charpoly (gershgorinHomotopy A q.1) q.2
  rw [heq]
  refine Continuous.matrix_det (continuous_matrix fun r s ↦ ?_)
  by_cases hrs : r = s
  · subst hrs
    have hentry : (fun q : ℝ × ℂ ↦ (Matrix.scalar n q.2 - gershgorinHomotopy A q.1) r r) =
        fun q : ℝ × ℂ ↦ q.2 - A r r := by ext q; simp [gershgorinHomotopy]
    exact hentry ▸ continuous_snd.sub continuous_const
  · have hentry : (fun q : ℝ × ℂ ↦ (Matrix.scalar n q.2 - gershgorinHomotopy A q.1) r s) =
        fun q : ℝ × ℂ ↦ -((q.1 : ℂ) * A r s) := by ext q; simp [gershgorinHomotopy, hrs]
    exact hentry ▸ ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const).neg

private lemma analyticOrderNatAt_eval_eq_rootMultiplicity {p : ℂ[X]} (hp : p ≠ 0) (z : ℂ) :
    analyticOrderNatAt (fun w : ℂ ↦ p.eval w) z = p.rootMultiplicity z := by
  rw [analyticOrderNatAt, Polynomial.analyticOrderAt_eval hp z, ENat.toNat_natCast]

private lemma finsum_analyticOrderNatAt_charpoly_diagonal_eq_one {d : n → ℂ} {i : n} {R : ℝ}
    (hR : 0 < R) (hsep : ∀ j : n, j ≠ i → R < ‖d i - d j‖) :
    (∑ᶠ z ∈ ball (d i) R, analyticOrderNatAt (fun w : ℂ ↦ (diagonal d).charpoly.eval w) z) =
      1 := by
  have hchar : (diagonal d).charpoly = ∏ j : n, (X - C (d j)) := Matrix.charpoly_diagonal d
  have hp_ne : (diagonal d).charpoly ≠ 0 := (Matrix.charpoly_monic (diagonal d)).ne_zero
  have hroot_iff : ∀ z ∈ ball (d i) R, (diagonal d).charpoly.eval z = 0 ↔ z = d i := fun z hz ↦ by
    rw [hchar, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    refine ⟨?_, fun h ↦ ⟨i, Finset.mem_univ i, by simp [h]⟩⟩
    rintro ⟨j, -, hj⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj
    subst hj; by_contra hji
    have hlt : ‖d j - d i‖ < R := by simpa [mem_ball, dist_eq_norm] using hz
    rw [norm_sub_rev] at hlt
    exact (hsep j fun h ↦ hji (congrArg d h)).not_gt hlt
  have hmult_i : (diagonal d).charpoly.rootMultiplicity (d i) = 1 := by
    rw [hchar, ← Finset.mul_prod_erase Finset.univ (fun j ↦ X - C (d j)) (Finset.mem_univ i)]
    have hnot_root : ¬ (∏ j ∈ Finset.univ.erase i, (X - C (d j))).IsRoot (d i) := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
      rintro ⟨j, hj, hj0⟩
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj0
      have hgt := hsep j (Finset.mem_erase.mp hj).1
      rw [hj0, sub_self, norm_zero] at hgt; linarith
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero (d i))
        fun h0 ↦ hnot_root (by simp [h0])),
      Polynomial.rootMultiplicity_X_sub_C, Polynomial.rootMultiplicity_eq_zero hnot_root]
    simp
  rw [finsum_mem_eq_sum_of_subset _ (t := ({d i} : Finset ℂ))
    (fun z ⟨hzb, hzs⟩ ↦ by
      rw [Function.mem_support, analyticOrderNatAt_eval_eq_rootMultiplicity hp_ne z] at hzs
      simpa using (hroot_iff z hzb).mp (by
        by_contra hne0; exact hzs (Polynomial.rootMultiplicity_eq_zero hne0)))
    (fun z hz ↦ by
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hz
      subst hz; exact mem_ball_self hR),
    Finset.sum_singleton, analyticOrderNatAt_eval_eq_rootMultiplicity hp_ne (d i), hmult_i]

private lemma finsum_analyticOrderNatAt_homotopy_eq {A : Matrix n n ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R)
    (hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ sphere c R,
      (gershgorinHomotopy A t).charpoly.eval z ≠ 0) :
    (∑ᶠ z ∈ ball c R, analyticOrderNatAt (fun w : ℂ ↦ A.charpoly.eval w) z) =
      ∑ᶠ z ∈ ball c R,
        analyticOrderNatAt (fun w : ℂ ↦ (diagonal fun r ↦ A r r).charpoly.eval w) z := by
  let f : ℝ × ℂ → ℂ := fun q ↦ (gershgorinHomotopy A q.1).charpoly.eval q.2
  have hf_cont : Continuous f := continuous_eval_charpoly_gershgorinHomotopy A
  let K : Set (ℝ × ℂ) := Set.Icc (0 : ℝ) 1 ×ˢ sphere c R
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_sphere c R)
  have hpt_sphere : c + (R : ℂ) ∈ sphere c R := by
    rw [mem_sphere_iff_norm]; simp [Complex.norm_real, abs_of_pos hR]
  have hK_ne : K.Nonempty := ⟨(0, c + (R : ℂ)), ⟨Set.left_mem_Icc.mpr zero_le_one, hpt_sphere⟩⟩
  obtain ⟨q₀, hq₀K, hq₀_min⟩ :=
    hK_comp.exists_isMinOn hK_ne (continuous_norm.comp hf_cont).continuousOn
  set m : ℝ := ‖f q₀‖
  have hm_pos : 0 < m := norm_pos_iff.mpr (hne q₀.1 hq₀K.1 q₀.2 hq₀K.2)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_comp.uniformContinuousOn_of_continuous hf_cont.continuousOn) m hm_pos
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hδ_pos
  let N : ℕ := N₀ + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N₀)
  have hstep_lt : 1 / (N : ℝ) < δ := by simpa [N] using hN₀
  let count : ℝ → ℕ := fun t ↦
    ∑ᶠ z ∈ ball c R, analyticOrderNatAt (fun w : ℂ ↦ (gershgorinHomotopy A t).charpoly.eval w) z
  have hstep : ∀ k : ℕ, k < N → count ((k : ℝ) / N) = count (((k + 1 : ℕ) : ℝ) / N) := by
    intro k hk
    set t₁ : ℝ := (k : ℝ) / N; set t₂ : ℝ := ((k + 1 : ℕ) : ℝ) / N
    have ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg k) hN_pos.le, (div_le_one hN_pos).mpr (Nat.cast_le.mpr hk.le)⟩
    have ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le,
        (div_le_one hN_pos).mpr (Nat.cast_le.mpr (Nat.succ_le_of_lt hk))⟩
    have hdist_t : dist t₁ t₂ < δ := by
      have heq : dist t₁ t₂ = 1 / (N : ℝ) := by
        rw [Real.dist_eq, show t₁ - t₂ = -(1 / (N : ℝ)) by
          dsimp [t₁, t₂]; push_cast; ring, abs_neg, abs_of_pos (one_div_pos.mpr hN_pos)]
      exact heq.trans_lt hstep_lt
    refine TauCeti.rouche
      ((AnalyticOnNhd.eval_polynomial _).mono (Set.subset_univ _))
      ((AnalyticOnNhd.eval_polynomial _).mono (Set.subset_univ _)) fun z hz ↦ ?_
    have hq₁ : (t₁, z) ∈ K := ⟨ht₁, hz⟩
    have hq₂ : (t₂, z) ∈ K := ⟨ht₂, hz⟩
    have hdist_q : dist (t₁, z) (t₂, z) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdist_t
    have hlt_m : ‖f (t₁, z) - f (t₂, z)‖ < m := by
      simpa [dist_eq_norm] using hδ (t₁, z) hq₁ (t₂, z) hq₂ hdist_q
    exact hlt_m.trans_le (hq₀_min hq₁)
  have hind : ∀ k : ℕ, k ≤ N → count ((k : ℝ) / N) = count 0 := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih => exact (hstep k (Nat.lt_of_succ_le hk)).symm.trans (ih (Nat.le_of_succ_le hk))
  have hN_eq : count 1 = count 0 := by
    have h := hind N le_rfl; rwa [div_self hN_pos.ne'] at h
  simpa only [count, gershgorinHomotopy_one, gershgorinHomotopy_zero] using hN_eq

private lemma existsUnique_and_mult_one_of_disjoint_gershgorinDisc {A : Matrix n n ℂ} {i : n}
    (hdisj : ∀ j : n, j ≠ i → Disjoint (A.gershgorinDisc i) (A.gershgorinDisc j)) :
    (∃! μ : ℂ, μ ∈ A.gershgorinDisc i ∧ A.charpoly.IsRoot μ) ∧
      ∀ μ ∈ A.gershgorinDisc i, A.charpoly.IsRoot μ → A.charpoly.rootMultiplicity μ = 1 := by
  have hsep : ∀ j : n, j ≠ i → A.offDiagRowSum i + A.offDiagRowSum j < ‖A i i - A j j‖ :=
    fun j hj ↦ disjoint_gershgorinDisc_iff.mp (hdisj j hj)
  let gap : ℝ :=
    if hne : (Finset.univ.erase i).Nonempty then
      ((Finset.univ.erase i).inf' hne
        fun j ↦ ‖A i i - A j j‖ - A.offDiagRowSum i - A.offDiagRowSum j) / 2
    else 1
  have hgap_pos : 0 < gap := by
    dsimp only [gap]; split_ifs with hne
    · exact half_pos ((Finset.lt_inf'_iff hne).mpr fun j hj ↦ by
        linarith [hsep j (Finset.mem_erase.mp hj).1])
    · exact zero_lt_one
  let R : ℝ := A.offDiagRowSum i + gap
  have hRi_lt : A.offDiagRowSum i < R := by dsimp [R]; linarith
  have hR_pos : 0 < R := (A.offDiagRowSum_nonneg i).trans_lt hRi_lt
  have hR_sep : ∀ j : n, j ≠ i → R + A.offDiagRowSum j < ‖A i i - A j j‖ := fun j hj ↦ by
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
    have hne : (Finset.univ.erase i).Nonempty := ⟨j, hj_mem⟩
    have hgap_eq : gap = ((Finset.univ.erase i).inf' hne
        fun k ↦ ‖A i i - A k k‖ - A.offDiagRowSum i - A.offDiagRowSum k) / 2 := by
      simp only [gap, hne, ↓reduceDIte]
    have hinf_le := Finset.inf'_le
      (fun k ↦ ‖A i i - A k k‖ - A.offDiagRowSum i - A.offDiagRowSum k) hj_mem
    have hinf_pos : 0 < (Finset.univ.erase i).inf' hne
        fun k ↦ ‖A i i - A k k‖ - A.offDiagRowSum i - A.offDiagRowSum k := by linarith
    dsimp [R]; linarith
  have hnot_mem_other : ∀ z ∈ closedBall (A i i) R, ∀ j : n, j ≠ i → z ∉ A.gershgorinDisc j := by
    intro z hz j hj hzj
    rw [mem_closedBall, dist_eq_norm] at hz; rw [mem_gershgorinDisc_iff] at hzj
    have htri : ‖A i i - A j j‖ ≤ ‖z - A i i‖ + ‖z - A j j‖ := by
      simpa only [norm_sub_rev (A i i) z] using norm_sub_le_norm_sub_add_norm_sub (A i i) z (A j j)
    linarith [hR_sep j hj]
  have hsphere_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ sphere (A i i) R,
      (gershgorinHomotopy A t).charpoly.eval z ≠ 0 := by
    intro t ht z hz hroot
    obtain ⟨k, hk⟩ := exists_mem_gershgorinDisc_of_isRoot_charpoly hroot
    have hkA : z ∈ A.gershgorinDisc k := gershgorinDisc_gershgorinHomotopy_subset ht k hk
    by_cases hki : k = i
    · subst hki; rw [mem_sphere_iff_norm] at hz; rw [mem_gershgorinDisc_iff, hz] at hkA; linarith
    · exact hnot_mem_other z (sphere_subset_closedBall hz) k hki hkA
  have hcount :
      (∑ᶠ z ∈ ball (A i i) R, analyticOrderNatAt (fun w : ℂ ↦ A.charpoly.eval w) z) = 1 :=
    (finsum_analyticOrderNatAt_homotopy_eq hR_pos hsphere_ne).trans
      (finsum_analyticOrderNatAt_charpoly_diagonal_eq_one (d := fun r ↦ A r r) hR_pos
        fun j hj ↦ by linarith [A.offDiagRowSum_nonneg j, hR_sep j hj])
  have hp_ne : A.charpoly ≠ 0 := (Matrix.charpoly_monic A).ne_zero
  classical
  let S : Finset ℂ := A.charpoly.roots.toFinset.filter fun z ↦ z ∈ ball (A i i) R
  have hmemS : ∀ z : ℂ, z ∈ S ↔ z ∈ ball (A i i) R ∧ A.charpoly.IsRoot z := fun z ↦ by
    simp only [S, Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, and_comm]
  have hsum : (∑ z ∈ S, A.charpoly.rootMultiplicity z) = 1 := by
    have hf := finsum_mem_eq_sum_of_subset
      (fun w : ℂ ↦ analyticOrderNatAt (fun u : ℂ ↦ A.charpoly.eval u) w)
      (s := ball (A i i) R) (t := S)
      (fun z ⟨hzb, hzs⟩ ↦ (hmemS z).mpr ⟨hzb, by
        rw [Function.mem_support, analyticOrderNatAt_eval_eq_rootMultiplicity hp_ne z] at hzs
        by_contra hnr; exact hzs (Polynomial.rootMultiplicity_eq_zero hnr)⟩)
      fun z hz ↦ ((hmemS z).mp hz).1
    rw [hcount] at hf
    exact (Finset.sum_congr rfl fun z _ ↦
      (analyticOrderNatAt_eval_eq_rootMultiplicity hp_ne z).symm).trans hf.symm
  have hcard_le : S.card ≤ 1 := by
    calc S.card = ∑ _ ∈ S, 1 := by simp
      _ ≤ ∑ z ∈ S, A.charpoly.rootMultiplicity z := Finset.sum_le_sum fun z hz ↦
          (Polynomial.rootMultiplicity_pos hp_ne).mpr ((hmemS z).mp hz).2
      _ = 1 := hsum
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  obtain ⟨μ₀, hS_eq⟩ := Finset.card_eq_one.mp (le_antisymm hcard_le hSne.card_pos)
  obtain ⟨hμ₀_ball, hμ₀_root⟩ := (hmemS μ₀).mp (hS_eq ▸ Finset.mem_singleton_self μ₀)
  have hμ₀_disc : μ₀ ∈ A.gershgorinDisc i := by
    obtain ⟨k, hk⟩ := exists_mem_gershgorinDisc_of_isRoot_charpoly hμ₀_root
    by_cases hki : k = i
    · exact hki ▸ hk
    · exact (hnot_mem_other μ₀ (ball_subset_closedBall hμ₀_ball) k hki hk).elim
  have hsub_ball : A.gershgorinDisc i ⊆ ball (A i i) R :=
    gershgorinDisc_def A i ▸ closedBall_subset_ball hRi_lt
  have hall : ∀ μ ∈ A.gershgorinDisc i, A.charpoly.IsRoot μ → μ = μ₀ := fun μ hμ hr ↦ by
    simpa [hS_eq] using (hmemS μ).mpr ⟨hsub_ball hμ, hr⟩
  exact ⟨⟨μ₀, ⟨hμ₀_disc, hμ₀_root⟩, fun μ hμ ↦ hall μ hμ.1 hμ.2⟩,
    fun μ hμ hr ↦ hall μ hμ hr ▸ (by simpa [hS_eq] using hsum)⟩

/-- **Gershgorin isolated-disc theorem over `ℂ` (`charpoly.IsRoot` form)**: if the `i`-th row
Gershgorin disc of `A : Matrix n n ℂ` is disjoint from every other row Gershgorin disc of `A`, then
`A.gershgorinDisc i` contains a unique root of `A.charpoly`. -/
theorem existsUnique_isRoot_charpoly_mem_gershgorinDisc_of_disjoint {A : Matrix n n ℂ} {i : n}
    (hdisj : ∀ j : n, j ≠ i → Disjoint (A.gershgorinDisc i) (A.gershgorinDisc j)) :
    ∃! μ : ℂ, μ ∈ A.gershgorinDisc i ∧ A.charpoly.IsRoot μ :=
  (existsUnique_and_mult_one_of_disjoint_gershgorinDisc hdisj).1

/-- **Gershgorin isolated-disc theorem over `ℂ` (`HasEigenvalue` form)**: if the `i`-th row
Gershgorin disc of `A : Matrix n n ℂ` is disjoint from every other row Gershgorin disc of `A`, then
`A.gershgorinDisc i` contains a unique eigenvalue of `Matrix.toLin' A`. -/
theorem existsUnique_eigenvalue_mem_gershgorinDisc_of_disjoint {A : Matrix n n ℂ} {i : n}
    (hdisj : ∀ j : n, j ≠ i → Disjoint (A.gershgorinDisc i) (A.gershgorinDisc j)) :
    ∃! μ : ℂ, μ ∈ A.gershgorinDisc i ∧ Module.End.HasEigenvalue (Matrix.toLin' A) μ := by
  simp_rw [hasEigenvalue_toLin'_iff_isRoot_charpoly]
  exact existsUnique_isRoot_charpoly_mem_gershgorinDisc_of_disjoint hdisj

/-- **Gershgorin isolated-disc multiplicity-one theorem over `ℂ`**: if `A.gershgorinDisc i` is
disjoint from `A.gershgorinDisc j` for every `j ≠ i`, then any root `μ ∈ A.gershgorinDisc i` of
`A.charpoly` has algebraic multiplicity `1`. -/
theorem rootMultiplicity_charpoly_eq_one_of_disjoint_gershgorinDisc {A : Matrix n n ℂ} {i : n}
    (hdisj : ∀ j : n, j ≠ i → Disjoint (A.gershgorinDisc i) (A.gershgorinDisc j)) {μ : ℂ}
    (hμ : μ ∈ A.gershgorinDisc i) (hroot : A.charpoly.IsRoot μ) :
    A.charpoly.rootMultiplicity μ = 1 :=
  (existsUnique_and_mult_one_of_disjoint_gershgorinDisc hdisj).2 μ hμ hroot

/-- **Column isolated-disc theorem over `ℂ` (`charpoly.IsRoot` form)**: if `A.gershgorinColDisc i`
is disjoint from `A.gershgorinColDisc j` for every `j ≠ i`, then `A.gershgorinColDisc i` contains a
unique root of `A.charpoly`. -/
theorem existsUnique_isRoot_charpoly_mem_gershgorinColDisc_of_disjoint {A : Matrix n n ℂ} {i : n}
    (hdisj : ∀ j : n, j ≠ i → Disjoint (A.gershgorinColDisc i) (A.gershgorinColDisc j)) :
    ∃! μ : ℂ, μ ∈ A.gershgorinColDisc i ∧ A.charpoly.IsRoot μ := by
  simpa only [gershgorinColDisc_def, charpoly_transpose] using
    existsUnique_isRoot_charpoly_mem_gershgorinDisc_of_disjoint (A := Aᵀ) hdisj

/-- **Column isolated-disc theorem over `ℂ` (`HasEigenvalue` form)**: if `A.gershgorinColDisc i` is
disjoint from `A.gershgorinColDisc j` for every `j ≠ i`, then `A.gershgorinColDisc i` contains a
unique eigenvalue of `Matrix.toLin' A`. -/
theorem existsUnique_eigenvalue_mem_gershgorinColDisc_of_disjoint {A : Matrix n n ℂ} {i : n}
    (hdisj : ∀ j : n, j ≠ i → Disjoint (A.gershgorinColDisc i) (A.gershgorinColDisc j)) :
    ∃! μ : ℂ, μ ∈ A.gershgorinColDisc i ∧ Module.End.HasEigenvalue (Matrix.toLin' A) μ := by
  simp_rw [hasEigenvalue_toLin'_iff_isRoot_charpoly]
  exact existsUnique_isRoot_charpoly_mem_gershgorinColDisc_of_disjoint hdisj

/-- **Column isolated-disc multiplicity-one theorem over `ℂ`**: if `A.gershgorinColDisc i` is
disjoint from `A.gershgorinColDisc j` for every `j ≠ i`, then any root `μ ∈ A.gershgorinColDisc i`
of `A.charpoly` has algebraic multiplicity `1`. -/
theorem rootMultiplicity_charpoly_eq_one_of_disjoint_gershgorinColDisc {A : Matrix n n ℂ} {i : n}
    (hdisj : ∀ j : n, j ≠ i → Disjoint (A.gershgorinColDisc i) (A.gershgorinColDisc j)) {μ : ℂ}
    (hμ : μ ∈ A.gershgorinColDisc i) (hroot : A.charpoly.IsRoot μ) :
    A.charpoly.rootMultiplicity μ = 1 := by
  rw [← A.charpoly_transpose] at hroot ⊢
  exact rootMultiplicity_charpoly_eq_one_of_disjoint_gershgorinDisc hdisj hμ hroot

/-- If all row Gershgorin discs of `A : Matrix n n ℂ` are pairwise disjoint, every complex root of
`A.charpoly` has algebraic multiplicity `1`. -/
theorem rootMultiplicity_charpoly_eq_one_of_pairwise_disjoint_gershgorinDisc {A : Matrix n n ℂ}
    (hdisj : Pairwise fun i j ↦ Disjoint (A.gershgorinDisc i) (A.gershgorinDisc j)) {μ : ℂ}
    (hroot : A.charpoly.IsRoot μ) :
    A.charpoly.rootMultiplicity μ = 1 := by
  obtain ⟨i, hi⟩ := exists_mem_gershgorinDisc_of_isRoot_charpoly hroot
  exact rootMultiplicity_charpoly_eq_one_of_disjoint_gershgorinDisc
    (fun j hj ↦ hdisj hj.symm) hi hroot

/-- If all row Gershgorin discs of `A : Matrix n n ℂ` are pairwise disjoint, `A.charpoly` is
separable. -/
theorem separable_charpoly_of_pairwise_disjoint_gershgorinDisc {A : Matrix n n ℂ}
    (hdisj : Pairwise fun i j ↦ Disjoint (A.gershgorinDisc i) (A.gershgorinDisc j)) :
    A.charpoly.Separable := by
  have hp_ne : A.charpoly ≠ 0 := (Matrix.charpoly_monic A).ne_zero
  rw [← Polynomial.nodup_roots_iff_of_splits hp_ne (IsAlgClosed.splits A.charpoly),
    Multiset.nodup_iff_count_le_one]
  intro μ; rw [Polynomial.count_roots]
  by_cases hroot : A.charpoly.IsRoot μ
  · exact (rootMultiplicity_charpoly_eq_one_of_pairwise_disjoint_gershgorinDisc hdisj hroot).le
  · simp [Polynomial.rootMultiplicity_eq_zero hroot]

/-- If all row Gershgorin discs of `A : Matrix n n ℂ` are pairwise disjoint, `A.charpoly` has
exactly `Fintype.card n` distinct complex roots. -/
theorem card_roots_toFinset_charpoly_of_pairwise_disjoint_gershgorinDisc {A : Matrix n n ℂ}
    (hdisj : Pairwise fun i j ↦ Disjoint (A.gershgorinDisc i) (A.gershgorinDisc j)) :
    A.charpoly.roots.toFinset.card = Fintype.card n := by
  have hsep := separable_charpoly_of_pairwise_disjoint_gershgorinDisc hdisj
  rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
    ← (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim]

end IsolatedDiscComplex

section IsolatedDiscReal

open Polynomial

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma offDiagRowSum_map_real_complex (A : Matrix n n ℝ) (k : n) :
    (A.map (algebraMap ℝ ℂ)).offDiagRowSum k = A.offDiagRowSum k := by
  simp [offDiagRowSum_def]

private lemma disjoint_gershgorinDisc_map_real_complex {A : Matrix n n ℝ} {i j : n}
    (h : Disjoint (A.gershgorinDisc i) (A.gershgorinDisc j)) :
    Disjoint ((A.map (algebraMap ℝ ℂ)).gershgorinDisc i)
      ((A.map (algebraMap ℝ ℂ)).gershgorinDisc j) := by
  rw [disjoint_gershgorinDisc_iff] at h ⊢
  rwa [offDiagRowSum_map_real_complex, offDiagRowSum_map_real_complex,
    show ‖(A.map (algebraMap ℝ ℂ)) i i - (A.map (algebraMap ℝ ℂ)) j j‖ = ‖A i i - A j j‖ by
      simpa [← map_sub] using Complex.norm_real (A i i - A j j)]

private lemma ofReal_mem_gershgorinDisc_map_iff {A : Matrix n n ℝ} {i : n} {r : ℝ} :
    (r : ℂ) ∈ (A.map (algebraMap ℝ ℂ)).gershgorinDisc i ↔ r ∈ A.gershgorinDisc i := by
  rw [mem_gershgorinDisc_iff, mem_gershgorinDisc_iff, offDiagRowSum_map_real_complex]
  simp [← Complex.ofReal_sub, Complex.norm_real]

private lemma isRoot_charpoly_map_ofReal_iff {A : Matrix n n ℝ} {r : ℝ} :
    (A.map (algebraMap ℝ ℂ)).charpoly.IsRoot (r : ℂ) ↔ A.charpoly.IsRoot r := by
  change (A.map (algebraMap ℝ ℂ)).charpoly.IsRoot (algebraMap ℝ ℂ r) ↔ A.charpoly.IsRoot r
  rw [IsRoot.def, IsRoot.def, Matrix.charpoly_map, Polynomial.eval_map_algebraMap,
    Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
  exact ⟨fun h ↦ (algebraMap ℝ ℂ).injective (h.trans (map_zero _).symm),
    fun h ↦ by rw [h, map_zero]⟩

/-- **Real isolated Gershgorin interval theorem (`charpoly.IsRoot` form)**: if the `i`-th row
Gershgorin interval `A.gershgorinDisc i` of a real matrix `A : Matrix n n ℝ` is disjoint in `ℝ`
from `A.gershgorinDisc j` for every `j ≠ i`, then `A.gershgorinDisc i` contains a unique real root
of `A.charpoly`. -/
theorem existsUnique_isRoot_charpoly_mem_gershgorinDisc_real_of_disjoint {A : Matrix n n ℝ} {i : n}
    (hdisj : ∀ j : n, j ≠ i → Disjoint (A.gershgorinDisc i) (A.gershgorinDisc j)) :
    ∃! μ : ℝ, μ ∈ A.gershgorinDisc i ∧ A.charpoly.IsRoot μ := by
  let AC : Matrix n n ℂ := A.map (algebraMap ℝ ℂ)
  obtain ⟨z, ⟨hz_disc, hz_root⟩, hz_uniq⟩ :=
    existsUnique_isRoot_charpoly_mem_gershgorinDisc_of_disjoint (A := AC)
      fun j hj ↦ disjoint_gershgorinDisc_map_real_complex (hdisj j hj)
  have hstar_disc : star z ∈ AC.gershgorinDisc i := by
    rw [mem_gershgorinDisc_iff] at hz_disc ⊢
    rwa [show star z - AC i i = star (z - AC i i) by simp [AC], norm_star]
  have hstar_root : AC.charpoly.IsRoot (star z) := by
    rw [IsRoot.def, Matrix.charpoly_map, Polynomial.eval_map_algebraMap] at hz_root ⊢
    have haeval : Polynomial.aeval (Complex.conjAe z) A.charpoly =
        Complex.conjAe (Polynomial.aeval z A.charpoly) :=
      Polynomial.aeval_algHom_apply Complex.conjAe.toAlgHom z A.charpoly
    change Polynomial.aeval (star z) A.charpoly = star (Polynomial.aeval z A.charpoly) at haeval
    rw [haeval, hz_root, star_zero]
  have hz_eq_re : (z.re : ℂ) = z :=
    Complex.ext rfl (Complex.conj_eq_iff_im.mp (hz_uniq (star z) ⟨hstar_disc, hstar_root⟩)).symm
  refine ⟨z.re, ⟨ofReal_mem_gershgorinDisc_map_iff.mp (hz_eq_re.symm ▸ hz_disc),
      isRoot_charpoly_map_ofReal_iff.mp (hz_eq_re.symm ▸ hz_root)⟩, fun r ⟨hr_disc, hr_root⟩ ↦ ?_⟩
  exact Complex.ofReal_injective (hz_uniq (r : ℂ)
    ⟨ofReal_mem_gershgorinDisc_map_iff.mpr hr_disc, isRoot_charpoly_map_ofReal_iff.mpr hr_root⟩ ▸
    hz_eq_re.symm)

/-- **Real isolated Gershgorin interval theorem (`HasEigenvalue` form)**: if `A.gershgorinDisc i`
is disjoint in `ℝ` from `A.gershgorinDisc j` for every `j ≠ i`, then `A.gershgorinDisc i` contains
a unique real eigenvalue of `Matrix.toLin' A`. -/
theorem existsUnique_eigenvalue_mem_gershgorinDisc_real_of_disjoint {A : Matrix n n ℝ} {i : n}
    (hdisj : ∀ j : n, j ≠ i → Disjoint (A.gershgorinDisc i) (A.gershgorinDisc j)) :
    ∃! μ : ℝ, μ ∈ A.gershgorinDisc i ∧ Module.End.HasEigenvalue (Matrix.toLin' A) μ := by
  simp_rw [hasEigenvalue_toLin'_iff_isRoot_charpoly]
  exact existsUnique_isRoot_charpoly_mem_gershgorinDisc_real_of_disjoint hdisj

/-- **Real isolated Gershgorin multiplicity-one theorem**: if `A.gershgorinDisc i` is disjoint in
`ℝ` from `A.gershgorinDisc j` for every `j ≠ i`, then any real root `μ ∈ A.gershgorinDisc i` of
`A.charpoly` has algebraic multiplicity `1`. -/
theorem rootMultiplicity_charpoly_eq_one_of_disjoint_gershgorinDisc_real {A : Matrix n n ℝ} {i : n}
    (hdisj : ∀ j : n, j ≠ i → Disjoint (A.gershgorinDisc i) (A.gershgorinDisc j)) {μ : ℝ}
    (hμ : μ ∈ A.gershgorinDisc i) (hroot : A.charpoly.IsRoot μ) :
    A.charpoly.rootMultiplicity μ = 1 := by
  have hmultC := rootMultiplicity_charpoly_eq_one_of_disjoint_gershgorinDisc
    (fun j hj ↦ disjoint_gershgorinDisc_map_real_complex (hdisj j hj))
    (ofReal_mem_gershgorinDisc_map_iff.mpr hμ) (isRoot_charpoly_map_ofReal_iff.mpr hroot)
  rw [Matrix.charpoly_map] at hmultC
  change (A.charpoly.map (algebraMap ℝ ℂ)).rootMultiplicity (algebraMap ℝ ℂ μ) = 1 at hmultC
  rwa [← Polynomial.eq_rootMultiplicity_map (algebraMap ℝ ℂ).injective μ] at hmultC

end IsolatedDiscReal

/-! ### Concrete `2 × 2` disjoint and overlapping Gershgorin disc witnesses -/

section Witnesses

open Polynomial

private lemma offDiagRowSum_fin2_zero {𝕜 : Type*} [SeminormedAddCommGroup 𝕜]
    (M : Matrix (Fin 2) (Fin 2) 𝕜) : M.offDiagRowSum 0 = ‖M 0 1‖ := by
  have h := Finset.add_sum_erase Finset.univ (fun j : Fin 2 ↦ ‖M 0 j‖) (Finset.mem_univ 0)
  rw [Fin.sum_univ_two, ← offDiagRowSum_def] at h; linarith

private lemma offDiagRowSum_fin2_one {𝕜 : Type*} [SeminormedAddCommGroup 𝕜]
    (M : Matrix (Fin 2) (Fin 2) 𝕜) : M.offDiagRowSum 1 = ‖M 1 0‖ := by
  have h := Finset.add_sum_erase Finset.univ (fun j : Fin 2 ↦ ‖M 1 j‖) (Finset.mem_univ 1)
  rw [Fin.sum_univ_two, ← offDiagRowSum_def] at h; linarith

/-- **Positive `2 × 2` isolated-disc witness**: the matrix `(0, 1; 1, 4)` over `ℂ` has disjoint
Gershgorin discs `Metric.closedBall 0 1` and `Metric.closedBall 4 1`, each containing a unique
eigenvalue (and simple characteristic root). -/
theorem gershgorinDisc_isolated_twoByTwo_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then 1 else 4)
    A.gershgorinDisc 0 = Metric.closedBall 0 1 ∧
      A.gershgorinDisc 1 = Metric.closedBall 4 1 ∧
      Disjoint (A.gershgorinDisc 0) (A.gershgorinDisc 1) ∧
      (∃! μ : ℂ, μ ∈ Metric.closedBall 0 1 ∧ Module.End.HasEigenvalue (Matrix.toLin' A) μ) ∧
      (∃! μ : ℂ, μ ∈ Metric.closedBall 4 1 ∧ Module.End.HasEigenvalue (Matrix.toLin' A) μ) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then 1 else 4)
  have hr0 : A.offDiagRowSum 0 = 1 := by rw [offDiagRowSum_fin2_zero]; simp [A]
  have hr1 : A.offDiagRowSum 1 = 1 := by rw [offDiagRowSum_fin2_one]; simp [A]
  have hd0 : A.gershgorinDisc 0 = Metric.closedBall 0 1 := by
    rw [gershgorinDisc_def, hr0]; simp [A]
  have hd1 : A.gershgorinDisc 1 = Metric.closedBall 4 1 := by
    rw [gershgorinDisc_def, hr1]; simp [A]
  have hdisj01 : Disjoint (A.gershgorinDisc 0) (A.gershgorinDisc 1) := by
    rw [disjoint_gershgorinDisc_iff, hr0, hr1]
    have hnorm : ‖A 0 0 - A 1 1‖ = 4 := by change ‖(0 : ℂ) - 4‖ = 4; norm_num
    linarith
  have heig0 : ∃! μ : ℂ, μ ∈ A.gershgorinDisc 0 ∧ Module.End.HasEigenvalue (Matrix.toLin' A) μ :=
    existsUnique_eigenvalue_mem_gershgorinDisc_of_disjoint fun j hj ↦ by
      fin_cases j
      · exact (hj rfl).elim
      · exact hdisj01
  have heig1 : ∃! μ : ℂ, μ ∈ A.gershgorinDisc 1 ∧ Module.End.HasEigenvalue (Matrix.toLin' A) μ :=
    existsUnique_eigenvalue_mem_gershgorinDisc_of_disjoint fun j hj ↦ by
      fin_cases j
      · exact hdisj01.symm
      · exact (hj rfl).elim
  rw [hd0] at heig0; rw [hd1] at heig1
  exact ⟨hd0, hd1, hdisj01, heig0, heig1⟩

/-- **Sharpness witness (coinciding discs, non-unique eigenvalues)**: the `2 × 2` skew-symmetric
matrix `(0, 1; -1, 0)` over `ℂ` has coinciding row Gershgorin discs `Metric.closedBall 0 1` that
contain two distinct eigenvalues `Complex.I` and `-Complex.I`. -/
theorem gershgorinDisc_coincident_skew_twoByTwo_witness :
    let S : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -1 else 0)
    Sᵀ = -S ∧
      S.gershgorinDisc 0 = Metric.closedBall 0 1 ∧
      S.gershgorinDisc 1 = Metric.closedBall 0 1 ∧
      Complex.I ∈ S.gershgorinDisc 0 ∧
      -Complex.I ∈ S.gershgorinDisc 0 ∧
      Complex.I ≠ -Complex.I ∧
      Module.End.HasEigenvalue (Matrix.toLin' S) Complex.I ∧
      Module.End.HasEigenvalue (Matrix.toLin' S) (-Complex.I) := by
  dsimp only
  set S : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -1 else 0)
  have hskew : Sᵀ = -S := by ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  have hd0 : S.gershgorinDisc 0 = Metric.closedBall 0 1 := by
    rw [gershgorinDisc_def, offDiagRowSum_fin2_zero]; simp [S]
  have hd1 : S.gershgorinDisc 1 = Metric.closedBall 0 1 := by
    rw [gershgorinDisc_def, offDiagRowSum_fin2_one]; simp [S]
  have hI_ne : Complex.I ≠ -Complex.I := fun h ↦ by
    have him := congrArg Complex.im h; norm_num at him
  have heval : ∀ z : ℂ, S.charpoly.eval z = z ^ 2 + 1 := fun z ↦ by
    rw [Matrix.eval_charpoly, Matrix.det_fin_two]; simp [S]; ring
  have heigI : Module.End.HasEigenvalue (Matrix.toLin' S) Complex.I := by
    rw [hasEigenvalue_toLin'_iff_isRoot_charpoly, IsRoot.def, heval]; simp
  have heignI : Module.End.HasEigenvalue (Matrix.toLin' S) (-Complex.I) := by
    rw [hasEigenvalue_toLin'_iff_isRoot_charpoly, IsRoot.def, heval]; simp
  exact ⟨hskew, hd0, hd1, by rw [hd0]; simp, by rw [hd0]; simp, hI_ne, heigI, heignI⟩

/-- **Sharpness witness (overlapping discs, multiplicity `2 > 1`)**: the `2 × 2` Jordan block
`(0, 1; 0, 0)` over `ℂ` has overlapping Gershgorin discs `Metric.closedBall 0 1` and `{0}`, and its
root `0 ∈ Metric.closedBall 0 1` has characteristic multiplicity `2`. -/
theorem gershgorinDisc_jordan_multiplicity_twoByTwo_witness :
    let J : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    J.gershgorinDisc 0 = Metric.closedBall 0 1 ∧
      J.gershgorinDisc 1 = {0} ∧
      ¬ Disjoint (J.gershgorinDisc 0) (J.gershgorinDisc 1) ∧
      (0 : ℂ) ∈ J.gershgorinDisc 0 ∧
      J.charpoly.IsRoot 0 ∧
      J.charpoly.rootMultiplicity 0 = 2 := by
  dsimp only
  set J : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  have hd0 : J.gershgorinDisc 0 = Metric.closedBall 0 1 := by
    rw [gershgorinDisc_def, offDiagRowSum_fin2_zero]; simp [J]
  have hd1 : J.gershgorinDisc 1 = {0} := by
    rw [gershgorinDisc_def, offDiagRowSum_fin2_one]; simp [J]
  have hnot_disj : ¬ Disjoint (J.gershgorinDisc 0) (J.gershgorinDisc 1) :=
    Set.not_disjoint_iff.mpr ⟨0, J.self_mem_gershgorinDisc 0, J.self_mem_gershgorinDisc 1⟩
  have hchar : J.charpoly = X ^ 2 := by
    rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two]; simp [J]; ring
  have hmult0 : J.charpoly.rootMultiplicity 0 = 2 := by
    rw [hchar, show (X : ℂ[X]) ^ 2 = (X - C 0) ^ 2 by simp, Polynomial.rootMultiplicity_X_sub_C_pow]
  exact ⟨hd0, hd1, hnot_disj, J.self_mem_gershgorinDisc 0, by rw [hchar]; simp, hmult0⟩

end Witnesses

end Matrix

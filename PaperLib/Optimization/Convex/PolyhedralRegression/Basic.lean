module

public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.Dimension.Free
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Half-Space Polyhedra, Maximal Affine Constraints, and Linear Images

This module develops affine reduction and polyhedrality of linear images for finite-dimensional
real half-space polyhedra `A.halfspacePolyhedron b = {x | A *ᵥ x ≤ b}`:

- **Binding and maximal affine constraint sets**: `PaperLib.Matrix.polyhedronBindingSet A b x`
  records rows active at `x`, `PaperLib.Matrix.polyhedronMaxAffineSet A b` records rows binding on
  the entire polyhedron `A.halfspacePolyhedron b`, `PaperLib.Matrix.polyhedronDim A b` defines the
  intrinsic polyhedral dimension `Fintype.card p - rank A_S`, and
  `PaperLib.Matrix.polyhedronHull Q A b` defines the linear image
  `{Q *ᵥ w | w ∈ A.halfspacePolyhedron b}` when nonempty (and `Set.univ` when empty).
- **Topological interior and maximal affine decomposition**:
  `PaperLib.Matrix.interior_halfspacePolyhedron_eq` characterizes the interior of
  `A.halfspacePolyhedron b` by strict inequalities on nonzero rows; for nonempty polyhedra,
  `PaperLib.Matrix.exists_strictSlack_of_halfspacePolyhedron_nonempty` constructs a strict-slack
  point on the complement of the maximal affine set via uniform averaging, showing that the
  complementary inequality polyhedron has nonempty interior
  (`PaperLib.Matrix.interior_compl_halfspacePolyhedron_nonempty`), that the maximal affine
  equations cut out `affineSpan ℝ (A.halfspacePolyhedron b)`
  (`PaperLib.Matrix.setOf_polyhedronMaxAffineSet_eq_affineSpan`), and that
  `PaperLib.Matrix.polyhedronDim A b` equals
  `Module.finrank ℝ (vectorSpan ℝ (A.halfspacePolyhedron b))`
  (`PaperLib.Matrix.polyhedronDim_eq_finrank_vectorSpan`).
- **Subspace coordinate reduction**: `PaperLib.Matrix.exists_fullColRank_ker_submatrix` constructs
  an injective coordinate matrix `V` spanning the kernel of the maximal affine submatrix `A_S`, and
  `PaperLib.Matrix.halfspacePolyhedron_subspace_bijOn`,
  `PaperLib.Matrix.interior_reducedPolyhedron_nonempty`, and
  `PaperLib.Matrix.rank_reducedSubmatrix_eq` establish the affine bijection onto the
  full-dimensional reduced polyhedron `A'.halfspacePolyhedron b'` with `A' = A_{-S} * V`,
  `b' = b_{-S} - A_{-S} *ᵥ ξ`, and `A'.rank = A.rank - A_S.rank`.
- **Polyhedrality of linear images**:
  `PaperLib.Matrix.exists_halfspacePolyhedron_eq_polyhedronHull`,
  `PaperLib.Matrix.isConvexPolyhedron_polyhedronHull`, `PaperLib.Matrix.isClosed_polyhedronHull`,
  and `PaperLib.Matrix.convex_polyhedronHull` prove via Fourier–Motzkin duality and
  Minkowski–Weyl duality that every `PaperLib.Matrix.polyhedronHull Q A b` is a half-space
  polyhedron, hence closed and convex.

## Main declarations

- `PaperLib.Matrix.polyhedronBindingSet`, `PaperLib.Matrix.polyhedronMaxAffineSet`,
  `PaperLib.Matrix.polyhedronDim`, `PaperLib.Matrix.polyhedronHull`: binding constraints, maximal
  affine constraints, polyhedral dimension, and polyhedral hulls.
- `PaperLib.Matrix.interior_halfspacePolyhedron_eq`,
  `PaperLib.Matrix.interior_halfspacePolyhedron_eq_of_row_ne_zero`,
  `PaperLib.Matrix.exists_strictSlack_of_halfspacePolyhedron_nonempty`,
  `PaperLib.Matrix.interior_compl_halfspacePolyhedron_nonempty`,
  `PaperLib.Matrix.setOf_polyhedronMaxAffineSet_eq_affineSpan`,
  `PaperLib.Matrix.polyhedronDim_eq_finrank_vectorSpan`: topological interior, strict-slack
  existence, affine hull characterization, and representation invariance of polyhedral dimension.
- `PaperLib.Matrix.exists_fullColRank_ker_submatrix`,
  `PaperLib.Matrix.halfspacePolyhedron_subspace_bijOn`,
  `PaperLib.Matrix.interior_reducedPolyhedron_nonempty`,
  `PaperLib.Matrix.rank_reducedSubmatrix_eq`: full-column-rank kernel parametrization and subspace
  coordinate reduction.
- `PaperLib.Matrix.exists_halfspacePolyhedron_eq_polyhedronHull`,
  `PaperLib.Matrix.isConvexPolyhedron_polyhedronHull`, `PaperLib.Matrix.isClosed_polyhedronHull`,
  `PaperLib.Matrix.convex_polyhedronHull`: half-space presentation, closedness, and convexity of
  `PaperLib.Matrix.polyhedronHull`.

## References

- R. J. Tibshirani and J. Taylor, *The solution path of the generalized lasso*, Ann. Statist. 39
  (2011), no. 3, 1335–1371, DOI `10.1214/11-aos878`.
- R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  DOI `10.1515/9781400873173`.
- B. Grünbaum, *Convex Polytopes*, 2nd ed., Springer, 2003, DOI `10.1007/978-1-4613-0019-9`.
* James Yang, Trevor Hastie, *A Fast Coordinate Descent Method for High-Dimensional Non-Negative
  Least Squares using a Unified Sparse Regression Framework*, arXiv:2410.03014 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Topology

namespace PaperLib.Matrix

open _root_.Matrix

private lemma submatrix_val_mulVec {m p : Type*} [Fintype p]
    (A : Matrix m p ℝ) (P : m → Prop) (v : p → ℝ) (i : {i // P i}) :
    (A.submatrix (Subtype.val : {i // P i} → m) id *ᵥ v) i = (A *ᵥ v) i.val :=
  rfl

private lemma submatrix_mul_mulVec {m p d : Type*} [Fintype p] [Fintype d]
    (A : Matrix m p ℝ) (P : m → Prop) (V : Matrix p d ℝ) (x' : d → ℝ) (i : {i // P i}) :
    ((A.submatrix (Subtype.val : {i // P i} → m) id * V) *ᵥ x') i = (A *ᵥ (V *ᵥ x')) i.val := by
  rw [mulVec_mulVec]
  rfl

/-! ### Binding constraints, maximal affine sets, dimension, and polyhedral hulls -/

section Definitions

/-- The set of row indices `i` where `(A *ᵥ x) i = b i`. -/
@[expose]
def polyhedronBindingSet {m p : Type*} [Fintype p] (A : Matrix m p ℝ) (b : m → ℝ)
    (x : p → ℝ) : Set m :=
  {i | (A *ᵥ x) i = b i}

/-- Definitional equality for `PaperLib.Matrix.polyhedronBindingSet`. -/
lemma polyhedronBindingSet_def {m p : Type*} [Fintype p] (A : Matrix m p ℝ) (b : m → ℝ)
    (x : p → ℝ) :
    polyhedronBindingSet A b x = {i | (A *ᵥ x) i = b i} :=
  rfl

/-- Membership in `polyhedronBindingSet A b x` holds if and only if `(A *ᵥ x) i = b i`. -/
@[simp, grind =]
lemma mem_polyhedronBindingSet_iff {m p : Type*} [Fintype p] {A : Matrix m p ℝ} {b : m → ℝ}
    {x : p → ℝ} {i : m} :
    i ∈ polyhedronBindingSet A b x ↔ (A *ᵥ x) i = b i :=
  Iff.rfl

/-- The maximal affine constraint set of `(A, b)`, consisting of all row indices `i` where
`(A *ᵥ x) i = b i` for every `x ∈ A.halfspacePolyhedron b`. -/
@[expose]
def polyhedronMaxAffineSet {m p : Type*} [Fintype p] (A : Matrix m p ℝ) (b : m → ℝ) : Set m :=
  {i | ∀ x ∈ A.halfspacePolyhedron b, (A *ᵥ x) i = b i}

/-- Definitional equality for `PaperLib.Matrix.polyhedronMaxAffineSet`. -/
lemma polyhedronMaxAffineSet_def {m p : Type*} [Fintype p] (A : Matrix m p ℝ) (b : m → ℝ) :
    polyhedronMaxAffineSet A b = {i | ∀ x ∈ A.halfspacePolyhedron b, (A *ᵥ x) i = b i} :=
  rfl

/-- Membership in `polyhedronMaxAffineSet A b` holds if and only if `(A *ᵥ x) i = b i` for all
`x ∈ A.halfspacePolyhedron b`. -/
@[grind =]
lemma mem_polyhedronMaxAffineSet_iff {m p : Type*} [Fintype p] {A : Matrix m p ℝ} {b : m → ℝ}
    {i : m} :
    i ∈ polyhedronMaxAffineSet A b ↔ ∀ x ∈ A.halfspacePolyhedron b, (A *ᵥ x) i = b i :=
  Iff.rfl

/-- Every constraint in `polyhedronMaxAffineSet A b` binds at every point `x` of
`A.halfspacePolyhedron b`. -/
lemma polyhedronMaxAffineSet_subset_polyhedronBindingSet {m p : Type*} [Fintype p]
    {A : Matrix m p ℝ} {b : m → ℝ} {x : p → ℝ} (hx : x ∈ A.halfspacePolyhedron b) :
    polyhedronMaxAffineSet A b ⊆ polyhedronBindingSet A b x :=
  fun _ hi ↦ hi x hx

/-- The polyhedral dimension `Fintype.card p - rank A_S` of `(A, b)`, where `A_S` is the row
submatrix of `A` indexed by `polyhedronMaxAffineSet A b`. -/
@[expose]
noncomputable def polyhedronDim {m p : Type*} [Fintype p]
    (A : Matrix m p ℝ) (b : m → ℝ) : ℕ :=
  Fintype.card p - (A.submatrix (Subtype.val : polyhedronMaxAffineSet A b → m) id).rank

/-- Definitional equality for `PaperLib.Matrix.polyhedronDim`. -/
lemma polyhedronDim_def {m p : Type*} [Fintype p] (A : Matrix m p ℝ) (b : m → ℝ) :
    polyhedronDim A b =
      Fintype.card p - (A.submatrix (Subtype.val : polyhedronMaxAffineSet A b → m) id).rank :=
  rfl

/-- The `P`-hull of `Q`, defined as `{Q *ᵥ w | w ∈ A.halfspacePolyhedron b}` when
`A.halfspacePolyhedron b` is nonempty, and `Set.univ` when `A.halfspacePolyhedron b` is empty. -/
@[expose]
noncomputable def polyhedronHull {m n p : Type*} [Fintype p]
    (Q : Matrix n p ℝ) (A : Matrix m p ℝ) (b : m → ℝ) : Set (n → ℝ) :=
  let _ := Classical.propDecidable (A.halfspacePolyhedron b).Nonempty
  if (A.halfspacePolyhedron b).Nonempty then
    {x | ∃ w ∈ A.halfspacePolyhedron b, Q *ᵥ w = x}
  else
    Set.univ

/-- Definitional equality for `PaperLib.Matrix.polyhedronHull`. -/
lemma polyhedronHull_def {m n p : Type*} [Fintype p]
    (Q : Matrix n p ℝ) (A : Matrix m p ℝ) (b : m → ℝ) :
    polyhedronHull Q A b =
      let _ := Classical.propDecidable (A.halfspacePolyhedron b).Nonempty
      if (A.halfspacePolyhedron b).Nonempty then
        {x | ∃ w ∈ A.halfspacePolyhedron b, Q *ᵥ w = x}
      else
        Set.univ :=
  rfl

/-- Membership characterization for `PaperLib.Matrix.polyhedronHull`. -/
@[grind =]
lemma mem_polyhedronHull_iff {m n p : Type*} [Fintype p]
    {Q : Matrix n p ℝ} {A : Matrix m p ℝ} {b : m → ℝ} {x : n → ℝ} :
    x ∈ polyhedronHull Q A b ↔
      ((A.halfspacePolyhedron b).Nonempty → ∃ w ∈ A.halfspacePolyhedron b, Q *ᵥ w = x) := by
  classical
  simp only [polyhedronHull]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- When `A.halfspacePolyhedron b` is nonempty, `polyhedronHull Q A b` equals the linear image
`{x | ∃ w ∈ A.halfspacePolyhedron b, Q *ᵥ w = x}`. -/
lemma polyhedronHull_of_nonempty {m n p : Type*} [Fintype p]
    (Q : Matrix n p ℝ) {A : Matrix m p ℝ} {b : m → ℝ}
    (hne : (A.halfspacePolyhedron b).Nonempty) :
    polyhedronHull Q A b = {x | ∃ w ∈ A.halfspacePolyhedron b, Q *ᵥ w = x} := by
  classical
  simp [polyhedronHull, hne]

/-- Membership in `polyhedronHull Q A b` when `A.halfspacePolyhedron b` is nonempty. -/
lemma mem_polyhedronHull_iff_of_nonempty {m n p : Type*} [Fintype p]
    {Q : Matrix n p ℝ} {A : Matrix m p ℝ} {b : m → ℝ}
    (hne : (A.halfspacePolyhedron b).Nonempty) {x : n → ℝ} :
    x ∈ polyhedronHull Q A b ↔ ∃ w ∈ A.halfspacePolyhedron b, Q *ᵥ w = x := by
  simp [mem_polyhedronHull_iff, hne]

/-- When `A.halfspacePolyhedron b` is empty, `polyhedronHull Q A b` equals `Set.univ`. -/
@[simp]
lemma polyhedronHull_of_empty {m n p : Type*} [Fintype p]
    (Q : Matrix n p ℝ) {A : Matrix m p ℝ} {b : m → ℝ}
    (hempty : A.halfspacePolyhedron b = ∅) :
    polyhedronHull Q A b = Set.univ := by
  classical
  simp [polyhedronHull, hempty]

/-- Every polyhedral hull `polyhedronHull Q A b` is a convex subset of `n → ℝ`. -/
theorem convex_polyhedronHull {m n p : Type*} [Fintype p]
    (Q : Matrix n p ℝ) (A : Matrix m p ℝ) (b : m → ℝ) :
    Convex ℝ (polyhedronHull Q A b) := by
  by_cases hne : (A.halfspacePolyhedron b).Nonempty
  · have himg : polyhedronHull Q A b =
        (Q.mulVecLin : (p → ℝ) →ₗ[ℝ] (n → ℝ)) '' A.halfspacePolyhedron b := by
      ext x
      rw [mem_polyhedronHull_iff_of_nonempty hne, Set.mem_image]
      rfl
    rw [himg]
    exact (A.convex_halfspacePolyhedron b).linear_image Q.mulVecLin
  · rw [polyhedronHull_of_empty Q (Set.not_nonempty_iff_eq_empty.mp hne)]
    exact convex_univ

end Definitions

/-! ### Topological interior and maximal affine decomposition -/

section InteriorAndAffineSpan

/-- The topological interior of `A.halfspacePolyhedron b` consists of all points in
`A.halfspacePolyhedron b` where every nonzero row of `A` holds with strict inequality. -/
theorem interior_halfspacePolyhedron_eq {m p : Type*} [Finite m] [Fintype p]
    (A : Matrix m p ℝ) (b : m → ℝ) :
    interior (A.halfspacePolyhedron b) =
      {x ∈ A.halfspacePolyhedron b | ∀ i, A i ≠ 0 → (A *ᵥ x) i < b i} := by
  classical
  ext x
  refine ⟨fun hx ↦ ⟨interior_subset hx, fun i hi ↦ ?_⟩, fun ⟨hxP, hstrict⟩ ↦ ?_⟩
  · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hi
    have hdot_pos : 0 < A i ⬝ᵥ A i :=
      Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (A i j))
        ⟨j₀, Finset.mem_univ j₀, mul_self_pos.mpr hj₀⟩
    have hcont : Continuous (fun t : ℝ ↦ x + t • A i) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hnhds : (fun t : ℝ ↦ x + t • A i) ⁻¹' interior (A.halfspacePolyhedron b) ∈ 𝓝 (0 : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using isOpen_interior.mem_nhds hx)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    have ht_pos : 0 < ε / 2 := half_pos hε
    have ht_mem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [mem_ball_zero_iff, Real.norm_of_nonneg ht_pos.le]
      linarith
    have hfeas : x + (ε / 2) • A i ∈ A.halfspacePolyhedron b :=
      interior_subset (hball ht_mem)
    have hle : (A *ᵥ (x + (ε / 2) • A i)) i ≤ b i := hfeas i
    rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hle
    have hle' : (A *ᵥ x) i + (ε / 2) * (A i ⬝ᵥ A i) ≤ b i := hle
    have hmul_pos : 0 < (ε / 2) * (A i ⬝ᵥ A i) := mul_pos ht_pos hdot_pos
    change (A *ᵥ x) i < b i
    linarith
  · let U : m → Set (p → ℝ) := fun i ↦ {z | A i ≠ 0 → (A *ᵥ z) i < b i}
    have hU_open : IsOpen (⋂ i : m, U i) := by
      refine isOpen_iInter_of_finite fun i ↦ ?_
      by_cases hi : A i ≠ 0
      · have hUi : U i = {z : p → ℝ | (A *ᵥ z) i < b i} := by
          ext z
          simp [U, hi]
        rw [hUi]
        have hcont : Continuous (fun z : p → ℝ ↦ (A *ᵥ z) i) :=
          (LinearMap.proj i ∘ₗ A.mulVecLin).continuous_of_finiteDimensional
        exact isOpen_lt hcont continuous_const
      · have hUi : U i = Set.univ := by
          ext z
          simp [U, hi]
        rw [hUi]
        exact isOpen_univ
    have hxU : x ∈ ⋂ i : m, U i := by
      rw [Set.mem_iInter]
      intro i hi
      exact hstrict i hi
    have hUP : (⋂ i : m, U i) ⊆ A.halfspacePolyhedron b := by
      intro z hz i
      have hzi : A i ≠ 0 → (A *ᵥ z) i < b i := Set.mem_iInter.mp hz i
      by_cases hi : A i ≠ 0
      · exact (hzi hi).le
      · have hAi : A i = 0 := not_not.mp hi
        have hxi : (A *ᵥ x) i ≤ b i := hxP i
        have hzero : (A *ᵥ z) i = (A *ᵥ x) i := by
          simp [mulVec, hAi]
        exact hzero ▸ hxi
    exact interior_maximal hUP hU_open hxU

/-- When every row of `A` is nonzero, the topological interior of `A.halfspacePolyhedron b` is
given by strict inequalities on all rows. -/
theorem interior_halfspacePolyhedron_eq_of_row_ne_zero {m p : Type*} [Finite m] [Fintype p]
    (A : Matrix m p ℝ) (b : m → ℝ) (hA : ∀ i, A i ≠ 0) :
    interior (A.halfspacePolyhedron b) =
      {x ∈ A.halfspacePolyhedron b | ∀ i, (A *ᵥ x) i < b i} := by
  rw [interior_halfspacePolyhedron_eq A b]
  ext x
  simp [hA]

/-- For a nonempty half-space polyhedron `A.halfspacePolyhedron b`, there exists a point
`xbar ∈ A.halfspacePolyhedron b` satisfying strict inequality `(A *ᵥ xbar) i < b i` on every
row `i ∉ polyhedronMaxAffineSet A b`. -/
theorem exists_strictSlack_of_halfspacePolyhedron_nonempty {m p : Type*} [Finite m] [Fintype p]
    (A : Matrix m p ℝ) (b : m → ℝ) (hne : (A.halfspacePolyhedron b).Nonempty) :
    ∃ xbar ∈ A.halfspacePolyhedron b,
      ∀ i, i ∉ polyhedronMaxAffineSet A b → (A *ᵥ xbar) i < b i := by
  classical
  let _ := Fintype.ofFinite m
  obtain ⟨x₀, hx₀⟩ := hne
  let T : Finset m := Finset.univ.filter (· ∉ polyhedronMaxAffineSet A b)
  by_cases hT : T.Nonempty
  · have hwit : ∀ i : m, ∃ xi ∈ A.halfspacePolyhedron b,
        (i ∉ polyhedronMaxAffineSet A b → (A *ᵥ xi) i < b i) := by
      intro i
      by_cases hi : i ∈ polyhedronMaxAffineSet A b
      · exact ⟨x₀, hx₀, fun hni ↦ False.elim (hni hi)⟩
      · simp only [mem_polyhedronMaxAffineSet_iff, not_forall] at hi
        obtain ⟨xi, hxi, hne_i⟩ := hi
        exact ⟨xi, hxi, fun _ ↦ lt_of_le_of_ne (hxi i) hne_i⟩
    choose x hx_mem hx_lt using hwit
    let xbar : p → ℝ := (T.card : ℝ)⁻¹ • ∑ j ∈ T, x j
    have hcard_pos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hT.card_pos
    have hxbar_mem : xbar ∈ A.halfspacePolyhedron b := by
      intro i
      rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, mulVec_sum, Finset.sum_apply]
      have hsum_le : (∑ j ∈ T, (A *ᵥ x j) i) ≤ (T.card : ℝ) * b i := by
        calc
          (∑ j ∈ T, (A *ᵥ x j) i) ≤ ∑ _j ∈ T, b i :=
            Finset.sum_le_sum fun j _ ↦ hx_mem j i
          _ = (T.card : ℝ) * b i := by simp
      calc
        (T.card : ℝ)⁻¹ * (∑ j ∈ T, (A *ᵥ x j) i)
          ≤ (T.card : ℝ)⁻¹ * ((T.card : ℝ) * b i) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcard_pos.le)
        _ = b i := inv_mul_cancel_left₀ hcard_pos.ne' (b i)
    refine ⟨xbar, hxbar_mem, fun i hi ↦ ?_⟩
    have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, mulVec_sum, Finset.sum_apply,
      ← Finset.add_sum_erase T (fun j ↦ (A *ᵥ x j) i) hiT]
    have hlt_i : (A *ᵥ x i) i < b i := hx_lt i hi
    have hle_rest : (∑ j ∈ T.erase i, (A *ᵥ x j) i) ≤ ((T.card - 1 : ℕ) : ℝ) * b i := by
      calc
        (∑ j ∈ T.erase i, (A *ᵥ x j) i) ≤ ∑ _j ∈ T.erase i, b i :=
          Finset.sum_le_sum fun j _ ↦ hx_mem j i
        _ = ((T.card - 1 : ℕ) : ℝ) * b i := by
          simp [Finset.card_erase_of_mem hiT]
    have hcard_ge : 1 ≤ T.card := hT.card_pos
    have hsum_lt : (A *ᵥ x i) i + ∑ j ∈ T.erase i, (A *ᵥ x j) i < (T.card : ℝ) * b i := by
      have hcast : ((T.card - 1 : ℕ) : ℝ) = (T.card : ℝ) - 1 := by
        rw [Nat.cast_sub hcard_ge, Nat.cast_one]
      rw [hcast] at hle_rest
      linarith
    calc
      (T.card : ℝ)⁻¹ * ((A *ᵥ x i) i + ∑ j ∈ T.erase i, (A *ᵥ x j) i)
        < (T.card : ℝ)⁻¹ * ((T.card : ℝ) * b i) :=
          mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hcard_pos)
      _ = b i := inv_mul_cancel_left₀ hcard_pos.ne' (b i)
  · refine ⟨x₀, hx₀, fun i hi ↦ ?_⟩
    exact False.elim (hT ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)

/-- For a nonempty half-space polyhedron `A.halfspacePolyhedron b`, removing the maximal affine
rows `S := polyhedronMaxAffineSet A b` leaves a half-space polyhedron with nonempty interior. -/
theorem interior_compl_halfspacePolyhedron_nonempty {m p : Type*} [Finite m] [Fintype p]
    (A : Matrix m p ℝ) (b : m → ℝ) (hne : (A.halfspacePolyhedron b).Nonempty) :
    (interior
      ((A.submatrix
          (Subtype.val : {i // i ∉ polyhedronMaxAffineSet A b} → m) id).halfspacePolyhedron
        (fun i : {i // i ∉ polyhedronMaxAffineSet A b} ↦ b i.val))).Nonempty := by
  obtain ⟨xbar, _, hxbar⟩ := exists_strictSlack_of_halfspacePolyhedron_nonempty A b hne
  let A_compl := A.submatrix (Subtype.val : {i // i ∉ polyhedronMaxAffineSet A b} → m) id
  let b_compl : {i // i ∉ polyhedronMaxAffineSet A b} → ℝ := fun i ↦ b i.val
  refine ⟨xbar, ?_⟩
  rw [interior_halfspacePolyhedron_eq A_compl b_compl]
  refine ⟨fun i ↦ (hxbar i.val i.property).le, fun i _ ↦ hxbar i.val i.property⟩

/-- For a nonempty half-space polyhedron `A.halfspacePolyhedron b`, the affine subspace defined by
the maximal affine equations `(A *ᵥ x) i = b i` (`i ∈ polyhedronMaxAffineSet A b`) coincides
with `affineSpan ℝ (A.halfspacePolyhedron b)`. -/
theorem setOf_polyhedronMaxAffineSet_eq_affineSpan {m p : Type*} [Finite m] [Fintype p]
    (A : Matrix m p ℝ) (b : m → ℝ) (hne : (A.halfspacePolyhedron b).Nonempty) :
    {x | ∀ i ∈ polyhedronMaxAffineSet A b, (A *ᵥ x) i = b i} =
      (affineSpan ℝ (A.halfspacePolyhedron b) : Set (p → ℝ)) := by
  classical
  let _ := Fintype.ofFinite m
  ext x
  refine ⟨fun hx ↦ ?_, fun hx i hi ↦ ?_⟩
  · obtain ⟨xbar, hxbar, hxbar_lt⟩ := exists_strictSlack_of_halfspacePolyhedron_nonempty A b hne
    let v : p → ℝ := x - xbar
    let T : Finset m := Finset.univ.filter (· ∉ polyhedronMaxAffineSet A b)
    let r : m → ℝ := fun i ↦ (b i - (A *ᵥ xbar) i) / (|(A *ᵥ v) i| + 1)
    have hr_pos : ∀ i ∈ T, 0 < r i := by
      intro i hi
      have hiS : i ∉ polyhedronMaxAffineSet A b := (Finset.mem_filter.mp hi).2
      have hnum : 0 < b i - (A *ᵥ xbar) i := sub_pos.mpr (hxbar_lt i hiS)
      have hden : 0 < |(A *ᵥ v) i| + 1 := by positivity
      exact div_pos hnum hden
    obtain ⟨t, ht_pos, ht_le⟩ : ∃ t : ℝ, 0 < t ∧ ∀ i ∈ T, t ≤ r i := by
      by_cases hT : T.Nonempty
      · exact ⟨T.inf' hT r, (Finset.lt_inf'_iff hT).mpr hr_pos, fun i hi ↦ Finset.inf'_le r hi⟩
      · refine ⟨1, zero_lt_one, fun i hi ↦ False.elim (hT ⟨i, hi⟩)⟩
    have hxt : xbar + t • v ∈ A.halfspacePolyhedron b := by
      intro i
      rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hi : i ∈ polyhedronMaxAffineSet A b
      · have hvi : (A *ᵥ v) i = 0 := by
          simp only [v, mulVec_sub, Pi.sub_apply, hx i hi, hi xbar hxbar, sub_self]
        rw [hi xbar hxbar, hvi, mul_zero, add_zero]
      · have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        have hden : 0 < |(A *ᵥ v) i| + 1 := by positivity
        have hv_le : (A *ᵥ v) i ≤ |(A *ᵥ v) i| + 1 :=
          (le_abs_self _).trans (lt_add_one _).le
        have hmul_le : t * (A *ᵥ v) i ≤ b i - (A *ᵥ xbar) i := by
          calc
            t * (A *ᵥ v) i ≤ t * (|(A *ᵥ v) i| + 1) :=
              mul_le_mul_of_nonneg_left hv_le ht_pos.le
            _ ≤ r i * (|(A *ᵥ v) i| + 1) :=
              mul_le_mul_of_nonneg_right (ht_le i hiT) hden.le
            _ = b i - (A *ᵥ xbar) i := div_mul_cancel₀ _ hden.ne'
        linarith
    have htv_mem : t • v ∈ vectorSpan ℝ (A.halfspacePolyhedron b) := by
      simpa [vsub_eq_sub, add_sub_cancel_left] using
        vsub_mem_vectorSpan ℝ hxt hxbar
    have hv_mem : v ∈ (affineSpan ℝ (A.halfspacePolyhedron b)).direction := by
      rw [direction_affineSpan]
      have hsmul : t⁻¹ • (t • v) ∈ vectorSpan ℝ (A.halfspacePolyhedron b) :=
        (vectorSpan ℝ (A.halfspacePolyhedron b)).smul_mem t⁻¹ htv_mem
      rwa [smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul] at hsmul
    have hx_eq : v +ᵥ xbar = x := by
      simp [v]
    rw [← hx_eq]
    exact AffineSubspace.vadd_mem_of_mem_direction hv_mem
      (subset_affineSpan ℝ (A.halfspacePolyhedron b) hxbar)
  · let f : (p → ℝ) →ᵃ[ℝ] ℝ := (LinearMap.proj i ∘ₗ A.mulVecLin).toAffineMap
    have heq : (A.halfspacePolyhedron b).EqOn f (AffineMap.const ℝ (p → ℝ) (b i)) :=
      fun y hy ↦ hi y hy
    exact AffineMap.eqOn_affineSpan heq hx

/-- For a nonempty half-space polyhedron `A.halfspacePolyhedron b`, `vectorSpan ℝ` of the
polyhedron equals the kernel of the maximal affine submatrix `A_S`. -/
theorem vectorSpan_halfspacePolyhedron_eq_ker {m p : Type*} [Finite m] [Fintype p]
    (A : Matrix m p ℝ) (b : m → ℝ) (hne : (A.halfspacePolyhedron b).Nonempty) :
    vectorSpan ℝ (A.halfspacePolyhedron b) =
      LinearMap.ker (A.submatrix (Subtype.val : polyhedronMaxAffineSet A b → m) id).mulVecLin := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀_span : x₀ ∈ affineSpan ℝ (A.halfspacePolyhedron b) :=
    subset_affineSpan ℝ (A.halfspacePolyhedron b) hx₀
  ext v
  have hv_dir : v ∈ vectorSpan ℝ (A.halfspacePolyhedron b) ↔
      v +ᵥ x₀ ∈ affineSpan ℝ (A.halfspacePolyhedron b) := by
    rw [← direction_affineSpan ℝ (A.halfspacePolyhedron b)]
    exact (AffineSubspace.vadd_mem_iff_mem_direction v hx₀_span).symm
  rw [hv_dir]
  change v + x₀ ∈ (affineSpan ℝ (A.halfspacePolyhedron b) : Set (p → ℝ)) ↔ _
  rw [← setOf_polyhedronMaxAffineSet_eq_affineSpan A b ⟨x₀, hx₀⟩, Set.mem_ofPred_eq,
    LinearMap.mem_ker, funext_iff, Subtype.forall]
  simp only [Pi.zero_apply]
  refine forall₂_congr fun i hi ↦ ?_
  rw [mulVecLin_apply, submatrix_val_mulVec, mulVec_add, Pi.add_apply, hi x₀ hx₀, add_eq_right]

/-- For a nonempty half-space polyhedron `A.halfspacePolyhedron b`, `polyhedronDim A b` equals
`Module.finrank ℝ (vectorSpan ℝ (A.halfspacePolyhedron b))`, establishing representation
invariance of polyhedral dimension. -/
theorem polyhedronDim_eq_finrank_vectorSpan {m p : Type*} [Finite m] [Fintype p]
    (A : Matrix m p ℝ) (b : m → ℝ) (hne : (A.halfspacePolyhedron b).Nonempty) :
    polyhedronDim A b = Module.finrank ℝ (vectorSpan ℝ (A.halfspacePolyhedron b)) := by
  let A_S := A.submatrix (Subtype.val : polyhedronMaxAffineSet A b → m) id
  have hrn := LinearMap.finrank_range_add_finrank_ker A_S.mulVecLin
  rw [A_S.finrank_range_mulVecLin, ← vectorSpan_halfspacePolyhedron_eq_ker A b hne,
    Module.finrank_pi ℝ] at hrn
  dsimp only [A_S] at hrn
  rw [polyhedronDim]
  omega

/-- Two nonempty presentations of the same half-space polyhedron have the same
`polyhedronDim`. -/
theorem polyhedronDim_eq_of_halfspacePolyhedron_eq {m₁ m₂ p : Type*}
    [Finite m₁] [Finite m₂] [Fintype p]
    {A₁ : Matrix m₁ p ℝ} {b₁ : m₁ → ℝ} {A₂ : Matrix m₂ p ℝ} {b₂ : m₂ → ℝ}
    (hne : (A₁.halfspacePolyhedron b₁).Nonempty)
    (heq : A₁.halfspacePolyhedron b₁ = A₂.halfspacePolyhedron b₂) :
    polyhedronDim A₁ b₁ = polyhedronDim A₂ b₂ := by
  rw [polyhedronDim_eq_finrank_vectorSpan A₁ b₁ hne, heq,
    ← polyhedronDim_eq_finrank_vectorSpan A₂ b₂ (heq ▸ hne)]

end InteriorAndAffineSpan

/-! ### Subspace coordinate reduction -/

section SubspaceReduction

/-- For a nonempty half-space polyhedron `A.halfspacePolyhedron b`, there exists a full-column-rank
matrix `V : Matrix p (Fin (polyhedronDim A b)) ℝ` whose columns span the kernel of the maximal
affine submatrix `A_S`. -/
theorem exists_fullColRank_ker_submatrix {m p : Type*} [Finite m] [Fintype p]
    (A : Matrix m p ℝ) (b : m → ℝ) (hne : (A.halfspacePolyhedron b).Nonempty) :
    ∃ V : Matrix p (Fin (polyhedronDim A b)) ℝ,
      LinearMap.ker V.mulVecLin = ⊥ ∧
        (A.submatrix (Subtype.val : polyhedronMaxAffineSet A b → m) id) * V = 0 := by
  let W := vectorSpan ℝ (A.halfspacePolyhedron b)
  have hdim : Module.finrank ℝ W = polyhedronDim A b :=
    (polyhedronDim_eq_finrank_vectorSpan A b hne).symm
  let B : Module.Basis (Fin (polyhedronDim A b)) ℝ W :=
    Module.finBasisOfFinrankEq ℝ W hdim
  let V : Matrix p (Fin (polyhedronDim A b)) ℝ := _root_.Matrix.of fun i j ↦ (B j : p → ℝ) i
  have hmulVec (x' : Fin (polyhedronDim A b) → ℝ) :
      V *ᵥ x' = ((∑ j, x' j • B j : W) : p → ℝ) := by
    ext i
    simp [V, mulVec, dotProduct, mul_comm]
  refine ⟨V, ?_, ?_⟩
  · rw [Submodule.eq_bot_iff]
    intro x' hx'
    rw [LinearMap.mem_ker, mulVecLin_apply, hmulVec] at hx'
    have hsum : (∑ j, x' j • B j : W) = 0 := Subtype.coe_injective hx'
    ext j
    exact Fintype.linearIndependent_iff.mp B.linearIndependent x' hsum j
  · ext i j
    have hker : (B j : p → ℝ) ∈
        LinearMap.ker (A.submatrix (Subtype.val : polyhedronMaxAffineSet A b → m) id).mulVecLin :=
      (vectorSpan_halfspacePolyhedron_eq_ker A b hne) ▸ (B j).property
    have hrow : ((A.submatrix (Subtype.val : polyhedronMaxAffineSet A b → m) id) *ᵥ
        (B j : p → ℝ)) i = 0 :=
      congrFun (LinearMap.mem_ker.mp hker) i
    simpa [V, _root_.Matrix.mul_apply, mulVec, dotProduct] using hrow

/-- Any injective matrix `V : Matrix p d ℝ` with `Fintype.card d = polyhedronDim A b` and
`A_S * V = 0` has range equal to the kernel of `A_S`. -/
lemma range_mulVecLin_eq_ker_of_submatrix {m p d : Type*} [Finite m] [Fintype p] [Fintype d]
    (A : Matrix m p ℝ) (b : m → ℝ) (hne : (A.halfspacePolyhedron b).Nonempty)
    (V : Matrix p d ℝ) (hd : Fintype.card d = polyhedronDim A b)
    (hVker : LinearMap.ker V.mulVecLin = ⊥)
    (hVA : (A.submatrix (Subtype.val : polyhedronMaxAffineSet A b → m) id) * V = 0) :
    LinearMap.range V.mulVecLin =
      LinearMap.ker (A.submatrix (Subtype.val : polyhedronMaxAffineSet A b → m) id).mulVecLin := by
  let A_S := A.submatrix (Subtype.val : polyhedronMaxAffineSet A b → m) id
  have hle : LinearMap.range V.mulVecLin ≤ LinearMap.ker A_S.mulVecLin := by
    rintro _ ⟨x', rfl⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, hVA, zero_mulVec]
  have hrnV := LinearMap.finrank_range_add_finrank_ker V.mulVecLin
  rw [hVker, finrank_bot, add_zero, Module.finrank_pi ℝ, hd,
    polyhedronDim_eq_finrank_vectorSpan A b hne,
    vectorSpan_halfspacePolyhedron_eq_ker A b hne] at hrnV
  exact Submodule.eq_of_le_of_finrank_eq hle hrnV

/-- Subspace coordinate reduction maps the reduced polyhedron `A'.halfspacePolyhedron b'`
bijectively onto `A.halfspacePolyhedron b` via `x' ↦ ξ + V *ᵥ x'`. -/
theorem halfspacePolyhedron_subspace_bijOn {m p d : Type*} [Finite m] [Fintype p] [Fintype d]
    (A : Matrix m p ℝ) (b : m → ℝ) (hne : (A.halfspacePolyhedron b).Nonempty)
    (ξ : p → ℝ) (hξ : ∀ i ∈ polyhedronMaxAffineSet A b, (A *ᵥ ξ) i = b i)
    (V : Matrix p d ℝ) (hd : Fintype.card d = polyhedronDim A b)
    (hVker : LinearMap.ker V.mulVecLin = ⊥)
    (hVA : (A.submatrix (Subtype.val : polyhedronMaxAffineSet A b → m) id) * V = 0) :
    Set.BijOn (fun x' : d → ℝ ↦ ξ + V *ᵥ x')
      ((A.submatrix (Subtype.val : {i // i ∉ polyhedronMaxAffineSet A b} → m) id *
          V).halfspacePolyhedron
        ((fun i : {i // i ∉ polyhedronMaxAffineSet A b} ↦ b i.val) -
          A.submatrix (Subtype.val : {i // i ∉ polyhedronMaxAffineSet A b} → m) id *ᵥ ξ))
      (A.halfspacePolyhedron b) := by
  let S := polyhedronMaxAffineSet A b
  let A_S := A.submatrix (Subtype.val : S → m) id
  let A_compl := A.submatrix (Subtype.val : {i // i ∉ S} → m) id
  let A' := A_compl * V
  let b' := (fun i : {i // i ∉ S} ↦ b i.val) - A_compl *ᵥ ξ
  refine ⟨fun x' hx' i ↦ ?_, fun x₁ _ x₂ _ h12 ↦ ?_, fun x hx ↦ ?_⟩
  · rw [mulVec_add, Pi.add_apply]
    by_cases hi : i ∈ S
    · have hVAi : (A *ᵥ (V *ᵥ x')) i = 0 := by
        have h := congrFun (congrArg (· *ᵥ x') hVA) ⟨i, hi⟩
        simpa [submatrix_mul_mulVec] using h
      rw [hξ i hi, hVAi, add_zero]
    · have hle : (A' *ᵥ x') ⟨i, hi⟩ ≤ b' ⟨i, hi⟩ := hx' ⟨i, hi⟩
      rw [submatrix_mul_mulVec] at hle
      have hsub : b' ⟨i, hi⟩ = b i - (A *ᵥ ξ) i := rfl
      linarith
  · have hdiff : V *ᵥ (x₁ - x₂) = 0 := by
      rw [mulVec_sub, sub_eq_zero]
      exact add_left_cancel h12
    have hker : x₁ - x₂ ∈ LinearMap.ker V.mulVecLin := hdiff
    rw [hVker, Submodule.mem_bot, sub_eq_zero] at hker
    exact hker
  · have hker_eq := range_mulVecLin_eq_ker_of_submatrix A b hne V hd hVker hVA
    have hx_ker : x - ξ ∈ LinearMap.ker A_S.mulVecLin := by
      ext ⟨i, hi⟩
      rw [mulVecLin_apply, submatrix_val_mulVec, mulVec_sub, Pi.sub_apply, hi x hx, hξ i hi,
        sub_self, Pi.zero_apply]
    rw [← hker_eq] at hx_ker
    obtain ⟨x', hx'⟩ := hx_ker
    have hVx : V *ᵥ x' = x - ξ := hx'
    have hmap : ξ + V *ᵥ x' = x := by
      rw [hVx]
      abel
    refine ⟨x', fun ⟨i, hi⟩ ↦ ?_, hmap⟩
    have hxi : (A *ᵥ x) i ≤ b i := hx i
    rw [submatrix_mul_mulVec, hVx, mulVec_sub, Pi.sub_apply]
    exact sub_le_sub_right hxi ((A_compl *ᵥ ξ) ⟨i, hi⟩)

/-- Subspace coordinate reduction preserves binding constraints on the complement of
`polyhedronMaxAffineSet A b`. -/
lemma mem_polyhedronBindingSet_subspace_iff {m p d : Type*} [Fintype p] [Fintype d]
    (A : Matrix m p ℝ) (b : m → ℝ) (ξ : p → ℝ) (V : Matrix p d ℝ)
    (x' : d → ℝ) (i : {i // i ∉ polyhedronMaxAffineSet A b}) :
    i ∈ polyhedronBindingSet
      (A.submatrix (Subtype.val : {i // i ∉ polyhedronMaxAffineSet A b} → m) id * V)
      ((fun j : {j // j ∉ polyhedronMaxAffineSet A b} ↦ b j.val) -
        A.submatrix (Subtype.val : {j // j ∉ polyhedronMaxAffineSet A b} → m) id *ᵥ ξ) x' ↔
      i.val ∈ polyhedronBindingSet A b (ξ + V *ᵥ x') := by
  rw [mem_polyhedronBindingSet_iff, mem_polyhedronBindingSet_iff, Pi.sub_apply,
    submatrix_mul_mulVec, submatrix_val_mulVec, mulVec_add, Pi.add_apply]
  constructor <;> intro h <;> linarith

/-- The reduced half-space polyhedron `A'.halfspacePolyhedron b'` has nonempty topological
interior. -/
theorem interior_reducedPolyhedron_nonempty {m p d : Type*} [Finite m] [Fintype p] [Fintype d]
    (A : Matrix m p ℝ) (b : m → ℝ) (hne : (A.halfspacePolyhedron b).Nonempty)
    (ξ : p → ℝ) (hξ : ∀ i ∈ polyhedronMaxAffineSet A b, (A *ᵥ ξ) i = b i)
    (V : Matrix p d ℝ) (hd : Fintype.card d = polyhedronDim A b)
    (hVker : LinearMap.ker V.mulVecLin = ⊥)
    (hVA : (A.submatrix (Subtype.val : polyhedronMaxAffineSet A b → m) id) * V = 0) :
    (interior
      ((A.submatrix (Subtype.val : {i // i ∉ polyhedronMaxAffineSet A b} → m) id *
          V).halfspacePolyhedron
        ((fun i : {i // i ∉ polyhedronMaxAffineSet A b} ↦ b i.val) -
          A.submatrix (Subtype.val : {i // i ∉ polyhedronMaxAffineSet A b} → m) id *ᵥ
            ξ))).Nonempty := by
  obtain ⟨xbar, hxbar, hxbar_lt⟩ := exists_strictSlack_of_halfspacePolyhedron_nonempty A b hne
  have hbij := halfspacePolyhedron_subspace_bijOn A b hne ξ hξ V hd hVker hVA
  obtain ⟨xbar', hxbar', hmap⟩ := hbij.surjOn hxbar
  let A' := A.submatrix (Subtype.val : {i // i ∉ polyhedronMaxAffineSet A b} → m) id * V
  let b' := (fun i : {i // i ∉ polyhedronMaxAffineSet A b} ↦ b i.val) -
    A.submatrix (Subtype.val : {i // i ∉ polyhedronMaxAffineSet A b} → m) id *ᵥ ξ
  refine ⟨xbar', ?_⟩
  rw [interior_halfspacePolyhedron_eq A' b']
  refine ⟨hxbar', fun i _ ↦ ?_⟩
  have hlt : (A *ᵥ xbar) i.val < b i.val := hxbar_lt i.val i.property
  rw [← hmap, mulVec_add, Pi.add_apply] at hlt
  rw [submatrix_mul_mulVec]
  have hsub : b' i = b i.val - (A *ᵥ ξ) i.val := rfl
  linarith

/-- The reduced half-space polyhedron `A'.halfspacePolyhedron b'` is nonempty. -/
theorem reducedPolyhedron_nonempty {m p d : Type*} [Finite m] [Fintype p] [Fintype d]
    (A : Matrix m p ℝ) (b : m → ℝ) (hne : (A.halfspacePolyhedron b).Nonempty)
    (ξ : p → ℝ) (hξ : ∀ i ∈ polyhedronMaxAffineSet A b, (A *ᵥ ξ) i = b i)
    (V : Matrix p d ℝ) (hd : Fintype.card d = polyhedronDim A b)
    (hVker : LinearMap.ker V.mulVecLin = ⊥)
    (hVA : (A.submatrix (Subtype.val : polyhedronMaxAffineSet A b → m) id) * V = 0) :
    ((A.submatrix (Subtype.val : {i // i ∉ polyhedronMaxAffineSet A b} → m) id *
        V).halfspacePolyhedron
      ((fun i : {i // i ∉ polyhedronMaxAffineSet A b} ↦ b i.val) -
        A.submatrix (Subtype.val : {i // i ∉ polyhedronMaxAffineSet A b} → m) id *ᵥ
          ξ)).Nonempty :=
  (interior_reducedPolyhedron_nonempty A b hne ξ hξ V hd hVker hVA).mono interior_subset

/-- The reduced matrix `A' = A_{-S} * V` has rank equal to `A.rank - A_S.rank`. -/
theorem rank_reducedSubmatrix_eq {m p d : Type*} [Finite m] [Fintype p] [Fintype d]
    (A : Matrix m p ℝ) (b : m → ℝ) (hne : (A.halfspacePolyhedron b).Nonempty)
    (V : Matrix p d ℝ) (hd : Fintype.card d = polyhedronDim A b)
    (hVker : LinearMap.ker V.mulVecLin = ⊥)
    (hVA : (A.submatrix (Subtype.val : polyhedronMaxAffineSet A b → m) id) * V = 0) :
    (A.submatrix (Subtype.val : {i // i ∉ polyhedronMaxAffineSet A b} → m) id * V).rank =
      A.rank - (A.submatrix (Subtype.val : polyhedronMaxAffineSet A b → m) id).rank := by
  let S := polyhedronMaxAffineSet A b
  let A_S := A.submatrix (Subtype.val : S → m) id
  let A_compl := A.submatrix (Subtype.val : {i // i ∉ S} → m) id
  let A' := A_compl * V
  have hker_eq : LinearMap.ker A'.mulVecLin = (LinearMap.ker A.mulVecLin).comap V.mulVecLin := by
    ext x'
    rw [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.mem_ker, mulVecLin_apply,
      mulVecLin_apply, mulVecLin_apply, funext_iff, funext_iff]
    refine ⟨fun h i ↦ ?_, fun h ⟨i, hi⟩ ↦ ?_⟩
    · by_cases hi : i ∈ S
      · have hVAi := congrFun (congrArg (· *ᵥ x') hVA) ⟨i, hi⟩
        simpa [submatrix_mul_mulVec] using hVAi
      · have hhi := h ⟨i, hi⟩
        simpa [A', A_compl, submatrix_mul_mulVec] using hhi
    · have hhi := h i
      simpa [A', A_compl, submatrix_mul_mulVec] using hhi
  have hker_le : LinearMap.ker A.mulVecLin ≤ LinearMap.range V.mulVecLin := by
    rw [range_mulVecLin_eq_ker_of_submatrix A b hne V hd hVker hVA]
    intro v hv
    ext ⟨i, _⟩
    exact congrFun (LinearMap.mem_ker.mp hv) i
  have hker_finrank : Module.finrank ℝ (LinearMap.ker A'.mulVecLin) =
      Module.finrank ℝ (LinearMap.ker A.mulVecLin) := by
    rw [hker_eq]
    let g : (LinearMap.ker A.mulVecLin).comap V.mulVecLin →ₗ[ℝ] LinearMap.ker A.mulVecLin :=
      { toFun := fun x ↦ ⟨V.mulVecLin x.val, x.property⟩
        map_add' := fun x y ↦ Subtype.ext (V.mulVecLin.map_add x.val y.val)
        map_smul' := fun c x ↦ Subtype.ext (V.mulVecLin.map_smul c x.val) }
    have hg_inj : Function.Injective g := by
      intro x y hxy
      ext1
      exact LinearMap.ker_eq_bot.mp hVker (congrArg Subtype.val hxy)
    have hg_surj : Function.Surjective g := by
      rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := hker_le hy
      exact ⟨⟨x, hy⟩, rfl⟩
    exact (LinearEquiv.ofBijective g ⟨hg_inj, hg_surj⟩).finrank_eq
  have hrnA' := LinearMap.finrank_range_add_finrank_ker A'.mulVecLin
  have hrnA := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hrnAS := LinearMap.finrank_range_add_finrank_ker A_S.mulVecLin
  rw [A'.finrank_range_mulVecLin, Module.finrank_pi ℝ, hd, polyhedronDim, hker_finrank] at hrnA'
  rw [A.finrank_range_mulVecLin, Module.finrank_pi ℝ] at hrnA
  rw [A_S.finrank_range_mulVecLin, Module.finrank_pi ℝ] at hrnAS
  dsimp only [A', A_compl, A_S] at hrnA' hrnAS
  omega

end SubspaceReduction

/-! ### Polyhedrality of linear images -/

section PolyhedralHull

/-- Every finite matrix half-space polyhedron `A.halfspacePolyhedron b` is a `TauCeti` convex
polyhedron. -/
theorem isConvexPolyhedron_halfspacePolyhedron {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) :
    TauCeti.IsConvexPolyhedron (A.halfspacePolyhedron b) := by
  let ℓ (i : m) : (n → ℝ) →L[ℝ] ℝ := ∑ j : n, A i j • ContinuousLinearMap.proj j
  let g (i : m) : (n → ℝ) →ᴬ[ℝ] ℝ :=
    (ℓ i).toContinuousAffineMap - ContinuousAffineMap.const ℝ (n → ℝ) (b i)
  convert TauCeti.isConvexPolyhedron_setOf_forall g using 1
  ext x
  simp [g, ℓ, Pi.le_def, mulVec, dotProduct]

/-- For any matrices `Q : Matrix n p ℝ`, `A : Matrix m p ℝ`, and vector `b : m → ℝ`, the
polyhedral hull `polyhedronHull Q A b` is equal to a finite matrix half-space polyhedron
`C.halfspacePolyhedron d`. -/
theorem exists_halfspacePolyhedron_eq_polyhedronHull {m n p : Type*}
    [Finite m] [Fintype n] [Fintype p]
    (Q : Matrix n p ℝ) (A : Matrix m p ℝ) (b : m → ℝ) :
    ∃ (k : ℕ) (C : Matrix (Fin k) n ℝ) (d : Fin k → ℝ),
      polyhedronHull Q A b = C.halfspacePolyhedron d := by
  classical
  let _ := Fintype.ofFinite m
  by_cases hne : (A.halfspacePolyhedron b).Nonempty
  · let ι := m ⊕ n ⊕ n
    let V := ι → ℝ
    let D : Matrix ι p ℝ := _root_.Matrix.of fun i ↦ Sum.elim A (Sum.elim Q (-Q)) i
    let rhs : (n → ℝ) → V := fun x ↦ Sum.elim b (Sum.elim x (-x))
    have hfeas_iff (x : n → ℝ) (w : p → ℝ) :
        D *ᵥ w ≤ rhs x ↔ w ∈ A.halfspacePolyhedron b ∧ Q *ᵥ w = x := by
      rw [Pi.le_def, Sum.forall, Sum.forall]
      have hA_row (i : m) : (D *ᵥ w) (Sum.inl i) = (A *ᵥ w) i := rfl
      have hQ_row (j : n) : (D *ᵥ w) (Sum.inr (Sum.inl j)) = (Q *ᵥ w) j := rfl
      have hnegQ_row (j : n) : (D *ᵥ w) (Sum.inr (Sum.inr j)) = -(Q *ᵥ w) j := by
        change (-Q j) ⬝ᵥ w = -(Q j ⬝ᵥ w)
        exact neg_dotProduct (Q j) w
      simp only [hA_row, hQ_row, hnegQ_row, rhs, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
        neg_le_neg_iff]
      constructor
      · rintro ⟨hA, hQle, hQge⟩
        refine ⟨hA, funext fun j ↦ le_antisymm (hQle j) (hQge j)⟩
      · rintro ⟨hA, rfl⟩
        exact ⟨hA, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    let φ : ι ⊕ p ⊕ p → (V →ₗ[ℝ] ℝ) :=
      Sum.elim LinearMap.proj
        (Sum.elim (fun j ↦ LinearMap.proj j ∘ₗ Dᵀ.mulVecLin)
          (fun j ↦ -(LinearMap.proj j ∘ₗ Dᵀ.mulVecLin)))
    let s : Finset (Module.Dual ℝ V) := Finset.univ.image φ
    let K : PointedCone ℝ V :=
      PointedCone.dual (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] Module.Dual ℝ V)
        (s : Set (Module.Dual ℝ V))
    have hK_mem (z : V) : z ∈ K ↔ 0 ≤ z ∧ Dᵀ *ᵥ z = 0 := by
      have h1 : ∀ x : ι ⊕ p ⊕ p, φ x ∈ (s : Set (Module.Dual ℝ V)) := fun x ↦
        Finset.mem_coe.mpr (Finset.mem_image_of_mem φ (Finset.mem_univ x))
      constructor
      · intro hz
        refine ⟨fun i ↦ hz (h1 (Sum.inl i)), ?_⟩
        rw [funext_iff]
        simp only [Pi.zero_apply]
        intro j
        refine le_antisymm ?_ ?_
        · have hneg : 0 ≤ φ (Sum.inr (Sum.inr j)) z := hz (h1 (Sum.inr (Sum.inr j)))
          change 0 ≤ -(Dᵀ *ᵥ z) j at hneg
          linarith
        · have hpos : 0 ≤ φ (Sum.inr (Sum.inl j)) z := hz (h1 (Sum.inr (Sum.inl j)))
          change 0 ≤ (Dᵀ *ᵥ z) j at hpos
          exact hpos
      · rintro ⟨hz, hDz⟩ f hf
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hf)
        rcases x with i | j | j
        · exact hz i
        · change 0 ≤ (Dᵀ *ᵥ z) j
          rw [hDz]
          rfl
        · change 0 ≤ -(Dᵀ *ᵥ z) j
          rw [hDz]
          simp
    have hK_fg : K.FG :=
      (PointedCone.fg_iff_dualFG (C := K)).mpr (PointedCone.DualFG.dual_of_finset LinearMap.id s)
    obtain ⟨g, hg⟩ := hK_fg
    let k := g.card
    let e : Fin k ≃ g := g.equivFin.symm
    let C : Matrix (Fin k) n ℝ :=
      _root_.Matrix.of fun r j ↦
        (e r : V) (Sum.inr (Sum.inr j)) - (e r : V) (Sum.inr (Sum.inl j))
    let d : Fin k → ℝ := fun r ↦ ∑ i : m, (e r : V) (Sum.inl i) * b i
    have hdot_eq (z : V) (x : n → ℝ) :
        z ⬝ᵥ rhs x = (∑ i : m, z (Sum.inl i) * b i) +
          ∑ j : n, (z (Sum.inr (Sum.inl j)) - z (Sum.inr (Sum.inr j))) * x j := by
      rw [dotProduct]
      dsimp only [rhs]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
      have hsub : (∑ j : n, (z (Sum.inr (Sum.inl j)) - z (Sum.inr (Sum.inr j))) * x j) =
          (∑ j : n, z (Sum.inr (Sum.inl j)) * x j) -
            ∑ j : n, z (Sum.inr (Sum.inr j)) * x j := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ sub_mul _ _ _
      linarith
    refine ⟨k, C, d, ?_⟩
    ext x
    rw [mem_polyhedronHull_iff_of_nonempty hne]
    have hex_iff : (∃ w ∈ A.halfspacePolyhedron b, Q *ᵥ w = x) ↔
        ∀ z ∈ K, 0 ≤ z ⬝ᵥ rhs x := by
      have hex_D : (∃ w ∈ A.halfspacePolyhedron b, Q *ᵥ w = x) ↔ ∃ w : p → ℝ, D *ᵥ w ≤ rhs x :=
        exists_congr fun w ↦ (hfeas_iff x w).symm
      rw [hex_D, D.exists_mulVec_le_iff_not_exists_dual (rhs x)]
      push Not
      refine forall_congr' fun z ↦ ?_
      rw [hK_mem z, and_imp]
    rw [hex_iff, mem_halfspacePolyhedron_iff, Pi.le_def]
    constructor
    · intro hz r
      have hrK : (e r : V) ∈ K := by
        rw [← hg]
        exact PointedCone.subset_hull (e r).property
      have hnonneg : 0 ≤ (e r : V) ⬝ᵥ rhs x := hz (e r : V) hrK
      rw [hdot_eq] at hnonneg
      simp only [C, d, mulVec, dotProduct, of_apply]
      have hneg : (∑ j : n, ((e r : V) (Sum.inr (Sum.inr j)) -
          (e r : V) (Sum.inr (Sum.inl j))) * x j) =
          -(∑ j : n, ((e r : V) (Sum.inr (Sum.inl j)) -
            (e r : V) (Sum.inr (Sum.inr j))) * x j) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    · intro hC z hz
      rw [← hg] at hz
      let v : g → V := Subtype.val
      have hv_range : Set.range v = (g : Set V) := Subtype.range_val
      rw [← hv_range] at hz
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (Nonneg ℝ)).mp hz
      have hz_sum : (∑ u : g, (c u : ℝ) • (u : V)) = z := by
        simpa only [Fintype.linearCombination_apply, Nonneg.coe_smul] using hc
      rw [← hz_sum, sum_dotProduct]
      refine Finset.sum_nonneg fun u _ ↦ ?_
      rw [smul_dotProduct, smul_eq_mul]
      refine mul_nonneg (c u).val_nonneg ?_
      have hCr := hC (e.symm u)
      have heu : (e (e.symm u) : V) = u := by simp
      rw [hdot_eq]
      simp only [C, d, mulVec, dotProduct, of_apply, heu] at hCr
      have hneg : (∑ j : n, ((u : V) (Sum.inr (Sum.inr j)) -
          (u : V) (Sum.inr (Sum.inl j))) * x j) =
          -(∑ j : n, ((u : V) (Sum.inr (Sum.inl j)) -
            (u : V) (Sum.inr (Sum.inr j))) * x j) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
  · refine ⟨0, _root_.Matrix.of Fin.elim0, Fin.elim0, ?_⟩
    rw [polyhedronHull_of_empty Q (Set.not_nonempty_iff_eq_empty.mp hne)]
    ext x
    simp

/-- Every polyhedral hull `polyhedronHull Q A b` is a `TauCeti` convex polyhedron. -/
theorem isConvexPolyhedron_polyhedronHull {m n p : Type*} [Finite m] [Finite n] [Fintype p]
    (Q : Matrix n p ℝ) (A : Matrix m p ℝ) (b : m → ℝ) :
    TauCeti.IsConvexPolyhedron (polyhedronHull Q A b) := by
  classical
  let _ := Fintype.ofFinite n
  obtain ⟨k, C, d, h⟩ := exists_halfspacePolyhedron_eq_polyhedronHull Q A b
  rw [h]
  exact isConvexPolyhedron_halfspacePolyhedron C d

/-- Every polyhedral hull `polyhedronHull Q A b` is closed in `n → ℝ`. -/
theorem isClosed_polyhedronHull {m n p : Type*} [Finite m] [Finite n] [Fintype p]
    (Q : Matrix n p ℝ) (A : Matrix m p ℝ) (b : m → ℝ) :
    IsClosed (polyhedronHull Q A b) :=
  (isConvexPolyhedron_polyhedronHull Q A b).isClosed

end PolyhedralHull

end PaperLib.Matrix

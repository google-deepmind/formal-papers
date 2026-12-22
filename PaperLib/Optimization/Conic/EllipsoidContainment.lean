module

public import PaperLib.Optimization.Conic.SProcedure

import PaperLib.LinearAlgebra.Matrix.AlbertSchur

/-!
# Ellipsoid-in-Halfspace Containment and Block Schur LMI Representations

For real finite-dimensional matrices `Matrix n n ℝ` and `EuclideanSpace ℝ n`, this module develops
exact quadratic and linear matrix inequality (LMI) characterizations for the containment of
quadratic and factorized ellipsoids inside closed and open halfspaces and polyhedral intersections
of halfspaces:

1. **Ellipsoid-in-halfspace containment (`Matrix.ellipsoid_subset_halfspace_iff` and extensions)**:
   for a positive definite matrix `P : Matrix n n ℝ`, scalar `α > 0`, and vector `w : n → ℝ`,
   the centered ellipsoid `{x | x ⬝ᵥ P *ᵥ x ≤ α}` is contained in `{x | w ⬝ᵥ x ≤ 1}` if and only
   if `w ⬝ᵥ (α • P⁻¹) *ᵥ w ≤ 1` (and strictly `< 1` for the open halfspace `{x | w ⬝ᵥ x < 1}`).
   Translation and scaling extend this to arbitrary centered ellipsoids
   `{x | (x - c) ⬝ᵥ P *ᵥ (x - c) ≤ α}` inside `{x | w ⬝ᵥ x ≤ b}`, to arbitrary indexed families
   of halfspaces (`Matrix.ellipsoid_subset_halfspaces_iff`), and to `Matrix.quadraticEllipsoid` and
   `Matrix.factorizedEllipsoid` on `EuclideanSpace ℝ n`.
2. **Block Schur complement and LMI characterizations**:
   exact equivalences connecting `w ⬝ᵥ S *ᵥ w ≤ 1` and `w ⬝ᵥ S *ᵥ w < 1` to positive
   (semi)definiteness of the `(Unit ⊕ n)` Schur block matrix
   `fromBlocks (1 : Matrix Unit Unit ℝ) (replicateRow Unit (S *ᵥ w))`
   `(replicateCol Unit (S *ᵥ w)) S`, to the `(n ⊕ Unit)` negative-semidefinite ellipsoid LMI
   `Matrix.ellipsoidLMI S (WithLp.toLp 2 (S *ᵥ w)) ≤ 0`, and to the rank-one Loewner inequality
   `vecMulVec (S *ᵥ w) (S *ᵥ w) ≤ S`.
3. **Non-vacuity and sharpness witnesses on `Fin 2`**:
   nontrivial non-identity witnesses exhibiting strict interior halfspace containment, boundary
   containment where the positive-semidefinite LMI holds while strict positive definiteness fails,
   and an explicit vector violating containment when `1 < w ⬝ᵥ (α • P⁻¹) *ᵥ w`.

## Main declarations

- `Matrix.ellipsoid_subset_halfspace_iff`, `Matrix.ellipsoid_subset_open_halfspace_iff`,
  `Matrix.ellipsoid_subset_halfspaces_iff`: zero-centered coordinate ellipsoid containment in closed
  halfspaces, open halfspaces, and arbitrary halfspace families.
- `Matrix.centeredEllipsoid_subset_halfspace_iff`,
  `Matrix.centeredEllipsoid_subset_halfspaces_iff`: general centered coordinate ellipsoid
  containment in affine halfspaces `{x | w ⬝ᵥ x ≤ b}`.
- `Matrix.quadraticEllipsoid_subset_halfspace_iff`,
  `Matrix.quadraticEllipsoid_centered_subset_halfspace_iff`,
  `Matrix.quadraticEllipsoid_subset_halfspaces_iff`,
  `Matrix.factorizedEllipsoid_subset_halfspace_iff`: Euclidean halfspace containment for
  `Matrix.quadraticEllipsoid` and `Matrix.factorizedEllipsoid`.
- `Matrix.fromBlocks_one_replicateRow_posSemidef_iff`,
  `Matrix.fromBlocks_one_replicateRow_mulVec_posSemidef_iff`,
  `Matrix.fromBlocks_replicateCol_one_posDef_iff`, `Matrix.fromBlocks_one_replicateRow_posDef_iff`,
  `Matrix.fromBlocks_one_replicateRow_mulVec_posDef_iff`, `Matrix.vecMulVec_le_iff_of_posDef`,
  `Matrix.sub_vecMulVec_posDef_iff`, `Matrix.ellipsoid_subset_halfspace_iff_lmi`,
  `Matrix.quadraticEllipsoid_subset_halfspace_iff_schur`,
  `Matrix.quadraticEllipsoid_subset_halfspace_iff_ellipsoidLMI`,
  `Matrix.ellipsoid_mem_halfspace_of_schur_posSemidef`,
  `Matrix.ellipsoid_mem_open_halfspace_of_schur_posDef`,
  `Matrix.ellipsoid_mem_halfspace_of_schur_posDef`,
  `Matrix.quadraticEllipsoid_subset_halfspace_of_schur_posDef`: Schur-complement and LMI bridges.
- `Matrix.exists_ellipsoid_subset_halfspace_fin_two`,
  `Matrix.exists_ellipsoid_subset_halfspace_boundary_fin_two`,
  `Matrix.exists_not_ellipsoid_subset_halfspace_fin_two`: nontrivial `Fin 2` non-vacuity and
  sharpness witnesses.

## References

* Hoang Hai Nguyen, Maurice Friedel, Rolf Findeisen, *LMI-based Data-Driven Robust Model
  Predictive Control*, arXiv:2303.04777 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Set
open scoped Matrix MatrixOrder InnerProductSpace

namespace Matrix

/-! ### Ellipsoid-in-Halfspace Containment -/

section HalfspaceContainment

variable {n ι : Type*}

private lemma mulVec_inv_mulVec_cancel [Fintype n] [DecidableEq n] {P : Matrix n n ℝ}
    (hP : P.PosDef) (w : n → ℝ) : P *ᵥ (P⁻¹ *ᵥ w) = w := by
  let _ : Invertible P := hP.isUnit.invertible
  rw [mulVec_mulVec, Matrix.mul_inv_of_invertible, one_mulVec]

private lemma inv_mulVec_dotProduct_mulVec_inv [Fintype n] [DecidableEq n] {P : Matrix n n ℝ}
    (hP : P.PosDef) (w : n → ℝ) :
    (P⁻¹ *ᵥ w) ⬝ᵥ P *ᵥ (P⁻¹ *ᵥ w) = w ⬝ᵥ P⁻¹ *ᵥ w := by
  rw [mulVec_inv_mulVec_cancel hP, dotProduct_comm]

private lemma mulVec_dotProduct_inv_mulVec [Fintype n] [DecidableEq n] {S : Matrix n n ℝ}
    (hS : S.PosDef) (w : n → ℝ) :
    (S *ᵥ w) ⬝ᵥ S⁻¹ *ᵥ (S *ᵥ w) = w ⬝ᵥ S *ᵥ w := by
  let _ : Invertible S := hS.isUnit.invertible
  rw [mulVec_mulVec, Matrix.inv_mul_of_invertible, one_mulVec, dotProduct_comm]

private lemma dotProduct_sq_le_ellipsoid [Fintype n] [DecidableEq n] {P : Matrix n n ℝ}
    (hP : P.PosDef) {α : ℝ} {w x : n → ℝ} (hx : x ⬝ᵥ P *ᵥ x ≤ α) :
    (w ⬝ᵥ x) ^ 2 ≤ w ⬝ᵥ (α • P⁻¹) *ᵥ w := by
  have hcs := hP.star_dotProduct_mulVec_mul_le x (P⁻¹ *ᵥ w)
  simp only [star_trivial, mulVec_inv_mulVec_cancel hP] at hcs
  have hxw : (x ⬝ᵥ w) * (x ⬝ᵥ w) = (w ⬝ᵥ x) ^ 2 := by
    rw [dotProduct_comm x w, sq]
  have hq_nonneg : 0 ≤ w ⬝ᵥ P⁻¹ *ᵥ w := by
    simpa only [star_trivial] using hP.inv.posSemidef.dotProduct_mulVec_nonneg w
  have hbound :
      (x ⬝ᵥ P *ᵥ x) * ((P⁻¹ *ᵥ w) ⬝ᵥ w) ≤ α * (w ⬝ᵥ P⁻¹ *ᵥ w) := by
    rw [dotProduct_comm (P⁻¹ *ᵥ w) w]
    exact mul_le_mul_of_nonneg_right hx hq_nonneg
  calc (w ⬝ᵥ x) ^ 2
      = (x ⬝ᵥ w) * (x ⬝ᵥ w) := hxw.symm
    _ ≤ (x ⬝ᵥ P *ᵥ x) * ((P⁻¹ *ᵥ w) ⬝ᵥ w) := hcs
    _ ≤ α * (w ⬝ᵥ P⁻¹ *ᵥ w) := hbound
    _ = w ⬝ᵥ (α • P⁻¹) *ᵥ w := by
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul]

private lemma exists_ellipsoid_boundary_dotProduct [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} (hP : P.PosDef) {α : ℝ} (hα : 0 < α) {w : n → ℝ} (hw : w ≠ 0) :
    ∃ x : n → ℝ, x ⬝ᵥ P *ᵥ x = α ∧ w ⬝ᵥ x = Real.sqrt (w ⬝ᵥ (α • P⁻¹) *ᵥ w) := by
  set q : ℝ := w ⬝ᵥ P⁻¹ *ᵥ w
  have hq : 0 < q := by
    simpa only [star_trivial] using hP.inv.dotProduct_mulVec_pos hw
  set t : ℝ := Real.sqrt (α / q)
  have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg _
  have ht_sq : t ^ 2 = α / q := Real.sq_sqrt (div_pos hα hq).le
  refine ⟨t • (P⁻¹ *ᵥ w), ?_, ?_⟩
  · calc (t • (P⁻¹ *ᵥ w)) ⬝ᵥ P *ᵥ (t • (P⁻¹ *ᵥ w))
        = t ^ 2 * ((P⁻¹ *ᵥ w) ⬝ᵥ P *ᵥ (P⁻¹ *ᵥ w)) := by
          rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
            ← mul_assoc, ← sq]
      _ = (α / q) * q := by rw [ht_sq, inv_mulVec_dotProduct_mulVec_inv hP]
      _ = α := div_mul_cancel₀ α hq.ne'
  · have hscale : w ⬝ᵥ (t • (P⁻¹ *ᵥ w)) = t * q := by
      rw [dotProduct_smul, smul_eq_mul]
    have hrad : Real.sqrt (w ⬝ᵥ (α • P⁻¹) *ᵥ w) = Real.sqrt (α * q) := by
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hscale, hrad]
    have hmul_sq : (t * q) ^ 2 = α * q := by
      calc (t * q) ^ 2 = t ^ 2 * q ^ 2 := by ring
        _ = (α / q) * q ^ 2 := by rw [ht_sq]
        _ = α * q := by field_simp [hq.ne']
    rw [← hmul_sq, Real.sqrt_sq (mul_nonneg ht_nonneg hq.le)]

/-- **Ellipsoid-in-halfspace characterization**: for a positive definite matrix `P : Matrix n n ℝ`,
`α > 0`, and `w : n → ℝ`, the coordinate ellipsoid `{x | x ⬝ᵥ P *ᵥ x ≤ α}` is contained in the
halfspace `{x | w ⬝ᵥ x ≤ 1}` if and only if `w ⬝ᵥ (α • P⁻¹) *ᵥ w ≤ 1`. -/
theorem ellipsoid_subset_halfspace_iff [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} (hP : P.PosDef) {α : ℝ} (hα : 0 < α) (w : n → ℝ) :
    ({x : n → ℝ | x ⬝ᵥ P *ᵥ x ≤ α} ⊆ {x : n → ℝ | w ⬝ᵥ x ≤ 1}) ↔
      w ⬝ᵥ (α • P⁻¹) *ᵥ w ≤ 1 := by
  constructor
  · intro hsub
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    · obtain ⟨x, hxP, hwx⟩ := exists_ellipsoid_boundary_dotProduct hP hα hw
      have hx_le : w ⬝ᵥ x ≤ 1 := hsub hxP.le
      rw [hwx] at hx_le
      have hsq : (Real.sqrt (w ⬝ᵥ (α • P⁻¹) *ᵥ w)) ^ 2 ≤ 1 ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hx_le 2
      have hnonneg : 0 ≤ w ⬝ᵥ (α • P⁻¹) *ᵥ w := by
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
        exact mul_nonneg hα.le
          (by simpa only [star_trivial] using hP.inv.posSemidef.dotProduct_mulVec_nonneg w)
      rwa [Real.sq_sqrt hnonneg, one_pow] at hsq
  · intro hw x hx
    have hsq := (dotProduct_sq_le_ellipsoid hP hx).trans hw
    rw [sq] at hsq
    rw [mem_ofPred_eq]
    nlinarith

/-- **Ellipsoid-in-open-halfspace characterization**: for `P.PosDef`, `α > 0`, and `w : n → ℝ`,
`{x | x ⬝ᵥ P *ᵥ x ≤ α} ⊆ {x | w ⬝ᵥ x < 1}` if and only if `w ⬝ᵥ (α • P⁻¹) *ᵥ w < 1`. -/
theorem ellipsoid_subset_open_halfspace_iff [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} (hP : P.PosDef) {α : ℝ} (hα : 0 < α) (w : n → ℝ) :
    ({x : n → ℝ | x ⬝ᵥ P *ᵥ x ≤ α} ⊆ {x : n → ℝ | w ⬝ᵥ x < 1}) ↔
      w ⬝ᵥ (α • P⁻¹) *ᵥ w < 1 := by
  constructor
  · intro hsub
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    · obtain ⟨x, hxP, hwx⟩ := exists_ellipsoid_boundary_dotProduct hP hα hw
      have hx_lt : w ⬝ᵥ x < 1 := hsub hxP.le
      rw [hwx] at hx_lt
      have hsq : (Real.sqrt (w ⬝ᵥ (α • P⁻¹) *ᵥ w)) ^ 2 < 1 ^ 2 :=
        pow_lt_pow_left₀ hx_lt (Real.sqrt_nonneg _) (by norm_num)
      have hnonneg : 0 ≤ w ⬝ᵥ (α • P⁻¹) *ᵥ w := by
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
        exact mul_nonneg hα.le
          (by simpa only [star_trivial] using hP.inv.posSemidef.dotProduct_mulVec_nonneg w)
      rwa [Real.sq_sqrt hnonneg, one_pow] at hsq
  · intro hw x hx
    have hsq := (dotProduct_sq_le_ellipsoid hP hx).trans_lt hw
    rw [sq] at hsq
    rw [mem_ofPred_eq]
    nlinarith

/-- **Ellipsoid-in-polyhedron containment**: `{x | x ⬝ᵥ P *ᵥ x ≤ α}` is contained in the
intersection of halfspaces `{x | ∀ i : ι, w i ⬝ᵥ x ≤ 1}` if and only if
`∀ i : ι, w i ⬝ᵥ (α • P⁻¹) *ᵥ w i ≤ 1`. -/
theorem ellipsoid_subset_halfspaces_iff [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} (hP : P.PosDef) {α : ℝ} (hα : 0 < α) (w : ι → n → ℝ) :
    ({x : n → ℝ | x ⬝ᵥ P *ᵥ x ≤ α} ⊆ {x : n → ℝ | ∀ i : ι, w i ⬝ᵥ x ≤ 1}) ↔
      ∀ i : ι, w i ⬝ᵥ (α • P⁻¹) *ᵥ w i ≤ 1 := by
  have hswap :
      ({x : n → ℝ | x ⬝ᵥ P *ᵥ x ≤ α} ⊆ {x : n → ℝ | ∀ i : ι, w i ⬝ᵥ x ≤ 1}) ↔
        ∀ i : ι, {x : n → ℝ | x ⬝ᵥ P *ᵥ x ≤ α} ⊆ {x : n → ℝ | w i ⬝ᵥ x ≤ 1} :=
    ⟨fun h i x hx ↦ h hx i, fun h x hx i ↦ h i hx⟩
  rw [hswap]
  exact forall_congr' fun i ↦ ellipsoid_subset_halfspace_iff hP hα (w i)

/-- **Centered ellipsoid-in-halfspace containment**: for `P.PosDef`, `α > 0`, `c w : n → ℝ`, and
`b : ℝ`, `{x | (x - c) ⬝ᵥ P *ᵥ (x - c) ≤ α} ⊆ {x | w ⬝ᵥ x ≤ b}` if and only if
`w ⬝ᵥ c + Real.sqrt (w ⬝ᵥ (α • P⁻¹) *ᵥ w) ≤ b`. -/
theorem centeredEllipsoid_subset_halfspace_iff [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} (hP : P.PosDef) {α : ℝ} (hα : 0 < α)
    (c w : n → ℝ) (b : ℝ) :
    ({x : n → ℝ | (x - c) ⬝ᵥ P *ᵥ (x - c) ≤ α} ⊆ {x : n → ℝ | w ⬝ᵥ x ≤ b}) ↔
      w ⬝ᵥ c + Real.sqrt (w ⬝ᵥ (α • P⁻¹) *ᵥ w) ≤ b := by
  have hshift :
      ({x : n → ℝ | (x - c) ⬝ᵥ P *ᵥ (x - c) ≤ α} ⊆ {x : n → ℝ | w ⬝ᵥ x ≤ b}) ↔
        ({y : n → ℝ | y ⬝ᵥ P *ᵥ y ≤ α} ⊆ {y : n → ℝ | w ⬝ᵥ y ≤ b - w ⬝ᵥ c}) := by
    constructor
    · intro h y hy
      have hx := h (show c + y ∈ {x : n → ℝ | (x - c) ⬝ᵥ P *ᵥ (x - c) ≤ α} from by
        simpa only [mem_ofPred_eq, add_sub_cancel_left] using hy)
      rw [mem_ofPred_eq, dotProduct_add] at hx
      rw [mem_ofPred_eq]
      linarith
    · intro h x hx
      have hy := h (show x - c ∈ {y : n → ℝ | y ⬝ᵥ P *ᵥ y ≤ α} from hx)
      rw [mem_ofPred_eq, dotProduct_sub] at hy
      rw [mem_ofPred_eq]
      linarith
  rw [hshift]
  set r : ℝ := b - w ⬝ᵥ c
  have hnonneg : 0 ≤ w ⬝ᵥ (α • P⁻¹) *ᵥ w := by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg hα.le
      (by simpa only [star_trivial] using hP.inv.posSemidef.dotProduct_mulVec_nonneg w)
  by_cases hr : 0 < r
  · have hscale :
        ({y : n → ℝ | y ⬝ᵥ P *ᵥ y ≤ α} ⊆ {y : n → ℝ | w ⬝ᵥ y ≤ r}) ↔
          ({y : n → ℝ | y ⬝ᵥ P *ᵥ y ≤ α} ⊆ {y : n → ℝ | (r⁻¹ • w) ⬝ᵥ y ≤ 1}) := by
      refine forall_congr' fun y ↦ imp_congr_right fun _ ↦ ?_
      rw [mem_ofPred_eq, mem_ofPred_eq, smul_dotProduct, smul_eq_mul, inv_mul_le_one₀ hr]
    rw [hscale, ellipsoid_subset_halfspace_iff hP hα (r⁻¹ • w)]
    have hquad :
        (r⁻¹ • w) ⬝ᵥ (α • P⁻¹) *ᵥ (r⁻¹ • w) = r⁻¹ ^ 2 * (w ⬝ᵥ (α • P⁻¹) *ᵥ w) := by
      simp only [smul_mulVec, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, sq]
      ring
    rw [hquad]
    constructor
    · intro hle
      have hsq : w ⬝ᵥ (α • P⁻¹) *ᵥ w ≤ r ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg r)
        have hrne : r ≠ 0 := hr.ne'
        have hlhs : r ^ 2 * (r⁻¹ ^ 2 * (w ⬝ᵥ (α • P⁻¹) *ᵥ w)) = w ⬝ᵥ (α • P⁻¹) *ᵥ w := by
          field_simp [hrne]
        simpa only [hlhs, mul_one] using hmul
      have hsqrt : Real.sqrt (w ⬝ᵥ (α • P⁻¹) *ᵥ w) ≤ r := Real.sqrt_le_iff.mpr ⟨hr.le, hsq⟩
      linarith
    · intro hle
      have hsqrt : Real.sqrt (w ⬝ᵥ (α • P⁻¹) *ᵥ w) ≤ r := by linarith
      have hsq : w ⬝ᵥ (α • P⁻¹) *ᵥ w ≤ r ^ 2 := by
        have hp := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
        rwa [Real.sq_sqrt hnonneg] at hp
      have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg r⁻¹)
      have hrne : r ≠ 0 := hr.ne'
      have hrhs : r⁻¹ ^ 2 * r ^ 2 = 1 := by field_simp [hrne]
      rwa [hrhs] at hmul
  · have hr_le : r ≤ 0 := not_lt.mp hr
    constructor
    · intro hsub
      rcases eq_or_ne w 0 with rfl | hw
      · have hy : (0 : n → ℝ) ⬝ᵥ P *ᵥ 0 ≤ α := by
          simp only [mulVec_zero, dotProduct_zero]
          exact hα.le
        have h0 := hsub hy
        simp only [mem_ofPred_eq, zero_dotProduct] at h0
        simpa only [r, zero_dotProduct, sub_zero, zero_mulVec, Real.sqrt_zero, add_zero] using h0
      · obtain ⟨y, hyP, hwy⟩ := exists_ellipsoid_boundary_dotProduct hP hα hw
        have hle := hsub hyP.le
        rw [mem_ofPred_eq, hwy] at hle
        have hpos : 0 < Real.sqrt (w ⬝ᵥ (α • P⁻¹) *ᵥ w) := by
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
          refine Real.sqrt_pos.mpr (mul_pos hα ?_)
          simpa only [star_trivial] using hP.inv.dotProduct_mulVec_pos hw
        linarith
    · intro hle
      have h0 : Real.sqrt (w ⬝ᵥ (α • P⁻¹) *ᵥ w) = 0 := by
        linarith [Real.sqrt_nonneg (w ⬝ᵥ (α • P⁻¹) *ᵥ w)]
      have hq0 : w ⬝ᵥ (α • P⁻¹) *ᵥ w = 0 := (Real.sqrt_eq_zero hnonneg).mp h0
      have hr0 : r = 0 := by linarith
      intro y hy
      have hsq := dotProduct_sq_le_ellipsoid hP (w := w) hy
      rw [hq0] at hsq
      have hy0 : w ⬝ᵥ y = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
      rw [mem_ofPred_eq, hy0, hr0]

/-- **Centered ellipsoid-in-polyhedron containment**: `{x | (x - c) ⬝ᵥ P *ᵥ (x - c) ≤ α}` is
contained in `{x | ∀ i : ι, w i ⬝ᵥ x ≤ b i}` if and only if
`∀ i : ι, w i ⬝ᵥ c + Real.sqrt (w i ⬝ᵥ (α • P⁻¹) *ᵥ w i) ≤ b i`. -/
theorem centeredEllipsoid_subset_halfspaces_iff [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} (hP : P.PosDef) {α : ℝ} (hα : 0 < α)
    (c : n → ℝ) (w : ι → n → ℝ) (b : ι → ℝ) :
    ({x : n → ℝ | (x - c) ⬝ᵥ P *ᵥ (x - c) ≤ α} ⊆ {x : n → ℝ | ∀ i : ι, w i ⬝ᵥ x ≤ b i}) ↔
      ∀ i : ι, w i ⬝ᵥ c + Real.sqrt (w i ⬝ᵥ (α • P⁻¹) *ᵥ w i) ≤ b i := by
  have hswap :
      ({x : n → ℝ | (x - c) ⬝ᵥ P *ᵥ (x - c) ≤ α} ⊆ {x : n → ℝ | ∀ i : ι, w i ⬝ᵥ x ≤ b i}) ↔
        ∀ i : ι, {x : n → ℝ | (x - c) ⬝ᵥ P *ᵥ (x - c) ≤ α} ⊆ {x : n → ℝ | w i ⬝ᵥ x ≤ b i} :=
    ⟨fun h i x hx ↦ h hx i, fun h x hx i ↦ h i hx⟩
  rw [hswap]
  exact forall_congr' fun i ↦ centeredEllipsoid_subset_halfspace_iff hP hα c (w i) (b i)

private lemma inner_toLp_left [Fintype n] (w : n → ℝ) (x : EuclideanSpace ℝ n) :
    ⟪WithLp.toLp 2 w, x⟫_ℝ = w ⬝ᵥ x.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- **Centered Euclidean `Matrix.quadraticEllipsoid` halfspace containment**: for positive
definite `S : Matrix n n ℝ`, `Matrix.quadraticEllipsoid c S` is contained in
`{x | ⟪WithLp.toLp 2 w, x⟫_ℝ ≤ b}` if and only if
`w ⬝ᵥ c.ofLp + Real.sqrt (w ⬝ᵥ S *ᵥ w) ≤ b`. -/
theorem quadraticEllipsoid_centered_subset_halfspace_iff [Fintype n] [DecidableEq n]
    (c : EuclideanSpace ℝ n) {S : Matrix n n ℝ} (hS : S.PosDef) (w : n → ℝ) (b : ℝ) :
    (quadraticEllipsoid c S ⊆ {x : EuclideanSpace ℝ n | ⟪WithLp.toLp 2 w, x⟫_ℝ ≤ b}) ↔
      w ⬝ᵥ c.ofLp + Real.sqrt (w ⬝ᵥ S *ᵥ w) ≤ b := by
  let _ : Invertible S := hS.isUnit.invertible
  have hSinv_inv : (S⁻¹)⁻¹ = S := Matrix.inv_inv_of_invertible S
  have hsub :
      (quadraticEllipsoid c S ⊆ {x : EuclideanSpace ℝ n | ⟪WithLp.toLp 2 w, x⟫_ℝ ≤ b}) ↔
        ({x : n → ℝ | (x - c.ofLp) ⬝ᵥ S⁻¹ *ᵥ (x - c.ofLp) ≤ 1} ⊆
          {x : n → ℝ | w ⬝ᵥ x ≤ b}) := by
    constructor
    · intro h x hx
      have hx_mem : WithLp.toLp 2 x ∈ quadraticEllipsoid c S := by
        rw [mem_quadraticEllipsoid_iff_dotProduct, WithLp.ofLp_sub, WithLp.ofLp_toLp]
        exact hx
      have hx' := h hx_mem
      simpa only [mem_ofPred_eq, inner_toLp_left, WithLp.ofLp_toLp] using hx'
    · intro h x hx
      rw [mem_quadraticEllipsoid_iff_dotProduct, WithLp.ofLp_sub] at hx
      rw [mem_ofPred_eq, inner_toLp_left]
      exact h hx
  rw [hsub, centeredEllipsoid_subset_halfspace_iff hS.inv zero_lt_one c.ofLp w b,
    one_smul, hSinv_inv]

/-- **Euclidean `Matrix.quadraticEllipsoid` halfspace containment**: for positive definite
`S : Matrix n n ℝ`, `Matrix.quadraticEllipsoid 0 S` is contained in
`{x | ⟪WithLp.toLp 2 w, x⟫_ℝ ≤ 1}` if and only if `w ⬝ᵥ S *ᵥ w ≤ 1`. -/
theorem quadraticEllipsoid_subset_halfspace_iff [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosDef) (w : n → ℝ) :
    (quadraticEllipsoid (0 : EuclideanSpace ℝ n) S ⊆
      {x : EuclideanSpace ℝ n | ⟪WithLp.toLp 2 w, x⟫_ℝ ≤ 1}) ↔ w ⬝ᵥ S *ᵥ w ≤ 1 := by
  rw [quadraticEllipsoid_centered_subset_halfspace_iff 0 hS w 1]
  have hnonneg : 0 ≤ w ⬝ᵥ S *ᵥ w := by
    simpa only [star_trivial] using hS.posSemidef.dotProduct_mulVec_nonneg w
  simp only [WithLp.ofLp_zero, dotProduct_zero, zero_add]
  exact ⟨fun h ↦ by
    have hp := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rwa [Real.sq_sqrt hnonneg, one_pow] at hp,
    fun h ↦ Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa only [one_pow] using h⟩⟩

/-- **Euclidean `Matrix.quadraticEllipsoid` polyhedron containment**: for positive definite
`S : Matrix n n ℝ`, `Matrix.quadraticEllipsoid 0 S` is contained in
`{x | ∀ i : ι, ⟪WithLp.toLp 2 (w i), x⟫_ℝ ≤ 1}` if and only if
`∀ i : ι, w i ⬝ᵥ S *ᵥ w i ≤ 1`. -/
theorem quadraticEllipsoid_subset_halfspaces_iff [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosDef) (w : ι → n → ℝ) :
    (quadraticEllipsoid (0 : EuclideanSpace ℝ n) S ⊆
      {x : EuclideanSpace ℝ n | ∀ i : ι, ⟪WithLp.toLp 2 (w i), x⟫_ℝ ≤ 1}) ↔
      ∀ i : ι, w i ⬝ᵥ S *ᵥ w i ≤ 1 := by
  have hswap :
      (quadraticEllipsoid (0 : EuclideanSpace ℝ n) S ⊆
        {x : EuclideanSpace ℝ n | ∀ i : ι, ⟪WithLp.toLp 2 (w i), x⟫_ℝ ≤ 1}) ↔
        ∀ i : ι, quadraticEllipsoid (0 : EuclideanSpace ℝ n) S ⊆
          {x : EuclideanSpace ℝ n | ⟪WithLp.toLp 2 (w i), x⟫_ℝ ≤ 1} :=
    ⟨fun h i x hx ↦ h hx i, fun h x hx i ↦ h i hx⟩
  rw [hswap]
  exact forall_congr' fun i ↦ quadraticEllipsoid_subset_halfspace_iff hS (w i)

/-- **Euclidean `Matrix.factorizedEllipsoid` halfspace containment**: when `S.PosDef` and
`S = E * Eᵀ`, `Matrix.factorizedEllipsoid c E` is contained in `{x | ⟪WithLp.toLp 2 w, x⟫_ℝ ≤ b}`
if and only if `w ⬝ᵥ c.ofLp + Real.sqrt (w ⬝ᵥ S *ᵥ w) ≤ b`. -/
theorem factorizedEllipsoid_subset_halfspace_iff [Fintype n] [DecidableEq n]
    (c : EuclideanSpace ℝ n) {S E : Matrix n n ℝ} (hS : S.PosDef) (hE : S = E * Eᵀ)
    (w : n → ℝ) (b : ℝ) :
    (factorizedEllipsoid c E ⊆ {x : EuclideanSpace ℝ n | ⟪WithLp.toLp 2 w, x⟫_ℝ ≤ b}) ↔
      w ⬝ᵥ c.ofLp + Real.sqrt (w ⬝ᵥ S *ᵥ w) ≤ b := by
  rw [← quadraticEllipsoid_eq_factorizedEllipsoid c hS hE]
  exact quadraticEllipsoid_centered_subset_halfspace_iff c hS w b

end HalfspaceContainment

/-! ### Block Schur Complement and Linear Matrix Inequality Bridges -/

section SchurAndLMI

variable {n : Type*}

private lemma one_sub_replicateRow_mul_inv_mul_replicateCol [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) (v : n → ℝ) :
    (1 : Matrix Unit Unit ℝ) - replicateRow Unit v * S⁻¹ * replicateCol Unit v =
      diagonal (fun _ : Unit ↦ 1 - v ⬝ᵥ S⁻¹ *ᵥ v) := by
  have hprod :
      replicateRow Unit v * S⁻¹ * replicateCol Unit v =
        Matrix.of (fun (_ _ : Unit) ↦ v ⬝ᵥ S⁻¹ *ᵥ v) := by
    rw [Matrix.mul_assoc, ← replicateCol_mulVec, replicateRow_mul_replicateCol]
  rw [hprod]
  ext ⟨⟩ ⟨⟩
  simp

private lemma one_sub_replicateRow_mul_pinv_mul_replicateCol [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosDef) (v : n → ℝ) :
    (1 : Matrix Unit Unit ℝ) - replicateRow Unit v * S.pinv * replicateCol Unit v =
      diagonal (fun _ : Unit ↦ 1 - v ⬝ᵥ S⁻¹ *ᵥ v) := by
  rw [IsUnit.pinv_eq_inv hS.isUnit, one_sub_replicateRow_mul_inv_mul_replicateCol]

/-- **Positive-semidefinite `(1 ⊕ n)` Schur characterization**: for positive definite
`S : Matrix n n ℝ` and `v : n → ℝ`,
`fromBlocks 1 (replicateRow Unit v) (replicateCol Unit v) S` is positive semidefinite if and only
if `v ⬝ᵥ S⁻¹ *ᵥ v ≤ 1`. -/
theorem fromBlocks_one_replicateRow_posSemidef_iff [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosDef) (v : n → ℝ) :
    (fromBlocks (1 : Matrix Unit Unit ℝ) (replicateRow Unit v)
      (replicateCol Unit v) S).PosSemidef ↔ v ⬝ᵥ S⁻¹ *ᵥ v ≤ 1 := by
  have hct : (replicateRow Unit v)ᴴ = replicateCol Unit v := by
    simp only [conjTranspose_replicateRow, star_trivial]
  rw [← hct, PosSemidef.fromBlocks_iff_of_posDef₂₂ _ _ hS, hct,
    one_sub_replicateRow_mul_inv_mul_replicateCol, posSemidef_diagonal_iff, Unique.forall_iff,
    sub_nonneg]

/-- **Positive-semidefinite `(1 ⊕ n)` Schur characterization at `S *ᵥ w`**: for positive definite
`S : Matrix n n ℝ` and `w : n → ℝ`,
`fromBlocks 1 (replicateRow Unit (S *ᵥ w)) (replicateCol Unit (S *ᵥ w)) S` is positive semidefinite
if and only if `w ⬝ᵥ S *ᵥ w ≤ 1`. -/
theorem fromBlocks_one_replicateRow_mulVec_posSemidef_iff [Fintype n]
    {S : Matrix n n ℝ} (hS : S.PosDef) (w : n → ℝ) :
    (fromBlocks (1 : Matrix Unit Unit ℝ) (replicateRow Unit (S *ᵥ w))
      (replicateCol Unit (S *ᵥ w)) S).PosSemidef ↔ w ⬝ᵥ S *ᵥ w ≤ 1 := by
  classical
  rw [fromBlocks_one_replicateRow_posSemidef_iff hS, mulVec_dotProduct_inv_mulVec hS]

/-- **Positive-definite `(n ⊕ 1)` Schur characterization**: for any `S : Matrix n n ℝ` and
`v : n → ℝ`, `fromBlocks S (replicateCol Unit v) (replicateRow Unit v) 1` is positive definite if
and only if `S.PosDef` and `v ⬝ᵥ S⁻¹ *ᵥ v < 1`. -/
theorem fromBlocks_replicateCol_one_posDef_iff [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) (v : n → ℝ) :
    (fromBlocks S (replicateCol Unit v) (replicateRow Unit v)
      (1 : Matrix Unit Unit ℝ)).PosDef ↔ S.PosDef ∧ v ⬝ᵥ S⁻¹ *ᵥ v < 1 := by
  have hct : (replicateCol Unit v)ᴴ = replicateRow Unit v := by
    simp only [conjTranspose_replicateCol, star_trivial]
  rw [← hct, PosDef.fromBlocks_iff_pinv₁₁ S (replicateCol Unit v) (1 : Matrix Unit Unit ℝ)]
  refine and_congr_right fun hS ↦ ?_
  rw [hct, one_sub_replicateRow_mul_pinv_mul_replicateCol hS, posDef_diagonal_iff,
    Unique.forall_iff, sub_pos]

/-- **Positive-definite `(1 ⊕ n)` Schur characterization**: for any `S : Matrix n n ℝ` and
`v : n → ℝ`, `fromBlocks 1 (replicateRow Unit v) (replicateCol Unit v) S` is positive definite if
and only if `S.PosDef` and `v ⬝ᵥ S⁻¹ *ᵥ v < 1`. -/
theorem fromBlocks_one_replicateRow_posDef_iff [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) (v : n → ℝ) :
    (fromBlocks (1 : Matrix Unit Unit ℝ) (replicateRow Unit v)
      (replicateCol Unit v) S).PosDef ↔ S.PosDef ∧ v ⬝ᵥ S⁻¹ *ᵥ v < 1 := by
  have hequiv :
      (fromBlocks (1 : Matrix Unit Unit ℝ) (replicateRow Unit v)
        (replicateCol Unit v) S).PosDef ↔
        ((fromBlocks (1 : Matrix Unit Unit ℝ) (replicateRow Unit v)
          (replicateCol Unit v) S).submatrix (Equiv.sumComm n Unit)
            (Equiv.sumComm n Unit)).PosDef := by
    refine ⟨fun h ↦ h.submatrix (Equiv.sumComm n Unit).injective, fun h ↦ ?_⟩
    simpa only [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] using
      h.submatrix (Equiv.sumComm n Unit).symm.injective
  have hswap :
      (fromBlocks (1 : Matrix Unit Unit ℝ) (replicateRow Unit v)
        (replicateCol Unit v) S).submatrix (Equiv.sumComm n Unit) (Equiv.sumComm n Unit) =
        fromBlocks S (replicateCol Unit v) (replicateRow Unit v) (1 : Matrix Unit Unit ℝ) := by
    ext (i | ⟨⟩) (j | ⟨⟩) <;> rfl
  rw [hequiv, hswap, fromBlocks_replicateCol_one_posDef_iff]

/-- **Positive-definite `(1 ⊕ n)` Schur characterization at `S *ᵥ w`**: for any
`S : Matrix n n ℝ` and `w : n → ℝ`,
`fromBlocks 1 (replicateRow Unit (S *ᵥ w)) (replicateCol Unit (S *ᵥ w)) S` is positive definite if
and only if `S.PosDef` and `w ⬝ᵥ S *ᵥ w < 1`. -/
theorem fromBlocks_one_replicateRow_mulVec_posDef_iff [Fintype n]
    (S : Matrix n n ℝ) (w : n → ℝ) :
    (fromBlocks (1 : Matrix Unit Unit ℝ) (replicateRow Unit (S *ᵥ w))
      (replicateCol Unit (S *ᵥ w)) S).PosDef ↔ S.PosDef ∧ w ⬝ᵥ S *ᵥ w < 1 := by
  classical
  rw [fromBlocks_one_replicateRow_posDef_iff]
  refine and_congr_right fun hS ↦ ?_
  rw [mulVec_dotProduct_inv_mulVec hS]

/-- **Rank-one Loewner characterization**: for positive definite `S : Matrix n n ℝ` and `v : n → ℝ`,
the rank-one outer product satisfies `vecMulVec v v ≤ S` if and only if `v ⬝ᵥ S⁻¹ *ᵥ v ≤ 1`. -/
theorem vecMulVec_le_iff_of_posDef [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosDef) (v : n → ℝ) :
    vecMulVec v v ≤ S ↔ v ⬝ᵥ S⁻¹ *ᵥ v ≤ 1 := by
  have h1inv : (1 : Matrix Unit Unit ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  have h1 :
      fromBlocks (-1 : Matrix Unit Unit ℝ) (replicateRow Unit v) (replicateCol Unit v) (-S) ≤ 0 ↔
        vecMulVec v v ≤ S := by
    have htr : (replicateRow Unit v)ᵀ = replicateCol Unit v := transpose_replicateRow v
    rw [← htr, fromBlocks_le_zero_iff_of_posDef₁₁ (PosDef.one : (1 : Matrix Unit Unit ℝ).PosDef)
      (replicateRow Unit v) (-S)]
    rw [htr, h1inv, Matrix.mul_one, ← vecMulVec_eq Unit v v, Matrix.le_iff, zero_sub,
      neg_add_rev, neg_neg, Matrix.le_iff, add_comm, ← sub_eq_add_neg]
  have h2 :
      fromBlocks (-1 : Matrix Unit Unit ℝ) (replicateRow Unit v) (replicateCol Unit v) (-S) ≤ 0 ↔
        v ⬝ᵥ S⁻¹ *ᵥ v ≤ 1 := by
    have htr : (replicateRow Unit v)ᵀ = replicateCol Unit v := transpose_replicateRow v
    rw [← htr,
      fromBlocks_le_zero_iff_of_posDef₂₂ (-1 : Matrix Unit Unit ℝ) (replicateRow Unit v) hS,
      htr, Matrix.le_iff, zero_sub, neg_add, neg_neg, ← sub_eq_add_neg,
      one_sub_replicateRow_mul_inv_mul_replicateCol, posSemidef_diagonal_iff,
      Unique.forall_iff, sub_nonneg]
  exact h1.symm.trans h2

/-- **Rank-one subtraction positive-definiteness**: for any `S : Matrix n n ℝ` and `v : n → ℝ`,
`(S - vecMulVec v v).PosDef` if and only if `S.PosDef` and `v ⬝ᵥ S⁻¹ *ᵥ v < 1`. -/
theorem sub_vecMulVec_posDef_iff [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) (v : n → ℝ) :
    (S - vecMulVec v v).PosDef ↔ S.PosDef ∧ v ⬝ᵥ S⁻¹ *ᵥ v < 1 := by
  have h1inv : (1 : Matrix Unit Unit ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  have hct : (replicateRow Unit v)ᴴ = replicateCol Unit v := by
    simp only [conjTranspose_replicateRow, star_trivial]
  have hschur :
      (fromBlocks (1 : Matrix Unit Unit ℝ) (replicateRow Unit v)
        (replicateCol Unit v) S).PosDef ↔ (S - vecMulVec v v).PosDef := by
    rw [← hct, PosDef.fromBlocks_iff_pinv₁₁ (1 : Matrix Unit Unit ℝ) (replicateRow Unit v) S, hct,
      IsUnit.pinv_eq_inv isUnit_one, h1inv, Matrix.mul_one, ← vecMulVec_eq Unit v v]
    exact and_iff_right PosDef.one
  exact hschur.symm.trans (fromBlocks_one_replicateRow_posDef_iff S v)

/-- **Block LMI characterization of coordinate ellipsoid containment**: for `P.PosDef`, `α > 0`,
and `w : n → ℝ`, `{x | x ⬝ᵥ P *ᵥ x ≤ α} ⊆ {x | w ⬝ᵥ x ≤ 1}` if and only if
`fromBlocks 1 (replicateRow Unit ((α • P⁻¹) *ᵥ w)) (replicateCol Unit ((α • P⁻¹) *ᵥ w))`
`(α • P⁻¹)` is positive semidefinite. -/
theorem ellipsoid_subset_halfspace_iff_lmi [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} (hP : P.PosDef) {α : ℝ} (hα : 0 < α) (w : n → ℝ) :
    ({x : n → ℝ | x ⬝ᵥ P *ᵥ x ≤ α} ⊆ {x : n → ℝ | w ⬝ᵥ x ≤ 1}) ↔
      (fromBlocks (1 : Matrix Unit Unit ℝ)
        (replicateRow Unit ((α • P⁻¹) *ᵥ w))
        (replicateCol Unit ((α • P⁻¹) *ᵥ w))
        (α • P⁻¹)).PosSemidef := by
  rw [ellipsoid_subset_halfspace_iff hP hα w,
    fromBlocks_one_replicateRow_mulVec_posSemidef_iff (hP.inv.smul hα) w]

/-- **Schur LMI characterization of `Matrix.quadraticEllipsoid` containment**: for positive
definite `S : Matrix n n ℝ` and `w : n → ℝ`, `Matrix.quadraticEllipsoid 0 S` is contained in
`{x | ⟪WithLp.toLp 2 w, x⟫_ℝ ≤ 1}` if and only if
`(fromBlocks 1 (replicateRow Unit (S *ᵥ w)) (replicateCol Unit (S *ᵥ w)) S).PosSemidef`. -/
theorem quadraticEllipsoid_subset_halfspace_iff_schur [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosDef) (w : n → ℝ) :
    (quadraticEllipsoid (0 : EuclideanSpace ℝ n) S ⊆
      {x : EuclideanSpace ℝ n | ⟪WithLp.toLp 2 w, x⟫_ℝ ≤ 1}) ↔
      (fromBlocks (1 : Matrix Unit Unit ℝ) (replicateRow Unit (S *ᵥ w))
        (replicateCol Unit (S *ᵥ w)) S).PosSemidef := by
  rw [quadraticEllipsoid_subset_halfspace_iff hS w,
    fromBlocks_one_replicateRow_mulVec_posSemidef_iff hS w]

/-- **`Matrix.ellipsoidLMI` characterization of halfspace containment**: for positive definite
`S : Matrix n n ℝ` and `w : n → ℝ`, `Matrix.quadraticEllipsoid 0 S` is contained in
`{x | ⟪WithLp.toLp 2 w, x⟫_ℝ ≤ 1}` if and only if
`Matrix.ellipsoidLMI S (WithLp.toLp 2 (S *ᵥ w)) ≤ 0`. -/
theorem quadraticEllipsoid_subset_halfspace_iff_ellipsoidLMI [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosDef) (w : n → ℝ) :
    (quadraticEllipsoid (0 : EuclideanSpace ℝ n) S ⊆
      {x : EuclideanSpace ℝ n | ⟪WithLp.toLp 2 w, x⟫_ℝ ≤ 1}) ↔
      ellipsoidLMI S (WithLp.toLp 2 (S *ᵥ w)) ≤ 0 := by
  rw [quadraticEllipsoid_subset_halfspace_iff hS w, ellipsoidLMI_le_zero_iff hS,
    inner_toEuclideanLin_eq_dotProduct, WithLp.ofLp_toLp, mulVec_dotProduct_inv_mulVec hS]

/-- **Halfspace containment from positive-semidefinite Schur LMI**: if `S.PosDef` and
`fromBlocks 1 (replicateRow Unit (S *ᵥ w)) (replicateCol Unit (S *ᵥ w)) S` is positive
semidefinite, then `w ⬝ᵥ x ≤ 1` whenever `x ⬝ᵥ S⁻¹ *ᵥ x ≤ 1`. -/
theorem ellipsoid_mem_halfspace_of_schur_posSemidef [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosDef) {w : n → ℝ}
    (hLMI : (fromBlocks (1 : Matrix Unit Unit ℝ) (replicateRow Unit (S *ᵥ w))
      (replicateCol Unit (S *ᵥ w)) S).PosSemidef)
    {x : n → ℝ} (hx : x ⬝ᵥ S⁻¹ *ᵥ x ≤ 1) : w ⬝ᵥ x ≤ 1 := by
  let _ : Invertible S := hS.isUnit.invertible
  have hw : w ⬝ᵥ S *ᵥ w ≤ 1 := (fromBlocks_one_replicateRow_mulVec_posSemidef_iff hS w).mp hLMI
  have hsub :
      ({y : n → ℝ | y ⬝ᵥ S⁻¹ *ᵥ y ≤ 1} ⊆ {y : n → ℝ | w ⬝ᵥ y ≤ 1}) :=
    (ellipsoid_subset_halfspace_iff hS.inv zero_lt_one w).mpr
      (by simpa only [one_smul, Matrix.inv_inv_of_invertible] using hw)
  exact hsub hx

/-- **Strict halfspace containment from positive-definite Schur LMI**: if
`fromBlocks 1 (replicateRow Unit (S *ᵥ w)) (replicateCol Unit (S *ᵥ w)) S` is positive definite,
then `w ⬝ᵥ x < 1` whenever `x ⬝ᵥ S⁻¹ *ᵥ x ≤ 1` (without assuming `S.PosDef` separately). -/
theorem ellipsoid_mem_open_halfspace_of_schur_posDef [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} {w : n → ℝ}
    (hLMI : (fromBlocks (1 : Matrix Unit Unit ℝ) (replicateRow Unit (S *ᵥ w))
      (replicateCol Unit (S *ᵥ w)) S).PosDef)
    {x : n → ℝ} (hx : x ⬝ᵥ S⁻¹ *ᵥ x ≤ 1) : w ⬝ᵥ x < 1 := by
  obtain ⟨hS, hw⟩ := (fromBlocks_one_replicateRow_mulVec_posDef_iff S w).mp hLMI
  let _ : Invertible S := hS.isUnit.invertible
  have hsub :
      ({y : n → ℝ | y ⬝ᵥ S⁻¹ *ᵥ y ≤ 1} ⊆ {y : n → ℝ | w ⬝ᵥ y < 1}) :=
    (ellipsoid_subset_open_halfspace_iff hS.inv zero_lt_one w).mpr
      (by simpa only [one_smul, Matrix.inv_inv_of_invertible] using hw)
  exact hsub hx

/-- **Closed halfspace containment from positive-definite Schur LMI**: if
`fromBlocks 1 (replicateRow Unit (S *ᵥ w)) (replicateCol Unit (S *ᵥ w)) S` is positive definite,
then `w ⬝ᵥ x ≤ 1` whenever `x ⬝ᵥ S⁻¹ *ᵥ x ≤ 1` (without assuming `S.PosDef` separately). -/
theorem ellipsoid_mem_halfspace_of_schur_posDef [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} {w : n → ℝ}
    (hLMI : (fromBlocks (1 : Matrix Unit Unit ℝ) (replicateRow Unit (S *ᵥ w))
      (replicateCol Unit (S *ᵥ w)) S).PosDef)
    {x : n → ℝ} (hx : x ⬝ᵥ S⁻¹ *ᵥ x ≤ 1) : w ⬝ᵥ x ≤ 1 :=
  (ellipsoid_mem_open_halfspace_of_schur_posDef hLMI hx).le

/-- **Euclidean `Matrix.quadraticEllipsoid` containment from positive-definite Schur LMI**: if
`fromBlocks 1 (replicateRow Unit (S *ᵥ w)) (replicateCol Unit (S *ᵥ w)) S` is positive definite,
then `Matrix.quadraticEllipsoid 0 S ⊆ {x | ⟪WithLp.toLp 2 w, x⟫_ℝ ≤ 1}` (without assuming
`S.PosDef` separately). -/
theorem quadraticEllipsoid_subset_halfspace_of_schur_posDef [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} {w : n → ℝ}
    (hLMI : (fromBlocks (1 : Matrix Unit Unit ℝ) (replicateRow Unit (S *ᵥ w))
      (replicateCol Unit (S *ᵥ w)) S).PosDef) :
    quadraticEllipsoid (0 : EuclideanSpace ℝ n) S ⊆
      {x : EuclideanSpace ℝ n | ⟪WithLp.toLp 2 w, x⟫_ℝ ≤ 1} := by
  obtain ⟨hS, hw⟩ := (fromBlocks_one_replicateRow_mulVec_posDef_iff S w).mp hLMI
  exact (quadraticEllipsoid_subset_halfspace_iff hS w).mpr hw.le

end SchurAndLMI

/-! ### Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

private lemma diag_four_one_posDef :
    (diagonal (![4, 1] : Fin 2 → ℝ)).PosDef :=
  PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num

private lemma diag_four_one_inv :
    (diagonal (![4, 1] : Fin 2 → ℝ))⁻¹ = diagonal (![1 / 4, 1] : Fin 2 → ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Positive witness on `Fin 2` for ellipsoid-in-halfspace containment: taking
`P = diagonal ![4, 1]`, `α = 4`, and `w = ![1 / 2, 1 / 4]` gives
`w ⬝ᵥ (α • P⁻¹) *ᵥ w = 1 / 2 < 1`, strict positive definiteness of the Schur block matrix, and
containment `{x | x ⬝ᵥ P *ᵥ x ≤ α} ⊆ {x | w ⬝ᵥ x ≤ 1}`. -/
theorem exists_ellipsoid_subset_halfspace_fin_two :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (α : ℝ) (w : Fin 2 → ℝ),
      P.PosDef ∧ 0 < α ∧
        w ⬝ᵥ (α • P⁻¹) *ᵥ w < 1 ∧
        ({x : Fin 2 → ℝ | x ⬝ᵥ P *ᵥ x ≤ α} ⊆ {x : Fin 2 → ℝ | w ⬝ᵥ x ≤ 1}) ∧
        (fromBlocks (1 : Matrix Unit Unit ℝ)
          (replicateRow Unit ((α • P⁻¹) *ᵥ w))
          (replicateCol Unit ((α • P⁻¹) *ᵥ w))
          (α • P⁻¹)).PosDef := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 1]
  let α : ℝ := 4
  let w : Fin 2 → ℝ := ![1 / 2, 1 / 4]
  have hP : P.PosDef := diag_four_one_posDef
  have hα : (0 : ℝ) < α := by norm_num
  have hquad : w ⬝ᵥ (α • P⁻¹) *ᵥ w < 1 := by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul,
      show P⁻¹ = diagonal ![1 / 4, 1] from diag_four_one_inv]
    simp only [α, w, dotProduct, mulVec, Fin.sum_univ_two, diagonal_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  refine ⟨P, α, w, hP, hα, hquad, ?_, ?_⟩
  · exact (ellipsoid_subset_halfspace_iff hP hα w).mpr hquad.le
  · exact (fromBlocks_one_replicateRow_mulVec_posDef_iff (α • P⁻¹) w).mpr
      ⟨hP.inv.smul hα, hquad⟩

/-- Boundary witness on `Fin 2` separating the positive-semidefinite and positive-definite Schur
LMIs: for `P = diagonal ![4, 1]`, `α = 4`, and `w = ![0, 1 / 2]`, `w ⬝ᵥ (α • P⁻¹) *ᵥ w = 1`, the
ellipsoid is tangent to the halfspace at `x = ![0, 2]`, containment and positive semidefiniteness
hold, and strict positive definiteness fails. -/
theorem exists_ellipsoid_subset_halfspace_boundary_fin_two :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (α : ℝ) (w x : Fin 2 → ℝ),
      P.PosDef ∧ 0 < α ∧
        w ⬝ᵥ (α • P⁻¹) *ᵥ w = 1 ∧
        ({y : Fin 2 → ℝ | y ⬝ᵥ P *ᵥ y ≤ α} ⊆ {y : Fin 2 → ℝ | w ⬝ᵥ y ≤ 1}) ∧
        (fromBlocks (1 : Matrix Unit Unit ℝ)
          (replicateRow Unit ((α • P⁻¹) *ᵥ w))
          (replicateCol Unit ((α • P⁻¹) *ᵥ w))
          (α • P⁻¹)).PosSemidef ∧
        ¬ (fromBlocks (1 : Matrix Unit Unit ℝ)
            (replicateRow Unit ((α • P⁻¹) *ᵥ w))
            (replicateCol Unit ((α • P⁻¹) *ᵥ w))
            (α • P⁻¹)).PosDef ∧
        x ⬝ᵥ P *ᵥ x = α ∧ w ⬝ᵥ x = 1 := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 1]
  let α : ℝ := 4
  let w : Fin 2 → ℝ := ![0, 1 / 2]
  let x : Fin 2 → ℝ := ![0, 2]
  have hP : P.PosDef := diag_four_one_posDef
  have hα : (0 : ℝ) < α := by norm_num
  have hquad : w ⬝ᵥ (α • P⁻¹) *ᵥ w = 1 := by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul,
      show P⁻¹ = diagonal ![1 / 4, 1] from diag_four_one_inv]
    simp only [α, w, dotProduct, mulVec, Fin.sum_univ_two, diagonal_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hxP : x ⬝ᵥ P *ᵥ x = α := by
    simp only [P, α, x, dotProduct, mulVec, Fin.sum_univ_two, diagonal_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hwx : w ⬝ᵥ x = 1 := by
    simp only [w, x, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  refine ⟨P, α, w, x, hP, hα, hquad, ?_, ?_, ?_, hxP, hwx⟩
  · exact (ellipsoid_subset_halfspace_iff hP hα w).mpr hquad.le
  · exact (fromBlocks_one_replicateRow_mulVec_posSemidef_iff (hP.inv.smul hα) w).mpr hquad.le
  · rw [fromBlocks_one_replicateRow_mulVec_posDef_iff (α • P⁻¹) w, hquad]
    rintro ⟨-, hlt⟩
    exact lt_irrefl 1 hlt

/-- Negative sharpness witness on `Fin 2`: for `P = diagonal ![4, 1]`, `α = 4`, and `w = ![1, 1]`,
`1 < w ⬝ᵥ (α • P⁻¹) *ᵥ w` and the point `x = ![0, 2]` satisfies `x ⬝ᵥ P *ᵥ x ≤ α` while
violating `w ⬝ᵥ x ≤ 1`. -/
theorem exists_not_ellipsoid_subset_halfspace_fin_two :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (α : ℝ) (w x : Fin 2 → ℝ),
      P.PosDef ∧ 0 < α ∧
        1 < w ⬝ᵥ (α • P⁻¹) *ᵥ w ∧
        x ⬝ᵥ P *ᵥ x ≤ α ∧ ¬ (w ⬝ᵥ x ≤ 1) ∧
        ¬ ({y : Fin 2 → ℝ | y ⬝ᵥ P *ᵥ y ≤ α} ⊆ {y : Fin 2 → ℝ | w ⬝ᵥ y ≤ 1}) := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 1]
  let α : ℝ := 4
  let w : Fin 2 → ℝ := ![1, 1]
  let x : Fin 2 → ℝ := ![0, 2]
  have hP : P.PosDef := diag_four_one_posDef
  have hα : (0 : ℝ) < α := by norm_num
  have hquad : 1 < w ⬝ᵥ (α • P⁻¹) *ᵥ w := by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul,
      show P⁻¹ = diagonal ![1 / 4, 1] from diag_four_one_inv]
    simp only [α, w, dotProduct, mulVec, Fin.sum_univ_two, diagonal_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hxP : x ⬝ᵥ P *ᵥ x ≤ α := by
    simp only [P, α, x, dotProduct, mulVec, Fin.sum_univ_two, diagonal_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hwx : ¬ (w ⬝ᵥ x ≤ 1) := by
    simp only [w, x, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  exact ⟨P, α, w, x, hP, hα, hquad, hxP, hwx, fun hsub ↦ hwx (hsub hxP)⟩

end Witnesses

end Matrix

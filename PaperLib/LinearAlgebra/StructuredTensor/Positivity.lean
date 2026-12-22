module

public import PaperLib.LinearAlgebra.Matrix.PMatrix
public import PaperLib.LinearAlgebra.StructuredTensor.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Positivity, Copositivity, Diagonalizability, and Qi Sphere Criteria for Cubic Tensors

Reusable positivity theory for real cubic tensors `CubicTensor m n ℝ` building on
`StructuredTensor.Basic`, `Matrix.PMatrix`, and `Matrix.PosDef`.

## Main declarations

* Predicates & obstructions: `CubicTensor.IsPosDef`, `CubicTensor.IsCopositive`,
  `CubicTensor.IsStrictlyCopositive`, `CubicTensor.IsPTensor`, `CubicTensor.IsDiagonalizable`
  (`_def` / `@[simp, grind =]` `_iff` APIs), `not_forall_nonneg_homogForm_pos`,
  `not_isPosDef_of_odd`.
* Hierarchy, closure, diagonal criteria & order-2 bridges: `IsPosDef.isStrictlyCopositive`,
  `IsStrictlyCopositive.isCopositive`, `IsPosDef.isCopositive`, `IsPosDef.isPTensor`,
  `IsDiagonalizable.isSymmetric`, `isPTensor_two_iff_isPMatrix`, `isPosDef_ofMatrix_of_posDef`,
  `isPosDef_two_iff_forall_dotProduct_mulVec_pos`, `IsSymmetric.isPosDef_two_iff_posDef_toMatrix`,
  `isPosDef_diagonal_iff`, `isCopositive_diagonal_iff`, `isStrictlyCopositive_diagonal_iff`,
  `isPTensor_diagonal_iff`, `isDiagonal_isDiagonalizable`.
* Congruence, monotonicity & Hessian positivity: `isPosDef_allModeMatrixProd_iff`,
  `isPosDef_allModeMatrixProd_diagonal_iff`, `IsDiagonalizable.dotProduct_sub_vecContract_sub_pos`,
  `IsDiagonalizable.vecContract_injective`, `posSemidef_matContract_allModeMatrixProd_diagonal`,
  `IsDiagonalizable.posSemidef_matContract`, `posDef_matContract_allModeMatrixProd_diagonal_two`,
  `posDef_matContract_allModeMatrixProd_diagonal_iff`, `not_posDef_matContract_identity_four`.
* Qi's $\ell_m$-sphere criteria (without symmetry): `lpNonnegSphere`,
  `isCompact_lpNonnegSphere`, `nonempty_lpNonnegSphere`, `exists_isMinOn_lpNonnegSphere`,
  `isCopositive_iff_forall_lpNonnegSphere_nonneg`,
  `isStrictlyCopositive_iff_forall_lpNonnegSphere_pos`,
  `isCopositive_iff_sInf_lpNonnegSphere_nonneg`,
  `isStrictlyCopositive_iff_sInf_lpNonnegSphere_pos`, `exists_pos_mul_sum_pow_le_homogForm`.
* Concrete `Fin 2` witnesses: `strictlyCoposWitness`, `coposNonStrictWitness`,
  `pTensorNonCoposWitness`, and positive/negative `exists_*` separation theorems.

## References

* Maolin Che, Liqun Qi, Yimin Wei, *Positive Definite Tensors to Nonlinear Complementarity
  Problems*, arXiv:1501.02546 (2015) (source licensed under CC BY 3.0).
-/

@[expose] public section

open scoped Matrix

namespace CubicTensor

/-! ### Private algebraic and matrix helpers -/

private lemma exists_coord_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) : ∃ i, x i ≠ 0 := by
  by_contra h; push Not at h; exact hx (funext h)

private lemma single_one_ne_zero {n : ℕ} (i : Fin n) :
    (Pi.single i (1 : ℝ) : Fin n → ℝ) ≠ 0 := fun h ↦ by
  have hi := congrFun h i; simp at hi

private lemma single_one_nonneg {n : ℕ} (i j : Fin n) :
    0 ≤ (Pi.single i (1 : ℝ) : Fin n → ℝ) j := by
  by_cases hij : j = i
  · subst hij; simp
  · simp [Pi.single_eq_of_ne hij]

private lemma even_pow_pos_of_ne_zero {m : ℕ} (he : Even m) {a : ℝ} (ha : a ≠ 0) : 0 < a ^ m := by
  rcases he with ⟨k, rfl⟩; rw [← two_mul, pow_mul']
  exact (pow_pos (mul_self_pos.mpr ha) k).trans_eq (by ring)

private lemma even_pow_pos_iff {m : ℕ} (he : Even m) (hm : 0 < m) (a : ℝ) : 0 < a ^ m ↔ a ≠ 0 :=
  ⟨fun h ha ↦ by subst ha; rw [zero_pow hm.ne'] at h; exact lt_irrefl 0 h,
    even_pow_pos_of_ne_zero he⟩

private lemma odd_sub_mul_pow_sub_pos {k : ℕ} (hk : Odd k) {a b : ℝ} (hab : a ≠ b) :
    0 < (a - b) * (a ^ k - b ^ k) := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr (hk.strictMono_pow hlt))
  · exact mul_pos (sub_pos.mpr hgt) (sub_pos.mpr (hk.strictMono_pow hgt))

private lemma odd_sub_mul_pow_sub_nonneg {k : ℕ} (hk : Odd k) (a b : ℝ) :
    0 ≤ (a - b) * (a ^ k - b ^ k) := by
  rcases eq_or_ne a b with rfl | hab
  · simp
  · exact (odd_sub_mul_pow_sub_pos hk hab).le

private lemma mulVec_transpose_injective {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.det ≠ 0) : Function.Injective Bᵀ.mulVec :=
  Matrix.mulVec_injective_of_det_ne_zero (by rwa [Matrix.det_transpose])

private lemma homogForm_single_one {m n : ℕ} (A : CubicTensor m n ℝ) (i : Fin n) :
    A.homogForm (Pi.single i 1) = A (fun _ ↦ i) := by
  rw [homogForm_def, Finset.sum_eq_single (fun _ : Fin m ↦ i)]
  · simp
  · intro idx _ hne
    have ⟨k, hk⟩ : ∃ k : Fin m, idx k ≠ i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [Pi.single_eq_of_ne hk]), mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma vecContract_single_one_self {m n : ℕ} (hm : 0 < m) (A : CubicTensor m n ℝ)
    (i : Fin n) : A.vecContract (Pi.single i 1) i = A (fun _ ↦ i) := by
  rw [vecContract_apply_of_pos hm, Finset.sum_eq_single (fun _ : Fin m ↦ i)]
  · simp
  · intro idx _ hne; split_ifs with h0
    · have ⟨k, hk⟩ : ∃ k : Fin m, idx k ≠ i := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      have hkne : k ≠ ⟨0, hm⟩ := fun hk0 ↦ hk (by simpa [hk0] using h0)
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkne, Finset.mem_univ k⟩)
        (by simp [Pi.single_eq_of_ne hk]), mul_zero]
    · rfl
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-! ### Section 1: Positivity, copositivity, P-tensor, and diagonalizability predicates -/

section Predicates
variable {m n : ℕ}

/-- A real cubic tensor `A` is **positive definite** if `0 < A.homogForm x` for all `x ≠ 0`. -/
def IsPosDef (A : CubicTensor m n ℝ) : Prop := ∀ x : Fin n → ℝ, x ≠ 0 → 0 < A.homogForm x

theorem isPosDef_def (A : CubicTensor m n ℝ) :
    A.IsPosDef = (∀ x : Fin n → ℝ, x ≠ 0 → 0 < A.homogForm x) := rfl

@[simp, grind =] theorem isPosDef_iff (A : CubicTensor m n ℝ) :
    A.IsPosDef ↔ ∀ x : Fin n → ℝ, x ≠ 0 → 0 < A.homogForm x := Iff.rfl

/-- For `0 < m`, `A.homogForm x ≥ 0` everywhere whenever `A` is positive definite. -/
theorem IsPosDef.homogForm_nonneg (hm : 0 < m) {A : CubicTensor m n ℝ} (hA : A.IsPosDef)
    (x : Fin n → ℝ) : 0 ≤ A.homogForm x := by
  by_cases hx : x = 0
  · subst hx; rw [homogForm_zero hm A]
  · exact (hA x hx).le

/-- A real cubic tensor `A` is **copositive** if `0 ≤ A.homogForm x` on the nonnegative orthant. -/
def IsCopositive (A : CubicTensor m n ℝ) : Prop :=
  ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → 0 ≤ A.homogForm x

theorem isCopositive_def (A : CubicTensor m n ℝ) :
    A.IsCopositive = (∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → 0 ≤ A.homogForm x) := rfl

@[simp, grind =] theorem isCopositive_iff (A : CubicTensor m n ℝ) :
    A.IsCopositive ↔ ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → 0 ≤ A.homogForm x := Iff.rfl

/-- A real cubic tensor `A` is **strictly copositive** if `0 < A.homogForm x` on `ℝ₊ⁿ \ {0}`. -/
def IsStrictlyCopositive (A : CubicTensor m n ℝ) : Prop :=
  ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 → 0 < A.homogForm x

theorem isStrictlyCopositive_def (A : CubicTensor m n ℝ) :
    A.IsStrictlyCopositive =
      (∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 → 0 < A.homogForm x) := rfl

@[simp, grind =] theorem isStrictlyCopositive_iff (A : CubicTensor m n ℝ) :
    A.IsStrictlyCopositive ↔
      ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 → 0 < A.homogForm x := Iff.rfl

/-- A real cubic tensor `A` is a **P-tensor** if every `x ≠ 0` has `0 < x i * A.vecContract x i`. -/
def IsPTensor (A : CubicTensor m n ℝ) : Prop :=
  ∀ x : Fin n → ℝ, x ≠ 0 → ∃ i : Fin n, 0 < x i * A.vecContract x i

theorem isPTensor_def (A : CubicTensor m n ℝ) :
    A.IsPTensor = (∀ x : Fin n → ℝ, x ≠ 0 → ∃ i : Fin n, 0 < x i * A.vecContract x i) := rfl

@[simp, grind =] theorem isPTensor_iff (A : CubicTensor m n ℝ) :
    A.IsPTensor ↔ ∀ x : Fin n → ℝ, x ≠ 0 → ∃ i : Fin n, 0 < x i * A.vecContract x i := Iff.rfl

/-- A real cubic tensor `A` is **diagonalizable** if `A = (diagonal d).allModeMatrixProd B` for
some `d : Fin n → ℝ` and invertible matrix `B` (`B.det ≠ 0`). -/
def IsDiagonalizable (A : CubicTensor m n ℝ) : Prop :=
  ∃ (d : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ),
    B.det ≠ 0 ∧ A = (diagonal d).allModeMatrixProd B

theorem isDiagonalizable_def (A : CubicTensor m n ℝ) :
    A.IsDiagonalizable = (∃ (d : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ),
      B.det ≠ 0 ∧ A = (diagonal d).allModeMatrixProd B) := rfl

@[simp, grind =] theorem isDiagonalizable_iff (A : CubicTensor m n ℝ) :
    A.IsDiagonalizable ↔ ∃ (d : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ),
      B.det ≠ 0 ∧ A = (diagonal d).allModeMatrixProd B := Iff.rfl

/-- Unpunctured cone obstruction (`0 < m`): `A.homogForm 0 = 0` prevents positivity on `x ≥ 0`. -/
theorem not_forall_nonneg_homogForm_pos (hm : 0 < m) (A : CubicTensor m n ℝ) :
    ¬ ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → 0 < A.homogForm x := fun h ↦ by
  have h0 := h 0 fun _ ↦ le_refl 0; rw [homogForm_zero hm A] at h0; exact lt_irrefl 0 h0

/-- No odd-order cubic tensor in dimension `0 < n` is positive definite. -/
theorem not_isPosDef_of_odd (ho : Odd m) (hn : 0 < n) (A : CubicTensor m n ℝ) :
    ¬ A.IsPosDef := fun hpd ↦ by
  let x : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1
  have h1 : 0 < A.homogForm x := hpd x (single_one_ne_zero ⟨0, hn⟩)
  have h2 : 0 < A.homogForm (-x) := hpd (-x) (neg_ne_zero.mpr (single_one_ne_zero ⟨0, hn⟩))
  have hodd : A.homogForm (-x) = -A.homogForm x := by
    rw [show (-x) = (-1 : ℝ) • x by simp, homogForm_smul, ho.neg_one_pow, neg_one_mul]
  linarith

/-- The zero tensor is copositive. -/
theorem isCopositive_zero : (0 : CubicTensor m n ℝ).IsCopositive := fun _ _ ↦ by simp

/-- The zero tensor is diagonalizable (via `d = 0`, `B = 1`). -/
theorem isDiagonalizable_zero : (0 : CubicTensor m n ℝ).IsDiagonalizable :=
  ⟨0, 1, by simp, by rw [allModeMatrixProd_one]; funext idx; by_cases hm : 0 < m <;> simp [hm]⟩

end Predicates

/-! ### Section 2: Hierarchy, algebraic closure, diagonal criteria, and order-2 bridges -/

section HierarchyClosure
variable {m n : ℕ}

/-- Every positive definite cubic tensor is strictly copositive. -/
theorem IsPosDef.isStrictlyCopositive {A : CubicTensor m n ℝ} (hA : A.IsPosDef) :
    A.IsStrictlyCopositive := fun x _ hx ↦ hA x hx

/-- Every strictly copositive cubic tensor of order `0 < m` is copositive. -/
theorem IsStrictlyCopositive.isCopositive (hm : 0 < m) {A : CubicTensor m n ℝ}
    (hA : A.IsStrictlyCopositive) : A.IsCopositive := fun x hx0 ↦ by
  by_cases hx : x = 0
  · subst hx; rw [homogForm_zero hm A]
  · exact (hA x hx0 hx).le

/-- Every positive definite cubic tensor of order `0 < m` is copositive. -/
theorem IsPosDef.isCopositive (hm : 0 < m) {A : CubicTensor m n ℝ} (hA : A.IsPosDef) :
    A.IsCopositive := hA.isStrictlyCopositive.isCopositive hm

/-- Every positive definite cubic tensor of order `0 < m` is a P-tensor. -/
theorem IsPosDef.isPTensor (hm : 0 < m) {A : CubicTensor m n ℝ} (hA : A.IsPosDef) :
    A.IsPTensor := fun x hx ↦ by
  have hsum : 0 < ∑ i : Fin n, x i * A.vecContract x i := by
    change 0 < x ⬝ᵥ A.vecContract x; rw [dotProduct_vecContract hm]; exact hA x hx
  by_contra hno; push Not at hno
  linarith [Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) ↦ hno i]

/-- Every diagonalizable cubic tensor is symmetric. -/
theorem IsDiagonalizable.isSymmetric {A : CubicTensor m n ℝ} (hA : A.IsDiagonalizable) :
    A.IsSymmetric := by
  rcases hA with ⟨d, B, _, rfl⟩; exact (isDiagonal_diagonal d).isSymmetric.allModeMatrixProd B

/-- Diagonal entries of a positive definite cubic tensor are strictly positive. -/
theorem IsPosDef.diag_pos {A : CubicTensor m n ℝ} (hA : A.IsPosDef) (i : Fin n) :
    0 < A (fun _ ↦ i) := by rw [← homogForm_single_one A i]; exact hA _ (single_one_ne_zero i)

/-- Diagonal entries of a copositive cubic tensor are nonnegative. -/
theorem IsCopositive.diag_nonneg {A : CubicTensor m n ℝ} (hA : A.IsCopositive) (i : Fin n) :
    0 ≤ A (fun _ ↦ i) := by rw [← homogForm_single_one A i]; exact hA _ (single_one_nonneg i)

/-- Diagonal entries of a strictly copositive cubic tensor are strictly positive. -/
theorem IsStrictlyCopositive.diag_pos {A : CubicTensor m n ℝ} (hA : A.IsStrictlyCopositive)
    (i : Fin n) : 0 < A (fun _ ↦ i) := by
  rw [← homogForm_single_one A i]; exact hA _ (single_one_nonneg i) (single_one_ne_zero i)

/-- Diagonal entries of a P-tensor of order `0 < m` are strictly positive. -/
theorem IsPTensor.diag_pos (hm : 0 < m) {A : CubicTensor m n ℝ} (hA : A.IsPTensor)
    (i : Fin n) : 0 < A (fun _ ↦ i) := by
  obtain ⟨j, hj⟩ := hA (Pi.single i 1) (single_one_ne_zero i)
  have hji : j = i := by
    by_contra hne; rw [Pi.single_eq_of_ne hne, zero_mul] at hj; exact lt_irrefl 0 hj
  subst hji; rwa [Pi.single_eq_same, one_mul, vecContract_single_one_self hm A j] at hj

/-- Sum of two positive definite cubic tensors is positive definite. -/
theorem isPosDef_add {A B : CubicTensor m n ℝ} (hA : A.IsPosDef) (hB : B.IsPosDef) :
    (A + B).IsPosDef := fun x hx ↦ by rw [homogForm_add]; exact add_pos (hA x hx) (hB x hx)

/-- Sum of two copositive cubic tensors is copositive. -/
theorem isCopositive_add {A B : CubicTensor m n ℝ} (hA : A.IsCopositive) (hB : B.IsCopositive) :
    (A + B).IsCopositive := fun x hx ↦ by rw [homogForm_add]; exact add_nonneg (hA x hx) (hB x hx)

/-- Sum of a strictly copositive tensor and a copositive tensor is strictly copositive. -/
theorem isStrictlyCopositive_add_of_copositive {A B : CubicTensor m n ℝ}
    (hA : A.IsStrictlyCopositive) (hB : B.IsCopositive) : (A + B).IsStrictlyCopositive :=
  fun x hx0 hx ↦ by rw [homogForm_add]; exact add_pos_of_pos_of_nonneg (hA x hx0 hx) (hB x hx0)

/-- Sum of two strictly copositive cubic tensors is strictly copositive. -/
theorem isStrictlyCopositive_add {A B : CubicTensor m n ℝ} (hA : A.IsStrictlyCopositive)
    (hB : B.IsStrictlyCopositive) : (A + B).IsStrictlyCopositive :=
  fun x hx0 hx ↦ by rw [homogForm_add]; exact add_pos (hA x hx0 hx) (hB x hx0 hx)

/-- Positive scalar multiplication preserves positive definiteness. -/
theorem isPosDef_smul {c : ℝ} (hc : 0 < c) {A : CubicTensor m n ℝ} (hA : A.IsPosDef) :
    (c • A).IsPosDef := fun x hx ↦ by rw [homogForm_smul_left]; exact mul_pos hc (hA x hx)

theorem isPosDef_smul_iff {c : ℝ} (hc : 0 < c) {A : CubicTensor m n ℝ} :
    (c • A).IsPosDef ↔ A.IsPosDef :=
  ⟨fun h x hx ↦ pos_of_mul_pos_right (by simpa [homogForm_smul_left] using h x hx) hc.le,
    isPosDef_smul hc⟩

/-- Nonnegative scalar multiplication preserves copositivity. -/
theorem isCopositive_smul {c : ℝ} (hc : 0 ≤ c) {A : CubicTensor m n ℝ} (hA : A.IsCopositive) :
    (c • A).IsCopositive := fun x hx ↦ by rw [homogForm_smul_left]; exact mul_nonneg hc (hA x hx)

theorem isCopositive_smul_iff {c : ℝ} (hc : 0 < c) {A : CubicTensor m n ℝ} :
    (c • A).IsCopositive ↔ A.IsCopositive :=
  ⟨fun h x hx ↦ nonneg_of_mul_nonneg_right (by simpa [homogForm_smul_left] using h x hx) hc,
    isCopositive_smul hc.le⟩

/-- Positive scalar multiplication preserves strict copositivity. -/
theorem isStrictlyCopositive_smul {c : ℝ} (hc : 0 < c) {A : CubicTensor m n ℝ}
    (hA : A.IsStrictlyCopositive) : (c • A).IsStrictlyCopositive :=
  fun x hx0 hx ↦ by rw [homogForm_smul_left]; exact mul_pos hc (hA x hx0 hx)

theorem isStrictlyCopositive_smul_iff {c : ℝ} (hc : 0 < c) {A : CubicTensor m n ℝ} :
    (c • A).IsStrictlyCopositive ↔ A.IsStrictlyCopositive :=
  ⟨fun h x hx0 hx ↦ pos_of_mul_pos_right (by simpa [homogForm_smul_left] using h x hx0 hx) hc.le,
    isStrictlyCopositive_smul hc⟩

/-- Positive scalar multiplication preserves and reflects the P-tensor property. -/
theorem isPTensor_smul_iff {c : ℝ} (hc : 0 < c) {A : CubicTensor m n ℝ} :
    (c • A).IsPTensor ↔ A.IsPTensor := by
  have hmul (x : Fin n → ℝ) (i : Fin n) :
      x i * (c • A).vecContract x i = c * (x i * A.vecContract x i) := by
    rw [vecContract_smul_left, Pi.smul_apply, smul_eq_mul]; ring
  simp only [isPTensor_iff, hmul, mul_pos_iff_of_pos_left hc]

/-- Every explicit diagonal tensor `diagonal d` is diagonalizable (with `B = 1`). -/
theorem isDiagonalizable_diagonal (d : Fin n → ℝ) :
    (diagonal (m := m) d).IsDiagonalizable := ⟨d, 1, by simp, (allModeMatrixProd_one _).symm⟩

/-- A diagonal cubic tensor of order `0 < m` equals `diagonal` of its constant-index entries. -/
theorem IsDiagonal.eq_diagonal (hm : 0 < m) {A : CubicTensor m n ℝ} (hA : A.IsDiagonal) :
    A = diagonal (fun i ↦ A (fun _ ↦ i)) := by
  funext idx
  by_cases hc : ∀ k : Fin m, idx k = idx ⟨0, hm⟩
  · have hidx : idx = fun _ ↦ idx ⟨0, hm⟩ := funext hc
    rw [hidx, diagonal_apply_const hm]
  · push Not at hc; obtain ⟨k, hk⟩ := hc
    rw [diagonal_apply_of_ne _ hk]; exact hA idx ⟨k, ⟨0, hm⟩, hk⟩

/-- Every diagonal cubic tensor of order `0 < m` is diagonalizable. -/
theorem isDiagonal_isDiagonalizable {A : CubicTensor m n ℝ} (hA : A.IsDiagonal) (hm : 0 < m) :
    A.IsDiagonalizable := by rw [hA.eq_diagonal hm]; exact isDiagonalizable_diagonal _

/-- Scalar multiplication preserves diagonalizability. -/
theorem isDiagonalizable_smul (c : ℝ) {A : CubicTensor m n ℝ} (hA : A.IsDiagonalizable) :
    (c • A).IsDiagonalizable := by
  rcases hA with ⟨d, B, hB, rfl⟩
  refine ⟨c • d, B, hB, funext fun idx ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, allModeMatrixProd_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun jdx _ ↦ ?_
  by_cases hm : 0 < m
  · by_cases hc : ∀ k : Fin m, jdx k = jdx ⟨0, hm⟩ <;> simp [hm, hc, mul_assoc]
  · simp [hm]

/-- Invertible all-mode congruence preserves and reflects diagonalizability. -/
theorem isDiagonalizable_allModeMatrixProd_iff {A : CubicTensor m n ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0) :
    (A.allModeMatrixProd B).IsDiagonalizable ↔ A.IsDiagonalizable := by
  have fwd {T : CubicTensor m n ℝ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.det ≠ 0)
      (hT : T.IsDiagonalizable) : (T.allModeMatrixProd M).IsDiagonalizable := by
    rcases hT with ⟨d, C, hC, rfl⟩
    exact ⟨d, M * C, by rw [Matrix.det_mul]; exact mul_ne_zero hM hC,
      allModeMatrixProd_allModeMatrixProd _ C M⟩
  refine ⟨fun h ↦ ?_, fwd hB⟩
  have hA : (A.allModeMatrixProd B).allModeMatrixProd B⁻¹ = A := by
    rw [allModeMatrixProd_allModeMatrixProd, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB),
      allModeMatrixProd_one]
  rw [← hA]
  exact fwd (by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hB) h

/-- Even-order diagonal positive definiteness criterion (`Even m`, `0 < m`). -/
theorem isPosDef_diagonal_iff (he : Even m) (hm : 0 < m) (d : Fin n → ℝ) :
    (diagonal (m := m) d).IsPosDef ↔ ∀ i, 0 < d i := by
  refine ⟨fun h i ↦ by rw [← diagonal_apply_const hm d i]; exact h.diag_pos i, fun hd x hx ↦ ?_⟩
  rw [homogForm_diagonal hm]; obtain ⟨i₀, hi₀⟩ := exists_coord_ne_zero hx
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hd i).le (he.pow_nonneg (x i)))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hd i₀) (even_pow_pos_of_ne_zero he hi₀)⟩

/-- Diagonal copositivity criterion (`0 < m`). -/
theorem isCopositive_diagonal_iff (hm : 0 < m) (d : Fin n → ℝ) :
    (diagonal (m := m) d).IsCopositive ↔ ∀ i, 0 ≤ d i := by
  refine ⟨fun h i ↦ by rw [← diagonal_apply_const hm d i]; exact h.diag_nonneg i, fun hd x hx ↦ ?_⟩
  rw [homogForm_diagonal hm]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd i) (pow_nonneg (hx i) m)

/-- Diagonal strict copositivity criterion (`0 < m`). -/
theorem isStrictlyCopositive_diagonal_iff (hm : 0 < m) (d : Fin n → ℝ) :
    (diagonal (m := m) d).IsStrictlyCopositive ↔ ∀ i, 0 < d i := by
  refine ⟨fun h i ↦ by rw [← diagonal_apply_const hm d i]; exact h.diag_pos i,
    fun hd x hx0 hx ↦ ?_⟩
  rw [homogForm_diagonal hm]; obtain ⟨i₀, hi₀⟩ := exists_coord_ne_zero hx
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hd i).le (pow_nonneg (hx0 i) m))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hd i₀) (pow_pos (lt_of_le_of_ne (hx0 i₀) hi₀.symm) m)⟩

/-- Even-order diagonal P-tensor criterion (`Even m`, `0 < m`). -/
theorem isPTensor_diagonal_iff (he : Even m) (hm : 0 < m) (d : Fin n → ℝ) :
    (diagonal (m := m) d).IsPTensor ↔ ∀ i, 0 < d i :=
  ⟨fun h i ↦ by rw [← diagonal_apply_const hm d i]; exact h.diag_pos hm i,
    fun hd ↦ ((isPosDef_diagonal_iff he hm d).mpr hd).isPTensor hm⟩

/-- The even-order identity tensor (`0 < m`) is positive definite. -/
theorem isPosDef_identity (he : Even m) (hm : 0 < m) :
    (identity m n : CubicTensor m n ℝ).IsPosDef := by
  rw [identity_def, isPosDef_diagonal_iff he hm]; exact fun _ ↦ zero_lt_one

/-- The identity tensor of order `0 < m` is copositive. -/
theorem isCopositive_identity (hm : 0 < m) : (identity m n : CubicTensor m n ℝ).IsCopositive := by
  rw [identity_def, isCopositive_diagonal_iff hm]; exact fun _ ↦ zero_le_one

/-- The identity tensor of order `0 < m` is strictly copositive. -/
theorem isStrictlyCopositive_identity (hm : 0 < m) :
    (identity m n : CubicTensor m n ℝ).IsStrictlyCopositive := by
  rw [identity_def, isStrictlyCopositive_diagonal_iff hm]; exact fun _ ↦ zero_lt_one

/-- The even-order identity tensor (`0 < m`) is a P-tensor. -/
theorem isPTensor_identity (he : Even m) (hm : 0 < m) :
    (identity m n : CubicTensor m n ℝ).IsPTensor := (isPosDef_identity he hm).isPTensor hm

/-- The identity cubic tensor is diagonalizable for every order `m`. -/
theorem isDiagonalizable_identity : (identity m n : CubicTensor m n ℝ).IsDiagonalizable := by
  rw [identity_def]; exact isDiagonalizable_diagonal _

/-- For order `m = 2`, `A.homogForm x` is the quadratic form `x ⬝ᵥ (A.toMatrix *ᵥ x)`. -/
theorem homogForm_two_eq_dotProduct_mulVec (A : CubicTensor 2 n ℝ) (x : Fin n → ℝ) :
    A.homogForm x = x ⬝ᵥ (A.toMatrix *ᵥ x) := by
  rw [← dotProduct_vecContract (by decide : 0 < 2), vecContract_two_eq_mulVec]

/-- Order-2 P-tensor bridge: `A.IsPTensor ↔ A.toMatrix.IsPMatrix` via Fiedler–Pták. -/
theorem isPTensor_two_iff_isPMatrix (A : CubicTensor 2 n ℝ) :
    A.IsPTensor ↔ A.toMatrix.IsPMatrix := by
  rw [isPTensor_iff, Matrix.isPMatrix_iff_forall_exists_mul_mulVec_pos]
  simp_rw [vecContract_two_eq_mulVec]

/-- Order-2 positive definiteness via quadratic forms (without symmetry). -/
theorem isPosDef_two_iff_forall_dotProduct_mulVec_pos (A : CubicTensor 2 n ℝ) :
    A.IsPosDef ↔ ∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (A.toMatrix *ᵥ x) := by
  simp_rw [isPosDef_iff, homogForm_two_eq_dotProduct_mulVec]

/-- Every positive definite real matrix yields a positive definite order-2 cubic tensor. -/
theorem isPosDef_ofMatrix_of_posDef {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    (ofMatrix M).IsPosDef := by
  rw [isPosDef_two_iff_forall_dotProduct_mulVec_pos, toMatrix_ofMatrix]
  exact fun x hx ↦ by simpa using hM.dotProduct_mulVec_pos hx

/-- For a symmetric order-2 cubic tensor `A`, `A.IsPosDef ↔ A.toMatrix.PosDef`. -/
theorem IsSymmetric.isPosDef_two_iff_posDef_toMatrix {A : CubicTensor 2 n ℝ}
    (hA : A.IsSymmetric) : A.IsPosDef ↔ A.toMatrix.PosDef := by
  rw [isPosDef_two_iff_forall_dotProduct_mulVec_pos, Matrix.posDef_iff_dotProduct_mulVec]
  simp [hA.isSymm_toMatrix]

end HierarchyClosure

/-! ### Section 3: Diagonalizable congruence, monotonicity, and Hessian positivity -/

section DiagonalizableMonotonicity
variable {m n : ℕ}

/-- Invertible all-mode congruence preserves and reflects positive definiteness. -/
theorem isPosDef_allModeMatrixProd_iff {A : CubicTensor m n ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0) :
    (A.allModeMatrixProd B).IsPosDef ↔ A.IsPosDef := by
  refine ⟨fun h y hy ↦ ?_, fun h x hx ↦ ?_⟩
  · have hBt_det : Bᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
    let x : Fin n → ℝ := Bᵀ⁻¹ *ᵥ y
    have hBtx : Bᵀ *ᵥ x = y := by
      simp only [x, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hBt_det), Matrix.one_mulVec]
    have hx : x ≠ 0 := fun hx0 ↦ by rw [hx0, Matrix.mulVec_zero] at hBtx; exact hy hBtx.symm
    have hpos := h x hx; rwa [homogForm_allModeMatrixProd, hBtx] at hpos
  · rw [homogForm_allModeMatrixProd]
    exact h (Bᵀ *ᵥ x) (fun h0 ↦ hx (mulVec_transpose_injective hB (by simpa using h0)))

/-- Even-order congruence-diagonal positive definiteness criterion (`Even m`, `0 < m`). -/
theorem isPosDef_allModeMatrixProd_diagonal_iff (he : Even m) (hm : 0 < m)
    {d : Fin n → ℝ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0) :
    ((diagonal (m := m) d).allModeMatrixProd B).IsPosDef ↔ ∀ i, 0 < d i := by
  rw [isPosDef_allModeMatrixProd_iff hB, isPosDef_diagonal_iff he hm]

/-- Exact sum decomposition of `(x - y) ⬝ᵥ (vecContract x - vecContract y)` for a
congruence-diagonal tensor `(diagonal d).allModeMatrixProd B`. -/
theorem dotProduct_sub_vecContract_sub_allModeMatrixProd_diagonal (hm : 0 < m)
    (d : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) :
    (x - y) ⬝ᵥ (((diagonal (m := m) d).allModeMatrixProd B).vecContract x -
        ((diagonal (m := m) d).allModeMatrixProd B).vecContract y) =
      ∑ i : Fin n, d i * ((Bᵀ *ᵥ x) i - (Bᵀ *ᵥ y) i) *
        ((Bᵀ *ᵥ x) i ^ (m - 1) - (Bᵀ *ᵥ y) i ^ (m - 1)) := by
  set u := Bᵀ *ᵥ x; set v := Bᵀ *ᵥ y
  rw [vecContract_allModeMatrixProd hm, vecContract_allModeMatrixProd hm, ← Matrix.mulVec_sub,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_sub]
  change (u - v) ⬝ᵥ ((diagonal (m := m) d).vecContract u - (diagonal (m := m) d).vecContract v) = _
  simp only [dotProduct, Pi.sub_apply, vecContract_diagonal hm]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Strict monotonicity of diagonalizable positive definite tensors**: for even `m ≥ 2`,
`A.IsDiagonalizable`, `A.IsPosDef`, and `x ≠ y`, `0 < (x - y) ⬝ᵥ (A.vecContract x -
A.vecContract y)`. -/
theorem IsDiagonalizable.dotProduct_sub_vecContract_sub_pos (he : Even m) (hm : 2 ≤ m)
    {A : CubicTensor m n ℝ} (hdiag : A.IsDiagonalizable) (hpd : A.IsPosDef)
    {x y : Fin n → ℝ} (hxy : x ≠ y) :
    0 < (x - y) ⬝ᵥ (A.vecContract x - A.vecContract y) := by
  have hm0 : 0 < m := by omega
  rcases hdiag with ⟨d, B, hB, rfl⟩
  have hd : ∀ i, 0 < d i := (isPosDef_allModeMatrixProd_diagonal_iff he hm0 hB).mp hpd
  have hodd : Odd (m - 1) := by rcases he with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  rw [dotProduct_sub_vecContract_sub_allModeMatrixProd_diagonal hm0 d B x y]
  have ⟨i₀, hi₀⟩ : ∃ i : Fin n, (Bᵀ *ᵥ x) i ≠ (Bᵀ *ᵥ y) i := by
    by_contra h; push Not at h; exact hxy (mulVec_transpose_injective hB (funext h))
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · rw [mul_assoc]; exact mul_nonneg (hd i).le (odd_sub_mul_pow_sub_nonneg hodd _ _)
  · rw [mul_assoc]; exact mul_pos (hd i₀) (odd_sub_mul_pow_sub_pos hodd hi₀)

/-- Weak monotonicity of diagonalizable positive definite tensors for even `m ≥ 2`. -/
theorem IsDiagonalizable.dotProduct_sub_vecContract_sub_nonneg (he : Even m) (hm : 2 ≤ m)
    {A : CubicTensor m n ℝ} (hdiag : A.IsDiagonalizable) (hpd : A.IsPosDef) (x y : Fin n → ℝ) :
    0 ≤ (x - y) ⬝ᵥ (A.vecContract x - A.vecContract y) := by
  by_cases hxy : x = y
  · subst hxy; simp
  · exact (hdiag.dotProduct_sub_vecContract_sub_pos he hm hpd hxy).le

/-- Injectivity of `A.vecContract` for even-order (`m ≥ 2`) diagonalizable `IsPosDef` tensors. -/
theorem IsDiagonalizable.vecContract_injective (he : Even m) (hm : 2 ≤ m)
    {A : CubicTensor m n ℝ} (hdiag : A.IsDiagonalizable) (hpd : A.IsPosDef) :
    Function.Injective A.vecContract := fun x y hxy ↦ by
  by_contra hne
  have hpos := hdiag.dotProduct_sub_vecContract_sub_pos he hm hpd hne
  rw [hxy, sub_self, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos

/-- For even `m ≥ 2` and nonnegative `d`, `((diagonal d).allModeMatrixProd B).matContract x` is
`Matrix.PosSemidef` for every `x : Fin n → ℝ`. -/
theorem posSemidef_matContract_allModeMatrixProd_diagonal (he : Even m) (hm : 2 ≤ m)
    {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) (B : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    (((diagonal (m := m) d).allModeMatrixProd B).matContract x).PosSemidef := by
  rw [matContract_allModeMatrixProd hm, matContract_diagonal hm]
  have he2 : Even (m - 2) := by rcases he with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  have hdiag : (Matrix.diagonal fun i ↦ d i * (Bᵀ *ᵥ x) i ^ (m - 2)).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]; exact fun i ↦ mul_nonneg (hd i) (he2.pow_nonneg _)
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hdiag.mul_mul_conjTranspose_same B

/-- For even `m ≥ 2`, `A.matContract x` is `Matrix.PosSemidef` at every `x` whenever `A` is
diagonalizable and positive definite. -/
theorem IsDiagonalizable.posSemidef_matContract (he : Even m) (hm : 2 ≤ m)
    {A : CubicTensor m n ℝ} (hdiag : A.IsDiagonalizable) (hpd : A.IsPosDef) (x : Fin n → ℝ) :
    (A.matContract x).PosSemidef := by
  rcases hdiag with ⟨d, B, hB, rfl⟩
  have hd : ∀ i, 0 < d i := (isPosDef_allModeMatrixProd_diagonal_iff he (by omega) hB).mp hpd
  exact posSemidef_matContract_allModeMatrixProd_diagonal he hm (fun i ↦ (hd i).le) B x

private lemma posDef_matContract_diag_prod_iff (hm : 2 ≤ m) {d : Fin n → ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0) (x : Fin n → ℝ) :
    (((diagonal (m := m) d).allModeMatrixProd B).matContract x).PosDef ↔
      ∀ i : Fin n, 0 < d i * (Bᵀ *ᵥ x) i ^ (m - 2) := by
  rw [matContract_allModeMatrixProd hm, matContract_diagonal hm]
  have hU : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hB)
  have hstar : Bᵀ = star B := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hstar, Matrix.IsUnit.posDef_star_right_conjugate_iff hU, Matrix.posDef_diagonal_iff]

/-- For order `m = 2`, invertible congruence of a positive diagonal yields an unconditionally
positive definite `matContract x`. -/
theorem posDef_matContract_allModeMatrixProd_diagonal_two {d : Fin n → ℝ} (hd : ∀ i, 0 < d i)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0) (x : Fin n → ℝ) :
    (((diagonal (m := 2) d).allModeMatrixProd B).matContract x).PosDef :=
  (posDef_matContract_diag_prod_iff (le_refl 2) hB x).mpr (by simpa using hd)

/-- Exact positive definiteness criterion for `matContract x` at even order `m ≥ 4`:
`(((diagonal d).allModeMatrixProd B).matContract x).PosDef ↔ ∀ i, (Bᵀ *ᵥ x) i ≠ 0`. -/
theorem posDef_matContract_allModeMatrixProd_diagonal_iff (he : Even m) (hm : 4 ≤ m)
    {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0)
    (x : Fin n → ℝ) :
    (((diagonal (m := m) d).allModeMatrixProd B).matContract x).PosDef ↔
      ∀ i : Fin n, (Bᵀ *ᵥ x) i ≠ 0 := by
  have he2 : Even (m - 2) := by rcases he with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  rw [posDef_matContract_diag_prod_iff (by omega) hB x]
  exact forall_congr' fun i ↦ by
    rw [mul_pos_iff_of_pos_left (hd i), even_pow_pos_iff he2 (by omega)]

/-- For `m = 2`, any diagonalizable positive definite tensor has `PosDef` `matContract x`. -/
theorem IsDiagonalizable.posDef_matContract_two {A : CubicTensor 2 n ℝ}
    (hdiag : A.IsDiagonalizable) (hpd : A.IsPosDef) (x : Fin n → ℝ) :
    (A.matContract x).PosDef := by
  rcases hdiag with ⟨d, B, hB, rfl⟩
  exact posDef_matContract_allModeMatrixProd_diagonal_two
    ((isPosDef_allModeMatrixProd_diagonal_iff (by decide) (by decide) hB).mp hpd) hB x

/-- Sharpness witness at `m = 4, n = 2`: `(identity 4 2).matContract ![0, 1]` fails `PosDef`. -/
theorem not_posDef_matContract_identity_four :
    ¬ ((identity 4 2 : CubicTensor 4 2 ℝ).matContract ![0, 1]).PosDef := by
  have hdiag : (identity 4 2 : CubicTensor 4 2 ℝ) =
      (diagonal (m := 4) fun _ ↦ (1 : ℝ)).allModeMatrixProd 1 := by
    rw [identity_def, allModeMatrixProd_one]
  rw [hdiag, posDef_matContract_allModeMatrixProd_diagonal_iff (by decide : Even 4) (le_refl 4)
    (fun _ ↦ zero_lt_one) (by simp)]
  push Not; exact ⟨0, by simp⟩

/-- At `m = 4, n = 2`, `(identity 4 2).matContract ![0, 1]` is `Matrix.PosSemidef`. -/
theorem posSemidef_matContract_identity_four :
    ((identity 4 2 : CubicTensor 4 2 ℝ).matContract ![0, 1]).PosSemidef :=
  isDiagonalizable_identity.posSemidef_matContract (by decide) (by decide)
    (isPosDef_identity (by decide) (by decide)) ![0, 1]

end DiagonalizableMonotonicity

/-! ### Section 4: Qi's $\ell_m$-sphere characterization (without symmetry) -/

section QiSphere
variable {m n : ℕ}

/-- The nonnegative unit $\ell_m$-sphere `{x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ^ m = 1}`. -/
def lpNonnegSphere (m n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i : Fin n, x i ^ m = 1}

theorem lpNonnegSphere_def (m n : ℕ) :
    lpNonnegSphere m n = {x | (∀ i, 0 ≤ x i) ∧ ∑ i : Fin n, x i ^ m = 1} := rfl

@[simp, grind =] theorem mem_lpNonnegSphere {x : Fin n → ℝ} :
    x ∈ lpNonnegSphere m n ↔ (∀ i, 0 ≤ x i) ∧ ∑ i : Fin n, x i ^ m = 1 := Iff.rfl

/-- In dimension `n = 0`, the nonnegative $\ell_m$-sphere is empty. -/
theorem lpNonnegSphere_zero_dim (m : ℕ) : lpNonnegSphere m 0 = ∅ := by
  ext x; simp [mem_lpNonnegSphere]

/-- Every point on `lpNonnegSphere m n` is nonzero when `0 < m`. -/
theorem ne_zero_of_mem_lpNonnegSphere (hm : 0 < m) {x : Fin n → ℝ}
    (hx : x ∈ lpNonnegSphere m n) : x ≠ 0 := fun hx0 ↦ by
  have hsum := hx.2; rw [hx0] at hsum; simp [zero_pow hm.ne'] at hsum

/-- Every coordinate of a point on `lpNonnegSphere m n` lies in `[0, 1]` when `0 < m`. -/
theorem le_one_of_mem_lpNonnegSphere (hm : 0 < m) {x : Fin n → ℝ}
    (hx : x ∈ lpNonnegSphere m n) (i : Fin n) : x i ≤ 1 := by
  have hpow : x i ^ m ≤ 1 :=
    (Finset.single_le_sum (fun j _ ↦ pow_nonneg (hx.1 j) m) (Finset.mem_univ i)).trans_eq hx.2
  by_contra hgt; push Not at hgt; linarith [one_lt_pow₀ hgt hm.ne']

/-- `lpNonnegSphere m n` is closed in `Fin n → ℝ`. -/
theorem isClosed_lpNonnegSphere (m n : ℕ) : IsClosed (lpNonnegSphere m n) := by
  have hset : lpNonnegSphere m n =
      (⋂ i : Fin n, {x : Fin n → ℝ | 0 ≤ x i}) ∩ {x : Fin n → ℝ | ∑ i : Fin n, x i ^ m = 1} := by
    ext x; simp [mem_lpNonnegSphere]
  rw [hset]
  exact IsClosed.inter (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i))
    (isClosed_eq (by fun_prop) continuous_const)

/-- `lpNonnegSphere m n` is compact when `0 < m`, being a closed subset of `[0, 1]^n`. -/
theorem isCompact_lpNonnegSphere (hm : 0 < m) (n : ℕ) : IsCompact (lpNonnegSphere m n) :=
  IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : Fin n ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (isClosed_lpNonnegSphere m n) fun _ hx i _ ↦ ⟨hx.1 i, le_one_of_mem_lpNonnegSphere hm hx i⟩

/-- `lpNonnegSphere m n` is nonempty whenever `0 < m` and `0 < n`. -/
theorem nonempty_lpNonnegSphere (hm : 0 < m) (hn : 0 < n) : (lpNonnegSphere m n).Nonempty := by
  refine ⟨Pi.single ⟨0, hn⟩ 1, single_one_nonneg ⟨0, hn⟩, ?_⟩
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj, zero_pow hm.ne']
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Positive $\ell_m$-rescaling onto `lpNonnegSphere m n` when `0 < m`. -/
theorem exists_pos_smul_mem_lpNonnegSphere (hm : 0 < m) {x : Fin n → ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hx : x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ r ^ m * (∑ i : Fin n, x i ^ m) = 1 ∧ r • x ∈ lpNonnegSphere m n := by
  obtain ⟨i₀, hi₀⟩ := exists_coord_ne_zero hx
  set s : ℝ := ∑ i : Fin n, x i ^ m
  have hs : 0 < s := Finset.sum_pos' (fun i _ ↦ pow_nonneg (hx0 i) m)
    ⟨i₀, Finset.mem_univ i₀, pow_pos (lt_of_le_of_ne (hx0 i₀) hi₀.symm) m⟩
  let r : ℝ := (s ^ ((m : ℝ)⁻¹))⁻¹
  have hr : 0 < r := inv_pos.mpr (Real.rpow_pos_of_pos hs _)
  have hrm : r ^ m = s⁻¹ := by
    rw [show r = (s ^ ((m : ℝ)⁻¹))⁻¹ from rfl, inv_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul hs.le, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), Real.rpow_one]
  have hrm_s : r ^ m * s = 1 := by rw [hrm, inv_mul_cancel₀ hs.ne']
  refine ⟨r, hr, hrm_s, fun i ↦ mul_nonneg hr.le (hx0 i), ?_⟩
  simpa only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, s] using hrm_s

/-- The image of `lpNonnegSphere m n` under `A.homogForm` is bounded below when `0 < m`. -/
theorem bddBelow_homogForm_image_lpNonnegSphere (hm : 0 < m) (A : CubicTensor m n ℝ) :
    BddBelow (A.homogForm '' lpNonnegSphere m n) :=
  ((isCompact_lpNonnegSphere hm n).image (continuous_homogForm A)).bddBelow

/-- For `0 < m` and `0 < n`, `A.homogForm` attains its minimum on `lpNonnegSphere m n`. -/
theorem exists_isMinOn_lpNonnegSphere (hm : 0 < m) (hn : 0 < n) (A : CubicTensor m n ℝ) :
    ∃ x ∈ lpNonnegSphere m n, IsMinOn A.homogForm (lpNonnegSphere m n) x :=
  (isCompact_lpNonnegSphere hm n).exists_isMinOn (nonempty_lpNonnegSphere hm hn)
    (continuous_homogForm A).continuousOn

private lemma exists_sInf_eq_homogForm_lpNonnegSphere (hm : 0 < m) (hn : 0 < n)
    (A : CubicTensor m n ℝ) :
    ∃ x₀ ∈ lpNonnegSphere m n, IsMinOn A.homogForm (lpNonnegSphere m n) x₀ ∧
      sInf (A.homogForm '' lpNonnegSphere m n) = A.homogForm x₀ := by
  obtain ⟨x₀, hx₀, hmin⟩ := exists_isMinOn_lpNonnegSphere hm hn A
  have hleast : IsLeast (A.homogForm '' lpNonnegSphere m n) (A.homogForm x₀) :=
    ⟨⟨x₀, hx₀, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩
  exact ⟨x₀, hx₀, hmin, hleast.csInf_eq⟩

/-- **Qi's $\ell_m$-sphere criterion for copositivity** (without symmetry, `0 < m`). -/
theorem isCopositive_iff_forall_lpNonnegSphere_nonneg (hm : 0 < m) (A : CubicTensor m n ℝ) :
    A.IsCopositive ↔ ∀ x ∈ lpNonnegSphere m n, 0 ≤ A.homogForm x := by
  refine ⟨fun h x hx ↦ h x hx.1, fun h x hx0 ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx; rw [homogForm_zero hm A]
  · obtain ⟨r, hr, _, hrx⟩ := exists_pos_smul_mem_lpNonnegSphere hm hx0 hx
    have hnonneg := h (r • x) hrx; rw [homogForm_smul] at hnonneg
    exact nonneg_of_mul_nonneg_right hnonneg (pow_pos hr m)

/-- **Qi's $\ell_m$-sphere criterion for strict copositivity** (without symmetry, `0 < m`). -/
theorem isStrictlyCopositive_iff_forall_lpNonnegSphere_pos (hm : 0 < m)
    (A : CubicTensor m n ℝ) :
    A.IsStrictlyCopositive ↔ ∀ x ∈ lpNonnegSphere m n, 0 < A.homogForm x := by
  refine ⟨fun h x hx ↦ h x hx.1 (ne_zero_of_mem_lpNonnegSphere hm hx), fun h x hx0 hx ↦ ?_⟩
  obtain ⟨r, hr, _, hrx⟩ := exists_pos_smul_mem_lpNonnegSphere hm hx0 hx
  have hpos := h (r • x) hrx; rw [homogForm_smul] at hpos
  exact pos_of_mul_pos_right hpos (pow_nonneg hr.le m)

/-- **Infimum criterion for copositivity** (`0 < m`, `0 < n` guarding `sInf ∅ = 0`). -/
theorem isCopositive_iff_sInf_lpNonnegSphere_nonneg (hm : 0 < m) (hn : 0 < n)
    (A : CubicTensor m n ℝ) :
    A.IsCopositive ↔ 0 ≤ sInf (A.homogForm '' lpNonnegSphere m n) := by
  obtain ⟨x₀, hx₀, hmin, hsInf⟩ := exists_sInf_eq_homogForm_lpNonnegSphere hm hn A
  rw [hsInf, isCopositive_iff_forall_lpNonnegSphere_nonneg hm]
  exact ⟨fun h ↦ h x₀ hx₀, fun h y hy ↦ h.trans (hmin hy)⟩

/-- **Infimum criterion for strict copositivity** (`0 < m`, `0 < n` guarding `sInf ∅ = 0`). -/
theorem isStrictlyCopositive_iff_sInf_lpNonnegSphere_pos (hm : 0 < m) (hn : 0 < n)
    (A : CubicTensor m n ℝ) :
    A.IsStrictlyCopositive ↔ 0 < sInf (A.homogForm '' lpNonnegSphere m n) := by
  obtain ⟨x₀, hx₀, hmin, hsInf⟩ := exists_sInf_eq_homogForm_lpNonnegSphere hm hn A
  rw [hsInf, isStrictlyCopositive_iff_forall_lpNonnegSphere_pos hm]
  exact ⟨fun h ↦ h x₀ hx₀, fun h y hy ↦ lt_of_lt_of_le h (hmin hy)⟩

/-- Uniform $\ell_m$-coercivity bound: for strictly copositive `A` and `0 < m`, there exists
`δ > 0` with `δ * ∑ i, x i ^ m ≤ A.homogForm x` for every nonnegative `x`. -/
theorem exists_pos_mul_sum_pow_le_homogForm (hm : 0 < m) {A : CubicTensor m n ℝ}
    (hA : A.IsStrictlyCopositive) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) →
      δ * (∑ i : Fin n, x i ^ m) ≤ A.homogForm x := by
  by_cases hn : 0 < n
  · set δ := sInf (A.homogForm '' lpNonnegSphere m n)
    refine ⟨δ, (isStrictlyCopositive_iff_sInf_lpNonnegSphere_pos hm hn A).mp hA, fun x hx0 ↦ ?_⟩
    by_cases hx : x = 0
    · subst hx; rw [homogForm_zero hm A]; simp [zero_pow hm.ne']
    · obtain ⟨r, hr, hrms, hrx⟩ := exists_pos_smul_mem_lpNonnegSphere hm hx0 hx
      have hle : δ ≤ A.homogForm (r • x) :=
        csInf_le (bddBelow_homogForm_image_lpNonnegSphere hm A) ⟨r • x, hrx, rfl⟩
      rw [homogForm_smul] at hle
      exact le_of_mul_le_mul_left (by
        calc r ^ m * (δ * ∑ i, x i ^ m) = δ * (r ^ m * ∑ i, x i ^ m) := by ring
          _ = δ := by rw [hrms, mul_one]
          _ ≤ r ^ m * A.homogForm x := hle) (pow_pos hr m)
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn; subst hn0
    exact ⟨1, zero_lt_one, fun x _ ↦ by
      rw [show x = 0 from funext fun i ↦ Fin.elim0 i, homogForm_zero hm A]; simp⟩

end QiSphere

/-! ### Section 5: Non-vacuity and sharpness witnesses on `Fin 2` -/

section Witnesses

/-- Symmetric order-2, dimension-2 tensor `[[1, 2], [2, 1]]`: strictly copositive and symmetric,
yet neither positive definite nor a P-tensor. -/
def strictlyCoposWitness : CubicTensor 2 2 ℝ := ofMatrix (Matrix.of ![![1, 2], ![2, 1]])

theorem strictlyCoposWitness_def :
    strictlyCoposWitness = ofMatrix (Matrix.of ![![1, 2], ![2, 1]]) := rfl

@[simp, grind =] theorem strictlyCoposWitness_apply (idx : Fin 2 → Fin 2) :
    strictlyCoposWitness idx = (![![(1 : ℝ), 2], ![2, 1]]) (idx 0) (idx 1) := rfl

/-- Explicit quadratic form of `strictlyCoposWitness`: `x 0 ^ 2 + 4 * x 0 * x 1 + x 1 ^ 2`. -/
theorem homogForm_strictlyCoposWitness (x : Fin 2 → ℝ) :
    strictlyCoposWitness.homogForm x = x 0 ^ 2 + 4 * x 0 * x 1 + x 1 ^ 2 := by
  rw [homogForm_two_eq_dotProduct_mulVec, strictlyCoposWitness_def, toMatrix_ofMatrix]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- `strictlyCoposWitness` is symmetric. -/
theorem isSymmetric_strictlyCoposWitness : strictlyCoposWitness.IsSymmetric := by
  rw [strictlyCoposWitness_def, isSymmetric_ofMatrix_iff]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `strictlyCoposWitness` is strictly copositive. -/
theorem isStrictlyCopositive_strictlyCoposWitness :
    strictlyCoposWitness.IsStrictlyCopositive := fun x hx0 hx ↦ by
  rw [homogForm_strictlyCoposWitness]
  have hcross : 0 ≤ 4 * x 0 * x 1 := mul_nonneg (mul_nonneg (by norm_num) (hx0 0)) (hx0 1)
  have hsq : 0 < x 0 ^ 2 + x 1 ^ 2 := by
    by_cases h0 : x 0 = 0
    · have h1 : x 1 ≠ 0 := fun h1 ↦ hx (funext fun i ↦ by fin_cases i <;> assumption)
      rw [h0]; positivity
    · positivity
  linarith

/-- `strictlyCoposWitness` is not positive definite (at `![1, -1]`, giving `-2`). -/
theorem not_isPosDef_strictlyCoposWitness : ¬ strictlyCoposWitness.IsPosDef := fun h ↦ by
  have hne : (![(1 : ℝ), -1] : Fin 2 → ℝ) ≠ 0 := fun e ↦ by
    have h0 := congrFun e 0; norm_num at h0
  have hpos := h ![1, -1] hne; rw [homogForm_strictlyCoposWitness] at hpos; norm_num at hpos

/-- `strictlyCoposWitness` is not a P-tensor (`det = -3 ≤ 0`). -/
theorem not_isPTensor_strictlyCoposWitness : ¬ strictlyCoposWitness.IsPTensor := by
  rw [isPTensor_two_iff_isPMatrix, strictlyCoposWitness_def, toMatrix_ofMatrix]
  intro hP; have hdet := hP.det_pos; rw [Matrix.det_fin_two] at hdet; norm_num at hdet

/-- Diagonal order-2, dimension-2 tensor `diagonal ![1, 0]`: copositive yet not strictly
copositive. -/
def coposNonStrictWitness : CubicTensor 2 2 ℝ := diagonal (m := 2) ![1, 0]

theorem coposNonStrictWitness_def : coposNonStrictWitness = diagonal (m := 2) ![1, 0] := rfl

@[simp, grind =] theorem coposNonStrictWitness_apply (idx : Fin 2 → Fin 2) :
    coposNonStrictWitness idx =
      if ∀ k : Fin 2, idx k = idx 0 then (![(1 : ℝ), 0]) (idx 0) else 0 := by
  rw [coposNonStrictWitness_def, diagonal_apply]; simp

/-- `coposNonStrictWitness` is copositive. -/
theorem isCopositive_coposNonStrictWitness : coposNonStrictWitness.IsCopositive := by
  rw [coposNonStrictWitness_def, isCopositive_diagonal_iff (by decide)]
  intro i; fin_cases i <;> norm_num

/-- `coposNonStrictWitness` is not strictly copositive. -/
theorem not_isStrictlyCopositive_coposNonStrictWitness :
    ¬ coposNonStrictWitness.IsStrictlyCopositive := by
  rw [coposNonStrictWitness_def, isStrictlyCopositive_diagonal_iff (by decide)]
  push Not; exact ⟨1, by norm_num⟩

/-- Non-symmetric order-2, dimension-2 tensor `[[1, -3], [0, 1]]`: a P-tensor that is neither
copositive nor diagonalizable. -/
def pTensorNonCoposWitness : CubicTensor 2 2 ℝ := ofMatrix (Matrix.of ![![1, -3], ![0, 1]])

theorem pTensorNonCoposWitness_def :
    pTensorNonCoposWitness = ofMatrix (Matrix.of ![![1, -3], ![0, 1]]) := rfl

@[simp, grind =] theorem pTensorNonCoposWitness_apply (idx : Fin 2 → Fin 2) :
    pTensorNonCoposWitness idx = (![![(1 : ℝ), -3], ![0, 1]]) (idx 0) (idx 1) := rfl

/-- `pTensorNonCoposWitness` is a P-tensor. -/
theorem isPTensor_pTensorNonCoposWitness : pTensorNonCoposWitness.IsPTensor := by
  rw [isPTensor_iff]; intro x hx
  simp_rw [vecContract_two_eq_mulVec, pTensorNonCoposWitness_def, toMatrix_ofMatrix]
  by_cases h1 : x 1 = 0
  · have h0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i <;> assumption)
    exact ⟨0, by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h1, h0]⟩
  · exact ⟨1, by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h1]⟩

/-- `pTensorNonCoposWitness` is not copositive (at `![1, 1]`, giving `-1`). -/
theorem not_isCopositive_pTensorNonCoposWitness :
    ¬ pTensorNonCoposWitness.IsCopositive := fun h ↦ by
  have h0 := h ![1, 1] (fun i ↦ by fin_cases i <;> norm_num)
  rw [homogForm_two_eq_dotProduct_mulVec, pTensorNonCoposWitness_def, toMatrix_ofMatrix] at h0
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0; norm_num at h0

/-- `pTensorNonCoposWitness` is not symmetric, hence not diagonalizable. -/
theorem not_isDiagonalizable_pTensorNonCoposWitness :
    ¬ pTensorNonCoposWitness.IsDiagonalizable := fun h ↦ by
  have hsymm := h.isSymmetric
  rw [pTensorNonCoposWitness_def, isSymmetric_ofMatrix_iff] at hsymm
  have h01 := congr_fun₂ hsymm 0 1; norm_num at h01

/-- Positive non-vacuity witness for `IsPosDef` on `CubicTensor 2 2 ℝ`. -/
theorem exists_isPosDef_two : ∃ A : CubicTensor 2 2 ℝ, A.IsPosDef :=
  ⟨identity 2 2, isPosDef_identity (by decide) (by decide)⟩

/-- Negative witness for `IsPosDef` on `CubicTensor 2 2 ℝ`. -/
theorem exists_not_isPosDef_two : ∃ A : CubicTensor 2 2 ℝ, ¬ A.IsPosDef :=
  ⟨strictlyCoposWitness, not_isPosDef_strictlyCoposWitness⟩

/-- Positive non-vacuity witness for `IsCopositive` on `CubicTensor 2 2 ℝ`. -/
theorem exists_isCopositive_two : ∃ A : CubicTensor 2 2 ℝ, A.IsCopositive :=
  ⟨identity 2 2, isCopositive_identity (by decide)⟩

/-- Negative witness for `IsCopositive` on `CubicTensor 2 2 ℝ`. -/
theorem exists_not_isCopositive_two : ∃ A : CubicTensor 2 2 ℝ, ¬ A.IsCopositive :=
  ⟨pTensorNonCoposWitness, not_isCopositive_pTensorNonCoposWitness⟩

/-- Positive non-vacuity witness for `IsStrictlyCopositive` on `CubicTensor 2 2 ℝ`. -/
theorem exists_isStrictlyCopositive_two : ∃ A : CubicTensor 2 2 ℝ, A.IsStrictlyCopositive :=
  ⟨strictlyCoposWitness, isStrictlyCopositive_strictlyCoposWitness⟩

/-- Negative witness for `IsStrictlyCopositive` on `CubicTensor 2 2 ℝ`. -/
theorem exists_not_isStrictlyCopositive_two :
    ∃ A : CubicTensor 2 2 ℝ, ¬ A.IsStrictlyCopositive :=
  ⟨coposNonStrictWitness, not_isStrictlyCopositive_coposNonStrictWitness⟩

/-- Positive non-vacuity witness for `IsPTensor` on `CubicTensor 2 2 ℝ`. -/
theorem exists_isPTensor_two : ∃ A : CubicTensor 2 2 ℝ, A.IsPTensor :=
  ⟨pTensorNonCoposWitness, isPTensor_pTensorNonCoposWitness⟩

/-- Negative witness for `IsPTensor` on `CubicTensor 2 2 ℝ`. -/
theorem exists_not_isPTensor_two : ∃ A : CubicTensor 2 2 ℝ, ¬ A.IsPTensor :=
  ⟨strictlyCoposWitness, not_isPTensor_strictlyCoposWitness⟩

/-- Positive non-vacuity witness for `IsDiagonalizable` on `CubicTensor 2 2 ℝ`. -/
theorem exists_isDiagonalizable_two : ∃ A : CubicTensor 2 2 ℝ, A.IsDiagonalizable :=
  ⟨identity 2 2, isDiagonalizable_identity⟩

/-- Negative witness for `IsDiagonalizable` on `CubicTensor 2 2 ℝ`. -/
theorem exists_not_isDiagonalizable_two : ∃ A : CubicTensor 2 2 ℝ, ¬ A.IsDiagonalizable :=
  ⟨nonSymmWitness, fun h ↦ not_isSymmetric_nonSymmWitness h.isSymmetric⟩

/-- Strict separation: symmetric and strictly copositive, yet neither `IsPosDef` nor
`IsPTensor`. -/
theorem exists_isStrictlyCopositive_not_isPosDef_two :
    ∃ A : CubicTensor 2 2 ℝ,
      A.IsSymmetric ∧ A.IsStrictlyCopositive ∧ ¬ A.IsPosDef ∧ ¬ A.IsPTensor :=
  ⟨strictlyCoposWitness, isSymmetric_strictlyCoposWitness,
    isStrictlyCopositive_strictlyCoposWitness, not_isPosDef_strictlyCoposWitness,
    not_isPTensor_strictlyCoposWitness⟩

/-- Strict separation: copositive yet not strictly copositive. -/
theorem exists_isCopositive_not_isStrictlyCopositive_two :
    ∃ A : CubicTensor 2 2 ℝ, A.IsCopositive ∧ ¬ A.IsStrictlyCopositive :=
  ⟨coposNonStrictWitness, isCopositive_coposNonStrictWitness,
    not_isStrictlyCopositive_coposNonStrictWitness⟩

/-- Strict separation: a P-tensor that is neither copositive nor diagonalizable. -/
theorem exists_isPTensor_not_isCopositive_two :
    ∃ A : CubicTensor 2 2 ℝ,
      A.IsPTensor ∧ ¬ A.IsCopositive ∧ ¬ A.IsDiagonalizable :=
  ⟨pTensorNonCoposWitness, isPTensor_pTensorNonCoposWitness,
    not_isCopositive_pTensorNonCoposWitness, not_isDiagonalizable_pTensorNonCoposWitness⟩

/-- Quartic positive-definite witness (`identity 4 2`): diagonalizable and positive definite,
yet its Hessian contraction at `![0, 1]` is `PosSemidef` and not `PosDef`. -/
theorem exists_isPosDef_quartic_not_posDef_matContract :
    ∃ (A : CubicTensor 4 2 ℝ) (x : Fin 2 → ℝ),
      A.IsDiagonalizable ∧ A.IsPosDef ∧ (A.matContract x).PosSemidef ∧
        ¬ (A.matContract x).PosDef :=
  ⟨identity 4 2, ![0, 1], isDiagonalizable_identity,
    isPosDef_identity (by decide) (by decide), posSemidef_matContract_identity_four,
    not_posDef_matContract_identity_four⟩

/-- Odd-order witness (`identity 3 2`): strictly copositive yet not positive definite. -/
theorem exists_isStrictlyCopositive_odd_not_isPosDef :
    ∃ A : CubicTensor 3 2 ℝ, A.IsStrictlyCopositive ∧ ¬ A.IsPosDef :=
  ⟨identity 3 2, isStrictlyCopositive_identity (by decide),
    not_isPosDef_of_odd (by decide) (by decide) _⟩

end Witnesses

end CubicTensor

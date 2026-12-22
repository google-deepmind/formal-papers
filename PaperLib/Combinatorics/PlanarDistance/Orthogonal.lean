module

public import PaperLib.Combinatorics.PlanarDistance.Circle
public import Mathlib.LinearAlgebra.UnitaryGroup

import TauCeti.FieldTheory.Finite.Card
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Planar Orthogonal Groups, Rotations, Reflections, and Isotropic Fibers

This module develops explicit matrix theory and finite-field counting for the `2 × 2` orthogonal
group `Matrix.orthogonalGroup (Fin 2) R` in connection with `PlanarDistance.planarNormSq` and
`PlanarDistance.planarCircle`.

## Main declarations

- **2×2 rotation and reflection matrices** (`CommRing` / `IsDomain`):
  - `PlanarDistance.rotMatrix`, `PlanarDistance.reflMatrix`: explicit `2 × 2` rotation and
    reflection matrices over a commutative ring, with `_def`, entry `@[simp, grind =]` lemmas,
    determinants (`det_rotMatrix`, `det_reflMatrix`), orthogonal-group membership characterizations
    (`rotMatrix_mem_orthogonalGroup_iff`, `reflMatrix_mem_orthogonalGroup_iff`), and quadratic-form
    scaling (`mulVec_rotMatrix_dotProduct_self`, `mulVec_reflMatrix_dotProduct_self`).
  - `PlanarDistance.dotProduct_self_eq_planarNormSq`,
    `PlanarDistance.planarNormSq_finTwoArrowEquiv`: bridges between `v ⬝ᵥ v` on `Fin 2 → R`,
    `finTwoArrowEquiv R`, and `PlanarDistance.planarNormSq`.
  - `PlanarDistance.eq_rotMatrix_or_reflMatrix_of_mem_orthogonalGroup`,
    `PlanarDistance.rotMatrix_ne_reflMatrix_of_norm_eq_one`,
    `PlanarDistance.orthogonalGroupFinTwoEquiv`: complete classification of `2 × 2` orthogonal
    matrices over an integral domain and explicit bijection onto
    `Bool × {p : R × R // planarNormSq p = 1}` when `2 ≠ 0`.
  - `PlanarDistance.instDecidablePredMemOrthogonalGroup`: decidable membership in
    `Matrix.orthogonalGroup n R` when `[DecidableEq R]`, enabling `Fintype` and `Finset.univ`.
- **Finite-field orthogonal group cardinality and mod-4 criterion**:
  - `PlanarDistance.natCard_orthogonalGroup_fin_two_eq`,
    `PlanarDistance.card_orthogonalGroup_fin_two_eq`: exact formula
    `|O(2, F)| = 2 * (|F| - quadraticChar F (-1))` in odd characteristic.
  - `PlanarDistance.ringChar_ne_two_of_not_isSquare_neg_one`,
    `PlanarDistance.natCard_orthogonalGroup_fin_two_of_not_isSquare_neg_one`,
    `PlanarDistance.card_orthogonalGroup_fin_two_of_not_isSquare_neg_one`: cardinality
    `2 * (|F| + 1)` whenever `-1` is not a square in `F`.
  - `PlanarDistance.ringChar_ne_two_of_card_mod_four_eq_three`,
    `PlanarDistance.not_isSquare_neg_one_of_card_mod_four_eq_three`,
    `PlanarDistance.natCard_orthogonalGroup_fin_two_of_mod_four_eq_three`,
    `PlanarDistance.card_orthogonalGroup_fin_two_of_mod_four_eq_three`: order-4 unit proof that
    `|F| ≡ 3 (mod 4)` implies `-1` is a nonsquare and `|O(2, F)| = 2 * (|F| + 1)`.
- **Sums of two squares and non-isotropic two-element fibers**:
  - `PlanarDistance.exists_sq_add_sq_eq`: every element of a finite field is a sum of two squares.
  - `PlanarDistance.orthogonalGroup_mulVec_eq_iff`,
    `PlanarDistance.natCard_orthogonalGroup_mulVec_eq`,
    `PlanarDistance.card_filter_orthogonalGroup_mulVec_eq`: over a field of characteristic `≠ 2`,
    for non-isotropic vectors `v, w : Fin 2 → F` with `v ⬝ᵥ v = w ⬝ᵥ w ≠ 0`, the fiber
    `{θ ∈ O(2, F) | θ *ᵥ v = w}` consists of exactly two distinct matrices (one rotation and one
    reflection).
- **Concrete witnesses on `ZMod 3` and `ZMod 5`**:
  - `PlanarDistance.card_orthogonalGroup_fin_two_zmod_three`,
    `PlanarDistance.card_orthogonalGroup_fin_two_zmod_five`,
    `PlanarDistance.natCard_orthogonalGroup_mulVec_zmod_three`,
    `PlanarDistance.not_exists_orthogonalGroup_mulVec_of_dotProduct_ne_zmod_three`.

## References

* Will Burstein, *Group Action Approaches in Erdos Quotient Set Problem*, arXiv:2402.17141
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace PlanarDistance

open scoped Matrix

/-! ### Decidable membership in `Matrix.orthogonalGroup` -/

/-- Membership in `Matrix.orthogonalGroup n R` is decidable whenever equality in `R` is
decidable. -/
instance instDecidablePredMemOrthogonalGroup {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [DecidableEq R] :
    DecidablePred (· ∈ Matrix.orthogonalGroup n R) :=
  fun A ↦ decidable_of_iff (A * Aᵀ = 1) (Matrix.mem_orthogonalGroup_iff n R).symm

/-! ### Bridges between `Fin 2 → R` dot products and `planarNormSq` -/

section DotProductBridge

variable {R : Type*} [CommSemiring R]

/-- The dot product of `v : Fin 2 → R` with itself equals `planarNormSq (v 0, v 1)`. -/
theorem dotProduct_self_eq_planarNormSq (v : Fin 2 → R) :
    v ⬝ᵥ v = planarNormSq (v 0, v 1) := by
  simp [dotProduct, Fin.sum_univ_two, planarNormSq_apply, sq]

/-- Evaluating `planarNormSq` on `finTwoArrowEquiv R v` recovers `v ⬝ᵥ v`. -/
theorem planarNormSq_finTwoArrowEquiv (v : Fin 2 → R) :
    planarNormSq (finTwoArrowEquiv R v) = v ⬝ᵥ v := by
  rw [dotProduct_self_eq_planarNormSq]
  rfl

end DotProductBridge

/-! ### 2×2 rotation and reflection matrices -/

section RotReflMatrices

variable {R : Type*} [CommRing R]

/-- The `2 × 2` rotation-type matrix `[[a, -b], [b, a]]` over a commutative ring `R`. -/
def rotMatrix (a b : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a
    | 0, 1 => -b
    | 1, 0 => b
    | 1, 1 => a

/-- The `2 × 2` reflection-type matrix `[[a, b], [b, -a]]` over a commutative ring `R`. -/
def reflMatrix (a b : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => b
    | 1, 1 => -a

/-- Definitional equation for `rotMatrix`. -/
theorem rotMatrix_def (a b : R) :
    rotMatrix a b =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => a
        | 0, 1 => -b
        | 1, 0 => b
        | 1, 1 => a := rfl

/-- Definitional equation for `reflMatrix`. -/
theorem reflMatrix_def (a b : R) :
    reflMatrix a b =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => a
        | 0, 1 => b
        | 1, 0 => b
        | 1, 1 => -a := rfl

/-- Entry evaluation for `rotMatrix`. -/
theorem rotMatrix_apply (a b : R) (i j : Fin 2) :
    rotMatrix a b i j =
      match i, j with
        | 0, 0 => a
        | 0, 1 => -b
        | 1, 0 => b
        | 1, 1 => a := rfl

/-- Entry evaluation for `reflMatrix`. -/
theorem reflMatrix_apply (a b : R) (i j : Fin 2) :
    reflMatrix a b i j =
      match i, j with
        | 0, 0 => a
        | 0, 1 => b
        | 1, 0 => b
        | 1, 1 => -a := rfl

/-- `(0, 0)`-entry of `rotMatrix a b`. -/
@[simp, grind =]
theorem rotMatrix_zero_zero (a b : R) : rotMatrix a b 0 0 = a := rfl

/-- `(0, 1)`-entry of `rotMatrix a b`. -/
@[simp, grind =]
theorem rotMatrix_zero_one (a b : R) : rotMatrix a b 0 1 = -b := rfl

/-- `(1, 0)`-entry of `rotMatrix a b`. -/
@[simp, grind =]
theorem rotMatrix_one_zero (a b : R) : rotMatrix a b 1 0 = b := rfl

/-- `(1, 1)`-entry of `rotMatrix a b`. -/
@[simp, grind =]
theorem rotMatrix_one_one (a b : R) : rotMatrix a b 1 1 = a := rfl

/-- `(0, 0)`-entry of `reflMatrix a b`. -/
@[simp, grind =]
theorem reflMatrix_zero_zero (a b : R) : reflMatrix a b 0 0 = a := rfl

/-- `(0, 1)`-entry of `reflMatrix a b`. -/
@[simp, grind =]
theorem reflMatrix_zero_one (a b : R) : reflMatrix a b 0 1 = b := rfl

/-- `(1, 0)`-entry of `reflMatrix a b`. -/
@[simp, grind =]
theorem reflMatrix_one_zero (a b : R) : reflMatrix a b 1 0 = b := rfl

/-- `(1, 1)`-entry of `reflMatrix a b`. -/
@[simp, grind =]
theorem reflMatrix_one_one (a b : R) : reflMatrix a b 1 1 = -a := rfl

/-- Determinant of `rotMatrix a b`. -/
@[simp]
theorem det_rotMatrix (a b : R) : (rotMatrix a b).det = a ^ 2 + b ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [rotMatrix_zero_zero, rotMatrix_one_one, rotMatrix_zero_one, rotMatrix_one_zero]
  ring

/-- Determinant of `reflMatrix a b`. -/
@[simp]
theorem det_reflMatrix (a b : R) : (reflMatrix a b).det = -(a ^ 2 + b ^ 2) := by
  rw [Matrix.det_fin_two]
  simp only [reflMatrix_zero_zero, reflMatrix_one_one, reflMatrix_zero_one, reflMatrix_one_zero]
  ring

/-- `rotMatrix a b` is orthogonal if and only if `a ^ 2 + b ^ 2 = 1`. -/
@[simp, grind =]
theorem rotMatrix_mem_orthogonalGroup_iff (a b : R) :
    rotMatrix a b ∈ Matrix.orthogonalGroup (Fin 2) R ↔ a ^ 2 + b ^ 2 = 1 := by
  rw [Matrix.mem_orthogonalGroup_iff, ← Matrix.ext_iff]
  constructor
  · intro h
    have h00 := h 0 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      rotMatrix_zero_zero, rotMatrix_zero_one, Matrix.one_apply_eq] at h00
    linear_combination h00
  · intro hab i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hab
    · ring
    · ring
    · linear_combination hab

/-- `reflMatrix a b` is orthogonal if and only if `a ^ 2 + b ^ 2 = 1`. -/
@[simp, grind =]
theorem reflMatrix_mem_orthogonalGroup_iff (a b : R) :
    reflMatrix a b ∈ Matrix.orthogonalGroup (Fin 2) R ↔ a ^ 2 + b ^ 2 = 1 := by
  rw [Matrix.mem_orthogonalGroup_iff, ← Matrix.ext_iff]
  constructor
  · intro h
    have h00 := h 0 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      reflMatrix_zero_zero, reflMatrix_zero_one, Matrix.one_apply_eq] at h00
    linear_combination h00
  · intro hab i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hab
    · ring
    · ring
    · linear_combination hab

/-- Action of `rotMatrix a b` scales `v ⬝ᵥ v` by `a ^ 2 + b ^ 2`. -/
theorem mulVec_rotMatrix_dotProduct_self (a b : R) (v : Fin 2 → R) :
    (rotMatrix a b *ᵥ v) ⬝ᵥ (rotMatrix a b *ᵥ v) = (a ^ 2 + b ^ 2) * (v ⬝ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, rotMatrix_zero_zero,
    rotMatrix_zero_one, rotMatrix_one_zero, rotMatrix_one_one]
  ring

/-- Action of `reflMatrix a b` scales `v ⬝ᵥ v` by `a ^ 2 + b ^ 2`. -/
theorem mulVec_reflMatrix_dotProduct_self (a b : R) (v : Fin 2 → R) :
    (reflMatrix a b *ᵥ v) ⬝ᵥ (reflMatrix a b *ᵥ v) = (a ^ 2 + b ^ 2) * (v ⬝ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, reflMatrix_zero_zero,
    reflMatrix_zero_one, reflMatrix_one_zero, reflMatrix_one_one]
  ring

/-- When `(2 : R) ≠ 0`, an orthogonal `rotMatrix` and an orthogonal `reflMatrix` are never equal. -/
theorem rotMatrix_ne_reflMatrix_of_norm_eq_one (h2 : (2 : R) ≠ 0) {a₁ b₁ a₂ b₂ : R}
    (h₁ : a₁ ^ 2 + b₁ ^ 2 = 1) (h₂ : a₂ ^ 2 + b₂ ^ 2 = 1) :
    rotMatrix a₁ b₁ ≠ reflMatrix a₂ b₂ := by
  intro heq
  have hdet := congrArg Matrix.det heq
  rw [det_rotMatrix, det_reflMatrix, h₁, h₂] at hdet
  exact h2 (by linear_combination hdet)

end RotReflMatrices

/-! ### Classification of `2 × 2` orthogonal matrices over an integral domain -/

section Classification

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Over an integral domain `R`, every `M ∈ Matrix.orthogonalGroup (Fin 2) R` is either a
rotation matrix `rotMatrix (M 0 0) (M 1 0)` of determinant `1` or a reflection matrix
`reflMatrix (M 0 0) (M 1 0)` of determinant `-1`. -/
theorem eq_rotMatrix_or_reflMatrix_of_mem_orthogonalGroup {M : Matrix (Fin 2) (Fin 2) R}
    (hM : M ∈ Matrix.orthogonalGroup (Fin 2) R) :
    (M.det = 1 ∧ M = rotMatrix (M 0 0) (M 1 0)) ∨
      (M.det = -1 ∧ M = reflMatrix (M 0 0) (M 1 0)) := by
  set a := M 0 0
  set b := M 1 0
  set c := M 0 1
  set d := M 1 1
  set ε := M.det
  have hMMt := (Matrix.mem_orthogonalGroup_iff (Fin 2) R).mp hM
  have hMtM := (Matrix.mem_orthogonalGroup_iff' (Fin 2) R).mp hM
  have h00_r : a ^ 2 + c ^ 2 = 1 := by
    have h := congrFun (congrFun hMMt 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, sq, a, c] using h
  have h01_r : a * b + c * d = 0 := by
    have h := congrFun (congrFun hMMt 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d] using h
  have h00_c : a ^ 2 + b ^ 2 = 1 := by
    have h := congrFun (congrFun hMtM 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, sq, a, b] using h
  have h01_c : a * c + b * d = 0 := by
    have h := congrFun (congrFun hMtM 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d] using h
  have hdet_eq : ε = a * d - c * b := by
    rw [show ε = M.det from rfl, Matrix.det_fin_two]
  have hd_rel : d - ε * a = 0 := by
    calc d - ε * a = (a ^ 2 + c ^ 2) * d - (a * d - c * b) * a := by rw [h00_r, ← hdet_eq]; ring
      _ = c * (a * b + c * d) := by ring
      _ = 0 := by rw [h01_r, mul_zero]
  have hc_rel : c + ε * b = 0 := by
    calc c + ε * b = (a ^ 2 + b ^ 2) * c + (a * d - c * b) * b := by rw [h00_c, ← hdet_eq]; ring
      _ = a * (a * c + b * d) := by ring
      _ = 0 := by rw [h01_c, mul_zero]
  rcases TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup hM with hdet1 | hdetm1
  · left
    refine ⟨hdet1, Matrix.ext fun i j ↦ ?_⟩
    have hε : ε = 1 := hdet1
    fin_cases i <;> fin_cases j
    · rfl
    · change c = -b
      linear_combination hc_rel - b * hε
    · rfl
    · change d = a
      linear_combination hd_rel + a * hε
  · right
    refine ⟨hdetm1, Matrix.ext fun i j ↦ ?_⟩
    have hε : ε = -1 := hdetm1
    fin_cases i <;> fin_cases j
    · rfl
    · change c = b
      linear_combination hc_rel - b * hε
    · rfl
    · change d = -a
      linear_combination hd_rel + a * hε

variable (R)

/-- Over an integral domain `R` with `2 ≠ 0`, the `2 × 2` orthogonal group is explicitly
equivalent to `Bool × {p : R × R // planarNormSq p = 1}`, sending `false` to `rotMatrix` and
`true` to `reflMatrix`. -/
noncomputable def orthogonalGroupFinTwoEquiv (h2 : (2 : R) ≠ 0) :
    Matrix.orthogonalGroup (Fin 2) R ≃ Bool × {p : R × R // planarNormSq p = 1} where
  toFun M := by
    classical
    exact (if (M : Matrix (Fin 2) (Fin 2) R).det = 1 then false else true,
      ⟨(M 0 0, M 1 0), by
        have hMtM := (Matrix.mem_orthogonalGroup_iff' (Fin 2) R).mp M.property
        have h := congrFun (congrFun hMtM 0) 0
        simpa [Matrix.mul_apply, Fin.sum_univ_two, planarNormSq_apply, sq] using h⟩)
  invFun x :=
    match x.1 with
    | false => ⟨rotMatrix x.2.val.1 x.2.val.2,
        (rotMatrix_mem_orthogonalGroup_iff x.2.val.1 x.2.val.2).mpr
          (by rw [← planarNormSq_apply]; exact x.2.property)⟩
    | true => ⟨reflMatrix x.2.val.1 x.2.val.2,
        (reflMatrix_mem_orthogonalGroup_iff x.2.val.1 x.2.val.2).mpr
          (by rw [← planarNormSq_apply]; exact x.2.property)⟩
  left_inv M := by
    classical
    rcases eq_rotMatrix_or_reflMatrix_of_mem_orthogonalGroup M.property with ⟨hdet, heq⟩ | ⟨hdet,
      heq⟩
    · simp only [hdet, ↓reduceIte]
      exact Subtype.ext heq.symm
    · have hne : (-1 : R) ≠ 1 := fun h ↦ h2 (by linear_combination -h)
      simp only [hdet, hne, ↓reduceIte]
      exact Subtype.ext heq.symm
  right_inv x := by
    classical
    rcases x with ⟨b, ⟨⟨a, c⟩, hp⟩⟩
    have hac : a ^ 2 + c ^ 2 = 1 := by simpa [planarNormSq_apply] using hp
    cases b
    · simp [hac]
    · have hne : (-1 : R) ≠ 1 := fun h ↦ h2 (by linear_combination -h)
      simp [hac, hne]

variable {R}

/-- Forward evaluation of `orthogonalGroupFinTwoEquiv` on a rotation matrix. -/
@[simp]
theorem orthogonalGroupFinTwoEquiv_apply_rot (h2 : (2 : R) ≠ 0) {a b : R}
    (h : rotMatrix a b ∈ Matrix.orthogonalGroup (Fin 2) R) :
    orthogonalGroupFinTwoEquiv R h2 ⟨rotMatrix a b, h⟩ =
      (false, ⟨(a, b), by simpa [planarNormSq_apply] using
        (rotMatrix_mem_orthogonalGroup_iff a b).mp h⟩) := by
  have hsymm : (orthogonalGroupFinTwoEquiv R h2).symm
      (false, ⟨(a, b), by simpa [planarNormSq_apply] using
        (rotMatrix_mem_orthogonalGroup_iff a b).mp h⟩) = ⟨rotMatrix a b, h⟩ := rfl
  exact ((orthogonalGroupFinTwoEquiv R h2).eq_symm_apply).mp hsymm.symm

/-- Forward evaluation of `orthogonalGroupFinTwoEquiv` on a reflection matrix. -/
@[simp]
theorem orthogonalGroupFinTwoEquiv_apply_refl (h2 : (2 : R) ≠ 0) {a b : R}
    (h : reflMatrix a b ∈ Matrix.orthogonalGroup (Fin 2) R) :
    orthogonalGroupFinTwoEquiv R h2 ⟨reflMatrix a b, h⟩ =
      (true, ⟨(a, b), by simpa [planarNormSq_apply] using
        (reflMatrix_mem_orthogonalGroup_iff a b).mp h⟩) := by
  have hsymm : (orthogonalGroupFinTwoEquiv R h2).symm
      (true, ⟨(a, b), by simpa [planarNormSq_apply] using
        (reflMatrix_mem_orthogonalGroup_iff a b).mp h⟩) = ⟨reflMatrix a b, h⟩ := rfl
  exact ((orthogonalGroupFinTwoEquiv R h2).eq_symm_apply).mp hsymm.symm

/-- The second component of `orthogonalGroupFinTwoEquiv R h2 M` is the first column
`(M 0 0, M 1 0)`. -/
@[simp]
theorem orthogonalGroupFinTwoEquiv_apply_snd (h2 : (2 : R) ≠ 0)
    (M : Matrix.orthogonalGroup (Fin 2) R) :
    ((orthogonalGroupFinTwoEquiv R h2 M).2 : R × R) = (M 0 0, M 1 0) := by
  rcases eq_rotMatrix_or_reflMatrix_of_mem_orthogonalGroup M.property with ⟨_, heq⟩ | ⟨_, heq⟩
  · have hsub : M = ⟨rotMatrix (M 0 0) (M 1 0), heq ▸ M.property⟩ := Subtype.ext heq
    conv_lhs => rw [hsub]
    simp
  · have hsub : M = ⟨reflMatrix (M 0 0) (M 1 0), heq ▸ M.property⟩ := Subtype.ext heq
    conv_lhs => rw [hsub]
    simp

/-- The boolean tag of `orthogonalGroupFinTwoEquiv R h2 M` is `false` if and only if `M.det = 1`. -/
@[simp]
theorem orthogonalGroupFinTwoEquiv_apply_fst_eq_false (h2 : (2 : R) ≠ 0)
    (M : Matrix.orthogonalGroup (Fin 2) R) :
    (orthogonalGroupFinTwoEquiv R h2 M).1 = false ↔ (M : Matrix (Fin 2) (Fin 2) R).det = 1 := by
  rcases eq_rotMatrix_or_reflMatrix_of_mem_orthogonalGroup M.property with ⟨hdet, heq⟩ | ⟨hdet, heq⟩
  · have hsub : M = ⟨rotMatrix (M 0 0) (M 1 0), heq ▸ M.property⟩ := Subtype.ext heq
    conv_lhs => rw [hsub]
    simp [hdet]
  · have hne : (-1 : R) ≠ 1 := fun h ↦ h2 (by linear_combination -h)
    have hsub : M = ⟨reflMatrix (M 0 0) (M 1 0), heq ▸ M.property⟩ := Subtype.ext heq
    conv_lhs => rw [hsub]
    simp [hdet, hne]

/-- The boolean tag of `orthogonalGroupFinTwoEquiv R h2 M` is `true` if and only if `M.det = -1`. -/
@[simp]
theorem orthogonalGroupFinTwoEquiv_apply_fst_eq_true (h2 : (2 : R) ≠ 0)
    (M : Matrix.orthogonalGroup (Fin 2) R) :
    (orthogonalGroupFinTwoEquiv R h2 M).1 = true ↔ (M : Matrix (Fin 2) (Fin 2) R).det = -1 := by
  rcases eq_rotMatrix_or_reflMatrix_of_mem_orthogonalGroup M.property with ⟨hdet, heq⟩ | ⟨hdet, heq⟩
  · have hne : (1 : R) ≠ -1 := fun h ↦ h2 (by linear_combination h)
    have hsub : M = ⟨rotMatrix (M 0 0) (M 1 0), heq ▸ M.property⟩ := Subtype.ext heq
    conv_lhs => rw [hsub]
    simp [hdet, hne]
  · have hsub : M = ⟨reflMatrix (M 0 0) (M 1 0), heq ▸ M.property⟩ := Subtype.ext heq
    conv_lhs => rw [hsub]
    simp [hdet]

/-- Inverse evaluation of `orthogonalGroupFinTwoEquiv` as a coerced `2 × 2` matrix. -/
@[simp]
theorem orthogonalGroupFinTwoEquiv_symm_apply (h2 : (2 : R) ≠ 0)
    (x : Bool × {p : R × R // planarNormSq p = 1}) :
    ((orthogonalGroupFinTwoEquiv R h2).symm x : Matrix (Fin 2) (Fin 2) R) =
      if x.1 then reflMatrix x.2.val.1 x.2.val.2 else rotMatrix x.2.val.1 x.2.val.2 := by
  rcases x with ⟨b, p⟩
  cases b <;> rfl

/-- Inverse evaluation of `orthogonalGroupFinTwoEquiv` at `false`. -/
theorem orthogonalGroupFinTwoEquiv_symm_apply_false (h2 : (2 : R) ≠ 0)
    (p : {p : R × R // planarNormSq p = 1}) :
    ((orthogonalGroupFinTwoEquiv R h2).symm (false, p) : Matrix (Fin 2) (Fin 2) R) =
      rotMatrix p.val.1 p.val.2 := rfl

/-- Inverse evaluation of `orthogonalGroupFinTwoEquiv` at `true`. -/
theorem orthogonalGroupFinTwoEquiv_symm_apply_true (h2 : (2 : R) ≠ 0)
    (p : {p : R × R // planarNormSq p = 1}) :
    ((orthogonalGroupFinTwoEquiv R h2).symm (true, p) : Matrix (Fin 2) (Fin 2) R) =
      reflMatrix p.val.1 p.val.2 := rfl

end Classification

/-! ### Finite-field orthogonal group cardinality and mod-4 criterion -/

section FiniteFieldCardinality

/-- If `-1` is not a square in a finite field `F`, then `ringChar F ≠ 2`. -/
theorem ringChar_ne_two_of_not_isSquare_neg_one {F : Type*} [Field F] [Finite F]
    (hsq : ¬ IsSquare (-1 : F)) : ringChar F ≠ 2 :=
  TauCeti.FiniteField.ringChar_ne_two_of_odd_card
    (TauCeti.FiniteField.odd_card_of_not_isSquare hsq)

/-- If a finite field `F` satisfies `Fintype.card F % 4 = 3`, then `ringChar F ≠ 2`. -/
theorem ringChar_ne_two_of_card_mod_four_eq_three {F : Type*} [Field F] [Fintype F]
    (hmod : Fintype.card F % 4 = 3) : ringChar F ≠ 2 := by
  intro h2
  have heven := FiniteField.even_card_of_char_two h2
  omega

/-- If a finite field `F` satisfies `Fintype.card F % 4 = 3`, then `-1` is not a square in `F`. -/
theorem not_isSquare_neg_one_of_card_mod_four_eq_three {F : Type*} [Field F] [Fintype F]
    (hmod : Fintype.card F % 4 = 3) : ¬ IsSquare (-1 : F) := by
  classical
  have hF : ringChar F ≠ 2 := ringChar_ne_two_of_card_mod_four_eq_three hmod
  rintro ⟨a, ha⟩
  have ha0 : a ≠ 0 := by
    intro h0
    simp only [h0, mul_zero] at ha
    exact neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0) ha
  let x : Fˣ := Units.mk0 a ha0
  have hx2 : x ^ 2 = -1 := by
    ext
    simp [x, sq, ← ha]
  have hx4 : x ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hx2]
    simp
  have hx2_ne : x ^ 2 ≠ 1 := by
    rw [hx2]
    intro h1
    exact Ring.neg_one_ne_one_of_char_ne_two hF (congrArg Units.val h1)
  have hdvd4 : orderOf x ∣ 4 := orderOf_dvd_of_pow_eq_one hx4
  have hndvd2 : ¬ orderOf x ∣ 2 := fun hdvd2 ↦ hx2_ne (orderOf_dvd_iff_pow_eq_one.mp hdvd2)
  have hord : orderOf x = 4 := by
    obtain ⟨k, hk⟩ := hdvd4
    have hpos : 0 < orderOf x := orderOf_pos x
    rcases k with _ | _ | k
    · simp at hk
    · omega
    · exfalso
      apply hndvd2
      have hle : orderOf x ≤ 2 := by nlinarith
      have h12 : orderOf x = 1 ∨ orderOf x = 2 := by omega
      rcases h12 with h | h <;> simp [h]
  have hdvd_card : 4 ∣ Fintype.card Fˣ := hord ▸ orderOf_dvd_card
  rw [Fintype.card_units] at hdvd_card
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  omega

/-- Over a finite field `F` of odd characteristic, `Nat.card (Matrix.orthogonalGroup (Fin 2) F)`
equals `2 * (|F| - quadraticChar F (-1))`. -/
theorem natCard_orthogonalGroup_fin_two_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) :
    (Nat.card (Matrix.orthogonalGroup (Fin 2) F) : ℤ) =
      2 * ((Fintype.card F : ℤ) - quadraticChar F (-1)) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hcirc :
      Nat.card {p : F × F // planarNormSq p = 1} = (planarCircle (1 : F)).card := by
    have heq : {p : F × F // planarNormSq p = 1} ≃ planarCircle (1 : F) :=
      Equiv.subtypeEquivRight fun p ↦ by simp [mem_planarCircle_iff]
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [Nat.card_congr (orthogonalGroupFinTwoEquiv F h2), Nat.card_prod,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, hcirc]
  push_cast
  rw [card_planarCircle_eq_sub_quadraticChar hF one_ne_zero]

/-- Over a finite field `F` of odd characteristic, `Fintype.card (Matrix.orthogonalGroup (Fin 2) F)`
equals `2 * (|F| - quadraticChar F (-1))`. -/
theorem card_orthogonalGroup_fin_two_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) :
    (Fintype.card (Matrix.orthogonalGroup (Fin 2) F) : ℤ) =
      2 * ((Fintype.card F : ℤ) - quadraticChar F (-1)) := by
  rw [← Nat.card_eq_fintype_card, natCard_orthogonalGroup_fin_two_eq hF]

/-- When `-1` is not a square in a finite field `F`,
`Nat.card (Matrix.orthogonalGroup (Fin 2) F) = 2 * (|F| + 1)`. -/
theorem natCard_orthogonalGroup_fin_two_of_not_isSquare_neg_one {F : Type*} [Field F] [Fintype F]
    (hsq : ¬ IsSquare (-1 : F)) :
    Nat.card (Matrix.orthogonalGroup (Fin 2) F) = 2 * (Fintype.card F + 1) := by
  classical
  have hF : ringChar F ≠ 2 := ringChar_ne_two_of_not_isSquare_neg_one hsq
  have hχ : quadraticChar F (-1) = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hsq
  have hcard := natCard_orthogonalGroup_fin_two_eq hF
  rw [hχ] at hcard
  omega

/-- When `-1` is not a square in a finite field `F`,
`Fintype.card (Matrix.orthogonalGroup (Fin 2) F) = 2 * (|F| + 1)`. -/
theorem card_orthogonalGroup_fin_two_of_not_isSquare_neg_one {F : Type*} [Field F] [Fintype F]
    [Fintype (Matrix.orthogonalGroup (Fin 2) F)] (hsq : ¬ IsSquare (-1 : F)) :
    Fintype.card (Matrix.orthogonalGroup (Fin 2) F) = 2 * (Fintype.card F + 1) := by
  rw [← Nat.card_eq_fintype_card, natCard_orthogonalGroup_fin_two_of_not_isSquare_neg_one hsq]

/-- When `Fintype.card F % 4 = 3`, `Nat.card (Matrix.orthogonalGroup (Fin 2) F) = 2 * (|F| + 1)`. -/
theorem natCard_orthogonalGroup_fin_two_of_mod_four_eq_three {F : Type*} [Field F] [Fintype F]
    (hmod : Fintype.card F % 4 = 3) :
    Nat.card (Matrix.orthogonalGroup (Fin 2) F) = 2 * (Fintype.card F + 1) :=
  natCard_orthogonalGroup_fin_two_of_not_isSquare_neg_one
    (not_isSquare_neg_one_of_card_mod_four_eq_three hmod)

/-- When `Fintype.card F % 4 = 3`,
`Fintype.card (Matrix.orthogonalGroup (Fin 2) F) = 2 * (|F| + 1)`. -/
theorem card_orthogonalGroup_fin_two_of_mod_four_eq_three {F : Type*} [Field F] [Fintype F]
    [Fintype (Matrix.orthogonalGroup (Fin 2) F)] (hmod : Fintype.card F % 4 = 3) :
    Fintype.card (Matrix.orthogonalGroup (Fin 2) F) = 2 * (Fintype.card F + 1) :=
  card_orthogonalGroup_fin_two_of_not_isSquare_neg_one
    (not_isSquare_neg_one_of_card_mod_four_eq_three hmod)

end FiniteFieldCardinality

/-! ### Sum of two squares and non-isotropic two-element fibers -/

section TwoSquaresAndFibers

/-- Every element of a finite field `F` is a sum of two squares in `F`. -/
theorem exists_sq_add_sq_eq (F : Type*) [Field F] [Finite F] (r : F) :
    ∃ a b : F, a ^ 2 + b ^ 2 = r := by
  by_cases hF : ringChar F = 2
  · obtain ⟨a, ha⟩ := FiniteField.isSquare_of_char_two hF r
    exact ⟨a, 0, by rw [sq, ha, zero_pow two_ne_zero, add_zero]⟩
  · by_cases hr : r = 0
    · subst hr
      exact ⟨0, 0, by simp⟩
    · classical
      let _ := Fintype.ofFinite F
      obtain ⟨⟨a, b⟩, hab⟩ := Finset.card_pos.mp (card_planarCircle_pos_of_ne_zero hF hr)
      rw [mem_planarCircle_iff, planarNormSq_apply] at hab
      exact ⟨a, b, hab⟩

section Fiber

variable {F : Type*} [Field F] {v w : Fin 2 → F}

private lemma rotMatrix_mulVec_norm_eq_one (hvw : v ⬝ᵥ v = w ⬝ᵥ w) (hv : v ⬝ᵥ v ≠ 0) :
    ((v 0 * w 0 + v 1 * w 1) / (v ⬝ᵥ v)) ^ 2 +
      ((v 0 * w 1 - v 1 * w 0) / (v ⬝ᵥ v)) ^ 2 = 1 := by
  have hv' : v 0 ^ 2 + v 1 ^ 2 = v ⬝ᵥ v := by
    rw [dotProduct_self_eq_planarNormSq, planarNormSq_apply]
  have hw' : w 0 ^ 2 + w 1 ^ 2 = v ⬝ᵥ v := by
    rw [hvw, dotProduct_self_eq_planarNormSq, planarNormSq_apply]
  field_simp [hv]
  calc (v 0 * w 0 + v 1 * w 1) ^ 2 + (v 0 * w 1 - w 0 * v 1) ^ 2
      = (v 0 ^ 2 + v 1 ^ 2) * (w 0 ^ 2 + w 1 ^ 2) := by ring
    _ = (v ⬝ᵥ v) ^ 2 := by rw [hv', hw', sq]

private lemma reflMatrix_mulVec_norm_eq_one (hvw : v ⬝ᵥ v = w ⬝ᵥ w) (hv : v ⬝ᵥ v ≠ 0) :
    ((v 0 * w 0 - v 1 * w 1) / (v ⬝ᵥ v)) ^ 2 +
      ((v 1 * w 0 + v 0 * w 1) / (v ⬝ᵥ v)) ^ 2 = 1 := by
  have hv' : v 0 ^ 2 + v 1 ^ 2 = v ⬝ᵥ v := by
    rw [dotProduct_self_eq_planarNormSq, planarNormSq_apply]
  have hw' : w 0 ^ 2 + w 1 ^ 2 = v ⬝ᵥ v := by
    rw [hvw, dotProduct_self_eq_planarNormSq, planarNormSq_apply]
  field_simp [hv]
  calc (v 0 * w 0 - v 1 * w 1) ^ 2 + (w 0 * v 1 + v 0 * w 1) ^ 2
      = (v 0 ^ 2 + v 1 ^ 2) * (w 0 ^ 2 + w 1 ^ 2) := by ring
    _ = (v ⬝ᵥ v) ^ 2 := by rw [hv', hw', sq]

private lemma rotMatrix_mulVec_eq (hv : v ⬝ᵥ v ≠ 0) :
    rotMatrix ((v 0 * w 0 + v 1 * w 1) / (v ⬝ᵥ v))
      ((v 0 * w 1 - v 1 * w 0) / (v ⬝ᵥ v)) *ᵥ v = w := by
  have hv0 : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := by
    rw [← planarNormSq_apply, ← dotProduct_self_eq_planarNormSq]
    exact hv
  ext i
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, rotMatrix_zero_zero,
      rotMatrix_zero_one]
    field_simp [hv0]
    ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, rotMatrix_one_zero,
      rotMatrix_one_one]
    field_simp [hv0]
    ring

private lemma reflMatrix_mulVec_eq (hv : v ⬝ᵥ v ≠ 0) :
    reflMatrix ((v 0 * w 0 - v 1 * w 1) / (v ⬝ᵥ v))
      ((v 1 * w 0 + v 0 * w 1) / (v ⬝ᵥ v)) *ᵥ v = w := by
  have hv0 : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := by
    rw [← planarNormSq_apply, ← dotProduct_self_eq_planarNormSq]
    exact hv
  ext i
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, reflMatrix_zero_zero,
      reflMatrix_zero_one]
    field_simp [hv0]
    ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, reflMatrix_one_zero,
      reflMatrix_one_one]
    field_simp [hv0]
    ring

/-- For a non-isotropic vector `v : Fin 2 → F` (`v ⬝ᵥ v ≠ 0`) and any target `w : Fin 2 → F`,
an orthogonal matrix `θ ∈ Matrix.orthogonalGroup (Fin 2) F` satisfies `θ *ᵥ v = w` if and only if
`θ` equals the explicit rotation matrix or explicit reflection matrix mapping `v` to `w`. When
`v ⬝ᵥ v = w ⬝ᵥ w`, both matrices lie in `Matrix.orthogonalGroup (Fin 2) F`. -/
theorem orthogonalGroup_mulVec_eq_iff (hv : v ⬝ᵥ v ≠ 0)
    (θ : Matrix.orthogonalGroup (Fin 2) F) :
    (θ : Matrix (Fin 2) (Fin 2) F) *ᵥ v = w ↔
      (θ : Matrix (Fin 2) (Fin 2) F) =
          rotMatrix ((v 0 * w 0 + v 1 * w 1) / (v ⬝ᵥ v))
            ((v 0 * w 1 - v 1 * w 0) / (v ⬝ᵥ v)) ∨
        (θ : Matrix (Fin 2) (Fin 2) F) =
          reflMatrix ((v 0 * w 0 - v 1 * w 1) / (v ⬝ᵥ v))
            ((v 1 * w 0 + v 0 * w 1) / (v ⬝ᵥ v)) := by
  have hv' : v 0 ^ 2 + v 1 ^ 2 = v ⬝ᵥ v := by
    rw [dotProduct_self_eq_planarNormSq, planarNormSq_apply]
  constructor
  · intro hθ
    rcases eq_rotMatrix_or_reflMatrix_of_mem_orthogonalGroup θ.property with ⟨_, heq⟩ | ⟨_, heq⟩
    · left
      set a : F := θ 0 0
      set b : F := θ 1 0
      have h0 : a * v 0 - b * v 1 = w 0 := by
        have h := congrFun hθ 0
        simpa [heq, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg] using h
      have h1 : b * v 0 + a * v 1 = w 1 := by
        have h := congrFun hθ 1
        simpa [heq, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
      have ha : a = (v 0 * w 0 + v 1 * w 1) / (v ⬝ᵥ v) := by
        field_simp [hv]
        calc a * (v ⬝ᵥ v) = a * (v 0 ^ 2 + v 1 ^ 2) := by rw [hv']
          _ = v 0 * (a * v 0 - b * v 1) + v 1 * (b * v 0 + a * v 1) := by ring
          _ = v 0 * w 0 + v 1 * w 1 := by rw [h0, h1]
      have hb : b = (v 0 * w 1 - v 1 * w 0) / (v ⬝ᵥ v) := by
        field_simp [hv]
        calc b * (v ⬝ᵥ v) = b * (v 0 ^ 2 + v 1 ^ 2) := by rw [hv']
          _ = v 0 * (b * v 0 + a * v 1) - v 1 * (a * v 0 - b * v 1) := by ring
          _ = v 0 * w 1 - v 1 * w 0 := by rw [h0, h1]
      rw [heq, ha, hb]
    · right
      set a : F := θ 0 0
      set b : F := θ 1 0
      have h0 : a * v 0 + b * v 1 = w 0 := by
        have h := congrFun hθ 0
        simpa [heq, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
      have h1 : b * v 0 - a * v 1 = w 1 := by
        have h := congrFun hθ 1
        simpa [heq, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg] using h
      have ha : a = (v 0 * w 0 - v 1 * w 1) / (v ⬝ᵥ v) := by
        field_simp [hv]
        calc a * (v ⬝ᵥ v) = a * (v 0 ^ 2 + v 1 ^ 2) := by rw [hv']
          _ = v 0 * (a * v 0 + b * v 1) - v 1 * (b * v 0 - a * v 1) := by ring
          _ = v 0 * w 0 - v 1 * w 1 := by rw [h0, h1]
      have hb : b = (v 1 * w 0 + v 0 * w 1) / (v ⬝ᵥ v) := by
        field_simp [hv]
        calc b * (v ⬝ᵥ v) = b * (v 0 ^ 2 + v 1 ^ 2) := by rw [hv']
          _ = v 1 * (a * v 0 + b * v 1) + v 0 * (b * v 0 - a * v 1) := by ring
          _ = v 1 * w 0 + v 0 * w 1 := by rw [h0, h1]
      rw [heq, ha, hb]
  · rintro (heq | heq)
    · rw [heq]
      exact rotMatrix_mulVec_eq hv
    · rw [heq]
      exact reflMatrix_mulVec_eq hv

/-- Explicit equivalence between the fiber `{θ : Matrix.orthogonalGroup (Fin 2) F // θ *ᵥ v = w}`
and `Bool` when `ringChar F ≠ 2` and `v ⬝ᵥ v = w ⬝ᵥ w ≠ 0`. -/
private noncomputable def orthogonalGroupMulVecEquivBool (hF : ringChar F ≠ 2)
    (hvw : v ⬝ᵥ v = w ⬝ᵥ w) (hv : v ⬝ᵥ v ≠ 0) :
    {θ : Matrix.orthogonalGroup (Fin 2) F // (θ : Matrix (Fin 2) (Fin 2) F) *ᵥ v = w} ≃ Bool := by
  classical
  let θrot : Matrix.orthogonalGroup (Fin 2) F :=
    ⟨rotMatrix ((v 0 * w 0 + v 1 * w 1) / (v ⬝ᵥ v)) ((v 0 * w 1 - v 1 * w 0) / (v ⬝ᵥ v)),
      (rotMatrix_mem_orthogonalGroup_iff _ _).mpr (rotMatrix_mulVec_norm_eq_one hvw hv)⟩
  let θrefl : Matrix.orthogonalGroup (Fin 2) F :=
    ⟨reflMatrix ((v 0 * w 0 - v 1 * w 1) / (v ⬝ᵥ v)) ((v 1 * w 0 + v 0 * w 1) / (v ⬝ᵥ v)),
      (reflMatrix_mem_orthogonalGroup_iff _ _).mpr (reflMatrix_mulVec_norm_eq_one hvw hv)⟩
  have hne : (θrot : Matrix (Fin 2) (Fin 2) F) ≠ (θrefl : Matrix (Fin 2) (Fin 2) F) :=
    rotMatrix_ne_reflMatrix_of_norm_eq_one (Ring.two_ne_zero hF)
      (rotMatrix_mulVec_norm_eq_one hvw hv) (reflMatrix_mulVec_norm_eq_one hvw hv)
  refine
    { toFun := fun θ ↦ if (θ.val : Matrix (Fin 2) (Fin 2) F) = θrot then false else true
      invFun := fun b ↦ match b with
        | false => ⟨θrot, rotMatrix_mulVec_eq hv⟩
        | true => ⟨θrefl, reflMatrix_mulVec_eq hv⟩
      left_inv := fun ⟨θ, hθ⟩ ↦ ?_
      right_inv := fun b ↦ ?_ }
  · rcases (orthogonalGroup_mulVec_eq_iff hv θ).mp hθ with hrot | hrefl
    · have hrot' : (θ : Matrix (Fin 2) (Fin 2) F) = (θrot : Matrix (Fin 2) (Fin 2) F) := hrot
      dsimp only
      rw [ite_eq_left_of_eq_true _ _ (eq_true hrot')]
      exact Subtype.ext (Subtype.ext hrot'.symm)
    · have hne' : (θ : Matrix (Fin 2) (Fin 2) F) ≠ (θrot : Matrix (Fin 2) (Fin 2) F) := by
        rw [hrefl]
        exact hne.symm
      dsimp only
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne')]
      exact Subtype.ext (Subtype.ext hrefl.symm)
  · cases b
    · simp
    · simp [hne.symm]

/-- Over a field `F` of characteristic `≠ 2`, if `v, w : Fin 2 → F` satisfy `v ⬝ᵥ v = w ⬝ᵥ w ≠ 0`,
there are exactly `2` orthogonal matrices `θ` with `θ *ᵥ v = w`. -/
theorem natCard_orthogonalGroup_mulVec_eq (hF : ringChar F ≠ 2)
    (hvw : v ⬝ᵥ v = w ⬝ᵥ w) (hv : v ⬝ᵥ v ≠ 0) :
    Nat.card {θ : Matrix.orthogonalGroup (Fin 2) F // (θ : Matrix (Fin 2) (Fin 2) F) *ᵥ v = w} =
      2 := by
  rw [Nat.card_congr (orthogonalGroupMulVecEquivBool hF hvw hv), Nat.card_eq_fintype_card,
    Fintype.card_bool]

end Fiber

/-- `Finset.card` version of `natCard_orthogonalGroup_mulVec_eq` over finite fields with
`[DecidableEq F]`. -/
theorem card_filter_orthogonalGroup_mulVec_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {v w : Fin 2 → F} (hF : ringChar F ≠ 2) (hvw : v ⬝ᵥ v = w ⬝ᵥ w) (hv : v ⬝ᵥ v ≠ 0) :
    (Finset.univ.filter
        (fun θ : Matrix.orthogonalGroup (Fin 2) F ↦ (θ : Matrix (Fin 2) (Fin 2) F) *ᵥ v = w)).card =
      2 := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact natCard_orthogonalGroup_mulVec_eq hF hvw hv

end TwoSquaresAndFibers

/-! ### Concrete witnesses on `ZMod 3` and `ZMod 5` -/

section Witnesses

/-- Over `ZMod 3` (where `3 ≡ 3 (mod 4)` and `-1` is not a square), `O(2, ZMod 3)` has cardinality
`2 * (3 + 1) = 8`. -/
theorem card_orthogonalGroup_fin_two_zmod_three :
    Fintype.card (Matrix.orthogonalGroup (Fin 2) (ZMod 3)) = 8 := by
  let _hp : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [card_orthogonalGroup_fin_two_of_mod_four_eq_three (by decide), ZMod.card]

/-- Over `ZMod 5` (where `-1 = 2 ^ 2` is a square), `O(2, ZMod 5)` has cardinality
`2 * (5 - 1) = 8`. -/
theorem card_orthogonalGroup_fin_two_zmod_five :
    Fintype.card (Matrix.orthogonalGroup (Fin 2) (ZMod 5)) = 8 := by
  let _hp : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hF : ringChar (ZMod 5) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    norm_num
  have hsq : IsSquare (-1 : ZMod 5) := ⟨2, by decide⟩
  have hχ : quadraticChar (ZMod 5) (-1) = 1 :=
    (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr hsq
  have hcard := card_orthogonalGroup_fin_two_eq (F := ZMod 5) hF
  rw [hχ, ZMod.card] at hcard
  omega

/-- Over `ZMod 3`, the non-isotropic vectors `![1, 1]` and `![1, 2]` (both of norm `2 ≠ 0`)
are mapped to each other by exactly `2` matrices in `O(2, ZMod 3)`. -/
theorem natCard_orthogonalGroup_mulVec_zmod_three :
    Nat.card {θ : Matrix.orthogonalGroup (Fin 2) (ZMod 3) //
      (θ : Matrix (Fin 2) (Fin 2) (ZMod 3)) *ᵥ ![(1 : ZMod 3), 1] = ![(1 : ZMod 3), 2]} = 2 := by
  let _hp : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hF : ringChar (ZMod 3) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    norm_num
  exact natCard_orthogonalGroup_mulVec_eq hF (by decide) (by decide)

/-- Negative witness over `ZMod 3`: vectors `![1, 0]` (norm `1`) and `![1, 1]` (norm `2`) have
different norms, so no orthogonal matrix maps one to the other. -/
theorem not_exists_orthogonalGroup_mulVec_of_dotProduct_ne_zmod_three :
    ¬ ∃ θ : Matrix.orthogonalGroup (Fin 2) (ZMod 3),
      (θ : Matrix (Fin 2) (Fin 2) (ZMod 3)) *ᵥ ![(1 : ZMod 3), 0] = ![(1 : ZMod 3), 1] := by
  rintro ⟨θ, hθ⟩
  have hdot := (Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec).mp θ.property
    ![(1 : ZMod 3), 0] ![(1 : ZMod 3), 0]
  rw [hθ] at hdot
  revert hdot
  decide

end Witnesses

end PlanarDistance

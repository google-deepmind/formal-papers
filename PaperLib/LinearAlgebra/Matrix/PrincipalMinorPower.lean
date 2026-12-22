module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import TauCeti.LinearAlgebra.Matrix.Minor

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Leading Principal Minors and Generalized Matrix Powers

For `A : Matrix (Fin m) (Fin m) R`, this module develops leading `p × p` principal submatrices and
leading principal minors together with the generalized power (highest weight vector)
`q_κ(A) = ∏ i : Fin m, Δ_{i+1}(A)^(κ i - κ (i + 1))` (with `κ m = 0`) over `ℝ`, `ℂ`, and `ℤ`.

## Main declarations

* `Matrix.leadingPrincipalSubmatrix`, `Matrix.leadingPrincipalMinor`,
  `Matrix.leadingPrincipalMinor_eq_principalMinor`, `Matrix.PosDef.leadingPrincipalSubmatrix`,
  `Matrix.PosDef.leadingPrincipalMinor_pos`, `Matrix.PosDef.leadingPrincipalMinor_re_pos`,
  `Matrix.PosDef.leadingPrincipalMinor_im`, `Matrix.PosDef.leadingPrincipalMinor_eq_re`
* `Matrix.IsLowerTriangular.leadingPrincipalSubmatrix_mul`,
  `Matrix.IsUpperTriangular.leadingPrincipalSubmatrix_mul`,
  `Matrix.leadingPrincipalSubmatrix_mul_mul_of_triangular`,
  `Matrix.leadingPrincipalMinor_mul_mul_of_triangular`,
  `Matrix.IsLowerTriangular.leadingPrincipalMinor_conjTranspose_conj`,
  `Matrix.IsLowerTriangular.leadingPrincipalMinor_transpose_conj`,
  `Matrix.IsLowerTriangular.leadingPrincipalMinor_mul_transpose`,
  `Matrix.IsLowerTriangular.leadingPrincipalMinor_mul_conjTranspose`,
  `Matrix.IsLowerTriangular.inv`, `Matrix.IsUpperTriangular.inv`,
  `Matrix.IsLowerTriangular.inv_apply_diag`, `Matrix.IsUpperTriangular.inv_apply_diag`,
  `Matrix.IsUpperTriangular.leadingPrincipalMinor_inv_conjTranspose_conj`,
  `Matrix.IsUpperTriangular.leadingPrincipalMinor_inv_transpose_conj`,
  `Matrix.IsUpperTriangular.leadingPrincipalMinor_inv_mul_transpose`
* `Matrix.weightDiff`, `Matrix.sum_weightDiff_ge`, `Matrix.sum_succ_nsmul_weightDiff`,
  `Matrix.realGeneralizedPower`, `Matrix.complexGeneralizedPower`, `Matrix.intGeneralizedPower`,
  `Matrix.realGeneralizedPower_eq_det_mul_prod`, `Matrix.complexGeneralizedPower_eq_det_mul_prod`,
  `Matrix.intGeneralizedPower_eq_det_mul_prod`, `Matrix.realGeneralizedPower_intCast`,
  `Matrix.complexGeneralizedPower_intCast`, `Matrix.complexGeneralizedPower_ofReal`,
  `Matrix.realGeneralizedPower_diagonal`, `Matrix.intGeneralizedPower_diagonal`,
  `Matrix.complexGeneralizedPower_diagonal_of_pos`,
  `Matrix.realGeneralizedPower_mul_transpose_of_isLowerTriangular`,
  `Matrix.realGeneralizedPower_inv_mul_transpose_of_isUpperTriangular`,
  `Matrix.realGeneralizedPower_neg`, `Matrix.intGeneralizedPower_neg`,
  `Matrix.realGeneralizedPower_diagonal_inv`, `Matrix.intGeneralizedPower_diagonal_inv`,
  `Matrix.realGeneralizedPower_const`, `Matrix.complexGeneralizedPower_const`,
  `Matrix.intGeneralizedPower_const`, `Matrix.realGeneralizedPower_add`,
  `Matrix.intGeneralizedPower_add`, `Matrix.realGeneralizedPower_add_const`,
  `Matrix.intGeneralizedPower_add_const`, `Matrix.intGeneralizedPower_smul`
* `Matrix.realGeneralizedPower_conj_of_isLowerTriangular`,
  `Matrix.realGeneralizedPower_inv_conj_of_isLowerTriangular`,
  `Matrix.realGeneralizedPower_inv_conj_of_isUpperTriangular`,
  `Matrix.intGeneralizedPower_conjTranspose_conj_of_isLowerTriangular`,
  `Matrix.intGeneralizedPower_conj_of_isLowerTriangular`,
  `Matrix.intGeneralizedPower_inv_conj_of_isLowerTriangular`,
  `Matrix.intGeneralizedPower_inv_conjTranspose_conj_of_isUpperTriangular`,
  `Matrix.intGeneralizedPower_inv_conj_of_isUpperTriangular`,
  `Matrix.PosDef.realGeneralizedPower_pos`, `Matrix.measurable_realGeneralizedPower`,
  `Matrix.continuousOn_realGeneralizedPower_posDef`,
  `Matrix.realGeneralizedPower_ne_prod_eigenvalues_finTwo`,
  `Matrix.realGeneralizedPower_inv_ne_inv_finTwo`,
  `Matrix.realGeneralizedPower_conj_ne_of_not_isLowerTriangular_finTwo`
-/

@[expose] public section

open scoped Matrix ComplexOrder NNReal

namespace Matrix

/-! ### 1. Leading principal submatrices and minors -/

section LeadingPrincipalSubmatrix

variable {m p : ℕ} {R : Type*}

/-- The leading `p × p` principal submatrix of `A` along `Fin.castLE hp`. -/
def leadingPrincipalSubmatrix (A : Matrix (Fin m) (Fin m) R) {p : ℕ} (hp : p ≤ m) :
    Matrix (Fin p) (Fin p) R :=
  A.submatrix (Fin.castLE hp) (Fin.castLE hp)

theorem leadingPrincipalSubmatrix_def (A : Matrix (Fin m) (Fin m) R) {p : ℕ} (hp : p ≤ m) :
    A.leadingPrincipalSubmatrix hp = A.submatrix (Fin.castLE hp) (Fin.castLE hp) := rfl

@[simp, grind =]
theorem leadingPrincipalSubmatrix_apply (A : Matrix (Fin m) (Fin m) R) {p : ℕ} (hp : p ≤ m)
    (i j : Fin p) : A.leadingPrincipalSubmatrix hp i j = A (Fin.castLE hp i) (Fin.castLE hp j) :=
  rfl

@[simp]
theorem leadingPrincipalSubmatrix_one [Zero R] [One R] (hp : p ≤ m) :
    (1 : Matrix (Fin m) (Fin m) R).leadingPrincipalSubmatrix hp = 1 := by
  ext i j; simp [leadingPrincipalSubmatrix_apply, Matrix.one_apply]

@[simp]
theorem leadingPrincipalSubmatrix_transpose (A : Matrix (Fin m) (Fin m) R) (hp : p ≤ m) :
    Aᵀ.leadingPrincipalSubmatrix hp = (A.leadingPrincipalSubmatrix hp)ᵀ := rfl

@[simp]
theorem leadingPrincipalSubmatrix_conjTranspose [Star R] (A : Matrix (Fin m) (Fin m) R)
    (hp : p ≤ m) : Aᴴ.leadingPrincipalSubmatrix hp = (A.leadingPrincipalSubmatrix hp)ᴴ := rfl

@[simp]
theorem leadingPrincipalSubmatrix_smul {S : Type*} [SMul S R] (c : S)
    (A : Matrix (Fin m) (Fin m) R) (hp : p ≤ m) :
    (c • A).leadingPrincipalSubmatrix hp = c • A.leadingPrincipalSubmatrix hp := rfl

@[simp]
theorem leadingPrincipalSubmatrix_diagonal [Zero R] (d : Fin m → R) (hp : p ≤ m) :
    (diagonal d).leadingPrincipalSubmatrix hp = diagonal (d ∘ Fin.castLE hp) := by
  ext i j; simp [leadingPrincipalSubmatrix_apply, Matrix.diagonal_apply]

@[simp]
theorem leadingPrincipalSubmatrix_map {S : Type*} (A : Matrix (Fin m) (Fin m) R) (f : R → S)
    (hp : p ≤ m) :
    (A.map f).leadingPrincipalSubmatrix hp = (A.leadingPrincipalSubmatrix hp).map f := rfl

@[simp]
theorem leadingPrincipalSubmatrix_self (A : Matrix (Fin m) (Fin m) R) (hp : m ≤ m) :
    A.leadingPrincipalSubmatrix hp = A := by ext i j; simp [leadingPrincipalSubmatrix_apply]

end LeadingPrincipalSubmatrix

section LeadingPrincipalMinor

variable {m p : ℕ} {R S : Type*} [CommRing R]

/-- The leading `p × p` principal minor of `A` for `p ≤ m`: determinant of its leading block. -/
def leadingPrincipalMinor (A : Matrix (Fin m) (Fin m) R) {p : ℕ} (hp : p ≤ m) : R :=
  (A.leadingPrincipalSubmatrix hp).det

theorem leadingPrincipalMinor_def (A : Matrix (Fin m) (Fin m) R) {p : ℕ} (hp : p ≤ m) :
    A.leadingPrincipalMinor hp = (A.leadingPrincipalSubmatrix hp).det := rfl

@[simp]
theorem leadingPrincipalMinor_zero (A : Matrix (Fin m) (Fin m) R) (hp : 0 ≤ m := Nat.zero_le m) :
    A.leadingPrincipalMinor hp = 1 := by rw [leadingPrincipalMinor_def, det_isEmpty]

@[simp]
theorem leadingPrincipalMinor_self (A : Matrix (Fin m) (Fin m) R) (hp : m ≤ m := le_rfl) :
    A.leadingPrincipalMinor hp = A.det := by
  rw [leadingPrincipalMinor_def, leadingPrincipalSubmatrix_self]

@[simp]
theorem leadingPrincipalMinor_one (hp : p ≤ m) :
    (1 : Matrix (Fin m) (Fin m) R).leadingPrincipalMinor hp = 1 := by
  rw [leadingPrincipalMinor_def, leadingPrincipalSubmatrix_one, det_one]

@[simp]
theorem leadingPrincipalMinor_transpose (A : Matrix (Fin m) (Fin m) R) (hp : p ≤ m) :
    Aᵀ.leadingPrincipalMinor hp = A.leadingPrincipalMinor hp := by
  rw [leadingPrincipalMinor_def, leadingPrincipalSubmatrix_transpose, det_transpose,
    leadingPrincipalMinor_def]

@[simp]
theorem leadingPrincipalMinor_conjTranspose [StarRing R] (A : Matrix (Fin m) (Fin m) R)
    (hp : p ≤ m) : Aᴴ.leadingPrincipalMinor hp = star (A.leadingPrincipalMinor hp) := by
  rw [leadingPrincipalMinor_def, leadingPrincipalSubmatrix_conjTranspose, det_conjTranspose,
    leadingPrincipalMinor_def]

/-- Entrywise ring homomorphisms commute with leading principal minors. -/
theorem leadingPrincipalMinor_map [CommRing S] (f : R →+* S) (A : Matrix (Fin m) (Fin m) R)
    (hp : p ≤ m) : (A.map f).leadingPrincipalMinor hp = f (A.leadingPrincipalMinor hp) := by
  rw [leadingPrincipalMinor_def, leadingPrincipalSubmatrix_map, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, leadingPrincipalMinor_def]

/-- Scaling a matrix by `c` scales its leading `p × p` principal minor by `c ^ p`. -/
theorem leadingPrincipalMinor_smul (c : R) (A : Matrix (Fin m) (Fin m) R) (hp : p ≤ m) :
    (c • A).leadingPrincipalMinor hp = c ^ p * A.leadingPrincipalMinor hp := by
  rw [leadingPrincipalMinor_def, leadingPrincipalSubmatrix_smul, det_smul, Fintype.card_fin,
    leadingPrincipalMinor_def]

@[simp]
theorem leadingPrincipalMinor_diagonal (d : Fin m → R) (hp : p ≤ m) :
    (diagonal d).leadingPrincipalMinor hp = ∏ i : Fin p, d (Fin.castLE hp i) := by
  rw [leadingPrincipalMinor_def, leadingPrincipalSubmatrix_diagonal, det_diagonal]; rfl

/-- Bridge between `Matrix.leadingPrincipalMinor` and `Matrix.principalMinor`. -/
theorem leadingPrincipalMinor_eq_principalMinor (A : Matrix (Fin m) (Fin m) R) (hp : p ≤ m) :
    A.leadingPrincipalMinor hp =
      A.principalMinor (Finset.univ.map ⟨Fin.castLE hp, Fin.castLE_injective hp⟩) := by
  let e : Fin p ↪ Fin m := ⟨Fin.castLE hp, Fin.castLE_injective hp⟩
  have h1 := principalMinor_submatrix A e Finset.univ; rw [principalMinor_def] at h1
  let eqv : ↥(Finset.univ : Finset (Fin p)) ≃ Fin p :=
    ⟨Subtype.val, fun i ↦ ⟨i, Finset.mem_univ i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [leadingPrincipalMinor_def, leadingPrincipalSubmatrix_def]
  exact (det_submatrix_equiv_self eqv (A.submatrix e e)).symm.trans h1

theorem leadingPrincipalMinor_fin_one (A : Matrix (Fin 1) (Fin 1) R) (hp : 1 ≤ 1 := le_rfl) :
    A.leadingPrincipalMinor hp = A 0 0 := by rw [leadingPrincipalMinor_self, det_fin_one]

end LeadingPrincipalMinor

/-! ### 2. Positivity on the positive-definite cone -/

section PosDefLeading

variable {m p : ℕ}

/-- Every leading principal submatrix of a positive-definite matrix is positive definite. -/
theorem PosDef.leadingPrincipalSubmatrix {R : Type*} [CommRing R] [PartialOrder R] [StarRing R]
    {A : Matrix (Fin m) (Fin m) R} (hA : A.PosDef) (hp : p ≤ m) :
    (A.leadingPrincipalSubmatrix hp).PosDef := hA.submatrix (Fin.castLE_injective hp)

/-- Every leading principal minor of a real positive-definite matrix is strictly positive. -/
theorem PosDef.leadingPrincipalMinor_pos {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) (hp : p ≤ m) : 0 < A.leadingPrincipalMinor hp :=
  (hA.leadingPrincipalSubmatrix hp).det_pos

/-- Every leading principal minor of a complex positive-definite matrix has positive real part. -/
theorem PosDef.leadingPrincipalMinor_re_pos {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.PosDef) (hp : p ≤ m) : 0 < (A.leadingPrincipalMinor hp).re :=
  (Complex.pos_iff.mp (hA.leadingPrincipalSubmatrix hp).det_pos).1

/-- Every leading principal minor of a complex positive-definite matrix has zero imaginary part. -/
theorem PosDef.leadingPrincipalMinor_im {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.PosDef) (hp : p ≤ m) : (A.leadingPrincipalMinor hp).im = 0 :=
  (Complex.pos_iff.mp (hA.leadingPrincipalSubmatrix hp).det_pos).2.symm

/-- Every leading principal minor of a complex positive-definite matrix is real. -/
theorem PosDef.leadingPrincipalMinor_eq_re {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.PosDef) (hp : p ≤ m) :
    A.leadingPrincipalMinor hp = ((A.leadingPrincipalMinor hp).re : ℂ) := by
  apply Complex.ext <;> simp [hA.leadingPrincipalMinor_im hp]

end PosDefLeading

/-! ### 3. Triangular submatrix/minor multiplicativity and triangular inversion -/

section TriangularLeading

variable {m p : ℕ}

/-- A leading principal submatrix of a lower-triangular matrix is lower triangular. -/
theorem IsLowerTriangular.leadingPrincipalSubmatrix {R : Type*} [Zero R]
    {L : Matrix (Fin m) (Fin m) R} (hL : L.IsLowerTriangular) (hp : p ≤ m) :
    (L.leadingPrincipalSubmatrix hp).IsLowerTriangular :=
  fun _ _ hij ↦ hL (OrderDual.toDual_lt_toDual.mpr
    (Fin.lt_def.mpr (Fin.lt_def.mp (OrderDual.toDual_lt_toDual.mp hij))))

/-- A leading principal submatrix of an upper-triangular matrix is upper triangular. -/
theorem IsUpperTriangular.leadingPrincipalSubmatrix {R : Type*} [Zero R]
    {U : Matrix (Fin m) (Fin m) R} (hU : U.IsUpperTriangular) (hp : p ≤ m) :
    (U.leadingPrincipalSubmatrix hp).IsUpperTriangular :=
  fun _ _ hij ↦ hU (Fin.lt_def.mpr (Fin.lt_def.mp hij))

private lemma leadingPrincipalSubmatrix_mul_of_tail_zero {R : Type*} [NonUnitalNonAssocSemiring R]
    {A B : Matrix (Fin m) (Fin m) R} (hp : p ≤ m)
    (h : ∀ (i j : Fin p) (k : Fin m), p ≤ k.val →
      A (Fin.castLE hp i) k * B k (Fin.castLE hp j) = 0) :
    (A * B).leadingPrincipalSubmatrix hp =
      A.leadingPrincipalSubmatrix hp * B.leadingPrincipalSubmatrix hp := by
  ext i j
  rw [leadingPrincipalSubmatrix_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hp))) fun k _ hk ↦
      h i j k (by by_contra hlt; exact hk (Finset.mem_image.2
        ⟨⟨k.val, Nat.lt_of_not_ge hlt⟩, Finset.mem_univ _, by ext; rfl⟩)),
    Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective hp h]; rfl

/-- Left multiplication by a lower-triangular matrix commutes with leading principal submatrices. -/
theorem IsLowerTriangular.leadingPrincipalSubmatrix_mul {R : Type*} [NonUnitalNonAssocSemiring R]
    {L : Matrix (Fin m) (Fin m) R} (hL : L.IsLowerTriangular) (A : Matrix (Fin m) (Fin m) R)
    (hp : p ≤ m) :
    (L * A).leadingPrincipalSubmatrix hp =
      L.leadingPrincipalSubmatrix hp * A.leadingPrincipalSubmatrix hp :=
  leadingPrincipalSubmatrix_mul_of_tail_zero hp fun i _ _ hk ↦ by
    rw [show L (Fin.castLE hp i) _ = 0 from hL (Fin.lt_def.mpr (lt_of_lt_of_le i.isLt hk)),
      zero_mul]

/-- Right multiplication by an upper-triangular matrix commutes with leading principal blocks. -/
theorem IsUpperTriangular.leadingPrincipalSubmatrix_mul {R : Type*} [NonUnitalNonAssocSemiring R]
    {U : Matrix (Fin m) (Fin m) R} (hU : U.IsUpperTriangular) (A : Matrix (Fin m) (Fin m) R)
    (hp : p ≤ m) :
    (A * U).leadingPrincipalSubmatrix hp =
      A.leadingPrincipalSubmatrix hp * U.leadingPrincipalSubmatrix hp :=
  leadingPrincipalSubmatrix_mul_of_tail_zero hp fun _ j _ hk ↦ by
    rw [show U _ (Fin.castLE hp j) = 0 from hU (Fin.lt_def.mpr (lt_of_lt_of_le j.isLt hk)),
      mul_zero]

/-- Leading principal submatrices factor across `L * A * U` for lower `L` and upper `U`. -/
theorem leadingPrincipalSubmatrix_mul_mul_of_triangular {R : Type*} [Semiring R]
    {L A U : Matrix (Fin m) (Fin m) R} (hL : L.IsLowerTriangular) (hU : U.IsUpperTriangular)
    (hp : p ≤ m) :
    (L * A * U).leadingPrincipalSubmatrix hp =
      L.leadingPrincipalSubmatrix hp * A.leadingPrincipalSubmatrix hp *
        U.leadingPrincipalSubmatrix hp := by
  rw [hU.leadingPrincipalSubmatrix_mul (L * A) hp, hL.leadingPrincipalSubmatrix_mul A hp]

/-- The leading `p × p` minor of a lower-triangular matrix is its initial diagonal product. -/
theorem IsLowerTriangular.leadingPrincipalMinor {R : Type*} [CommRing R]
    {L : Matrix (Fin m) (Fin m) R} (hL : L.IsLowerTriangular) (hp : p ≤ m) :
    L.leadingPrincipalMinor hp = ∏ i : Fin p, L (Fin.castLE hp i) (Fin.castLE hp i) := by
  rw [leadingPrincipalMinor_def,
    det_of_isLowerTriangular (L.leadingPrincipalSubmatrix hp) (hL.leadingPrincipalSubmatrix hp)]
  rfl

/-- The leading `p × p` minor of an upper-triangular matrix is its initial diagonal product. -/
theorem IsUpperTriangular.leadingPrincipalMinor {R : Type*} [CommRing R]
    {U : Matrix (Fin m) (Fin m) R} (hU : U.IsUpperTriangular) (hp : p ≤ m) :
    U.leadingPrincipalMinor hp = ∏ i : Fin p, U (Fin.castLE hp i) (Fin.castLE hp i) := by
  rw [leadingPrincipalMinor_def, det_of_isUpperTriangular (hU.leadingPrincipalSubmatrix hp)]; rfl

/-- Multiplicativity of leading principal minors under `L * A * U` for lower `L` and upper `U`. -/
theorem leadingPrincipalMinor_mul_mul_of_triangular {R : Type*} [CommRing R]
    {L A U : Matrix (Fin m) (Fin m) R} (hL : L.IsLowerTriangular) (hU : U.IsUpperTriangular)
    (hp : p ≤ m) :
    (L * A * U).leadingPrincipalMinor hp =
      L.leadingPrincipalMinor hp * A.leadingPrincipalMinor hp * U.leadingPrincipalMinor hp := by
  simp only [leadingPrincipalMinor_def, leadingPrincipalSubmatrix_mul_mul_of_triangular hL hU hp,
    det_mul]

/-- The conjugate transpose of a lower-triangular matrix is upper triangular. -/
theorem IsLowerTriangular.conjTranspose {n R : Type*} [LT n] [NonUnitalNonAssocSemiring R]
    [StarRing R] {L : Matrix n n R} (hL : L.IsLowerTriangular) : Lᴴ.IsUpperTriangular :=
  fun _ _ hij ↦ star_eq_zero.mpr (hL (OrderDual.toDual_lt_toDual.mpr hij))

/-- The conjugate transpose of an upper-triangular matrix is lower triangular. -/
theorem IsUpperTriangular.conjTranspose {n R : Type*} [LT n] [NonUnitalNonAssocSemiring R]
    [StarRing R] {U : Matrix n n R} (hU : U.IsUpperTriangular) : Uᴴ.IsLowerTriangular :=
  fun _ _ hij ↦ star_eq_zero.mpr (hU (OrderDual.toDual_lt_toDual.mp hij))

/-- For lower-triangular `L`, `(L * Lᵀ).leadingPrincipalMinor hp` is the squared diagonal
product. -/
theorem IsLowerTriangular.leadingPrincipalMinor_mul_transpose {R : Type*} [CommRing R]
    {L : Matrix (Fin m) (Fin m) R} (hL : L.IsLowerTriangular) (hp : p ≤ m) :
    (L * Lᵀ).leadingPrincipalMinor hp =
      ∏ i : Fin p, (L (Fin.castLE hp i) (Fin.castLE hp i)) ^ 2 := by
  rw [leadingPrincipalMinor_def, hL.leadingPrincipalSubmatrix_mul Lᵀ hp,
    leadingPrincipalSubmatrix_transpose, det_mul, det_transpose, ← leadingPrincipalMinor_def,
    hL.leadingPrincipalMinor hp, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ (sq _).symm

/-- For lower-triangular `L` over a star ring, `(L * Lᴴ).leadingPrincipalMinor hp` is the product
of `L i i * star (L i i)` over the first `p` indices. -/
theorem IsLowerTriangular.leadingPrincipalMinor_mul_conjTranspose {R : Type*} [CommRing R]
    [StarRing R] {L : Matrix (Fin m) (Fin m) R} (hL : L.IsLowerTriangular) (hp : p ≤ m) :
    (L * Lᴴ).leadingPrincipalMinor hp =
      ∏ i : Fin p, L (Fin.castLE hp i) (Fin.castLE hp i) *
        star (L (Fin.castLE hp i) (Fin.castLE hp i)) := by
  rw [leadingPrincipalMinor_def, hL.leadingPrincipalSubmatrix_mul Lᴴ hp,
    leadingPrincipalSubmatrix_conjTranspose, det_mul, det_conjTranspose,
    ← leadingPrincipalMinor_def, hL.leadingPrincipalMinor hp, star_prod, ← Finset.prod_mul_distrib]

private lemma leadingPrincipalMinor_flank_eq_mul {R : Type*} [CommRing R]
    {L A U : Matrix (Fin m) (Fin m) R} (hL : L.IsLowerTriangular) (hU : U.IsUpperTriangular)
    (hp : p ≤ m) :
    (L * A * U).leadingPrincipalMinor hp =
      (L * U).leadingPrincipalMinor hp * A.leadingPrincipalMinor hp := by
  have h1 := leadingPrincipalMinor_mul_mul_of_triangular hL hU hp (A := A)
  have h2 := leadingPrincipalMinor_mul_mul_of_triangular hL hU hp (A := 1)
  rw [Matrix.mul_one, leadingPrincipalMinor_one, mul_one] at h2; rw [h1, h2]; ring

/-- For lower-triangular `L`, leading principal minors factor across `L * A * Lᴴ`. -/
theorem IsLowerTriangular.leadingPrincipalMinor_conjTranspose_conj {R : Type*} [CommRing R]
    [StarRing R] {L A : Matrix (Fin m) (Fin m) R} (hL : L.IsLowerTriangular) (hp : p ≤ m) :
    (L * A * Lᴴ).leadingPrincipalMinor hp =
      (L * Lᴴ).leadingPrincipalMinor hp * A.leadingPrincipalMinor hp :=
  leadingPrincipalMinor_flank_eq_mul hL (IsLowerTriangular.conjTranspose hL) hp

/-- For lower-triangular `L`, leading principal minors factor across `L * A * Lᵀ`. -/
theorem IsLowerTriangular.leadingPrincipalMinor_transpose_conj {R : Type*} [CommRing R]
    {L A : Matrix (Fin m) (Fin m) R} (hL : L.IsLowerTriangular) (hp : p ≤ m) :
    (L * A * Lᵀ).leadingPrincipalMinor hp =
      (L * Lᵀ).leadingPrincipalMinor hp * A.leadingPrincipalMinor hp :=
  leadingPrincipalMinor_flank_eq_mul hL hL.transpose hp

/-- The inverse of an invertible lower-triangular matrix is lower triangular. -/
theorem IsLowerTriangular.inv {n R : Type*} [Fintype n] [LinearOrder n] [CommRing R]
    {L : Matrix n n R} (hL : L.IsLowerTriangular) (hdet : IsUnit L.det) :
    L⁻¹.IsLowerTriangular := by
  let _ : Invertible L := invertibleOfIsUnitDet L hdet
  exact blockTriangular_inv_of_blockTriangular hL

/-- The inverse of an invertible upper-triangular matrix is upper triangular. -/
theorem IsUpperTriangular.inv {n R : Type*} [Fintype n] [LinearOrder n] [CommRing R]
    {U : Matrix n n R} (hU : U.IsUpperTriangular) (hdet : IsUnit U.det) :
    U⁻¹.IsUpperTriangular := by
  let _ : Invertible U := invertibleOfIsUnitDet U hdet
  exact blockTriangular_inv_of_blockTriangular hU

private lemma ring_inverse_eq_of_mul_eq_one {R : Type*} [CommRing R] {a b : R} (h : b * a = 1) :
    b = Ring.inverse a := by
  have hu : IsUnit a := ⟨⟨a, b, mul_comm b a ▸ h, h⟩, rfl⟩
  rw [← mul_one b, ← Ring.mul_inverse_cancel a hu, ← mul_assoc, h, one_mul]

/-- Diagonal entries of the inverse of an invertible lower-triangular matrix are ring inverses. -/
theorem IsLowerTriangular.inv_apply_diag {n R : Type*} [Fintype n] [LinearOrder n] [CommRing R]
    {L : Matrix n n R} (hL : L.IsLowerTriangular) (hdet : IsUnit L.det) (i : n) :
    L⁻¹ i i = Ring.inverse (L i i) :=
  ring_inverse_eq_of_mul_eq_one <| by
    have h := congrFun (congrFun (nonsing_inv_mul L hdet) i) i
    rwa [mul_apply_diag_of_isLowerTriangular (hL.inv hdet) hL i, one_apply_eq] at h

/-- Diagonal entries of the inverse of an invertible upper-triangular matrix are ring inverses. -/
theorem IsUpperTriangular.inv_apply_diag {n R : Type*} [Fintype n] [LinearOrder n] [CommRing R]
    {U : Matrix n n R} (hU : U.IsUpperTriangular) (hdet : IsUnit U.det) (i : n) :
    U⁻¹ i i = Ring.inverse (U i i) :=
  ring_inverse_eq_of_mul_eq_one <| by
    have h := congrFun (congrFun (nonsing_inv_mul U hdet) i) i
    rwa [mul_apply_diag_of_isUpperTriangular (hU.inv hdet) hU i, one_apply_eq] at h

/-- For upper-triangular invertible `U` over a star field, leading minors factor on
`(U * A * Uᴴ)⁻¹`. -/
theorem IsUpperTriangular.leadingPrincipalMinor_inv_conjTranspose_conj {K : Type*} [Field K]
    [StarRing K] {U A : Matrix (Fin m) (Fin m) K} (hU : U.IsUpperTriangular) (hUdet : IsUnit U.det)
    (hp : p ≤ m) :
    ((U * A * Uᴴ)⁻¹).leadingPrincipalMinor hp =
      ((U * Uᴴ)⁻¹).leadingPrincipalMinor hp * (A⁻¹).leadingPrincipalMinor hp := by
  have hUinv : U⁻¹.IsUpperTriangular := hU.inv hUdet
  rw [show (U * A * Uᴴ)⁻¹ = (U⁻¹)ᴴ * A⁻¹ * U⁻¹ by
      rw [mul_inv_rev, mul_inv_rev, ← conjTranspose_nonsing_inv, Matrix.mul_assoc],
    show (U * Uᴴ)⁻¹ = (U⁻¹)ᴴ * U⁻¹ by rw [mul_inv_rev, ← conjTranspose_nonsing_inv]]
  exact leadingPrincipalMinor_flank_eq_mul (IsUpperTriangular.conjTranspose hUinv) hUinv hp

/-- For upper-triangular invertible `U` over a field, leading minors factor on `(U * A * Uᵀ)⁻¹`. -/
theorem IsUpperTriangular.leadingPrincipalMinor_inv_transpose_conj {K : Type*} [Field K]
    {U A : Matrix (Fin m) (Fin m) K} (hU : U.IsUpperTriangular) (hUdet : IsUnit U.det)
    (hp : p ≤ m) :
    ((U * A * Uᵀ)⁻¹).leadingPrincipalMinor hp =
      ((U * Uᵀ)⁻¹).leadingPrincipalMinor hp * (A⁻¹).leadingPrincipalMinor hp := by
  have hUinv : U⁻¹.IsUpperTriangular := hU.inv hUdet
  rw [show (U * A * Uᵀ)⁻¹ = (U⁻¹)ᵀ * A⁻¹ * U⁻¹ by
      rw [mul_inv_rev, mul_inv_rev, ← transpose_nonsing_inv, Matrix.mul_assoc],
    show (U * Uᵀ)⁻¹ = (U⁻¹)ᵀ * U⁻¹ by rw [mul_inv_rev, ← transpose_nonsing_inv]]
  exact leadingPrincipalMinor_flank_eq_mul hUinv.transpose hUinv hp

/-- For upper-triangular invertible `U` over a field, the leading `p × p` minor of `(U * Uᵀ)⁻¹`
is `∏ i : Fin p, (U i i)⁻¹ ^ 2`. -/
theorem IsUpperTriangular.leadingPrincipalMinor_inv_mul_transpose {K : Type*} [Field K]
    {U : Matrix (Fin m) (Fin m) K} (hU : U.IsUpperTriangular) (hUdet : IsUnit U.det) (hp : p ≤ m) :
    ((U * Uᵀ)⁻¹).leadingPrincipalMinor hp =
      ∏ i : Fin p, (U (Fin.castLE hp i) (Fin.castLE hp i))⁻¹ ^ 2 := by
  have hUinvT : (U⁻¹)ᵀ.IsLowerTriangular := (hU.inv hUdet).transpose
  rw [show (U * Uᵀ)⁻¹ = (U⁻¹)ᵀ * ((U⁻¹)ᵀ)ᵀ by
      rw [mul_inv_rev, ← transpose_nonsing_inv, transpose_transpose],
    hUinvT.leadingPrincipalMinor_mul_transpose hp]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [Matrix.transpose_apply, hU.inv_apply_diag hUdet (Fin.castLE hp i), Ring.inverse_eq_inv']

end TriangularLeading

/-! ### 4. Weight differences and generalized powers -/

section WeightDiff

/-- Successive difference `κ i - κ (i + 1)` of `κ : Fin m → G`, with `κ m = 0`. -/
def weightDiff {G : Type*} [Sub G] [Zero G] {m : ℕ} (κ : Fin m → G) (i : Fin m) : G :=
  κ i - if h : i.val + 1 < m then κ ⟨i.val + 1, h⟩ else 0

theorem weightDiff_def {G : Type*} [Sub G] [Zero G] {m : ℕ} (κ : Fin m → G) (i : Fin m) :
    weightDiff κ i = κ i - if h : i.val + 1 < m then κ ⟨i.val + 1, h⟩ else 0 := rfl

@[simp, grind =]
theorem weightDiff_castSucc {G : Type*} [Sub G] [Zero G] {n : ℕ} (κ : Fin (n + 1) → G)
    (i : Fin n) : weightDiff κ i.castSucc = κ i.castSucc - κ i.succ := by
  have hi : i.castSucc.val + 1 < n + 1 := Nat.succ_lt_succ i.isLt
  rw [weightDiff_def, dite_eq_left_of_eq_true (eq_true hi)]; rfl

@[simp, grind =]
theorem weightDiff_last {G : Type*} [SubNegZeroMonoid G] {n : ℕ} (κ : Fin (n + 1) → G) :
    weightDiff κ (Fin.last n) = κ (Fin.last n) := by
  rw [weightDiff_def, dite_eq_right_of_eq_false (eq_false (by simp)), sub_zero]

@[simp]
theorem weightDiff_zero {G : Type*} [SubNegZeroMonoid G] {m : ℕ} (i : Fin m) :
    weightDiff (0 : Fin m → G) i = 0 := by rw [weightDiff_def]; split_ifs <;> simp

@[simp]
theorem weightDiff_neg {G : Type*} [AddCommGroup G] {m : ℕ} (κ : Fin m → G) (i : Fin m) :
    weightDiff (-κ) i = -weightDiff κ i := by
  rw [weightDiff_def, weightDiff_def]; split_ifs <;> simp only [Pi.neg_apply] <;> abel

@[simp]
theorem weightDiff_add {G : Type*} [AddCommGroup G] {m : ℕ} (κ τ : Fin m → G) (i : Fin m) :
    weightDiff (κ + τ) i = weightDiff κ i + weightDiff τ i := by
  rw [weightDiff_def, weightDiff_def, weightDiff_def]
  split_ifs <;> simp only [Pi.add_apply] <;> abel

/-- Telescoping summation-by-parts identity: summing `weightDiff κ i` over `i ≥ j` gives `κ j`. -/
theorem sum_weightDiff_ge {G : Type*} [AddCommGroup G] {m : ℕ} (κ : Fin m → G) (j : Fin m) :
    (∑ i : Fin m with j ≤ i, weightDiff κ i) = κ j := by
  induction m with
  | zero => exact j.elim0
  | succ n ih =>
    rw [Finset.sum_filter, Fin.sum_univ_castSucc]
    cases j using Fin.lastCases with
    | last =>
      rw [Finset.sum_eq_zero fun i _ ↦ by simp [not_le_of_gt (Fin.castSucc_lt_last i)], zero_add]
      simp [weightDiff_last]
    | cast j =>
      have hcast :
          (∑ i : Fin n, if j.castSucc ≤ i.castSucc then weightDiff κ i.castSucc else 0) =
            ∑ i : Fin n with j ≤ i, (weightDiff (fun r : Fin n ↦ κ r.castSucc) i -
              if i.val + 1 = n then κ (Fin.last n) else 0) := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Fin.castSucc_le_castSucc_iff]
        by_cases hji : j ≤ i
        · simp only [hji, ↓reduceIte]; rw [weightDiff_castSucc, weightDiff_def]
          by_cases hi : i.val + 1 = n
          · rw [dite_eq_right_of_eq_false (eq_false (by omega)), sub_zero]
            simp only [hi, ↓reduceIte, show i.succ = Fin.last n from Fin.ext (by simp [hi])]
          · rw [dite_eq_left_of_eq_true (eq_true (by omega))]; simp only [hi, ↓reduceIte, sub_zero]
            rfl
        · simp [hji]
      rw [hcast, Finset.sum_sub_distrib, ih (fun r : Fin n ↦ κ r.castSucc) j]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact j.elim0
      · have hlast : (∑ i : Fin n with j ≤ i, if i.val + 1 = n then κ (Fin.last n) else 0) =
            κ (Fin.last n) := by
          rw [Finset.sum_eq_single ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩]
          · simp [Nat.sub_add_cancel hn]
          · intro b _ hb; simp [show b.val + 1 ≠ n from fun h ↦ hb (Fin.ext (by dsimp; omega))]
          · exact fun hnot ↦ (hnot (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Fin.le_def.mpr (Nat.le_sub_one_of_lt j.isLt)⟩)).elim
        simp [hlast, Fin.le_last, weightDiff_last]

/-- Weighted telescoping identity: `∑ i, (i.val + 1) • weightDiff κ i = ∑ i, κ i`. -/
theorem sum_succ_nsmul_weightDiff {G : Type*} [AddCommGroup G] {m : ℕ} (κ : Fin m → G) :
    (∑ i : Fin m, (i.val + 1) • weightDiff κ i) = ∑ i : Fin m, κ i := by
  have hstep (i : Fin m) : (i.val + 1) • weightDiff κ i =
      ∑ j : Fin m with j ≤ i, weightDiff κ i := by
    rw [Finset.sum_const]; congr 1
    rw [Finset.card_bij (t := Finset.range (i.val + 1)) (fun j _ ↦ j.val)
      (fun j hj ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_filter.mp hj).2)))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) i.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.le_def.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hk))⟩, rfl⟩),
      Finset.card_range]
  simp_rw [hstep, Finset.sum_filter]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_filter, sum_weightDiff_ge]

end WeightDiff

section GeneralizedPowerDefs

private lemma prod_weightDiff_eq_det_mul_prod {R G M : Type*} [CommRing R] [SubNegZeroMonoid G]
    [CommMonoid M] (P : R → G → M) {n : ℕ} (κ : Fin (n + 1) → G)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    (∏ i : Fin (n + 1), P (A.leadingPrincipalMinor (Nat.succ_le_of_lt i.isLt)) (weightDiff κ i)) =
      P A.det (κ (Fin.last n)) *
        ∏ i : Fin n,
          P (A.leadingPrincipalMinor (Nat.succ_le_of_lt i.castSucc.isLt))
            (κ i.castSucc - κ i.succ) := by
  rw [Fin.prod_univ_castSucc, mul_comm]; congr 1
  · rw [Subsingleton.elim (Nat.succ_le_of_lt (Fin.last n).isLt) le_rfl,
      leadingPrincipalMinor_self, weightDiff_last]
  · exact Finset.prod_congr rfl fun i _ ↦ by rw [weightDiff_castSucc]

private lemma prod_weightDiff_fin_one {R G M : Type*} [CommRing R] [SubNegZeroMonoid G]
    [CommMonoid M] (P : R → G → M) (κ : Fin 1 → G) (A : Matrix (Fin 1) (Fin 1) R) :
    (∏ i : Fin 1, P (A.leadingPrincipalMinor (Nat.succ_le_of_lt i.isLt)) (weightDiff κ i)) =
      P (A 0 0) (κ 0) := by
  rw [Fin.prod_univ_one]
  change P (A.leadingPrincipalMinor le_rfl) (weightDiff κ (Fin.last 0)) = P (A 0 0) (κ 0)
  rw [leadingPrincipalMinor_fin_one, weightDiff_last]; rfl

/-- The real **generalized power** (highest weight vector) of `A` with weight `κ : Fin m → ℝ`. -/
noncomputable def realGeneralizedPower {m : ℕ} (κ : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ) :
    ℝ :=
  ∏ i : Fin m, (A.leadingPrincipalMinor (Nat.succ_le_of_lt i.isLt)) ^
    (κ i - if h : i.val + 1 < m then κ ⟨i.val + 1, h⟩ else 0)

theorem realGeneralizedPower_def {m : ℕ} (κ : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ) :
    realGeneralizedPower κ A =
      ∏ i : Fin m, (A.leadingPrincipalMinor (Nat.succ_le_of_lt i.isLt)) ^
        (κ i - if h : i.val + 1 < m then κ ⟨i.val + 1, h⟩ else 0) := rfl

theorem realGeneralizedPower_eq_prod_weightDiff {m : ℕ} (κ : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) :
    realGeneralizedPower κ A =
      ∏ i : Fin m, (A.leadingPrincipalMinor (Nat.succ_le_of_lt i.isLt)) ^ weightDiff κ i := rfl

/-- The complex **generalized power** (highest weight vector) of `A` with weight `κ : Fin m → ℂ`. -/
noncomputable def complexGeneralizedPower {m : ℕ} (κ : Fin m → ℂ) (A : Matrix (Fin m) (Fin m) ℂ) :
    ℂ :=
  ∏ i : Fin m, (A.leadingPrincipalMinor (Nat.succ_le_of_lt i.isLt)) ^
    (κ i - if h : i.val + 1 < m then κ ⟨i.val + 1, h⟩ else 0)

theorem complexGeneralizedPower_def {m : ℕ} (κ : Fin m → ℂ) (A : Matrix (Fin m) (Fin m) ℂ) :
    complexGeneralizedPower κ A =
      ∏ i : Fin m, (A.leadingPrincipalMinor (Nat.succ_le_of_lt i.isLt)) ^
        (κ i - if h : i.val + 1 < m then κ ⟨i.val + 1, h⟩ else 0) := rfl

theorem complexGeneralizedPower_eq_prod_weightDiff {m : ℕ} (κ : Fin m → ℂ)
    (A : Matrix (Fin m) (Fin m) ℂ) :
    complexGeneralizedPower κ A =
      ∏ i : Fin m, (A.leadingPrincipalMinor (Nat.succ_le_of_lt i.isLt)) ^ weightDiff κ i := rfl

/-- The algebraic integer-weight **generalized power** of `A` over a field `K`. -/
def intGeneralizedPower {m : ℕ} {K : Type*} [Field K] (κ : Fin m → ℤ)
    (A : Matrix (Fin m) (Fin m) K) : K :=
  ∏ i : Fin m, (A.leadingPrincipalMinor (Nat.succ_le_of_lt i.isLt)) ^
    (κ i - if h : i.val + 1 < m then κ ⟨i.val + 1, h⟩ else 0)

theorem intGeneralizedPower_def {m : ℕ} {K : Type*} [Field K] (κ : Fin m → ℤ)
    (A : Matrix (Fin m) (Fin m) K) :
    intGeneralizedPower κ A =
      ∏ i : Fin m, (A.leadingPrincipalMinor (Nat.succ_le_of_lt i.isLt)) ^
        (κ i - if h : i.val + 1 < m then κ ⟨i.val + 1, h⟩ else 0) := rfl

theorem intGeneralizedPower_eq_prod_weightDiff {m : ℕ} {K : Type*} [Field K] (κ : Fin m → ℤ)
    (A : Matrix (Fin m) (Fin m) K) :
    intGeneralizedPower κ A =
      ∏ i : Fin m, (A.leadingPrincipalMinor (Nat.succ_le_of_lt i.isLt)) ^ weightDiff κ i := rfl

@[simp]
theorem realGeneralizedPower_zero_dim (κ : Fin 0 → ℝ) (A : Matrix (Fin 0) (Fin 0) ℝ) :
    realGeneralizedPower κ A = 1 := by simp [realGeneralizedPower_def]

@[simp]
theorem complexGeneralizedPower_zero_dim (κ : Fin 0 → ℂ) (A : Matrix (Fin 0) (Fin 0) ℂ) :
    complexGeneralizedPower κ A = 1 := by simp [complexGeneralizedPower_def]

@[simp]
theorem intGeneralizedPower_zero_dim {K : Type*} [Field K] (κ : Fin 0 → ℤ)
    (A : Matrix (Fin 0) (Fin 0) K) : intGeneralizedPower κ A = 1 := by
  simp [intGeneralizedPower_def]

@[simp]
theorem realGeneralizedPower_fin_one (κ : Fin 1 → ℝ) (A : Matrix (Fin 1) (Fin 1) ℝ) :
    realGeneralizedPower κ A = (A 0 0) ^ (κ 0) := prod_weightDiff_fin_one (· ^ ·) κ A

@[simp]
theorem complexGeneralizedPower_fin_one (κ : Fin 1 → ℂ) (A : Matrix (Fin 1) (Fin 1) ℂ) :
    complexGeneralizedPower κ A = (A 0 0) ^ (κ 0) := prod_weightDiff_fin_one (· ^ ·) κ A

@[simp]
theorem intGeneralizedPower_fin_one {K : Type*} [Field K] (κ : Fin 1 → ℤ)
    (A : Matrix (Fin 1) (Fin 1) K) : intGeneralizedPower κ A = (A 0 0) ^ (κ 0) :=
  prod_weightDiff_fin_one (· ^ ·) κ A

/-- Separation of the top determinant factor in `Matrix.realGeneralizedPower` for `m = n + 1`. -/
theorem realGeneralizedPower_eq_det_mul_prod {n : ℕ} (κ : Fin (n + 1) → ℝ)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    realGeneralizedPower κ A = A.det ^ κ (Fin.last n) *
      ∏ i : Fin n, (A.leadingPrincipalMinor (Nat.succ_le_of_lt i.castSucc.isLt)) ^
        (κ i.castSucc - κ i.succ) := prod_weightDiff_eq_det_mul_prod (· ^ ·) κ A

/-- Separation of the top determinant factor in `Matrix.complexGeneralizedPower` for `m = n + 1`. -/
theorem complexGeneralizedPower_eq_det_mul_prod {n : ℕ} (κ : Fin (n + 1) → ℂ)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    complexGeneralizedPower κ A = A.det ^ κ (Fin.last n) *
      ∏ i : Fin n, (A.leadingPrincipalMinor (Nat.succ_le_of_lt i.castSucc.isLt)) ^
        (κ i.castSucc - κ i.succ) := prod_weightDiff_eq_det_mul_prod (· ^ ·) κ A

/-- Separation of the top determinant factor in `Matrix.intGeneralizedPower` for `m = n + 1`. -/
theorem intGeneralizedPower_eq_det_mul_prod {n : ℕ} {K : Type*} [Field K] (κ : Fin (n + 1) → ℤ)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    intGeneralizedPower κ A = A.det ^ κ (Fin.last n) *
      ∏ i : Fin n, (A.leadingPrincipalMinor (Nat.succ_le_of_lt i.castSucc.isLt)) ^
        (κ i.castSucc - κ i.succ) := prod_weightDiff_eq_det_mul_prod (· ^ ·) κ A

/-- Unconditional compatibility of `realGeneralizedPower` with `intGeneralizedPower`. -/
theorem realGeneralizedPower_intCast {m : ℕ} (κ : Fin m → ℤ) (A : Matrix (Fin m) (Fin m) ℝ) :
    realGeneralizedPower (fun i ↦ (κ i : ℝ)) A = intGeneralizedPower κ A :=
  Finset.prod_congr rfl fun i _ ↦ by
    have hexp : ((κ i : ℝ) - if h : i.val + 1 < m then (κ ⟨i.val + 1, h⟩ : ℝ) else 0) =
        ((κ i - if h : i.val + 1 < m then κ ⟨i.val + 1, h⟩ else 0 : ℤ) : ℝ) := by split_ifs <;> simp
    rw [hexp, Real.rpow_intCast]

/-- Unconditional compatibility of `complexGeneralizedPower` with `intGeneralizedPower`. -/
theorem complexGeneralizedPower_intCast {m : ℕ} (κ : Fin m → ℤ) (A : Matrix (Fin m) (Fin m) ℂ) :
    complexGeneralizedPower (fun i ↦ (κ i : ℂ)) A = intGeneralizedPower κ A :=
  Finset.prod_congr rfl fun i _ ↦ by
    have hexp : ((κ i : ℂ) - if h : i.val + 1 < m then (κ ⟨i.val + 1, h⟩ : ℂ) else 0) =
        ((κ i - if h : i.val + 1 < m then κ ⟨i.val + 1, h⟩ else 0 : ℤ) : ℂ) := by split_ifs <;> simp
    rw [hexp, Complex.cpow_intCast]

/-- Compatibility of `complexGeneralizedPower` with `realGeneralizedPower` when leading minors are
nonnegative. -/
theorem complexGeneralizedPower_ofReal_of_nonneg {m : ℕ} (κ : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : ∀ i : Fin m, 0 ≤ A.leadingPrincipalMinor (Nat.succ_le_of_lt i.isLt)) :
    complexGeneralizedPower (fun i ↦ (κ i : ℂ)) (A.map Complex.ofReal) =
      (realGeneralizedPower κ A : ℂ) := by
  rw [complexGeneralizedPower_def, realGeneralizedPower_def, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hmap : (A.map Complex.ofReal).leadingPrincipalMinor (Nat.succ_le_of_lt i.isLt) =
      ((A.leadingPrincipalMinor (Nat.succ_le_of_lt i.isLt) : ℝ) : ℂ) :=
    leadingPrincipalMinor_map Complex.ofRealHom A (Nat.succ_le_of_lt i.isLt)
  have hexp : ((κ i : ℂ) - if h : i.val + 1 < m then (κ ⟨i.val + 1, h⟩ : ℂ) else 0) =
      ((κ i - if h : i.val + 1 < m then κ ⟨i.val + 1, h⟩ else 0 : ℝ) : ℂ) := by split_ifs <;> simp
  rw [hmap, hexp, ← Complex.ofReal_cpow (hA i)]

/-- Compatibility of `complexGeneralizedPower` with `realGeneralizedPower` on `A.PosDef`. -/
theorem complexGeneralizedPower_ofReal {m : ℕ} (κ : Fin m → ℝ) {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) :
    complexGeneralizedPower (fun i ↦ (κ i : ℂ)) (A.map Complex.ofReal) =
      (realGeneralizedPower κ A : ℂ) :=
  complexGeneralizedPower_ofReal_of_nonneg κ A
    fun i ↦ (hA.leadingPrincipalMinor_pos (Nat.succ_le_of_lt i.isLt)).le

end GeneralizedPowerDefs

/-! ### 5. Diagonal and triangular Gram evaluations -/

section DiagonalAndGram

private lemma prod_initial_pow_weightDiff {B M G : Type*} [CommMonoid B] [CommMonoid M]
    [AddCommGroup G] (P : B → G → M) (h1 : ∀ g, P 1 g = 1)
    (hmul : ∀ x y g, P (x * y) g = P x g * P y g) {m : ℕ} (d : Fin m → B)
    (hd0 : ∀ j, P (d j) 0 = 1) (hdadd : ∀ j g h, P (d j) (g + h) = P (d j) g * P (d j) h)
    (κ : Fin m → G) :
    (∏ i : Fin m, P (∏ j : Fin (i.val + 1), d (Fin.castLE (Nat.succ_le_of_lt i.isLt) j))
      (weightDiff κ i)) = ∏ j : Fin m, P (d j) (κ j) := by
  have hprod_base : ∀ {r : ℕ} (s : Finset (Fin r)) (f : Fin r → B) (g : G),
      P (∏ k ∈ s, f k) g = ∏ k ∈ s, P (f k) g := fun s f g ↦ by
    induction s using Finset.induction_on with
    | empty => simp [h1]
    | insert a s has ih => rw [Finset.prod_insert has, Finset.prod_insert has, hmul, ih]
  have hterm (i : Fin m) :
      P (∏ j : Fin (i.val + 1), d (Fin.castLE (Nat.succ_le_of_lt i.isLt) j)) (weightDiff κ i) =
        ∏ j : Fin m, if j ≤ i then P (d j) (weightDiff κ i) else 1 := by
    rw [hprod_base, ← Finset.prod_filter]
    exact Finset.prod_bij (fun j _ ↦ Fin.castLE (Nat.succ_le_of_lt i.isLt) j)
      (fun j _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Fin.le_def.mpr (Nat.le_of_lt_succ j.isLt)⟩)
      (fun _ _ _ _ h ↦ Fin.castLE_injective _ h)
      (fun k hk ↦ ⟨⟨k.val, Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_filter.mp hk).2)⟩,
        Finset.mem_univ _, by ext; rfl⟩)
      (fun _ _ ↦ rfl)
  simp_rw [hterm]; rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ ↦ ?_; rw [← Finset.prod_filter]
  have hsum_exp : ∀ s : Finset (Fin m),
      (∏ i ∈ s, P (d j) (weightDiff κ i)) = P (d j) (∑ i ∈ s, weightDiff κ i) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [hd0]
    | insert a s has ih => rw [Finset.prod_insert has, Finset.sum_insert has, hdadd, ih]
  rw [hsum_exp, sum_weightDiff_ge]

/-- On a positive diagonal real matrix, `realGeneralizedPower` evaluates to `∏ i, (d i) ^ (κ i)`. -/
theorem realGeneralizedPower_diagonal {m : ℕ} (κ : Fin m → ℝ) {d : Fin m → ℝ}
    (hd : ∀ i, 0 < d i) :
    realGeneralizedPower κ (diagonal d) = ∏ i : Fin m, (d i) ^ (κ i) := by
  let P : ℝ≥0 → ℝ → ℝ := fun x g ↦ (x : ℝ) ^ g
  let d' : Fin m → ℝ≥0 := fun i ↦ ⟨d i, (hd i).le⟩
  have h :=
    prod_initial_pow_weightDiff P Real.one_rpow
      (fun x y _ ↦ Real.mul_rpow x.val_nonneg y.val_nonneg)
      d' (fun _ ↦ Real.rpow_zero _) (fun j g h ↦ Real.rpow_add (hd j) g h) κ
  rw [realGeneralizedPower_eq_prod_weightDiff]; simp_rw [leadingPrincipalMinor_diagonal]
  refine (Finset.prod_congr rfl fun _ _ ↦ ?_).trans h
  dsimp only [P]; rw [NNReal.coe_prod]; rfl

/-- On a nonzero diagonal matrix over a field, `intGeneralizedPower` is `∏ i, (d i) ^ (κ i)`. -/
theorem intGeneralizedPower_diagonal {m : ℕ} {K : Type*} [Field K] (κ : Fin m → ℤ) {d : Fin m → K}
    (hd : ∀ i, d i ≠ 0) :
    intGeneralizedPower κ (diagonal d) = ∏ i : Fin m, (d i) ^ (κ i) := by
  rw [intGeneralizedPower_eq_prod_weightDiff]; simp_rw [leadingPrincipalMinor_diagonal]
  exact prod_initial_pow_weightDiff (fun x : K ↦ fun g : ℤ ↦ x ^ g) _root_.one_zpow
    (fun x y g ↦ mul_zpow x y g) d (fun _ ↦ zpow_zero _) (fun j g h ↦ zpow_add₀ (hd j) g h) κ

/-- On a complex diagonal matrix with positive real entries, `complexGeneralizedPower` is
`∏ i, (d i : ℂ) ^ (κ i)`. -/
theorem complexGeneralizedPower_diagonal_of_pos {m : ℕ} (κ : Fin m → ℂ) {d : Fin m → ℝ}
    (hd : ∀ i, 0 < d i) :
    complexGeneralizedPower κ (diagonal fun i ↦ (d i : ℂ)) =
      ∏ i : Fin m, (d i : ℂ) ^ (κ i) := by
  let P : ℝ≥0 → ℂ → ℂ := fun x z ↦ ((x : ℝ) : ℂ) ^ z
  let d' : Fin m → ℝ≥0 := fun i ↦ ⟨d i, (hd i).le⟩
  have hmul : ∀ x y : ℝ≥0, ∀ z : ℂ, P (x * y) z = P x z * P y z := fun x y z ↦ by
    dsimp only [P]; rw [NNReal.coe_mul, Complex.ofReal_mul]
    exact Complex.ofReal_mul_cpow x.val_nonneg (y : ℂ) z
  have h := prod_initial_pow_weightDiff P (fun z ↦ by simp [P]) hmul d'
    (fun _ ↦ Complex.cpow_zero _)
    (fun j g h ↦ Complex.cpow_add g h (Complex.ofReal_ne_zero.mpr (hd j).ne')) κ
  rw [complexGeneralizedPower_eq_prod_weightDiff]; simp_rw [leadingPrincipalMinor_diagonal]
  refine (Finset.prod_congr rfl fun _ _ ↦ ?_).trans h
  dsimp only [P]; rw [NNReal.coe_prod, Complex.ofReal_prod]; rfl

/-- Lower-triangular Gram evaluation: `q_κ(L * Lᵀ) = ∏ i, (L i i) ^ (2 * κ i)` for positive
diagonal entries. -/
theorem realGeneralizedPower_mul_transpose_of_isLowerTriangular {m : ℕ} (κ : Fin m → ℝ)
    {L : Matrix (Fin m) (Fin m) ℝ} (hL : L.IsLowerTriangular) (hdiag : ∀ i, 0 < L i i) :
    realGeneralizedPower κ (L * Lᵀ) = ∏ i : Fin m, (L i i) ^ (2 * κ i) := by
  have hdiag_eq : realGeneralizedPower κ (L * Lᵀ) =
      realGeneralizedPower κ (diagonal fun i ↦ (L i i) ^ 2) :=
    Finset.prod_congr rfl fun _ _ ↦ by
      rw [hL.leadingPrincipalMinor_mul_transpose, leadingPrincipalMinor_diagonal]
  rw [hdiag_eq, realGeneralizedPower_diagonal κ fun i ↦ sq_pos_of_pos (hdiag i)]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [← Real.rpow_natCast (L i i) 2, ← Real.rpow_mul (hdiag i).le, Nat.cast_ofNat]

/-- Upper-triangular inverse Gram evaluation: `q_κ((U * Uᵀ)⁻¹) = ∏ i, (U i i) ^ (-2 * κ i)` for
positive diagonal entries. -/
theorem realGeneralizedPower_inv_mul_transpose_of_isUpperTriangular {m : ℕ} (κ : Fin m → ℝ)
    {U : Matrix (Fin m) (Fin m) ℝ} (hU : U.IsUpperTriangular) (hdiag : ∀ i, 0 < U i i) :
    realGeneralizedPower κ ((U * Uᵀ)⁻¹) = ∏ i : Fin m, (U i i) ^ (-2 * κ i) := by
  have hUdet : IsUnit U.det := by
    rw [det_of_isUpperTriangular hU, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hdiag i).ne'
  have hdiag_eq : realGeneralizedPower κ ((U * Uᵀ)⁻¹) =
      realGeneralizedPower κ (diagonal fun i ↦ (U i i)⁻¹ ^ 2) :=
    Finset.prod_congr rfl fun _ _ ↦ by
      rw [hU.leadingPrincipalMinor_inv_mul_transpose hUdet, leadingPrincipalMinor_diagonal]
  rw [hdiag_eq, realGeneralizedPower_diagonal κ fun i ↦ sq_pos_of_pos (inv_pos.mpr (hdiag i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hbase : (U i i)⁻¹ ^ (2 : ℕ) = (U i i) ^ (-2 : ℝ) := by
    rw [inv_pow, ← Real.rpow_natCast (U i i) 2, ← Real.rpow_neg (hdiag i).le, Nat.cast_ofNat]
  rw [hbase, ← Real.rpow_mul (hdiag i).le]

end DiagonalAndGram

/-! ### 6. Negated weights, constant weights, additivity, and scalar homogeneity -/

section AlgebraicProperties

/-- Negating the weight tuple inverts `realGeneralizedPower` when leading minors are nonnegative. -/
theorem realGeneralizedPower_neg_of_nonneg {m : ℕ} (κ : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : ∀ i : Fin m, 0 ≤ A.leadingPrincipalMinor (Nat.succ_le_of_lt i.isLt)) :
    realGeneralizedPower (-κ) A = (realGeneralizedPower κ A)⁻¹ := by
  rw [realGeneralizedPower_eq_prod_weightDiff, realGeneralizedPower_eq_prod_weightDiff,
    ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [weightDiff_neg, Real.rpow_neg (hA i)]

/-- Negating the weight tuple inverts `realGeneralizedPower` on positive-definite matrices. -/
theorem realGeneralizedPower_neg {m : ℕ} (κ : Fin m → ℝ) {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) : realGeneralizedPower (-κ) A = (realGeneralizedPower κ A)⁻¹ :=
  realGeneralizedPower_neg_of_nonneg κ A
    fun i ↦ (hA.leadingPrincipalMinor_pos (Nat.succ_le_of_lt i.isLt)).le

/-- Unconditional inversion under weight negation for `intGeneralizedPower` over any field. -/
theorem intGeneralizedPower_neg {m : ℕ} {K : Type*} [Field K] (κ : Fin m → ℤ)
    (A : Matrix (Fin m) (Fin m) K) : intGeneralizedPower (-κ) A = (intGeneralizedPower κ A)⁻¹ := by
  rw [intGeneralizedPower_eq_prod_weightDiff, intGeneralizedPower_eq_prod_weightDiff,
    ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [weightDiff_neg, _root_.zpow_neg]

private lemma diagonal_inv_eq_diagonal_inv {m : ℕ} {K : Type*} [Field K] {d : Fin m → K}
    (hd : ∀ i, d i ≠ 0) : (diagonal d)⁻¹ = diagonal fun i ↦ (d i)⁻¹ :=
  Matrix.inv_eq_right_inv <| by
    rw [diagonal_mul_diagonal]
    convert diagonal_one (n := Fin m) (α := K) with i; exact mul_inv_cancel₀ (hd i)

/-- On the inverse of a positive diagonal real matrix, `q_κ((diag d)⁻¹) = (q_κ(diag d))⁻¹`. -/
theorem realGeneralizedPower_diagonal_inv {m : ℕ} (κ : Fin m → ℝ) {d : Fin m → ℝ}
    (hd : ∀ i, 0 < d i) :
    realGeneralizedPower κ (diagonal d)⁻¹ = (realGeneralizedPower κ (diagonal d))⁻¹ := by
  rw [diagonal_inv_eq_diagonal_inv fun i ↦ (hd i).ne',
    realGeneralizedPower_diagonal κ fun i ↦ inv_pos.mpr (hd i),
    realGeneralizedPower_diagonal κ hd, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ Real.inv_rpow (hd i).le (κ i)

/-- On the inverse of a nonzero diagonal matrix over a field,
`intGeneralizedPower κ (diagonal d)⁻¹ = (intGeneralizedPower κ (diagonal d))⁻¹`. -/
theorem intGeneralizedPower_diagonal_inv {m : ℕ} {K : Type*} [Field K] (κ : Fin m → ℤ)
    {d : Fin m → K} (hd : ∀ i, d i ≠ 0) :
    intGeneralizedPower κ (diagonal d)⁻¹ = (intGeneralizedPower κ (diagonal d))⁻¹ := by
  rw [diagonal_inv_eq_diagonal_inv hd,
    intGeneralizedPower_diagonal κ fun i ↦ inv_ne_zero (hd i),
    intGeneralizedPower_diagonal κ hd, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ _root_.inv_zpow (d i) (κ i)

@[simp]
theorem realGeneralizedPower_zero {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    realGeneralizedPower 0 A = 1 := by rw [realGeneralizedPower_eq_prod_weightDiff]; simp

@[simp]
theorem complexGeneralizedPower_zero {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    complexGeneralizedPower 0 A = 1 := by rw [complexGeneralizedPower_eq_prod_weightDiff]; simp

@[simp]
theorem intGeneralizedPower_zero {m : ℕ} {K : Type*} [Field K] (A : Matrix (Fin m) (Fin m) K) :
    intGeneralizedPower 0 A = 1 := by rw [intGeneralizedPower_eq_prod_weightDiff]; simp

/-- At a constant weight `(p, ..., p)`, `realGeneralizedPower` is `A.det ^ p`. -/
theorem realGeneralizedPower_const {m : ℕ} (p : ℝ) (A : Matrix (Fin m) (Fin m) ℝ) :
    realGeneralizedPower (fun _ ↦ p) A = A.det ^ p := by
  cases m with
  | zero => simp
  | succ n =>
    rw [realGeneralizedPower_eq_det_mul_prod,
      Finset.prod_eq_one fun _ _ ↦ by rw [sub_self, Real.rpow_zero], mul_one]

/-- At a constant weight `(p, ..., p)`, `complexGeneralizedPower` is `A.det ^ p`. -/
theorem complexGeneralizedPower_const {m : ℕ} (p : ℂ) (A : Matrix (Fin m) (Fin m) ℂ) :
    complexGeneralizedPower (fun _ ↦ p) A = A.det ^ p := by
  cases m with
  | zero => simp
  | succ n =>
    rw [complexGeneralizedPower_eq_det_mul_prod,
      Finset.prod_eq_one fun _ _ ↦ by rw [sub_self, Complex.cpow_zero], mul_one]

/-- At a constant weight `(p, ..., p)`, `intGeneralizedPower` is `A.det ^ p`. -/
theorem intGeneralizedPower_const {m : ℕ} {K : Type*} [Field K] (p : ℤ)
    (A : Matrix (Fin m) (Fin m) K) : intGeneralizedPower (fun _ ↦ p) A = A.det ^ p := by
  cases m with
  | zero => simp
  | succ n =>
    rw [intGeneralizedPower_eq_det_mul_prod,
      Finset.prod_eq_one fun _ _ ↦ by rw [sub_self, zpow_zero], mul_one]

/-- Weight additivity `q_{κ + τ}(A) = q_κ(A) * q_τ(A)` when all leading minors are positive. -/
theorem realGeneralizedPower_add_of_pos {m : ℕ} (κ τ : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : ∀ i : Fin m, 0 < A.leadingPrincipalMinor (Nat.succ_le_of_lt i.isLt)) :
    realGeneralizedPower (κ + τ) A = realGeneralizedPower κ A * realGeneralizedPower τ A := by
  rw [realGeneralizedPower_eq_prod_weightDiff, realGeneralizedPower_eq_prod_weightDiff,
    realGeneralizedPower_eq_prod_weightDiff, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [weightDiff_add, Real.rpow_add (hA i)]

/-- Weight additivity `q_{κ + τ}(A) = q_κ(A) * q_τ(A)` on positive-definite real matrices. -/
theorem realGeneralizedPower_add {m : ℕ} (κ τ : Fin m → ℝ) {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) :
    realGeneralizedPower (κ + τ) A = realGeneralizedPower κ A * realGeneralizedPower τ A :=
  realGeneralizedPower_add_of_pos κ τ A
    fun i ↦ hA.leadingPrincipalMinor_pos (Nat.succ_le_of_lt i.isLt)

/-- Weight additivity `q_{κ + τ}(A) = q_κ(A) * q_τ(A)` for `intGeneralizedPower` when all leading
principal minors are nonzero. -/
theorem intGeneralizedPower_add {m : ℕ} {K : Type*} [Field K] (κ τ : Fin m → ℤ)
    {A : Matrix (Fin m) (Fin m) K}
    (hA : ∀ i : Fin m, A.leadingPrincipalMinor (Nat.succ_le_of_lt i.isLt) ≠ 0) :
    intGeneralizedPower (κ + τ) A = intGeneralizedPower κ A * intGeneralizedPower τ A := by
  rw [intGeneralizedPower_eq_prod_weightDiff, intGeneralizedPower_eq_prod_weightDiff,
    intGeneralizedPower_eq_prod_weightDiff, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [weightDiff_add, zpow_add₀ (hA i)]

/-- Shifting `κ` by `(p, ..., p)` multiplies `realGeneralizedPower` by `A.det ^ p`. -/
theorem realGeneralizedPower_add_const {m : ℕ} (κ : Fin m → ℝ) (p : ℝ)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) :
    realGeneralizedPower (fun i ↦ κ i + p) A = A.det ^ p * realGeneralizedPower κ A := by
  change realGeneralizedPower (κ + fun _ ↦ p) A = A.det ^ p * realGeneralizedPower κ A
  rw [realGeneralizedPower_add κ (fun _ ↦ p) hA, realGeneralizedPower_const p A, mul_comm]

/-- Shifting `κ` by `(p, ..., p)` multiplies `intGeneralizedPower` by `A.det ^ p` for
`A.det ≠ 0`. -/
theorem intGeneralizedPower_add_const {m : ℕ} {K : Type*} [Field K] (κ : Fin m → ℤ)
    (p : ℤ) {A : Matrix (Fin m) (Fin m) K} (hdet : A.det ≠ 0) :
    intGeneralizedPower (fun i ↦ κ i + p) A = A.det ^ p * intGeneralizedPower κ A := by
  cases m with
  | zero => simp
  | succ n =>
    rw [intGeneralizedPower_eq_det_mul_prod, intGeneralizedPower_eq_det_mul_prod]
    simp_rw [show ∀ i : Fin n, (κ i.castSucc + p) - (κ i.succ + p) = κ i.castSucc - κ i.succ
      from fun _ ↦ by abel]
    rw [zpow_add₀ hdet, mul_comm (A.det ^ κ (Fin.last n)) (A.det ^ p), mul_assoc]

/-- Scalar homogeneity of degree `∑ i, κ i` for `intGeneralizedPower` when `c ≠ 0`. -/
theorem intGeneralizedPower_smul {m : ℕ} {K : Type*} [Field K] (κ : Fin m → ℤ) {c : K}
    (hc : c ≠ 0) (A : Matrix (Fin m) (Fin m) K) :
    intGeneralizedPower κ (c • A) = c ^ (∑ i : Fin m, κ i) * intGeneralizedPower κ A := by
  rw [intGeneralizedPower_eq_prod_weightDiff, intGeneralizedPower_eq_prod_weightDiff]
  simp_rw [leadingPrincipalMinor_smul, mul_zpow]; rw [Finset.prod_mul_distrib]; congr 1
  have hpow (i : Fin m) : (c ^ (i.val + 1)) ^ weightDiff κ i =
      c ^ ((i.val + 1) • weightDiff κ i) := by
    rw [← zpow_natCast c (i.val + 1), ← _root_.zpow_mul c ((i.val + 1 : ℕ) : ℤ) (weightDiff κ i),
      nsmul_eq_mul]
  simp_rw [hpow]
  have hprod_zpow : ∀ s : Finset (Fin m),
      (∏ i ∈ s, c ^ ((i.val + 1) • weightDiff κ i)) =
        c ^ (∑ i ∈ s, (i.val + 1) • weightDiff κ i) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s has ih => rw [Finset.prod_insert has, Finset.sum_insert has, zpow_add₀ hc, ih]
  rw [hprod_zpow, sum_succ_nsmul_weightDiff]

end AlgebraicProperties

/-! ### 7. Lower and upper triangular congruence multiplicativity -/

section TriangularCongruence

private lemma intGeneralizedPower_eq_mul_of_minor_eq_mul {m : ℕ} {K : Type*} [Field K]
    (κ : Fin m → ℤ) {M B C : Matrix (Fin m) (Fin m) K}
    (h : ∀ i : Fin m, M.leadingPrincipalMinor (Nat.succ_le_of_lt i.isLt) =
      B.leadingPrincipalMinor (Nat.succ_le_of_lt i.isLt) *
        C.leadingPrincipalMinor (Nat.succ_le_of_lt i.isLt)) :
    intGeneralizedPower κ M = intGeneralizedPower κ B * intGeneralizedPower κ C := by
  rw [intGeneralizedPower_eq_prod_weightDiff, intGeneralizedPower_eq_prod_weightDiff,
    intGeneralizedPower_eq_prod_weightDiff, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [h i, mul_zpow]

private lemma realGeneralizedPower_eq_mul_of_minor_eq_mul {m : ℕ} (κ : Fin m → ℝ)
    {M B C : Matrix (Fin m) (Fin m) ℝ}
    (h : ∀ i : Fin m, M.leadingPrincipalMinor (Nat.succ_le_of_lt i.isLt) =
      B.leadingPrincipalMinor (Nat.succ_le_of_lt i.isLt) *
        C.leadingPrincipalMinor (Nat.succ_le_of_lt i.isLt))
    (hB : ∀ i : Fin m, 0 ≤ B.leadingPrincipalMinor (Nat.succ_le_of_lt i.isLt))
    (hC : ∀ i : Fin m, 0 ≤ C.leadingPrincipalMinor (Nat.succ_le_of_lt i.isLt)) :
    realGeneralizedPower κ M = realGeneralizedPower κ B * realGeneralizedPower κ C := by
  rw [realGeneralizedPower_eq_prod_weightDiff, realGeneralizedPower_eq_prod_weightDiff,
    realGeneralizedPower_eq_prod_weightDiff, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [h i, Real.mul_rpow (hB i) (hC i)]

/-- Lower-triangular congruence multiplicativity of `realGeneralizedPower` when leading minors are
nonnegative: `q_κ(L * A * Lᵀ) = q_κ(L * Lᵀ) * q_κ(A)`. -/
theorem realGeneralizedPower_conj_of_isLowerTriangular_of_nonneg {m : ℕ} (κ : Fin m → ℝ)
    {L A : Matrix (Fin m) (Fin m) ℝ} (hL : L.IsLowerTriangular)
    (hA : ∀ i : Fin m, 0 ≤ A.leadingPrincipalMinor (Nat.succ_le_of_lt i.isLt)) :
    realGeneralizedPower κ (L * A * Lᵀ) =
      realGeneralizedPower κ (L * Lᵀ) * realGeneralizedPower κ A :=
  realGeneralizedPower_eq_mul_of_minor_eq_mul κ
    (fun i ↦ hL.leadingPrincipalMinor_transpose_conj (Nat.succ_le_of_lt i.isLt))
    (fun i ↦ by
      rw [hL.leadingPrincipalMinor_mul_transpose]; exact Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
    hA

/-- Lower-triangular congruence multiplicativity of `realGeneralizedPower` on `A.PosDef`. -/
theorem realGeneralizedPower_conj_of_isLowerTriangular {m : ℕ} (κ : Fin m → ℝ)
    {L A : Matrix (Fin m) (Fin m) ℝ} (hL : L.IsLowerTriangular) (hA : A.PosDef) :
    realGeneralizedPower κ (L * A * Lᵀ) =
      realGeneralizedPower κ (L * Lᵀ) * realGeneralizedPower κ A :=
  realGeneralizedPower_conj_of_isLowerTriangular_of_nonneg κ hL
    fun i ↦ (hA.leadingPrincipalMinor_pos (Nat.succ_le_of_lt i.isLt)).le

private lemma mul_inv_mul_inv_transpose_conj_eq_one {m : ℕ} {R : Type*} [CommRing R]
    {L : Matrix (Fin m) (Fin m) R} (hLdet : IsUnit L.det) : L * (L⁻¹ * (L⁻¹)ᵀ) * Lᵀ = 1 := by
  calc L * (L⁻¹ * (L⁻¹)ᵀ) * Lᵀ = (L * L⁻¹) * (L * L⁻¹)ᵀ := by
        rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [mul_nonsing_inv L hLdet, transpose_one, one_mul]

/-- Inverse lower-triangular congruence identity for `realGeneralizedPower`. -/
theorem realGeneralizedPower_inv_conj_of_isLowerTriangular {m : ℕ} (κ : Fin m → ℝ)
    {L A : Matrix (Fin m) (Fin m) ℝ} (hL : L.IsLowerTriangular) (hLdet : IsUnit L.det)
    (hA : A.PosDef) :
    realGeneralizedPower κ (L⁻¹ * A * (Lᵀ)⁻¹) =
      (realGeneralizedPower κ (L * Lᵀ))⁻¹ * realGeneralizedPower κ A := by
  have hLinv : L⁻¹.IsLowerTriangular := hL.inv hLdet
  rw [show L⁻¹ * A * (Lᵀ)⁻¹ = L⁻¹ * A * (L⁻¹)ᵀ by rw [transpose_nonsing_inv],
    realGeneralizedPower_conj_of_isLowerTriangular κ hLinv hA]; congr 1
  have hgram : realGeneralizedPower κ (L * (L⁻¹ * (L⁻¹)ᵀ) * Lᵀ) =
      realGeneralizedPower κ (L * Lᵀ) * realGeneralizedPower κ (L⁻¹ * (L⁻¹)ᵀ) :=
    realGeneralizedPower_conj_of_isLowerTriangular_of_nonneg κ hL fun i ↦ by
      rw [hLinv.leadingPrincipalMinor_mul_transpose]; exact Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
  have hone : realGeneralizedPower κ (1 : Matrix (Fin m) (Fin m) ℝ) = 1 :=
    Finset.prod_eq_one fun _ _ ↦ by rw [leadingPrincipalMinor_one, Real.one_rpow]
  rw [mul_inv_mul_inv_transpose_conj_eq_one hLdet, hone] at hgram
  exact eq_inv_of_mul_eq_one_right hgram.symm

/-- Upper-triangular inverse congruence multiplicativity of `realGeneralizedPower`. -/
theorem realGeneralizedPower_inv_conj_of_isUpperTriangular {m : ℕ} (κ : Fin m → ℝ)
    {U A : Matrix (Fin m) (Fin m) ℝ} (hU : U.IsUpperTriangular) (hUdet : IsUnit U.det)
    (hA : A.PosDef) :
    realGeneralizedPower κ ((U * A * Uᵀ)⁻¹) =
      realGeneralizedPower κ ((U * Uᵀ)⁻¹) * realGeneralizedPower κ A⁻¹ :=
  realGeneralizedPower_eq_mul_of_minor_eq_mul κ
    (fun i ↦ hU.leadingPrincipalMinor_inv_transpose_conj hUdet (Nat.succ_le_of_lt i.isLt))
    (fun i ↦ by
      rw [hU.leadingPrincipalMinor_inv_mul_transpose hUdet]
      exact Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
    (fun i ↦ (hA.inv.leadingPrincipalMinor_pos (Nat.succ_le_of_lt i.isLt)).le)

/-- Algebraic lower-triangular star-congruence multiplicativity of `intGeneralizedPower`. -/
theorem intGeneralizedPower_conjTranspose_conj_of_isLowerTriangular {m : ℕ} {K : Type*}
    [Field K] [StarRing K] (κ : Fin m → ℤ) {L A : Matrix (Fin m) (Fin m) K}
    (hL : L.IsLowerTriangular) :
    intGeneralizedPower κ (L * A * Lᴴ) =
      intGeneralizedPower κ (L * Lᴴ) * intGeneralizedPower κ A :=
  intGeneralizedPower_eq_mul_of_minor_eq_mul κ fun i ↦
    hL.leadingPrincipalMinor_conjTranspose_conj (Nat.succ_le_of_lt i.isLt)

/-- Algebraic lower-triangular transpose-congruence multiplicativity of `intGeneralizedPower`. -/
theorem intGeneralizedPower_conj_of_isLowerTriangular {m : ℕ} {K : Type*} [Field K]
    (κ : Fin m → ℤ) {L A : Matrix (Fin m) (Fin m) K} (hL : L.IsLowerTriangular) :
    intGeneralizedPower κ (L * A * Lᵀ) =
      intGeneralizedPower κ (L * Lᵀ) * intGeneralizedPower κ A :=
  intGeneralizedPower_eq_mul_of_minor_eq_mul κ fun i ↦
    hL.leadingPrincipalMinor_transpose_conj (Nat.succ_le_of_lt i.isLt)

/-- Algebraic inverse lower-triangular congruence multiplicativity of `intGeneralizedPower`. -/
theorem intGeneralizedPower_inv_conj_of_isLowerTriangular {m : ℕ} {K : Type*} [Field K]
    (κ : Fin m → ℤ) {L A : Matrix (Fin m) (Fin m) K} (hL : L.IsLowerTriangular)
    (hLdet : IsUnit L.det) :
    intGeneralizedPower κ (L⁻¹ * A * (Lᵀ)⁻¹) =
      (intGeneralizedPower κ (L * Lᵀ))⁻¹ * intGeneralizedPower κ A := by
  have hLinv : L⁻¹.IsLowerTriangular := hL.inv hLdet
  rw [show L⁻¹ * A * (Lᵀ)⁻¹ = L⁻¹ * A * (L⁻¹)ᵀ by rw [transpose_nonsing_inv],
    intGeneralizedPower_conj_of_isLowerTriangular κ hLinv]; congr 1
  have hgram := intGeneralizedPower_conj_of_isLowerTriangular κ hL (A := L⁻¹ * (L⁻¹)ᵀ)
  have hone : intGeneralizedPower κ (1 : Matrix (Fin m) (Fin m) K) = 1 :=
    Finset.prod_eq_one fun _ _ ↦ by rw [leadingPrincipalMinor_one, _root_.one_zpow]
  rw [mul_inv_mul_inv_transpose_conj_eq_one hLdet, hone] at hgram
  exact eq_inv_of_mul_eq_one_right hgram.symm

/-- Algebraic upper-triangular inverse star-congruence multiplicativity of
`intGeneralizedPower`. -/
theorem intGeneralizedPower_inv_conjTranspose_conj_of_isUpperTriangular {m : ℕ} {K : Type*}
    [Field K] [StarRing K] (κ : Fin m → ℤ) {U A : Matrix (Fin m) (Fin m) K}
    (hU : U.IsUpperTriangular) (hUdet : IsUnit U.det) :
    intGeneralizedPower κ ((U * A * Uᴴ)⁻¹) =
      intGeneralizedPower κ ((U * Uᴴ)⁻¹) * intGeneralizedPower κ A⁻¹ :=
  intGeneralizedPower_eq_mul_of_minor_eq_mul κ fun i ↦
    hU.leadingPrincipalMinor_inv_conjTranspose_conj hUdet (Nat.succ_le_of_lt i.isLt)

/-- Algebraic upper-triangular inverse transpose-congruence multiplicativity of
`intGeneralizedPower`. -/
theorem intGeneralizedPower_inv_conj_of_isUpperTriangular {m : ℕ} {K : Type*} [Field K]
    (κ : Fin m → ℤ) {U A : Matrix (Fin m) (Fin m) K} (hU : U.IsUpperTriangular)
    (hUdet : IsUnit U.det) :
    intGeneralizedPower κ ((U * A * Uᵀ)⁻¹) =
      intGeneralizedPower κ ((U * Uᵀ)⁻¹) * intGeneralizedPower κ A⁻¹ :=
  intGeneralizedPower_eq_mul_of_minor_eq_mul κ fun i ↦
    hU.leadingPrincipalMinor_inv_transpose_conj hUdet (Nat.succ_le_of_lt i.isLt)

end TriangularCongruence

/-! ### 8. Positivity, measurability, and continuity -/

section AnalyticProperties

/-- For any positive-definite real matrix `A` and weight `κ`, `0 < realGeneralizedPower κ A`. -/
theorem PosDef.realGeneralizedPower_pos {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) (κ : Fin m → ℝ) : 0 < realGeneralizedPower κ A :=
  Finset.prod_pos fun i _ ↦
    Real.rpow_pos_of_pos (hA.leadingPrincipalMinor_pos (Nat.succ_le_of_lt i.isLt)) _

/-- Leading principal minor maps are continuous on real matrices. -/
@[fun_prop]
theorem continuous_leadingPrincipalMinor {m p : ℕ} (hp : p ≤ m) :
    Continuous fun A : Matrix (Fin m) (Fin m) ℝ ↦ A.leadingPrincipalMinor hp := by
  simp_rw [leadingPrincipalMinor_def, leadingPrincipalSubmatrix_def]
  exact Continuous.matrix_det (continuous_id.matrix_submatrix _ _)

/-- Leading principal minor maps are measurable on real matrices. -/
@[fun_prop]
theorem measurable_leadingPrincipalMinor {m p : ℕ} (hp : p ≤ m) :
    Measurable fun A : Matrix (Fin m) (Fin m) ℝ ↦ A.leadingPrincipalMinor hp :=
  (continuous_leadingPrincipalMinor hp).measurable

/-- The generalized power `A ↦ realGeneralizedPower κ A` is measurable on real matrices. -/
@[fun_prop]
theorem measurable_realGeneralizedPower {m : ℕ} (κ : Fin m → ℝ) :
    Measurable (realGeneralizedPower κ) := by
  have hfun : realGeneralizedPower κ = fun A ↦
      ∏ i : Fin m, (A.leadingPrincipalMinor (Nat.succ_le_of_lt i.isLt)) ^ weightDiff κ i := rfl
  rw [hfun]
  exact Finset.measurable_prod Finset.univ fun i _ ↦
    (measurable_leadingPrincipalMinor (Nat.succ_le_of_lt i.isLt)).pow_const _

/-- The generalized power `A ↦ realGeneralizedPower κ A` is continuous on `{A | A.PosDef}`. -/
theorem continuousOn_realGeneralizedPower_posDef {m : ℕ} (κ : Fin m → ℝ) :
    ContinuousOn (realGeneralizedPower κ) {A : Matrix (Fin m) (Fin m) ℝ | A.PosDef} := by
  have hfun : realGeneralizedPower κ = fun A ↦
      ∏ i : Fin m, (A.leadingPrincipalMinor (Nat.succ_le_of_lt i.isLt)) ^ weightDiff κ i := rfl
  rw [hfun]
  exact continuousOn_finsetProd Finset.univ fun i _ ↦
    ContinuousOn.rpow_const
      (continuous_leadingPrincipalMinor (Nat.succ_le_of_lt i.isLt)).continuousOn
      fun _ hA ↦ Or.inl (hA.leadingPrincipalMinor_pos (Nat.succ_le_of_lt i.isLt)).ne'

end AnalyticProperties

/-! ### 9. Concrete `Fin 2` sharpness counterexamples -/

section SharpnessCounterexamples

private lemma realGeneralizedPower_finTwo_e1 (A : Matrix (Fin 2) (Fin 2) ℝ) :
    realGeneralizedPower (![1, 0] : Fin 2 → ℝ) A = A 0 0 := by
  rw [realGeneralizedPower_eq_det_mul_prod, Fin.prod_univ_one]
  have h0 : (![1, 0] : Fin 2 → ℝ) (Fin.last 1) = 0 := rfl
  have h1 : (![1, 0] : Fin 2 → ℝ) (0 : Fin 1).castSucc - (![1, 0] : Fin 2 → ℝ) (0 : Fin 1).succ =
      1 := by simp
  rw [h0, h1, Real.rpow_zero, one_mul, Real.rpow_one, leadingPrincipalMinor_def, det_fin_one]
  rfl

/-- On `Fin 2`, for `A = Matrix.of ![![2, 1], ![1, 2]]` (eigenvalues `3` and `1`) and `κ = ![1, 0]`,
`realGeneralizedPower κ A = 2 ≠ 3`: `q_κ(A)` is not the eigenvalue product off diagonal matrices. -/
theorem realGeneralizedPower_ne_prod_eigenvalues_finTwo :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    let κ : Fin 2 → ℝ := ![1, 0]
    A.PosDef ∧ realGeneralizedPower κ A = 2 ∧ realGeneralizedPower κ A ≠ 3 := by
  intro A κ
  have hposA : A.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [A]
    · have hx01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra hnot; push Not at hnot; apply hx; ext i; fin_cases i <;> simp [hnot]
      have hquad : star x ⬝ᵥ (A *ᵥ x) = (x 0 + x 1) ^ 2 + (x 0) ^ 2 + (x 1) ^ 2 := by
        simp [A, dotProduct, mulVec, Fin.sum_univ_two]; ring
      rw [hquad]; rcases hx01 with h0 | h1 <;> positivity
  have hval : realGeneralizedPower κ A = 2 := by rw [realGeneralizedPower_finTwo_e1]; rfl
  exact ⟨hposA, hval, by rw [hval]; norm_num⟩

/-- On `Fin 2`, for `A = Matrix.of ![![2, 1], ![1, 2]]` and `κ = ![1, 0]`,
`realGeneralizedPower κ A⁻¹ = 2 / 3 ≠ (realGeneralizedPower κ A)⁻¹`. -/
theorem realGeneralizedPower_inv_ne_inv_finTwo :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    let κ : Fin 2 → ℝ := ![1, 0]
    realGeneralizedPower κ A⁻¹ = 2 / 3 ∧
      realGeneralizedPower κ A⁻¹ ≠ (realGeneralizedPower κ A)⁻¹ := by
  intro A κ
  have hdetA : A.det = 3 := by rw [det_fin_two]; simp [A]; norm_num
  have hval_inv : realGeneralizedPower κ A⁻¹ = 2 / 3 := by
    rw [realGeneralizedPower_finTwo_e1, inv_def, Matrix.smul_apply, adjugate_fin_two]
    simp [A, hdetA]; norm_num
  have hval : realGeneralizedPower κ A = 2 := by rw [realGeneralizedPower_finTwo_e1]; rfl
  exact ⟨hval_inv, by rw [hval_inv, hval]; norm_num⟩

/-- On `Fin 2`, for swap `B = Matrix.of ![![0, 1], ![1, 0]]`, `A = diagonal ![2, 1]`, and
`κ = ![1, 0]`, `q_κ(B * A * Bᵀ) = 1 ≠ 2 = q_κ(Bᵀ * B) * q_κ(A)`. -/
theorem realGeneralizedPower_conj_ne_of_not_isLowerTriangular_finTwo :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
    let κ : Fin 2 → ℝ := ![1, 0]
    ¬B.IsLowerTriangular ∧
      realGeneralizedPower κ (B * A * Bᵀ) = 1 ∧
      realGeneralizedPower κ (Bᵀ * B) * realGeneralizedPower κ A = 2 ∧
      realGeneralizedPower κ (B * A * Bᵀ) ≠
        realGeneralizedPower κ (Bᵀ * B) * realGeneralizedPower κ A := by
  intro B A κ
  have hnotL : ¬B.IsLowerTriangular := fun hB ↦ by
    have h01 : B 0 1 = 0 := hB (by decide : OrderDual.toDual (1 : Fin 2) < OrderDual.toDual 0)
    simp [B] at h01
  have hval1 : realGeneralizedPower κ (B * A * Bᵀ) = 1 := by
    rw [realGeneralizedPower_finTwo_e1]
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, B, A]
  have hval2 : realGeneralizedPower κ (Bᵀ * B) * realGeneralizedPower κ A = 2 := by
    rw [realGeneralizedPower_finTwo_e1, realGeneralizedPower_finTwo_e1]
    simp [Matrix.mul_apply, Fin.sum_univ_two, B, A]
  exact ⟨hnotL, hval1, hval2, by rw [hval1, hval2]; norm_num⟩

end SharpnessCounterexamples

end Matrix

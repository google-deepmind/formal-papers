module

public import TauCeti.Algebra.Vertex.Derivative
public import TauCeti.Algebra.Vertex.FormalDistribution
public import TauCeti.Algebra.Vertex.NormalOrder
public import TauCeti.Algebra.Vertex.ResidueProduct

import TauCeti.Data.Nat.Choose.Sum

/-!
# Scalar Constant Fields, Hasse Derivatives, Unified Field Products, and Translation Covariance

Formal distribution calculus of native vertex operators (`VertexOperator R V`) over an arbitrary
commutative ring `R`, extending `TauCeti.Algebra.Vertex`:
1. **Scalar constant fields (`PaperLib.Algebra.Vertex.VertexOperator.scalarField`)**: `R`-linear
   embedding `r ↦ r · \mathrm{id}_V z^0`, vanishing derivative, order-`0` locality, two-sided
   normal-ordering unit laws, and annihilation of nonnegative residue products.
2. **Hasse divided-power derivatives (`PaperLib.Algebra.Vertex.VertexOperator.hasseDeriv`)**:
   characteristic-free divided derivatives `∂^{(k)} A` via `Ring.choose`,
   `hasseDeriv_succ_scalarField`, `choose_smul_hasseDeriv_add`, `factorial_smul_hasseDeriv`, and
   rational specialization `hasseDeriv_eq_inv_factorial_smul`.
3. **Leibniz and integration-by-parts identities**: unconditional formal Leibniz rules for
   `normalOrder` and `nonnegResidueProduct`, plus left-derivative residue integration by parts.
4. **Unified $\mathbb{Z}$-indexed field product
   (`PaperLib.Algebra.Vertex.VertexOperator.nthProduct`) and translation covariance
   (`PaperLib.Algebra.Vertex.VertexOperator.IsTranslationCovariant`)**: bilinear $n$-th products,
   pointwise negative-product expansion `ncoeff_nthProduct_neg_succ_apply`, uniform derivative
   rules `derivative_nthProduct` and `nthProduct_derivative_left`, and characteristic-free
   covariance closure over arbitrary commutative rings.

## Main declarations

- `PaperLib.Algebra.Vertex.VertexOperator.scalarField`,
  `PaperLib.Algebra.Vertex.VertexOperator.ncoeff_scalarField`,
  `PaperLib.Algebra.Vertex.VertexOperator.normalOrder_scalarField_left`,
  `PaperLib.Algebra.Vertex.VertexOperator.normalOrder_scalarField_right`
- `PaperLib.Algebra.Vertex.VertexOperator.hasseDeriv`,
  `PaperLib.Algebra.Vertex.VertexOperator.ncoeff_hasseDeriv`,
  `PaperLib.Algebra.Vertex.VertexOperator.hasseDeriv_succ_scalarField`,
  `PaperLib.Algebra.Vertex.VertexOperator.factorial_smul_hasseDeriv`,
  `PaperLib.Algebra.Vertex.VertexOperator.choose_smul_hasseDeriv_add`,
  `PaperLib.Algebra.Vertex.VertexOperator.hasseDeriv_eq_inv_factorial_smul`,
  `PaperLib.Algebra.Vertex.VertexOperator.ncoeff_hasseDeriv_apply_eq_zero_of_nonneg`
- `PaperLib.Algebra.Vertex.VertexOperator.derivative_normalOrder_hasse`,
  `PaperLib.Algebra.Vertex.VertexOperator.derivative_nonnegResidueProduct`,
  `PaperLib.Algebra.Vertex.VertexOperator.nonnegResidueProduct_zero_derivative_left`,
  `PaperLib.Algebra.Vertex.VertexOperator.nonnegResidueProduct_succ_derivative_left`,
  `PaperLib.Algebra.Vertex.VertexOperator.residue_mulSub_pow_commutatorDistribution`
- `PaperLib.Algebra.Vertex.VertexOperator.nthProduct`,
  `PaperLib.Algebra.Vertex.VertexOperator.ncoeff_nthProduct_neg_succ_apply`,
  `PaperLib.Algebra.Vertex.VertexOperator.ncoeff_nthProduct_apply`,
  `PaperLib.Algebra.Vertex.VertexOperator.ncoeff_nthProduct_apply_eq_zero_of_nonneg`,
  `PaperLib.Algebra.Vertex.VertexOperator.ncoeff_neg_one_nthProduct_apply_of_nonneg`,
  `PaperLib.Algebra.Vertex.VertexOperator.derivative_nthProduct`,
  `PaperLib.Algebra.Vertex.VertexOperator.nthProduct_derivative_left`,
  `PaperLib.Algebra.Vertex.VertexOperator.IsTranslationCovariant`,
  `PaperLib.Algebra.Vertex.VertexOperator.IsTranslationCovariant.factorial_smul_ncoeff_apply_eq`,
  `PaperLib.Algebra.Vertex.VertexOperator.IsTranslationCovariant.hasseDeriv`,
  `PaperLib.Algebra.Vertex.VertexOperator.IsTranslationCovariant.nthProduct`,
  `PaperLib.Algebra.Vertex.VertexOperator.exists_not_isTranslationCovariant_zero`

-
  `PaperLib.Algebra.Vertex.VertexOperator.scalarField`.
-
  `PaperLib.Algebra.Vertex.VertexOperator.scalarField_def`,
  `PaperLib.Algebra.Vertex.VertexOperator.ncoeff_scalarField`,
  `PaperLib.Algebra.Vertex.VertexOperator.ncoeff_neg_one_scalarField`,
  `PaperLib.Algebra.Vertex.VertexOperator.ncoeff_scalarField_of_ne`,
  `PaperLib.Algebra.Vertex.VertexOperator.derivative_scalarField`,
  `PaperLib.Algebra.Vertex.VertexOperator.isLocalOfOrder_scalarField_left`,
  `PaperLib.Algebra.Vertex.VertexOperator.isLocalOfOrder_scalarField_right`,
  `PaperLib.Algebra.Vertex.VertexOperator.normalOrder_scalarField_left`,
  `PaperLib.Algebra.Vertex.VertexOperator.normalOrder_scalarField_right`,
  `PaperLib.Algebra.Vertex.VertexOperator.nonnegResidueProduct_scalarField_left`,
  `PaperLib.Algebra.Vertex.VertexOperator.nonnegResidueProduct_scalarField_right`.
-
  `PaperLib.Algebra.Vertex.VertexOperator.hasseDeriv`.
-
  `PaperLib.Algebra.Vertex.VertexOperator.hasseDeriv_def`,
  `PaperLib.Algebra.Vertex.VertexOperator.ncoeff_hasseDeriv`,
  `PaperLib.Algebra.Vertex.VertexOperator.hasseDeriv_zero`,
  `PaperLib.Algebra.Vertex.VertexOperator.hasseDeriv_one`,
  `PaperLib.Algebra.Vertex.VertexOperator.hasseDeriv_succ_scalarField`,
  `PaperLib.Algebra.Vertex.VertexOperator.ncoeff_neg_one_hasseDeriv`,
  `PaperLib.Algebra.Vertex.VertexOperator.ncoeff_hasseDeriv_apply_eq_zero_of_nonneg`,
  `PaperLib.Algebra.Vertex.VertexOperator.hasseDeriv_derivative`,
  `PaperLib.Algebra.Vertex.VertexOperator.derivative_hasseDeriv`,
  `PaperLib.Algebra.Vertex.VertexOperator.factorial_smul_hasseDeriv`,
  `PaperLib.Algebra.Vertex.VertexOperator.choose_smul_hasseDeriv_add`,
  `PaperLib.Algebra.Vertex.VertexOperator.hasseDeriv_eq_inv_factorial_smul`.
-
  `PaperLib.Algebra.Vertex.VertexOperator.derivative_normalOrder_hasse`,
  `PaperLib.Algebra.Vertex.VertexOperator.nonnegResidueProduct_zero_derivative_left`,
  `PaperLib.Algebra.Vertex.VertexOperator.nonnegResidueProduct_succ_derivative_left`,
  `PaperLib.Algebra.Vertex.VertexOperator.derivative_nonnegResidueProduct`,
  `PaperLib.Algebra.Vertex.VertexOperator.residue_mulSub_pow_commutatorDistribution`.
-
  `PaperLib.Algebra.Vertex.VertexOperator.nthProduct`.
-
  `PaperLib.Algebra.Vertex.VertexOperator.nthProduct_def`,
  `PaperLib.Algebra.Vertex.VertexOperator.nthProduct_natCast`,
  `PaperLib.Algebra.Vertex.VertexOperator.nthProduct_zero`,
  `PaperLib.Algebra.Vertex.VertexOperator.nthProduct_neg_succ`,
  `PaperLib.Algebra.Vertex.VertexOperator.normalOrder_hasseDeriv_apply`,
  `PaperLib.Algebra.Vertex.VertexOperator.ncoeff_nthProduct_neg_succ_apply`,
  `PaperLib.Algebra.Vertex.VertexOperator.nthProduct_neg_one`,
  `PaperLib.Algebra.Vertex.VertexOperator.nthProduct_scalarField_left`,
  `PaperLib.Algebra.Vertex.VertexOperator.nthProduct_neg_succ_scalarField_right`,
  `PaperLib.Algebra.Vertex.VertexOperator.nthProduct_natCast_scalarField_right`,
  `PaperLib.Algebra.Vertex.VertexOperator.derivative_nthProduct`,
  `PaperLib.Algebra.Vertex.VertexOperator.nthProduct_derivative_left`,
  `PaperLib.Algebra.Vertex.VertexOperator.ncoeff_nthProduct_apply_eq_zero_of_nonneg`,
  `PaperLib.Algebra.Vertex.VertexOperator.ncoeff_neg_one_nthProduct_apply_of_nonneg`,
  `PaperLib.Algebra.Vertex.VertexOperator.ncoeff_nthProduct_apply`.
-
  `PaperLib.Algebra.Vertex.VertexOperator.IsTranslationCovariant`.
-
  `PaperLib.Algebra.Vertex.VertexOperator.isTranslationCovariant_iff`,
  `PaperLib.Algebra.Vertex.VertexOperator.IsTranslationCovariant.apply_ncoeff_apply`,
  `PaperLib.Algebra.Vertex.VertexOperator.IsTranslationCovariant.factorial_smul_ncoeff_apply_eq`,
  `PaperLib.Algebra.Vertex.VertexOperator.IsTranslationCovariant.zero`,
  `PaperLib.Algebra.Vertex.VertexOperator.IsTranslationCovariant.scalarField`,
  `PaperLib.Algebra.Vertex.VertexOperator.IsTranslationCovariant.add`,
  `PaperLib.Algebra.Vertex.VertexOperator.IsTranslationCovariant.smul`,
  `PaperLib.Algebra.Vertex.VertexOperator.IsTranslationCovariant.neg`,
  `PaperLib.Algebra.Vertex.VertexOperator.IsTranslationCovariant.sub`,
  `PaperLib.Algebra.Vertex.VertexOperator.IsTranslationCovariant.sum`,
  `PaperLib.Algebra.Vertex.VertexOperator.IsTranslationCovariant.derivative`,
  `PaperLib.Algebra.Vertex.VertexOperator.IsTranslationCovariant.iterate_derivative`,
  `PaperLib.Algebra.Vertex.VertexOperator.IsTranslationCovariant.hasseDeriv`,
  `PaperLib.Algebra.Vertex.VertexOperator.IsTranslationCovariant.nonnegResidueProduct`,
  `PaperLib.Algebra.Vertex.VertexOperator.IsTranslationCovariant.normalOrder`,
  `PaperLib.Algebra.Vertex.VertexOperator.IsTranslationCovariant.nthProduct`,
  `PaperLib.Algebra.Vertex.VertexOperator.exists_not_isTranslationCovariant_zero`.

## References

- R. E. Borcherds, *Vertex algebras, Kac-Moody algebras, and the Monster*, Proc. Natl. Acad. Sci.
  USA **83** (1986), 3068–3071, DOI `10.1073/pnas.83.10.3068`.
- E. Frenkel and D. Ben-Zvi, *Vertex Algebras and Algebraic Curves*, 2nd ed., Math. Surveys
  Monogr. **88**, Amer. Math. Soc., 2004, DOI `10.1090/surv/088`.
- V. G. Kac, *Vertex Algebras for Beginners*, 2nd ed., Univ. Lecture Ser. **10**, Amer. Math.
  Soc., 1998, DOI `10.1090/ulect/010`.
- J. Lepowsky and H. Li, *Introduction to Vertex Operator Algebras and Their Representations*,
  Progr. Math. **227**, Birkhäuser, 2004, DOI `10.1007/978-0-8176-8186-9`.
- H. Li, *Local systems of vertex operators, vertex superalgebras and modules*, J. Pure Appl.
  Algebra **109** (1996), 143–195, DOI `10.1016/0022-4049(95)00079-8`.
-/

public section

noncomputable section

open scoped VertexOperator
open Finset Filter TauCeti VertexOperator

namespace PaperLib.Algebra.Vertex.VertexOperator
/-! ### 1. Scalar constant fields (`PaperLib.Algebra.Vertex.VertexOperator.scalarField`) -/

section ScalarField
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
private theorem bddBelow_support_scalarField (r : R) (v : V) :
    BddBelow (Function.support fun k : ℤ ↦
      (if k = 0 then algebraMap R (Module.End R V) r else 0) v) :=
  ⟨0, fun _ hk ↦ not_lt.mp fun hlt ↦ hk (by simp [ne_of_lt hlt])⟩

/-- The `R`-linear constant-field embedding `r ↦ r · \mathrm{id}_V z^0`. -/
def scalarField : R →ₗ[R] VertexOperator R V where
  toFun r := of_coeff (fun k ↦ if k = 0 then algebraMap R (Module.End R V) r else 0)
    (bddBelow_support_scalarField r)
  map_add' _ _ := ext_ncoeff fun _ ↦ by
    simp only [ncoeff_of_coeff, map_add, Pi.add_apply]; split_ifs <;> simp
  map_smul' _ _ := ext_ncoeff fun _ ↦ by
    simp only [ncoeff_of_coeff, map_smul, RingHom.id_apply, Pi.smul_apply]
    split_ifs <;> simp [Algebra.smul_def]

/-- Coefficient formula for the scalar constant field `scalarField r`. -/
theorem scalarField_def (r : R) (k : ℤ) :
    HVertexOperator.coeff (scalarField (V := V) r) k =
      if k = 0 then algebraMap R (Module.End R V) r else 0 := by simp [scalarField]

/-- Mode formula for the scalar constant field `scalarField r`. -/
@[simp, grind =]
theorem ncoeff_scalarField (r : R) (n : ℤ) :
    (scalarField (V := V) r)[[n]] = if n = -1 then algebraMap R (Module.End R V) r else 0 := by
  simp [scalarField, show (-n - 1 = 0 ↔ n = -1) by omega]

/-- The `(-1)`-mode of `scalarField r` is `r • id_V`. -/
theorem ncoeff_neg_one_scalarField (r : R) :
    (scalarField (V := V) r)[[-1]] = algebraMap R (Module.End R V) r := by simp

/-- Every mode `n ≠ -1` of `scalarField r` vanishes. -/
theorem ncoeff_scalarField_of_ne (r : R) {n : ℤ} (hn : n ≠ -1) :
    (scalarField (V := V) r)[[n]] = 0 := by simp [hn]

/-- The formal derivative of every scalar constant field vanishes. -/
@[simp]
theorem derivative_scalarField (r : R) : derivative (scalarField (V := V) r) = 0 :=
  ext_ncoeff fun n ↦ by
    rw [ncoeff_derivative, ncoeff_scalarField]; split_ifs with h
    · obtain rfl : n = 0 := by omega
      simp
    · simp

/-- Every scalar constant field is mutually local of order `0` on the left with any field. -/
theorem isLocalOfOrder_scalarField_left (r : R) (B : VertexOperator R V) :
    (scalarField r).IsLocalOfOrder B 0 :=
  isLocalOfOrder_iff.mpr fun _ _ ↦ by
    simp only [HasAntidiagonal.antidiagonal_zero, sum_singleton, Nat.choose_self, pow_zero,
      one_smul, Nat.cast_zero, add_zero, ncoeff_scalarField]; split_ifs
    · ext; simp [Algebra.algebraMap_eq_smul_one]
    · simp

/-- Every scalar constant field is mutually local of order `0` on the right with any field. -/
theorem isLocalOfOrder_scalarField_right (A : VertexOperator R V) (r : R) :
    A.IsLocalOfOrder (scalarField r) 0 := (isLocalOfOrder_scalarField_left r A).symm

/-- Left unit law for normal ordering with a scalar constant field: `:(r · id_V) A: = r • A`. -/
@[simp]
theorem normalOrder_scalarField_left (r : R) (A : VertexOperator R V) :
    normalOrder (scalarField r) A = r • A := by
  refine ext_ncoeff fun n ↦ LinearMap.ext fun v ↦ ?_
  obtain ⟨P, hP⟩ := A.exists_forall_ncoeff_apply_eq_zero v
  rw [ncoeff_normalOrder, normalOrderCoeff_eq_sum (scalarField r) A n v
    (P := P + 1 + n.natAbs) (Q := 0) (fun _ _ ↦ hP _ (by omega))
    (fun _ _ ↦ by rw [ncoeff_scalarField_of_ne r (by omega), LinearMap.zero_apply])]
  simp only [range_zero, sum_empty, add_zero, map_smul, Pi.smul_apply, LinearMap.smul_apply]
  rw [sum_eq_single 0 (fun _ _ _ ↦ by
      rw [ncoeff_scalarField_of_ne r (by omega), LinearMap.zero_apply])
    (fun h0 ↦ absurd (mem_range.mpr (by omega)) h0)]
  simp [Algebra.algebraMap_eq_smul_one]

/-- Right unit law for normal ordering with a scalar constant field: `:A (r · id_V): = r • A`. -/
@[simp]
theorem normalOrder_scalarField_right (A : VertexOperator R V) (r : R) :
    normalOrder A (scalarField r) = r • A := by
  refine ext_ncoeff fun n ↦ LinearMap.ext fun v ↦ ?_
  obtain ⟨Q, hQ⟩ := A.exists_forall_ncoeff_apply_eq_zero v
  rw [ncoeff_normalOrder, normalOrderCoeff_eq_sum A (scalarField r) n v
    (P := n.natAbs + 2) (Q := Q + n.natAbs + 1)
    (fun _ _ ↦ by rw [ncoeff_scalarField_of_ne r (by omega), LinearMap.zero_apply])
    (fun _ _ ↦ hQ _ (by omega))]
  simp only [map_smul, Pi.smul_apply, LinearMap.smul_apply]
  cases n with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast]; rw [sum_eq_zero (fun _ _ ↦ by
        rw [ncoeff_scalarField_of_ne r (by omega), LinearMap.zero_apply, map_zero]), zero_add,
      sum_eq_single k (fun _ _ _ ↦ by
        rw [ncoeff_scalarField_of_ne r (by omega), LinearMap.zero_apply])
      (fun hk ↦ absurd (mem_range.mpr (by omega)) hk)]
    simp [Algebra.algebraMap_eq_smul_one]
  | negSucc k =>
    rw [sum_eq_zero (s := range (Q + (Int.negSucc k).natAbs + 1)) (fun _ _ ↦ by
        rw [ncoeff_scalarField_of_ne r (by omega), LinearMap.zero_apply]), add_zero,
      sum_eq_single k (fun _ _ _ ↦ by
        rw [ncoeff_scalarField_of_ne r (by omega), LinearMap.zero_apply, map_zero])
      (fun hk ↦ absurd (mem_range.mpr (by omega)) hk),
      show Int.negSucc k + (k : ℤ) = -1 by omega, show -(k : ℤ) - 1 = Int.negSucc k by omega]
    simp [Algebra.algebraMap_eq_smul_one]

/-- Every nonnegative residue product with a scalar constant field on the left vanishes. -/
@[simp]
theorem nonnegResidueProduct_scalarField_left (n : ℕ) (r : R) (A : VertexOperator R V) :
    nonnegResidueProduct n (scalarField r) A = 0 :=
  (isLocalOfOrder_scalarField_left r A).nonnegResidueProduct_eq_zero (Nat.zero_le n)

/-- Every nonnegative residue product with a scalar constant field on the right vanishes. -/
@[simp]
theorem nonnegResidueProduct_scalarField_right (n : ℕ) (A : VertexOperator R V) (r : R) :
    nonnegResidueProduct n A (scalarField r) = 0 :=
  (isLocalOfOrder_scalarField_right A r).nonnegResidueProduct_eq_zero (Nat.zero_le n)
end ScalarField

/-! ### 2. Hasse divided-power derivatives (`PaperLib.Algebra.Vertex.VertexOperator.hasseDeriv`) -/

section HasseDeriv
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
private theorem bddBelow_support_hasseDeriv (k : ℕ) (A : VertexOperator R V) (v : V) :
    BddBelow (Function.support fun m : ℤ ↦
      ((-1 : ℤ) ^ k • Ring.choose (-m - 1) k • A[[-m - 1 - k]]) v) := by
  obtain ⟨N, hN⟩ := A.exists_forall_ncoeff_apply_eq_zero v
  refine ⟨-(N : ℤ) - k - 1, fun m hm ↦ ?_⟩; by_contra! hlt
  exact hm (by simp only [LinearMap.smul_apply]; rw [hN _ (by omega), smul_zero, smul_zero])

/-- The `k`-th Hasse (divided-power) formal derivative `∂^{(k)}` on `VertexOperator R V`. -/
def hasseDeriv (k : ℕ) : VertexOperator R V →ₗ[R] VertexOperator R V where
  toFun A := of_coeff (fun m ↦ (-1 : ℤ) ^ k • Ring.choose (-m - 1) k • A[[-m - 1 - k]])
    (bddBelow_support_hasseDeriv k A)
  map_add' _ _ := ext_ncoeff fun _ ↦ by
    simp only [ncoeff_of_coeff, map_add, Pi.add_apply, smul_add]
  map_smul' r _ := ext_ncoeff fun _ ↦ by
    simp only [ncoeff_of_coeff, map_smul, RingHom.id_apply, Pi.smul_apply]
    rw [smul_comm r, smul_comm r]

/-- Coefficient formula for the `k`-th Hasse derivative `hasseDeriv k A`. -/
theorem hasseDeriv_def (k : ℕ) (A : VertexOperator R V) (m : ℤ) :
    HVertexOperator.coeff (hasseDeriv k A) m =
      (-1 : ℤ) ^ k • Ring.choose (-m - 1) k • A[[-m - 1 - k]] := by simp [hasseDeriv]

/-- Mode formula for the `k`-th Hasse derivative `hasseDeriv k A`. -/
@[simp, grind =]
theorem ncoeff_hasseDeriv (k : ℕ) (A : VertexOperator R V) (n : ℤ) :
    (hasseDeriv k A)[[n]] = (-1 : ℤ) ^ k • Ring.choose n k • A[[n - k]] := by
  simp [hasseDeriv]

/-- The `0`-th Hasse derivative is the identity operator on vertex operators. -/
@[simp]
theorem hasseDeriv_zero (A : VertexOperator R V) : hasseDeriv 0 A = A :=
  ext_ncoeff fun _ ↦ by simp

/-- The `1`-st Hasse derivative coincides with the ordinary formal derivative `derivative`. -/
@[simp]
theorem hasseDeriv_one (A : VertexOperator R V) : hasseDeriv 1 A = derivative A :=
  ext_ncoeff fun _ ↦ by
    rw [ncoeff_hasseDeriv, ncoeff_derivative, Nat.cast_one, pow_one, Ring.choose_one_right,
      smul_smul, neg_one_mul]

private theorem neg_one_pow_mul_choose_neg_succ (i k : ℕ) :
    (-1 : ℤ) ^ k * Ring.choose (-(i : ℤ) - 1) k = ((i + k).choose k : ℤ) := by
  rw [show -(i : ℤ) - 1 = -((i : ℤ) + 1) by omega, Ring.choose_neg,
    show (i : ℤ) + 1 + k - 1 = ↑(i + k) by omega, Ring.choose_natCast, Units.smul_def,
    smul_eq_mul, Int.coe_negOnePow_natCast, ← mul_assoc, ← pow_add, ← two_mul,
    (even_two_mul k).neg_one_pow, one_mul]

private theorem mul_choose_pred_eq (n : ℤ) (k : ℕ) :
    n * Ring.choose (n - 1) k = ((k + 1 : ℕ) : ℤ) * Ring.choose n (k + 1) := by
  have h := Ring.choose_smul_choose n (Nat.succ_pos k)
  simpa [Nat.choose_one_right, Ring.choose_one_right, Nat.add_sub_cancel, nsmul_eq_mul] using
    h.symm

private theorem sub_mul_choose_eq (m : ℤ) (k : ℕ) :
    (m - k) * Ring.choose m k = m * Ring.choose (m - 1) k := by
  have h1 := Ring.choose_smul_choose m (Nat.le_succ k)
  rw [Nat.succ_eq_add_one, Nat.choose_succ_self_right, Nat.add_sub_cancel_left,
    Ring.choose_one_right, nsmul_eq_mul] at h1
  have h2 := mul_choose_pred_eq m k; push_cast at h1 h2 ⊢; linear_combination -h1 - h2

/-- All positive Hasse divided-power derivatives `∂^{(k+1)}` annihilate `scalarField r`. -/
@[simp]
theorem hasseDeriv_succ_scalarField (k : ℕ) (r : R) :
    hasseDeriv (k + 1) (scalarField (V := V) r) = 0 :=
  ext_ncoeff fun m ↦ by
    rw [ncoeff_hasseDeriv, ncoeff_scalarField]; split_ifs with hm
    · obtain rfl : m = k := by omega
      rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k),
        Nat.cast_zero, zero_smul, smul_zero, map_zero, Pi.zero_apply]
    · simp

/-- Evaluating the `(-1)`-mode of `hasseDeriv k A` recovers `A[[-(k : ℤ) - 1]]`. -/
theorem ncoeff_neg_one_hasseDeriv (k : ℕ) (A : VertexOperator R V) :
    (hasseDeriv k A)[[-1]] = A[[-(k : ℤ) - 1]] := by
  have h := neg_one_pow_mul_choose_neg_succ 0 k
  simp only [Nat.cast_zero, neg_zero, zero_sub, zero_add, Nat.choose_self, Nat.cast_one] at h
  rw [ncoeff_hasseDeriv, smul_smul, h, one_smul, show (-1 : ℤ) - k = -(k : ℤ) - 1 by omega]

/-- If every nonnegative mode of `A` annihilates `v`, then every nonnegative mode of
`hasseDeriv k A` also annihilates `v`. -/
theorem ncoeff_hasseDeriv_apply_eq_zero_of_nonneg {A : VertexOperator R V} {v : V}
    (hA : ∀ n : ℤ, 0 ≤ n → (A[[n]]) v = 0) (k i : ℕ) :
    ((hasseDeriv k A)[[(i : ℤ)]]) v = 0 := by
  rw [ncoeff_hasseDeriv, LinearMap.smul_apply, LinearMap.smul_apply]
  by_cases hik : i < k
  · rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt hik, Nat.cast_zero, zero_smul, smul_zero]
  · rw [hA _ (by omega), smul_zero, smul_zero]

/-- Applying `hasseDeriv k` to `derivative A` yields `(k + 1) • hasseDeriv (k + 1) A`. -/
theorem hasseDeriv_derivative (k : ℕ) (A : VertexOperator R V) :
    hasseDeriv k (derivative A) = (k + 1) • hasseDeriv (k + 1) A := by
  refine ext_ncoeff fun n ↦ ?_
  rw [ncoeff_hasseDeriv, ncoeff_derivative, map_nsmul, Pi.smul_apply, ncoeff_hasseDeriv]
  have h1 := Ring.choose_smul_choose n (Nat.le_succ k)
  rw [Nat.succ_eq_add_one, Nat.choose_succ_self_right, Nat.add_sub_cancel_left,
    Ring.choose_one_right, nsmul_eq_mul] at h1
  rw [show n - (k : ℤ) - 1 = n - ↑(k + 1) by omega, ← natCast_zsmul (G := Module.End R V)]
  simp only [smul_smul]; congr 1; rw [pow_succ]; push_cast at h1 ⊢
  linear_combination ((-1 : ℤ) ^ k) * h1

/-- Applying `derivative` to `hasseDeriv k A` yields `(k + 1) • hasseDeriv (k + 1) A`. -/
theorem derivative_hasseDeriv (k : ℕ) (A : VertexOperator R V) :
    derivative (hasseDeriv k A) = (k + 1) • hasseDeriv (k + 1) A := by
  refine ext_ncoeff fun n ↦ ?_
  rw [ncoeff_derivative, ncoeff_hasseDeriv, map_nsmul, Pi.smul_apply, ncoeff_hasseDeriv]
  rw [show n - 1 - (k : ℤ) = n - ↑(k + 1) by omega, ← natCast_zsmul (G := Module.End R V)]
  simp only [smul_smul]; congr 1; rw [pow_succ]
  linear_combination -((-1 : ℤ) ^ k) * mul_choose_pred_eq n k

/-- Characteristic-free factorial relation `k! • ∂^{(k)} A = ∂^k A`. -/
theorem factorial_smul_hasseDeriv (k : ℕ) (A : VertexOperator R V) :
    k.factorial • hasseDeriv k A = (derivative (R := R) (V := V))^[k] A := by
  induction k with
  | zero => simp
  | succ _ ih =>
    rw [Function.iterate_succ_apply', ← ih, map_nsmul, derivative_hasseDeriv, ← mul_nsmul,
      Nat.factorial_succ, mul_comm]

/-- Divided-power composition law
`((j + k).choose j) • ∂^{(j + k)} A = ∂^{(j)} (∂^{(k)} A)`. -/
theorem choose_smul_hasseDeriv_add (j k : ℕ) (A : VertexOperator R V) :
    (j + k).choose j • hasseDeriv (j + k) A = hasseDeriv j (hasseDeriv k A) := by
  refine ext_ncoeff fun n ↦ ?_
  rw [map_nsmul, Pi.smul_apply, ncoeff_hasseDeriv, ncoeff_hasseDeriv, ncoeff_hasseDeriv]
  have hbin := Ring.choose_smul_choose n (Nat.le_add_right j k)
  rw [Nat.add_sub_cancel_left, nsmul_eq_mul] at hbin
  rw [show n - (j : ℤ) - (k : ℤ) = n - ↑(j + k) by omega,
    ← natCast_zsmul (G := Module.End R V)]
  simp only [smul_smul]; congr 1; rw [pow_add]; linear_combination (-1 : ℤ) ^ (j + k) * hbin

/-- Over a `ℚ`-algebra `R`, `∂^{(k)} A = (k!)⁻¹ • ∂^k A`. -/
theorem hasseDeriv_eq_inv_factorial_smul [Algebra ℚ R] (k : ℕ) (A : VertexOperator R V) :
    hasseDeriv k A =
      algebraMap ℚ R (k.factorial : ℚ)⁻¹ • (derivative (R := R) (V := V))^[k] A := by
  rw [← factorial_smul_hasseDeriv, ← Nat.cast_smul_eq_nsmul R,
    ← map_natCast (algebraMap ℚ R), smul_smul, ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr k.factorial_ne_zero), map_one, one_smul]
end HasseDeriv

/-! ### 3. Derivative and Leibniz calculus for `normalOrder` and `nonnegResidueProduct` -/

section Leibniz
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Unconditional formal Leibniz rule `∂(:AB:) = :(∂A)B: + :A(∂B):` for normal ordering. -/
theorem derivative_normalOrder_hasse (A B : VertexOperator R V) :
    derivative (normalOrder A B) =
      normalOrder (derivative A) B + normalOrder A (derivative B) := by
  refine ext_ncoeff fun n ↦ LinearMap.ext fun v ↦ ?_
  obtain ⟨P, hP⟩ := B.exists_forall_ncoeff_apply_eq_zero v
  obtain ⟨Q, hQ⟩ := A.exists_forall_ncoeff_apply_eq_zero v
  let P' := P + n.natAbs + 2; let Q' := Q + 2
  have hPB (m : ℤ) (hm : n - 1 ≤ m) (i : ℕ) (hi : P' ≤ i) : (B[[m + i]]) v = 0 :=
    hP _ (by omega)
  have hPdB (i : ℕ) (hi : P' + 1 ≤ i) : ((derivative B)[[n + i]]) v = 0 := by
    rw [ncoeff_derivative, LinearMap.smul_apply, show n + (i : ℤ) - 1 = n - 1 + i by omega,
      hPB (n - 1) (le_refl _) i (by omega), smul_zero]
  have hQA (i : ℕ) (hi : Q' ≤ i) : (A[[(i : ℤ)]]) v = 0 := hQ _ (by omega)
  have hQdA (i : ℕ) (hi : Q' + 1 ≤ i) : ((derivative A)[[(i : ℤ)]]) v = 0 := by
    rw [ncoeff_derivative, LinearMap.smul_apply]
    rcases i with _ | i
    · omega
    · rw [show (↑(i + 1) : ℤ) - 1 = (i : ℤ) by omega, hQA i (by omega), smul_zero]
  simp only [ncoeff_derivative, map_add, Pi.add_apply, LinearMap.add_apply,
    LinearMap.smul_apply, ncoeff_normalOrder]
  rw [normalOrderCoeff_eq_sum A B (n - 1) v (P := P' + 1) (Q := Q')
      (fun i hi ↦ hPB (n - 1) (le_refl _) i (by omega)) hQA,
    normalOrderCoeff_eq_sum (derivative A) B n v (P := P') (Q := Q' + 1) (hPB n (by omega)) hQdA,
    normalOrderCoeff_eq_sum A (derivative B) n v (P := P' + 1) (Q := Q') hPdB hQA,
    smul_add, smul_sum, smul_sum]
  have h_dA_l : ∑ i ∈ range P', ((derivative A)[[-(i : ℤ) - 1]]) ((B[[n + i]]) v) =
      ∑ i ∈ range P',
        ((i : ℤ) + 1) • (A[[-(↑(i + 1) : ℤ) - 1]]) ((B[[n - 1 + ↑(i + 1)]]) v) :=
    sum_congr rfl fun i _ ↦ by
      rw [ncoeff_derivative, LinearMap.smul_apply, show -(-(i : ℤ) - 1) = (i : ℤ) + 1 by omega,
        show -(i : ℤ) - 1 - 1 = -(↑(i + 1) : ℤ) - 1 by omega,
        show n + (i : ℤ) = n - 1 + ↑(i + 1) by omega]
  have h_dB_l : ∑ i ∈ range (P' + 1), (A[[-(i : ℤ) - 1]]) (((derivative B)[[n + i]]) v) =
      ∑ i ∈ range (P' + 1), (-(n + i)) • (A[[-(i : ℤ) - 1]]) ((B[[n - 1 + i]]) v) :=
    sum_congr rfl fun i _ ↦ by
      rw [ncoeff_derivative, LinearMap.smul_apply, map_zsmul,
        show n + (i : ℤ) - 1 = n - 1 + i by omega]
  have h_dA_r : ∑ i ∈ range (Q' + 1), (B[[n - i - 1]]) (((derivative A)[[(i : ℤ)]]) v) =
      ∑ i ∈ range Q', (-(i : ℤ) - 1) • (B[[n - 1 - i - 1]]) ((A[[(i : ℤ)]]) v) := by
    rw [sum_range_succ']
    simp only [Nat.cast_zero, ncoeff_derivative, neg_zero, zero_smul, LinearMap.zero_apply,
      map_zero, add_zero]
    exact sum_congr rfl fun i _ ↦ by
      rw [LinearMap.smul_apply, map_zsmul, show -(↑(i + 1) : ℤ) = -(i : ℤ) - 1 by omega,
        show n - ↑(i + 1) - 1 = n - 1 - i - 1 by omega,
        show (↑(i + 1) : ℤ) - 1 = (i : ℤ) by omega]
  have h_dB_r : ∑ i ∈ range Q', ((derivative B)[[n - i - 1]]) ((A[[(i : ℤ)]]) v) =
      ∑ i ∈ range Q', (-n + i + 1) • (B[[n - 1 - i - 1]]) ((A[[(i : ℤ)]]) v) :=
    sum_congr rfl fun i _ ↦ by
      rw [ncoeff_derivative, LinearMap.smul_apply, show -(n - (i : ℤ) - 1) = -n + i + 1 by omega,
        show n - (i : ℤ) - 1 - 1 = n - 1 - i - 1 by omega]
  rw [h_dA_l, h_dB_l, h_dA_r, h_dB_r,
    sum_range_succ' (fun i : ℕ ↦ (-n) • (A[[-(i : ℤ) - 1]]) ((B[[n - 1 + i]]) v)) P',
    sum_range_succ' (fun i : ℕ ↦ (-(n + i)) • (A[[-(i : ℤ) - 1]]) ((B[[n - 1 + i]]) v)) P',
    sum_congr rfl (s₁ := range P') (fun k _ ↦ show (-n) •
      (A[[-(↑(k + 1) : ℤ) - 1]]) ((B[[n - 1 + ↑(k + 1)]]) v) =
      ((k : ℤ) + 1) • (A[[-(↑(k + 1) : ℤ) - 1]]) ((B[[n - 1 + ↑(k + 1)]]) v) +
      (-(n + ↑(k + 1))) • (A[[-(↑(k + 1) : ℤ) - 1]]) ((B[[n - 1 + ↑(k + 1)]]) v) by
      rw [← add_smul]; congr 1; push_cast; ring),
    sum_congr rfl (s₁ := range Q') (fun i _ ↦ show (-n) •
      (B[[n - 1 - i - 1]]) ((A[[(i : ℤ)]]) v) =
      (-(i : ℤ) - 1) • (B[[n - 1 - i - 1]]) ((A[[(i : ℤ)]]) v) +
      (-n + i + 1) • (B[[n - 1 - i - 1]]) ((A[[(i : ℤ)]]) v) by
      rw [← add_smul]; congr 1; ring), sum_add_distrib, sum_add_distrib]
  simp only [Nat.cast_zero, add_zero]; abel

/-- Base case of residue integration by parts: `(∂A)_{(0)} B = 0`. -/
@[simp]
theorem nonnegResidueProduct_zero_derivative_left (A B : VertexOperator R V) :
    nonnegResidueProduct 0 (derivative A) B = 0 :=
  ext_ncoeff fun _ ↦ by simp [HasAntidiagonal.antidiagonal_zero]

/-- Residue integration by parts `(∂A)_{(n + 1)} B = -((n + 1) • A_{(n)} B)` for `n : ℕ`. -/
theorem nonnegResidueProduct_succ_derivative_left (n : ℕ) (A B : VertexOperator R V) :
    nonnegResidueProduct (n + 1) (derivative A) B = -((n + 1) • nonnegResidueProduct n A B) := by
  refine ext_ncoeff fun m ↦ ?_
  rw [ncoeff_nonnegResidueProduct, map_neg, map_nsmul, Pi.neg_apply, Pi.smul_apply,
    ncoeff_nonnegResidueProduct]
  have heq : ∀ ij ∈ antidiagonal (n + 1), (n + 1).choose ij.1 • (-1 : ℤ) ^ ij.2 •
        ((derivative A)[[(ij.1 : ℤ)]] * B[[m + ij.2]] -
          B[[m + ij.2]] * (derivative A)[[(ij.1 : ℤ)]]) =
      -((n + 1).choose ij.1 • ij.1 • (-1 : ℤ) ^ ij.2 •
        (A[[(ij.1 : ℤ) - 1]] * B[[m + ij.2]] - B[[m + ij.2]] * A[[(ij.1 : ℤ) - 1]])) := by
    intro _ _; rw [ncoeff_derivative]; simp only [smul_mul_assoc, mul_smul_comm]; module
  rw [sum_congr rfl heq, sum_neg_distrib, neg_inj, sum_antidiagonal_choose_succ_nsmul_nsmul
      (fun i j ↦ (-1 : ℤ) ^ j •
        (A[[(i : ℤ) - 1]] * B[[m + j]] - B[[m + j]] * A[[(i : ℤ) - 1]])) n]
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

/-- Formal Leibniz rule `∂(A_{(n)} B) = (∂A)_{(n)} B + A_{(n)} (∂B)` for residue products. -/
theorem derivative_nonnegResidueProduct (n : ℕ) (A B : VertexOperator R V) :
    derivative (nonnegResidueProduct n A B) =
      nonnegResidueProduct n (derivative A) B + nonnegResidueProduct n A (derivative B) := by
  cases n with
  | zero =>
    rw [nonnegResidueProduct_zero_derivative_left, zero_add]; refine ext_ncoeff fun m ↦ ?_
    simp only [ncoeff_derivative, ncoeff_nonnegResidueProduct, HasAntidiagonal.antidiagonal_zero,
      sum_singleton, Nat.choose_self, pow_zero, one_smul, Nat.cast_zero, add_zero,
      smul_mul_assoc, mul_smul_comm]; module
  | succ n =>
    rw [nonnegResidueProduct_succ_derivative_left]; refine ext_ncoeff fun m ↦ ?_
    rw [ncoeff_derivative, map_add, map_neg, map_nsmul, Pi.add_apply, Pi.neg_apply,
      Pi.smul_apply, ncoeff_nonnegResidueProduct, ncoeff_nonnegResidueProduct,
      ncoeff_nonnegResidueProduct]
    have hsplit : ∀ ij ∈ antidiagonal (n + 1), (n + 1).choose ij.1 • (-1 : ℤ) ^ ij.2 •
          (A[[(ij.1 : ℤ)]] * (derivative B)[[m + ij.2]] -
            (derivative B)[[m + ij.2]] * A[[(ij.1 : ℤ)]]) =
        (-m) • ((n + 1).choose ij.1 • (-1 : ℤ) ^ ij.2 •
          (A[[(ij.1 : ℤ)]] * B[[m - 1 + ij.2]] - B[[m - 1 + ij.2]] * A[[(ij.1 : ℤ)]])) -
        (n + 1).choose ij.2 • ij.2 • (-1 : ℤ) ^ ij.2 •
          (A[[(ij.1 : ℤ)]] * B[[m - 1 + ij.2]] - B[[m - 1 + ij.2]] * A[[(ij.1 : ℤ)]]) := by
      intro ij hij; rw [ncoeff_derivative, show m + (ij.2 : ℤ) - 1 = m - 1 + ij.2 by omega,
        Nat.choose_symm_of_eq_add (mem_antidiagonal.mp hij).symm]
      simp only [smul_mul_assoc, mul_smul_comm]; module
    rw [sum_congr rfl hsplit, sum_sub_distrib, ← smul_sum]
    have hj : ∑ ij ∈ antidiagonal (n + 1),
          (n + 1).choose ij.2 • ij.2 • (-1 : ℤ) ^ ij.2 •
          (A[[(ij.1 : ℤ)]] * B[[m - 1 + ij.2]] - B[[m - 1 + ij.2]] * A[[(ij.1 : ℤ)]]) =
        -((n + 1) • ∑ ij ∈ antidiagonal n, n.choose ij.1 • (-1 : ℤ) ^ ij.2 •
          (A[[(ij.1 : ℤ)]] * B[[m + ij.2]] - B[[m + ij.2]] * A[[(ij.1 : ℤ)]])) := by
      let term (j i : ℕ) :=
        (-1 : ℤ) ^ j • (A[[(i : ℤ)]] * B[[m - 1 + j]] - B[[m - 1 + j]] * A[[(i : ℤ)]])
      rw [← Nat.sum_antidiagonal_swap]; simp only [Prod.fst_swap, Prod.snd_swap]
      rw [sum_antidiagonal_choose_succ_nsmul_nsmul term n, ← Nat.sum_antidiagonal_swap,
        ← smul_neg, ← sum_neg_distrib]
      congr 1; refine sum_congr rfl fun ij hij ↦ ?_
      simp only [term, Prod.fst_swap, Prod.snd_swap]
      rw [Nat.choose_symm_of_eq_add (mem_antidiagonal.mp hij).symm, pow_succ,
        show m - 1 + ↑(ij.2 + 1) = m + ij.2 by omega]; module
    rw [hj]; abel

/-- The `s`-th mode of `nonnegResidueProduct j X Y` equals the formal residue of
`(z - w)^j [X(z), Y(w)]`. -/
theorem residue_mulSub_pow_commutatorDistribution (X Y : VertexOperator R V) (j : ℕ) (s : ℤ) :
    FormalDistribution.residue ((FormalDistribution.mulSub ^ j)
        (X.commutatorDistribution Y)) s = (nonnegResidueProduct j X Y)[[s]] := by
  rw [FormalDistribution.residue_apply, FormalDistribution.mulSub_pow_apply,
    ncoeff_nonnegResidueProduct]
  exact sum_congr rfl fun _ _ ↦ by rw [commutatorDistribution_apply, zero_add]
end Leibniz

/-! ### 4. Unified $\mathbb{Z}$-indexed field product (`nthProduct`) & translation covariance -/

section NthProduct
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Unified `ℤ`-indexed bilinear `n`-th field product `A_{(n)} B` on `VertexOperator R V`. -/
def nthProduct (n : ℤ) :
    VertexOperator R V →ₗ[R] VertexOperator R V →ₗ[R] VertexOperator R V :=
  match n with
  | (k : ℕ) => nonnegResidueProduct k
  | Int.negSucc k => normalOrderₗ.comp (hasseDeriv k)

/-- Defining piecewise formula for the unified `ℤ`-indexed field product `nthProduct`. -/
theorem nthProduct_def (n : ℤ) :
    nthProduct (R := R) (V := V) n = match n with
      | (k : ℕ) => nonnegResidueProduct k
      | Int.negSucc k => normalOrderₗ.comp (hasseDeriv k) := by cases n <;> simp [nthProduct]

/-- On nonnegative indices `k : ℕ`, `nthProduct (k : ℤ)` equals `nonnegResidueProduct k`. -/
@[simp]
theorem nthProduct_natCast (k : ℕ) (A B : VertexOperator R V) :
    nthProduct (k : ℤ) A B = nonnegResidueProduct k A B := by simp [nthProduct]

/-- The `0`-th field product `nthProduct 0` equals `nonnegResidueProduct 0`. -/
@[simp]
theorem nthProduct_zero (A B : VertexOperator R V) :
    nthProduct 0 A B = nonnegResidueProduct 0 A B := by simpa using nthProduct_natCast 0 A B

/-- Negative-index field products `A_{(-k - 1)} B` equal `:∂^{(k)} A · B:`. -/
theorem nthProduct_neg_succ (k : ℕ) (A B : VertexOperator R V) :
    nthProduct (-(k : ℤ) - 1) A B = normalOrder (hasseDeriv k A) B := by
  rw [show -(k : ℤ) - 1 = Int.negSucc k by omega]; simp [nthProduct]

/-- Pointwise two-`finsum` mode formula for `normalOrder (hasseDeriv k A) B` (`k : ℕ`). -/
theorem normalOrder_hasseDeriv_apply (k : ℕ) (A B : VertexOperator R V) (n : ℤ) (v : V) :
    ((normalOrder (hasseDeriv k A) B)[[n]]) v =
      (∑ᶠ j : ℕ, (j + k).choose k • (A[[-(j : ℤ) - k - 1]]) ((B[[n + j]]) v)) +
      ∑ᶠ j : ℕ, (-1 : ℤ) ^ k • (j + k).choose k •
        (B[[n - j - k - 1]]) ((A[[(j : ℤ)]]) v) := by
  obtain ⟨P, hP⟩ := B.exists_forall_ncoeff_apply_eq_zero v
  obtain ⟨Q, hQ⟩ := A.exists_forall_ncoeff_apply_eq_zero v; let P' := P + n.natAbs
  rw [ncoeff_normalOrder, normalOrderCoeff_eq_sum (hasseDeriv k A) B n v (P := P') (Q := Q + k)
    (fun _ _ ↦ hP _ (by omega))
    (fun _ _ ↦ by rw [ncoeff_hasseDeriv, LinearMap.smul_apply, LinearMap.smul_apply,
      hQ _ (by omega), smul_zero, smul_zero])]
  have h1 : (∑ᶠ j : ℕ, (j + k).choose k • (A[[-(j : ℤ) - k - 1]]) ((B[[n + j]]) v)) =
      ∑ i ∈ range P', ((hasseDeriv k A)[[-(i : ℤ) - 1]]) ((B[[n + i]]) v) := by
    rw [finsum_eq_sum_of_support_subset _ (s := range P') fun _ hj ↦ by
      rw [mem_coe, mem_range]; by_contra! hge
      exact hj (by dsimp only; rw [hP _ (by omega), map_zero, smul_zero])]
    exact sum_congr rfl fun i _ ↦ by
      rw [ncoeff_hasseDeriv, LinearMap.smul_apply, LinearMap.smul_apply, smul_smul,
        neg_one_pow_mul_choose_neg_succ, natCast_zsmul,
        show -(i : ℤ) - 1 - k = -(i : ℤ) - k - 1 by omega]
  have h2 : (∑ᶠ j : ℕ, (-1 : ℤ) ^ k • (j + k).choose k •
        (B[[n - j - k - 1]]) ((A[[(j : ℤ)]]) v)) =
      ∑ i ∈ range (Q + k), (B[[n - i - 1]]) (((hasseDeriv k A)[[(i : ℤ)]]) v) := by
    rw [finsum_eq_sum_of_support_subset _ (s := range Q) fun _ hj ↦ by
      rw [mem_coe, mem_range]; by_contra! hge
      exact hj (by dsimp only; rw [hQ _ (by omega), map_zero, smul_zero, smul_zero])]
    have hz : ∑ i ∈ range k, (B[[n - i - 1]]) (((hasseDeriv k A)[[(i : ℤ)]]) v) = 0 :=
      sum_eq_zero fun i hi ↦ by
        rw [ncoeff_hasseDeriv, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (mem_range.mp hi),
          Nat.cast_zero, zero_smul, smul_zero, LinearMap.zero_apply, map_zero]
    rw [add_comm Q k, sum_range_add, hz, zero_add]; exact sum_congr rfl fun j _ ↦ by
      rw [ncoeff_hasseDeriv, Ring.choose_natCast, LinearMap.smul_apply, LinearMap.smul_apply,
        map_zsmul, map_zsmul, natCast_zsmul, add_comm k j,
        show n - ↑(j + k) - 1 = n - j - k - 1 by omega,
        show (↑(j + k) : ℤ) - k = (j : ℤ) by omega]
  rw [h1, h2]

/-- Pointwise two-`finsum` mode formula for negative field products `A_{(-k - 1)} B` (`k : ℕ`). -/
theorem ncoeff_nthProduct_neg_succ_apply (k : ℕ) (A B : VertexOperator R V) (m : ℤ) (v : V) :
    ((nthProduct (-(k : ℤ) - 1) A B)[[m]]) v =
      (∑ᶠ i : ℕ, (i + k).choose k • (A[[-(i : ℤ) - k - 1]]) ((B[[m + i]]) v)) +
      ∑ᶠ j : ℕ, (-1 : ℤ) ^ k • (j + k).choose k •
        (B[[m - j - k - 1]]) ((A[[(j : ℤ)]]) v) := by
  rw [nthProduct_neg_succ, normalOrder_hasseDeriv_apply]

/-- The `(-1)`-th field product `nthProduct (-1)` equals the normal-ordered product. -/
@[simp]
theorem nthProduct_neg_one (A B : VertexOperator R V) :
    nthProduct (-1) A B = normalOrder A B := by simpa using nthProduct_neg_succ 0 A B

/-- Left action of `scalarField r` under `nthProduct n` equals `r • A` at `n = -1` and `0`
otherwise. -/
@[simp]
theorem nthProduct_scalarField_left (n : ℤ) (r : R) (A : VertexOperator R V) :
    nthProduct n (scalarField r) A = if n = -1 then r • A else 0 := by
  cases n with
  | ofNat k => rw [Int.ofNat_eq_natCast]; simp [show (k : ℤ) ≠ -1 by omega]
  | negSucc k =>
    cases k with
    | zero => change nthProduct (-1) (scalarField r) A = _; simp
    | succ k => simp [nthProduct, show Int.negSucc (k + 1) ≠ -1 by omega]

/-- Right action of `scalarField r` under negative field products yields `r • ∂^{(k)} A`. -/
theorem nthProduct_neg_succ_scalarField_right (k : ℕ) (A : VertexOperator R V) (r : R) :
    nthProduct (-(k : ℤ) - 1) A (scalarField r) = r • hasseDeriv k A := by
  rw [nthProduct_neg_succ, normalOrder_scalarField_right]

/-- Right action of `scalarField r` under nonnegative field products vanishes. -/
theorem nthProduct_natCast_scalarField_right (k : ℕ) (A : VertexOperator R V) (r : R) :
    nthProduct (k : ℤ) A (scalarField r) = 0 := by
  rw [nthProduct_natCast, nonnegResidueProduct_scalarField_right]

/-- Unified formal Leibniz rule `∂(A_{(n)} B) = (∂A)_{(n)} B + A_{(n)} (∂B)` for `n : ℤ`. -/
theorem derivative_nthProduct (n : ℤ) (A B : VertexOperator R V) :
    derivative (nthProduct n A B) =
      nthProduct n (derivative A) B + nthProduct n A (derivative B) := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, nthProduct_natCast, nthProduct_natCast, nthProduct_natCast]
    exact derivative_nonnegResidueProduct k A B
  | negSucc k =>
    rw [show Int.negSucc k = -(k : ℤ) - 1 by omega, nthProduct_neg_succ, nthProduct_neg_succ,
      nthProduct_neg_succ, derivative_normalOrder_hasse, derivative_hasseDeriv,
        hasseDeriv_derivative]

/-- Unified left-derivative identity `(∂A)_{(n)} B = (-n) • A_{(n - 1)} B` for all `n : ℤ`. -/
theorem nthProduct_derivative_left (n : ℤ) (A B : VertexOperator R V) :
    nthProduct n (derivative A) B = (-n) • nthProduct (n - 1) A B := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast]
    cases k with
    | zero => simp
    | succ k =>
      rw [nthProduct_natCast, show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega,
        nthProduct_natCast, nonnegResidueProduct_succ_derivative_left, neg_smul, natCast_zsmul]
  | negSucc k =>
    have hnsmul : ∀ (m : ℕ) (X Y : VertexOperator R V),
        normalOrder (m • X) Y = m • normalOrder X Y := fun m X Y ↦ by
      rw [← Nat.cast_smul_eq_nsmul R, normalOrder_smul_left, Nat.cast_smul_eq_nsmul]
    rw [show Int.negSucc k - 1 = -((k + 1 : ℕ) : ℤ) - 1 by omega,
      show -Int.negSucc k = ((k + 1 : ℕ) : ℤ) by omega,
      show Int.negSucc k = -(k : ℤ) - 1 by omega,
      nthProduct_neg_succ, nthProduct_neg_succ, hasseDeriv_derivative, hnsmul, natCast_zsmul]

/-- If every nonnegative mode of both `A` and `B` annihilates `v`, then every nonnegative mode of
`nthProduct n A B` also annihilates `v`. -/
theorem ncoeff_nthProduct_apply_eq_zero_of_nonneg {A B : VertexOperator R V} {v : V}
    (hA : ∀ n : ℤ, 0 ≤ n → (A[[n]]) v = 0) (hB : ∀ n : ℤ, 0 ≤ n → (B[[n]]) v = 0)
    (n m : ℤ) (hm : 0 ≤ m) :
    ((nthProduct n A B)[[m]]) v = 0 := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, nthProduct_natCast, ncoeff_nonnegResidueProduct, LinearMap.sum_apply]
    refine sum_eq_zero fun ij _ ↦ ?_
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp]
    rw [hB _ (by omega), hA _ (Nat.cast_nonneg _), map_zero, map_zero, sub_zero, smul_zero,
      smul_zero]
  | negSucc k =>
    rw [show Int.negSucc k = -(k : ℤ) - 1 by omega, nthProduct_neg_succ, ncoeff_normalOrder,
      normalOrderCoeff_eq_sum (hasseDeriv k A) B m v (P := 0) (Q := 0)
        (fun _ _ ↦ hB _ (by omega))
        (fun i _ ↦ ncoeff_hasseDeriv_apply_eq_zero_of_nonneg hA k i)]
    simp

/-- If every nonnegative mode of both `A` and `B` annihilates `v`, then the `(-1)`-mode of
`nthProduct n A B` applied to `v` equals `(A[[n]]) ((B[[-1]]) v)`. -/
theorem ncoeff_neg_one_nthProduct_apply_of_nonneg {A B : VertexOperator R V} {v : V}
    (hA : ∀ n : ℤ, 0 ≤ n → (A[[n]]) v = 0) (hB : ∀ n : ℤ, 0 ≤ n → (B[[n]]) v = 0)
    (n : ℤ) :
    ((nthProduct n A B)[[-1]]) v = (A[[n]]) ((B[[-1]]) v) := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, nthProduct_natCast, ncoeff_nonnegResidueProduct, LinearMap.sum_apply,
      sum_eq_single (k, 0) (fun ij hij hne ↦ ?_)
        (fun hk ↦ absurd (HasAntidiagonal.mem_antidiagonal.mpr (add_zero k)) hk)]
    · simp only [Nat.choose_self, pow_zero, one_smul, Nat.cast_zero, add_zero, LinearMap.sub_apply,
        mul_apply_eq_comp, hA (k : ℤ) (Nat.cast_nonneg k), map_zero, sub_zero]
    · have hj : ij.2 ≠ 0 := fun hj ↦
        hne (Prod.ext (by have := HasAntidiagonal.mem_antidiagonal.mp hij; omega) hj)
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp]
      rw [hB _ (by omega), hA _ (Nat.cast_nonneg _), map_zero, map_zero, sub_zero, smul_zero,
        smul_zero]
  | negSucc k =>
    rw [show Int.negSucc k = -(k : ℤ) - 1 by omega, nthProduct_neg_succ, ncoeff_normalOrder,
      normalOrderCoeff_eq_sum (hasseDeriv k A) B (-1) v (P := 1) (Q := 0)
        (fun _ _ ↦ hB _ (by omega))
        (fun i _ ↦ ncoeff_hasseDeriv_apply_eq_zero_of_nonneg hA k i),
      range_one, sum_singleton, range_zero, sum_empty, add_zero, Nat.cast_zero, neg_zero, zero_sub,
      add_zero, ncoeff_neg_one_hasseDeriv]

/-- Characteristic-free **Vertex-Operator Borcherds Iterate Formula**: for arbitrary vertex
operators `X, Y : VertexOperator R V`, `q, n : ℤ`, and `v : V`, the `n`-th mode of
`nthProduct q X Y` applied to `v` expands into the two `finsum` iterate series. -/
theorem ncoeff_nthProduct_apply (X Y : VertexOperator R V) (q n : ℤ) (v : V) :
    ((nthProduct q X Y)[[n]]) v =
      (∑ᶠ i : ℕ, (-1 : ℤ) ^ i • Ring.choose q i • (X[[q - i]]) ((Y[[n + i]]) v)) -
      ∑ᶠ i : ℕ, (-1 : ℤ) ^ i • Ring.choose q i • (q.negOnePow : ℤ) •
        (Y[[n + q - i]]) ((X[[(i : ℤ)]]) v) := by
  cases q with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, nthProduct_natCast, ncoeff_nonnegResidueProduct]
    have hs1 : (∑ᶠ i : ℕ, (-1 : ℤ) ^ i • Ring.choose (k : ℤ) i •
          (X[[(k : ℤ) - i]]) ((Y[[n + i]]) v)) =
        ∑ i ∈ range (k + 1), (-1 : ℤ) ^ i • Ring.choose (k : ℤ) i •
          (X[[(k : ℤ) - i]]) ((Y[[n + i]]) v) :=
      finsum_eq_sum_of_support_subset _ fun i hi ↦ by
        rw [mem_coe, mem_range]; by_contra! hge
        exact hi (by dsimp only; rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt hge,
          Nat.cast_zero, zero_smul, smul_zero])
    have hs2 : (∑ᶠ i : ℕ, (-1 : ℤ) ^ i • Ring.choose (k : ℤ) i •
          (((k : ℤ).negOnePow : ℤ)) • (Y[[n + (k : ℤ) - i]]) ((X[[(i : ℤ)]]) v)) =
        ∑ i ∈ range (k + 1), (-1 : ℤ) ^ i • Ring.choose (k : ℤ) i •
          (((k : ℤ).negOnePow : ℤ)) • (Y[[n + (k : ℤ) - i]]) ((X[[(i : ℤ)]]) v) :=
      finsum_eq_sum_of_support_subset _ fun i hi ↦ by
        rw [mem_coe, mem_range]; by_contra! hge
        exact hi (by dsimp only; rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt hge,
          Nat.cast_zero, zero_smul, smul_zero])
    rw [hs1, hs2]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      mul_apply_eq_comp, smul_sub, sum_sub_distrib]
    congr 1
    · rw [← Nat.sum_antidiagonal_swap]
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ k.choose j • (-1 : ℤ) ^ i • (X[[(j : ℤ)]]) ((Y[[n + i]]) v))]
      refine sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
      rw [Nat.choose_symm hik, Ring.choose_natCast, natCast_zsmul, smul_comm ((-1 : ℤ) ^ i),
        show (k : ℤ) - i = ↑(k - i) by omega]
    · rw [Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ k.choose i • (-1 : ℤ) ^ j • (Y[[n + j]]) ((X[[(i : ℤ)]]) v))]
      refine sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have hpow : (-1 : ℤ) ^ i * (-1 : ℤ) ^ k = (-1 : ℤ) ^ (k - i) := by
        conv_lhs => rw [show k = k - i + i by omega, pow_add]
        rw [mul_comm ((-1 : ℤ) ^ (k - i)), ← mul_assoc, ← pow_add, ← two_mul,
          (even_two_mul i).neg_one_pow, one_mul]
      rw [Ring.choose_natCast, Int.coe_negOnePow_natCast, ← natCast_zsmul (G := V),
        show n + (k : ℤ) - i = n + ↑(k - i) by omega,
        smul_comm (k.choose i : ℤ) ((-1 : ℤ) ^ k), smul_smul ((-1 : ℤ) ^ i) ((-1 : ℤ) ^ k),
        hpow, smul_comm ((-1 : ℤ) ^ (k - i))]
  | negSucc k =>
    rw [show Int.negSucc k = -(k : ℤ) - 1 by omega, nthProduct_neg_succ,
      normalOrder_hasseDeriv_apply, sub_eq_add_neg, ← finsum_neg_distrib]
    congr 1
    · refine finsum_congr fun i ↦ ?_
      rw [smul_smul, neg_one_pow_mul_choose_neg_succ k i, add_comm k i, Nat.choose_symm_add,
        natCast_zsmul, show -(k : ℤ) - 1 - i = -(i : ℤ) - k - 1 by omega]
    · refine finsum_congr fun i ↦ ?_
      have hneg : (((-(k : ℤ) - 1).negOnePow : ℤ)) = -((-1 : ℤ) ^ k) := by
        rw [show -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) by omega, Int.negOnePow_neg,
          Int.coe_negOnePow_natCast, pow_succ, mul_neg_one]
      rw [smul_smul, neg_one_pow_mul_choose_neg_succ k i, hneg, add_comm k i, Nat.choose_symm_add,
        show n + (-(k : ℤ) - 1) - i = n - i - k - 1 by omega, ← natCast_zsmul (G := V)]
      module
end NthProduct

section TranslationCovariance
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- A vertex operator `A` is **translation-covariant** with respect to `T : Module.End R V` if
`[T, A[[n]]] = (derivative A)[[n]]` for every `n : ℤ`. -/
def IsTranslationCovariant (T : Module.End R V) (A : VertexOperator R V) : Prop :=
  ∀ n : ℤ, ⁅T, A[[n]]⁆ = (derivative A)[[n]]

/-- Modewise characterization of `T`-translation covariance:
`[T, A[[n]]] = (derivative A)[[n]]` for all `n : ℤ`. -/
@[grind =]
theorem isTranslationCovariant_iff {T : Module.End R V} {A : VertexOperator R V} :
    IsTranslationCovariant T A ↔ ∀ n : ℤ, ⁅T, A[[n]]⁆ = (derivative A)[[n]] :=
  Iff.rfl

namespace IsTranslationCovariant
/-- Modewise derivation form of `T`-translation covariance applied to `v : V`. -/
theorem apply_ncoeff_apply {T : Module.End R V} {A : VertexOperator R V}
    (hA : IsTranslationCovariant T A) (n : ℤ) (v : V) :
    T ((A[[n]]) v) = ((derivative A)[[n]]) v + (A[[n]]) (T v) := by
  have h := LinearMap.congr_fun (isTranslationCovariant_iff.mp hA n) v
  rwa [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    sub_eq_iff_eq_add] at h

/-- Characteristic-free divided-power recursion `r! • B_{(-r-1)} vacuum = T^r (B_{(-1)} vacuum)`
for a `T`-translation-covariant field `B` and a `T`-annihilated vector `vacuum`. -/
theorem factorial_smul_ncoeff_apply_eq {vacuum : V} {T : Module.End R V} (hT₀ : T vacuum = 0)
    {B : VertexOperator R V} (hB : IsTranslationCovariant T B) (r : ℕ) :
    r.factorial • (B[[-(r : ℤ) - 1]]) vacuum = (T ^ r) ((B[[-1]]) vacuum) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hrec : T ((B[[-(r : ℤ) - 1]]) vacuum) =
        (r + 1) • (B[[-((r + 1 : ℕ) : ℤ) - 1]]) vacuum := by
      rw [hB.apply_ncoeff_apply, hT₀, map_zero, add_zero, ncoeff_derivative,
        LinearMap.smul_apply, show -(-(r : ℤ) - 1) = ((r + 1 : ℕ) : ℤ) by omega,
        show -(r : ℤ) - 1 - 1 = -((r + 1 : ℕ) : ℤ) - 1 by omega, natCast_zsmul]
    rw [pow_succ', mul_apply_eq_comp, ← ih, map_nsmul, hrec, Nat.factorial_succ, mul_nsmul,
      smul_comm]

/-- The zero formal field is `T`-translation-covariant. -/
theorem zero (T : Module.End R V) : IsTranslationCovariant T (0 : VertexOperator R V) :=
  isTranslationCovariant_iff.mpr fun _ ↦ by simp [Ring.lie_def]

/-- Every scalar constant field `scalarField r` is `T`-translation-covariant. -/
theorem scalarField (T : Module.End R V) (r : R) :
    IsTranslationCovariant T (VertexOperator.scalarField r) := by
  rw [isTranslationCovariant_iff]; intro n
  rw [derivative_scalarField, map_zero, Pi.zero_apply, ncoeff_scalarField]; split_ifs
  · ext; simp [Ring.lie_def, Algebra.algebraMap_eq_smul_one]
  · simp [Ring.lie_def]

/-- `T`-translation covariance is closed under addition. -/
theorem add {T : Module.End R V} {A B : VertexOperator R V}
    (hA : IsTranslationCovariant T A) (hB : IsTranslationCovariant T B) :
    IsTranslationCovariant T (A + B) := by
  rw [isTranslationCovariant_iff]; intro n
  rw [map_add, Pi.add_apply, map_add, map_add, Pi.add_apply,
    ← isTranslationCovariant_iff.mp hA n, ← isTranslationCovariant_iff.mp hB n]
  simp only [Ring.lie_def, mul_add, add_mul]; abel

/-- `T`-translation covariance is closed under `R`-scalar multiplication. -/
theorem smul {T : Module.End R V} {A : VertexOperator R V}
    (r : R) (hA : IsTranslationCovariant T A) :
    IsTranslationCovariant T (r • A) := by
  rw [isTranslationCovariant_iff]; intro n
  rw [map_smul, Pi.smul_apply, map_smul, map_smul, Pi.smul_apply,
    ← isTranslationCovariant_iff.mp hA n]
  simp only [Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]

/-- `T`-translation covariance is closed under negation. -/
theorem neg {T : Module.End R V} {A : VertexOperator R V}
    (hA : IsTranslationCovariant T A) : IsTranslationCovariant T (-A) := by
  rw [isTranslationCovariant_iff]; intro n
  rw [map_neg, Pi.neg_apply, map_neg, map_neg, Pi.neg_apply, ← isTranslationCovariant_iff.mp hA n]
  simp only [Ring.lie_def, mul_neg, neg_mul]; abel

/-- `T`-translation covariance is closed under subtraction. -/
theorem sub {T : Module.End R V} {A B : VertexOperator R V}
    (hA : IsTranslationCovariant T A) (hB : IsTranslationCovariant T B) :
    IsTranslationCovariant T (A - B) := by
  rw [isTranslationCovariant_iff]; intro n
  rw [map_sub, Pi.sub_apply, map_sub, map_sub, Pi.sub_apply,
    ← isTranslationCovariant_iff.mp hA n, ← isTranslationCovariant_iff.mp hB n]
  simp only [Ring.lie_def, mul_sub, sub_mul]; abel

/-- `T`-translation covariance is closed under finite sums. -/
theorem sum {ι : Type*} {T : Module.End R V} (s : Finset ι) {A : ι → VertexOperator R V}
    (hA : ∀ i ∈ s, IsTranslationCovariant T (A i)) :
    IsTranslationCovariant T (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero T
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact (hA i (mem_insert_self i s)).add (ih fun j hj ↦ hA j (mem_insert_of_mem hj))

/-- `T`-translation covariance is closed under `derivative`. -/
theorem derivative {T : Module.End R V} {A : VertexOperator R V}
    (hA : IsTranslationCovariant T A) :
    IsTranslationCovariant T (VertexOperator.derivative A) := by
  rw [isTranslationCovariant_iff]; intro n
  rw [ncoeff_derivative, ncoeff_derivative, ← isTranslationCovariant_iff.mp hA (n - 1)]
  simp only [Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]

/-- `T`-translation covariance is closed under iterated formal derivatives `∂^k`. -/
theorem iterate_derivative {T : Module.End R V} {A : VertexOperator R V}
    (hA : IsTranslationCovariant T A) (k : ℕ) :
    IsTranslationCovariant T ((VertexOperator.derivative (R := R) (V := V))^[k] A) := by
  induction k with
  | zero => exact hA
  | succ _ ih => rw [Function.iterate_succ_apply']; exact ih.derivative

/-- Over any commutative ring `R`, `T`-translation covariance is closed under `hasseDeriv k`. -/
theorem hasseDeriv {T : Module.End R V} {A : VertexOperator R V}
    (hA : IsTranslationCovariant T A) (k : ℕ) :
    IsTranslationCovariant T (VertexOperator.hasseDeriv k A) := by
  rw [isTranslationCovariant_iff]; intro m
  rw [ncoeff_derivative, ncoeff_hasseDeriv, ncoeff_hasseDeriv]
  have hlie : ⁅T, (-1 : ℤ) ^ k • Ring.choose m k • A[[m - k]]⁆ =
      (-1 : ℤ) ^ k • Ring.choose m k • ⁅T, A[[m - k]]⁆ := by
    ext v; simp only [Ring.lie_def, LinearMap.sub_apply, LinearMap.smul_apply,
      mul_apply_eq_comp, map_zsmul]; module
  rw [hlie, isTranslationCovariant_iff.mp hA (m - k), ncoeff_derivative]
  simp only [smul_smul, show m - (k : ℤ) - 1 = m - 1 - k by omega]
  congr 1; linear_combination -((-1 : ℤ) ^ k) * sub_mul_choose_eq m k

/-- `T`-translation covariance is closed under `nonnegResidueProduct n`. -/
theorem nonnegResidueProduct {T : Module.End R V} {A B : VertexOperator R V}
    (hA : IsTranslationCovariant T A) (hB : IsTranslationCovariant T B) (n : ℕ) :
    IsTranslationCovariant T (VertexOperator.nonnegResidueProduct n A B) := by
  rw [isTranslationCovariant_iff]; intro m
  rw [derivative_nonnegResidueProduct, map_add, Pi.add_apply, ncoeff_nonnegResidueProduct,
    ncoeff_nonnegResidueProduct, ncoeff_nonnegResidueProduct]
  have hlie_sum : ⁅T, ∑ ij ∈ antidiagonal n, n.choose ij.1 • (-1 : ℤ) ^ ij.2 •
        (A[[(ij.1 : ℤ)]] * B[[m + ij.2]] - B[[m + ij.2]] * A[[(ij.1 : ℤ)]])⁆ =
      ∑ ij ∈ antidiagonal n, n.choose ij.1 • (-1 : ℤ) ^ ij.2 •
        ⁅T, A[[(ij.1 : ℤ)]] * B[[m + ij.2]] - B[[m + ij.2]] * A[[(ij.1 : ℤ)]]⁆ := by
    rw [Ring.lie_def, mul_sum, sum_mul, ← sum_sub_distrib]; refine sum_congr rfl fun _ _ ↦ ?_
    ext; simp only [Ring.lie_def, LinearMap.sub_apply, LinearMap.smul_apply,
      mul_apply_eq_comp, map_nsmul, map_zsmul]; module
  rw [hlie_sum, ← sum_add_distrib]; refine sum_congr rfl fun ij _ ↦ ?_
  have hcomm : ⁅T, A[[(ij.1 : ℤ)]] * B[[m + ij.2]] - B[[m + ij.2]] * A[[(ij.1 : ℤ)]]⁆ =
      (⁅T, A[[(ij.1 : ℤ)]]⁆ * B[[m + ij.2]] - B[[m + ij.2]] * ⁅T, A[[(ij.1 : ℤ)]]⁆) +
      (A[[(ij.1 : ℤ)]] * ⁅T, B[[m + ij.2]]⁆ -
        ⁅T, B[[m + ij.2]]⁆ * A[[(ij.1 : ℤ)]]) := by
    ext; simp only [Ring.lie_def, LinearMap.sub_apply, LinearMap.add_apply,
      mul_apply_eq_comp, map_sub]; abel
  rw [hcomm, isTranslationCovariant_iff.mp hA _, isTranslationCovariant_iff.mp hB _,
    smul_add, smul_add]

/-- `T`-translation covariance is closed under `normalOrder`. -/
theorem normalOrder {T : Module.End R V} {A B : VertexOperator R V}
    (hA : IsTranslationCovariant T A) (hB : IsTranslationCovariant T B) :
    IsTranslationCovariant T (VertexOperator.normalOrder A B) := by
  rw [isTranslationCovariant_iff]; intro n; ext v
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    derivative_normalOrder_hasse, map_add, Pi.add_apply, LinearMap.add_apply, sub_eq_iff_eq_add]
  obtain ⟨P₁, hP₁⟩ := B.exists_forall_ncoeff_apply_eq_zero v
  obtain ⟨P₂, hP₂⟩ := B.exists_forall_ncoeff_apply_eq_zero (T v)
  obtain ⟨Q₁, hQ₁⟩ := A.exists_forall_ncoeff_apply_eq_zero v
  obtain ⟨Q₂, hQ₂⟩ := A.exists_forall_ncoeff_apply_eq_zero (T v)
  let P := P₁ + P₂ + n.natAbs + 2; let Q := Q₁ + Q₂ + 2
  have hBv (i : ℕ) (hi : P ≤ i) : (B[[n + i]]) v = 0 := hP₁ _ (by omega)
  have hBTv (i : ℕ) (hi : P ≤ i) : (B[[n + i]]) (T v) = 0 := hP₂ _ (by omega)
  have hdBv (i : ℕ) (hi : P ≤ i) : ((VertexOperator.derivative B)[[n + i]]) v = 0 := by
    rw [ncoeff_derivative, LinearMap.smul_apply, hP₁ _ (by omega), smul_zero]
  have hAv (i : ℕ) (hi : Q ≤ i) : (A[[(i : ℤ)]]) v = 0 := hQ₁ _ (by omega)
  have hATv (i : ℕ) (hi : Q ≤ i) : (A[[(i : ℤ)]]) (T v) = 0 := hQ₂ _ (by omega)
  have hdAv (i : ℕ) (hi : Q ≤ i) : ((VertexOperator.derivative A)[[(i : ℤ)]]) v = 0 := by
    rw [ncoeff_derivative, LinearMap.smul_apply]
    rcases i with _ | i
    · omega
    · rw [show (↑(i + 1) : ℤ) - 1 = (i : ℤ) by omega, hQ₁ _ (by omega), smul_zero]
  simp only [ncoeff_normalOrder]
  rw [normalOrderCoeff_eq_sum A B n v hBv hAv, normalOrderCoeff_eq_sum A B n (T v) hBTv hATv,
    normalOrderCoeff_eq_sum (VertexOperator.derivative A) B n v hBv hdAv,
    normalOrderCoeff_eq_sum A (VertexOperator.derivative B) n v hdBv hAv,
    map_add, map_sum, map_sum,
    sum_congr rfl (s₁ := range P) (fun i _ ↦ show T ((A[[-(i : ℤ) - 1]]) ((B[[n + i]]) v)) =
      ((VertexOperator.derivative A)[[-(i : ℤ) - 1]]) ((B[[n + i]]) v) +
      ((A[[-(i : ℤ) - 1]]) (((VertexOperator.derivative B)[[n + i]]) v) +
      (A[[-(i : ℤ) - 1]]) ((B[[n + i]]) (T v))) by
      rw [hA.apply_ncoeff_apply, hB.apply_ncoeff_apply, map_add]),
    sum_congr rfl (s₁ := range Q) (fun i _ ↦ show T ((B[[n - i - 1]]) ((A[[(i : ℤ)]]) v)) =
      ((VertexOperator.derivative B)[[n - i - 1]]) ((A[[(i : ℤ)]]) v) +
      ((B[[n - i - 1]]) (((VertexOperator.derivative A)[[(i : ℤ)]]) v) +
      (B[[n - i - 1]]) ((A[[(i : ℤ)]]) (T v))) by
      rw [hB.apply_ncoeff_apply, hA.apply_ncoeff_apply, map_add]),
    sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib]; abel

/-- Over any commutative ring `R`, `T`-translation covariance is closed under `nthProduct n`. -/
theorem nthProduct {T : Module.End R V} {A B : VertexOperator R V}
    (hA : IsTranslationCovariant T A) (hB : IsTranslationCovariant T B) (n : ℤ) :
    IsTranslationCovariant T (VertexOperator.nthProduct n A B) := by
  cases n with
  | ofNat k => rw [Int.ofNat_eq_natCast, nthProduct_natCast]; exact hA.nonnegResidueProduct hB k
  | negSucc k =>
    rw [show Int.negSucc k = -(k : ℤ) - 1 by omega, nthProduct_neg_succ]
    exact (hA.hasseDeriv k).normalOrder hB
end IsTranslationCovariant

/-- Non-vacuity witness: over any nontrivial `R`-module `V`, there exists a formal field on `V`
that is not `0`-translation-covariant (namely `id_V z`, whose derivative is `id_V`). -/
theorem exists_not_isTranslationCovariant_zero [Nontrivial V] :
    ∃ A : VertexOperator R V, ¬ IsTranslationCovariant (0 : Module.End R V) A := by
  have hf : ∀ v : V, BddBelow (Function.support fun k : ℤ ↦
      (if k = 1 then (1 : Module.End R V) else 0) v) :=
    fun _ ↦ ⟨1, fun _ hk ↦ not_lt.mp fun hlt ↦ hk (by simp [ne_of_lt hlt])⟩
  refine ⟨of_coeff (fun k ↦ if k = 1 then (1 : Module.End R V) else 0) hf, fun hcov ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have h := LinearMap.congr_fun (isTranslationCovariant_iff.mp hcov (-1)) v
  exact hv <| by simpa [Ring.lie_def, ncoeff_derivative] using h.symm
end TranslationCovariance

end PaperLib.Algebra.Vertex.VertexOperator

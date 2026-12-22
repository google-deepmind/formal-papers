module

public import PaperLib.KnotTheory.Slice.FoxMilnor
public import TauCeti.Algebra.Polynomial.Laurent.Derivative
public import TauCeti.KnotTheory.SeifertMatrix.Polynomial.Conway

/-!
# Reduced Conway Polynomial, Casson–Conway Invariant, and Levine's Realization Theorem

This module develops the reduced Conway polynomial `Matrix.reducedConwayPolynomial`, the second
Conway (Casson–Conway) coefficient `TauCeti.KnotTheory.cassonConwayCoeff`, division-free Laurent
derivative formulas at `T = 1` and modulo-`16` determinant congruences at `T = -1`, and Levine's
explicit `2g × 2g` block-tridiagonal realization theorem characterizing all Conway and Alexander
polynomials of even-size knot Seifert matrices over arbitrary commutative rings.

## Main declarations

* `Matrix.reducedConwayPolynomial`, `Matrix.comp_X_sq_reducedConwayPolynomial`,
  `Matrix.eval₂_C_T_sub_two_reducedConwayPolynomial`, `Matrix.conwayPolynomial_fromBlocks_zero`,
  `Matrix.coeff_zero_conwayPolynomial`, `Matrix.conwayPolynomial_enlargeColumn`:
  reduced Conway polynomial in `Z = X²`, block multiplicativity, constant-term determinant formula,
  and elementary enlargement invariance.
* `TauCeti.KnotTheory.cassonConwayCoeff`, `TauCeti.KnotTheory.cassonConwayCoeff_fromBlocks_zero`,
  `TauCeti.KnotTheory.IntegralSquareMatrix.SEquivalent.cassonConwayCoeff_eq`,
  `TauCeti.KnotTheory.conwayPolynomial_stevedoreSeifertMatrix`:
  the Casson–Conway invariant `c₂`, S-equivalence invariance, connected-sum additivity, and
  concrete genus-one values on the trefoil (`1`), figure-eight (`-1`), and stevedore (`-2`).
* `TauCeti.KnotTheory.eval₂_one_derivative_alexander`,
  `TauCeti.KnotTheory.eval₂_one_derivative_derivative_alexander`,
  `TauCeti.KnotTheory.sixteen_dvd_eval₂_neg_one_alexander_sub`,
  `TauCeti.KnotTheory.eval₂_neg_one_alexander_modEq_sixteen`:
  Laurent derivative formulas at `T = 1` and modulo-`16` determinant congruences at `T = -1`.
* `TauCeti.KnotTheory.levineSeifertMatrix`, `TauCeti.KnotTheory.levineRealizationMatrix`,
  `TauCeti.KnotTheory.conwayPolynomial_levineSeifertMatrix`,
  `TauCeti.KnotTheory.exists_conwayPolynomial_eq_iff`,
  `TauCeti.KnotTheory.exists_alexander_eq_iff`:
  Levine's realization matrices and complete `iff` characterizations over any commutative ring.
-/

@[expose] public section

open LaurentPolynomial Matrix TauCeti.KnotTheory
open scoped Polynomial

/-! ### 1. Reduced Conway polynomial, block multiplicativity, and constant-term evaluation -/

namespace Matrix

section SeifertConwayBlocks

variable {R : Type*} [CommRing R]

private theorem comp_X_sq_injective :
    Function.Injective (fun q : R[X] ↦ q.comp (Polynomial.X ^ 2)) := fun _ _ hq ↦ by
  ext m; simpa only [← Polynomial.expand_eq_comp_X_pow, mul_comm 2 m,
    Polynomial.coeff_expand_mul (by norm_num : 0 < 2)] using
    congrArg (fun p : R[X] ↦ p.coeff (2 * m)) hq

/-- Orthogonal block decomposition of `Matrix.seifertConwayMatrix`. -/
@[simp]
theorem seifertConwayMatrix_fromBlocks_zero {ι κ : Type*} (V : Matrix ι ι R) (W : Matrix κ κ R) :
    (fromBlocks V 0 0 W).seifertConwayMatrix =
      fromBlocks V.seifertConwayMatrix 0 0 W.seifertConwayMatrix := by
  ext (i | i) (j | j) <;> simp [seifertConwayMatrix_apply]

end SeifertConwayBlocks

section ReducedConway

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **reduced Conway polynomial** `∇̃_V(Z) = ∑_{m ≥ 0} c_{2m}(∇_V) Z^m` of a square matrix `V`,
obtained by extracting the even-degree coefficients of `V.conwayPolynomial`. -/
noncomputable def reducedConwayPolynomial (V : Matrix ι ι R) : R[X] :=
  ∑ m ∈ Finset.range (V.conwayPolynomial.natDegree / 2 + 1),
    Polynomial.monomial m (V.conwayPolynomial.coeff (2 * m))

/-- Explicit finite-sum formula for `Matrix.reducedConwayPolynomial`. -/
theorem reducedConwayPolynomial_def (V : Matrix ι ι R) :
    V.reducedConwayPolynomial = ∑ m ∈ Finset.range (V.conwayPolynomial.natDegree / 2 + 1),
      Polynomial.monomial m (V.conwayPolynomial.coeff (2 * m)) := rfl

/-- The `m`-th coefficient of `V.reducedConwayPolynomial` is `V.conwayPolynomial.coeff (2 * m)`. -/
@[simp, grind =]
theorem coeff_reducedConwayPolynomial (V : Matrix ι ι R) (m : ℕ) :
    V.reducedConwayPolynomial.coeff m = V.conwayPolynomial.coeff (2 * m) := by
  rw [reducedConwayPolynomial_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hm
  · rfl
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- Substituting `X²` in `V.reducedConwayPolynomial` recovers `V.conwayPolynomial` (`|ι|` even). -/
@[simp]
theorem comp_X_sq_reducedConwayPolynomial (V : Matrix ι ι R) (h : Even (Fintype.card ι)) :
    V.reducedConwayPolynomial.comp (Polynomial.X ^ 2) = V.conwayPolynomial := by
  ext n; rw [← Polynomial.expand_eq_comp_X_pow, Polynomial.coeff_expand (by norm_num : 0 < 2)]
  by_cases hn : 2 ∣ n
  · obtain ⟨m, rfl⟩ := hn; simp [Nat.mul_div_cancel_left m (by norm_num : 0 < 2)]
  · simp only [hn, ↓reduceIte]
    exact (V.coeff_conwayPolynomial_eq_zero_of_odd h n
      (Nat.not_even_iff_odd.mp fun he ↦ hn (even_iff_two_dvd.mp he))).symm

/-- Uniqueness of `V.reducedConwayPolynomial` via `q(X²) = V.conwayPolynomial` (`|ι|` even). -/
theorem reducedConwayPolynomial_eq_iff (V : Matrix ι ι R) (h : Even (Fintype.card ι)) (q : R[X]) :
    q = V.reducedConwayPolynomial ↔ q.comp (Polynomial.X ^ 2) = V.conwayPolynomial := by
  rw [← V.comp_X_sq_reducedConwayPolynomial h]; exact (comp_X_sq_injective (R := R)).eq_iff.symm

/-- Evaluating `V.reducedConwayPolynomial` at `T + T⁻¹ - 2` recovers `alexander V` (`|ι|` even). -/
@[simp]
theorem eval₂_C_T_sub_two_reducedConwayPolynomial (V : Matrix ι ι R) (h : Even (Fintype.card ι)) :
    Polynomial.eval₂ C (T 1 + T (-1) - 2) V.reducedConwayPolynomial = alexander V := by
  let u : R[T;T⁻¹]ˣ := (isUnit_T (R := R) 1).unit
  have hu_sq : ((u ^ 2 : R[T;T⁻¹]ˣ) : R[T;T⁻¹]) = T 2 := by
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, T_pow]; norm_num
  apply TauCeti.eval₂_C_injective_of_val_eq_T hu_sq (by norm_num)
  rw [← Polynomial.eval₂_comp_X_sq_eq_laurent_eval₂ V.reducedConwayPolynomial C u,
    V.comp_X_sq_reducedConwayPolynomial h, V.eval₂_conwayPolynomial_eq_alexander h C u]

/-- Uniqueness of `V.reducedConwayPolynomial` via `q(T + T⁻¹ - 2) = alexander V` (`|ι|` even). -/
theorem reducedConwayPolynomial_eq_iff_eval₂ (V : Matrix ι ι R) (h : Even (Fintype.card ι))
    (q : R[X]) : q = V.reducedConwayPolynomial ↔
      Polynomial.eval₂ C (T 1 + T (-1) - 2) q = alexander V := by
  rw [← V.eval₂_C_T_sub_two_reducedConwayPolynomial h]
  have heq : (T 1 + T (-1) - 2 : R[T;T⁻¹]) = T 1 + C 1 * T (-1) + C (-2) := by
    have h2 : (C (-2) : R[T;T⁻¹]) = -2 := by
      rw [map_neg, one_add_one_eq_two.symm, map_add, map_one, one_add_one_eq_two]
    rw [map_one, one_mul, h2, sub_eq_add_neg]
  exact (show Function.Injective (Polynomial.eval₂ C (T 1 + T (-1) - 2) : R[X] → R[T;T⁻¹]) by
    simpa only [heq] using eval₂_C_T_add_C_mul_T_neg_add_C_injective (R := R) 1 (-2)).eq_iff.symm

/-- On an empty index type, `V.reducedConwayPolynomial` equals `1`. -/
@[simp]
theorem reducedConwayPolynomial_of_isEmpty [IsEmpty ι] (V : Matrix ι ι R) :
    V.reducedConwayPolynomial = 1 := by ext m; rcases m with _ | m <;> simp [Polynomial.coeff_one]

/-- Simultaneous bijective reindexing preserves `Matrix.reducedConwayPolynomial`. -/
@[simp]
theorem reducedConwayPolynomial_submatrix_equiv_self {κ : Type*} [Fintype κ] [DecidableEq κ]
    (V : Matrix ι ι R) (e : κ ≃ ι) :
    (V.submatrix e e).reducedConwayPolynomial = V.reducedConwayPolynomial := by ext m; simp

/-- Transposing a matrix preserves `Matrix.reducedConwayPolynomial`. -/
@[simp]
theorem reducedConwayPolynomial_transpose (V : Matrix ι ι R) :
    Vᵀ.reducedConwayPolynomial = V.reducedConwayPolynomial := by ext m; simp

/-- Congruence by a matrix whose determinant squares to `1` preserves `reducedConwayPolynomial`. -/
theorem reducedConwayPolynomial_congruence_of_det_sq_eq_one {P : Matrix ι ι R}
    (V : Matrix ι ι R) (hP : P.det ^ 2 = 1) :
    (P * V * Pᵀ).reducedConwayPolynomial = V.reducedConwayPolynomial := by
  ext m; simp [conwayPolynomial_congruence_of_det_sq_eq_one V hP]

/-- Negating a square matrix multiplies its canonical Conway polynomial by `(-1) ^ |ι|`. -/
theorem conwayPolynomial_neg_eq_smul (V : Matrix ι ι R) :
    (-V).conwayPolynomial = (-1 : R) ^ Fintype.card ι • V.conwayPolynomial := by
  apply Eq.symm; rw [conwayPolynomial_eq_iff]
  have hmat : (-V).seifertConwayMatrix = -V.seifertConwayMatrix := by
    ext i j; simp [seifertConwayMatrix_apply]; ring
  rw [seifertConwayDeterminant_def, hmat, det_neg, ← seifertConwayDeterminant_def,
    ← V.eval₂_C_conwayPolynomial, Polynomial.smul_eq_C_mul, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, map_pow, map_neg, map_one]

/-- Negating an even-size matrix preserves its canonical Conway polynomial. -/
theorem conwayPolynomial_neg (V : Matrix ι ι R) (h : Even (Fintype.card ι)) :
    (-V).conwayPolynomial = V.conwayPolynomial := by
  rw [conwayPolynomial_neg_eq_smul, h.neg_one_pow, one_smul]

/-- Negating an even-size matrix preserves its reduced Conway polynomial. -/
theorem reducedConwayPolynomial_neg (V : Matrix ι ι R) (h : Even (Fintype.card ι)) :
    (-V).reducedConwayPolynomial = V.reducedConwayPolynomial := by
  ext m; simp [V.conwayPolynomial_neg h]

/-- Multiplicativity of `Matrix.seifertConwayDeterminant` on orthogonal block sums. -/
@[simp]
theorem seifertConwayDeterminant_fromBlocks_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    (V : Matrix ι ι R) (W : Matrix κ κ R) :
    (fromBlocks V 0 0 W).seifertConwayDeterminant =
      V.seifertConwayDeterminant * W.seifertConwayDeterminant := by
  rw [seifertConwayDeterminant_def, seifertConwayMatrix_fromBlocks_zero, det_fromBlocks_zero₂₁,
    seifertConwayDeterminant_def, seifertConwayDeterminant_def]

/-- **Block-diagonal multiplicativity of the Conway polynomial**: for any finite index types `ι`
and `κ` (even or odd), `(V ⊕ W).conwayPolynomial = V.conwayPolynomial * W.conwayPolynomial`. -/
@[simp]
theorem conwayPolynomial_fromBlocks_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    (V : Matrix ι ι R) (W : Matrix κ κ R) :
    (fromBlocks V 0 0 W).conwayPolynomial = V.conwayPolynomial * W.conwayPolynomial := by
  apply Eq.symm; rw [conwayPolynomial_eq_iff, Polynomial.eval₂_mul, V.eval₂_C_conwayPolynomial,
    W.eval₂_C_conwayPolynomial, seifertConwayDeterminant_fromBlocks_zero]

/-- **Block-diagonal multiplicativity of the reduced Conway polynomial** for even-size matrices. -/
theorem reducedConwayPolynomial_fromBlocks_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    (V : Matrix ι ι R) (W : Matrix κ κ R)
    (hV : Even (Fintype.card ι)) (hW : Even (Fintype.card κ)) :
    (fromBlocks V 0 0 W).reducedConwayPolynomial =
      V.reducedConwayPolynomial * W.reducedConwayPolynomial := by
  have hVW : Even (Fintype.card (ι ⊕ κ)) := by rw [Fintype.card_sum]; exact hV.add hW
  apply Eq.symm; rw [reducedConwayPolynomial_eq_iff _ hVW, Polynomial.mul_comp,
    V.comp_X_sq_reducedConwayPolynomial hV, W.comp_X_sq_reducedConwayPolynomial hW,
    conwayPolynomial_fromBlocks_zero]

/-- **Unconditional constant-term formula**: for a square matrix `V` of any finite size (even or
odd), the constant term `V.conwayPolynomial.coeff 0` equals `(V - Vᵀ).det`. -/
@[simp]
theorem coeff_zero_conwayPolynomial (V : Matrix ι ι R) :
    V.conwayPolynomial.coeff 0 = (V - Vᵀ).det := by
  rw [Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.eval₂_id]
  simpa using V.eval₂_conwayPolynomial (RingHom.id R) (1 : Rˣ)

/-- Evaluating `V.conwayPolynomial` at `0` gives `(V - Vᵀ).det` in every finite matrix size. -/
@[simp]
theorem eval_zero_conwayPolynomial (V : Matrix ι ι R) :
    V.conwayPolynomial.eval 0 = (V - Vᵀ).det := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_zero_conwayPolynomial]

/-- The constant term of `V.reducedConwayPolynomial` equals `(V - Vᵀ).det` in every finite size. -/
theorem coeff_zero_reducedConwayPolynomial (V : Matrix ι ι R) :
    V.reducedConwayPolynomial.coeff 0 = (V - Vᵀ).det := by simp

/-- Evaluating `V.reducedConwayPolynomial` at `0` gives `(V - Vᵀ).det` in every finite size. -/
@[simp]
theorem eval_zero_reducedConwayPolynomial (V : Matrix ι ι R) :
    V.reducedConwayPolynomial.eval 0 = (V - Vᵀ).det := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_zero_reducedConwayPolynomial]

/-- Elementary column enlargement preserves `Matrix.conwayPolynomial` in every finite size. -/
@[simp]
theorem conwayPolynomial_enlargeColumn (V : Matrix ι ι R) (ξ : ι → R) :
    (enlargeColumn V ξ).conwayPolynomial = V.conwayPolynomial :=
  conwayPolynomial_eq_of_alexander_eq _ _ (by simp [Fintype.card_sum]) (alexander_enlargeColumn V ξ)

/-- Elementary row enlargement preserves `Matrix.conwayPolynomial` in every finite size. -/
@[simp]
theorem conwayPolynomial_enlargeRow (V : Matrix ι ι R) (η : ι → R) :
    (enlargeRow V η).conwayPolynomial = V.conwayPolynomial :=
  conwayPolynomial_eq_of_alexander_eq _ _ (by simp [Fintype.card_sum]) (alexander_enlargeRow V η)

/-- Elementary column enlargement preserves `Matrix.reducedConwayPolynomial` in every size. -/
@[simp]
theorem reducedConwayPolynomial_enlargeColumn (V : Matrix ι ι R) (ξ : ι → R) :
    (enlargeColumn V ξ).reducedConwayPolynomial = V.reducedConwayPolynomial := by ext m; simp

/-- Elementary row enlargement preserves `Matrix.reducedConwayPolynomial` in every size. -/
@[simp]
theorem reducedConwayPolynomial_enlargeRow (V : Matrix ι ι R) (η : ι → R) :
    (enlargeRow V η).reducedConwayPolynomial = V.reducedConwayPolynomial := by ext m; simp

end ReducedConway

end Matrix

/-! ### 2. Casson–Conway second coefficient, S-equivalence, and concrete knot values -/

namespace TauCeti.KnotTheory

section CassonConway

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **second Conway coefficient** (or **Casson–Conway invariant**) `c₂(V) = coeff 2 ∇_V` of a
square matrix `V` over a commutative ring `R`. -/
noncomputable def cassonConwayCoeff (V : Matrix ι ι R) : R := V.conwayPolynomial.coeff 2

/-- Defining formula `cassonConwayCoeff V = V.conwayPolynomial.coeff 2`. -/
theorem cassonConwayCoeff_def (V : Matrix ι ι R) :
    cassonConwayCoeff V = V.conwayPolynomial.coeff 2 := rfl

/-- `cassonConwayCoeff V` equals the linear coefficient `V.reducedConwayPolynomial.coeff 1`. -/
theorem cassonConwayCoeff_eq_coeff_one_reducedConwayPolynomial (V : Matrix ι ι R) :
    cassonConwayCoeff V = V.reducedConwayPolynomial.coeff 1 := by simp [cassonConwayCoeff_def]

/-- On an empty index type, `cassonConwayCoeff V` vanishes. -/
@[simp]
theorem cassonConwayCoeff_of_isEmpty [IsEmpty ι] (V : Matrix ι ι R) :
    cassonConwayCoeff V = 0 := by simp [cassonConwayCoeff_def, Polynomial.coeff_one]

/-- Simultaneous bijective reindexing preserves `cassonConwayCoeff`. -/
@[simp]
theorem cassonConwayCoeff_submatrix_equiv_self {κ : Type*} [Fintype κ] [DecidableEq κ]
    (V : Matrix ι ι R) (e : κ ≃ ι) :
    cassonConwayCoeff (V.submatrix e e) = cassonConwayCoeff V := by simp [cassonConwayCoeff_def]

/-- Transposing a matrix preserves `cassonConwayCoeff`. -/
@[simp]
theorem cassonConwayCoeff_transpose (V : Matrix ι ι R) :
    cassonConwayCoeff Vᵀ = cassonConwayCoeff V := by simp [cassonConwayCoeff_def]

/-- Negating an even-size matrix preserves its Casson–Conway invariant. -/
theorem cassonConwayCoeff_neg (V : Matrix ι ι R) (h : Even (Fintype.card ι)) :
    cassonConwayCoeff (-V) = cassonConwayCoeff V := by
  rw [cassonConwayCoeff_def, V.conwayPolynomial_neg h, ← cassonConwayCoeff_def]

/-- Congruence by a matrix whose determinant squares to `1` preserves `cassonConwayCoeff`. -/
theorem cassonConwayCoeff_congruence_of_det_sq_eq_one {P : Matrix ι ι R}
    (V : Matrix ι ι R) (hP : P.det ^ 2 = 1) :
    cassonConwayCoeff (P * V * Pᵀ) = cassonConwayCoeff V := by
  rw [cassonConwayCoeff_def, conwayPolynomial_congruence_of_det_sq_eq_one V hP,
    ← cassonConwayCoeff_def]

/-- Elementary column enlargement preserves `cassonConwayCoeff` in every finite matrix size. -/
@[simp]
theorem cassonConwayCoeff_enlargeColumn (V : Matrix ι ι R) (ξ : ι → R) :
    cassonConwayCoeff (enlargeColumn V ξ) = cassonConwayCoeff V := by simp [cassonConwayCoeff_def]

/-- Elementary row enlargement preserves `cassonConwayCoeff` in every finite matrix size. -/
@[simp]
theorem cassonConwayCoeff_enlargeRow (V : Matrix ι ι R) (η : ι → R) :
    cassonConwayCoeff (enlargeRow V η) = cassonConwayCoeff V := by simp [cassonConwayCoeff_def]

/-- **Block-sum formula for the Casson–Conway invariant**: for even-size matrices `V` and `W`,
`c₂(V ⊕ W) = det(V - Vᵀ) * c₂(W) + c₂(V) * det(W - Wᵀ)`. -/
theorem cassonConwayCoeff_fromBlocks_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    (V : Matrix ι ι R) (W : Matrix κ κ R)
    (hV : Even (Fintype.card ι)) (hW : Even (Fintype.card κ)) :
    cassonConwayCoeff (fromBlocks V 0 0 W) =
      (V - Vᵀ).det * cassonConwayCoeff W + cassonConwayCoeff V * (W - Wᵀ).det := by
  rw [cassonConwayCoeff_eq_coeff_one_reducedConwayPolynomial,
    V.reducedConwayPolynomial_fromBlocks_zero W hV hW, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    coeff_zero_reducedConwayPolynomial, coeff_zero_reducedConwayPolynomial,
    ← cassonConwayCoeff_eq_coeff_one_reducedConwayPolynomial,
    ← cassonConwayCoeff_eq_coeff_one_reducedConwayPolynomial]

/-- **Connected-sum additivity of `cassonConwayCoeff`** for even-size knot Seifert matrices. -/
theorem cassonConwayCoeff_fromBlocks_zero_of_det_eq_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    (V : Matrix ι ι R) (W : Matrix κ κ R)
    (hV : Even (Fintype.card ι)) (hW : Even (Fintype.card κ))
    (hdetV : (V - Vᵀ).det = 1) (hdetW : (W - Wᵀ).det = 1) :
    cassonConwayCoeff (fromBlocks V 0 0 W) = cassonConwayCoeff V + cassonConwayCoeff W := by
  rw [cassonConwayCoeff_fromBlocks_zero V W hV hW, hdetV, hdetW, one_mul, mul_one, add_comm]

end CassonConway

/-- **S-equivalence invariance of `cassonConwayCoeff`** across integral square matrices. -/
theorem IntegralSquareMatrix.SEquivalent.cassonConwayCoeff_eq
    {V W : IntegralSquareMatrix} (h : V.SEquivalent W) :
    cassonConwayCoeff V.2 = cassonConwayCoeff W.2 := by
  rw [cassonConwayCoeff_def, h.conwayPolynomial_eq, ← cassonConwayCoeff_def]

/-- The right-handed trefoil Seifert matrix has Casson–Conway invariant `1`. -/
@[simp]
theorem cassonConwayCoeff_trefoilSeifertMatrix : cassonConwayCoeff trefoilSeifertMatrix = 1 := by
  rw [cassonConwayCoeff_def, conwayPolynomial_trefoilSeifertMatrix]; simp [Polynomial.coeff_one]

/-- The figure-eight knot Seifert matrix has Casson–Conway invariant `-1`. -/
@[simp]
theorem cassonConwayCoeff_figureEightSeifertMatrix :
    cassonConwayCoeff figureEightSeifertMatrix = -1 := by
  rw [cassonConwayCoeff_def, conwayPolynomial_figureEightSeifertMatrix]; simp [Polynomial.coeff_one]

/-- The canonical Conway polynomial of the stevedore knot Seifert matrix `6₁` is `1 - 2 X²`. -/
@[simp]
theorem conwayPolynomial_stevedoreSeifertMatrix :
    stevedoreSeifertMatrix.conwayPolynomial = 1 - 2 * Polynomial.X ^ 2 := by
  have hred : stevedoreSeifertMatrix.reducedConwayPolynomial = 1 - 2 * Polynomial.X := by
    apply Eq.symm; rw [stevedoreSeifertMatrix.reducedConwayPolynomial_eq_iff_eval₂ (by decide),
      alexander_stevedoreSeifertMatrix]
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_mul,
      Polynomial.eval₂_ofNat, Polynomial.eval₂_X]; ring
  rw [← stevedoreSeifertMatrix.comp_X_sq_reducedConwayPolynomial (by decide), hred]; simp

/-- The stevedore knot Seifert matrix `6₁` has Casson–Conway invariant `-2`. -/
@[simp]
theorem cassonConwayCoeff_stevedoreSeifertMatrix :
    cassonConwayCoeff stevedoreSeifertMatrix = -2 := by
  rw [cassonConwayCoeff_def, conwayPolynomial_stevedoreSeifertMatrix]; simp [Polynomial.coeff_one]

/-! ### 3. Alexander derivative identities and modulo-`16` determinant congruence -/

section AlexanderDerivatives

variable {R : Type*} [CommRing R]

private lemma C_two_eq_ofNat : (C 2 : R[T;T⁻¹]) = 2 := by
  rw [one_add_one_eq_two.symm, map_add, map_one, one_add_one_eq_two]

private lemma eval₂_one_T_sub_two :
    LaurentPolynomial.eval₂ (RingHom.id R) (1 : Rˣ) (T 1 + T (-1) - 2 : R[T;T⁻¹]) = 0 := by
  rw [← C_two_eq_ofNat]; simp [LaurentPolynomial.eval₂_T]; ring

private lemma derivative_T_sub_two :
    LaurentPolynomial.derivative (T 1 + T (-1) - 2 : R[T;T⁻¹]) = 1 - T (-2) := by
  rw [← C_two_eq_ofNat, map_sub, map_add, derivative_T, derivative_T, derivative_C]
  simp only [Int.cast_one, Int.cast_neg, one_mul, neg_one_mul]; norm_num; abel

private lemma eval₂_one_derivative_T_sub_two :
    LaurentPolynomial.eval₂ (RingHom.id R) (1 : Rˣ)
      (LaurentPolynomial.derivative (T 1 + T (-1) - 2 : R[T;T⁻¹])) = 0 := by
  rw [derivative_T_sub_two]; simp [LaurentPolynomial.eval₂_T]

private lemma eval₂_one_derivative_derivative_T_sub_two :
    LaurentPolynomial.eval₂ (RingHom.id R) (1 : Rˣ) (LaurentPolynomial.derivative
      (LaurentPolynomial.derivative (T 1 + T (-1) - 2 : R[T;T⁻¹]))) = 2 := by
  rw [show LaurentPolynomial.derivative (LaurentPolynomial.derivative
      (T 1 + T (-1) - 2 : R[T;T⁻¹])) = 2 * T (-3) by
    rw [derivative_T_sub_two, map_sub, derivative_one, derivative_T]; norm_num,
    ← C_two_eq_ofNat, map_mul]; simp [LaurentPolynomial.eval₂_T]

private lemma eval₂_one_derivative_sq_mul (f : R[T;T⁻¹]) :
    LaurentPolynomial.eval₂ (RingHom.id R) (1 : Rˣ)
      (LaurentPolynomial.derivative ((T 1 + T (-1) - 2) ^ 2 * f)) = 0 := by
  set u : R[T;T⁻¹] := T 1 + T (-1) - 2
  rw [show LaurentPolynomial.derivative (u ^ 2 * f) =
      u * (2 * LaurentPolynomial.derivative u * f + u * LaurentPolynomial.derivative f) by
      rw [derivative_mul, sq, derivative_mul]; ring,
    map_mul, eval₂_one_T_sub_two, zero_mul]

private lemma eval₂_one_derivative_derivative_sq_mul (f : R[T;T⁻¹]) :
    LaurentPolynomial.eval₂ (RingHom.id R) (1 : Rˣ) (LaurentPolynomial.derivative
      (LaurentPolynomial.derivative ((T 1 + T (-1) - 2) ^ 2 * f))) = 0 := by
  set u : R[T;T⁻¹] := T 1 + T (-1) - 2
  have hu : LaurentPolynomial.eval₂ (RingHom.id R) (1 : Rˣ) u = 0 := eval₂_one_T_sub_two
  have hdu : LaurentPolynomial.eval₂ (RingHom.id R) (1 : Rˣ) (LaurentPolynomial.derivative u) =
      0 := eval₂_one_derivative_T_sub_two
  rw [show LaurentPolynomial.derivative (u ^ 2 * f) =
      u * (C 2 * LaurentPolynomial.derivative u * f + u * LaurentPolynomial.derivative f) by
      rw [C_two_eq_ofNat, derivative_mul, sq, derivative_mul]; ring,
    derivative_mul]; simp [map_add, map_mul, hu, hdu]

private lemma eval₂_one_derivative_eval₂_T_sub_two (q : R[X]) :
    LaurentPolynomial.eval₂ (RingHom.id R) (1 : Rˣ)
      (LaurentPolynomial.derivative (Polynomial.eval₂ C (T 1 + T (-1) - 2) q)) = 0 := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.eval₂_add, hp, hq]
  | monomial n r =>
    rw [Polynomial.eval₂_monomial]; rcases n with _ | _ | m
    · simp
    · rw [pow_one, derivative_mul, derivative_C, zero_mul, zero_add, map_mul, eval₂_C,
        eval₂_one_derivative_T_sub_two, mul_zero]
    · rw [show (C r * (T 1 + T (-1) - 2) ^ (m + 2) : R[T;T⁻¹]) =
          (T 1 + T (-1) - 2) ^ 2 * (C r * (T 1 + T (-1) - 2) ^ m) by ring,
        eval₂_one_derivative_sq_mul]

private lemma eval₂_one_derivative_derivative_eval₂_T_sub_two (q : R[X]) :
    LaurentPolynomial.eval₂ (RingHom.id R) (1 : Rˣ) (LaurentPolynomial.derivative
      (LaurentPolynomial.derivative (Polynomial.eval₂ C (T 1 + T (-1) - 2) q))) =
      2 * q.coeff 1 := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval₂_add, map_add, hp, hq, Polynomial.coeff_add]; ring
  | monomial n r =>
    rw [Polynomial.eval₂_monomial]; rcases n with _ | _ | m
    · simp
    · rw [pow_one, derivative_mul, derivative_C, zero_mul, zero_add, derivative_mul,
        derivative_C, zero_mul, zero_add, map_mul, eval₂_C, RingHom.id_apply,
        eval₂_one_derivative_derivative_T_sub_two, Polynomial.coeff_monomial_same]; ring
    · rw [show (C r * (T 1 + T (-1) - 2) ^ (m + 2) : R[T;T⁻¹]) =
          (T 1 + T (-1) - 2) ^ 2 * (C r * (T 1 + T (-1) - 2) ^ m) by ring,
        eval₂_one_derivative_derivative_sq_mul,
        Polynomial.coeff_monomial_of_ne _ (by omega), mul_zero]

private lemma eval_eq_coeff_zero_add_coeff_one_add_sq_mul (q : R[X]) (x : R) :
    q.eval x =
      q.coeff 0 + q.coeff 1 * x + x ^ 2 * (Polynomial.divX (Polynomial.divX q)).eval x := by
  have hq : q = Polynomial.C (q.coeff 0) + Polynomial.C (q.coeff 1) * Polynomial.X +
      Polynomial.X ^ 2 * Polynomial.divX (Polynomial.divX q) := by
    conv_lhs => rw [← Polynomial.X_mul_divX_add q, ← Polynomial.X_mul_divX_add (Polynomial.divX q)]
    rw [Polynomial.coeff_divX]; ring
  conv_lhs => rw [hq]
  simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Vanishing of the first Laurent derivative of `alexander V` at `T = 1`** (`|ι|` even). -/
theorem eval₂_one_derivative_alexander (V : Matrix ι ι R) (h : Even (Fintype.card ι)) :
    LaurentPolynomial.eval₂ (RingHom.id R) (1 : Rˣ)
      (LaurentPolynomial.derivative (alexander V)) = 0 := by
  rw [← V.eval₂_C_T_sub_two_reducedConwayPolynomial h]
  exact eval₂_one_derivative_eval₂_T_sub_two V.reducedConwayPolynomial

/-- **Division-free second Laurent derivative formula**: for any even-size matrix `V` over an
arbitrary commutative ring `R`, `ev₁(D(D(alexander V))) = 2 * cassonConwayCoeff V`. -/
theorem eval₂_one_derivative_derivative_alexander (V : Matrix ι ι R) (h : Even (Fintype.card ι)) :
    LaurentPolynomial.eval₂ (RingHom.id R) (1 : Rˣ)
      (LaurentPolynomial.derivative (LaurentPolynomial.derivative (alexander V))) =
      2 * cassonConwayCoeff V := by
  rw [← V.eval₂_C_T_sub_two_reducedConwayPolynomial h,
    eval₂_one_derivative_derivative_eval₂_T_sub_two,
    ← cassonConwayCoeff_eq_coeff_one_reducedConwayPolynomial]

/-- Evaluating `V.reducedConwayPolynomial` at `-4` equals `ev_{-1}(alexander V)` (`|ι|` even). -/
theorem eval_neg_four_reducedConwayPolynomial (V : Matrix ι ι R) (h : Even (Fintype.card ι)) :
    V.reducedConwayPolynomial.eval (-4) =
      LaurentPolynomial.eval₂ (RingHom.id R) (-1 : Rˣ) (alexander V) := by
  rw [← V.eval₂_C_T_sub_two_reducedConwayPolynomial h, Polynomial.hom_eval₂]
  have hcomp : (LaurentPolynomial.eval₂ (RingHom.id R) (-1 : Rˣ)).comp C = RingHom.id R := by
    ext r; simp
  have hneg : ((-1 : Rˣ) ^ (-1 : ℤ) : Rˣ).val = -1 := by
    rw [_root_.zpow_neg_one, show (-1 : Rˣ)⁻¹ = -1 by ext; simp, Units.val_neg, Units.val_one]
  rw [hcomp, ← C_two_eq_ofNat, map_sub, map_add, eval₂_T, eval₂_T, eval₂_C]
  simp only [_root_.zpow_one, Units.val_neg, Units.val_one, hneg, RingHom.id_apply,
    Polynomial.eval₂_id]; congr 1; ring

/-- **Division-free modulo-`16` determinant identity**: for any even-size matrix `V` over a
commutative ring `R`, `16` divides `Δ_V(-1) - ((V - Vᵀ).det - 4 * cassonConwayCoeff V)`. -/
theorem sixteen_dvd_eval₂_neg_one_alexander_sub (V : Matrix ι ι R) (h : Even (Fintype.card ι)) :
    (16 : R) ∣ (LaurentPolynomial.eval₂ (RingHom.id R) (-1 : Rˣ) (alexander V) -
      ((V - Vᵀ).det - 4 * cassonConwayCoeff V)) := by
  refine ⟨(Polynomial.divX (Polynomial.divX V.reducedConwayPolynomial)).eval (-4), ?_⟩
  rw [← eval_neg_four_reducedConwayPolynomial V h,
    eval_eq_coeff_zero_add_coeff_one_add_sq_mul V.reducedConwayPolynomial (-4),
    coeff_zero_reducedConwayPolynomial, ← cassonConwayCoeff_eq_coeff_one_reducedConwayPolynomial]
  ring

/-- **Modulo-`16` determinant congruence for integral knot Seifert matrices**: if
`V : Matrix ι ι ℤ` satisfies `(V - Vᵀ).det = 1`, then
`Δ_V(-1) ≡ 1 - 4 * cassonConwayCoeff V [ZMOD 16]`. -/
theorem eval₂_neg_one_alexander_modEq_sixteen (V : Matrix ι ι ℤ) (hV : (V - Vᵀ).det = 1) :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (alexander V) ≡
      1 - 4 * cassonConwayCoeff V [ZMOD 16] := by
  have heven : Even (Fintype.card ι) := by
    by_contra hnot; have hodd : Odd (Fintype.card ι) := Nat.not_even_iff_odd.mp hnot
    have hdet : (V - Vᵀ).det = -(V - Vᵀ).det := by
      conv_lhs => rw [← det_transpose, show (V - Vᵀ)ᵀ = -(V - Vᵀ) by ext i j; simp]
      rw [det_neg, hodd.neg_one_pow, neg_one_mul]
    omega
  rw [Int.modEq_iff_dvd]
  obtain ⟨k, hk⟩ := sixteen_dvd_eval₂_neg_one_alexander_sub V heven
  rw [hV] at hk; exact ⟨-k, by linarith⟩

end AlexanderDerivatives

/-! ### 4. Levine's explicit block-tridiagonal realization theorem -/

section LevineRealization

variable {R : Type*} [CommRing R]

private lemma det_fin_succ_succ_of_offDiag_last {S : Type*} [CommRing S] {n : ℕ}
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) S)
    (hrow : ∀ j : Fin (n + 2), j ≠ (Fin.last n).castSucc → A (Fin.last (n + 1)) j = 0)
    (hcol : ∀ i : Fin (n + 2), i ≠ (Fin.last n).castSucc → A i (Fin.last (n + 1)) = 0) :
    A.det = -A (Fin.last (n + 1)) (Fin.last n).castSucc *
        A (Fin.last n).castSucc (Fin.last (n + 1)) *
        (A.submatrix (Fin.castSucc ∘ Fin.castSucc) (Fin.castSucc ∘ Fin.castSucc)).det := by
  let σ : Equiv.Perm (Fin (n + 2)) := Equiv.swap (Fin.last (n + 1)) (Fin.last n).castSucc
  let B : Matrix (Fin (n + 2)) (Fin (n + 2)) S := A.submatrix id σ
  have hdet_perm : B.det = -A.det := by
    have htr : B = (Aᵀ.submatrix σ id)ᵀ := rfl
    rw [htr, det_transpose, det_permute, Equiv.Perm.sign_swap (Fin.castSucc_lt_last _).ne']
    simp [det_transpose]
  have h1 := det_eq_mul_det_submatrix_castSucc_of_row B fun j hj ↦
    hrow _ fun hσ ↦ hj (σ.injective (hσ.trans (Equiv.swap_apply_left _ _).symm))
  let Cmat : Matrix (Fin (n + 1)) (Fin (n + 1)) S := B.submatrix Fin.castSucc Fin.castSucc
  have hσ_last : σ (Fin.last n).castSucc = Fin.last (n + 1) := Equiv.swap_apply_right _ _
  have h2 := det_eq_mul_det_submatrix_castSucc_of_col Cmat fun i hi ↦ by
    simp only [Cmat, B, submatrix_apply, id_eq, hσ_last]
    exact hcol i.castSucc (Fin.castSucc_inj.not.mpr hi)
  have hCsub : Cmat.submatrix Fin.castSucc Fin.castSucc =
      A.submatrix (Fin.castSucc ∘ Fin.castSucc) (Fin.castSucc ∘ Fin.castSucc) := by
    ext i j; simp only [Cmat, B, submatrix_apply, id_eq, Function.comp_apply]; congr 1
    exact Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last _).ne
      (Fin.castSucc_inj.not.mpr (Fin.castSucc_lt_last j).ne)
  rw [show B (Fin.last (n + 1)) (Fin.last (n + 1)) =
      A (Fin.last (n + 1)) (Fin.last n).castSucc by simp [B, σ, Equiv.swap_apply_left]] at h1
  rw [show Cmat (Fin.last n) (Fin.last n) = A (Fin.last n).castSucc (Fin.last (n + 1)) by
      simp [Cmat, B, hσ_last], hCsub] at h2
  linear_combination hdet_perm - h1 - A (Fin.last (n + 1)) (Fin.last n).castSucc * h2

private lemma det_sum_fin_two_of_offDiag {S ι : Type*} [CommRing S] [Fintype ι] [DecidableEq ι]
    (A : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) S)
    (hrow : ∀ y : ι ⊕ Fin 2, y ≠ .inr 0 → A (.inr 1) y = 0)
    (hcol : ∀ x : ι ⊕ Fin 2, x ≠ .inr 0 → A x (.inr 1) = 0) :
    A.det = -A (.inr 1) (.inr 0) * A (.inr 0) (.inr 1) * (A.submatrix Sum.inl Sum.inl).det := by
  let e₀ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let e : Fin (Fintype.card ι + 2) ≃ ι ⊕ Fin 2 :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr e₀ (Equiv.refl (Fin 2)))
  have he_last1 : e (Fin.last (Fintype.card ι + 1)) = .inr 1 := by
    rw [show Fin.last (Fintype.card ι + 1) = Fin.natAdd (Fintype.card ι) (1 : Fin 2) by ext; simp]
    simp [e]
  have he_last0 : e (Fin.last (Fintype.card ι)).castSucc = .inr 0 := by
    rw [show (Fin.last (Fintype.card ι)).castSucc =
      Fin.natAdd (Fintype.card ι) (0 : Fin 2) by ext; simp]; simp [e]
  have he_cast : ∀ i : Fin (Fintype.card ι), e i.castSucc.castSucc = .inl (e₀ i) := fun i ↦ by
    rw [show i.castSucc.castSucc = Fin.castAdd 2 i by ext; simp]; simp [e]
  rw [← det_submatrix_equiv_self e A, det_fin_succ_succ_of_offDiag_last (A.submatrix e e)
    (fun j hj ↦ by
      simp only [submatrix_apply, he_last1]
      exact hrow (e j) fun hej ↦ hj (e.injective (hej.trans he_last0.symm)))
    (fun i hi ↦ by
      simp only [submatrix_apply, he_last1]
      exact hcol (e i) fun hei ↦ hi (e.injective (hei.trans he_last0.symm)))]
  simp only [submatrix_apply, he_last1, he_last0]; congr 1
  rw [show (A.submatrix e e).submatrix (Fin.castSucc ∘ Fin.castSucc) (Fin.castSucc ∘ Fin.castSucc) =
      (A.submatrix Sum.inl Sum.inl).submatrix e₀ e₀ by ext i j; simp [he_cast],
    det_submatrix_equiv_self]

/-- **Levine's `2g × 2g` block-tridiagonal Seifert matrix** `W_g(d_0, …, d_{g - 1})` on
`Fin g ⊕ Fin g`, with blocks `E_{0, 0}`, `1 + N_g`, `N_gᵀ`, and `diagonal d`. -/
def levineSeifertMatrix (g : ℕ) (d : Fin g → R) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R :=
  fromBlocks (Matrix.of fun i j : Fin g ↦ if i.val = 0 ∧ j.val = 0 then (1 : R) else 0)
    (1 + Matrix.of fun i j : Fin g ↦ if i.val = j.val + 1 then (1 : R) else 0)
    (Matrix.of fun i j : Fin g ↦ if j.val = i.val + 1 then (1 : R) else 0) (diagonal d)

/-- Defining block formula for `levineSeifertMatrix`. -/
theorem levineSeifertMatrix_def (g : ℕ) (d : Fin g → R) :
    levineSeifertMatrix g d =
      fromBlocks (Matrix.of fun i j : Fin g ↦ if i.val = 0 ∧ j.val = 0 then (1 : R) else 0)
        (1 + Matrix.of fun i j : Fin g ↦ if i.val = j.val + 1 then (1 : R) else 0)
        (Matrix.of fun i j : Fin g ↦ if j.val = i.val + 1 then (1 : R) else 0) (diagonal d) := rfl

/-- Top-left `(inl i, inl j)` block entry of `levineSeifertMatrix`. -/
@[simp, grind =]
theorem levineSeifertMatrix_apply_inl_inl {g : ℕ} (d : Fin g → R) (i j : Fin g) :
    levineSeifertMatrix g d (.inl i) (.inl j) = if i.val = 0 ∧ j.val = 0 then 1 else 0 := rfl

/-- Top-right `(inl i, inr j)` block entry of `levineSeifertMatrix`. -/
@[simp, grind =]
theorem levineSeifertMatrix_apply_inl_inr {g : ℕ} (d : Fin g → R) (i j : Fin g) :
    levineSeifertMatrix g d (.inl i) (.inr j) =
      (if i = j then 1 else 0) + (if i.val = j.val + 1 then 1 else 0) := rfl

/-- Bottom-left `(inr i, inl j)` block entry of `levineSeifertMatrix`. -/
@[simp, grind =]
theorem levineSeifertMatrix_apply_inr_inl {g : ℕ} (d : Fin g → R) (i j : Fin g) :
    levineSeifertMatrix g d (.inr i) (.inl j) = if j.val = i.val + 1 then 1 else 0 := rfl

/-- Bottom-right `(inr i, inr j)` block entry of `levineSeifertMatrix`. -/
@[simp, grind =]
theorem levineSeifertMatrix_apply_inr_inr {g : ℕ} (d : Fin g → R) (i j : Fin g) :
    levineSeifertMatrix g d (.inr i) (.inr j) = diagonal d i j := rfl

/-- The intersection matrix of `levineSeifertMatrix g d` is `fromBlocks 0 1 (-1) 0`. -/
theorem levineSeifertMatrix_sub_transpose (g : ℕ) (d : Fin g → R) :
    levineSeifertMatrix g d - (levineSeifertMatrix g d)ᵀ =
      fromBlocks (0 : Matrix (Fin g) (Fin g) R) 1 (-1) 0 := by
  ext (i | i) (j | j)
  · dsimp only [sub_apply, transpose_apply, levineSeifertMatrix_apply_inl_inl,
      fromBlocks_apply₁₁, zero_apply]
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp [hi, hj]
  · simp [Matrix.one_apply]
  · simp [Matrix.one_apply, eq_comm]
  · change diagonal d i j - diagonal d j i = 0
    rw [diagonal_apply, diagonal_apply]; by_cases hij : i = j <;> simp [hij, eq_comm]

/-- Every `levineSeifertMatrix g d` has intersection determinant `1`. -/
@[simp]
theorem det_levineSeifertMatrix_sub_transpose (g : ℕ) (d : Fin g → R) :
    (levineSeifertMatrix g d - (levineSeifertMatrix g d)ᵀ).det = 1 := by
  rw [levineSeifertMatrix_sub_transpose, det_fromBlocks_zero₁₁_same, det_one, det_neg, det_one,
    mul_one, ← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- The `(2m + 1) × (2m + 1)` odd principal minor `M_{2m + 1}(d_0, …, d_{m - 1})` on
`Fin (m + 1) ⊕ Fin m` obtained by deleting row and column `inr (last m)` of
`levineSeifertMatrix (m + 1)`. -/
def levineOddMinor (m : ℕ) (d : Fin m → R) :
    Matrix (Fin (m + 1) ⊕ Fin m) (Fin (m + 1) ⊕ Fin m) R :=
  fromBlocks (Matrix.of fun i j : Fin (m + 1) ↦ if i.val = 0 ∧ j.val = 0 then (1 : R) else 0)
    (Matrix.of fun i : Fin (m + 1) ↦ fun j : Fin m ↦
      (if i.val = j.val then (1 : R) else 0) + (if i.val = j.val + 1 then 1 else 0))
    (Matrix.of fun i : Fin m ↦ fun j : Fin (m + 1) ↦ if j.val = i.val + 1 then (1 : R) else 0)
    (diagonal d)

/-- Defining block formula for `levineOddMinor`. -/
theorem levineOddMinor_def (m : ℕ) (d : Fin m → R) :
    levineOddMinor m d =
      fromBlocks (Matrix.of fun i j : Fin (m + 1) ↦ if i.val = 0 ∧ j.val = 0 then (1 : R) else 0)
        (Matrix.of fun i : Fin (m + 1) ↦ fun j : Fin m ↦
          (if i.val = j.val then (1 : R) else 0) + (if i.val = j.val + 1 then 1 else 0))
        (Matrix.of fun i : Fin m ↦ fun j : Fin (m + 1) ↦ if j.val = i.val + 1 then (1 : R) else 0)
        (diagonal d) := rfl

private def levineOddEquiv (m : ℕ) : (Fin (m + 1) ⊕ Fin m) ⊕ Fin 2 ≃ Fin (m + 2) ⊕ Fin (m + 1) where
  toFun | .inl (.inl i) => .inl i.castSucc | .inl (.inr j) => .inr j.castSucc
        | .inr 0 => .inr (Fin.last m) | .inr 1 => .inl (Fin.last (m + 1))
  invFun | .inl i => if h : i = Fin.last (m + 1) then .inr 1 else .inl (.inl (i.castPred h))
         | .inr j => if h : j = Fin.last m then .inr 0 else .inl (.inr (j.castPred h))
  left_inv := by rintro ((i | j) | k) <;> [simp [Fin.castSucc_ne_last];
    simp [Fin.castSucc_ne_last]; (fin_cases k <;> simp)]
  right_inv := by
    rintro (i | j) <;> [by_cases hi : i = Fin.last (m + 1) <;> simp [hi];
      by_cases hj : j = Fin.last m <;> simp [hj]]

private lemma levineOddMinor_offDiag_zero (m : ℕ) (d : Fin (m + 1) → R)
    {z : (Fin (m + 1) ⊕ Fin m) ⊕ Fin 2} (hz : z ≠ .inr 0) :
    levineOddMinor (m + 1) d (levineOddEquiv m (.inr 1)) (levineOddEquiv m z) = 0 ∧
      levineOddMinor (m + 1) d (levineOddEquiv m z) (levineOddEquiv m (.inr 1)) = 0 := by
  rcases z with ((i | j) | k)
  · simp [levineOddEquiv, levineOddMinor]
  · simp [levineOddEquiv, levineOddMinor, show m + 1 ≠ j.val by omega, show m ≠ j.val by omega]
  · fin_cases k <;> [exact absurd rfl hz; simp [levineOddEquiv, levineOddMinor]]

/-- The `(2m + 1) × (2m + 1)` odd minor `levineOddMinor m d` has canonical Conway polynomial
`(-1)^{m + 1} X^{2m + 1}`, independent of `d`. -/
@[simp]
theorem conwayPolynomial_levineOddMinor :
    ∀ (m : ℕ) (d : Fin m → R),
      (levineOddMinor m d).conwayPolynomial = (-1 : R[X]) ^ (m + 1) * Polynomial.X ^ (2 * m + 1)
  | 0, d => by
    apply Eq.symm; rw [conwayPolynomial_eq_iff]
    let e : Fin 1 ≃ Fin 1 ⊕ Fin 0 :=
      { toFun := Sum.inl, invFun := fun x ↦ x.elim id Fin.elim0, left_inv := fun _ ↦ rfl
        right_inv := fun x ↦ by cases x with | inl _ => rfl | inr j => exact Fin.elim0 j }
    rw [← seifertConwayDeterminant_submatrix_equiv_self _ e, seifertConwayDeterminant_def,
      seifertConwayMatrix_submatrix, det_unique]
    change Polynomial.eval₂ C (T (-1) - T 1) ((-1 : R[X]) ^ (0 + 1) * Polynomial.X ^ (2 * 0 + 1)) =
      (levineOddMinor 0 d).seifertConwayMatrix (Sum.inl 0) (Sum.inl 0)
    simp [levineOddMinor, seifertConwayMatrix_apply]
  | m + 1, d => by
    have hdet : (levineOddMinor (m + 1) d).seifertConwayDeterminant =
        -(T (-1) - T 1) ^ 2 *
          (levineOddMinor m (d ∘ Fin.castSucc)).seifertConwayDeterminant := by
      rw [← seifertConwayDeterminant_submatrix_equiv_self _ (levineOddEquiv m),
        seifertConwayDeterminant_def, det_sum_fin_two_of_offDiag]
      · rw [← seifertConwayMatrix_submatrix,
          show ((levineOddMinor (m + 1) d).submatrix (levineOddEquiv m)
            (levineOddEquiv m)).submatrix Sum.inl Sum.inl =
            levineOddMinor m (d ∘ Fin.castSucc) by
              ext (i | i) (j | j) <;> simp [levineOddEquiv, levineOddMinor, diagonal_apply],
          show ((levineOddMinor (m + 1) d).submatrix (levineOddEquiv m)
            (levineOddEquiv m)).seifertConwayMatrix (.inr 1) (.inr 0) = T 1 - T (-1) by
              simp [levineOddEquiv, levineOddMinor, seifertConwayMatrix_apply],
          show ((levineOddMinor (m + 1) d).submatrix (levineOddEquiv m)
            (levineOddEquiv m)).seifertConwayMatrix (.inr 0) (.inr 1) = T 1 - T (-1) by
              simp [levineOddEquiv, levineOddMinor, seifertConwayMatrix_apply],
          ← seifertConwayDeterminant_def]; ring
      · intro y hy; obtain ⟨h1, h2⟩ := levineOddMinor_offDiag_zero m d hy
        simp [seifertConwayMatrix_apply, h1, h2]
      · intro x hx; obtain ⟨h1, h2⟩ := levineOddMinor_offDiag_zero m d hx
        simp [seifertConwayMatrix_apply, h1, h2]
    apply Eq.symm; rw [conwayPolynomial_eq_iff, hdet, ← eval₂_C_conwayPolynomial,
      conwayPolynomial_levineOddMinor m (d ∘ Fin.castSucc)]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_neg,
      Polynomial.eval₂_one, Polynomial.eval₂_X]; ring

private def levineLastEquiv (m : ℕ) : (Fin m ⊕ Fin m) ⊕ Fin 2 ≃ Fin (m + 1) ⊕ Fin (m + 1) where
  toFun | .inl (.inl i) => .inl i.castSucc | .inl (.inr j) => .inr j.castSucc
        | .inr 0 => .inl (Fin.last m) | .inr 1 => .inr (Fin.last m)
  invFun | .inl i => if h : i = Fin.last m then .inr 0 else .inl (.inl (i.castPred h))
         | .inr j => if h : j = Fin.last m then .inr 1 else .inl (.inr (j.castPred h))
  left_inv := by rintro ((i | j) | k) <;> [simp [Fin.castSucc_ne_last];
    simp [Fin.castSucc_ne_last]; (fin_cases k <;> simp)]
  right_inv := by
    rintro (i | j) <;> [by_cases hi : i = Fin.last m <;> simp [hi];
      by_cases hj : j = Fin.last m <;> simp [hj]]

private lemma levineSeifertMatrix_last_offDiag_zero (m : ℕ) (d : Fin (m + 1) → R)
    (hd : d (Fin.last m) = 0) {z : (Fin m ⊕ Fin m) ⊕ Fin 2} (hz : z ≠ .inr 0) :
    levineSeifertMatrix (m + 1) d (levineLastEquiv m (.inr 1)) (levineLastEquiv m z) = 0 ∧
      levineSeifertMatrix (m + 1) d (levineLastEquiv m z) (levineLastEquiv m (.inr 1)) = 0 := by
  rcases z with ((i | j) | k)
  · simp [levineLastEquiv, Fin.castSucc_ne_last i, show i.val ≠ m + 1 by omega]
  · simp [levineLastEquiv, Fin.castSucc_ne_last, (Fin.castSucc_ne_last j).symm]
  · fin_cases k <;> [exact absurd rfl hz; simp [levineLastEquiv, hd]]

/-- When the final diagonal parameter `d (last m)` vanishes, `levineSeifertMatrix (m + 1) d` has the
same Conway polynomial as its `(2m) × (2m)` truncation `levineSeifertMatrix m (d ∘ castSucc)`. -/
theorem conwayPolynomial_levineSeifertMatrix_last_zero (m : ℕ) (d : Fin (m + 1) → R)
    (hd : d (Fin.last m) = 0) :
    (levineSeifertMatrix (m + 1) d).conwayPolynomial =
      (levineSeifertMatrix m (d ∘ Fin.castSucc)).conwayPolynomial := by
  have hdet : (levineSeifertMatrix (m + 1) d).seifertConwayDeterminant =
      (levineSeifertMatrix m (d ∘ Fin.castSucc)).seifertConwayDeterminant := by
    rw [← seifertConwayDeterminant_submatrix_equiv_self _ (levineLastEquiv m),
      seifertConwayDeterminant_def, det_sum_fin_two_of_offDiag]
    · rw [← seifertConwayMatrix_submatrix,
        show ((levineSeifertMatrix (m + 1) d).submatrix (levineLastEquiv m)
          (levineLastEquiv m)).submatrix Sum.inl Sum.inl =
          levineSeifertMatrix m (d ∘ Fin.castSucc) by
            ext (i | i) (j | j) <;> simp [levineLastEquiv, diagonal_apply],
        show ((levineSeifertMatrix (m + 1) d).submatrix (levineLastEquiv m)
          (levineLastEquiv m)).seifertConwayMatrix (.inr 1) (.inr 0) = -T (-1) by
            simp [levineLastEquiv, seifertConwayMatrix_apply],
        show ((levineSeifertMatrix (m + 1) d).submatrix (levineLastEquiv m)
          (levineLastEquiv m)).seifertConwayMatrix (.inr 0) (.inr 1) = T 1 by
            simp [levineLastEquiv, seifertConwayMatrix_apply],
        show -(-T (-1) : R[T;T⁻¹]) * T 1 = 1 by rw [neg_neg, ← T_add]; norm_num,
        one_mul, ← seifertConwayDeterminant_def]
    · intro y hy; obtain ⟨h1, h2⟩ := levineSeifertMatrix_last_offDiag_zero m d hd hy
      simp [seifertConwayMatrix_apply, h1, h2]
    · intro x hx; obtain ⟨h1, h2⟩ := levineSeifertMatrix_last_offDiag_zero m d hd hx
      simp [seifertConwayMatrix_apply, h1, h2]
  apply Eq.symm; rw [conwayPolynomial_eq_iff, hdet, eval₂_C_conwayPolynomial]

/-- **Conway polynomial of `levineSeifertMatrix`**: for every `g : ℕ` and `d : Fin g → R`,
`∇_{W_g(d)}(X) = 1 + ∑_{k = 0}^{g - 1} (-1)^k d_k X^{2(k + 1)}`. -/
theorem conwayPolynomial_levineSeifertMatrix :
    ∀ (g : ℕ) (d : Fin g → R),
      (levineSeifertMatrix g d).conwayPolynomial =
        1 + ∑ k : Fin g, Polynomial.C ((-1 : R) ^ k.val * d k) * Polynomial.X ^ (2 * (k.val + 1))
  | 0, d => by simp
  | m + 1, d => by
    let d₀ : Fin (m + 1) → R := Function.update d (Fin.last m) 0
    have hd_split : levineSeifertMatrix (m + 1) d = levineSeifertMatrix (m + 1) d₀ +
        diagonal (Pi.single (Sum.inr (Fin.last m)) (d (Fin.last m))) := by
      ext (i | i) (j | j) <;> [simp [diagonal_apply]; simp; simp; skip]
      by_cases hij : i = j
      · subst hij; by_cases hi : i = Fin.last m <;> simp [d₀, hi]
      · simp [diagonal_apply_ne _ hij, diagonal_apply_ne _
          (show (Sum.inr i : Fin (m + 1) ⊕ Fin (m + 1)) ≠ Sum.inr j by simp [hij])]
    let eₘ : Fin (m + 1) ⊕ Fin m ≃
        {y : Fin (m + 1) ⊕ Fin (m + 1) // y ≠ Sum.inr (Fin.last m)} :=
      { toFun := fun | .inl i => ⟨.inl i, by simp⟩
                     | .inr j => ⟨.inr j.castSucc, by simp [Fin.castSucc_ne_last]⟩
        invFun := fun | ⟨.inl i, _⟩ => .inl i
                      | ⟨.inr j, hj⟩ => .inr (j.castPred fun h ↦ hj (congrArg Sum.inr h))
        left_inv := by rintro (i | j) <;> simp
        right_inv := by rintro ⟨i | j, _⟩ <;> simp }
    have hminor_conway :
        ((levineSeifertMatrix (m + 1) d₀).submatrix
          ((↑) : {y : Fin (m + 1) ⊕ Fin (m + 1) // y ≠ Sum.inr (Fin.last m)} → _)
          (↑)).conwayPolynomial = (-1 : R[X]) ^ (m + 1) * Polynomial.X ^ (2 * m + 1) := by
      rw [← conwayPolynomial_submatrix_equiv_self _ eₘ,
        show ((levineSeifertMatrix (m + 1) d₀).submatrix
          ((↑) : {y : Fin (m + 1) ⊕ Fin (m + 1) // y ≠ Sum.inr (Fin.last m)} → _) (↑)).submatrix
          eₘ eₘ = levineOddMinor m (d ∘ Fin.castSucc) by
          ext (i | i) (j | j)
          · simp [eₘ, levineOddMinor]
          · simp [eₘ, levineOddMinor, show (i = j.castSucc) ↔ (i.val = j.val) by simp [Fin.ext_iff]]
          · simp [eₘ, levineOddMinor]
          · simp [eₘ, levineOddMinor, diagonal_apply, d₀, Fin.castSucc_ne_last],
        conwayPolynomial_levineOddMinor]
    have hskein := conwayPolynomial_add_diagonal_single (levineSeifertMatrix (m + 1) d₀)
      (Sum.inr (Fin.last m)) (d (Fin.last m))
    have hd₀_conway : (levineSeifertMatrix (m + 1) d₀).conwayPolynomial =
        (levineSeifertMatrix m (d ∘ Fin.castSucc)).conwayPolynomial := by
      rw [conwayPolynomial_levineSeifertMatrix_last_zero m d₀ (by simp [d₀]),
        show d₀ ∘ Fin.castSucc = d ∘ Fin.castSucc by ext i; simp [d₀, Fin.castSucc_ne_last]]
    rw [← hd_split, hminor_conway, hd₀_conway,
      conwayPolynomial_levineSeifertMatrix m (d ∘ Fin.castSucc)] at hskein
    simp only [Function.comp_apply] at hskein
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    have hsign : -Polynomial.C (d (Fin.last m)) * Polynomial.X *
        ((-1 : R[X]) ^ (m + 1) * Polynomial.X ^ (2 * m + 1)) =
        Polynomial.C ((-1 : R) ^ m * d (Fin.last m)) * Polynomial.X ^ (2 * (m + 1)) := by
      simp only [map_mul, map_pow, map_neg, map_one]; ring
    linear_combination hskein + hsign

private lemma sum_levine_eq_comp_X_sq (q : R[X]) (hq : q.coeff 0 = 1) :
    (1 : R[X]) + ∑ k : Fin q.natDegree,
        Polynomial.C (q.coeff (k.val + 1)) * Polynomial.X ^ (2 * (k.val + 1)) =
      q.comp (Polynomial.X ^ 2) := by
  rw [← Polynomial.expand_eq_comp_X_pow]; ext n
  rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.finsetSum_coeff,
    Polynomial.coeff_expand (by norm_num : 0 < 2)]
  by_cases hn0 : n = 0
  · subst hn0; simp [hq]
  · simp only [hn0, ↓reduceIte, zero_add]
    by_cases heven : 2 ∣ n
    · obtain ⟨m, rfl⟩ := heven; obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
      simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
      by_cases hk : k < q.natDegree
      · rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        · intro j _ hj; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            show 2 * (k + 1) ≠ 2 * (j.val + 1) from fun h ↦ hj (Fin.ext (by dsimp; omega))]
        · simp
      · rw [Finset.sum_eq_zero]
        · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
        · intro j _; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            show 2 * (k + 1) ≠ 2 * (j.val + 1) by omega]
    · simp only [heven, ↓reduceIte]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        show n ≠ 2 * (j.val + 1) from fun h ↦ heven ⟨j.val + 1, h⟩]

/-- **Levine's canonical `2 * deg(q) × 2 * deg(q)` realization matrix** on `Fin (2 * q.natDegree)`
associated to a polynomial `q : R[X]`, obtained by setting `d_k = (-1)^k * q.coeff (k + 1)` in
`levineSeifertMatrix q.natDegree` and reindexing along `finSumFinEquiv`. -/
noncomputable def levineRealizationMatrix (q : R[X]) :
    Matrix (Fin (2 * q.natDegree)) (Fin (2 * q.natDegree)) R :=
  (levineSeifertMatrix q.natDegree (fun k ↦ (-1 : R) ^ k.val * q.coeff (k.val + 1))).submatrix
    (finSumFinEquiv.trans (finCongr (two_mul q.natDegree).symm)).symm
    (finSumFinEquiv.trans (finCongr (two_mul q.natDegree).symm)).symm

/-- Defining formula for `levineRealizationMatrix`. -/
theorem levineRealizationMatrix_def (q : R[X]) :
    levineRealizationMatrix q =
      (levineSeifertMatrix q.natDegree (fun k ↦ (-1 : R) ^ k.val * q.coeff (k.val + 1))).submatrix
        (finSumFinEquiv.trans (finCongr (two_mul q.natDegree).symm)).symm
        (finSumFinEquiv.trans (finCongr (two_mul q.natDegree).symm)).symm := rfl

/-- Every `levineRealizationMatrix q` satisfies `det(V - Vᵀ) = 1`. -/
@[simp]
theorem det_levineRealizationMatrix_sub_transpose (q : R[X]) :
    (levineRealizationMatrix q - (levineRealizationMatrix q)ᵀ).det = 1 := by
  let e := (finSumFinEquiv.trans (finCongr (two_mul q.natDegree).symm)).symm
  have hsub : levineRealizationMatrix q - (levineRealizationMatrix q)ᵀ =
      (levineSeifertMatrix q.natDegree (fun k ↦ (-1 : R) ^ k.val * q.coeff (k.val + 1)) -
        (levineSeifertMatrix q.natDegree
          (fun k ↦ (-1 : R) ^ k.val * q.coeff (k.val + 1)))ᵀ).submatrix e e := rfl
  rw [hsub, det_submatrix_equiv_self, det_levineSeifertMatrix_sub_transpose]

/-- If `q.coeff 0 = 1`, the Conway polynomial of `levineRealizationMatrix q` equals `q(X²)`. -/
theorem conwayPolynomial_levineRealizationMatrix (q : R[X]) (hq : q.coeff 0 = 1) :
    (levineRealizationMatrix q).conwayPolynomial = q.comp (Polynomial.X ^ 2) := by
  rw [levineRealizationMatrix_def, conwayPolynomial_submatrix_equiv_self,
    conwayPolynomial_levineSeifertMatrix]
  have hterm : ∀ k : Fin q.natDegree,
      (-1 : R) ^ k.val * ((-1 : R) ^ k.val * q.coeff (k.val + 1)) = q.coeff (k.val + 1) := by
    intro k; rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  simp_rw [hterm]; exact sum_levine_eq_comp_X_sq q hq

/-- If `q.coeff 0 = 1`, the reduced Conway polynomial of `levineRealizationMatrix q` equals `q`. -/
theorem reducedConwayPolynomial_levineRealizationMatrix (q : R[X]) (hq : q.coeff 0 = 1) :
    (levineRealizationMatrix q).reducedConwayPolynomial = q := by
  have heven : Even (Fintype.card (Fin (2 * q.natDegree))) := ⟨q.natDegree, by simp [two_mul]⟩
  exact (((levineRealizationMatrix q).reducedConwayPolynomial_eq_iff heven q).mpr
    (conwayPolynomial_levineRealizationMatrix q hq).symm).symm

/-- If `q.coeff 0 = 1`, `alexander (levineRealizationMatrix q)` equals `q(T + T⁻¹ - 2)`. -/
theorem alexander_levineRealizationMatrix (q : R[X]) (hq : q.coeff 0 = 1) :
    alexander (levineRealizationMatrix q) = Polynomial.eval₂ C (T 1 + T (-1) - 2) q := by
  have heven : Even (Fintype.card (Fin (2 * q.natDegree))) := ⟨q.natDegree, by simp [two_mul]⟩
  rw [← (levineRealizationMatrix q).eval₂_C_T_sub_two_reducedConwayPolynomial heven,
    reducedConwayPolynomial_levineRealizationMatrix q hq]

/-- **Levine's realization theorem for knot Conway polynomials**: over any commutative ring `R`, a
polynomial `p : R[X]` is the Conway polynomial of an even-size knot Seifert matrix if and only if
`p.coeff 0 = 1` and all odd-degree coefficients of `p` vanish. -/
theorem exists_conwayPolynomial_eq_iff (p : R[X]) :
    (∃ (n : ℕ) (V : Matrix (Fin (2 * n)) (Fin (2 * n)) R),
      (V - Vᵀ).det = 1 ∧ V.conwayPolynomial = p) ↔
      p.coeff 0 = 1 ∧ ∀ m : ℕ, Odd m → p.coeff m = 0 := by
  constructor
  · rintro ⟨n, V, hdet, rfl⟩
    have heven : Even (Fintype.card (Fin (2 * n))) := ⟨n, by simp [two_mul]⟩
    exact ⟨by rw [coeff_zero_conwayPolynomial, hdet],
      fun m hm ↦ V.coeff_conwayPolynomial_eq_zero_of_odd heven m hm⟩
  · rintro ⟨hp0, hpodd⟩
    let q : R[X] := p.contract 2
    have hq0 : q.coeff 0 = 1 := by
      rw [Polynomial.coeff_contract (by norm_num : (2 : ℕ) ≠ 0), zero_mul, hp0]
    have hq_comp : q.comp (Polynomial.X ^ 2) = p := by
      ext n
      rw [← Polynomial.expand_eq_comp_X_pow, Polynomial.coeff_expand (by norm_num : 0 < 2)]
      by_cases hn : 2 ∣ n
      · obtain ⟨m, rfl⟩ := hn
        simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left m (by norm_num : 0 < 2)]
        rw [Polynomial.coeff_contract (by norm_num : (2 : ℕ) ≠ 0), mul_comm]
      · simp only [hn, ↓reduceIte]
        exact (hpodd n (Nat.not_even_iff_odd.mp fun he ↦ hn (even_iff_two_dvd.mp he))).symm
    exact ⟨q.natDegree, levineRealizationMatrix q, det_levineRealizationMatrix_sub_transpose q,
      (conwayPolynomial_levineRealizationMatrix q hq0).trans hq_comp⟩

/-- **Levine's realization theorem for knot Alexander polynomials**: over any commutative ring `R`,
a Laurent polynomial `f : R[T;T⁻¹]` is the normalized Alexander polynomial of an even-size knot
Seifert matrix if and only if `invert f = f` and `ev₁(f) = 1`. -/
theorem exists_alexander_eq_iff (f : R[T;T⁻¹]) :
    (∃ (n : ℕ) (V : Matrix (Fin (2 * n)) (Fin (2 * n)) R),
      (V - Vᵀ).det = 1 ∧ alexander V = f) ↔
      invert f = f ∧ LaurentPolynomial.eval₂ (RingHom.id R) (1 : Rˣ) f = 1 := by
  constructor
  · rintro ⟨n, V, hdet, rfl⟩
    exact ⟨invert_alexander V (Fintype.card_fin (2 * n)), (eval₂_one_alexander V).trans hdet⟩
  · rintro ⟨hinv, hev1⟩
    obtain ⟨q, rfl⟩ := (invert_eq_self_iff_exists_eval₂_sub_two f).mp hinv
    have hq0 : q.coeff 0 = 1 := by
      rw [Polynomial.hom_eval₂,
        show (LaurentPolynomial.eval₂ (RingHom.id R) (1 : Rˣ)).comp C = RingHom.id R by ext r; simp,
        eval₂_one_T_sub_two, Polynomial.eval₂_id, ← Polynomial.coeff_zero_eq_eval_zero] at hev1
      exact hev1
    exact ⟨q.natDegree, levineRealizationMatrix q, det_levineRealizationMatrix_sub_transpose q,
      alexander_levineRealizationMatrix q hq0⟩

end LevineRealization

end TauCeti.KnotTheory

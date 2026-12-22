module

public import PaperLib.Analysis.TotalPositivity.Basic
public import PaperLib.LinearAlgebra.Determinant.Cauchy
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.GroupTheory.Perm.Inversion

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Jacobi's Complementary-Minor Identity, Inverse Total Positivity, and Classical Kernels

This module develops Jacobi's complementary-minor formula for the inverse of a nonsingular matrix,
its application to sign-conjugated inverses of totally positive and totally nonnegative matrices,
and the total positivity of Vandermonde and Cauchy kernels:

1. **Alternating-sign diagonal matrix** (`Matrix.altSignMatrix`):
   the involutive diagonal matrix $\mathrm{diag}(1, -1, 1, \dots, (-1)^{n-1})$ over any
   commutative ring `R`, together with its transpose, self-inverse, unit, determinant, and
   two-sided minor conjugation identities.
2. **Complementary order-embeddings and shuffle permutations** (`Matrix.complEmb`,
   `Matrix.complEquiv`, `Matrix.sign_complShuffle`):
   given a strictly increasing index map `f : Fin k → Fin n`, the complementary order-embedding
   `Fin (n - k) ↪o Fin n` enumerating `Finset.univ \ Finset.univ.image f`, its disjoint range
   partition of `Fin n`, the induced equivalence `Fin k ⊕ Fin (n - k) ≃ Fin n`, and the exact
   permutation sign of the associated shuffle.
3. **Jacobi's complementary-minor identity** (`Matrix.det_inv_submatrix`,
   `Matrix.det_inv_submatrix_mul_det`, `Matrix.det_altSign_mul_inv_mul_altSign_submatrix`):
   via a $2 \times 2$ block triangular factorization, any $k \times k$ minor of $A^{-1}$ equals
   $(-1)^{\sum_a \alpha(a) + \sum_b \beta(b)} \det A[\beta^c \mid \alpha^c] / \det A$, and
   conjugating $A^{-1}$ on both sides by `Matrix.altSignMatrix` eliminates the sign factor.
4. **Total positivity and total nonnegativity of sign-conjugated inverses**
   (`Matrix.IsTotallyPositive.altSign_inv`, `Matrix.IsTotallyNonneg.altSign_inv`):
   if $A$ is nonsingular and totally positive (resp. totally nonnegative), then
   `altSignMatrix n K * A⁻¹ * altSignMatrix n K` is totally positive (resp. totally nonnegative).
5. **Vandermonde and Cauchy total positivity** (`Matrix.isTotallyPositive_vandermonde`,
   `Matrix.isTotallyNonneg_vandermonde`, `Matrix.isTotallyPositive_cauchyMatrix`,
   `Matrix.isTotallyPositive_cauchyMatrix_self`):
   total positivity and total nonnegativity of real Vandermonde matrices at ordered positive
   (resp. nonnegative) nodes via exponential kernels, and total positivity of real Cauchy
   matrices at strictly increasing positive nodes via Cauchy's determinant formula.
6. **Non-vacuity and sharpness witnesses**:
   explicit `Fin 2` witnesses for Vandermonde, Cauchy, and sign-conjugated inverse total
   positivity, together with a sharpness witness showing that $A^{-1}$ without alternating-sign
   conjugation fails total nonnegativity on `Matrix.vandermonde ![1, 2]`.

## Main declarations

* `Matrix.altSignMatrix`, `Matrix.altSignMatrix_def`, `Matrix.altSignMatrix_apply`,
  `Matrix.transpose_altSignMatrix`, `Matrix.altSignMatrix_mul_self`, `Matrix.isUnit_altSignMatrix`,
  `Matrix.inv_altSignMatrix`, `Matrix.det_altSignMatrix`,
  `Matrix.det_submatrix_altSign_mul_mul_altSign`
* `Matrix.card_compl_image_eq`, `Matrix.complEmb`, `Matrix.complEmb_def`,
  `Matrix.mem_range_complEmb_iff`, `Matrix.complEmb_ne`, `Matrix.disjoint_range_complEmb`,
  `Matrix.range_union_range_complEmb`, `Matrix.bijective_sumElim_complEmb`, `Matrix.complEquiv`,
  `Matrix.complEquiv_apply_inl`, `Matrix.complEquiv_apply_inr`, `Matrix.sign_complShuffle`
* `Matrix.det_inv_submatrix_mul_det`, `Matrix.det_inv_submatrix`,
  `Matrix.det_altSign_mul_inv_mul_altSign_submatrix`
* `Matrix.IsTotallyPositive.altSign_inv`, `Matrix.IsTotallyNonneg.altSign_inv`
* `Matrix.isTotallyPositive_vandermonde`, `Matrix.isTotallyNonneg_vandermonde`,
  `Matrix.isTotallyPositive_cauchyMatrix`, `Matrix.isTotallyPositive_cauchyMatrix_self`
* `Matrix.isTotallyPositive_vandermonde_finTwo_witness`,
  `Matrix.isTotallyPositive_cauchyMatrix_self_finTwo_witness`,
  `Matrix.isTotallyPositive_altSign_inv_vandermonde_finTwo_witness`,
  `Matrix.not_isTotallyNonneg_inv_vandermonde_finTwo_witness`

## References

* Augusto Ferrante, *On the Lyapunov equation with the state matrix in companion form*,
  arXiv:2606.16492 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Matrix

/-! ### 1. Alternating-sign diagonal matrix -/

section AltSign

/-- The `n × n` alternating-sign diagonal matrix `diag((-1)^0, (-1)^1, ..., (-1)^(n - 1))`. -/
def altSignMatrix (n : ℕ) (R : Type*) [CommRing R] : Matrix (Fin n) (Fin n) R :=
  Matrix.diagonal fun i ↦ (-1 : R) ^ i.val

/-- Definitional unfolding of `Matrix.altSignMatrix`. -/
theorem altSignMatrix_def (n : ℕ) (R : Type*) [CommRing R] :
    altSignMatrix n R = Matrix.diagonal fun i ↦ (-1 : R) ^ i.val := rfl

@[simp, grind =]
theorem altSignMatrix_apply (n : ℕ) (R : Type*) [CommRing R] (i j : Fin n) :
    altSignMatrix n R i j = if i = j then (-1 : R) ^ i.val else 0 := rfl

@[simp]
theorem transpose_altSignMatrix (n : ℕ) (R : Type*) [CommRing R] :
    (altSignMatrix n R)ᵀ = altSignMatrix n R :=
  Matrix.diagonal_transpose _

@[simp]
theorem altSignMatrix_mul_self (n : ℕ) (R : Type*) [CommRing R] :
    altSignMatrix n R * altSignMatrix n R = 1 := by
  rw [altSignMatrix_def, Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  · rfl

/-- `Matrix.altSignMatrix n R` is a unit in `Matrix (Fin n) (Fin n) R`. -/
theorem isUnit_altSignMatrix (n : ℕ) (R : Type*) [CommRing R] :
    IsUnit (altSignMatrix n R) :=
  isUnit_iff_exists_inv.mpr ⟨altSignMatrix n R, altSignMatrix_mul_self n R⟩

@[simp]
theorem inv_altSignMatrix (n : ℕ) (R : Type*) [CommRing R] :
    (altSignMatrix n R)⁻¹ = altSignMatrix n R :=
  Matrix.inv_eq_left_inv (altSignMatrix_mul_self n R)

/-- Determinant of the `n × n` alternating-sign diagonal matrix. -/
theorem det_altSignMatrix (n : ℕ) (R : Type*) [CommRing R] :
    (altSignMatrix n R).det = (-1 : R) ^ (n * (n - 1) / 2) := by
  rw [altSignMatrix_def, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i) n, Finset.sum_range_id]

/-- Determinant of a minor after two-sided conjugation by `Matrix.altSignMatrix`. -/
theorem det_submatrix_altSign_mul_mul_altSign {n k : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (rows cols : Fin k → Fin n) :
    ((altSignMatrix n R * M * altSignMatrix n R).submatrix rows cols).det =
      (-1 : R) ^ (∑ a, (rows a).val + ∑ b, (cols b).val) * (M.submatrix rows cols).det := by
  rw [altSignMatrix_def, det_submatrix_diagonal_mul_mul_diagonal,
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, pow_add]
  ring

end AltSign

/-! ### 2. Complementary order-embeddings and shuffle permutations -/

section ComplementaryEmbedding

private lemma strictMono_le_card {n k : ℕ} {f : Fin k → Fin n} (hf : StrictMono f) : k ≤ n := by
  simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hf.injective

/-- The complement of the image of a strictly increasing map `f : Fin k → Fin n` has cardinality
`n - k`. -/
theorem card_compl_image_eq {n k : ℕ} {f : Fin k → Fin n} (hf : StrictMono f) :
    (Finset.univ \ Finset.univ.image f).card = n - k := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]

/-- Given a strictly increasing map `f : Fin k → Fin n`, the complementary order-embedding
`Fin (n - k) ↪o Fin n` enumerating `Finset.univ \ Finset.univ.image f` in increasing order. -/
def complEmb {n k : ℕ} {f : Fin k → Fin n} (hf : StrictMono f) : Fin (n - k) ↪o Fin n :=
  (Finset.univ \ Finset.univ.image f).orderEmbOfFin (card_compl_image_eq hf)

/-- Definitional unfolding of `Matrix.complEmb`. -/
theorem complEmb_def {n k : ℕ} {f : Fin k → Fin n} (hf : StrictMono f) :
    complEmb hf = (Finset.univ \ Finset.univ.image f).orderEmbOfFin
      (card_compl_image_eq hf) := rfl

/-- Membership in the range of `Matrix.complEmb hf` is the complement of the range of `f`. -/
theorem mem_range_complEmb_iff {n k : ℕ} {f : Fin k → Fin n} (hf : StrictMono f) (i : Fin n) :
    i ∈ Set.range (complEmb hf) ↔ i ∉ Set.range f := by
  rw [complEmb_def, Finset.range_orderEmbOfFin]
  simp [Set.mem_range]

/-- Values of `f` and `complEmb hf` are always distinct. -/
theorem complEmb_ne {n k : ℕ} {f : Fin k → Fin n} (hf : StrictMono f) (a : Fin k)
    (b : Fin (n - k)) : f a ≠ complEmb hf b := by
  intro h
  have hmem : f a ∈ Set.range (complEmb hf) := ⟨b, h.symm⟩
  exact (mem_range_complEmb_iff hf (f a)).mp hmem ⟨a, rfl⟩

/-- The ranges of `f` and `complEmb hf` are disjoint. -/
theorem disjoint_range_complEmb {n k : ℕ} {f : Fin k → Fin n} (hf : StrictMono f) :
    Disjoint (Set.range f) (Set.range (complEmb hf)) :=
  Set.disjoint_left.mpr fun i hi hci ↦ (mem_range_complEmb_iff hf i).mp hci hi

/-- The ranges of `f` and `complEmb hf` cover `Fin n`. -/
theorem range_union_range_complEmb {n k : ℕ} {f : Fin k → Fin n} (hf : StrictMono f) :
    Set.range f ∪ Set.range (complEmb hf) = Set.univ := by
  ext i
  simp only [Set.mem_union, Set.mem_univ, iff_true, mem_range_complEmb_iff]
  exact em (i ∈ Set.range f)

/-- Bijectivity of `Sum.elim f (complEmb hf)` for strictly increasing `f : Fin k → Fin n`. -/
theorem bijective_sumElim_complEmb {n k : ℕ} {f : Fin k → Fin n} (hf : StrictMono f) :
    Function.Bijective (Sum.elim f (complEmb hf)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨hf.injective.sumElim (complEmb hf).injective (complEmb_ne hf), ?_⟩
  simp [Nat.add_sub_of_le (strictMono_le_card hf)]

/-- The equivalence `Fin k ⊕ Fin (n - k) ≃ Fin n` pairing a strictly increasing `f : Fin k → Fin n`
with its complementary order-embedding `complEmb hf`. -/
noncomputable def complEquiv {n k : ℕ} {f : Fin k → Fin n} (hf : StrictMono f) :
    Fin k ⊕ Fin (n - k) ≃ Fin n :=
  Equiv.ofBijective (Sum.elim f (complEmb hf)) (bijective_sumElim_complEmb hf)

@[simp]
theorem complEquiv_apply_inl {n k : ℕ} {f : Fin k → Fin n} (hf : StrictMono f) (a : Fin k) :
    complEquiv hf (Sum.inl a) = f a := rfl

@[simp]
theorem complEquiv_apply_inr {n k : ℕ} {f : Fin k → Fin n} (hf : StrictMono f) (b : Fin (n - k)) :
    complEquiv hf (Sum.inr b) = complEmb hf b := rfl

/-- Sign of the shuffle permutation associated with a strictly increasing `f : Fin k → Fin n`. -/
theorem sign_complShuffle {n k : ℕ} {f : Fin k → Fin n} (hf : StrictMono f)
    (hk : k + (n - k) = n) :
    Equiv.Perm.sign ((finSumFinEquiv.trans (finCongr hk)).symm.trans (complEquiv hf)) =
      (-1 : ℤˣ) ^ (∑ a : Fin k, (f a).val + ∑ a : Fin k, (a : ℕ)) :=
  TauCeti.sign_shuffle hk (complEquiv hf) hf (complEmb hf).strictMono

end ComplementaryEmbedding

/-! ### 3. Jacobi's complementary-minor identity -/

section JacobiComplementary

/-- Cleared-denominator form of **Jacobi's complementary-minor identity**: over any commutative
ring `R`, if `A : Matrix (Fin n) (Fin n) R` has `IsUnit A.det` and `rows, cols : Fin k → Fin n`
are strictly increasing, then
`det (A⁻¹.submatrix rows cols) * det A =
  (-1)^(∑ a, rows a + ∑ b, cols b) * det A[cols^c | rows^c]`. -/
theorem det_inv_submatrix_mul_det {R : Type*} [CommRing R] {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (hA : IsUnit A.det) {rows cols : Fin k → Fin n}
    (hrows : StrictMono rows) (hcols : StrictMono cols) :
    (A⁻¹.submatrix rows cols).det * A.det =
      (-1 : R) ^ (∑ a, (rows a).val + ∑ b, (cols b).val) *
        (A.submatrix (complEmb hcols) (complEmb hrows)).det := by
  let er : Fin k ⊕ Fin (n - k) ≃ Fin n := complEquiv hrows
  let ec : Fin k ⊕ Fin (n - k) ≃ Fin n := complEquiv hcols
  let A' : Matrix (Fin k ⊕ Fin (n - k)) (Fin k ⊕ Fin (n - k)) R := A.submatrix ec er
  let B' : Matrix (Fin k ⊕ Fin (n - k)) (Fin k ⊕ Fin (n - k)) R := A⁻¹.submatrix er ec
  have hBA' : B' * A' = 1 := by
    ext u v
    simp only [B', A', Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
    rw [Equiv.sum_comp ec (fun j ↦ A⁻¹ (er u) j * A j (er v)), ← Matrix.mul_apply,
      Matrix.nonsing_inv_mul A hA, Matrix.one_apply]
    simp [er.injective.eq_iff]
  have hblock :
      Matrix.fromBlocks (B'.submatrix Sum.inl Sum.inl) (B'.submatrix Sum.inl Sum.inr) 0 1 * A' =
        Matrix.fromBlocks 1 0 (A'.submatrix Sum.inr Sum.inl) (A'.submatrix Sum.inr Sum.inr) := by
    ext (u | u) (v | v)
    · have h := congrFun (congrFun hBA' (Sum.inl u)) (Sum.inl v)
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using h
    · have h := congrFun (congrFun hBA' (Sum.inl u)) (Sum.inr v)
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using h
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hdet_block := congrArg Matrix.det hblock
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul] at hdet_block
  have hB'_sub : B'.submatrix Sum.inl Sum.inl = A⁻¹.submatrix rows cols := rfl
  have hA'_sub : A'.submatrix Sum.inr Sum.inr = A.submatrix (complEmb hcols) (complEmb hrows) := rfl
  have hk : k + (n - k) = n := Nat.add_sub_of_le (strictMono_le_card hrows)
  let S : Fin k ⊕ Fin (n - k) ≃ Fin n := finSumFinEquiv.trans (finCongr hk)
  let σc : Equiv.Perm (Fin n) := S.symm.trans ec
  let σr : Equiv.Perm (Fin n) := S.symm.trans er
  have hA'_perm : A' = (A.submatrix σc σr).submatrix S S := by
    ext u v
    simp [A', σc, σr]
  have hdet_A' : A'.det = (-1 : R) ^ (∑ a, (rows a).val + ∑ b, (cols b).val) * A.det := by
    have hperm : (A.submatrix σc σr).det =
        ((Equiv.Perm.sign σc : ℤ) : R) * (((Equiv.Perm.sign σr : ℤ) : R) * A.det) := by
      have h1 := Matrix.det_permute σc (A.submatrix id σr)
      have h2 := Matrix.det_permute' σr A
      have hsub : A.submatrix σc σr = (A.submatrix id σr).submatrix σc id := rfl
      rw [hsub, h1, h2]
    rw [hA'_perm, Matrix.det_submatrix_equiv_self, hperm]
    have hsc : ((Equiv.Perm.sign σc : ℤ) : R) =
        (-1 : R) ^ (∑ b : Fin k, (cols b).val + ∑ b : Fin k, (b : ℕ)) := by
      rw [sign_complShuffle hcols hk]
      simp [Units.val_pow_eq_pow_val]
    have hsr : ((Equiv.Perm.sign σr : ℤ) : R) =
        (-1 : R) ^ (∑ a : Fin k, (rows a).val + ∑ a : Fin k, (a : ℕ)) := by
      rw [sign_complShuffle hrows hk]
      simp [Units.val_pow_eq_pow_val]
    rw [hsc, hsr, ← mul_assoc, ← pow_add]
    have hexp :
        (∑ b : Fin k, (cols b).val + ∑ b : Fin k, (b : ℕ)) +
            (∑ a : Fin k, (rows a).val + ∑ a : Fin k, (a : ℕ)) =
          (∑ a : Fin k, (rows a).val + ∑ b : Fin k, (cols b).val) + 2 * ∑ a : Fin k, (a : ℕ) := by
      omega
    rw [hexp, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [hB'_sub, hA'_sub, hdet_A'] at hdet_block
  set ε : R := (-1 : R) ^ (∑ a, (rows a).val + ∑ b, (cols b).val)
  have hε_sq : ε * ε = 1 := by
    dsimp [ε]
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc
    (A⁻¹.submatrix rows cols).det * A.det
        = (A⁻¹.submatrix rows cols).det * A.det * (ε * ε) := by rw [hε_sq, mul_one]
    _ = ε * ((A⁻¹.submatrix rows cols).det * (ε * A.det)) := by ring
    _ = ε * (A.submatrix (complEmb hcols) (complEmb hrows)).det := by
          rw [hdet_block]

/-- **Jacobi's complementary-minor identity**: over a field `K`, for any nonsingular matrix
`A : Matrix (Fin n) (Fin n) K` and strictly increasing `rows, cols : Fin k → Fin n`,
`det (A⁻¹.submatrix rows cols) =
  (-1)^(∑ a, rows a + ∑ b, cols b) * det A[cols^c | rows^c] / det A`. -/
theorem det_inv_submatrix {K : Type*} [Field K] {n k : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (hA : IsUnit A.det) {rows cols : Fin k → Fin n} (hrows : StrictMono rows)
    (hcols : StrictMono cols) :
    (A⁻¹.submatrix rows cols).det =
      (-1 : K) ^ (∑ a, (rows a).val + ∑ b, (cols b).val) *
        (A.submatrix (complEmb hcols) (complEmb hrows)).det / A.det := by
  rw [eq_div_iff hA.ne_zero]
  exact det_inv_submatrix_mul_det A hA hrows hcols

/-- Sign-conjugated form of Jacobi's complementary-minor identity: conjugating `A⁻¹` on both sides
by `Matrix.altSignMatrix n K` cancels the alternating sign factor, so every minor of
`altSignMatrix n K * A⁻¹ * altSignMatrix n K` equals the complementary minor of `A` divided by
`A.det`. -/
theorem det_altSign_mul_inv_mul_altSign_submatrix {K : Type*} [Field K] {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (hA : IsUnit A.det) {rows cols : Fin k → Fin n}
    (hrows : StrictMono rows) (hcols : StrictMono cols) :
    ((altSignMatrix n K * A⁻¹ * altSignMatrix n K).submatrix rows cols).det =
      (A.submatrix (complEmb hcols) (complEmb hrows)).det / A.det := by
  rw [det_submatrix_altSign_mul_mul_altSign, det_inv_submatrix A hA hrows hcols,
    mul_div_assoc', ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

end JacobiComplementary

/-! ### 4. Sign-conjugated inverse preserves total positivity and total nonnegativity -/

section PinkusInverse

/-- If `A` is a square totally positive matrix over a linearly ordered field `K`, then its
alternating-sign conjugate inverse `altSignMatrix n K * A⁻¹ * altSignMatrix n K` is totally
positive. -/
theorem IsTotallyPositive.altSign_inv {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : ℕ} {A : Matrix (Fin n) (Fin n) K}
    (hTP : A.IsTotallyPositive)
    (hA : IsUnit A.det := isUnit_iff_ne_zero.mpr hTP.det_pos.ne') :
    (altSignMatrix n K * A⁻¹ * altSignMatrix n K).IsTotallyPositive := by
  intro k rows cols hrows hcols
  rw [det_altSign_mul_inv_mul_altSign_submatrix A hA hrows hcols]
  exact div_pos (hTP (complEmb hcols).strictMono (complEmb hrows).strictMono) hTP.det_pos

/-- If `A` is a nonsingular square totally nonnegative matrix over a linearly ordered field `K`,
then its alternating-sign conjugate inverse `altSignMatrix n K * A⁻¹ * altSignMatrix n K` is
totally nonnegative. -/
theorem IsTotallyNonneg.altSign_inv {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : ℕ} {A : Matrix (Fin n) (Fin n) K}
    (hTN : A.IsTotallyNonneg) (hA : IsUnit A.det) :
    (altSignMatrix n K * A⁻¹ * altSignMatrix n K).IsTotallyNonneg := by
  intro k rows cols hrows hcols
  rw [det_altSign_mul_inv_mul_altSign_submatrix A hA hrows hcols]
  have hdet_nonneg : 0 ≤ A.det := by
    simpa [Matrix.submatrix_id_id] using hTN (rows := id) (cols := id) strictMono_id strictMono_id
  have hdet_pos : 0 < A.det := lt_of_le_of_ne hdet_nonneg hA.ne_zero.symm
  exact div_nonneg (hTN (complEmb hcols).strictMono (complEmb hrows).strictMono) hdet_pos.le

end PinkusInverse

/-! ### 5. Total positivity of Vandermonde and Cauchy matrices -/

section ClassicalKernels

private lemma det_vandermonde_submatrix_pos_of_pos {n k : ℕ} {lam : Fin n → ℝ}
    {rows cols : Fin k → Fin n} (hlam : StrictMono (lam ∘ rows))
    (hpos : ∀ a, 0 < lam (rows a)) (hcols : StrictMono cols) :
    0 < ((Matrix.vandermonde lam).submatrix rows cols).det := by
  have hx : StrictMono (fun a : Fin k ↦ Real.log (lam (rows a))) :=
    fun a b hab ↦ Real.log_lt_log (hpos a) (hlam hab)
  have hy : StrictMono (fun b : Fin k ↦ ((cols b).val : ℝ)) :=
    fun a b hab ↦ Nat.cast_lt.mpr (hcols hab)
  have heq : (Matrix.vandermonde lam).submatrix rows cols =
      Matrix.of fun a b : Fin k ↦ Real.exp (Real.log (lam (rows a)) * ((cols b).val : ℝ)) := by
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.vandermonde_apply, Matrix.of_apply]
    rw [← Real.rpow_natCast (lam (rows a)) (cols b).val, Real.rpow_def_of_pos (hpos a)]
  rw [heq]
  exact PaperLib.Real.det_exp_mul_pos hx hy

/-- **Total positivity of Vandermonde matrices**: for strictly increasing positive real nodes
`lam : Fin n → ℝ`, `Matrix.vandermonde lam` is totally positive. -/
theorem isTotallyPositive_vandermonde {n : ℕ} {lam : Fin n → ℝ}
    (hlam : StrictMono lam) (hpos : ∀ i, 0 < lam i) :
    (Matrix.vandermonde lam).IsTotallyPositive := by
  have hx : StrictMono (fun i : Fin n ↦ Real.log (lam i)) :=
    fun i j hij ↦ Real.log_lt_log (hpos i) (hlam hij)
  have hy : StrictMono (fun j : Fin n ↦ (j.val : ℝ)) :=
    fun i j hij ↦ Nat.cast_lt.mpr hij
  have heq : Matrix.vandermonde lam =
      Matrix.of fun i j : Fin n ↦ Real.exp (Real.log (lam i) * (j.val : ℝ)) := by
    ext i j
    simp only [Matrix.vandermonde_apply, Matrix.of_apply]
    rw [← Real.rpow_natCast (lam i) j.val, Real.rpow_def_of_pos (hpos i)]
  rw [heq]
  exact Matrix.isTotallyPositive_exp_mul hx hy

/-- **Total nonnegativity of Vandermonde matrices**: for monotone nonnegative real nodes
`lam : Fin n → ℝ`, `Matrix.vandermonde lam` is totally nonnegative. -/
theorem isTotallyNonneg_vandermonde {n : ℕ} {lam : Fin n → ℝ}
    (hlam : Monotone lam) (hnn : ∀ i, 0 ≤ lam i) :
    (Matrix.vandermonde lam).IsTotallyNonneg := by
  intro k rows cols hrows hcols
  match k with
  | 0 => simp [Matrix.det_isEmpty]
  | 1 =>
    rw [Matrix.det_fin_one]
    exact pow_nonneg (hnn (rows 0)) _
  | m + 2 =>
    by_cases hinj : Function.Injective (lam ∘ rows)
    · have hstrict : StrictMono (lam ∘ rows) :=
        (hlam.comp hrows.monotone).strictMono_of_injective hinj
      rcases (hnn (rows 0)).eq_or_lt with h0 | h0
      · rcases Nat.eq_zero_or_pos (cols 0).val with hc0 | hc0
        · have hsub_eq :
              ((Matrix.vandermonde lam).submatrix rows cols).det =
                ((Matrix.vandermonde lam).submatrix (rows ∘ Fin.succ) (cols ∘ Fin.succ)).det := by
            rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (0 : Fin (m + 2))]
            · simp only [Fin.val_zero, pow_zero, one_mul, Matrix.submatrix_apply,
                Matrix.vandermonde_apply, ← h0, hc0]
              exact congrArg Matrix.det rfl
            · intro b _ hb
              obtain ⟨s, rfl⟩ := Fin.eq_succ_of_ne_zero hb
              have hcs : (cols s.succ).val ≠ 0 := by
                have hlt : (cols 0).val < (cols s.succ).val := hcols (Fin.succ_pos s)
                omega
              simp [Matrix.submatrix_apply, Matrix.vandermonde_apply, ← h0, zero_pow hcs]
            · intro hmem
              exact (hmem (Finset.mem_univ _)).elim
          rw [hsub_eq]
          have hpos_succ : ∀ r : Fin (m + 1), 0 < (lam ∘ (rows ∘ Fin.succ)) r := fun r ↦ by
            change 0 < lam (rows r.succ)
            rw [h0]
            exact hstrict (Fin.succ_pos r)
          exact (det_vandermonde_submatrix_pos_of_pos (rows := rows ∘ Fin.succ)
            (hstrict.comp Fin.strictMono_succ) hpos_succ (hcols.comp Fin.strictMono_succ)).le
        · have hrow0 : ∀ b : Fin (m + 2),
              ((Matrix.vandermonde lam).submatrix rows cols) 0 b = 0 := fun b ↦ by
            have hcb : (cols b).val ≠ 0 := by
              have hle : (cols 0).val ≤ (cols b).val := hcols.monotone (Fin.zero_le b)
              omega
            simp [Matrix.submatrix_apply, Matrix.vandermonde_apply, ← h0, zero_pow hcb]
          rw [Matrix.det_eq_zero_of_row_eq_zero 0 hrow0]
      · have hpos_all : ∀ a : Fin (m + 2), 0 < (lam ∘ rows) a := fun a ↦
          lt_of_lt_of_le h0 (hstrict.monotone (Fin.zero_le a))
        exact (det_vandermonde_submatrix_pos_of_pos hstrict hpos_all hcols).le
    · simp only [Function.Injective, Function.comp_apply, not_forall] at hinj
      rcases hinj with ⟨a, b, hab, hne⟩
      have hzero : ((Matrix.vandermonde lam).submatrix rows cols).det = 0 :=
        Matrix.det_zero_of_row_eq hne (by ext c; simp [hab])
      rw [hzero]

/-- **Total positivity of Cauchy matrices**: for strictly increasing positive real node vectors
`x y : Fin n → ℝ`, the Cauchy matrix `Matrix.cauchyMatrix x y` with `(i, j)`-entry `(x i + y j)⁻¹`
is totally positive. -/
theorem isTotallyPositive_cauchyMatrix {n : ℕ} {x y : Fin n → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) (hx_pos : ∀ i, 0 < x i) (hy_pos : ∀ j, 0 < y j) :
    (cauchyMatrix x y).IsTotallyPositive := by
  intro k rows cols hrows hcols
  rw [cauchyMatrix_submatrix]
  have hxy : ∀ a b : Fin k, (x ∘ rows) a + (y ∘ cols) b ≠ 0 :=
    fun a b ↦ (add_pos (hx_pos (rows a)) (hy_pos (cols b))).ne'
  rw [det_cauchyMatrix hxy]
  refine div_pos ?_ ?_
  · refine Finset.prod_pos fun a _ ↦ Finset.prod_pos fun b hb ↦ ?_
    have hab : a < b := Finset.mem_Ioi.mp hb
    exact mul_pos (sub_pos.mpr (hx (hrows hab))) (sub_pos.mpr (hy (hcols hab)))
  · refine Finset.prod_pos fun a _ ↦ Finset.prod_pos fun b _ ↦ ?_
    exact add_pos (hx_pos (rows a)) (hy_pos (cols b))

/-- **Total positivity of symmetric Cauchy matrices**: for a strictly increasing positive real
node vector `lam : Fin n → ℝ`, `Matrix.cauchyMatrix lam lam` is totally positive. -/
theorem isTotallyPositive_cauchyMatrix_self {n : ℕ} {lam : Fin n → ℝ}
    (hlam : StrictMono lam) (hpos : ∀ i, 0 < lam i) :
    (cauchyMatrix lam lam).IsTotallyPositive :=
  isTotallyPositive_cauchyMatrix hlam hlam hpos hpos

end ClassicalKernels

/-! ### 6. Non-vacuity and sharpness witnesses on `Fin 2` -/

section Witnesses

private lemma strictMono_one_two : StrictMono (![1, 2] : Fin 2 → ℝ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

private lemma pos_one_two : ∀ i : Fin 2, 0 < (![1, 2] : Fin 2 → ℝ) i := by
  intro i
  fin_cases i <;> norm_num

/-- Active `Fin 2` witness for `Matrix.isTotallyPositive_vandermonde`: `Matrix.vandermonde ![1, 2]`
is totally positive. -/
theorem isTotallyPositive_vandermonde_finTwo_witness :
    (Matrix.vandermonde (![1, 2] : Fin 2 → ℝ)).IsTotallyPositive :=
  isTotallyPositive_vandermonde strictMono_one_two pos_one_two

/-- Active `Fin 2` witness for `Matrix.isTotallyPositive_cauchyMatrix_self`:
`Matrix.cauchyMatrix ![1, 2] ![1, 2]` is totally positive. -/
theorem isTotallyPositive_cauchyMatrix_self_finTwo_witness :
    (cauchyMatrix (![1, 2] : Fin 2 → ℝ) (![1, 2] : Fin 2 → ℝ)).IsTotallyPositive :=
  isTotallyPositive_cauchyMatrix_self strictMono_one_two pos_one_two

/-- Active `Fin 2` witness for `Matrix.IsTotallyPositive.altSign_inv`: the alternating-sign
conjugated inverse of `Matrix.vandermonde ![1, 2]` is totally positive. -/
theorem isTotallyPositive_altSign_inv_vandermonde_finTwo_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vandermonde ![1, 2]
    (altSignMatrix 2 ℝ * A⁻¹ * altSignMatrix 2 ℝ).IsTotallyPositive := by
  intro A
  exact isTotallyPositive_vandermonde_finTwo_witness.altSign_inv

/-- Sharpness witness on `Fin 2`: while `A = Matrix.vandermonde ![1, 2]` is totally positive and
nonsingular, its un-conjugated inverse `A⁻¹` has `(0, 1)`-entry `-1` and therefore fails
`Matrix.IsTotallyNonneg`. -/
theorem not_isTotallyNonneg_inv_vandermonde_finTwo_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vandermonde ![1, 2]
    A.IsTotallyPositive ∧ IsUnit A.det ∧ ¬ A⁻¹.IsTotallyNonneg := by
  intro A
  have hTP : A.IsTotallyPositive := isTotallyPositive_vandermonde_finTwo_witness
  have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr hTP.det_pos.ne'
  refine ⟨hTP, hA, fun hTN ↦ ?_⟩
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have h01 : (A * A⁻¹) 0 1 = 0 := by simp [hmul]
  have h11 : (A * A⁻¹) 1 1 = 1 := by simp [hmul]
  rw [Matrix.mul_apply, Fin.sum_univ_two] at h01 h11
  simp only [A, Matrix.vandermonde_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.val_zero, pow_zero, Fin.val_one, pow_one, one_mul] at h01 h11
  have hnonneg : 0 ≤ A⁻¹ 0 1 := hTN.nonneg 0 1
  linarith

end Witnesses

end Matrix

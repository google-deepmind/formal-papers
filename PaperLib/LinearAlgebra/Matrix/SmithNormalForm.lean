module

public import TauCeti.LinearAlgebra.Matrix.MaximalMinor

import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.LinearAlgebra.Basis.Exact
import TauCeti.LinearAlgebra.Matrix.Divisibility
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Int

/-!
# Rectangular Integer Smith Normal Form and Primitive Row Reduction

This module develops rectangular diagonal matrices (`Matrix.rectDiagonal`), right and two-sided
unimodular invariance of the maximal-minor greatest common divisor (`Matrix.minorGcd`), the
rectangular diagonalization theorem over any principal ideal domain, the general rectangular
integer Smith normal form for arbitrary dimensions and arbitrary rank, and canonical primitive
row-reduction factorizations (`minorGcd = 1`) preserving integer column dependencies and
restricting solution sets in arbitrary abelian groups.

## Main declarations

* `Matrix.rectDiagonal`, `Matrix.rectDiagonal_def`, `Matrix.rectDiagonal_apply_same`,
  `Matrix.rectDiagonal_apply_ne`, `Matrix.rectDiagonal_apply_of_ge`,
  `Matrix.rectDiagonal_transpose`, `Matrix.rectDiagonal_eq_diagonal`,
  `Matrix.rectDiagonal_mul_rectDiagonal`, `Matrix.rectDiagonal_mulVec_apply`: rectangular `k × m`
  diagonal matrix carrying `d : Fin r → R` on its leading main diagonal and zeros elsewhere.
* `Matrix.minorGcd_dvd_mul_right`, `Matrix.minorGcd_mul_unit`, `Matrix.minorGcd_unit_mul_unit`:
  divisibility under right multiplication and unimodular right and two-sided invariance of
  `Matrix.minorGcd` over any commutative normalized GCD monoid.
* `Matrix.minorGcd_rectDiagonal_eq_prod_abs`, `Matrix.minorGcd_rectDiagonal_eq_prod`,
  `Matrix.minorGcd_rectDiagonal_ones`, `Matrix.minorGcd_rectDiagonal_of_lt`: exact evaluation of
  `Matrix.minorGcd` on rectangular diagonal matrices in both full-row-rank and rank-deficient
  regimes.
* `Matrix.exists_mul_mul_eq_rectDiagonal`: rectangular unimodular diagonalization of any `k × m`
  matrix over a principal ideal domain, with nonzero diagonal entries of length `r ≤ min k m`.
* `Matrix.exists_rect_smith_normal_form`: general rectangular integer Smith normal form for any
  `k × m` integer matrix `A` (arbitrary dimensions and rank), producing `r ≤ k`, `r ≤ m`,
  `U : GL (Fin k) ℤ`, `V : GL (Fin m) ℤ`, and a positive divisibility chain `d : Fin r → ℤ` with
  `U * A * V = rectDiagonal k m d`.
* `Matrix.minorGcd_eq_prod_of_rect_smith_normal_form`: when `r = k ≤ m`, `A.minorGcd` equals the
  product of the invariant factors.
* `Matrix.exists_minorGcd_eq_one_factorization`, `Matrix.mulVec_group_eq_zero_of_mul_left`,
  `Matrix.exists_same_shape_minorGcd_eq_one_of_linearIndependent_row`: primitive row reduction
  factoring `A = B * A'` with `A'.minorGcd = 1` and identical integer right kernel (preserving
  shape `k × m` when the rows of `A` are linearly independent), together with solution transfer in
  arbitrary modules and abelian groups.
* `Matrix.rect_smith_normal_form_witness_two_by_three`,
  `Matrix.rect_smith_normal_form_witness_rank_deficient_two_by_two`: concrete full-row-rank
  (`minorGcd = 12`) and rank-deficient (`minorGcd = 0`) integer matrix witnesses.
-/

@[expose] public section

namespace Matrix

/-! ### Rectangular diagonal matrices -/

section RectDiagonal

/-- The rectangular `k × m` diagonal matrix with entries `d ⟨i, h⟩` at positions `(i, j)`
satisfying `(i : ℕ) = (j : ℕ)` and `(i : ℕ) < r`, and `0` elsewhere. -/
def rectDiagonal (k m : ℕ) {r : ℕ} {R : Type*} [Zero R] (d : Fin r → R) :
    Matrix (Fin k) (Fin m) R :=
  Matrix.of fun (i : Fin k) (j : Fin m) ↦
    if h : (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < r then d ⟨i, h.2⟩ else 0

/-- Definitional equation for `Matrix.rectDiagonal`. -/
theorem rectDiagonal_def (k m : ℕ) {r : ℕ} {R : Type*} [Zero R] (d : Fin r → R) :
    rectDiagonal k m d =
      Matrix.of fun (i : Fin k) (j : Fin m) ↦
        if h : (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < r then d ⟨i, h.2⟩ else 0 :=
  rfl

/-- Diagonal evaluation of `Matrix.rectDiagonal` when `(i : ℕ) = (j : ℕ) < r`. -/
theorem rectDiagonal_apply_same (k m : ℕ) {r : ℕ} {R : Type*} [Zero R] (d : Fin r → R)
    (i : Fin k) (j : Fin m) (hij : (i : ℕ) = (j : ℕ)) (hi : (i : ℕ) < r) :
    rectDiagonal k m d i j = d ⟨i, hi⟩ := by
  rw [rectDiagonal_def, of_apply, dite_eq_left ⟨hij, hi⟩]

/-- Off-diagonal entries of `Matrix.rectDiagonal` vanish. -/
@[simp]
theorem rectDiagonal_apply_ne (k m : ℕ) {r : ℕ} {R : Type*} [Zero R] (d : Fin r → R)
    {i : Fin k} {j : Fin m} (hij : (i : ℕ) ≠ (j : ℕ)) :
    rectDiagonal k m d i j = 0 := by
  simp [rectDiagonal_def, hij]

/-- Entries of `Matrix.rectDiagonal` at row index `r ≤ i` vanish. -/
@[simp]
theorem rectDiagonal_apply_of_ge (k m : ℕ) {r : ℕ} {R : Type*} [Zero R] (d : Fin r → R)
    {i : Fin k} {j : Fin m} (hi : r ≤ (i : ℕ)) :
    rectDiagonal k m d i j = 0 := by
  simp [rectDiagonal_def, Nat.not_lt.mpr hi]

/-- Transposing a rectangular diagonal matrix swaps its dimensions and preserves its diagonal. -/
@[simp]
theorem rectDiagonal_transpose (k m : ℕ) {r : ℕ} {R : Type*} [Zero R] (d : Fin r → R) :
    (rectDiagonal k m d)ᵀ = rectDiagonal m k d := by
  ext i j
  simp only [transpose_apply, rectDiagonal_def, of_apply]
  split_ifs with h1 h2 h2
  · congr 1
    exact Fin.ext h1.1
  · exact False.elim (h2 ⟨h1.1.symm, h1.1 ▸ h1.2⟩)
  · exact False.elim (h1 ⟨h2.1.symm, h2.1 ▸ h2.2⟩)
  · rfl

/-- When both dimensions equal `r`, `rectDiagonal r r d` coincides with `Matrix.diagonal d`. -/
theorem rectDiagonal_eq_diagonal {r : ℕ} {R : Type*} [Zero R] (d : Fin r → R) :
    rectDiagonal r r d = diagonal d := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [rectDiagonal_apply_same]
  · simp [rectDiagonal_apply_ne r r d (Fin.val_ne_of_ne h), diagonal_apply_ne d h]

/-- Multiplying two conformable rectangular diagonal matrices sharing inner dimension `r` yields
the rectangular diagonal matrix of their entrywise product. -/
theorem rectDiagonal_mul_rectDiagonal (k r m : ℕ) {R : Type*} [NonUnitalNonAssocSemiring R]
    (d₁ d₂ : Fin r → R) :
    rectDiagonal k r d₁ * rectDiagonal r m d₂ = rectDiagonal k m (fun i ↦ d₁ i * d₂ i) := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases h : (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < r
  · rw [rectDiagonal_apply_same k m _ i j h.1 h.2]
    rw [Finset.sum_eq_single (⟨i, h.2⟩ : Fin r)]
    · rw [rectDiagonal_apply_same k r d₁ i ⟨i, h.2⟩ rfl h.2,
        rectDiagonal_apply_same r m d₂ ⟨i, h.2⟩ j h.1 h.2]
    · intro t _ ht
      have hne : (i : ℕ) ≠ (t : ℕ) := fun heq ↦ ht (Fin.ext heq.symm)
      rw [rectDiagonal_apply_ne k r d₁ hne, zero_mul]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  · have hzero : rectDiagonal k m (fun t ↦ d₁ t * d₂ t) i j = 0 := by
      simp [rectDiagonal_def, h]
    rw [hzero]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    by_cases hit : (i : ℕ) = (t : ℕ)
    · have htj : (t : ℕ) ≠ (j : ℕ) := fun heq ↦ h ⟨hit.trans heq, hit ▸ t.isLt⟩
      rw [rectDiagonal_apply_ne r m d₂ htj, mul_zero]
    · rw [rectDiagonal_apply_ne k r d₁ hit, zero_mul]

/-- Entrywise formula for multiplying a rectangular diagonal matrix by a column vector. -/
theorem rectDiagonal_mulVec_apply (k m : ℕ) {r : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (d : Fin r → R) (v : Fin m → R) (i : Fin k) :
    (rectDiagonal k m d *ᵥ v) i =
      if h : (i : ℕ) < r ∧ (i : ℕ) < m then d ⟨i, h.1⟩ * v ⟨i, h.2⟩ else 0 := by
  rw [mulVec, dotProduct]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨i, h.2⟩ : Fin m)]
    · rw [rectDiagonal_apply_same k m d i ⟨i, h.2⟩ rfl h.1]
    · intro j _ hj
      have hne : (i : ℕ) ≠ (j : ℕ) := fun heq ↦ hj (Fin.ext heq.symm)
      rw [rectDiagonal_apply_ne k m d hne, zero_mul]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : (i : ℕ) = (j : ℕ)
    · have hge : r ≤ (i : ℕ) := by
        by_contra hlt
        exact h ⟨Nat.lt_of_not_ge hlt, hij ▸ j.isLt⟩
      rw [rectDiagonal_apply_of_ge k m d hge, zero_mul]
    · rw [rectDiagonal_apply_ne k m d hij, zero_mul]

end RectDiagonal

/-! ### Right unimodular invariance and rectangular diagonal evaluation of `minorGcd` -/

section MinorGcd

variable {k m n R : Type*} [Fintype k] [DecidableEq k] [Fintype m] [Fintype n]

private lemma minorGcd_dvd_det_submatrix_any [CommRing R] [NormalizedGCDMonoid R]
    (A : Matrix k m R) (f : k → k) (g : k → m) :
    A.minorGcd ∣ (A.submatrix f g).det := by
  by_cases hf : Function.Injective f
  · by_cases hg : Function.Injective g
    · let e : Equiv.Perm k := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
      have hsub : A.submatrix f g = (A.submatrix id g).submatrix e id := by
        ext i j
        rfl
      rw [hsub, det_permute]
      exact (minorGcd_dvd A ⟨g, hg⟩).mul_left _
    · obtain ⟨j₁, j₂, hgeq, hne⟩ := Function.not_injective_iff.mp hg
      rw [det_zero_of_column_eq hne (fun i ↦ by simp [hgeq])]
      exact dvd_zero _
  · obtain ⟨i₁, i₂, hfeq, hne⟩ := Function.not_injective_iff.mp hf
    rw [det_zero_of_row_eq hne (by ext j; simp [hfeq])]
    exact dvd_zero _

/-- Right multiplication preserves divisibility of the maximal-minor greatest common divisor:
`A.minorGcd ∣ (A * B).minorGcd`. -/
theorem minorGcd_dvd_mul_right [CommRing R] [NormalizedGCDMonoid R]
    (A : Matrix k m R) (B : Matrix m n R) :
    A.minorGcd ∣ (A * B).minorGcd := by
  rw [dvd_minorGcd_iff]
  intro e
  have h1 : (1 : Matrix k k R) * A * B = A * B := by simp
  rw [← h1]
  exact dvd_det_submatrix_mul_mul (minorGcd_dvd_det_submatrix_any A) 1 B id e

/-- Right multiplication by an invertible matrix does not change the maximal-minor gcd. -/
@[simp]
theorem minorGcd_mul_unit [DecidableEq m] [CommRing R] [NormalizedGCDMonoid R]
    (A : Matrix k m R) (V : GL m R) :
    minorGcd (A * (V : Matrix m m R)) = A.minorGcd := by
  refine dvd_antisymm_of_normalize_eq (normalize_minorGcd _) (normalize_minorGcd _) ?_
    (minorGcd_dvd_mul_right A (V : Matrix m m R))
  have h := minorGcd_dvd_mul_right (A * (V : Matrix m m R)) (↑V⁻¹ : Matrix m m R)
  simpa [Matrix.mul_assoc] using h

/-- Two-sided multiplication by invertible matrices does not change the maximal-minor gcd. -/
theorem minorGcd_unit_mul_unit [DecidableEq m] [CommRing R] [NormalizedGCDMonoid R]
    (U : GL k R) (A : Matrix k m R) (V : GL m R) :
    minorGcd ((U : Matrix k k R) * A * (V : Matrix m m R)) = A.minorGcd := by
  rw [minorGcd_mul_unit, minorGcd_unit_mul]

private lemma abs_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    |∏ i ∈ s, f i| = ∏ i ∈ s, |f i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, abs_mul, ih]

/-- When `k ≤ m`, the maximal-minor gcd of `rectDiagonal k m d` over `ℤ` equals the product of the
absolute values of the diagonal entries. -/
theorem minorGcd_rectDiagonal_eq_prod_abs {k m : ℕ} (hkm : k ≤ m) (d : Fin k → ℤ) :
    (rectDiagonal k m d).minorGcd = ∏ i : Fin k, |d i| := by
  have hprod_nonneg : 0 ≤ ∏ i : Fin k, |d i| := Finset.prod_nonneg fun i _ ↦ abs_nonneg (d i)
  refine Int.dvd_antisymm (minorGcd_nonneg _) hprod_nonneg ?_ ?_
  · have hsub : (rectDiagonal k m d).submatrix id (Fin.castLE hkm) = diagonal d := by
      ext i j
      by_cases h : i = j
      · subst h
        simp [rectDiagonal_apply_same]
      · simp only [submatrix_apply, id_eq, diagonal_apply_ne d h]
        exact rectDiagonal_apply_ne k m d (Fin.val_ne_of_ne h)
    have hdvd : (rectDiagonal k m d).minorGcd ∣ ∏ i : Fin k, d i := by
      have h0 := minorGcd_dvd (rectDiagonal k m d) (Fin.castLEEmb hkm)
      change (rectDiagonal k m d).minorGcd ∣
        ((rectDiagonal k m d).submatrix id (Fin.castLE hkm)).det at h0
      rwa [hsub, det_diagonal] at h0
    rw [← abs_finset_prod]
    rcases abs_choice (∏ i : Fin k, d i) with h | h
    · rwa [h]
    · rw [h]
      exact hdvd.neg_right
  · rw [dvd_minorGcd_iff]
    intro e
    by_cases hall : ∀ j : Fin k, (e j : ℕ) < k
    · let f : Fin k → Fin k := fun j ↦ ⟨e j, hall j⟩
      have hf : Function.Injective f := fun j₁ j₂ h ↦
        e.injective (Fin.ext (by simpa [f, Fin.ext_iff] using h))
      let σ : Equiv.Perm (Fin k) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
      have hsub : (rectDiagonal k m d).submatrix id e = (diagonal d).submatrix id σ := by
        ext i j
        simp only [submatrix_apply, id_eq]
        by_cases h : (i : ℕ) = (e j : ℕ)
        · have hiσ : i = σ j := Fin.ext h
          rw [rectDiagonal_apply_same k m d i (e j) h i.isLt, hiσ, diagonal_apply_eq]
        · have hiσ : i ≠ σ j := fun heq ↦ h (Fin.ext_iff.mp heq)
          rw [rectDiagonal_apply_ne k m d h, diagonal_apply_ne d hiσ]
      rw [hsub, ← det_transpose, transpose_submatrix, diagonal_transpose, det_permute,
        det_diagonal, ← abs_finset_prod]
      exact (abs_dvd_self _).mul_left _
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      have hcol : ∀ i : Fin k, ((rectDiagonal k m d).submatrix id e) i j = 0 := fun i ↦ by
        simp only [submatrix_apply, id_eq]
        exact rectDiagonal_apply_ne k m d (by omega)
      rw [det_eq_zero_of_column_eq_zero j hcol]
      exact dvd_zero _

/-- When `k ≤ m` and every diagonal entry of `d : Fin k → ℤ` is nonnegative, the maximal-minor
gcd of `rectDiagonal k m d` equals `∏ i, d i`. -/
theorem minorGcd_rectDiagonal_eq_prod {k m : ℕ} (hkm : k ≤ m) {d : Fin k → ℤ}
    (hd : ∀ i, 0 ≤ d i) :
    (rectDiagonal k m d).minorGcd = ∏ i : Fin k, d i := by
  rw [minorGcd_rectDiagonal_eq_prod_abs hkm d]
  exact Finset.prod_congr rfl fun i _ ↦ abs_of_nonneg (hd i)

/-- When `k ≤ m`, the `k × m` rectangular identity `rectDiagonal k m 1` over `ℤ` has maximal-minor
gcd equal to `1`. -/
theorem minorGcd_rectDiagonal_ones {k m : ℕ} (hkm : k ≤ m) :
    (rectDiagonal k m (fun _ : Fin k ↦ (1 : ℤ))).minorGcd = 1 := by
  rw [minorGcd_rectDiagonal_eq_prod hkm (fun _ ↦ zero_le_one), Finset.prod_const_one]

/-- When `r < k`, the last rows of `rectDiagonal k m d` vanish, so its maximal-minor gcd is `0`. -/
theorem minorGcd_rectDiagonal_of_lt {k m r : ℕ} {R : Type*} [CommRing R] [NormalizedGCDMonoid R]
    (hrk : r < k) (d : Fin r → R) :
    (rectDiagonal k m d).minorGcd = 0 := by
  rw [minorGcd_eq_zero_iff]
  intro e
  refine det_eq_zero_of_row_eq_zero ⟨r, hrk⟩ fun j ↦ ?_
  simp only [submatrix_apply, id_eq]
  exact rectDiagonal_apply_of_ge k m d le_rfl

end MinorGcd

/-! ### Rectangular diagonalization over a PID and rectangular integer Smith normal form -/

section RectSmithNormalForm

/-- **Rectangular unimodular diagonalization over a PID.** Every `k × m` matrix `A` over a
principal ideal domain `R` is equivalent under `GL_k(R) × GL_m(R)` to `rectDiagonal k m a` for
some `r ≤ min k m` and nonzero diagonal entries `a : Fin r → R`. -/
theorem exists_mul_mul_eq_rectDiagonal {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {k m : ℕ} (A : Matrix (Fin k) (Fin m) R) :
    ∃ (r : ℕ) (_ : r ≤ k) (_ : r ≤ m) (U : GL (Fin k) R) (V : GL (Fin m) R)
      (a : Fin r → R),
      (∀ i : Fin r, a i ≠ 0) ∧
      (U : Matrix (Fin k) (Fin k) R) * A * (V : Matrix (Fin m) (Fin m) R) =
        rectDiagonal k m a := by
  classical
  let f : (Fin m → R) →ₗ[R] (Fin k → R) := A.mulVecLin
  let eK := Pi.basisFun R (Fin k)
  let eM := Pi.basisFun R (Fin m)
  obtain ⟨r, snf⟩ := (LinearMap.range f).smithNormalForm eK
  have hrk : r ≤ k := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective snf.f snf.f.injective
  have ha_ne : ∀ i : Fin r, snf.a i ≠ 0 := by
    intro i hi
    apply snf.bN.ne_zero i
    exact Subtype.ext (by simpa [hi] using snf.snf i)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (Fin.castLE hrk) snf.f (Fin.castLE_injective hrk) snf.f.injective
  let bK : Module.Basis (Fin k) R (Fin k → R) := snf.bM.reindex σ.symm
  have hbK (j : Fin r) : bK (Fin.castLE hrk j) = snf.bM (snf.f j) := by
    simp [bK, hσ]
  let K := LinearMap.ker f.rangeRestrict
  obtain ⟨t, bKer⟩ := K.basisOfPid eM
  have hsurj : Function.Surjective f.rangeRestrict :=
    LinearMap.range_eq_top.mp f.range_rangeRestrict
  let lift : Fin r → (Fin m → R) := fun j ↦ Function.surjInv hsurj (snf.bN j)
  have hlift : ∀ j : Fin r, f.rangeRestrict (lift j) = snf.bN j :=
    fun j ↦ Function.surjInv_eq hsurj (snf.bN j)
  let bM_sum : Module.Basis (Fin t ⊕ Fin r) R (Fin m → R) :=
    Module.Basis.ofExactLift K.injective_subtype
      (LinearMap.exact_subtype_ker_map f.rangeRestrict) bKer snf.bN lift hlift
  have hcard : r + t = m := by
    have hc := Fintype.card_congr (bM_sum.indexEquiv eM)
    simp only [Fintype.card_sum, Fintype.card_fin] at hc
    omega
  have hrm : r ≤ m := by omega
  let eIdx : Fin t ⊕ Fin r ≃ Fin m :=
    (Equiv.sumComm (Fin t) (Fin r)).trans (finSumFinEquiv.trans (finCongr hcard))
  let bM : Module.Basis (Fin m) R (Fin m → R) := bM_sum.reindex eIdx
  have heIdx_inr (j : Fin r) : eIdx (Sum.inr j) = Fin.castLE hrm j := by
    ext
    simp [eIdx]
  have heIdx_inl (i : Fin t) : eIdx (Sum.inl i) = ⟨r + i, by omega⟩ := by
    ext
    simp [eIdx]
  have hbM_lt (j : Fin m) (hj : (j : ℕ) < r) :
      f (bM j) = snf.a ⟨j, hj⟩ • bK (Fin.castLE hrk ⟨j, hj⟩) := by
    have hj_eq : j = eIdx (Sum.inr ⟨j, hj⟩) := by
      rw [heIdx_inr]
      rfl
    have hval : bM j = lift ⟨j, hj⟩ := by
      conv_lhs => rw [hj_eq]
      simp [bM, bM_sum]
    rw [hval, hbK]
    exact (congrArg Subtype.val (hlift ⟨j, hj⟩)).trans (snf.snf ⟨j, hj⟩)
  have hbM_ge (j : Fin m) (hj : r ≤ (j : ℕ)) : f (bM j) = 0 := by
    have hj_eq : j = eIdx (Sum.inl ⟨(j : ℕ) - r, by omega⟩) := by
      rw [heIdx_inl]
      ext
      dsimp
      omega
    have hval : bM j = (bKer ⟨(j : ℕ) - r, by omega⟩ : Fin m → R) := by
      conv_lhs => rw [hj_eq]
      simp [bM, bM_sum]
    rw [hval]
    exact congrArg Subtype.val (bKer ⟨(j : ℕ) - r, by omega⟩).property
  have htoMat : LinearMap.toMatrix bM bK f = rectDiagonal k m snf.a := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    by_cases hj : (j : ℕ) < r
    · rw [hbM_lt j hj, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, bK.repr_self,
        Finsupp.single_apply]
      by_cases hij : (i : ℕ) = (j : ℕ)
      · have hi : (i : ℕ) < r := hij ▸ hj
        have hfin : i = Fin.castLE hrk ⟨j, hj⟩ := Fin.ext hij
        rw [ite_eq_left hfin, mul_one, rectDiagonal_apply_same k m snf.a i j hij hi]
        congr 1
        exact Fin.ext hij.symm
      · have hfin : i ≠ Fin.castLE hrk ⟨j, hj⟩ := fun h ↦ hij (Fin.ext_iff.mp h)
        rw [ite_eq_right hfin, mul_zero, rectDiagonal_apply_ne k m snf.a hij]
    · have hge : r ≤ (j : ℕ) := Nat.le_of_not_lt hj
      rw [hbM_ge j hge, map_zero, FunLike.coe_zero, Pi.zero_apply]
      by_cases hij : (i : ℕ) = (j : ℕ)
      · rw [rectDiagonal_apply_of_ge k m snf.a (hij ▸ hge)]
      · rw [rectDiagonal_apply_ne k m snf.a hij]
  let U : GL (Fin k) R :=
    ⟨bK.toMatrix eK, eK.toMatrix bK,
      bK.toMatrix_mul_toMatrix_flip eK, eK.toMatrix_mul_toMatrix_flip bK⟩
  let V : GL (Fin m) R :=
    ⟨eM.toMatrix bM, bM.toMatrix eM,
      eM.toMatrix_mul_toMatrix_flip bM, bM.toMatrix_mul_toMatrix_flip eM⟩
  refine ⟨r, hrk, hrm, U, V, snf.a, ha_ne, ?_⟩
  have hA : LinearMap.toMatrix eM eK f = A := by
    ext i j
    simp [f, eM, eK]
  change bK.toMatrix eK * A * eM.toMatrix bM = rectDiagonal k m snf.a
  rw [← htoMat, ← basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix bM eM bK eK f, hA]

/-- Embed an `r × r` matrix into the top-left `r × r` block of an `n × n` matrix, placing the
identity on the complementary `(n - r) × (n - r)` diagonal block. -/
private def embedBlock {R : Type*} [Zero R] [One R] {r n : ℕ} (M : Matrix (Fin r) (Fin r) R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun (i j : Fin n) ↦
    if hi : (i : ℕ) < r then
      if hj : (j : ℕ) < r then M ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else
      if i = j then 1 else 0

private lemma embedBlock_one {R : Type*} [Zero R] [One R] {r n : ℕ} :
    embedBlock (n := n) (1 : Matrix (Fin r) (Fin r) R) = 1 := by
  ext i j
  by_cases hi : (i : ℕ) < r
  · by_cases hj : (j : ℕ) < r
    · simp [embedBlock, Matrix.one_apply, hi, hj, Fin.ext_iff]
    · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp [embedBlock, Matrix.one_apply, hi, hj, hij]
  · simp [embedBlock, Matrix.one_apply, hi]

private lemma sum_fin_eq_sum_castLE {M : Type*} [AddCommMonoid M] {r n : ℕ} (h : r ≤ n)
    (f : Fin n → M) (hf : ∀ t : Fin n, ¬ (t : ℕ) < r → f t = 0) :
    ∑ t : Fin n, f t = ∑ t : Fin r, f (Fin.castLE h t) := by
  refine Finset.sum_bij_ne_zero (fun t _ ht ↦ ⟨t, by_contra fun hge ↦ ht (hf t hge)⟩)
    (fun _ _ _ ↦ Finset.mem_univ _)
    (fun t₁ _ _ t₂ _ _ heq ↦ Fin.ext (by simpa [Fin.ext_iff] using heq))
    (fun t _ ht ↦ ⟨Fin.castLE h t, Finset.mem_univ _, ht, by ext; rfl⟩)
    (fun _ _ _ ↦ rfl)

private lemma embedBlock_mul {R : Type*} [Semiring R] {r n : ℕ} (h : r ≤ n)
    (M N : Matrix (Fin r) (Fin r) R) :
    embedBlock (n := n) (M * N) = embedBlock (n := n) M * embedBlock (n := n) N := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [embedBlock, of_apply]
  by_cases hi : (i : ℕ) < r
  · simp only [hi, dite_true]
    by_cases hj : (j : ℕ) < r
    · simp only [hj, dite_true, Matrix.mul_apply]
      rw [sum_fin_eq_sum_castLE h _ fun t ht ↦ by simp [ht]]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp [t.isLt]
    · simp only [hj, dite_false]
      exact (Finset.sum_eq_zero fun t _ ↦ by by_cases ht : (t : ℕ) < r <;> simp [ht]).symm
  · simp only [hi, dite_false]
    rw [Finset.sum_eq_single i (fun t _ hti ↦ by simp [hti.symm])
      (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))]
    simp [hi]

private def embedGL {R : Type*} [Semiring R] {r n : ℕ} (h : r ≤ n) (M : GL (Fin r) R) :
    GL (Fin n) R :=
  ⟨embedBlock (M : Matrix (Fin r) (Fin r) R), embedBlock (↑M⁻¹ : Matrix (Fin r) (Fin r) R),
    by rw [← embedBlock_mul h, Units.mul_inv, embedBlock_one],
    by rw [← embedBlock_mul h, Units.inv_mul, embedBlock_one]⟩

private lemma embedBlock_mul_rectDiagonal_mul_embedBlock {R : Type*} [Semiring R]
    {r k m : ℕ} (hrk : r ≤ k) (hrm : r ≤ m) (U V : Matrix (Fin r) (Fin r) R)
    (a d : Fin r → R) (hUV : U * diagonal a * V = diagonal d) :
    embedBlock (n := k) U * rectDiagonal k m a * embedBlock (n := m) V = rectDiagonal k m d := by
  have hleft (i : Fin k) (t : Fin m) :
      (embedBlock (n := k) U * rectDiagonal k m a) i t =
        if h : (i : ℕ) < r ∧ (t : ℕ) < r then (U * diagonal a) ⟨i, h.1⟩ ⟨t, h.2⟩ else 0 := by
    rw [Matrix.mul_apply]
    split_ifs with h
    · rw [Finset.sum_eq_single (⟨t, lt_of_lt_of_le h.2 hrk⟩ : Fin k)]
      · simp [embedBlock, h.1, h.2, mul_diagonal, rectDiagonal_apply_same]
      · intro s _ hs
        rw [rectDiagonal_apply_ne k m a (fun heq ↦ hs (Fin.ext heq)), mul_zero]
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
    · refine Finset.sum_eq_zero fun s _ ↦ ?_
      by_cases hst : (s : ℕ) = (t : ℕ)
      · by_cases hs : (s : ℕ) < r
        · have hi_ge : ¬ (i : ℕ) < r := fun hi ↦ h ⟨hi, hst ▸ hs⟩
          simp [embedBlock, hi_ge, show i ≠ s from fun heq ↦ hi_ge (heq ▸ hs)]
        · rw [rectDiagonal_apply_of_ge k m a (Nat.le_of_not_lt hs), mul_zero]
      · rw [rectDiagonal_apply_ne k m a hst, mul_zero]
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [hleft]
  by_cases hi : (i : ℕ) < r
  · by_cases hj : (j : ℕ) < r
    · rw [sum_fin_eq_sum_castLE hrm _ fun t ht ↦ by simp [hi, ht]]
      have hsum : (∑ t : Fin r, (if h : (i : ℕ) < r ∧ (Fin.castLE hrm t : ℕ) < r then
          (U * diagonal a) ⟨i, h.1⟩ ⟨Fin.castLE hrm t, h.2⟩ else 0) *
          embedBlock (n := m) V (Fin.castLE hrm t) j) = (U * diagonal a * V) ⟨i, hi⟩ ⟨j, hj⟩ := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp [embedBlock, hi, hj, t.isLt]
      rw [hsum, hUV, diagonal_apply]
      by_cases hij : (i : ℕ) = (j : ℕ)
      · rw [ite_eq_left (Fin.ext hij : (⟨i, hi⟩ : Fin r) = ⟨j, hj⟩),
          rectDiagonal_apply_same k m d i j hij hi]
      · rw [ite_eq_right (fun h ↦ hij (Fin.ext_iff.mp h) : (⟨i, hi⟩ : Fin r) ≠ ⟨j, hj⟩),
          rectDiagonal_apply_ne k m d hij]
    · rw [rectDiagonal_apply_ne k m d (by omega)]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      by_cases ht : (t : ℕ) < r <;> simp [embedBlock, hi, hj, ht]
  · rw [rectDiagonal_apply_of_ge k m d (Nat.le_of_not_lt hi)]
    exact Finset.sum_eq_zero fun t _ ↦ by simp [hi]

/-- **General rectangular integer Smith normal form.** For any `k, m : ℕ` and any integer matrix
`A : Matrix (Fin k) (Fin m) ℤ` (of arbitrary rank), there exist `r ≤ k`, `r ≤ m`, unimodular
matrices `U : GL (Fin k) ℤ` and `V : GL (Fin m) ℤ`, and positive invariant factors `d : Fin r → ℤ`
forming a divisibility chain `i ≤ j → d i ∣ d j` such that `U * A * V = rectDiagonal k m d`. -/
theorem exists_rect_smith_normal_form {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) :
    ∃ (r : ℕ) (_ : r ≤ k) (_ : r ≤ m) (U : GL (Fin k) ℤ) (V : GL (Fin m) ℤ)
      (d : Fin r → ℤ),
      (∀ i : Fin r, 0 < d i) ∧
      (∀ i j : Fin r, i ≤ j → d i ∣ d j) ∧
      (U : Matrix (Fin k) (Fin k) ℤ) * A * (V : Matrix (Fin m) (Fin m) ℤ) =
        rectDiagonal k m d := by
  obtain ⟨r, hrk, hrm, U₀, V₀, a, ha_ne, hdiag⟩ := exists_mul_mul_eq_rectDiagonal A
  have hdet : (diagonal a).det ≠ 0 := by
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ ha_ne i
  obtain ⟨U₁, V₁, d, hd_pos, hd_dvd, hSNF⟩ :=
    exists_smith_normal_form_of_det_ne_zero (diagonal a) hdet
  refine ⟨r, hrk, hrm, embedGL hrk U₁ * U₀, V₀ * embedGL hrm V₁, d, hd_pos,
    fun i j hij ↦ hd_dvd hij, ?_⟩
  simp only [Units.val_mul]
  calc
    (embedGL hrk U₁ : Matrix (Fin k) (Fin k) ℤ) * (U₀ : Matrix (Fin k) (Fin k) ℤ) * A *
        ((V₀ : Matrix (Fin m) (Fin m) ℤ) * (embedGL hrm V₁ : Matrix (Fin m) (Fin m) ℤ))
        = embedBlock (U₁ : Matrix (Fin r) (Fin r) ℤ) *
            ((U₀ : Matrix (Fin k) (Fin k) ℤ) * A * (V₀ : Matrix (Fin m) (Fin m) ℤ)) *
            embedBlock (V₁ : Matrix (Fin r) (Fin r) ℤ) := by
          simp only [Matrix.mul_assoc, embedGL]
    _ = embedBlock (U₁ : Matrix (Fin r) (Fin r) ℤ) * rectDiagonal k m a *
          embedBlock (V₁ : Matrix (Fin r) (Fin r) ℤ) := by rw [hdiag]
    _ = rectDiagonal k m d :=
        embedBlock_mul_rectDiagonal_mul_embedBlock hrk hrm _ _ a d hSNF

/-- When a `k × m` integer matrix (`k ≤ m`) has full-row-rank rectangular Smith normal form
`U * A * V = rectDiagonal k m d` with nonnegative `d : Fin k → ℤ`, its maximal-minor gcd equals
the product of the invariant factors `∏ i, d i`. -/
theorem minorGcd_eq_prod_of_rect_smith_normal_form {k m : ℕ} (hkm : k ≤ m)
    {A : Matrix (Fin k) (Fin m) ℤ} {U : GL (Fin k) ℤ} {V : GL (Fin m) ℤ} {d : Fin k → ℤ}
    (hd : ∀ i : Fin k, 0 ≤ d i)
    (hSNF : (U : Matrix (Fin k) (Fin k) ℤ) * A * (V : Matrix (Fin m) (Fin m) ℤ) =
      rectDiagonal k m d) :
    A.minorGcd = ∏ i : Fin k, d i := by
  rw [← minorGcd_unit_mul_unit U A V, hSNF, minorGcd_rectDiagonal_eq_prod hkm hd]

end RectSmithNormalForm

/-! ### Primitive row reduction (`minorGcd = 1`) and solution transfer -/

section PrimitiveRowReduction

private lemma exists_factorization_of_rect_snf {k m r : ℕ} (hrk : r ≤ k) (hrm : r ≤ m)
    {A : Matrix (Fin k) (Fin m) ℤ} {U : GL (Fin k) ℤ} {V : GL (Fin m) ℤ} {d : Fin r → ℤ}
    (hd_pos : ∀ i : Fin r, 0 < d i)
    (hSNF : (U : Matrix (Fin k) (Fin k) ℤ) * A * (V : Matrix (Fin m) (Fin m) ℤ) =
      rectDiagonal k m d) :
    ∃ (B : Matrix (Fin k) (Fin r) ℤ) (A' : Matrix (Fin r) (Fin m) ℤ),
      A'.minorGcd = 1 ∧ A = B * A' ∧ ∀ c : Fin m → ℤ, A'.mulVec c = 0 ↔ A.mulVec c = 0 := by
  let B : Matrix (Fin k) (Fin r) ℤ :=
    (↑U⁻¹ : Matrix (Fin k) (Fin k) ℤ) * rectDiagonal k r d
  let A' : Matrix (Fin r) (Fin m) ℤ :=
    rectDiagonal r m (fun _ : Fin r ↦ (1 : ℤ)) * (↑V⁻¹ : Matrix (Fin m) (Fin m) ℤ)
  have hgcd : A'.minorGcd = 1 := by
    rw [minorGcd_mul_unit, minorGcd_rectDiagonal_ones hrm]
  have hfac : A = B * A' := by
    have hA : A = (↑U⁻¹ : Matrix (Fin k) (Fin k) ℤ) * rectDiagonal k m d *
        (↑V⁻¹ : Matrix (Fin m) (Fin m) ℤ) :=
      ((U.inv_mul_mul_inv_eq_iff_mul_mul_eq V).mpr hSNF).symm
    have hprod : rectDiagonal k r d * rectDiagonal r m (fun _ : Fin r ↦ (1 : ℤ)) =
        rectDiagonal k m d := by
      simpa using rectDiagonal_mul_rectDiagonal k r m d (fun _ ↦ 1)
    calc
      A = (↑U⁻¹ : Matrix (Fin k) (Fin k) ℤ) * rectDiagonal k m d *
            (↑V⁻¹ : Matrix (Fin m) (Fin m) ℤ) := hA
      _ = (↑U⁻¹ : Matrix (Fin k) (Fin k) ℤ) *
            (rectDiagonal k r d * rectDiagonal r m (fun _ : Fin r ↦ (1 : ℤ))) *
            (↑V⁻¹ : Matrix (Fin m) (Fin m) ℤ) := by rw [hprod]
      _ = B * A' := by simp only [B, A', Matrix.mul_assoc]
  refine ⟨B, A', hgcd, hfac, fun c ↦ ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩⟩
  · rw [hfac, ← mulVec_mulVec, hc, mulVec_zero]
  · let w : Fin m → ℤ := (↑V⁻¹ : Matrix (Fin m) (Fin m) ℤ) *ᵥ c
    have hdw : rectDiagonal k m d *ᵥ w = 0 := by
      rw [← hSNF]
      calc
        ((U : Matrix (Fin k) (Fin k) ℤ) * A * (V : Matrix (Fin m) (Fin m) ℤ)) *ᵥ w
            = (U : Matrix (Fin k) (Fin k) ℤ) *ᵥ
                (A *ᵥ (((V : Matrix (Fin m) (Fin m) ℤ) *
                  (↑V⁻¹ : Matrix (Fin m) (Fin m) ℤ)) *ᵥ c)) := by
              simp [w, Matrix.mul_assoc, mulVec_mulVec]
        _ = (U : Matrix (Fin k) (Fin k) ℤ) *ᵥ (A *ᵥ c) := by simp
        _ = 0 := by rw [hc, mulVec_zero]
    ext i
    have hA'_i : (A' *ᵥ c) i = w (Fin.castLE hrm i) := by
      rw [show A' *ᵥ c = rectDiagonal r m (fun _ : Fin r ↦ (1 : ℤ)) *ᵥ w by
        simp [A', w, mulVec_mulVec]]
      rw [rectDiagonal_mulVec_apply, dite_eq_left ⟨i.isLt, lt_of_lt_of_le i.isLt hrm⟩, one_mul]
      rfl
    have hdw_i : d i * w (Fin.castLE hrm i) = 0 := by
      have hi := congrFun hdw (Fin.castLE hrk i)
      rw [rectDiagonal_mulVec_apply, dite_eq_left ⟨i.isLt, lt_of_lt_of_le i.isLt hrm⟩] at hi
      exact hi
    rw [hA'_i, Pi.zero_apply]
    exact (mul_eq_zero.mp hdw_i).resolve_left (hd_pos i).ne'

/-- **Primitive row reduction of an arbitrary integer matrix.** Every `k × m` integer matrix `A`
factors as `A = B * A'` through an `r × m` integer matrix `A'` (`r ≤ min k m`) with
`A'.minorGcd = 1` and the exact same right integer kernel `A' *ᵥ c = 0 ↔ A *ᵥ c = 0`. -/
theorem exists_minorGcd_eq_one_factorization {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) :
    ∃ (r : ℕ) (_ : r ≤ k) (_ : r ≤ m) (B : Matrix (Fin k) (Fin r) ℤ)
      (A' : Matrix (Fin r) (Fin m) ℤ),
      A'.minorGcd = 1 ∧ A = B * A' ∧ ∀ c : Fin m → ℤ, A'.mulVec c = 0 ↔ A.mulVec c = 0 := by
  obtain ⟨r, hrk, hrm, U, V, d, hd_pos, _, hSNF⟩ := exists_rect_smith_normal_form A
  obtain ⟨B, A', hgcd, hfac, hker⟩ := exists_factorization_of_rect_snf hrk hrm hd_pos hSNF
  exact ⟨r, hrk, hrm, B, A', hgcd, hfac, hker⟩

/-- **Solution transfer under left matrix factorization.** If `A = B * A'` over a semiring `R` and
`x : μ → G` is a solution of the linear system `∑ j, A' t j • x j = 0` in any `R`-module `G`
(in particular any abelian group when `R = ℤ`), then `x` also satisfies `∑ j, A i j • x j = 0`. -/
theorem mulVec_group_eq_zero_of_mul_left {κ ρ μ R G : Type*} [Fintype ρ] [Fintype μ]
    [Semiring R] [AddCommMonoid G] [Module R G] {A : Matrix κ μ R} {B : Matrix κ ρ R}
    {A' : Matrix ρ μ R} (h : A = B * A') {x : μ → G}
    (hx : ∀ t : ρ, ∑ j : μ, A' t j • x j = 0) (i : κ) :
    ∑ j : μ, A i j • x j = 0 := by
  subst h
  calc
    ∑ j : μ, (B * A') i j • x j
        = ∑ j : μ, ∑ t : ρ, (B i t * A' t j) • x j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.mul_apply, Finset.sum_smul]
    _ = ∑ t : ρ, B i t • ∑ j : μ, A' t j • x j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_smul]
    _ = 0 := by simp [hx]

/-- **Same-shape primitive row reduction for full-row-rank integer matrices.** If the rows of
`A : Matrix (Fin k) (Fin m) ℤ` are linearly independent over `ℤ`, then `A` factors as `A = B * A'`
with square `B : Matrix (Fin k) (Fin k) ℤ` and same-shape `A' : Matrix (Fin k) (Fin m) ℤ`
satisfying `A'.minorGcd = 1` and `A' *ᵥ c = 0 ↔ A *ᵥ c = 0`. -/
theorem exists_same_shape_minorGcd_eq_one_of_linearIndependent_row {k m : ℕ}
    {A : Matrix (Fin k) (Fin m) ℤ} (hA : LinearIndependent ℤ A.row) :
    ∃ (B : Matrix (Fin k) (Fin k) ℤ) (A' : Matrix (Fin k) (Fin m) ℤ),
      A'.minorGcd = 1 ∧ A = B * A' ∧ ∀ c : Fin m → ℤ, A'.mulVec c = 0 ↔ A.mulVec c = 0 := by
  obtain ⟨r, hrk, hrm, U, V, d, hd_pos, _, hSNF⟩ := exists_rect_smith_normal_form A
  have hr_eq : r = k := by
    by_contra hne
    have hlt : r < k := lt_of_le_of_ne hrk hne
    have hzero : A.minorGcd = 0 := by
      rw [← minorGcd_unit_mul_unit U A V, hSNF, minorGcd_rectDiagonal_of_lt hlt d]
    exact minorGcd_ne_zero_iff.mpr hA hzero
  subst hr_eq
  exact exists_factorization_of_rect_snf hrk hrm hd_pos hSNF

end PrimitiveRowReduction

/-! ### Concrete non-vacuity and rank-regime witnesses -/

section Witnesses

/-- Full-row-rank `2 × 3` witness: `A = ![![2, 0, 2], ![0, 6, 0]]` has `minorGcd = 12` and
factors as `diagonal ![2, 6] * A'` with `A' = ![![1, 0, 1], ![0, 1, 0]]` satisfying
`A'.minorGcd = 1` and identical integer right kernel. -/
theorem rect_smith_normal_form_witness_two_by_three :
    let A : Matrix (Fin 2) (Fin 3) ℤ := Matrix.of ![![2, 0, 2], ![0, 6, 0]]
    let A' : Matrix (Fin 2) (Fin 3) ℤ := Matrix.of ![![1, 0, 1], ![0, 1, 0]]
    A.minorGcd = 12 ∧ A'.minorGcd = 1 ∧ A = diagonal ![(2 : ℤ), 6] * A' ∧
      ∀ c : Fin 3 → ℤ, A'.mulVec c = 0 ↔ A.mulVec c = 0 := by
  intro A A'
  have hfac : A = diagonal ![(2 : ℤ), 6] * A' := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hA'_gcd : A'.minorGcd = 1 := by
    refine Int.eq_one_of_dvd_one (minorGcd_nonneg A') ?_
    let e : Fin 2 ↪ Fin 3 := ⟨![0, 1], by decide⟩
    have hdet : (A'.submatrix id e).det = 1 := by
      rw [det_fin_two]
      decide
    exact hdet ▸ minorGcd_dvd A' e
  have hA_gcd : A.minorGcd = 12 := by
    rw [hfac, minorGcd_mul_left, hA'_gcd, mul_one, det_diagonal, Fin.prod_univ_two]
    decide
  have hker : ∀ c : Fin 3 → ℤ, A'.mulVec c = 0 ↔ A.mulVec c = 0 := by
    intro c
    constructor <;> intro hc
    · rw [hfac, ← mulVec_mulVec, hc, mulVec_zero]
    · have h0 : 2 * c 0 + 2 * c 2 = 0 := by
        simpa [A, mulVec, dotProduct, Fin.sum_univ_three] using congrFun hc 0
      have h1 : 6 * c 1 = 0 := by
        simpa [A, mulVec, dotProduct, Fin.sum_univ_three] using congrFun hc 1
      ext i
      fin_cases i
      · simpa [A', mulVec, dotProduct, Fin.sum_univ_three] using (by omega : c 0 + c 2 = 0)
      · simpa [A', mulVec, dotProduct, Fin.sum_univ_three] using (by omega : c 1 = 0)
  exact ⟨hA_gcd, hA'_gcd, hfac, hker⟩

/-- Rank-deficient `2 × 2` witness: `A = ![![2, 2], ![2, 2]]` has `minorGcd = 0` and admits a
rank-`1` primitive factorization `A = B * A'` with `B = ![![2], ![2]]` and `A' = ![![1, 1]]`
satisfying `A'.minorGcd = 1` and identical integer right kernel. -/
theorem rect_smith_normal_form_witness_rank_deficient_two_by_two :
    let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![2, 2], ![2, 2]]
    let B : Matrix (Fin 2) (Fin 1) ℤ := Matrix.of ![![2], ![2]]
    let A' : Matrix (Fin 1) (Fin 2) ℤ := Matrix.of ![![1, 1]]
    A.minorGcd = 0 ∧ A'.minorGcd = 1 ∧ A = B * A' ∧
      ∀ c : Fin 2 → ℤ, A'.mulVec c = 0 ↔ A.mulVec c = 0 := by
  intro A B A'
  have hfac : A = B * A' := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hA_gcd : A.minorGcd = 0 := by
    rw [minorGcd_eq_zero_iff]
    intro e
    have hrow : (A.submatrix id e) 0 = (A.submatrix id e) 1 := by
      ext j
      simp only [submatrix_apply, id_eq]
      generalize e j = k
      fin_cases k <;> rfl
    exact det_zero_of_row_eq (by decide : (0 : Fin 2) ≠ 1) hrow
  have hA'_gcd : A'.minorGcd = 1 := by
    refine Int.eq_one_of_dvd_one (minorGcd_nonneg A') ?_
    let e : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩
    have hdet : (A'.submatrix id e).det = 1 := by
      rw [det_unique]
      rfl
    exact hdet ▸ minorGcd_dvd A' e
  have hker : ∀ c : Fin 2 → ℤ, A'.mulVec c = 0 ↔ A.mulVec c = 0 := by
    intro c
    constructor <;> intro hc
    · rw [hfac, ← mulVec_mulVec, hc, mulVec_zero]
    · have h0 : 2 * c 0 + 2 * c 1 = 0 := by
        simpa [A, mulVec, dotProduct, Fin.sum_univ_two] using congrFun hc 0
      ext i
      fin_cases i
      simpa [A', mulVec, dotProduct, Fin.sum_univ_two] using (by omega : c 0 + c 1 = 0)
  exact ⟨hA_gcd, hA'_gcd, hfac, hker⟩

end Witnesses

end Matrix

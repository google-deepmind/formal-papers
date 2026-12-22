module

public import PaperLib.Analysis.Matrix.ContinuumStrain
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.MvPolynomial.Symmetric.Eval
import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.LinearAlgebra.Matrix.Determinant.Rectangular

/-!
# Cauchy–Binet Minor Expansions and Gram Matrix Elementary Symmetric Invariants

This module develops the Cauchy–Binet determinant expansion for rectangular matrices over arbitrary
commutative rings (without requiring a linear order on index types), applies it to the principal
minors and full minor sums of the right Cauchy–Green Gram matrix `Jᵀ * J`, relates the elementary
symmetric polynomials of the eigenvalues of a real Hermitian matrix to its principal minors and
rectangular Gram minors, and proves sign-flip identities and middle-degree elementary symmetric
AM–GM inequalities with explicit sum-of-squares decompositions and equality characterizations.

## Main declarations

- `Matrix.finEquivOfCard`, `Matrix.rectMinor`, `Matrix.rectMinor_def`,
  `Matrix.rectMinor_of_not_card`, `Matrix.rectMinor_empty`, `Matrix.rectMinor_transpose`,
  `Matrix.rectMinor_self_eq_det_submatrix`, `Matrix.rectMinor_sq_eq_det_submatrix_sq`,
  `Matrix.rectMinor_mul_eq_det_submatrix`: canonical `k × k` subset minors and permutation
  invariance.
- `Matrix.det_mul_eq_sum_minors`, `Matrix.det_mul_transpose_eq_sum_minors`,
  `Matrix.transpose_mul_self_submatrix_det_eq_sum_minors`,
  `Matrix.rightCauchyGreen_submatrix_det_eq_sum_minors`,
  `Matrix.sum_principalMinors_rightCauchyGreen_eq_sum_sq_minors`,
  `Matrix.sum_sq_fullMinors_eq_factorial_sq_mul_sum_minors`,
  `Matrix.sum_sq_minors_eq_sum_sq_fullMinors_div`: Cauchy–Binet minor expansions for `A * B`,
  `Matrix.rightCauchyGreen J`, and full ordered tuple sums.
- `Matrix.IsHermitian.esymm_eigenvalues_eq_sum_principalMinors`,
  `Matrix.isHermitian_rightCauchyGreen`,
  `Matrix.esymm_eigenvalues_rightCauchyGreen_eq_sum_sq_minors`: Vieta identities expressing
  elementary symmetric polynomials of eigenvalues via principal and rectangular minors.
- `Matrix.esymm_update_neg`, `Matrix.sum_esymm_update_neg_even`: sign-flip identities for
  elementary symmetric polynomials.
- `Matrix.middle_esymm_sum_sq_decomposition`, `Matrix.middle_esymm_amgm`,
  `Matrix.middle_esymm_amgm_eq_iff`, `Matrix.middle_esymm_amgm_eq_iff_fin_two`: middle-degree
  elementary symmetric sum-of-squares decomposition, AM–GM inequality, and equality conditions.

## References

* Emir Syahreza Fadhilla, Bobby Eka Gunara, Ardian Nata Atmaja, *BPS Skyrmions of Generalized
  Skyrme Model In Higher Dimensions*, arXiv:2108.08694 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

open Finset

/-! ### Canonical Subset Minors and Injective-Tuple Combinatorics -/

section SubsetMinors

/-- Canonical enumeration `Fin k ≃ S` of a `k`-element finite subset `S : Finset α`, induced by
`Fintype.equivFinOfCardEq`. -/
@[expose] noncomputable def finEquivOfCard {α : Type*} {k : ℕ}
    (S : Finset α) (hS : S.card = k) : Fin k ≃ S :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS])).symm

/-- Canonical `k × k` minor determinant of `A : Matrix m n R` on row subset `T : Finset m` and
column subset `S : Finset n`, defined via `finEquivOfCard` when `#T = k` and `#S = k`, and `0`
otherwise. -/
@[expose] noncomputable def rectMinor {m n R : Type*} [CommRing R]
    (k : ℕ) (A : Matrix m n R) (T : Finset m) (S : Finset n) : R :=
  if h : T.card = k ∧ S.card = k then
    (A.submatrix (fun i ↦ (finEquivOfCard T h.1 i).val)
      (fun j ↦ (finEquivOfCard S h.2 j).val)).det
  else 0

/-- Definitional equation for `Matrix.rectMinor`. -/
theorem rectMinor_def {m n R : Type*} [CommRing R]
    (k : ℕ) (A : Matrix m n R) (T : Finset m) (S : Finset n) :
    rectMinor k A T S =
      if h : T.card = k ∧ S.card = k then
        (A.submatrix (fun i ↦ (finEquivOfCard T h.1 i).val)
          (fun j ↦ (finEquivOfCard S h.2 j).val)).det
      else 0 := rfl

/-- `rectMinor k A T S` vanishes when `T` or `S` does not have cardinality `k`. -/
@[simp]
theorem rectMinor_of_not_card {m n R : Type*} [CommRing R]
    (k : ℕ) (A : Matrix m n R) {T : Finset m} {S : Finset n}
    (h : ¬ (T.card = k ∧ S.card = k)) : rectMinor k A T S = 0 := by
  rw [rectMinor_def]; simp [h]

/-- The `0 × 0` minor on empty row and column subsets is `1`. -/
@[simp, grind =]
theorem rectMinor_empty {m n R : Type*} [CommRing R]
    (A : Matrix m n R) : rectMinor 0 A ∅ ∅ = 1 := by
  rw [rectMinor_def]; split_ifs with h
  · exact det_isEmpty
  · exact (h ⟨Finset.card_empty, Finset.card_empty⟩).elim

/-- Transposing `A` swaps the row and column subsets in `rectMinor`. -/
@[simp, grind =]
theorem rectMinor_transpose {m n R : Type*} [CommRing R]
    (k : ℕ) (A : Matrix m n R) (T : Finset m) (S : Finset n) :
    rectMinor k Aᵀ S T = rectMinor k A T S := by
  rw [rectMinor_def, rectMinor_def]; split_ifs with h1 h2 h2
  · rw [← transpose_submatrix, det_transpose]
  · exact (h2 ⟨h1.2, h1.1⟩).elim
  · exact (h1 ⟨h2.2, h2.1⟩).elim
  · rfl

/-- For a square matrix `M : Matrix n n R` and `#S = k`, `rectMinor k M S S` equals the
principal minor `(M.submatrix (Subtype.val : S → n) (Subtype.val : S → n)).det`. -/
theorem rectMinor_self_eq_det_submatrix {n R : Type*} [DecidableEq n] [CommRing R]
    {k : ℕ} (M : Matrix n n R) {S : Finset n} (hS : S.card = k) :
    rectMinor k M S S = (M.submatrix (Subtype.val : S → n) (Subtype.val : S → n)).det := by
  rw [rectMinor_def]; split_ifs with h
  · exact det_submatrix_equiv_self (finEquivOfCard S h.1)
      (M.submatrix (Subtype.val : S → n) (Subtype.val : S → n))
  · exact (h ⟨hS, hS⟩).elim

private lemma finEquivOfCard_coe_congr {α : Type*} {k : ℕ}
    {S₁ S₂ : Finset α} (h₁ : S₁.card = k) (h₂ : S₂.card = k) (h : S₁ = S₂) (i : Fin k) :
    (finEquivOfCard S₁ h₁ i).val = (finEquivOfCard S₂ h₂ i).val := by subst h; rfl

private lemma det_submatrix_perm_left_right {k : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin k) (Fin k) R) (σ τ : Equiv.Perm (Fin k)) :
    (M.submatrix σ τ).det = (Equiv.Perm.sign τ * Equiv.Perm.sign σ : ℤˣ) • M.det := by
  have h : M.submatrix σ τ = (M.submatrix σ id).submatrix id τ := rfl
  rw [h, det_permute', det_permute]; simp [Units.smul_def, mul_assoc]

private lemma units_smul_mul_units_smul {R : Type*} [CommRing R] (u : ℤˣ) (a b : R) :
    (u • a) * (u • b) = a * b := by
  rw [Units.smul_def, zsmul_eq_mul, Units.smul_def, zsmul_eq_mul]
  calc (((u : ℤ) : R) * a) * (((u : ℤ) : R) * b)
      = (((u ^ 2 : ℤˣ) : ℤ) : R) * (a * b) := by push_cast; ring
    _ = a * b := by rw [Int.units_sq]; simp

/-- The square `rectMinor k J T S ^ 2` is independent of the choice of equivalences `Fin k ≃ T`
and `Fin k ≃ S`. -/
theorem rectMinor_sq_eq_det_submatrix_sq {m n R : Type*} [CommRing R]
    {k : ℕ} (J : Matrix m n R) {T : Finset m} {S : Finset n}
    (hT : T.card = k) (hS : S.card = k) (eT : Fin k ≃ T) (eS : Fin k ≃ S) :
    rectMinor k J T S ^ 2 =
      (J.submatrix (fun i ↦ (eT i).val) (fun j ↦ (eS j).val)).det ^ 2 := by
  rw [rectMinor_def]; split_ifs with h
  · have hsub : J.submatrix (fun i ↦ (eT i).val) (fun j ↦ (eS j).val) =
        (J.submatrix (fun i ↦ (finEquivOfCard T h.1 i).val)
          (fun j ↦ (finEquivOfCard S h.2 j).val)).submatrix
          (eT.trans (finEquivOfCard T h.1).symm) (eS.trans (finEquivOfCard S h.2).symm) := by
      ext i j; simp
    rw [hsub, det_submatrix_perm_left_right, sq, sq, units_smul_mul_units_smul]
  · exact (h ⟨hT, hS⟩).elim

/-- For `A : Matrix (Fin k) m R`, `B : Matrix m (Fin k) R`, and `#S = k`, the product
`rectMinor k A Finset.univ S * rectMinor k B S Finset.univ` is independent of the choice of
equivalence `Fin k ≃ S`. -/
theorem rectMinor_mul_eq_det_submatrix {m R : Type*} [CommRing R]
    {k : ℕ} (A : Matrix (Fin k) m R) (B : Matrix m (Fin k) R) {S : Finset m}
    (hS : S.card = k) (e : Fin k ≃ S) :
    rectMinor k A Finset.univ S * rectMinor k B S Finset.univ =
      (A.submatrix id (fun j ↦ (e j).val)).det * (B.submatrix (fun i ↦ (e i).val) id).det := by
  have hu : (Finset.univ : Finset (Fin k)).card = k := by simp
  rw [rectMinor_def, rectMinor_def]; split_ifs with h1 h2 h2
  · set σ : Equiv.Perm (Fin k) :=
      (finEquivOfCard Finset.univ h1.1).trans (Equiv.subtypeUnivEquiv Finset.mem_univ)
    set τ : Equiv.Perm (Fin k) := e.trans (finEquivOfCard S h1.2).symm
    have hA : A.submatrix id (fun j ↦ (e j).val) =
        (A.submatrix (fun i ↦ (finEquivOfCard Finset.univ h1.1 i).val)
          (fun j ↦ (finEquivOfCard S h1.2 j).val)).submatrix σ.symm τ := by ext i j; simp [σ, τ]
    have hB : B.submatrix (fun i ↦ (e i).val) id =
        (B.submatrix (fun i ↦ (finEquivOfCard S h2.1 i).val)
          (fun j ↦ (finEquivOfCard Finset.univ h2.2 j).val)).submatrix τ σ.symm := by
      ext i j; simp [σ, τ]
    rw [hA, hB, det_submatrix_perm_left_right, det_submatrix_perm_left_right,
      mul_comm (Equiv.Perm.sign σ.symm), units_smul_mul_units_smul]
  · exact (h2 ⟨hS, hu⟩).elim
  · exact (h1 ⟨hu, hS⟩).elim
  · exact (h1 ⟨hu, hS⟩).elim

private noncomputable def injFunEquivPowersetCardProdPerm
    (α : Type*) [Fintype α] [DecidableEq α] (k : ℕ) :
    {f : Fin k → α // Function.Injective f} ≃
      ({S : Finset α // S ∈ (Finset.univ : Finset α).powersetCard k}) × Equiv.Perm (Fin k) where
  toFun f :=
    let S : Finset α := Finset.univ.image f.val
    have hcard : S.card = k := by
      rw [Finset.card_image_of_injective Finset.univ f.property, Finset.card_univ, Fintype.card_fin]
    have hg : Function.Bijective (fun i : Fin k ↦
        (⟨f.val i, Finset.mem_image_of_mem f.val (Finset.mem_univ i)⟩ : S)) :=
      (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun _ _ hij ↦ f.property (congrArg Subtype.val hij), by simp [hcard]⟩
    (⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩⟩,
      (Equiv.ofBijective _ hg).trans (finEquivOfCard S hcard).symm)
  invFun p :=
    have hcard : p.1.val.card = k := (Finset.mem_powersetCard.mp p.1.property).2
    ⟨fun i ↦ (finEquivOfCard p.1.val hcard (p.2 i)).val,
      Subtype.val_injective.comp ((finEquivOfCard p.1.val hcard).injective.comp p.2.injective)⟩
  left_inv f := by ext i; dsimp only; rw [Equiv.trans_apply, Equiv.apply_symm_apply]; rfl
  right_inv p := by
    rcases p with ⟨⟨S, hS⟩, σ⟩
    have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    set S' : Finset α := Finset.univ.image (fun i ↦ (finEquivOfCard S hcard (σ i)).val)
    have himg : S' = S := by
      ext x; simp only [S', Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (finEquivOfCard S hcard (σ i)).property,
        fun hx ↦ ⟨σ.symm ((finEquivOfCard S hcard).symm ⟨x, hx⟩), by simp⟩⟩
    refine Prod.ext (Subtype.ext himg) (Equiv.ext fun i ↦
      (finEquivOfCard S hcard).injective (Subtype.val_injective ?_))
    dsimp only; have hcard' : S'.card = k := himg ▸ hcard
    rw [finEquivOfCard_coe_congr hcard hcard' himg.symm]
    change (finEquivOfCard S' hcard' ((finEquivOfCard S' hcard').symm _)).val = _
    rw [Equiv.apply_symm_apply]; rfl

private lemma sum_subtype_of_not_eq_zero {α R : Type*} [Fintype α] [AddCommMonoid R]
    (p : α → Prop) [DecidablePred p] (f : α → R) (h0 : ∀ x, ¬ p x → f x = 0) :
    ∑ x : α, f x = ∑ x : {x : α // p x}, f x.val := by
  rw [← Fintype.sum_subtype_add_sum_subtype p f]
  simp [Finset.sum_eq_zero fun (x : {x : α // ¬ p x}) _ ↦ h0 x.val x.property]

private lemma sum_eq_factorial_mul_sum_powersetCard
    {α R : Type*} [Fintype α] [CommRing R] (k : ℕ)
    (F : (Fin k → α) → R) (h0 : ∀ f, ¬ Function.Injective f → F f = 0)
    (hperm : ∀ f (σ : Equiv.Perm (Fin k)), F (f ∘ σ) = F f) :
    ∑ f : Fin k → α, F f =
      (Nat.factorial k : R) *
        ∑ S : ({S : Finset α // S ∈ (Finset.univ : Finset α).powersetCard k}),
          F (fun i ↦ (finEquivOfCard S.val (Finset.mem_powersetCard.mp S.property).2 i).val) := by
  classical
  rw [sum_subtype_of_not_eq_zero Function.Injective F h0]
  let e := injFunEquivPowersetCardProdPerm α k
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hconst : ∀ σ : Equiv.Perm (Fin k), F (e.symm (S, σ)).val =
      F (fun i ↦ (finEquivOfCard S.val (Finset.mem_powersetCard.mp S.property).2 i).val) :=
    fun σ ↦ hperm (fun i ↦ (finEquivOfCard S.val (Finset.mem_powersetCard.mp S.property).2 i).val) σ
  simp [hconst, nsmul_eq_mul, Fintype.card_perm]

end SubsetMinors

/-! ### Cauchy–Binet Minor Expansions and Gram Matrix Minor Sums -/

section CauchyBinet

/-- **Cauchy–Binet determinant formula** over an arbitrary commutative ring `R` and finite index
type `m`: for `A : Matrix (Fin k) m R` and `B : Matrix m (Fin k) R`, `(A * B).det` equals the sum
over all `k`-element subsets `S ⊆ Finset.univ` of the product of the corresponding `k × k` minors of
`A` and `B`. -/
theorem det_mul_eq_sum_minors {k : ℕ} {m R : Type*} [Fintype m] [CommRing R]
    (A : Matrix (Fin k) m R) (B : Matrix m (Fin k) R) :
    (A * B).det =
      ∑ S ∈ (Finset.univ : Finset m).powersetCard k,
        rectMinor k A Finset.univ S * rectMinor k B S Finset.univ := by
  classical
  rw [det_mul_eq_sum_prod_mul_det_submatrix A B]
  have h0 : ∀ f : Fin k → m, ¬ Function.Injective f →
      (∏ i, A i (f i)) * (B.submatrix f id).det = 0 := fun f hf ↦ by
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hf
    rw [det_zero_of_row_eq hne (by ext c; simp [hij]), mul_zero]
  rw [sum_subtype_of_not_eq_zero Function.Injective _ h0]
  let e := injFunEquivPowersetCardProdPerm m k
  rw [← e.symm.sum_comp, Fintype.sum_prod_type,
    ← Finset.sum_coe_sort ((Finset.univ : Finset m).powersetCard k)]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hS : S.val.card = k := (Finset.mem_powersetCard.mp S.property).2
  set eS := finEquivOfCard S.val hS
  rw [rectMinor_mul_eq_det_submatrix A B hS eS]
  have hterm : ∀ σ : Equiv.Perm (Fin k),
      (∏ i, A i ((e.symm (S, σ)).val i)) * (B.submatrix (e.symm (S, σ)).val id).det =
        (Equiv.Perm.sign σ • ∏ i, A i (eS (σ i)).val) *
          (B.submatrix (fun i ↦ (eS i).val) id).det := fun σ ↦ by
    have hB : B.submatrix (fun i ↦ (eS (σ i)).val) id =
        (B.submatrix (fun i ↦ (eS i).val) id).submatrix σ id := rfl
    change (∏ i, A i (eS (σ i)).val) * (B.submatrix (fun i ↦ (eS (σ i)).val) id).det = _
    rw [hB, det_permute, Units.smul_def, zsmul_eq_mul]; ring
  simp_rw [hterm, ← Finset.sum_mul]
  congr 1
  rw [det_apply (A.submatrix id (fun j ↦ (eS j).val))]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin k)))
    (fun σ ↦ Equiv.Perm.sign σ • ∏ i, A i (eS (σ i)).val)
    (fun σ ↦ Equiv.Perm.sign σ • ∏ i, A (σ i) (eS i).val) fun σ ↦ ?_
  simp only [Equiv.inv_apply, Equiv.Perm.sign_inv]
  congr 1
  exact Fintype.prod_equiv σ (fun i ↦ A i (eS (σ i)).val)
    (fun j ↦ A (σ⁻¹ j) (eS j).val) fun i ↦ by simp

/-- Backwards-compatible alias for `Matrix.det_mul_eq_sum_minors`. -/
theorem det_mul_transpose_eq_sum_minors {k : ℕ} {m R : Type*} [Fintype m] [CommRing R]
    (A : Matrix (Fin k) m R) (B : Matrix m (Fin k) R) :
    (A * B).det =
      ∑ S ∈ (Finset.univ : Finset m).powersetCard k,
        rectMinor k A Finset.univ S * rectMinor k B S Finset.univ :=
  det_mul_eq_sum_minors A B

/-- **Cauchy–Binet principal minor formula for Gram matrices `Jᵀ * J`** over any commutative
ring `R`: for `J : Matrix m n R` and `S ∈ Finset.univ.powersetCard k`, the principal minor of
`Jᵀ * J` on `S` equals the sum of squared `k × k` minors `rectMinor k J T S ^ 2` over all
`k`-element row subsets `T`. -/
theorem transpose_mul_self_submatrix_det_eq_sum_minors {k : ℕ} {m n R : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [CommRing R]
    (J : Matrix m n R) {S : Finset n} (hS : S ∈ (Finset.univ : Finset n).powersetCard k) :
    ((Jᵀ * J).submatrix (Subtype.val : S → n) (Subtype.val : S → n)).det =
      ∑ T ∈ (Finset.univ : Finset m).powersetCard k, rectMinor k J T S ^ 2 := by
  classical
  have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
  set eS := finEquivOfCard S hScard
  set f : Fin k → n := fun i ↦ (eS i).val
  rw [← det_submatrix_equiv_self eS
    ((Jᵀ * J).submatrix (Subtype.val : S → n) (Subtype.val : S → n))]
  have hgram : ((Jᵀ * J).submatrix (Subtype.val : S → n) (Subtype.val : S → n)).submatrix eS eS =
      (J.submatrix id f)ᵀ * (J.submatrix id f) := by ext i j; simp [Matrix.mul_apply, f]
  rw [hgram, det_mul_eq_sum_minors (J.submatrix id f)ᵀ (J.submatrix id f)]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hTcard : T.card = k := (Finset.mem_powersetCard.mp hT).2
  set eT := finEquivOfCard T hTcard
  rw [rectMinor_mul_eq_det_submatrix (J.submatrix id f)ᵀ (J.submatrix id f) hTcard eT,
    rectMinor_sq_eq_det_submatrix_sq J hTcard hScard eT eS, ← det_transpose, sq]; rfl

/-- **Cauchy–Binet principal minor formula for the right Cauchy–Green tensor** `Jᵀ * J` over `ℝ`. -/
theorem rightCauchyGreen_submatrix_det_eq_sum_minors {k : ℕ} {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    (J : Matrix m n ℝ) {S : Finset n} (hS : S ∈ (Finset.univ : Finset n).powersetCard k) :
    ((Matrix.rightCauchyGreen J).submatrix (Subtype.val : S → n) (Subtype.val : S → n)).det =
      ∑ T ∈ (Finset.univ : Finset m).powersetCard k, rectMinor k J T S ^ 2 := by
  rw [rightCauchyGreen_def]
  exact transpose_mul_self_submatrix_det_eq_sum_minors J hS

/-- Sum of all `k × k` principal minors of `Matrix.rightCauchyGreen J` equals the sum of squares
of all `k × k` minors of `J`. -/
theorem sum_principalMinors_rightCauchyGreen_eq_sum_sq_minors {k : ℕ} {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] (J : Matrix m n ℝ) :
    ∑ S ∈ (Finset.univ : Finset n).powersetCard k,
        ((Matrix.rightCauchyGreen J).submatrix (Subtype.val : S → n) (Subtype.val : S → n)).det =
      ∑ S ∈ (Finset.univ : Finset n).powersetCard k,
        ∑ T ∈ (Finset.univ : Finset m).powersetCard k, rectMinor k J T S ^ 2 :=
  Finset.sum_congr rfl fun _ hS ↦ rightCauchyGreen_submatrix_det_eq_sum_minors J hS

private lemma sum_rows_det_sq {k : ℕ} {m n R : Type*}
    [Fintype m] [CommRing R] (J : Matrix m n R) (I : Fin k → n) :
    ∑ A : Fin k → m, (J.submatrix A I).det ^ 2 =
      (Nat.factorial k : R) *
        ∑ T : ({T : Finset m // T ∈ (Finset.univ : Finset m).powersetCard k}),
          (J.submatrix (fun i ↦ (finEquivOfCard T.val
              (Finset.mem_powersetCard.mp T.property).2 i).val)
            I).det ^ 2 := by
  refine sum_eq_factorial_mul_sum_powersetCard k (fun A ↦ (J.submatrix A I).det ^ 2) ?_ ?_
  · intro A hA
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hA
    rw [det_zero_of_row_eq hne (by ext c; simp [hij]), sq, mul_zero]
  · intro A σ
    have hsub : J.submatrix (A ∘ σ) I = (J.submatrix A I).submatrix σ id := rfl
    rw [hsub, det_permute, mul_pow, ← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq]
    simp

/-- Over any commutative ring `R`, summing `(J.submatrix A I).det ^ 2` over all ordered `k`-tuples
`I : Fin k → n` and `A : Fin k → m` gives `(k ! : R) ^ 2` times the sum of squared `k × k` subset
minors of `J`. -/
theorem sum_sq_fullMinors_eq_factorial_sq_mul_sum_minors {k : ℕ} {m n R : Type*}
    [Fintype m] [Fintype n] [CommRing R]
    (J : Matrix m n R) :
    ∑ I : Fin k → n, ∑ A : Fin k → m, (J.submatrix A I).det ^ 2 =
      (Nat.factorial k : R) ^ 2 *
        ∑ S ∈ (Finset.univ : Finset n).powersetCard k,
          ∑ T ∈ (Finset.univ : Finset m).powersetCard k, rectMinor k J T S ^ 2 := by
  classical
  simp_rw [sum_rows_det_sq J, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcol :
      ∀ T : ({T : Finset m // T ∈ (Finset.univ : Finset m).powersetCard k}),
        (∑ I : Fin k → n,
          (J.submatrix (fun i ↦ (finEquivOfCard T.val
              (Finset.mem_powersetCard.mp T.property).2 i).val)
            I).det ^ 2) =
        (Nat.factorial k : R) *
          ∑ S ∈ (Finset.univ : Finset n).powersetCard k, rectMinor k J T.val S ^ 2 := by
    intro T
    set eT := finEquivOfCard T.val (Finset.mem_powersetCard.mp T.property).2
    have htr : ∀ I : Fin k → n, (J.submatrix (fun i ↦ (eT i).val) I).det ^ 2 =
        (Jᵀ.submatrix I (fun i ↦ (eT i).val)).det ^ 2 := fun I ↦ by rw [← det_transpose]; rfl
    simp_rw [htr, sum_rows_det_sq Jᵀ (fun i ↦ (eT i).val),
      ← Finset.sum_coe_sort ((Finset.univ : Finset n).powersetCard k)]
    congr 1
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    set eS := finEquivOfCard S.val (Finset.mem_powersetCard.mp S.property).2
    rw [← det_transpose]
    exact (rectMinor_sq_eq_det_submatrix_sq J (Finset.mem_powersetCard.mp T.property).2
      (Finset.mem_powersetCard.mp S.property).2 eT eS).symm
  simp_rw [hcol]
  have hcoe := Finset.sum_coe_sort ((Finset.univ : Finset m).powersetCard k)
    (fun T ↦ ∑ S ∈ (Finset.univ : Finset n).powersetCard k, rectMinor k J T S ^ 2)
  rw [← Finset.mul_sum, hcoe, Finset.sum_comm]; ring

/-- Over `ℝ`, the sum of squared `k × k` subset minors of `J : Matrix m n ℝ` equals the full sum
over ordered `k`-tuples divided by `(k ! : ℝ) ^ 2`. -/
theorem sum_sq_minors_eq_sum_sq_fullMinors_div {k : ℕ} {m n : Type*}
    [Fintype m] [Fintype n] (J : Matrix m n ℝ) :
    ∑ S ∈ (Finset.univ : Finset n).powersetCard k,
        ∑ T ∈ (Finset.univ : Finset m).powersetCard k, rectMinor k J T S ^ 2 =
      (∑ I : Fin k → n, ∑ A : Fin k → m, (J.submatrix A I).det ^ 2) /
        (Nat.factorial k : ℝ) ^ 2 := by
  have hfac : ((Nat.factorial k : ℝ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  rw [eq_div_iff hfac, mul_comm]
  exact (sum_sq_fullMinors_eq_factorial_sq_mul_sum_minors J).symm

end CauchyBinet

/-! ### Elementary Symmetric Polynomials of Eigenvalues and Principal Minors -/

section EigenvalueMinors

/-- For a real Hermitian (symmetric) matrix `A : Matrix n n ℝ` and `k ≤ Fintype.card n`, the `k`-th
elementary symmetric polynomial evaluated at the eigenvalues `hA.eigenvalues` equals the sum of all
`k × k` principal minors of `A`. -/
theorem IsHermitian.esymm_eigenvalues_eq_sum_principalMinors
    {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (k : ℕ) (hk : k ≤ Fintype.card n) :
    (MvPolynomial.esymm n ℝ k).eval hA.eigenvalues =
      ∑ S ∈ (Finset.univ : Finset n).powersetCard k,
        (A.submatrix (Subtype.val : S → n) (Subtype.val : S → n)).det := by
  have hchar := congrArg (fun p : Polynomial ℝ ↦ p.coeff (Fintype.card n - k)) hA.charpoly_eq
  rw [charpoly_coeff_eq_sum_minors A k hk] at hchar
  have hprod : (∏ i : n, (Polynomial.X - Polynomial.C (hA.eigenvalues i))).coeff
      (Fintype.card n - k) =
      (-1 : ℝ) ^ k * (MvPolynomial.esymm n ℝ k).eval hA.eigenvalues := by
    have hms : (∏ i : n, (Polynomial.X - Polynomial.C (hA.eigenvalues i))) =
        ((Finset.univ.val.map hA.eigenvalues).map
          fun t : ℝ ↦ Polynomial.X - Polynomial.C t).prod := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
    rw [hms, Multiset.prod_X_sub_C_coeff (Finset.univ.val.map hA.eigenvalues) (by simp)]
    have hcard : Multiset.card (Finset.univ.val.map hA.eigenvalues) - (Fintype.card n - k) = k := by
      rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Nat.sub_sub_self hk]
    rw [hcard, ← MvPolynomial.aeval_esymm_eq_multiset_esymm (σ := n) (R := ℝ) (S := ℝ)]; rfl
  change (-1) ^ k * ∑ s ∈ (Finset.univ : Finset n).powersetCard k,
      (A.submatrix (Subtype.val : s → n) (Subtype.val : s → n)).det =
    (∏ i : n, (Polynomial.X - Polynomial.C (hA.eigenvalues i))).coeff (Fintype.card n - k) at hchar
  rw [hprod] at hchar
  exact mul_left_cancel₀ (pow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0)) hchar.symm

/-- The right Cauchy–Green tensor `Matrix.rightCauchyGreen J` of `J : Matrix m n ℝ` is
Hermitian. -/
theorem isHermitian_rightCauchyGreen {m n : Type*} [Fintype m] (J : Matrix m n ℝ) :
    (Matrix.rightCauchyGreen J).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_rightCauchyGreen J)

/-- For any real matrix `J : Matrix m n ℝ` and `k ≤ Fintype.card n`, the `k`-th elementary
symmetric polynomial of the eigenvalues of `Matrix.rightCauchyGreen J` equals the sum of squares of
all `k × k` minors of `J`. -/
theorem esymm_eigenvalues_rightCauchyGreen_eq_sum_sq_minors {k : ℕ} {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    (J : Matrix m n ℝ) (hk : k ≤ Fintype.card n) :
    (MvPolynomial.esymm n ℝ k).eval (isHermitian_rightCauchyGreen J).eigenvalues =
      ∑ S ∈ (Finset.univ : Finset n).powersetCard k,
        ∑ T ∈ (Finset.univ : Finset m).powersetCard k, rectMinor k J T S ^ 2 := by
  rw [(isHermitian_rightCauchyGreen J).esymm_eigenvalues_eq_sum_principalMinors k hk,
    sum_principalMinors_rightCauchyGreen_eq_sum_sq_minors]

end EigenvalueMinors

/-! ### Sign-Flip Identities and Middle-Degree Elementary Symmetric AM–GM -/

section MiddleEsymm

private lemma prod_update_neg {n R : Type*} [DecidableEq n] [CommRing R]
    (f : n → R) (i : n) (S : Finset n) :
    ∏ j ∈ S, Function.update f i (-f i) j =
      (if i ∈ S then (-1 : R) else 1) * ∏ j ∈ S, f j := by
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S f hi, Function.update_self,
      Finset.prod_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ f]
    ring
  · simp only [hi, ↓reduceIte, one_mul]
    exact Finset.prod_congr rfl fun j hj ↦
      Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ f

/-- Adding `e_k(f)` and `e_k(Function.update f i (-f i))` cancels all subsets containing `i` and
doubles the sum over subsets disjoint from `i`. -/
theorem esymm_update_neg {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (k : ℕ) (f : n → R) (i : n) :
    (MvPolynomial.esymm n R k).eval f +
        (MvPolynomial.esymm n R k).eval (Function.update f i (-f i)) =
      2 * ∑ S ∈ (Finset.univ.erase i).powersetCard k, ∏ j ∈ S, f j := by
  simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.eval_X, prod_update_neg]
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ S : Finset n,
      (∏ j ∈ S, f j) + (if i ∈ S then (-1 : R) else 1) * (∏ j ∈ S, f j) =
        if i ∉ S then 2 * ∏ j ∈ S, f j else 0 := fun S ↦ by split_ifs <;> ring
  simp_rw [hterm, ← Finset.sum_filter, ← Finset.mul_sum]
  congr 2; ext S; simp [Finset.mem_powersetCard, Finset.subset_erase, and_comm]

/-- When `Fintype.card n = 2 * m`, summing `e_m(Function.update f i (-f i))` over all `i : n`
vanishes identically over any commutative ring `R`. -/
theorem sum_esymm_update_neg_even {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {m : ℕ} (hn : Fintype.card n = 2 * m) (f : n → R) :
    ∑ i : n, (MvPolynomial.esymm n R m).eval (Function.update f i (-f i)) = 0 := by
  simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.eval_X, prod_update_neg]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  have hScard : S.card = m := (Finset.mem_powersetCard.mp hS).2
  rw [← Finset.sum_mul]
  have hcoeff : (∑ i : n, if i ∈ S then (-1 : R) else 1) = 0 := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have h1 : (Finset.univ.filter (· ∈ S)).card = m := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter, hScard]
    have h2 : (Finset.univ.filter (· ∉ S)).card = m := by
      rw [← Finset.sdiff_eq_filter, Finset.card_sdiff_of_subset (Finset.subset_univ S),
        Finset.card_univ, hn, hScard]; omega
    rw [h1, h2]; ring
  rw [hcoeff, zero_mul]

/-- **Middle elementary symmetric sum-of-squares decomposition**: for any `k : ℕ` and
`lam : Fin (2 * k) → ℝ`,
`∑ |S|=k (∏_{i ∈ S} λᵢ - ∏_{j ∉ S} λⱼ)² = 2 (e_k(λ₁², …, λ_{2k}²) - C(2k, k) ∏ᵢ λᵢ)`. -/
theorem middle_esymm_sum_sq_decomposition (k : ℕ) (lam : Fin (2 * k) → ℝ) :
    ∑ S ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard k,
        ((∏ i ∈ S, lam i) - (∏ j ∈ Finset.univ \ S, lam j)) ^ 2 =
      2 * ((MvPolynomial.esymm (Fin (2 * k)) ℝ k).eval (fun i ↦ lam i ^ 2) -
        (Nat.choose (2 * k) k : ℝ) * ∏ i : Fin (2 * k), lam i) := by
  let U : Finset (Fin (2 * k)) := Finset.univ
  have hexpand : ∀ S ∈ U.powersetCard k,
      ((∏ i ∈ S, lam i) - (∏ j ∈ U \ S, lam j)) ^ 2 =
        (∏ i ∈ S, lam i ^ 2) + (∏ j ∈ U \ S, lam j ^ 2) - 2 * ∏ i : Fin (2 * k), lam i := by
    intro S _
    have hprod : (∏ j ∈ U \ S, lam j) * (∏ i ∈ S, lam i) = ∏ i : Fin (2 * k), lam i :=
      Finset.prod_sdiff (Finset.subset_univ S)
    rw [sub_sq, ← Finset.prod_pow, ← Finset.prod_pow, mul_assoc, mul_comm (∏ i ∈ S, lam i), hprod]
    ring
  rw [Finset.sum_congr rfl hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hfirst : (∑ S ∈ U.powersetCard k, ∏ i ∈ S, lam i ^ 2) =
      (MvPolynomial.esymm (Fin (2 * k)) ℝ k).eval (fun i ↦ lam i ^ 2) := by
    simp [MvPolynomial.esymm, map_sum, map_prod, U]
  have hcard_c : ∀ {S : Finset (Fin (2 * k))}, S ∈ U.powersetCard k →
      (U \ S) ∈ U.powersetCard k := fun {S} hS ↦ by
    rw [Finset.mem_powersetCard] at hS ⊢
    exact ⟨Finset.sdiff_subset, by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
        Fintype.card_fin, hS.2]; omega⟩
  have hsecond : (∑ S ∈ U.powersetCard k, ∏ j ∈ U \ S, lam j ^ 2) =
      (MvPolynomial.esymm (Fin (2 * k)) ℝ k).eval (fun i ↦ lam i ^ 2) := by
    rw [← hfirst]
    exact Finset.sum_bij (fun S _ ↦ U \ S) (fun _ hS ↦ hcard_c hS)
      (fun _ _ _ _ h12 ↦ by
        simpa only [U, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using
          congrArg (U \ ·) h12)
      (fun T hT ↦ ⟨U \ T, hcard_c hT, Finset.sdiff_sdiff_eq_self (Finset.subset_univ T)⟩)
      (fun _ _ ↦ rfl)
  have hthird : (∑ _ ∈ U.powersetCard k, 2 * ∏ i : Fin (2 * k), lam i) =
      2 * ((Nat.choose (2 * k) k : ℝ) * ∏ i : Fin (2 * k), lam i) := by
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; ring
  rw [hfirst, hsecond, hthird]; ring

/-- **Middle elementary symmetric AM–GM inequality**: for all `k : ℕ` and `lam : Fin (2 * k) → ℝ`,
`C(2k, k) ∏ᵢ λᵢ ≤ e_k(λ₁², …, λ_{2k}²)`. -/
theorem middle_esymm_amgm (k : ℕ) (lam : Fin (2 * k) → ℝ) :
    (Nat.choose (2 * k) k : ℝ) * ∏ i : Fin (2 * k), lam i ≤
      (MvPolynomial.esymm (Fin (2 * k)) ℝ k).eval (fun i ↦ lam i ^ 2) := by
  have hdecomp := middle_esymm_sum_sq_decomposition k lam
  have hnonneg : 0 ≤ ∑ S ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard k,
      ((∏ i ∈ S, lam i) - (∏ j ∈ Finset.univ \ S, lam j)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- **Equality characterization for the middle elementary symmetric AM–GM inequality**: when
`∀ i, 0 < lam i`, equality holds if and only if all entries `lam i` are equal. -/
theorem middle_esymm_amgm_eq_iff (k : ℕ) {lam : Fin (2 * k) → ℝ}
    (hpos : ∀ i, 0 < lam i) :
    (Nat.choose (2 * k) k : ℝ) * ∏ i : Fin (2 * k), lam i =
        (MvPolynomial.esymm (Fin (2 * k)) ℝ k).eval (fun i ↦ lam i ^ 2) ↔
      ∀ i j, lam i = lam j := by
  have hdecomp := middle_esymm_sum_sq_decomposition k lam
  constructor
  · intro heq i j
    rcases eq_or_ne i j with rfl | hij
    · rfl
    have hsum0 : ∑ S ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard k,
        ((∏ x ∈ S, lam x) - (∏ y ∈ Finset.univ \ S, lam y)) ^ 2 = 0 := by linarith
    have hterm0 : ∀ S ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard k,
        ∏ x ∈ S, lam x = ∏ y ∈ Finset.univ \ S, lam y := fun S hS ↦
      sub_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum0 S hS))
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by subst hk0; exact Fin.elim0 i
    let U : Finset (Fin (2 * k)) := Finset.univ
    let W : Finset (Fin (2 * k)) := U \ {i, j}
    have hWcard : W.card = 2 * k - 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hij,
        Finset.card_univ, Fintype.card_fin]
    obtain ⟨R, hRW, hRcard⟩ := Finset.exists_subset_card_eq (s := W) (n := k - 1) (by omega)
    have hiR : i ∉ R := fun h ↦ (Finset.mem_sdiff.mp (hRW h)).2 (by simp)
    have hjR : j ∉ R := fun h ↦ (Finset.mem_sdiff.mp (hRW h)).2 (by simp)
    let Q : Finset (Fin (2 * k)) := W \ R
    have hiQ : i ∉ Q := fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 (by simp)
    have hjQ : j ∉ Q := fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 (by simp)
    have hc₁ : U \ insert i R = insert j Q := by
      ext x; simp only [U, W, Q, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, true_and]
      by_cases hxi : x = i <;> by_cases hxj : x = j <;> simp_all
    have hc₂ : U \ insert j R = insert i Q := by
      ext x; simp only [U, W, Q, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, true_and]
      by_cases hxi : x = i <;> by_cases hxj : x = j <;> simp_all
    have hp₁ := hterm0 (insert i R) (Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hiR, hRcard]; omega⟩)
    have hp₂ := hterm0 (insert j R) (Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hjR, hRcard]; omega⟩)
    rw [hc₁, Finset.prod_insert hiR, Finset.prod_insert hjQ] at hp₁
    rw [hc₂, Finset.prod_insert hjR, Finset.prod_insert hiQ] at hp₂
    have hmul : (lam i ^ 2 - lam j ^ 2) * (∏ x ∈ R, lam x) = 0 := by
      calc (lam i ^ 2 - lam j ^ 2) * (∏ x ∈ R, lam x)
          = lam i * (lam i * ∏ x ∈ R, lam x) - lam j * (lam j * ∏ x ∈ R, lam x) := by ring
        _ = 0 := by rw [hp₁, hp₂]; ring
    have hsq : lam i ^ 2 = lam j ^ 2 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right
        (Finset.prod_pos fun x _ ↦ hpos x).ne')
    exact (sq_eq_sq₀ (hpos i).le (hpos j).le).mp hsq
  · intro hconst
    have hsum0 : ∑ S ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard k,
        ((∏ x ∈ S, lam x) - (∏ y ∈ Finset.univ \ S, lam y)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun S hS ↦ by
        have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
        have hCcard : (Finset.univ \ S : Finset (Fin (2 * k))).card = k := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
            Fintype.card_fin, hScard]; omega
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · have hS0 := Finset.card_eq_zero.mp hScard; subst hS0; simp
        · have hlam : ∀ x, lam x = lam ⟨0, by omega⟩ := fun x ↦ hconst x ⟨0, by omega⟩
          simp_rw [hlam, Finset.prod_const, hScard, hCcard, sub_self, sq, mul_zero]
    linarith

/-- For `k = 1`, the middle elementary symmetric AM–GM equality holds for arbitrary
`lam : Fin 2 → ℝ` (without positivity hypotheses) if and only if `lam 0 = lam 1`. -/
theorem middle_esymm_amgm_eq_iff_fin_two (lam : Fin 2 → ℝ) :
    (Nat.choose 2 1 : ℝ) * ∏ i : Fin 2, lam i =
        (MvPolynomial.esymm (Fin 2) ℝ 1).eval (fun i ↦ lam i ^ 2) ↔
      lam 0 = lam 1 := by
  have hdecomp := middle_esymm_sum_sq_decomposition 1 lam
  simp only [Nat.reduceMul] at hdecomp
  have hrhs : (∑ S ∈ (Finset.univ : Finset (Fin 2)).powersetCard 1,
      ((∏ i ∈ S, lam i) - (∏ j ∈ Finset.univ \ S, lam j)) ^ 2) =
      2 * (lam 0 - lam 1) ^ 2 := by
    rw [Finset.powersetCard_one, Finset.sum_map, Fin.sum_univ_two]
    have h0 : (Finset.univ \ ({0} : Finset (Fin 2))) = {1} := by decide
    have h1 : (Finset.univ \ ({1} : Finset (Fin 2))) = {0} := by decide
    simp only [Function.Embedding.coeFn_mk, Finset.prod_singleton]
    rw [h0, h1, Finset.prod_singleton, Finset.prod_singleton]; ring
  rw [hrhs] at hdecomp
  constructor
  · intro heq; exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  · intro h01
    have hsq : 2 * (lam 0 - lam 1) ^ 2 = 0 := by rw [h01, sub_self]; ring
    linarith

end MiddleEsymm

end Matrix

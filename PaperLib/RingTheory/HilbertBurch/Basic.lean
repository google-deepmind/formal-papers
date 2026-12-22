module

public import PaperLib.RingTheory.FittingIdeal.McCoy
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.RingTheory.FittingIdeal.Matrix

/-!
# The Hilbert–Burch Theorem, Determinantal Augmentation, and Graded Multiplicity

Commutative-algebraic infrastructure of the Hilbert–Burch theorem for `(n + 1) × n` matrices over
commutative rings and UFDs, bridging determinantal augmentation, `Submodule.minorsIdeal`,
`TauCeti.fittingIdeal`, and McCoy's rank criterion (`PaperLib.RingTheory.FittingIdeal.McCoy`).

## Main declarations

* `Matrix.eraseRow`, `Matrix.signedMaximalMinor`, `Matrix.appendCol`,
  `RingHom.map_signedMaximalMinor`, `Matrix.det_appendCol`, `Matrix.det_appendCol_single_one`,
  `Matrix.sum_signedMaximalMinor_mul`, `Matrix.signedMaximalMinor_vecMul`,
  `Matrix.transpose_mulVec_signedMaximalMinor`: signed minors, augmentation, and syzygies.
* `Matrix.hilbertBurchMinorLin`, `Matrix.range_hilbertBurchMinorLin`,
  `Matrix.hilbertBurchMinorLin_comp_mulVecLin`, `Matrix.minorsIdeal_range_mulVecLin`,
  `Matrix.mulVecLin_injective_iff_annihilator_span_signedMaximalMinor_eq_bot`,
  `Matrix.mccoy_col_signedMaximalMinor_tfae`, `Matrix.fittingIdeal_zero_eq_bot_of_exact`,
  `Matrix.fittingIdeal_one_eq_span_signedMaximalMinor`,
  `Matrix.annihilator_fittingIdeal_one_eq_bot_iff_injective`: complex, minors, McCoy, Fitting.
* `Matrix.eraseRowAdjugateMul`, `Matrix.mulVec_eraseRowAdjugateMul`,
  `Matrix.signedMaximalMinor_smul_eq_mulVec`, `Matrix.signedMaximalMinor_smul_mem_range_mulVecLin`,
  `Matrix.exists_signedMaximalMinor_ne_zero_of_isRelPrime`,
  `Matrix.mulVecLin_injective_of_exists_signedMaximalMinor_ne_zero`,
  `Matrix.mulVecLin_injective_of_isRelPrime_signedMaximalMinor`,
  `Matrix.exact_mulVecLin_hilbertBurchMinorLin_of_isRelPrime`,
  `Matrix.isRelPrime_signedMaximalMinor_of_injective_of_exact`,
  `Matrix.injective_and_exact_hilbertBurch_iff_isRelPrime`: adjugate and Burch–Eisenbud exactness.
* `Matrix.mulVec_ker_transpose_relation`,
  `Matrix.exists_eq_smul_signedMaximalMinor_of_isRelPrime`,
  `Matrix.existsUnique_eq_smul_signedMaximalMinor_of_isRelPrime`,
  `Matrix.exists_eq_smul_hilbertBurchMinorLin_of_comp_eq_zero`,
  `Matrix.range_eq_span_mul_span_signedMaximalMinor`: proportionality and UFD factor extraction.
* `Matrix.hilbertBurchMinorDegree`, `Matrix.hilbertBurchMinorDegree_eq_iff`,
  `Matrix.hilbertBurchDegree`, `Matrix.two_mul_hilbertBurchDegree`, `Matrix.hilbertBurchIntDegree`,
  `Matrix.even_sum_sq_sub_sum_sq_of_sum_eq`, `Matrix.two_mul_hilbertBurchIntDegree_of_sum_eq`,
  `Matrix.cast_hilbertBurchIntDegree_of_sum_eq`, `Matrix.isHomogeneous_signedMaximalMinor`: graded
  shift balance, multiplicity, and homogeneity.
* `Matrix.hilbertBurch_mvPolynomial_exact_witness`,
  `Matrix.hilbertBurch_mvPolynomial_nonexact_witness`,
  `Matrix.hilbertBurch_zmod_six_two_three_witness`, `Matrix.hilbertBurch_zmod_six_two_four_witness`,
  `Matrix.hilbertBurch_degree_eighteen_witness`, `Matrix.hilbertBurch_degree_nineteen_witness`:
  `[Nontrivial]` separation, sharpness, and degree witnesses.
-/

@[expose] public section

namespace Matrix

section SignedMinors

/-- Deletion of row `k : Fin (n + 1)` from a matrix with `n + 1` rows. -/
def eraseRow {R α : Type*} {n : ℕ} (A : Matrix (Fin (n + 1)) α R) (k : Fin (n + 1)) :
    Matrix (Fin n) α R := A.submatrix k.succAbove id

theorem eraseRow_def {R α : Type*} {n : ℕ} (A : Matrix (Fin (n + 1)) α R) (k : Fin (n + 1)) :
    A.eraseRow k = A.submatrix k.succAbove id := rfl

@[simp, grind =]
theorem eraseRow_apply {R α : Type*} {n : ℕ} (A : Matrix (Fin (n + 1)) α R) (k : Fin (n + 1))
    (i : Fin n) (j : α) : A.eraseRow k i j = A (k.succAbove i) j := rfl

/-- The `k`-th signed maximal minor `(-1)^k * det (A.eraseRow k)` of an `(n + 1) × n` matrix. -/
def signedMaximalMinor {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin n) R)
    (k : Fin (n + 1)) : R := (-1 : R) ^ (k : ℕ) * (A.eraseRow k).det

theorem signedMaximalMinor_def {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin n) R) (k : Fin (n + 1)) :
    A.signedMaximalMinor k = (-1 : R) ^ (k : ℕ) * (A.eraseRow k).det := rfl

@[simp]
theorem signedMaximalMinor_fin_one {R : Type*} [CommRing R] (A : Matrix (Fin 1) (Fin 0) R)
    (k : Fin 1) : A.signedMaximalMinor k = 1 := by fin_cases k; simp [signedMaximalMinor_def]

@[simp]
theorem signedMaximalMinor_fin_two_zero {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 1) R) :
    A.signedMaximalMinor 0 = A 1 0 := by simp [signedMaximalMinor_def]

@[simp]
theorem signedMaximalMinor_fin_two_one {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 1) R) :
    A.signedMaximalMinor 1 = -A 0 0 := by simp [signedMaximalMinor_def]

/-- Augmentation of `A : Matrix α (Fin n) R` by a final column `v : α → R`. -/
def appendCol {R α : Type*} {n : ℕ} (A : Matrix α (Fin n) R) (v : α → R) :
    Matrix α (Fin (n + 1)) R := Matrix.of fun i ↦ Fin.snoc (A i) (v i)

theorem appendCol_def {R α : Type*} {n : ℕ} (A : Matrix α (Fin n) R) (v : α → R) :
    appendCol A v = Matrix.of fun i ↦ Fin.snoc (A i) (v i) := rfl

@[simp, grind =]
theorem appendCol_castSucc {R α : Type*} {n : ℕ} (A : Matrix α (Fin n) R) (v : α → R) (i : α)
    (j : Fin n) : appendCol A v i j.castSucc = A i j := by simp [appendCol_def, Fin.snoc_castSucc]

@[simp, grind =]
theorem appendCol_last {R α : Type*} {n : ℕ} (A : Matrix α (Fin n) R) (v : α → R) (i : α) :
    appendCol A v i (Fin.last n) = v i := by simp [appendCol_def, Fin.snoc_last]

theorem eraseRow_appendCol_submatrix_last {R : Type*} {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin n) R)
    (v : Fin (n + 1) → R) (k : Fin (n + 1)) :
    (appendCol A v).submatrix k.succAbove (Fin.last n).succAbove = A.eraseRow k := by ext i j; simp

end SignedMinors

end Matrix

namespace RingHom

@[simp]
theorem map_eraseRow {R S α : Type*} [NonAssocSemiring R] [NonAssocSemiring S] {n : ℕ}
    (f : R →+* S) (A : Matrix (Fin (n + 1)) α R) (k : Fin (n + 1)) :
    (A.map f).eraseRow k = (A.eraseRow k).map f := rfl

/-- Signed maximal minors commute with base change along any ring homomorphism `f : R →+* S`. -/
@[simp]
theorem map_signedMaximalMinor {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin n) R) (k : Fin (n + 1)) :
    f (A.signedMaximalMinor k) = (A.map f).signedMaximalMinor k := by
  rw [Matrix.signedMaximalMinor_def, map_mul, map_pow, map_neg, map_one, f.map_det,
    RingHom.mapMatrix_apply, ← f.map_eraseRow, Matrix.signedMaximalMinor_def]

@[simp]
theorem map_appendCol {R S α : Type*} [NonAssocSemiring R] [NonAssocSemiring S] {n : ℕ}
    (f : R →+* S) (A : Matrix α (Fin n) R) (v : α → R) :
    (Matrix.appendCol A v).map f = Matrix.appendCol (A.map f) (f ∘ v) := by
  ext i j; refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> simp

end RingHom

namespace Matrix

section LaplaceSyzygy

variable {R : Type*} [CommRing R] {n : ℕ}

/-- **Laplace formula.** `(appendCol A v).det = (-1)^n * ∑ k, A.signedMaximalMinor k * v k`. -/
theorem det_appendCol (A : Matrix (Fin (n + 1)) (Fin n) R) (v : Fin (n + 1) → R) :
    (appendCol A v).det = (-1 : R) ^ n * ∑ k : Fin (n + 1), A.signedMaximalMinor k * v k := by
  rw [det_succ_column (appendCol A v) (Fin.last n), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fin.val_last, add_comm, pow_add, appendCol_last, eraseRow_appendCol_submatrix_last,
    signedMaximalMinor_def]; ring

/-- Bordering `A` by `Pi.single k 1` yields determinant `(-1)^n * A.signedMaximalMinor k`. -/
theorem det_appendCol_single_one (A : Matrix (Fin (n + 1)) (Fin n) R) (k : Fin (n + 1)) :
    (appendCol A (Pi.single k 1)).det = (-1 : R) ^ n * A.signedMaximalMinor k := by
  rw [det_appendCol, Finset.sum_eq_single k (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi])
    (fun hk ↦ absurd (Finset.mem_univ k) hk)]; simp

private lemma neg_one_pow_mul_self (k : ℕ) : ((-1 : R) ^ k) * ((-1 : R) ^ k) = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- **Repeated-column syzygy identity.** `∑ k, A.signedMaximalMinor k * A k j = 0`. -/
theorem sum_signedMaximalMinor_mul (A : Matrix (Fin (n + 1)) (Fin n) R) (j : Fin n) :
    ∑ k : Fin (n + 1), A.signedMaximalMinor k * A k j = 0 := by
  have hdet : (appendCol A (fun i ↦ A i j)).det = 0 :=
    det_zero_of_column_eq (Fin.castSucc_ne_last j) fun k ↦ by simp
  rw [det_appendCol] at hdet
  have hmul := congrArg (((-1 : R) ^ n) * ·) hdet
  rwa [← mul_assoc, neg_one_pow_mul_self, one_mul, mul_zero] at hmul

/-- Row-vector syzygy identity `A.signedMaximalMinor ᵥ* A = 0`. -/
theorem signedMaximalMinor_vecMul (A : Matrix (Fin (n + 1)) (Fin n) R) :
    A.signedMaximalMinor ᵥ* A = 0 := by
  ext j; simpa [vecMul, dotProduct] using A.sum_signedMaximalMinor_mul j

/-- Transpose column-vector syzygy identity `Aᵀ *ᵥ A.signedMaximalMinor = 0`. -/
theorem transpose_mulVec_signedMaximalMinor (A : Matrix (Fin (n + 1)) (Fin n) R) :
    Aᵀ *ᵥ A.signedMaximalMinor = 0 := by
  rw [← vecMul_transpose, transpose_transpose]; exact A.signedMaximalMinor_vecMul

end LaplaceSyzygy

section ComplexAndFitting

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Hilbert–Burch minor linear functional `v ↦ ∑ k, A.signedMaximalMinor k * v k`. -/
def hilbertBurchMinorLin (A : Matrix (Fin (n + 1)) (Fin n) R) : (Fin (n + 1) → R) →ₗ[R] R where
  toFun v := ∑ k : Fin (n + 1), A.signedMaximalMinor k * v k
  map_add' u v := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring

theorem hilbertBurchMinorLin_def (A : Matrix (Fin (n + 1)) (Fin n) R) :
    (A.hilbertBurchMinorLin : (Fin (n + 1) → R) → R) =
      fun v ↦ ∑ k : Fin (n + 1), A.signedMaximalMinor k * v k := rfl

@[simp, grind =]
theorem hilbertBurchMinorLin_apply (A : Matrix (Fin (n + 1)) (Fin n) R) (v : Fin (n + 1) → R) :
    A.hilbertBurchMinorLin v = ∑ k : Fin (n + 1), A.signedMaximalMinor k * v k := rfl

theorem hilbertBurchMinorLin_single_one (A : Matrix (Fin (n + 1)) (Fin n) R) (k : Fin (n + 1)) :
    A.hilbertBurchMinorLin (Pi.single k 1) = A.signedMaximalMinor k := by
  rw [hilbertBurchMinorLin_apply, Finset.sum_eq_single k
    (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi]) (fun hk ↦ absurd (Finset.mem_univ k) hk)]
  simp

/-- The image of `A.hilbertBurchMinorLin` equals `Ideal.span (Set.range A.signedMaximalMinor)`. -/
@[simp]
theorem range_hilbertBurchMinorLin (A : Matrix (Fin (n + 1)) (Fin n) R) :
    LinearMap.range A.hilbertBurchMinorLin = Ideal.span (Set.range A.signedMaximalMinor) := by
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · rintro _ ⟨v, rfl⟩; rw [hilbertBurchMinorLin_apply]
    exact Ideal.sum_mem _ fun k _ ↦ Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨k, rfl⟩)
  · rintro _ ⟨k, rfl⟩; exact ⟨Pi.single k 1, A.hilbertBurchMinorLin_single_one k⟩

/-- **Complex property.** `A.hilbertBurchMinorLin.comp A.mulVecLin = 0` over any `CommRing`. -/
@[simp]
theorem hilbertBurchMinorLin_comp_mulVecLin (A : Matrix (Fin (n + 1)) (Fin n) R) :
    A.hilbertBurchMinorLin.comp A.mulVecLin = 0 := by
  refine LinearMap.ext fun v ↦ ?_
  calc
    A.hilbertBurchMinorLin (A.mulVecLin v)
      = ∑ j : Fin n, (∑ k : Fin (n + 1), A.signedMaximalMinor k * A k j) * v j := by
        simp only [hilbertBurchMinorLin_apply, mulVecLin_apply, mulVec, dotProduct, Finset.mul_sum,
          Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
    _ = 0 := by simp [A.sum_signedMaximalMinor_mul]

theorem range_mulVecLin_le_ker_hilbertBurchMinorLin (A : Matrix (Fin (n + 1)) (Fin n) R) :
    LinearMap.range A.mulVecLin ≤ LinearMap.ker A.hilbertBurchMinorLin :=
  LinearMap.range_le_ker_iff.mpr A.hilbertBurchMinorLin_comp_mulVecLin

private lemma exists_succAbove_comp_perm_of_inj {r : Fin n → Fin (n + 1)}
    (hr : Function.Injective r) :
    ∃ (k : Fin (n + 1)) (σ : Equiv.Perm (Fin n)), r = k.succAbove ∘ σ := by
  have hcard : (Finset.univ.image r)ᶜ.card = 1 := by
    rw [Finset.card_compl, Finset.card_image_of_injective _ hr, Finset.card_univ, Fintype.card_fin,
      Fintype.card_fin]; omega
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcard
  have hrange : Set.range r = Set.range k.succAbove := by
    have himg : Finset.univ.image r = Finset.univ.image k.succAbove := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx
        rw [← compl_compl (Finset.univ.image r), hk, Finset.mem_compl, Finset.mem_singleton]
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx; exact Fin.succAbove_ne k j
      · rw [Finset.card_image_of_injective _ (Fin.strictMono_succAbove k).injective,
          Finset.card_image_of_injective _ hr]
    simpa [Finset.coe_image] using congrArg (↑· : Finset (Fin (n + 1)) → Set (Fin (n + 1))) himg
  let ek := Equiv.ofInjective k.succAbove (Fin.strictMono_succAbove k).injective
  let esub : Set.range r ≃ Set.range k.succAbove :=
    ⟨fun y ↦ ⟨y.val, hrange ▸ y.property⟩, fun y ↦ ⟨y.val, hrange.symm ▸ y.property⟩, fun _ ↦ rfl,
        fun _ ↦ rfl⟩
  refine ⟨k, (Equiv.ofInjective r hr).trans (esub.trans ek.symm), funext fun j ↦ ?_⟩
  change r j = (ek (ek.symm (esub (Equiv.ofInjective r hr j)))).val; rw [ek.apply_symm_apply]; rfl

/-- **Minor-ideal identification.**
`(LinearMap.range A.mulVecLin).minorsIdeal n = Ideal.span (Set.range A.signedMaximalMinor)`. -/
theorem minorsIdeal_range_mulVecLin (A : Matrix (Fin (n + 1)) (Fin n) R) :
    (LinearMap.range A.mulVecLin).minorsIdeal n = Ideal.span (Set.range A.signedMaximalMinor) := by
  rw [Matrix.minorsIdeal_range_eq_span_det_submatrix A n]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨⟨r, c⟩, rfl⟩; dsimp only
    by_cases hc : Function.Injective c
    · by_cases hr : Function.Injective r
      · obtain ⟨k, σr, rfl⟩ := exists_succAbove_comp_perm_of_inj hr
        let σc : Equiv.Perm (Fin n) := Equiv.ofBijective c
          ((Fintype.bijective_iff_injective_and_card c).mpr ⟨hc, rfl⟩)
        have hsub : A.submatrix (k.succAbove ∘ σr) c =
            ((A.eraseRow k).submatrix (σc.symm.trans σr) id).submatrix σc σc := by
          ext i j; simp [eraseRow_apply, σc]
        rw [SetLike.mem_coe, hsub, det_submatrix_equiv_self σc, det_permute]
        have hdet : (A.eraseRow k).det = (-1 : R) ^ (k : ℕ) * A.signedMaximalMinor k := by
          rw [signedMaximalMinor_def, ← mul_assoc, neg_one_pow_mul_self, one_mul]
        rw [hdet, ← mul_assoc]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
      · obtain ⟨i₁, i₂, hi, hne⟩ := Function.not_injective_iff.mp hr
        rw [SetLike.mem_coe, det_zero_of_row_eq hne (funext fun j ↦ by simp [hi])]; exact zero_mem _
    · obtain ⟨j₁, j₂, hj, hne⟩ := Function.not_injective_iff.mp hc
      rw [SetLike.mem_coe, det_zero_of_column_eq hne fun i ↦ by simp [hj]]; exact zero_mem _
  · rintro _ ⟨k, rfl⟩; rw [SetLike.mem_coe, signedMaximalMinor_def, eraseRow_def]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨(k.succAbove, id), rfl⟩)

/-- **Signed-minor McCoy criterion.** -/
theorem mulVecLin_injective_iff_annihilator_span_signedMaximalMinor_eq_bot
    (A : Matrix (Fin (n + 1)) (Fin n) R) :
    Function.Injective A.mulVecLin ↔
      (Ideal.span (Set.range A.signedMaximalMinor)).annihilator = ⊥ := by
  simpa only [Fintype.card_fin, A.minorsIdeal_range_mulVecLin] using
    Matrix.mulVecLin_injective_iff_annihilator_minorsIdeal_eq_bot A

/-- **Hilbert–Burch McCoy equivalences.** -/
theorem mccoy_col_signedMaximalMinor_tfae (A : Matrix (Fin (n + 1)) (Fin n) R) :
    List.TFAE
      [Function.Injective A.mulVecLin, LinearIndependent R A.col,
       (Ideal.span (Set.range A.signedMaximalMinor)).annihilator = ⊥,
       ∀ r : R, (∀ k : Fin (n + 1), r * A.signedMaximalMinor k = 0) → r = 0] := by
  have htfae := Matrix.mccoy_col_tfae A
  rw [Fintype.card_fin, A.minorsIdeal_range_mulVecLin] at htfae
  tfae_have 1 ↔ 2 := htfae.out 1 2
  tfae_have 1 ↔ 3 := A.mulVecLin_injective_iff_annihilator_span_signedMaximalMinor_eq_bot
  tfae_have 3 ↔ 4 := by
    simp only [eq_bot_iff, le_iff_mem_imp_mem, Ideal.mem_bot,
      Submodule.mem_annihilator_span (Set.range A.signedMaximalMinor), Subtype.forall,
      Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff, smul_eq_mul]
  tfae_finish

/-- In `(Fin n → R) →[A.mulVecLin] (Fin (n + 1) → R) →[π] M → 0`, `Fitt₀(M) = ⊥`. -/
theorem fittingIdeal_zero_eq_bot_of_exact {M : Type*} [AddCommGroup M] [Module R M]
    [Module.Finite R M] (A : Matrix (Fin (n + 1)) (Fin n) R) {π : (Fin (n + 1) → R) →ₗ[R] M}
    (h : Function.Exact A.mulVecLin π) (hπ : Function.Surjective π) :
    TauCeti.fittingIdeal R M 0 = ⊥ := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Subsingleton.elim _ _
  · refine TauCeti.fittingIdeal_eq_bot_of_short_free_resolution h hπ ?_
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun]; omega

/-- In `(Fin n → R) →[A.mulVecLin] (Fin (n + 1) → R) →[π] M → 0`,
`Fitt₁(M) = Ideal.span (Set.range A.signedMaximalMinor)`. -/
theorem fittingIdeal_one_eq_span_signedMaximalMinor {M : Type*} [AddCommGroup M] [Module R M]
    [Module.Finite R M] (A : Matrix (Fin (n + 1)) (Fin n) R) {π : (Fin (n + 1) → R) →ₗ[R] M}
    (h : Function.Exact A.mulVecLin π) (hπ : Function.Surjective π) :
    TauCeti.fittingIdeal R M 1 = Ideal.span (Set.range A.signedMaximalMinor) := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Subsingleton.elim _ _
  · rw [TauCeti.fittingIdeal_eq_minorsIdeal_range_of_exact h hπ 1, Module.finrank_fin_fun,
      Nat.add_sub_cancel, A.minorsIdeal_range_mulVecLin]

/-- In `(Fin n → R) →[A.mulVecLin] (Fin (n + 1) → R) →[π] M → 0`,
`(Fitt₁(M)).annihilator = ⊥ ↔ Function.Injective A.mulVecLin`. -/
theorem annihilator_fittingIdeal_one_eq_bot_iff_injective {M : Type*} [AddCommGroup M] [Module R M]
    [Module.Finite R M] (A : Matrix (Fin (n + 1)) (Fin n) R) {π : (Fin (n + 1) → R) →ₗ[R] M}
    (h : Function.Exact A.mulVecLin π) (hπ : Function.Surjective π) :
    (TauCeti.fittingIdeal R M 1).annihilator = ⊥ ↔ Function.Injective A.mulVecLin := by
  rw [A.fittingIdeal_one_eq_span_signedMaximalMinor h hπ,
    A.mulVecLin_injective_iff_annihilator_span_signedMaximalMinor_eq_bot]

end ComplexAndFitting

section AdjugateAndExactness

section Multiplier

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Explicit preimage vector `(-1)^k • ((A.eraseRow k).adjugate *ᵥ k.removeNth v)`. -/
def eraseRowAdjugateMul (A : Matrix (Fin (n + 1)) (Fin n) R) (k : Fin (n + 1))
    (v : Fin (n + 1) → R) : Fin n → R :=
  (-1 : R) ^ (k : ℕ) • ((A.eraseRow k).adjugate *ᵥ k.removeNth v)

theorem eraseRowAdjugateMul_def (A : Matrix (Fin (n + 1)) (Fin n) R) (k : Fin (n + 1))
    (v : Fin (n + 1) → R) :
    A.eraseRowAdjugateMul k v = (-1 : R) ^ (k : ℕ) • ((A.eraseRow k).adjugate *ᵥ k.removeNth v) :=
  rfl

private lemma mulVec_eraseRowAdjugateMul_succAbove (A : Matrix (Fin (n + 1)) (Fin n) R)
    (k : Fin (n + 1)) (v : Fin (n + 1) → R) (r : Fin n) :
    (A *ᵥ A.eraseRowAdjugateMul k v) (k.succAbove r) =
      A.signedMaximalMinor k * v (k.succAbove r) := by
  have hrow : (A *ᵥ A.eraseRowAdjugateMul k v) (k.succAbove r) =
      (-1 : R) ^ (k : ℕ) * (((A.eraseRow k) * (A.eraseRow k).adjugate) *ᵥ k.removeNth v) r := by
    rw [eraseRowAdjugateMul_def, mulVec_smul, Pi.smul_apply, smul_eq_mul, ← mulVec_mulVec]; rfl
  rw [hrow, mul_adjugate, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul,
    Fin.removeNth_apply, ← mul_assoc, ← signedMaximalMinor_def]

private lemma signedMaximalMinor_mul_coord_k_eraseRowAdjugateMul
    (A : Matrix (Fin (n + 1)) (Fin n) R) (k : Fin (n + 1)) (v : Fin (n + 1) → R) :
    A.signedMaximalMinor k * (A *ᵥ A.eraseRowAdjugateMul k v) k =
      A.signedMaximalMinor k * (A.signedMaximalMinor k * v k - A.hilbertBurchMinorLin v) := by
  have hzero : A.hilbertBurchMinorLin (A *ᵥ A.eraseRowAdjugateMul k v) = 0 := by
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply, mulVecLin_apply] using
      LinearMap.congr_fun A.hilbertBurchMinorLin_comp_mulVecLin (A.eraseRowAdjugateMul k v)
  rw [hilbertBurchMinorLin_apply, Fin.sum_univ_succAbove _ k] at hzero
  have htail : (∑ r : Fin n, A.signedMaximalMinor (k.succAbove r) *
      (A *ᵥ A.eraseRowAdjugateMul k v) (k.succAbove r)) = A.signedMaximalMinor k *
      ∑ r : Fin n, A.signedMaximalMinor (k.succAbove r) * v (k.succAbove r) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [mulVec_eraseRowAdjugateMul_succAbove]; ring
  have hvsum : A.hilbertBurchMinorLin v = A.signedMaximalMinor k * v k +
      ∑ r : Fin n, A.signedMaximalMinor (k.succAbove r) * v (k.succAbove r) := by
    rw [hilbertBurchMinorLin_apply, Fin.sum_univ_succAbove _ k]
  rw [htail] at hzero; rw [eq_neg_of_add_eq_zero_left hzero, hvsum]; ring

/-- **Universal adjugate multiplier identity.** Over any `CommRing`,
`A *ᵥ A.eraseRowAdjugateMul k v =
  A.signedMaximalMinor k • v - A.hilbertBurchMinorLin v • Pi.single k 1`. -/
theorem mulVec_eraseRowAdjugateMul (A : Matrix (Fin (n + 1)) (Fin n) R) (k : Fin (n + 1))
    (v : Fin (n + 1) → R) :
    A *ᵥ A.eraseRowAdjugateMul k v =
      A.signedMaximalMinor k • v - A.hilbertBurchMinorLin v • Pi.single k 1 := by
  let σ := Fin (n + 1) × Fin n ⊕ Fin (n + 1)
  let B : Matrix (Fin (n + 1)) (Fin n) (MvPolynomial σ ℤ) :=
    Matrix.of fun i j ↦ MvPolynomial.X (Sum.inl (i, j))
  let u : Fin (n + 1) → MvPolynomial σ ℤ := fun i ↦ MvPolynomial.X (Sum.inr i)
  have hBne : B.signedMaximalMinor k ≠ 0 := fun h0 ↦ by
    let val : σ → ℤ := fun | Sum.inl (i, j) => if i = k.succAbove j then 1 else 0 | Sum.inr _ => 0
    have hmap := congrArg (MvPolynomial.eval val) h0
    rw [RingHom.map_signedMaximalMinor, map_zero] at hmap
    have h1 : (B.map (MvPolynomial.eval val)).eraseRow k = (1 : Matrix (Fin n) (Fin n) ℤ) := by
      ext r s; simp [B, val, Matrix.one_apply, (Fin.strictMono_succAbove k).injective.eq_iff]
    rw [signedMaximalMinor_def, h1, det_one, mul_one] at hmap
    exact pow_ne_zero (k : ℕ) (by decide : (-1 : ℤ) ≠ 0) hmap
  have hB_eq : B *ᵥ B.eraseRowAdjugateMul k u =
      B.signedMaximalMinor k • u - B.hilbertBurchMinorLin u • Pi.single k 1 := by
    refine funext fun i ↦ ?_; rcases eq_or_ne i k with hik | hik
    · rw [hik]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
      exact mul_left_cancel₀ hBne (signedMaximalMinor_mul_coord_k_eraseRowAdjugateMul B k u)
    · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hik
      rw [mulVec_eraseRowAdjugateMul_succAbove, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, Pi.single_eq_of_ne (Fin.succAbove_ne k r), mul_zero, sub_zero]
  let φ : MvPolynomial σ ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) (Sum.elim (fun p ↦ A p.1 p.2) v)
  have hBA : B.map φ = A := by ext i j; simp [B, φ]
  have hφu : ∀ r, φ (u r) = v r := fun r ↦ by simp [u, φ]
  have hleft : φ ∘ (B *ᵥ B.eraseRowAdjugateMul k u) = A *ᵥ A.eraseRowAdjugateMul k v := by
    ext i; rw [Function.comp_apply, RingHom.map_mulVec, hBA]; congr 1; ext j
    simp only [Function.comp_apply, eraseRowAdjugateMul_def, Pi.smul_apply, smul_eq_mul, map_mul,
      map_pow, map_neg, map_one]; congr 1
    rw [RingHom.map_mulVec, ← RingHom.mapMatrix_apply, φ.map_adjugate, RingHom.mapMatrix_apply,
      ← φ.map_eraseRow, hBA, show φ ∘ k.removeNth u = k.removeNth v from funext fun l ↦ hφu _]
  have hright : φ ∘ (B.signedMaximalMinor k • u - B.hilbertBurchMinorLin u • Pi.single k 1) =
      A.signedMaximalMinor k • v - A.hilbertBurchMinorLin v • Pi.single k 1 := by
    have hminor (r : Fin (n + 1)) : φ (B.signedMaximalMinor r) = A.signedMaximalMinor r := by
      rw [φ.map_signedMaximalMinor, hBA]
    have hlin : φ (B.hilbertBurchMinorLin u) = A.hilbertBurchMinorLin v := by
      simp only [hilbertBurchMinorLin_apply, map_sum, map_mul, hminor, hφu]
    ext i; simp only [Function.comp_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub,
      map_mul, hminor k, hlin, Pi.single_apply, apply_ite φ, map_one, map_zero, hφu]
  rw [← hleft, ← hright, hB_eq]

/-- On `ker A.hilbertBurchMinorLin`,
`A.signedMaximalMinor k • v = A *ᵥ A.eraseRowAdjugateMul k v`. -/
theorem signedMaximalMinor_smul_eq_mulVec (A : Matrix (Fin (n + 1)) (Fin n) R) (k : Fin (n + 1))
    {v : Fin (n + 1) → R} (hv : v ∈ LinearMap.ker A.hilbertBurchMinorLin) :
    A.signedMaximalMinor k • v = A *ᵥ A.eraseRowAdjugateMul k v := by
  rw [mulVec_eraseRowAdjugateMul, LinearMap.mem_ker.mp hv, zero_smul, sub_zero]

/-- For `v ∈ ker A.hilbertBurchMinorLin`, `A.signedMaximalMinor k • v ∈ range A.mulVecLin`. -/
theorem signedMaximalMinor_smul_mem_range_mulVecLin (A : Matrix (Fin (n + 1)) (Fin n) R)
    (k : Fin (n + 1)) {v : Fin (n + 1) → R} (hv : v ∈ LinearMap.ker A.hilbertBurchMinorLin) :
    A.signedMaximalMinor k • v ∈ LinearMap.range A.mulVecLin :=
  ⟨A.eraseRowAdjugateMul k v, (A.signedMaximalMinor_smul_eq_mulVec k hv).symm⟩

/-- Over `[Nontrivial R]`, if no nonunit divides all signed maximal minors, one is nonzero. -/
theorem exists_signedMaximalMinor_ne_zero_of_isRelPrime [Nontrivial R]
    (A : Matrix (Fin (n + 1)) (Fin n) R)
    (hrel : ∀ d : R, (∀ k, d ∣ A.signedMaximalMinor k) → IsUnit d) :
    ∃ k : Fin (n + 1), A.signedMaximalMinor k ≠ 0 := by
  by_contra! hzero; exact not_isUnit_zero (hrel 0 fun k ↦ by rw [hzero k])

private lemma not_injective_of_forall_signedMaximalMinor_eq_zero [Nontrivial R]
    (A : Matrix (Fin (n + 1)) (Fin n) R)
    (hzero : ∀ k : Fin (n + 1), A.signedMaximalMinor k = 0) : ¬ Function.Injective A.mulVecLin := by
  intro hinj
  have hann := A.mulVecLin_injective_iff_annihilator_span_signedMaximalMinor_eq_bot.mp hinj
  have hspan0 : Ideal.span (Set.range A.signedMaximalMinor) = ⊥ :=
    Ideal.span_eq_bot.mpr fun _ ⟨k, hk⟩ ↦ hk ▸ hzero k
  rw [hspan0, Submodule.annihilator_bot] at hann; exact top_ne_bot hann

/-- Over a domain, if some minor is nonzero, `A.mulVecLin` is injective. -/
theorem mulVecLin_injective_of_exists_signedMaximalMinor_ne_zero [IsDomain R]
    (A : Matrix (Fin (n + 1)) (Fin n) R) (hk : ∃ k : Fin (n + 1), A.signedMaximalMinor k ≠ 0) :
    Function.Injective A.mulVecLin := by
  obtain ⟨k, hk⟩ := hk
  refine A.mulVecLin_injective_iff_annihilator_span_signedMaximalMinor_eq_bot.mpr
    (eq_bot_iff.mpr fun r hr ↦ ?_)
  have hmul : r * A.signedMaximalMinor k = 0 := by
    simpa [smul_eq_mul] using Submodule.mem_annihilator.mp hr _ (Ideal.subset_span ⟨k, rfl⟩)
  exact Ideal.mem_bot.mpr ((mul_eq_zero.mp hmul).resolve_right hk)

/-- Over a domain, if no nonunit divides all signed maximal minors, `A.mulVecLin` is injective. -/
theorem mulVecLin_injective_of_isRelPrime_signedMaximalMinor [IsDomain R]
    (A : Matrix (Fin (n + 1)) (Fin n) R)
    (hrel : ∀ d : R, (∀ k, d ∣ A.signedMaximalMinor k) → IsUnit d) :
    Function.Injective A.mulVecLin :=
  A.mulVecLin_injective_of_exists_signedMaximalMinor_ne_zero
    (A.exists_signedMaximalMinor_ne_zero_of_isRelPrime hrel)

/-- **Burch–Eisenbud UFD Converse Hilbert–Burch Theorem.** Over a UFD `R`, if no nonunit divides
all signed maximal minors of `A`, then `Function.Exact A.mulVecLin A.hilbertBurchMinorLin`. -/
theorem exact_mulVecLin_hilbertBurchMinorLin_of_isRelPrime [IsDomain R]
    [UniqueFactorizationMonoid R] (A : Matrix (Fin (n + 1)) (Fin n) R)
    (hrel : ∀ d : R, (∀ k, d ∣ A.signedMaximalMinor k) → IsUnit d) :
    Function.Exact A.mulVecLin A.hilbertBurchMinorLin := by
  rw [LinearMap.exact_iff]; refine le_antisymm ?_ A.range_mulVecLin_le_ker_hilbertBurchMinorLin
  intro v hv
  let S : Set R := {c : R | c ≠ 0 ∧ c • v ∈ LinearMap.range A.mulVecLin}
  obtain ⟨k₀, hk₀⟩ := A.exists_signedMaximalMinor_ne_zero_of_isRelPrime hrel
  have hSne : S.Nonempty :=
    ⟨A.signedMaximalMinor k₀, hk₀, A.signedMaximalMinor_smul_mem_range_mulVecLin k₀ hv⟩
  obtain ⟨c₀, ⟨hc₀_ne, hc₀_mem⟩, hc₀_min⟩ := (wellFounded_dvdNotUnit (α := R)).has_min S hSne
  by_cases hc₀_unit : IsUnit c₀
  · obtain ⟨u, rfl⟩ := hc₀_unit; obtain ⟨w, hw⟩ := hc₀_mem; refine ⟨u⁻¹ • w, ?_⟩
    rw [mulVecLin_apply, mulVec_smul, ← mulVecLin_apply, hw, Units.smul_def, smul_smul,
      Units.inv_mul, one_smul]
  · exfalso
    obtain ⟨p, hp_irr, c₁, hc₀_eq⟩ := WfDvdMonoid.exists_irreducible_factor hc₀_unit hc₀_ne
    have hc₁_ne : c₁ ≠ 0 := fun h ↦ hc₀_ne (by simp [hc₀_eq, h])
    have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
    have hk_ex : ∃ k : Fin (n + 1), ¬ p ∣ A.signedMaximalMinor k := by
      by_contra! hall; exact hp_irr.not_isUnit (hrel p hall)
    obtain ⟨k, hk⟩ := hk_ex
    have hk_det : ¬ p ∣ (A.eraseRow k).det := fun hd ↦
      hk (by rw [signedMaximalMinor_def]; exact hd.mul_left _)
    obtain ⟨w, hw⟩ := hc₀_mem
    have herase : (A.eraseRow k) *ᵥ w = p • (c₁ • k.removeNth v) := by
      ext r; simp only [Pi.smul_apply, smul_eq_mul, Fin.removeNth_apply]
      simpa [mulVecLin_apply, mulVec, dotProduct, hc₀_eq, mul_assoc] using
        congrFun hw (k.succAbove r)
    have hadj : (A.eraseRow k).det • w = p • ((A.eraseRow k).adjugate *ᵥ (c₁ • k.removeNth v)) := by
      have hmul := congrArg ((A.eraseRow k).adjugate *ᵥ ·) herase
      rwa [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_smul] at hmul
    have hpdvd_w : ∀ j : Fin n, p ∣ w j := fun j ↦ by
      have hj : (A.eraseRow k).det * w j =
          p * ((A.eraseRow k).adjugate *ᵥ (c₁ • k.removeNth v)) j := by
        simpa [Pi.smul_apply, smul_eq_mul] using congrFun hadj j
      exact (hp_prime.dvd_or_dvd ⟨_, hj⟩).resolve_left hk_det
    choose w' hw' using hpdvd_w
    have hw_eq : w = p • w' := funext fun j ↦ by simp [hw' j]
    have hc₁_mem : c₁ • v ∈ LinearMap.range A.mulVecLin := by
      refine ⟨w', funext fun i ↦ ?_⟩
      have hi := congrFun hw i
      rw [mulVecLin_apply, hw_eq, mulVec_smul, Pi.smul_apply, smul_eq_mul, hc₀_eq, mul_smul,
        Pi.smul_apply, smul_eq_mul] at hi
      exact mul_left_cancel₀ hp_irr.ne_zero hi
    exact hc₀_min c₁ ⟨hc₁_ne, hc₁_mem⟩ ⟨hc₁_ne, p, hp_irr.not_isUnit, by rw [hc₀_eq, mul_comm]⟩

/-- **Burch–Eisenbud necessity into a torsion-free target.** -/
theorem isRelPrime_signedMaximalMinor_of_injective_of_exact {M : Type*} [IsDomain R]
    [UniqueFactorizationMonoid R] [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M]
    (A : Matrix (Fin (n + 1)) (Fin n) R) {φ : (Fin (n + 1) → R) →ₗ[R] M}
    (hinj : Function.Injective A.mulVecLin) (hexact : Function.Exact A.mulVecLin φ) :
    ∀ d : R, (∀ k, d ∣ A.signedMaximalMinor k) → IsUnit d := by
  intro d hd; by_cases hd0 : d = 0
  · exact absurd hinj (A.not_injective_of_forall_signedMaximalMinor_eq_zero fun k ↦ by
      simpa [hd0] using hd k)
  · by_contra hnu
    obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hd0
    have hIp_prime : (Ideal.span ({p} : Set R)).IsPrime :=
      (Ideal.span_singleton_prime hp_irr.ne_zero).mpr
        (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr)
    let π := Ideal.Quotient.mk (Ideal.span ({p} : Set R))
    let Abar : Matrix (Fin (n + 1)) (Fin n) (R ⧸ Ideal.span ({p} : Set R)) := A.map π
    have hAbar_zero : ∀ k, Abar.signedMaximalMinor k = 0 := fun k ↦ by
      rw [← π.map_signedMaximalMinor A k]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hp_dvd.trans (hd k)))
    have hnot_inj : ¬ Function.Injective Abar.mulVecLin :=
      Abar.not_injective_of_forall_signedMaximalMinor_eq_zero hAbar_zero
    rw [injective_iff_map_eq_zero] at hnot_inj; push Not at hnot_inj
    obtain ⟨wbar, hwbar_ker, hwbar_ne⟩ := hnot_inj
    choose w hw using fun j : Fin n ↦ Ideal.Quotient.mk_surjective (wbar j)
    have hAw_mem : ∀ i : Fin (n + 1), (A *ᵥ w) i ∈ Ideal.span ({p} : Set R) := fun i ↦ by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simpa [Abar, π, mulVec, dotProduct, hw] using congrFun hwbar_ker i
    choose u hu using fun i ↦ Ideal.mem_span_singleton.mp (hAw_mem i)
    have hAw_eq : A *ᵥ w = p • u := funext fun i ↦ by simp [hu i]
    have hφu : u ∈ LinearMap.ker φ := LinearMap.mem_ker.mpr <| by
      have hpu : p • φ u = 0 := by
        rw [← map_smul, ← hAw_eq]
        exact LinearMap.mem_ker.mp ((LinearMap.exact_iff.mp hexact).symm.le ⟨w, rfl⟩)
      exact (smul_eq_zero.mp hpu).resolve_left hp_irr.ne_zero
    obtain ⟨w', hw'⟩ := (LinearMap.exact_iff.mp hexact).le hφu
    have hww' : w = p • w' := hinj <| by rw [mulVecLin_apply, hAw_eq, map_smul, hw']
    apply hwbar_ne; ext j
    have hj : π (w j) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr <|
      Ideal.mem_span_singleton.mpr ⟨w' j, by simpa using congrFun hww' j⟩
    rwa [hw j] at hj

/-- **Burch–Eisenbud UFD Exactness Equivalence.** -/
theorem injective_and_exact_hilbertBurch_iff_isRelPrime [IsDomain R] [UniqueFactorizationMonoid R]
    (A : Matrix (Fin (n + 1)) (Fin n) R) :
    (Function.Injective A.mulVecLin ∧ Function.Exact A.mulVecLin A.hilbertBurchMinorLin) ↔
      ∀ d : R, (∀ k, d ∣ A.signedMaximalMinor k) → IsUnit d :=
  ⟨fun ⟨hinj, hex⟩ ↦ A.isRelPrime_signedMaximalMinor_of_injective_of_exact hinj hex,
    fun hrel ↦ ⟨A.mulVecLin_injective_of_isRelPrime_signedMaximalMinor hrel,
      A.exact_mulVecLin_hilbertBurchMinorLin_of_isRelPrime hrel⟩⟩

end Multiplier

section Proportionality

variable {R : Type*} [CommRing R] {n : ℕ}

/-- **Forward minor proportionality.** Over any `CommRing`, if `∀ j, ∑ k, f k * A k j = 0`, then
`f i * A.signedMaximalMinor k = f k * A.signedMaximalMinor i`. -/
theorem mulVec_ker_transpose_relation (A : Matrix (Fin (n + 1)) (Fin n) R) {f : Fin (n + 1) → R}
    (hf : ∀ j : Fin n, ∑ k : Fin (n + 1), f k * A k j = 0) (i k : Fin (n + 1)) :
    f i * A.signedMaximalMinor k = f k * A.signedMaximalMinor i := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) R := appendCol A (Pi.single i 1)
  have hfM : f ᵥ* M = f i • Pi.single (Fin.last n) 1 := by
    ext c; refine Fin.lastCases ?_ (fun j ↦ ?_) c
    · simp [vecMul, dotProduct, M, Pi.single_apply]
    · simp only [vecMul, dotProduct, M, appendCol_castSucc, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne (Fin.castSucc_ne_last j), mul_zero]; exact hf j
  have hadj : (f ᵥ* M) ᵥ* M.adjugate = M.det • f := by
    rw [vecMul_vecMul, mul_adjugate, vecMul_smul, vecMul_one]
  have hk := congrFun hadj k
  have hsingle : (Pi.single (Fin.last n) (1 : R) ᵥ* M.adjugate) k = M.adjugate (Fin.last n) k := by
    simp [vecMul, dotProduct, Pi.single_apply]
  rw [hfM, smul_vecMul, Pi.smul_apply, smul_eq_mul, hsingle, adjugate_fin_succ_eq_det_submatrix,
    Fin.val_last, add_comm, pow_add, eraseRow_appendCol_submatrix_last, mul_assoc ((-1 : R) ^ n),
    ← signedMaximalMinor_def,
    show M.det = (-1 : R) ^ n * A.signedMaximalMinor i from det_appendCol_single_one A i] at hk
  have hscaled : (-1 : R) ^ n * (f i * A.signedMaximalMinor k) =
      (-1 : R) ^ n * (f k * A.signedMaximalMinor i) := by
    rw [Pi.smul_apply, smul_eq_mul] at hk; linear_combination hk
  have hmul := congrArg (((-1 : R) ^ n) * ·) hscaled
  simpa only [← mul_assoc, neg_one_pow_mul_self, one_mul] using hmul

private lemma dvd_of_forall_dvd_mul_signedMaximalMinor [IsDomain R] [UniqueFactorizationMonoid R]
    (A : Matrix (Fin (n + 1)) (Fin n) R)
    (hrel : ∀ d : R, (∀ k, d ∣ A.signedMaximalMinor k) → IsUnit d) (d : R) (hd : d ≠ 0) :
    ∀ x : R, (∀ k : Fin (n + 1), d ∣ x * A.signedMaximalMinor k) → d ∣ x := by
  induction d using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl hd
  | unit _ hu => intro _ _; exact hu.dvd
  | mul d p hne hp_irr ih =>
    intro x hx
    have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
    have hk_ex : ∃ k : Fin (n + 1), ¬ p ∣ A.signedMaximalMinor k := by
      by_contra! hall; exact hp_irr.not_isUnit (hrel p hall)
    obtain ⟨k, hk⟩ := hk_ex
    obtain ⟨x', rfl⟩ := (hp_prime.dvd_or_dvd ((dvd_mul_right p d).trans (hx k))).resolve_right hk
    have hcx' : ∀ r : Fin (n + 1), d ∣ x' * A.signedMaximalMinor r := fun r ↦ by
      have hr := hx r; rw [mul_assoc p x' (A.signedMaximalMinor r)] at hr
      exact (mul_dvd_mul_iff_left hp_irr.ne_zero).mp hr
    exact mul_dvd_mul_left p (ih hne x' hcx')

/-- **UFD Hilbert–Burch proportionality theorem.** -/
theorem exists_eq_smul_signedMaximalMinor_of_isRelPrime [IsDomain R] [UniqueFactorizationMonoid R]
    (A : Matrix (Fin (n + 1)) (Fin n) R)
    (hrel : ∀ d : R, (∀ k, d ∣ A.signedMaximalMinor k) → IsUnit d) {f : Fin (n + 1) → R}
    (hf : ∀ j : Fin n, ∑ k : Fin (n + 1), f k * A k j = 0) :
    ∃ c : R, f = c • A.signedMaximalMinor := by
  obtain ⟨k₀, hk₀⟩ := A.exists_signedMaximalMinor_ne_zero_of_isRelPrime hrel
  have hm_dvd : ∀ k : Fin (n + 1), A.signedMaximalMinor k₀ ∣ f k₀ * A.signedMaximalMinor k :=
    fun k ↦ ⟨f k, by simpa [mul_comm] using A.mulVec_ker_transpose_relation hf k₀ k⟩
  obtain ⟨c, hc⟩ := dvd_of_forall_dvd_mul_signedMaximalMinor A hrel (A.signedMaximalMinor k₀) hk₀
    (f k₀) hm_dvd
  refine ⟨c, funext fun i ↦ ?_⟩
  have hi := A.mulVec_ker_transpose_relation hf i k₀; rw [hc] at hi
  exact mul_right_cancel₀ hk₀ (by rw [Pi.smul_apply, smul_eq_mul]; linear_combination hi)

/-- Uniqueness-bundled version of `Matrix.exists_eq_smul_signedMaximalMinor_of_isRelPrime`. -/
theorem existsUnique_eq_smul_signedMaximalMinor_of_isRelPrime [IsDomain R]
    [UniqueFactorizationMonoid R] (A : Matrix (Fin (n + 1)) (Fin n) R)
    (hrel : ∀ d : R, (∀ k, d ∣ A.signedMaximalMinor k) → IsUnit d) {f : Fin (n + 1) → R}
    (hf : ∀ j : Fin n, ∑ k : Fin (n + 1), f k * A k j = 0) :
    ∃! c : R, f = c • A.signedMaximalMinor := by
  obtain ⟨c, rfl⟩ := A.exists_eq_smul_signedMaximalMinor_of_isRelPrime hrel hf
  refine ⟨c, rfl, fun c' hc' ↦ ?_⟩
  obtain ⟨k₀, hk₀⟩ := A.exists_signedMaximalMinor_ne_zero_of_isRelPrime hrel
  exact mul_right_cancel₀ hk₀ (by simpa [Pi.smul_apply, smul_eq_mul] using congrFun hc'.symm k₀)

/-- Over a UFD `R`, if no nonunit divides all signed maximal minors and `φ.comp A.mulVecLin = 0`,
then `φ = c • A.hilbertBurchMinorLin` for some `c : R`. -/
theorem exists_eq_smul_hilbertBurchMinorLin_of_comp_eq_zero [IsDomain R]
    [UniqueFactorizationMonoid R] (A : Matrix (Fin (n + 1)) (Fin n) R)
    (hrel : ∀ d : R, (∀ k, d ∣ A.signedMaximalMinor k) → IsUnit d)
    {φ : (Fin (n + 1) → R) →ₗ[R] R} (hcomp : φ.comp A.mulVecLin = 0) :
    ∃ c : R, φ = c • A.hilbertBurchMinorLin := by
  let f : Fin (n + 1) → R := fun k ↦ φ (Pi.single k 1)
  have hf : ∀ j : Fin n, ∑ k : Fin (n + 1), f k * A k j = 0 := fun j ↦ by
    have hj := LinearMap.congr_fun hcomp (Pi.single j 1)
    have hcol : A.mulVecLin (Pi.single j 1) = ∑ k : Fin (n + 1), A k j • Pi.single k 1 := by
      ext i; simp [mulVec, dotProduct, Finset.sum_apply, Pi.single_apply]
    rw [LinearMap.comp_apply, LinearMap.zero_apply, hcol, map_sum] at hj
    simpa [f, smul_eq_mul, mul_comm] using hj
  obtain ⟨c, hc⟩ := A.exists_eq_smul_signedMaximalMinor_of_isRelPrime hrel hf
  refine ⟨c, LinearMap.ext fun v ↦ ?_⟩
  have hv : v = ∑ k : Fin (n + 1), v k • Pi.single k 1 := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum, LinearMap.smul_apply, hilbertBurchMinorLin_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul, show φ (Pi.single k 1) = f k from rfl, congrFun hc k,
    Pi.smul_apply, smul_eq_mul]; ring

/-- **Hilbert–Burch ideal factorization.** If `R^n →[A] R^{n+1} →[φ] R` is a complex over a UFD
whose signed maximal minors have no nonunit common divisor, then `range φ = (c) * I_n(A)`. -/
theorem range_eq_span_mul_span_signedMaximalMinor [IsDomain R] [UniqueFactorizationMonoid R]
    (A : Matrix (Fin (n + 1)) (Fin n) R)
    (hrel : ∀ d : R, (∀ k, d ∣ A.signedMaximalMinor k) → IsUnit d)
    {φ : (Fin (n + 1) → R) →ₗ[R] R} (hcomp : φ.comp A.mulVecLin = 0) :
    ∃ c : R, LinearMap.range φ =
      Ideal.span {c} * Ideal.span (Set.range A.signedMaximalMinor) := by
  obtain ⟨c, rfl⟩ := A.exists_eq_smul_hilbertBurchMinorLin_of_comp_eq_zero hrel hcomp
  refine ⟨c, ?_⟩; rw [← A.range_hilbertBurchMinorLin]
  refine le_antisymm ?_ (Ideal.mul_le.mpr ?_)
  · rintro _ ⟨v, rfl⟩; exact Ideal.mul_mem_mul (Ideal.subset_span rfl) ⟨v, rfl⟩
  · intro r hr s hs
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hr; obtain ⟨v, rfl⟩ := hs
    refine ⟨q • v, by simp only [LinearMap.smul_apply, smul_eq_mul, map_smul]; ring⟩

end Proportionality

end AdjugateAndExactness

section GradedMultiplicity

/-- Degree of the `k`-th signed maximal minor for row degrees `d` and column degrees `b`. -/
def hilbertBurchMinorDegree {n : ℕ} (d : Fin (n + 1) → ℤ) (b : Fin n → ℤ) (k : Fin (n + 1)) : ℤ :=
  (∑ j : Fin n, b j) - (∑ i : Fin (n + 1), d i) + d k

theorem hilbertBurchMinorDegree_def {n : ℕ} (d : Fin (n + 1) → ℤ) (b : Fin n → ℤ)
    (k : Fin (n + 1)) :
    hilbertBurchMinorDegree d b k = (∑ j : Fin n, b j) - (∑ i : Fin (n + 1), d i) + d k := rfl

/-- **Shift-balance criterion.** `hilbertBurchMinorDegree d b k = d k ↔ ∑ j, b j = ∑ i, d i`. -/
theorem hilbertBurchMinorDegree_eq_iff {n : ℕ} (d : Fin (n + 1) → ℤ) (b : Fin n → ℤ)
    (k : Fin (n + 1)) :
    hilbertBurchMinorDegree d b k = d k ↔ ∑ j : Fin n, b j = ∑ i : Fin (n + 1), d i := by
  rw [hilbertBurchMinorDegree_def]; omega

@[simp]
theorem hilbertBurchMinorDegree_of_sum_eq {n : ℕ} {d : Fin (n + 1) → ℤ} {b : Fin n → ℤ}
    (h : ∑ j : Fin n, b j = ∑ i : Fin (n + 1), d i) (k : Fin (n + 1)) :
    hilbertBurchMinorDegree d b k = d k := (hilbertBurchMinorDegree_eq_iff d b k).mpr h

/-- Codimension-two Hilbert–Burch degree `((∑ j, b j ^ 2) - ∑ i, d i ^ 2) / 2` in `ℚ`. -/
def hilbertBurchDegree {n : ℕ} (d : Fin (n + 1) → ℤ) (b : Fin n → ℤ) : ℚ :=
  ((∑ j : Fin n, (b j : ℚ) ^ 2) - ∑ i : Fin (n + 1), (d i : ℚ) ^ 2) / 2

theorem hilbertBurchDegree_def {n : ℕ} (d : Fin (n + 1) → ℤ) (b : Fin n → ℤ) :
    hilbertBurchDegree d b =
      ((∑ j : Fin n, (b j : ℚ) ^ 2) - ∑ i : Fin (n + 1), (d i : ℚ) ^ 2) / 2 := rfl

/-- Multiplicity identity `2 * hilbertBurchDegree d b = (∑ j, b j ^ 2) - ∑ i, d i ^ 2` in `ℚ`. -/
theorem two_mul_hilbertBurchDegree {n : ℕ} (d : Fin (n + 1) → ℤ) (b : Fin n → ℤ) :
    2 * hilbertBurchDegree d b =
      (∑ j : Fin n, (b j : ℚ) ^ 2) - ∑ i : Fin (n + 1), (d i : ℚ) ^ 2 := by
  rw [hilbertBurchDegree_def]; ring

/-- Exact integer codimension-two Hilbert–Burch multiplicity defined via `x * (x - 1)`. -/
def hilbertBurchIntDegree {n : ℕ} (d : Fin (n + 1) → ℤ) (b : Fin n → ℤ) : ℤ :=
  ((∑ j : Fin n, b j * (b j - 1)) - ∑ i : Fin (n + 1), d i * (d i - 1)) / 2

theorem hilbertBurchIntDegree_def {n : ℕ} (d : Fin (n + 1) → ℤ) (b : Fin n → ℤ) :
    hilbertBurchIntDegree d b =
      ((∑ j : Fin n, b j * (b j - 1)) - ∑ i : Fin (n + 1), d i * (d i - 1)) / 2 := rfl

private lemma even_sum_mul_pred {m : ℕ} (f : Fin m → ℤ) : (2 : ℤ) ∣ ∑ j : Fin m, f j * (f j - 1) :=
  Finset.dvd_sum fun j _ ↦ by
    rcases Int.even_or_odd (f j) with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k * (f j - 1), by rw [hk]; ring⟩
    · exact ⟨f j * k, by rw [hk]; ring⟩

private lemma sum_sq_sub_sum_sq_eq_sum_mul_pred {n : ℕ} {d : Fin (n + 1) → ℤ} {b : Fin n → ℤ}
    (h : ∑ j : Fin n, b j = ∑ i : Fin (n + 1), d i) :
    (∑ j : Fin n, b j ^ 2) - ∑ i : Fin (n + 1), d i ^ 2 =
      (∑ j : Fin n, b j * (b j - 1)) - ∑ i : Fin (n + 1), d i * (d i - 1) := by
  have hsub (m : ℕ) (f : Fin m → ℤ) :
      ∑ j : Fin m, f j * (f j - 1) = (∑ j : Fin m, f j ^ 2) - ∑ j : Fin m, f j := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, ← sq]
  rw [hsub _ b, hsub _ d, h]; ring

/-- Under shift balance `∑ j, b j = ∑ i, d i`, `(∑ j, b j ^ 2) - ∑ i, d i ^ 2` is even in `ℤ`. -/
theorem even_sum_sq_sub_sum_sq_of_sum_eq {n : ℕ} {d : Fin (n + 1) → ℤ} {b : Fin n → ℤ}
    (h : ∑ j : Fin n, b j = ∑ i : Fin (n + 1), d i) :
    (2 : ℤ) ∣ (∑ j : Fin n, b j ^ 2) - ∑ i : Fin (n + 1), d i ^ 2 := by
  rw [sum_sq_sub_sum_sq_eq_sum_mul_pred h]
  exact dvd_sub (even_sum_mul_pred b) (even_sum_mul_pred d)

/-- Under shift balance, `2 * hilbertBurchIntDegree d b = (∑ j, b j ^ 2) - ∑ i, d i ^ 2` in `ℤ`. -/
theorem two_mul_hilbertBurchIntDegree_of_sum_eq {n : ℕ} {d : Fin (n + 1) → ℤ} {b : Fin n → ℤ}
    (h : ∑ j : Fin n, b j = ∑ i : Fin (n + 1), d i) :
    2 * hilbertBurchIntDegree d b = (∑ j : Fin n, b j ^ 2) - ∑ i : Fin (n + 1), d i ^ 2 := by
  rw [hilbertBurchIntDegree,
    Int.mul_ediv_cancel' (dvd_sub (even_sum_mul_pred b) (even_sum_mul_pred d)),
    sum_sq_sub_sum_sq_eq_sum_mul_pred h]

/-- Under shift balance, `(hilbertBurchIntDegree d b : ℚ) = hilbertBurchDegree d b`. -/
theorem cast_hilbertBurchIntDegree_of_sum_eq {n : ℕ} {d : Fin (n + 1) → ℤ} {b : Fin n → ℤ}
    (h : ∑ j : Fin n, b j = ∑ i : Fin (n + 1), d i) :
    (hilbertBurchIntDegree d b : ℚ) = hilbertBurchDegree d b := by
  have hq : (2 : ℚ) * (hilbertBurchIntDegree d b : ℚ) =
      (∑ j : Fin n, (b j : ℚ) ^ 2) - ∑ i : Fin (n + 1), (d i : ℚ) ^ 2 := by
    exact_mod_cast two_mul_hilbertBurchIntDegree_of_sum_eq h
  rw [hilbertBurchDegree_def, ← hq]; ring

/-- If each nonzero entry `A i j` is homogeneous of degree `b j - d i`, then
`A.signedMaximalMinor k` is homogeneous of degree `hilbertBurchMinorDegree d b k`. -/
theorem isHomogeneous_signedMaximalMinor {σ R₀ : Type*} [CommRing R₀] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin n) (MvPolynomial σ R₀))
    (d : Fin (n + 1) → ℤ) (b : Fin n → ℤ) (a : Fin (n + 1) → Fin n → ℕ)
    (hA : ∀ i j, (A i j).IsHomogeneous (a i j))
    (hbal : ∀ i j, A i j ≠ 0 → (a i j : ℤ) = b j - d i)
    (k : Fin (n + 1)) (m : ℕ) (hm : (m : ℤ) = hilbertBurchMinorDegree d b k) :
    (A.signedMaximalMinor k).IsHomogeneous m := by
  rw [signedMaximalMinor_def, det_apply,
    show (-1 : MvPolynomial σ R₀) ^ (k : ℕ) = MvPolynomial.C ((-1 : R₀) ^ (k : ℕ)) by
      simp only [map_pow, map_neg, map_one]]
  refine MvPolynomial.IsHomogeneous.C_mul ?_ _
  rw [← MvPolynomial.mem_homogeneousSubmodule]
  have hsign (τ : Equiv.Perm (Fin n)) (P : MvPolynomial σ R₀) :
      Equiv.Perm.sign τ • P = ((Equiv.Perm.sign τ : ℤ) : R₀) • P := by
    simp [Units.smul_def, Int.cast_smul_eq_zsmul]
  refine Submodule.sum_mem _ fun τ _ ↦ (hsign τ _).symm ▸ Submodule.smul_mem _ _ ?_
  by_cases hzero : ∃ r : Fin n, A.eraseRow k (τ r) r = 0
  · obtain ⟨r, hr⟩ := hzero
    rw [Finset.prod_eq_zero (f := fun i ↦ A.eraseRow k (τ i) i) (Finset.mem_univ r) hr]
    exact Submodule.zero_mem _
  · push Not at hzero
    have hdeg_sum : ∑ r : Fin n, a (k.succAbove (τ r)) r = m := by
      refine Nat.cast_inj (R := ℤ).mp ?_
      rw [Nat.cast_sum, hm, hilbertBurchMinorDegree_def]
      have hcast : ∑ r : Fin n, (a (k.succAbove (τ r)) r : ℤ) =
          ∑ r : Fin n, (b r - d (k.succAbove (τ r))) :=
        Finset.sum_congr rfl fun r _ ↦ hbal _ _ (hzero r)
      have hperm : ∑ r : Fin n, d (k.succAbove (τ r)) = ∑ r : Fin n, d (k.succAbove r) :=
        Fintype.sum_equiv (τ : Fin n ≃ Fin n) _ (fun x ↦ d (k.succAbove x)) fun _ ↦ rfl
      rw [hcast, Finset.sum_sub_distrib, hperm, Fin.sum_univ_succAbove d k]; ring
    rw [MvPolynomial.mem_homogeneousSubmodule]
    simpa only [hdeg_sum] using
      MvPolynomial.IsHomogeneous.prod Finset.univ (fun r ↦ A.eraseRow k (τ r) r)
        (fun r ↦ a (k.succAbove (τ r)) r) fun r _ ↦ hA _ _

end GradedMultiplicity

section Witnesses

private theorem not_exact_of_mem_ker_not_mem_range {R : Type*} [CommRing R] {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) R) (φ : (Fin m → R) →ₗ[R] R) (v : Fin m → R)
    (hker : v ∈ LinearMap.ker φ) (hrange : v ∉ LinearMap.range B.mulVecLin) :
    ¬ Function.Exact B.mulVecLin φ :=
  fun hex ↦ hrange ((LinearMap.exact_iff.mp hex).le hker)

private theorem isUnit_of_dvd_X_fin_two {d : MvPolynomial (Fin 2) ℚ}
    (hd0 : d ∣ MvPolynomial.X 0) (hd1 : d ∣ MvPolynomial.X 1) : IsUnit d := by
  have hd_ne : d ≠ 0 := fun h ↦ by obtain ⟨q, hq⟩ := hd0; simp [h] at hq
  have hdeg (i j : Fin 2) (hij : i ≠ j) (hdj : d ∣ MvPolynomial.X j) : d.degreeOf i = 0 := by
    obtain ⟨q, hq⟩ := hdj
    have hq_ne : q ≠ 0 := fun h ↦ by simp [h] at hq
    have h := congrArg (MvPolynomial.degreeOf i) hq
    rw [MvPolynomial.degreeOf_mul_eq hd_ne hq_ne, MvPolynomial.degreeOf_X_of_ne hij] at h; omega
  have hdegs : d.degrees = 0 := Multiset.ext.mpr fun i ↦ by
    rw [← MvPolynomial.degreeOf_def, Multiset.count_zero]
    fin_cases i <;> [exact hdeg 0 1 (by decide) hd1; exact hdeg 1 0 (by decide) hd0]
  have htot : d.totalDegree = 0 :=
    Nat.eq_zero_of_le_zero (d.totalDegree_le_degrees_card.trans (by simp [hdegs]))
  have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htot
  have hc0 : d.coeff 0 ≠ 0 := fun h ↦ hd_ne (by simpa [h] using hC)
  rw [hC]; exact IsUnit.map MvPolynomial.C (isUnit_iff_ne_zero.mpr hc0)

/-- **Positive UFD witness over `ℚ[X₀, X₁]`.** The Koszul column `[X₀, X₁]ᵀ` resolves `(X₀, X₁)`
with `Fitt₀ = ⊥` and `Fitt₁ = (X₀, X₁)`, and forces every row syzygy to be `c • (X₁, -X₀)`. -/
theorem hilbertBurch_mvPolynomial_exact_witness :
    let R := MvPolynomial (Fin 2) ℚ
    let A : Matrix (Fin 2) (Fin 1) R :=
      Matrix.of fun i _ ↦ ![MvPolynomial.X 0, MvPolynomial.X 1] i
    A.signedMaximalMinor 0 = MvPolynomial.X 1 ∧ A.signedMaximalMinor 1 = -(MvPolynomial.X 0) ∧
      (∀ d : R, (∀ k, d ∣ A.signedMaximalMinor k) → IsUnit d) ∧
      Function.Injective A.mulVecLin ∧ Function.Exact A.mulVecLin A.hilbertBurchMinorLin ∧
      (Ideal.span (Set.range A.signedMaximalMinor)).annihilator = ⊥ ∧
      (∀ f : Fin 2 → R, (∀ j, ∑ k, f k * A k j = 0) → ∃ c : R, f = c • A.signedMaximalMinor) ∧
      (let M := LinearMap.range A.hilbertBurchMinorLin
       let π := A.hilbertBurchMinorLin.rangeRestrict
       have : Module.Finite R M :=
         Module.Finite.of_surjective π A.hilbertBurchMinorLin.surjective_rangeRestrict
       TauCeti.fittingIdeal R M 0 = ⊥ ∧
         TauCeti.fittingIdeal R M 1 = Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1}) := by
  dsimp only; let R := MvPolynomial (Fin 2) ℚ
  let A : Matrix (Fin 2) (Fin 1) R := Matrix.of fun i _ ↦ ![MvPolynomial.X 0, MvPolynomial.X 1] i
  have hm0 : A.signedMaximalMinor 0 = MvPolynomial.X 1 := by simp [A]
  have hm1 : A.signedMaximalMinor 1 = -(MvPolynomial.X 0) := by simp [A]
  have hrel : ∀ d : R, (∀ k, d ∣ A.signedMaximalMinor k) → IsUnit d := fun d hd ↦
    isUnit_of_dvd_X_fin_two (dvd_neg.mp (hm1 ▸ hd 1)) (hm0 ▸ hd 0)
  have hinj := A.mulVecLin_injective_of_isRelPrime_signedMaximalMinor hrel
  have hex := A.exact_mulVecLin_hilbertBurchMinorLin_of_isRelPrime hrel
  refine ⟨hm0, hm1, hrel, hinj, hex,
    A.mulVecLin_injective_iff_annihilator_span_signedMaximalMinor_eq_bot.mp hinj,
    fun _ hf ↦ A.exists_eq_smul_signedMaximalMinor_of_isRelPrime hrel hf, ?_⟩
  let M := LinearMap.range A.hilbertBurchMinorLin
  let π := A.hilbertBurchMinorLin.rangeRestrict
  have : Module.Finite R M :=
    Module.Finite.of_surjective π A.hilbertBurchMinorLin.surjective_rangeRestrict
  have hexπ : Function.Exact A.mulVecLin π := by
    rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict]; exact LinearMap.exact_iff.mp hex
  refine ⟨A.fittingIdeal_zero_eq_bot_of_exact hexπ A.hilbertBurchMinorLin.surjective_rangeRestrict,
    ?_⟩
  rw [A.fittingIdeal_one_eq_span_signedMaximalMinor hexπ
    A.hilbertBurchMinorLin.surjective_rangeRestrict]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨k, rfl⟩; fin_cases k
    · simpa [hm0] using Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    · simpa [hm1] using
        neg_mem (Ideal.subset_span (Set.mem_insert (MvPolynomial.X 0 : R) {MvPolynomial.X 1}))
  · rintro _ (rfl | rfl)
    · rw [← neg_neg (MvPolynomial.X 0), ← hm1]; exact neg_mem (Ideal.subset_span ⟨1, rfl⟩)
    · rw [← hm0]; exact Ideal.subset_span ⟨0, rfl⟩

/-- **Negative UFD sharpness witness over `ℚ[X₀, X₁]`.** `[X₀ X₁, X₀²]ᵀ` is injective on columns
yet shares the nonunit factor `X₀` and fails exactness at `(X₁, X₀)`. -/
theorem hilbertBurch_mvPolynomial_nonexact_witness :
    let R := MvPolynomial (Fin 2) ℚ
    let B : Matrix (Fin 2) (Fin 1) R :=
      Matrix.of fun i _ ↦ ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 0 ^ 2] i
    B.signedMaximalMinor 0 = MvPolynomial.X 0 ^ 2 ∧
      B.signedMaximalMinor 1 = -(MvPolynomial.X 0 * MvPolynomial.X 1) ∧
      (∀ k, MvPolynomial.X 0 ∣ B.signedMaximalMinor k) ∧ ¬ IsUnit (MvPolynomial.X 0 : R) ∧
      Function.Injective B.mulVecLin ∧ ¬ Function.Exact B.mulVecLin B.hilbertBurchMinorLin := by
  dsimp only; let R := MvPolynomial (Fin 2) ℚ
  let B : Matrix (Fin 2) (Fin 1) R :=
    Matrix.of fun i _ ↦ ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 0 ^ 2] i
  have hm0 : B.signedMaximalMinor 0 = MvPolynomial.X 0 ^ 2 := by simp [B]
  have hm1 : B.signedMaximalMinor 1 = -(MvPolynomial.X 0 * MvPolynomial.X 1) := by simp [B]
  have hdvd : ∀ k, MvPolynomial.X 0 ∣ B.signedMaximalMinor k := fun k ↦ by
    fin_cases k <;> simp [hm0, hm1, sq]
  have hnu : ¬ IsUnit (MvPolynomial.X 0 : R) := fun hu ↦ by
    have h0 := congrArg (MvPolynomial.eval (0 : Fin 2 → ℚ)) (isUnit_iff_dvd_one.mp hu).choose_spec
    simp at h0
  have hinj : Function.Injective B.mulVecLin :=
    B.mulVecLin_injective_of_exists_signedMaximalMinor_ne_zero
      ⟨0, by rw [hm0]; exact pow_ne_zero 2 (MvPolynomial.X_ne_zero 0)⟩
  let v : Fin 2 → R := ![MvPolynomial.X 1, MvPolynomial.X 0]
  have hv_ker : v ∈ LinearMap.ker B.hilbertBurchMinorLin := by
    rw [LinearMap.mem_ker, hilbertBurchMinorLin_apply, Fin.sum_univ_two, hm0, hm1]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hv_range : v ∉ LinearMap.range B.mulVecLin := by
    rintro ⟨w, hw⟩; have hrow := congrArg (MvPolynomial.eval ![0, 1]) (congrFun hw 0)
    simp [B, v, mulVec, dotProduct] at hrow
  exact ⟨hm0, hm1, hdvd, hnu, hinj, not_exact_of_mem_ker_not_mem_range B _ v hv_ker hv_range⟩

/-- **Zero-divisor exact witness (`(2, 3)ᵀ` over `ZMod 6`).** -/
theorem hilbertBurch_zmod_six_two_three_witness :
    let A : Matrix (Fin 2) (Fin 1) (ZMod 6) := Matrix.of fun i _ ↦ ![(2 : ZMod 6), 3] i
    A.signedMaximalMinor 0 = 3 ∧ A.signedMaximalMinor 1 = 4 ∧
      Ideal.span (Set.range A.signedMaximalMinor) = ⊤ ∧
      Function.Injective A.mulVecLin ∧ Function.Exact A.mulVecLin A.hilbertBurchMinorLin := by
  dsimp only; let A : Matrix (Fin 2) (Fin 1) (ZMod 6) := Matrix.of fun i _ ↦ ![(2 : ZMod 6), 3] i
  obtain ⟨_, _, _, _, hinj⟩ := Matrix.mccoy_zmod_six_two_three_witness
  have hm0 : A.signedMaximalMinor 0 = 3 := by simp [A]
  have hm1 : A.signedMaximalMinor 1 = 4 := by
    simp only [A, signedMaximalMinor_fin_two_one, of_apply, Matrix.cons_val_zero]; decide
  have htop : Ideal.span (Set.range A.signedMaximalMinor) = ⊤ := by
    rw [Ideal.eq_top_iff_one, show (1 : ZMod 6) = 4 - 3 by decide, ← hm1, ← hm0]
    exact sub_mem (Ideal.subset_span ⟨1, rfl⟩) (Ideal.subset_span ⟨0, rfl⟩)
  refine ⟨hm0, hm1, htop, hinj, ?_⟩
  rw [LinearMap.exact_iff]
  refine le_antisymm (fun v hv ↦ ?_) A.range_mulVecLin_le_ker_hilbertBurchMinorLin
  have hsub := Submodule.sub_mem _ (hm1 ▸ A.signedMaximalMinor_smul_mem_range_mulVecLin 1 hv)
    (hm0 ▸ A.signedMaximalMinor_smul_mem_range_mulVecLin 0 hv)
  rwa [← sub_smul, show (4 - 3 : ZMod 6) = 1 by decide, one_smul] at hsub

/-- **Zero-divisor non-injective, non-exact witness (`(2, 4)ᵀ` over `ZMod 6`).** -/
theorem hilbertBurch_zmod_six_two_four_witness :
    let B : Matrix (Fin 2) (Fin 1) (ZMod 6) := Matrix.of fun i _ ↦ ![(2 : ZMod 6), 4] i
    B.signedMaximalMinor 0 = 4 ∧ B.signedMaximalMinor 1 = 4 ∧
      Ideal.span (Set.range B.signedMaximalMinor) = Ideal.span {(2 : ZMod 6)} ∧
      ¬ Function.Injective B.mulVecLin ∧ ¬ Function.Exact B.mulVecLin B.hilbertBurchMinorLin := by
  dsimp only; let B : Matrix (Fin 2) (Fin 1) (ZMod 6) := Matrix.of fun i _ ↦ ![(2 : ZMod 6), 4] i
  obtain ⟨_, _, hninj⟩ := Matrix.mccoy_zmod_six_two_four_witness
  have hm0 : B.signedMaximalMinor 0 = 4 := by simp [B]
  have hm1 : B.signedMaximalMinor 1 = 4 := by
    simp only [B, signedMaximalMinor_fin_two_one, of_apply, Matrix.cons_val_zero]; decide
  have hspan : Ideal.span (Set.range B.signedMaximalMinor) = Ideal.span {(2 : ZMod 6)} := by
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ ⟨k, rfl⟩
      fin_cases k <;> [simpa [hm0] using Ideal.mem_span_singleton.mpr ⟨2, by decide⟩;
        simpa [hm1] using Ideal.mem_span_singleton.mpr ⟨2, by decide⟩]
    · rintro _ rfl; rw [show (2 : ZMod 6) = (-1) * 4 by decide, ← hm0]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)
  let v : Fin 2 → ZMod 6 := ![1, 2]
  have hv_ker : v ∈ LinearMap.ker B.hilbertBurchMinorLin := by
    rw [LinearMap.mem_ker, hilbertBurchMinorLin_apply, Fin.sum_univ_two, hm0, hm1]; decide
  have hv_range : v ∉ LinearMap.range B.mulVecLin := by
    rintro ⟨w, hw⟩; have h0 := congrFun hw 0
    simp only [B, v, mulVecLin_apply, mulVec, dotProduct, Fin.sum_univ_one, of_apply,
      Matrix.cons_val_zero] at h0
    exact (by decide : ∀ x : ZMod 6, 2 * x ≠ 1) (w 0) h0
  exact ⟨hm0, hm1, hspan, hninj, not_exact_of_mem_ker_not_mem_range B _ v hv_ker hv_range⟩

/-- **Degree-18 graded witness** for `d = (5, 5, 5, 6)` and `b = (7, 7, 7)`. -/
theorem hilbertBurch_degree_eighteen_witness :
    let d : Fin 4 → ℤ := ![5, 5, 5, 6]
    let b : Fin 3 → ℤ := ![7, 7, 7]
    (∑ j, b j = ∑ i, d i) ∧ (∀ k, hilbertBurchMinorDegree d b k = d k) ∧
      hilbertBurchIntDegree d b = 18 ∧ hilbertBurchDegree d b = 18 ∧
      (∑ j, b j ^ 2) - ∑ i, d i ^ 2 = 2 * 18 := by
  dsimp only; let d : Fin 4 → ℤ := ![5, 5, 5, 6]; let b : Fin 3 → ℤ := ![7, 7, 7]
  have hbal : ∑ j, b j = ∑ i, d i := by decide
  refine ⟨hbal, hilbertBurchMinorDegree_of_sum_eq hbal, by decide, ?_, by decide⟩
  simp [hilbertBurchDegree_def, Fin.sum_univ_three, Fin.sum_univ_four]; norm_num [d, b]

/-- **Degree-19 graded witness** for `d = (4, 6, 6, 6)` and `b = (7, 7, 8)`. -/
theorem hilbertBurch_degree_nineteen_witness :
    let d : Fin 4 → ℤ := ![4, 6, 6, 6]
    let b : Fin 3 → ℤ := ![7, 7, 8]
    (∑ j, b j = ∑ i, d i) ∧ (∀ k, hilbertBurchMinorDegree d b k = d k) ∧
      hilbertBurchIntDegree d b = 19 ∧ hilbertBurchDegree d b = 19 ∧
      (∑ j, b j ^ 2) - ∑ i, d i ^ 2 = 2 * 19 := by
  dsimp only; let d : Fin 4 → ℤ := ![4, 6, 6, 6]; let b : Fin 3 → ℤ := ![7, 7, 8]
  have hbal : ∑ j, b j = ∑ i, d i := by decide
  refine ⟨hbal, hilbertBurchMinorDegree_of_sum_eq hbal, by decide, ?_, by decide⟩
  simp [hilbertBurchDegree_def, Fin.sum_univ_three, Fin.sum_univ_four]; norm_num [d, b]

end Witnesses

end Matrix

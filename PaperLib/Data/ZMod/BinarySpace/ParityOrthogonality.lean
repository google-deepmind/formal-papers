/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Hypergraph.Quotient
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

import Mathlib.FieldTheory.Finiteness
import TauCeti.LinearAlgebra.Matrix.Dual.Basic
import TauCeti.LinearAlgebra.Matrix.Dual.RowRank

/-!
# Parity Orthogonality in Binary Vector Spaces and Combinatorial Set-Family Bounds

This module develops the linear algebra of the standard binary dot product on `ι → ZMod 2` for a
finite index type `ι`, its canonical identification with the symmetric-difference space
`Finset.SymmDiffSpace ι`, exact dimension and cardinality formulas for orthogonal complements,
parity-diagnostic separation vectors, and the classical Eventown and Berlekamp Oddtown extremal
theorems with matching equality constructions. All results are proved unconditionally under
standard Lean axioms.

## Main definitions

- `PaperLib.ZMod2Space.symmDiffVec`, `PaperLib.ZMod2Space.supportFinset`: characteristic vectors of
  finite subsets in `ι → ZMod 2` and support recovery for binary vectors.
- `PaperLib.ZMod2Space.finsetEquivZMod2Vec`, `PaperLib.ZMod2Space.finsetLinearEquivZMod2Vec`:
  canonical additive and `ZMod 2`-linear equivalences
  `Finset.SymmDiffSpace ι ≃+ (ι → ZMod 2)` and `Finset.SymmDiffSpace ι ≃ₗ[ZMod 2] (ι → ZMod 2)`.
- `PaperLib.ZMod2Space.dotBilin`, `PaperLib.ZMod2Space.orthogonalSubspace`,
  `PaperLib.ZMod2Space.parityFunctional`: the standard symmetric nondegenerate dot-product bilinear
  form on `ι → ZMod 2`, orthogonal complements, and the coordinate-sum parity linear functional.
- `PaperLib.ZMod2Space.IsIsotropic`, `PaperLib.ZMod2Space.IsEventown`,
  `PaperLib.ZMod2Space.canonicalEventown`: isotropic (self-orthogonal) subspaces, Eventown set
  families, and the disjoint-pairs sharpness construction.
- `PaperLib.ZMod2Space.IsOddtown`, `PaperLib.ZMod2Space.canonicalOddtown`: Oddtown set families
  and the singleton sharpness construction.

## Main results

- `PaperLib.ZMod2Space.symmDiffVec_symmDiff`, `PaperLib.ZMod2Space.symmDiffVec_inter`,
  `PaperLib.ZMod2Space.symmDiffVec_union`, `PaperLib.ZMod2Space.symmDiffVec_sdiff`,
  `PaperLib.ZMod2Space.symmDiffVec_compl`, `PaperLib.ZMod2Space.symmDiffVec_injective`: Boolean
  algebra identities and injectivity for binary characteristic vectors.
- `PaperLib.ZMod2Space.dotProduct_symmDiffVec`, `PaperLib.ZMod2Space.dotProduct_symmDiffVec_self`,
  `PaperLib.ZMod2Space.dotProduct_self_eq_sum`, `PaperLib.ZMod2Space.dotProduct_self_add`,
  `PaperLib.ZMod2Space.isSymm_dotBilin`, `PaperLib.ZMod2Space.nondegenerate_dotBilin`,
  `PaperLib.ZMod2Space.orthogonal_top_dotBilin`: intersection-cardinality parity formulas,
  additivity of the diagonal form in characteristic `2`, and nondegeneracy of `dotBilin`.
- `PaperLib.ZMod2Space.finrank_add_finrank_orthogonalSubspace`,
  `PaperLib.ZMod2Space.finrank_orthogonalSubspace`,
  `PaperLib.ZMod2Space.orthogonalSubspace_orthogonalSubspace`,
  `PaperLib.ZMod2Space.card_subspace`, `PaperLib.ZMod2Space.card_orthogonalSubspace`,
  `PaperLib.ZMod2Space.card_mul_card_orthogonalSubspace`,
  `PaperLib.ZMod2Space.exists_orthogonal_dotProduct_eq_one_of_notMem`,
  `PaperLib.ZMod2Space.finrank_inf_ker_parityFunctional_add_one`: exact dimension and cardinality
  duality, parity-diagnostic separation, and even-weight hyperplane intersection dimension.
- `PaperLib.ZMod2Space.IsIsotropic.finrank_le_half`, `PaperLib.ZMod2Space.eventown_card_le`,
  `PaperLib.ZMod2Space.exists_eventown_card_eq`: the Eventown bound `#ℱ ≤ 2 ^ (Fintype.card ι / 2)`
  and exact sharpness for every `n : ℕ`.
- `PaperLib.ZMod2Space.linearIndependent_symmDiffVec_of_isOddtown`,
  `PaperLib.ZMod2Space.oddTown_card_le`, `PaperLib.ZMod2Space.exists_oddTown_card_eq`: Berlekamp's
  Oddtown theorem `#ℱ ≤ Fintype.card ι` via `ZMod 2`-linear independence and exact sharpness.

## References

* E. R. Berlekamp, *On subsets with intersections of even cardinality*, Canadian Mathematical
  Bulletin 12 (1969), no. 4, 471--474.
* [B. Bollobás, *Combinatorics: Set Systems, Hypergraphs, Families of Vectors, and Combinatorial
  Probability*][bollobas1986] (1986), Cambridge University Press, ISBN 0521330599.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Graduate Texts in Mathematics, Chapter XV,
  Sections 1--4, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

binary vector space, ZMod 2, symmetric difference, bilinear form, orthogonal complement, Eventown,
Oddtown, Berlekamp
-/

public section

namespace PaperLib.ZMod2Space

open scoped Finset symmDiff

private lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_ne_zero_iff (z : ZMod 2) : z ≠ 0 ↔ z = 1 := by
  rcases zmod2_cases z with rfl | rfl <;> decide

private lemma zmod2_mul_self (z : ZMod 2) : z * z = z := by
  rcases zmod2_cases z with rfl | rfl <;> decide

private lemma zmod2_natCast_eq_zero_iff (n : ℕ) : (n : ZMod 2) = 0 ↔ Even n := by
  rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

private lemma zmod2_natCast_eq_one_iff (n : ℕ) : (n : ZMod 2) = 1 ↔ Odd n := by
  rw [← zmod2_ne_zero_iff, ne_eq, zmod2_natCast_eq_zero_iff, Nat.not_even_iff_odd]

/-! ### Section 1: Characteristic vectors and `SymmDiffSpace` equivalences -/

section CharacteristicVectors

variable {ι : Type*}

/-- The characteristic vector of a finite subset `A : Finset ι` in `ι → ZMod 2`, taking value `1`
on `A` and `0` outside `A`. -/
def symmDiffVec [DecidableEq ι] (A : Finset ι) : ι → ZMod 2 :=
  fun i ↦ if i ∈ A then 1 else 0

/-- Evaluation of `PaperLib.ZMod2Space.symmDiffVec A` at a coordinate `i`. -/
theorem symmDiffVec_apply [DecidableEq ι] (A : Finset ι) (i : ι) :
    symmDiffVec A i = if i ∈ A then 1 else 0 := by rfl

/-- On coordinates `i ∈ A`, the characteristic vector `symmDiffVec A` takes value `1`. -/
@[simp]
theorem symmDiffVec_of_mem [DecidableEq ι] {A : Finset ι} {i : ι} (hi : i ∈ A) :
    symmDiffVec A i = 1 := by
  simp [symmDiffVec_apply, hi]

/-- On coordinates `i ∉ A`, the characteristic vector `symmDiffVec A` takes value `0`. -/
@[simp]
theorem symmDiffVec_of_notMem [DecidableEq ι] {A : Finset ι} {i : ι} (hi : i ∉ A) :
    symmDiffVec A i = 0 := by
  simp [symmDiffVec_apply, hi]

/-- The characteristic vector of the empty finset is `0`. -/
@[simp]
theorem symmDiffVec_empty [DecidableEq ι] :
    symmDiffVec (∅ : Finset ι) = 0 := by
  ext i
  simp

/-- The characteristic vector of `Finset.univ` is the all-ones vector `1`. -/
@[simp]
theorem symmDiffVec_univ [Fintype ι] [DecidableEq ι] :
    symmDiffVec (Finset.univ : Finset ι) = 1 := by
  ext i
  simp

/-- The characteristic vector of a singleton `{a}` is the standard unit vector `Pi.single a 1`. -/
@[simp]
theorem symmDiffVec_singleton [DecidableEq ι] (a : ι) :
    symmDiffVec ({a} : Finset ι) = Pi.single a 1 := by
  ext i
  simp [symmDiffVec_apply, Pi.single_apply]

/-- Symmetric difference corresponds to addition of characteristic vectors in `ι → ZMod 2`. -/
theorem symmDiffVec_symmDiff [DecidableEq ι] (A B : Finset ι) :
    symmDiffVec (A ∆ B) = symmDiffVec A + symmDiffVec B := by
  ext i
  simp only [symmDiffVec_apply, Pi.add_apply, Finset.mem_symmDiff]
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B
  · simp only [hA, hB, not_true_eq_false, and_false, or_self, ↓reduceIte]
    exact (CharTwo.add_self_eq_zero (1 : ZMod 2)).symm
  · simp [hA, hB]
  · simp [hA, hB]
  · simp [hA, hB]

/-- Intersection corresponds to coordinatewise multiplication of characteristic vectors in
`ι → ZMod 2`. -/
theorem symmDiffVec_inter [DecidableEq ι] (A B : Finset ι) :
    symmDiffVec (A ∩ B) = symmDiffVec A * symmDiffVec B := by
  ext i
  simp only [symmDiffVec_apply, Pi.mul_apply, Finset.mem_inter]
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp [hA, hB]

/-- Union corresponds to the inclusion-exclusion polynomial `v + w + v * w` in `ι → ZMod 2`. -/
theorem symmDiffVec_union [DecidableEq ι] (A B : Finset ι) :
    symmDiffVec (A ∪ B) = symmDiffVec A + symmDiffVec B + symmDiffVec A * symmDiffVec B := by
  ext i
  simp only [symmDiffVec_apply, Pi.add_apply, Pi.mul_apply, Finset.mem_union]
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B
  · simp only [hA, hB, or_self, ↓reduceIte]
    decide
  · simp [hA, hB]
  · simp [hA, hB]
  · simp [hA, hB]

/-- Set difference `A \ B` corresponds to `symmDiffVec A * (1 + symmDiffVec B)` in
`ι → ZMod 2`. -/
theorem symmDiffVec_sdiff [DecidableEq ι] (A B : Finset ι) :
    symmDiffVec (A \ B) = symmDiffVec A * (1 + symmDiffVec B) := by
  ext i
  simp only [symmDiffVec_apply, Pi.mul_apply, Pi.add_apply, Pi.one_apply, Finset.mem_sdiff]
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B
  · simp only [hA, hB, not_true_eq_false, and_false, ↓reduceIte]
    decide
  · simp [hA, hB]
  · simp [hA, hB]
  · simp [hA, hB]

/-- Complement corresponds to adding the all-ones vector `1` in `ι → ZMod 2`. -/
theorem symmDiffVec_compl [Fintype ι] [DecidableEq ι] (A : Finset ι) :
    symmDiffVec Aᶜ = 1 + symmDiffVec A := by
  ext i
  simp only [symmDiffVec_apply, Pi.add_apply, Pi.one_apply, Finset.mem_compl]
  by_cases hA : i ∈ A
  · simp only [hA, not_true_eq_false, ↓reduceIte]
    decide
  · simp [hA]

/-- The characteristic-vector map `Finset ι → (ι → ZMod 2)` is injective. -/
theorem symmDiffVec_injective [DecidableEq ι] :
    Function.Injective (symmDiffVec (ι := ι)) := by
  intro A B h
  ext i
  have hi := congr_fun h i
  simp only [symmDiffVec_apply] at hi
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B
  · simp [hA, hB]
  · simp [hA, hB] at hi
  · simp [hA, hB] at hi
  · simp [hA, hB]

/-- Two finsets have the same characteristic vector if and only if they are equal. -/
@[simp]
theorem symmDiffVec_eq_iff [DecidableEq ι] {A B : Finset ι} :
    symmDiffVec A = symmDiffVec B ↔ A = B :=
  symmDiffVec_injective.eq_iff

/-- The support finset of a binary vector `v : ι → ZMod 2`, consisting of all coordinates where
`v i = 1`. -/
def supportFinset [Fintype ι] (v : ι → ZMod 2) : Finset ι :=
  Finset.univ.filter fun i ↦ v i = 1

/-- Membership characterization for `PaperLib.ZMod2Space.supportFinset`. -/
@[simp, grind =]
theorem mem_supportFinset [Fintype ι] {v : ι → ZMod 2} {i : ι} :
    i ∈ supportFinset v ↔ v i = 1 := by
  simp [supportFinset]

/-- Equivalent nonzero-entry membership characterization for `PaperLib.ZMod2Space.supportFinset`. -/
theorem mem_supportFinset_iff_ne_zero [Fintype ι] {v : ι → ZMod 2} {i : ι} :
    i ∈ supportFinset v ↔ v i ≠ 0 := by
  rw [mem_supportFinset, zmod2_ne_zero_iff]

/-- The support of the zero binary vector is empty. -/
@[simp]
theorem supportFinset_zero [Fintype ι] :
    supportFinset (0 : ι → ZMod 2) = ∅ := by
  ext i
  simp

/-- The support of the all-ones binary vector is `Finset.univ`. -/
@[simp]
theorem supportFinset_one [Fintype ι] :
    supportFinset (1 : ι → ZMod 2) = Finset.univ := by
  ext i
  simp

/-- Taking the support of a characteristic vector recovers the original finset. -/
@[simp]
theorem supportFinset_symmDiffVec [Fintype ι] [DecidableEq ι] (A : Finset ι) :
    supportFinset (symmDiffVec A) = A := by
  ext i
  simp only [mem_supportFinset, symmDiffVec_apply]
  by_cases h : i ∈ A <;> simp [h]

/-- The characteristic vector of the support of a binary vector `v` equals `v`. -/
@[simp]
theorem symmDiffVec_supportFinset [Fintype ι] [DecidableEq ι] (v : ι → ZMod 2) :
    symmDiffVec (supportFinset v) = v := by
  ext i
  simp only [symmDiffVec_apply, mem_supportFinset]
  rcases zmod2_cases (v i) with h | h <;> simp [h]

/-- Canonical additive equivalence `Finset.SymmDiffSpace ι ≃+ (ι → ZMod 2)` sending `x` to the
characteristic vector of `x.toFinset`. -/
def finsetEquivZMod2Vec (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Finset.SymmDiffSpace ι ≃+ (ι → ZMod 2) where
  toFun x := symmDiffVec x.toFinset
  invFun v := ⟨supportFinset v⟩
  left_inv x := by
    ext i
    simp
  right_inv v := symmDiffVec_supportFinset v
  map_add' x y := by
    rw [Finset.SymmDiffSpace.toFinset_add, symmDiffVec_symmDiff]

/-- Evaluation of `PaperLib.ZMod2Space.finsetEquivZMod2Vec`. -/
@[simp, grind =]
theorem finsetEquivZMod2Vec_apply [Fintype ι] [DecidableEq ι] (x : Finset.SymmDiffSpace ι) :
    finsetEquivZMod2Vec ι x = symmDiffVec x.toFinset := by rfl

/-- Evaluation of the inverse of `PaperLib.ZMod2Space.finsetEquivZMod2Vec`. -/
@[simp, grind =]
theorem finsetEquivZMod2Vec_symm_apply [Fintype ι] [DecidableEq ι] (v : ι → ZMod 2) :
    (finsetEquivZMod2Vec ι).symm v = ⟨supportFinset v⟩ := by rfl

/-- Under `PaperLib.ZMod2Space.finsetEquivZMod2Vec`, intersection corresponds to coordinatewise
product. -/
theorem finsetEquivZMod2Vec_inter [Fintype ι] [DecidableEq ι] (A B : Finset ι) :
    finsetEquivZMod2Vec ι ⟨A ∩ B⟩ =
      finsetEquivZMod2Vec ι ⟨A⟩ * finsetEquivZMod2Vec ι ⟨B⟩ :=
  symmDiffVec_inter A B

/-- Canonical `ZMod 2`-linear equivalence `Finset.SymmDiffSpace ι ≃ₗ[ZMod 2] (ι → ZMod 2)`
sending `x` to the characteristic vector of `x.toFinset`. -/
def finsetLinearEquivZMod2Vec (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Finset.SymmDiffSpace ι ≃ₗ[ZMod 2] (ι → ZMod 2) where
  __ := finsetEquivZMod2Vec ι
  map_smul' c x := by
    simp only [AddEquiv.toFun_eq_coe, finsetEquivZMod2Vec_apply, RingHom.id_apply]
    rcases zmod2_cases c with rfl | rfl <;> simp

/-- Evaluation of `PaperLib.ZMod2Space.finsetLinearEquivZMod2Vec`. -/
@[simp, grind =]
theorem finsetLinearEquivZMod2Vec_apply [Fintype ι] [DecidableEq ι]
    (x : Finset.SymmDiffSpace ι) :
    finsetLinearEquivZMod2Vec ι x = symmDiffVec x.toFinset := by rfl

/-- Evaluation of the inverse of `PaperLib.ZMod2Space.finsetLinearEquivZMod2Vec`. -/
@[simp, grind =]
theorem finsetLinearEquivZMod2Vec_symm_apply [Fintype ι] [DecidableEq ι] (v : ι → ZMod 2) :
    (finsetLinearEquivZMod2Vec ι).symm v = ⟨supportFinset v⟩ := by rfl

end CharacteristicVectors

/-! ### Section 2: Standard `ZMod 2` dot product, parity correspondence, and nondegeneracy -/

section DotProductBilinear

variable {ι : Type*} [Fintype ι]

/-- The `ZMod 2` dot product of two characteristic vectors equals the cardinality of the
intersection reduced modulo `2`. -/
theorem dotProduct_symmDiffVec [DecidableEq ι] (A B : Finset ι) :
    symmDiffVec A ⬝ᵥ symmDiffVec B = (#(A ∩ B) : ZMod 2) := by
  unfold dotProduct
  have hterm : ∀ i : ι, symmDiffVec A i * symmDiffVec B i = if i ∈ A ∩ B then 1 else 0 := by
    intro i
    simp only [symmDiffVec_apply, Finset.mem_inter]
    by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp [hA, hB]
  simp_rw [hterm]
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- The `ZMod 2` self dot product of a characteristic vector equals the cardinality reduced
modulo `2`. -/
theorem dotProduct_symmDiffVec_self [DecidableEq ι] (A : Finset ι) :
    symmDiffVec A ⬝ᵥ symmDiffVec A = (#A : ZMod 2) := by
  rw [dotProduct_symmDiffVec, Finset.inter_self]

/-- Two characteristic vectors are orthogonal over `ZMod 2` if and only if their intersection has
even cardinality. -/
theorem dotProduct_symmDiffVec_eq_zero_iff [DecidableEq ι] {A B : Finset ι} :
    symmDiffVec A ⬝ᵥ symmDiffVec B = 0 ↔ Even #(A ∩ B) := by
  rw [dotProduct_symmDiffVec, zmod2_natCast_eq_zero_iff]

/-- Two characteristic vectors have dot product `1` over `ZMod 2` if and only if their
intersection has odd cardinality. -/
theorem dotProduct_symmDiffVec_eq_one_iff [DecidableEq ι] {A B : Finset ι} :
    symmDiffVec A ⬝ᵥ symmDiffVec B = 1 ↔ Odd #(A ∩ B) := by
  rw [dotProduct_symmDiffVec, zmod2_natCast_eq_one_iff]

/-- Over `ZMod 2`, the self dot product `v ⬝ᵥ v` equals the sum of coordinates `∑ i, v i`. -/
theorem dotProduct_self_eq_sum (v : ι → ZMod 2) :
    v ⬝ᵥ v = ∑ i, v i := by
  unfold dotProduct
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact zmod2_mul_self (v i)

/-- Over `ZMod 2`, the self dot product `v ⬝ᵥ v` equals the dot product with the all-ones
vector `1`. -/
theorem dotProduct_self_eq_dotProduct_allOnes (v : ι → ZMod 2) :
    v ⬝ᵥ v = v ⬝ᵥ (1 : ι → ZMod 2) := by
  rw [dotProduct_self_eq_sum]
  unfold dotProduct
  simp

/-- In characteristic `2`, the self dot product is additive:
`(v + w) ⬝ᵥ (v + w) = v ⬝ᵥ v + w ⬝ᵥ w`. -/
theorem dotProduct_self_add (v w : ι → ZMod 2) :
    (v + w) ⬝ᵥ (v + w) = v ⬝ᵥ v + w ⬝ᵥ w := by
  rw [dotProduct_self_eq_sum, dotProduct_self_eq_sum, dotProduct_self_eq_sum,
    ← Finset.sum_add_distrib]
  rfl

end DotProductBilinear

section DotBilin

/-- The standard symmetric bilinear dot-product form on `ι → ZMod 2`. -/
def dotBilin (ι : Type*) [Fintype ι] : LinearMap.BilinForm (ZMod 2) (ι → ZMod 2) :=
  dotProductBilin (ZMod 2) (ZMod 2)

/-- Evaluation of `PaperLib.ZMod2Space.dotBilin` on two vectors. -/
@[simp, grind =]
theorem dotBilin_apply {ι : Type*} [Fintype ι] (u v : ι → ZMod 2) :
    dotBilin ι u v = u ⬝ᵥ v := by rfl

/-- The standard binary dot-product bilinear form is symmetric. -/
theorem isSymm_dotBilin (ι : Type*) [Fintype ι] :
    (dotBilin ι).IsSymm :=
  TauCeti.isSymm_dotProductBilin

/-- The standard binary dot-product bilinear form is nondegenerate. -/
theorem nondegenerate_dotBilin (ι : Type*) [Fintype ι] :
    (dotBilin ι).Nondegenerate :=
  (isSymm_dotBilin ι).isRefl.nondegenerate_iff_separatingLeft.mpr
    (TauCeti.dotProductBilin_isPerfPair (ZMod 2) ι).separatingLeft

/-- The radical `(dotBilin ι).orthogonal ⊤` of the standard binary dot-product form is `⊥`. -/
theorem orthogonal_top_dotBilin (ι : Type*) [Fintype ι] :
    (dotBilin ι).orthogonal ⊤ = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [Submodule.mem_bot]
  ext i
  classical
  have hi := hv (Pi.single i 1) Submodule.mem_top
  change dotBilin ι (Pi.single i 1) v = 0 at hi
  simpa [dotBilin_apply, single_dotProduct] using hi

end DotBilin

/-! ### Section 3: Orthogonal complements, duality, and parity-diagnostic vectors -/

section OrthogonalDuality

variable {ι : Type*} [Fintype ι]

/-- The orthogonal complement of a subspace `W ≤ (ι → ZMod 2)` with respect to the standard
`ZMod 2` dot product. -/
def orthogonalSubspace (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    Submodule (ZMod 2) (ι → ZMod 2) :=
  (dotBilin ι).orthogonal W

/-- Membership characterization for `PaperLib.ZMod2Space.orthogonalSubspace` with subspace elements
on the left of the dot product. -/
theorem mem_orthogonalSubspace_iff {W : Submodule (ZMod 2) (ι → ZMod 2)} {v : ι → ZMod 2} :
    v ∈ orthogonalSubspace W ↔ ∀ u ∈ W, u ⬝ᵥ v = 0 := by
  change v ∈ (dotBilin ι).orthogonal W ↔ _
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  rfl

/-- Membership characterization for `PaperLib.ZMod2Space.orthogonalSubspace` with the test vector
on the left of the dot product. -/
theorem mem_orthogonalSubspace_iff_left {W : Submodule (ZMod 2) (ι → ZMod 2)} {v : ι → ZMod 2} :
    v ∈ orthogonalSubspace W ↔ ∀ u ∈ W, v ⬝ᵥ u = 0 := by
  rw [mem_orthogonalSubspace_iff]
  refine forall₂_congr fun u _ ↦ ?_
  rw [dotProduct_comm]

/-- Any vector in `orthogonalSubspace W` is orthogonal to every element of `W`. -/
theorem dotProduct_eq_zero_of_mem_orthogonalSubspace
    {W : Submodule (ZMod 2) (ι → ZMod 2)} {u v : ι → ZMod 2}
    (hu : u ∈ W) (hv : v ∈ orthogonalSubspace W) :
    u ⬝ᵥ v = 0 :=
  mem_orthogonalSubspace_iff.mp hv u hu

/-- The orthogonal complement of `⊥` is `⊤`. -/
@[simp]
theorem orthogonalSubspace_bot :
    orthogonalSubspace (⊥ : Submodule (ZMod 2) (ι → ZMod 2)) = ⊤ := by
  ext v
  simp only [mem_orthogonalSubspace_iff, Submodule.mem_bot, Submodule.mem_top, iff_true]
  rintro u rfl
  simp

/-- The orthogonal complement of `⊤` is `⊥`. -/
@[simp]
theorem orthogonalSubspace_top :
    orthogonalSubspace (⊤ : Submodule (ZMod 2) (ι → ZMod 2)) = ⊥ :=
  orthogonal_top_dotBilin ι

/-- Taking orthogonal complements reverses subspace inclusion. -/
theorem orthogonalSubspace_antitone :
    Antitone (orthogonalSubspace (ι := ι)) := by
  intro W₁ W₂ hle v hv
  rw [mem_orthogonalSubspace_iff] at hv ⊢
  exact fun u hu ↦ hv u (hle hu)

/-- Exact dimension duality for orthogonal complements in `ι → ZMod 2`:
`finrank W + finrank (orthogonalSubspace W) = Fintype.card ι`. -/
theorem finrank_add_finrank_orthogonalSubspace (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    Module.finrank (ZMod 2) W + Module.finrank (ZMod 2) (orthogonalSubspace W) =
      Fintype.card ι := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := LinearMap.BilinForm.finrank_add_finrank_orthogonal (isSymm_dotBilin ι).isRefl W
  rw [orthogonal_top_dotBilin, inf_bot_eq, finrank_bot, add_zero, Module.finrank_pi] at h
  exact h

/-- Exact formula for the dimension of the orthogonal complement of `W`. -/
theorem finrank_orthogonalSubspace (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    Module.finrank (ZMod 2) (orthogonalSubspace W) =
      Fintype.card ι - Module.finrank (ZMod 2) W := by
  have h := finrank_add_finrank_orthogonalSubspace W
  omega

/-- Double orthogonal complement recovers the original subspace `W`. -/
@[simp]
theorem orthogonalSubspace_orthogonalSubspace (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    orthogonalSubspace (orthogonalSubspace W) = W := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle : W ≤ orthogonalSubspace (orthogonalSubspace W) := by
    intro w hw
    rw [mem_orthogonalSubspace_iff]
    intro u hu
    exact (mem_orthogonalSubspace_iff_left.mp hu) w hw
  have hdim1 := finrank_add_finrank_orthogonalSubspace W
  have hdim2 := finrank_add_finrank_orthogonalSubspace (orthogonalSubspace W)
  have hfin : Module.finrank (ZMod 2) W =
      Module.finrank (ZMod 2) (orthogonalSubspace (orthogonalSubspace W)) := by
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle hfin).symm

end OrthogonalDuality

section SubspaceCardinality

/-- The cardinality of a `ZMod 2`-subspace `W ≤ (ι → ZMod 2)` is `2 ^ finrank W`. -/
theorem card_subspace {ι : Type*} [Finite ι] (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    Nat.card W = 2 ^ Module.finrank (ZMod 2) W := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := W)
  simpa [Nat.card_eq_fintype_card, ZMod.card] using h

/-- The cardinality of `orthogonalSubspace W` is `2 ^ (Fintype.card ι - finrank W)`. -/
theorem card_orthogonalSubspace {ι : Type*} [Fintype ι] (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    Nat.card (orthogonalSubspace W) = 2 ^ (Fintype.card ι - Module.finrank (ZMod 2) W) := by
  rw [card_subspace, finrank_orthogonalSubspace]

/-- Product cardinality duality for orthogonal complements:
`Nat.card W * Nat.card (orthogonalSubspace W) = 2 ^ Fintype.card ι`. -/
theorem card_mul_card_orthogonalSubspace {ι : Type*} [Fintype ι]
    (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    Nat.card W * Nat.card (orthogonalSubspace W) = 2 ^ Fintype.card ι := by
  rw [card_subspace, card_subspace, ← pow_add, finrank_add_finrank_orthogonalSubspace]

end SubspaceCardinality

section ParityFunctional

/-- The parity linear functional on `ι → ZMod 2`, mapping a vector to its dot product with the
all-ones vector `1` (equivalently, the sum of its coordinates modulo `2`). -/
def parityFunctional (ι : Type*) [Fintype ι] : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  dotBilin ι 1

end ParityFunctional

section ParitySeparation

variable {ι : Type*} [Fintype ι]

/-- Evaluation of `PaperLib.ZMod2Space.parityFunctional` as the sum of coordinates. -/
@[simp, grind =]
theorem parityFunctional_apply (v : ι → ZMod 2) :
    parityFunctional ι v = ∑ i, v i := by
  change dotBilin ι 1 v = _
  rw [dotBilin_apply]
  unfold dotProduct
  simp

/-- The parity functional agrees with the self dot product `v ⬝ᵥ v` on `ι → ZMod 2`. -/
theorem parityFunctional_eq_dotProduct_self (v : ι → ZMod 2) :
    parityFunctional ι v = v ⬝ᵥ v := by
  rw [parityFunctional_apply, dotProduct_self_eq_sum]

/-- On a characteristic vector `symmDiffVec A`, `parityFunctional` returns `(#A : ZMod 2)`. -/
theorem parityFunctional_symmDiffVec [DecidableEq ι] (A : Finset ι) :
    parityFunctional ι (symmDiffVec A) = (#A : ZMod 2) := by
  rw [parityFunctional_eq_dotProduct_self, dotProduct_symmDiffVec_self]

/-- Parity-diagnostic separation: for any vector `v ∉ W`, there exists `u ∈ orthogonalSubspace W`
such that `u ⬝ᵥ v = 1`. -/
theorem exists_orthogonal_dotProduct_eq_one_of_notMem
    {W : Submodule (ZMod 2) (ι → ZMod 2)} {v : ι → ZMod 2} (hv : v ∉ W) :
    ∃ u ∈ orthogonalSubspace W, u ⬝ᵥ v = 1 := by
  rw [← orthogonalSubspace_orthogonalSubspace W, mem_orthogonalSubspace_iff] at hv
  push Not at hv
  obtain ⟨u, hu, huv⟩ := hv
  exact ⟨u, hu, (zmod2_ne_zero_iff (u ⬝ᵥ v)).mp huv⟩

/-- If a subspace `W ≤ (ι → ZMod 2)` is not contained in the even-weight hyperplane
`LinearMap.ker (parityFunctional ι)`, then intersecting `W` with that hyperplane drops its
dimension by exactly `1`. -/
theorem finrank_inf_ker_parityFunctional_add_one
    {W : Submodule (ZMod 2) (ι → ZMod 2)} (hW : ¬ W ≤ LinearMap.ker (parityFunctional ι)) :
    Module.finrank (ZMod 2)
        (W ⊓ LinearMap.ker (parityFunctional ι) : Submodule (ZMod 2) (ι → ZMod 2)) + 1 =
      Module.finrank (ZMod 2) W := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set f : W →ₗ[ZMod 2] ZMod 2 := (parityFunctional ι).domRestrict W
  have hrange : LinearMap.range f = ⊤ := by
    rw [eq_top_iff]
    intro c _
    rw [not_le_iff_exists_mem_notMem] at hW
    obtain ⟨w, hwW, hwker⟩ := hW
    rw [LinearMap.mem_ker] at hwker
    have hw1 : parityFunctional ι w = 1 := (zmod2_ne_zero_iff _).mp hwker
    refine ⟨c • ⟨w, hwW⟩, ?_⟩
    simp [f, hw1]
  have hrank : Module.finrank (ZMod 2) (LinearMap.range f) = 1 := by
    rw [hrange, finrank_top, Module.finrank_self]
  let e : LinearMap.ker f ≃ₗ[ZMod 2]
      (W ⊓ LinearMap.ker (parityFunctional ι) : Submodule (ZMod 2) (ι → ZMod 2)) :=
    { toFun := fun x ↦ ⟨x.val.val, x.val.property, x.property⟩
      invFun := fun y ↦ ⟨⟨y.val, y.property.1⟩, y.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker : Module.finrank (ZMod 2) (LinearMap.ker f) =
      Module.finrank (ZMod 2)
        (W ⊓ LinearMap.ker (parityFunctional ι) : Submodule (ZMod 2) (ι → ZMod 2)) :=
    e.finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  omega

end ParitySeparation

/-! ### Section 4: Isotropic subspaces and the Eventown theorem -/

section Eventown

variable {ι : Type*}

/-- A subspace `W ≤ (ι → ZMod 2)` is *isotropic* (self-orthogonal) if `W ≤ orthogonalSubspace W`.
-/
def IsIsotropic [Fintype ι] (W : Submodule (ZMod 2) (ι → ZMod 2)) : Prop :=
  W ≤ orthogonalSubspace W

/-- Inclusion characterization of isotropic subspaces in `ι → ZMod 2`. -/
theorem isIsotropic_iff_le_orthogonalSubspace [Fintype ι] {W : Submodule (ZMod 2) (ι → ZMod 2)} :
    IsIsotropic W ↔ W ≤ orthogonalSubspace W := by rfl

/-- Elementwise characterization of isotropic subspaces in `ι → ZMod 2`. -/
theorem isIsotropic_iff [Fintype ι] {W : Submodule (ZMod 2) (ι → ZMod 2)} :
    IsIsotropic W ↔ ∀ u ∈ W, ∀ v ∈ W, u ⬝ᵥ v = 0 := by
  rw [isIsotropic_iff_le_orthogonalSubspace]
  constructor
  · intro h u hu v hv
    exact dotProduct_eq_zero_of_mem_orthogonalSubspace hu (h hv)
  · intro h v hv
    rw [mem_orthogonalSubspace_iff]
    intro u hu
    exact h u hu v hv

/-- The trivial subspace `⊥` is isotropic. -/
@[simp]
theorem isIsotropic_bot [Fintype ι] :
    IsIsotropic (⊥ : Submodule (ZMod 2) (ι → ZMod 2)) := by
  rw [isIsotropic_iff_le_orthogonalSubspace, orthogonalSubspace_bot]
  exact bot_le

/-- Every subspace of an isotropic subspace is isotropic. -/
theorem IsIsotropic.mono [Fintype ι] {W₁ W₂ : Submodule (ZMod 2) (ι → ZMod 2)}
    (h : W₁ ≤ W₂) (hW₂ : IsIsotropic W₂) :
    IsIsotropic W₁ :=
  (h.trans hW₂).trans (orthogonalSubspace_antitone h)

/-- An isotropic subspace of `ι → ZMod 2` has dimension at most half the ambient dimension:
`2 * finrank W ≤ Fintype.card ι`. -/
theorem IsIsotropic.two_mul_finrank_le [Fintype ι] {W : Submodule (ZMod 2) (ι → ZMod 2)}
    (hW : IsIsotropic W) :
    2 * Module.finrank (ZMod 2) W ≤ Fintype.card ι := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle : Module.finrank (ZMod 2) W ≤ Module.finrank (ZMod 2) (orthogonalSubspace W) :=
    Submodule.finrank_mono hW
  have hsum := finrank_add_finrank_orthogonalSubspace W
  omega

/-- An isotropic subspace of `ι → ZMod 2` satisfies `finrank W ≤ Fintype.card ι / 2`. -/
theorem IsIsotropic.finrank_le_half [Fintype ι] {W : Submodule (ZMod 2) (ι → ZMod 2)}
    (hW : IsIsotropic W) :
    Module.finrank (ZMod 2) W ≤ Fintype.card ι / 2 := by
  have h := hW.two_mul_finrank_le
  omega

/-- An isotropic subspace of `ι → ZMod 2` has cardinality at most `2 ^ (Fintype.card ι / 2)`. -/
theorem IsIsotropic.natCard_le [Fintype ι] {W : Submodule (ZMod 2) (ι → ZMod 2)}
    (hW : IsIsotropic W) :
    Nat.card W ≤ 2 ^ (Fintype.card ι / 2) := by
  rw [card_subspace]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) hW.finrank_le_half

/-- A finite family `ℱ : Finset (Finset ι)` is an *Eventown family* if every pair `A, B ∈ ℱ`
(including `A = B`) has even intersection cardinality. -/
def IsEventown [DecidableEq ι] (ℱ : Finset (Finset ι)) : Prop :=
  ∀ A ∈ ℱ, ∀ B ∈ ℱ, Even #(A ∩ B)

/-- Characterization of `PaperLib.ZMod2Space.IsEventown`. -/
theorem isEventown_iff [DecidableEq ι] {ℱ : Finset (Finset ι)} :
    IsEventown ℱ ↔ ∀ A ∈ ℱ, ∀ B ∈ ℱ, Even #(A ∩ B) := by rfl

/-- An Eventown family is equivalently a family of even-sized sets whose distinct members have
even intersections. -/
theorem isEventown_iff_even_card_and_pairwise [DecidableEq ι] {ℱ : Finset (Finset ι)} :
    IsEventown ℱ ↔ (∀ A ∈ ℱ, Even #A) ∧ ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → Even #(A ∩ B) := by
  rw [isEventown_iff]
  constructor
  · intro h
    refine ⟨fun A hA ↦ ?_, fun A hA B hB _ ↦ h A hA B hB⟩
    simpa [Finset.inter_self] using h A hA A hA
  · rintro ⟨heven, hpair⟩ A hA B hB
    by_cases hAB : A = B
    · subst hAB
      simpa [Finset.inter_self] using heven A hA
    · exact hpair A hA B hB hAB

/-- The empty family is an Eventown family. -/
@[simp]
theorem isEventown_empty [DecidableEq ι] :
    IsEventown (∅ : Finset (Finset ι)) := by
  intro A hA
  exact False.elim (Finset.notMem_empty A hA)

/-- Every subfamily of an Eventown family is an Eventown family. -/
theorem IsEventown.mono [DecidableEq ι] {ℱ₁ ℱ₂ : Finset (Finset ι)}
    (h : ℱ₁ ⊆ ℱ₂) (hℱ₂ : IsEventown ℱ₂) :
    IsEventown ℱ₁ :=
  fun A hA B hB ↦ hℱ₂ A (h hA) B (h hB)

/-- The `ZMod 2`-linear span of the characteristic vectors of an Eventown family is isotropic. -/
theorem IsEventown.isIsotropic_span [Fintype ι] [DecidableEq ι] {ℱ : Finset (Finset ι)}
    (hℱ : IsEventown ℱ) :
    IsIsotropic (Submodule.span (ZMod 2) (symmDiffVec '' (ℱ : Set (Finset ι)))) := by
  rw [isIsotropic_iff_le_orthogonalSubspace, Submodule.span_le]
  rintro _ ⟨B, hB, rfl⟩
  rw [SetLike.mem_coe, mem_orthogonalSubspace_iff]
  intro u hu
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨A, hA, rfl⟩
    exact dotProduct_symmDiffVec_eq_zero_iff.mpr (hℱ A hA B hB)
  · simp
  · intro x y _ _ hx hy
    rw [add_dotProduct, hx, hy, add_zero]
  · intro c x _ hx
    rw [smul_dotProduct, hx, smul_zero]

/-- **Eventown theorem**: every Eventown family `ℱ` on a finite ground set `ι` satisfies
`#ℱ ≤ 2 ^ (Fintype.card ι / 2)`. -/
theorem eventown_card_le [Fintype ι] [DecidableEq ι] {ℱ : Finset (Finset ι)}
    (hℱ : IsEventown ℱ) :
    #ℱ ≤ 2 ^ (Fintype.card ι / 2) := by
  set W := Submodule.span (ZMod 2) (symmDiffVec '' (ℱ : Set (Finset ι)))
  let f : ℱ → W := fun A ↦ ⟨symmDiffVec A.val, Submodule.subset_span ⟨A.val, A.property, rfl⟩⟩
  have hf : Function.Injective f := by
    intro A B hAB
    apply Subtype.ext
    exact symmDiffVec_injective (congr_arg Subtype.val hAB)
  have hle : Nat.card ℱ ≤ Nat.card W := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hle
  exact hle.trans hℱ.isIsotropic_span.natCard_le

private def eventownPair (n : ℕ) (k : Fin (n / 2)) : Finset (Fin n) :=
  {⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩}

private def eventownBlock (n : ℕ) (S : Finset (Fin (n / 2))) : Finset (Fin n) :=
  S.biUnion (eventownPair n)

private lemma mem_eventownBlock_iff (n : ℕ) (S : Finset (Fin (n / 2))) (i : Fin n) :
    i ∈ eventownBlock n S ↔ ∃ h : i.val / 2 < n / 2, ⟨i.val / 2, h⟩ ∈ S := by
  simp only [eventownBlock, eventownPair, Finset.mem_biUnion, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨k, hkS, rfl | rfl⟩
    · have hk := k.isLt
      refine ⟨by dsimp only; omega, ?_⟩
      convert hkS using 1
      ext
      dsimp only
      omega
    · have hk := k.isLt
      refine ⟨by dsimp only; omega, ?_⟩
      convert hkS using 1
      ext
      dsimp only
      omega
  · rintro ⟨h, hS⟩
    refine ⟨⟨i.val / 2, h⟩, hS, ?_⟩
    by_cases hmod : i.val % 2 = 0
    · left
      ext
      dsimp only
      omega
    · right
      ext
      dsimp only
      omega

private lemma eventownBlock_inter (n : ℕ) (S T : Finset (Fin (n / 2))) :
    eventownBlock n S ∩ eventownBlock n T = eventownBlock n (S ∩ T) := by
  ext i
  simp only [Finset.mem_inter, mem_eventownBlock_iff]
  constructor
  · rintro ⟨⟨h, hS⟩, ⟨_, hT⟩⟩
    exact ⟨h, hS, hT⟩
  · rintro ⟨h, hS, hT⟩
    exact ⟨⟨h, hS⟩, ⟨h, hT⟩⟩

private lemma card_eventownBlock (n : ℕ) (S : Finset (Fin (n / 2))) :
    #(eventownBlock n S) = 2 * #S := by
  rw [eventownBlock, Finset.card_biUnion]
  · have hpair : ∀ k ∈ S, #(eventownPair n k) = 2 := by
      intro k _
      rw [eventownPair, Finset.card_pair]
      intro h
      have hval := congr_arg Fin.val h
      simp at hval
    rw [Finset.sum_congr rfl hpair, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hia hib
    simp only [eventownPair, Finset.mem_insert, Finset.mem_singleton] at hia hib
    apply hab
    ext
    rcases hia with rfl | rfl <;> rcases hib with h | h <;>
      have hv := congr_arg Fin.val h <;> simp at hv <;> omega

private lemma eventownBlock_injective (n : ℕ) :
    Function.Injective (eventownBlock n) := by
  intro S T hST
  ext k
  have hk := Finset.ext_iff.mp hST ⟨2 * k.val, by omega⟩
  simp only [mem_eventownBlock_iff] at hk
  have hdiv : (2 * k.val) / 2 = k.val := by omega
  have hk_lt : (2 * k.val) / 2 < n / 2 := by omega
  have hmk : (⟨(2 * k.val) / 2, hk_lt⟩ : Fin (n / 2)) = k := Fin.ext hdiv
  constructor
  · intro hS
    obtain ⟨_, hT⟩ := hk.mp ⟨hk_lt, hmk.symm ▸ hS⟩
    exact hmk ▸ hT
  · intro hT
    obtain ⟨_, hS⟩ := hk.mpr ⟨hk_lt, hmk.symm ▸ hT⟩
    exact hmk ▸ hS

/-- The canonical Eventown family on `Fin n`, consisting of all unions of subsets of the `n / 2`
disjoint pairs `{2k, 2k + 1}`. -/
def canonicalEventown (n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.image (eventownBlock n)

/-- The canonical disjoint-pairs family on `Fin n` is an Eventown family. -/
theorem isEventown_canonicalEventown (n : ℕ) :
    IsEventown (canonicalEventown n) := by
  intro A hA B hB
  rw [canonicalEventown, Finset.mem_image] at hA hB
  obtain ⟨S, -, rfl⟩ := hA
  obtain ⟨T, -, rfl⟩ := hB
  rw [eventownBlock_inter, card_eventownBlock]
  exact even_two_mul _

/-- The canonical Eventown family on `Fin n` achieves cardinality `2 ^ (n / 2)`. -/
theorem card_canonicalEventown (n : ℕ) :
    #(canonicalEventown n) = 2 ^ (n / 2) := by
  rw [canonicalEventown, Finset.card_image_of_injective _ (eventownBlock_injective n),
    Finset.card_univ, Fintype.card_finset, Fintype.card_fin]

/-- Sharpness of the Eventown bound: for every `n : ℕ`, there exists an Eventown family on `Fin n`
of cardinality `2 ^ (n / 2)`. -/
theorem exists_eventown_card_eq (n : ℕ) :
    ∃ ℱ : Finset (Finset (Fin n)), IsEventown ℱ ∧ #ℱ = 2 ^ (n / 2) :=
  ⟨canonicalEventown n, isEventown_canonicalEventown n, card_canonicalEventown n⟩

end Eventown

/-! ### Section 5: Berlekamp's Oddtown theorem -/

section Oddtown

variable {ι : Type*}

/-- A finite family `ℱ : Finset (Finset ι)` is an *Oddtown family* if every `A ∈ ℱ` has odd
cardinality and every pair of distinct `A, B ∈ ℱ` has even intersection cardinality. -/
def IsOddtown [DecidableEq ι] (ℱ : Finset (Finset ι)) : Prop :=
  (∀ A ∈ ℱ, Odd #A) ∧ ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → Even #(A ∩ B)

/-- Characterization of `PaperLib.ZMod2Space.IsOddtown`. -/
theorem isOddtown_iff [DecidableEq ι] {ℱ : Finset (Finset ι)} :
    IsOddtown ℱ ↔ (∀ A ∈ ℱ, Odd #A) ∧ ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → Even #(A ∩ B) := by rfl

/-- The empty family is an Oddtown family. -/
@[simp]
theorem isOddtown_empty [DecidableEq ι] :
    IsOddtown (∅ : Finset (Finset ι)) := by
  refine ⟨fun A hA ↦ False.elim (Finset.notMem_empty A hA),
    fun A hA ↦ False.elim (Finset.notMem_empty A hA)⟩

/-- Every subfamily of an Oddtown family is an Oddtown family. -/
theorem IsOddtown.mono [DecidableEq ι] {ℱ₁ ℱ₂ : Finset (Finset ι)}
    (h : ℱ₁ ⊆ ℱ₂) (hℱ₂ : IsOddtown ℱ₂) :
    IsOddtown ℱ₁ :=
  ⟨fun A hA ↦ hℱ₂.1 A (h hA), fun A hA B hB hAB ↦ hℱ₂.2 A (h hA) B (h hB) hAB⟩

/-- Dot-product characterization of an Oddtown family on a finite ground set: self dot products
equal `1` and distinct pairwise dot products equal `0` in `ZMod 2`. -/
theorem isOddtown_iff_dotProduct [Fintype ι] [DecidableEq ι] {ℱ : Finset (Finset ι)} :
    IsOddtown ℱ ↔
      (∀ A ∈ ℱ, symmDiffVec A ⬝ᵥ symmDiffVec A = 1) ∧
        ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → symmDiffVec A ⬝ᵥ symmDiffVec B = 0 := by
  rw [isOddtown_iff]
  refine and_congr ?_ ?_
  · refine forall₂_congr fun A _ ↦ ?_
    rw [dotProduct_symmDiffVec_self, zmod2_natCast_eq_one_iff]
  · refine forall₂_congr fun A _ ↦ forall₂_congr fun B _ ↦ imp_congr_right fun _ ↦ ?_
    rw [dotProduct_symmDiffVec_eq_zero_iff]

/-- The characteristic vectors of an Oddtown family are linearly independent over `ZMod 2`. -/
theorem linearIndependent_symmDiffVec_of_isOddtown [DecidableEq ι]
    {ℱ : Finset (Finset ι)} (hℱ : IsOddtown ℱ) :
    LinearIndependent (ZMod 2) (fun A : ℱ ↦ symmDiffVec A.val) := by
  let U : Finset ι := ℱ.biUnion id
  let restrict : (ι → ZMod 2) →ₗ[ZMod 2] (U → ZMod 2) :=
    { toFun := fun v u ↦ v u.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hsub : ∀ A ∈ ℱ, A ⊆ U := fun A hA ↦ Finset.subset_biUnion_of_mem id hA
  have hdot : ∀ A ∈ ℱ, ∀ B ∈ ℱ,
      restrict (symmDiffVec A) ⬝ᵥ restrict (symmDiffVec B) = (#(A ∩ B) : ZMod 2) := by
    intro A hA B hB
    unfold dotProduct
    have hterm : ∀ u : U,
        restrict (symmDiffVec A) u * restrict (symmDiffVec B) u =
          if u.val ∈ A ∩ B then 1 else 0 := by
      intro u
      simp only [restrict, LinearMap.coe_mk, AddHom.coe_mk, symmDiffVec_apply, Finset.mem_inter]
      by_cases hAu : u.val ∈ A <;> by_cases hBu : u.val ∈ B <;> simp [hAu, hBu]
    simp_rw [hterm, Finset.sum_boole]
    have hcard : #(Finset.univ.filter fun u : U ↦ u.val ∈ A ∩ B) = #(A ∩ B) := by
      refine Finset.card_bij (fun u _ ↦ u.val) ?_ ?_ ?_
      · intro u hu
        exact (Finset.mem_filter.mp hu).2
      · intro u₁ _ u₂ _ h
        exact Subtype.ext h
      · intro x hx
        have hxU : x ∈ U := hsub A hA (Finset.mem_inter.mp hx).1
        exact ⟨⟨x, hxU⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
    rw [hcard]
  have hreg : IsRightRegular (1 : ZMod 2) := fun a b h ↦ by simpa using h
  have hliU : LinearIndependent (ZMod 2) (fun A : ℱ ↦ restrict (symmDiffVec A.val)) :=
    TauCeti.linearIndependent_of_dotProduct_diagonal
      (v := fun A : ℱ ↦ restrict (symmDiffVec A.val))
      (w := fun A : ℱ ↦ restrict (symmDiffVec A.val))
      (c := fun _ : ℱ ↦ (1 : ZMod 2))
      (fun _ ↦ hreg)
      (fun A ↦ by
        rw [hdot A.val A.property A.val A.property, Finset.inter_self, zmod2_natCast_eq_one_iff]
        exact hℱ.1 A.val A.property)
      (fun A B hAB ↦ by
        rw [hdot A.val A.property B.val B.property, zmod2_natCast_eq_zero_iff]
        exact hℱ.2 A.val A.property B.val B.property (Subtype.coe_ne_coe.mpr hAB))
  exact hliU.of_comp restrict

/-- **Berlekamp's Oddtown theorem**: every Oddtown family `ℱ` on a finite ground set `ι` satisfies
`#ℱ ≤ Fintype.card ι`. -/
theorem oddTown_card_le [Fintype ι] [DecidableEq ι] {ℱ : Finset (Finset ι)}
    (hℱ : IsOddtown ℱ) :
    #ℱ ≤ Fintype.card ι := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hli := linearIndependent_symmDiffVec_of_isOddtown hℱ
  have hle := hli.fintype_card_le_finrank
  simpa [Module.finrank_pi] using hle

/-- The canonical Oddtown family on `Fin n`, consisting of all `n` singletons `{i}`. -/
def canonicalOddtown (n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.image fun i : Fin n ↦ ({i} : Finset (Fin n))

/-- Membership characterization for `PaperLib.ZMod2Space.canonicalOddtown`. -/
theorem mem_canonicalOddtown_iff {n : ℕ} {A : Finset (Fin n)} :
    A ∈ canonicalOddtown n ↔ ∃ i : Fin n, A = {i} := by
  simp only [canonicalOddtown, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩

/-- Every singleton `{i}` belongs to `canonicalOddtown n`. -/
@[simp]
theorem singleton_mem_canonicalOddtown {n : ℕ} (i : Fin n) :
    ({i} : Finset (Fin n)) ∈ canonicalOddtown n :=
  mem_canonicalOddtown_iff.mpr ⟨i, rfl⟩

/-- The family of all singletons on `Fin n` is an Oddtown family. -/
theorem isOddtown_canonicalOddtown (n : ℕ) :
    IsOddtown (canonicalOddtown n) := by
  rw [isOddtown_iff]
  constructor
  · intro A hA
    obtain ⟨i, rfl⟩ := mem_canonicalOddtown_iff.mp hA
    simp
  · intro A hA B hB hAB
    obtain ⟨i, rfl⟩ := mem_canonicalOddtown_iff.mp hA
    obtain ⟨j, rfl⟩ := mem_canonicalOddtown_iff.mp hB
    have hij : i ≠ j := fun h ↦ hAB (by rw [h])
    have hinter : ({i} : Finset (Fin n)) ∩ {j} = ∅ := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl
      exact hij
    rw [hinter]
    simp

/-- The canonical Oddtown family on `Fin n` achieves cardinality `n`. -/
theorem card_canonicalOddtown (n : ℕ) :
    #(canonicalOddtown n) = n := by
  rw [canonicalOddtown, Finset.card_image_of_injective _ Finset.singleton_injective,
    Finset.card_univ, Fintype.card_fin]

/-- Sharpness of Berlekamp's Oddtown bound: for every `n : ℕ`, there exists an Oddtown family on
`Fin n` of cardinality `n`. -/
theorem exists_oddTown_card_eq (n : ℕ) :
    ∃ ℱ : Finset (Finset (Fin n)), IsOddtown ℱ ∧ #ℱ = n :=
  ⟨canonicalOddtown n, isOddtown_canonicalOddtown n, card_canonicalOddtown n⟩

end Oddtown

/-! ### Section 6: Non-degenerate concrete witnesses -/

section ConcreteWitnesses

/-- Non-singleton Oddtown equality witness on `Fin 4`: the four `3`-element subsets of `Fin 4`
form an Oddtown family of cardinality `4`. -/
private theorem oddtown_nonSingleton_fin4_witness :
    ∃ ℱ : Finset (Finset (Fin 4)), IsOddtown ℱ ∧ #ℱ = 4 ∧ ∀ A ∈ ℱ, #A = 3 := by
  let ℱ : Finset (Finset (Fin 4)) :=
    Finset.univ.image fun i : Fin 4 ↦ ({i} : Finset (Fin 4))ᶜ
  refine ⟨ℱ, ?_, ?_, ?_⟩
  · rw [isOddtown_iff]
    constructor
    · intro A hA
      rw [Finset.mem_image] at hA
      obtain ⟨i, -, rfl⟩ := hA
      have hcard : #(({i} : Finset (Fin 4))ᶜ) = 3 := by
        rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
      rw [hcard]
      decide
    · intro A hA B hB hAB
      rw [Finset.mem_image] at hA hB
      obtain ⟨i, -, rfl⟩ := hA
      obtain ⟨j, -, rfl⟩ := hB
      have hij : i ≠ j := fun h ↦ hAB (by rw [h])
      have hinter :
          ({i} : Finset (Fin 4))ᶜ ∩ ({j} : Finset (Fin 4))ᶜ = ({i, j} : Finset (Fin 4))ᶜ := by
        ext x
        simp
      rw [hinter, Finset.card_compl, Finset.card_pair hij, Fintype.card_fin]
      decide
  · have hinj : Function.Injective (fun i : Fin 4 ↦ ({i} : Finset (Fin 4))ᶜ) := by
      intro i j h
      exact Finset.singleton_injective (compl_injective h)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · intro A hA
    rw [Finset.mem_image] at hA
    obtain ⟨i, -, rfl⟩ := hA
    rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]

/-- Eventown equality witness on `Fin 5`: `canonicalEventown 5` is an Eventown family of
cardinality `4 = 2 ^ (5 / 2)` containing a `4`-element subset. -/
private theorem eventown_fin5_witness :
    ∃ ℱ : Finset (Finset (Fin 5)),
      IsEventown ℱ ∧ #ℱ = 2 ^ (5 / 2) ∧ #ℱ = 4 ∧ ∃ A ∈ ℱ, #A = 4 := by
  refine ⟨canonicalEventown 5, isEventown_canonicalEventown 5, card_canonicalEventown 5, ?_, ?_⟩
  · rw [card_canonicalEventown]
    decide
  · refine ⟨eventownBlock 5 Finset.univ, ?_, ?_⟩
    · rw [canonicalEventown]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · rw [card_eventownBlock, Finset.card_univ, Fintype.card_fin]

/-- Concrete `2`-dimensional self-orthogonal subspace witness on `Fin 4`: the span of the
characteristic vectors of `{0, 1}` and `{2, 3}` is isotropic, satisfies `W = orthogonalSubspace W`,
has dimension `2`, and has `Nat.card (orthogonalSubspace W) = 4`. -/
private theorem selfOrthogonal_fin4_witness :
    ∃ W : Submodule (ZMod 2) (Fin 4 → ZMod 2),
      IsIsotropic W ∧
        Module.finrank (ZMod 2) W = 2 ∧
        W = orthogonalSubspace W ∧
        Nat.card (orthogonalSubspace W) = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let v : Fin 2 → (Fin 4 → ZMod 2) :=
    ![symmDiffVec ({0, 1} : Finset (Fin 4)), symmDiffVec ({2, 3} : Finset (Fin 4))]
  let W : Submodule (ZMod 2) (Fin 4 → ZMod 2) := Submodule.span (ZMod 2) (Set.range v)
  have hli : LinearIndependent (ZMod 2) v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := congr_fun hc 0
    have h2 := congr_fun hc 2
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v,
      Matrix.cons_val_zero, Matrix.cons_val_one, symmDiffVec_apply] at h0 h2
    have hc0 : c 0 = 0 := by simpa using h0
    have hc1 : c 1 = 0 := by simpa using h2
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
  have hdim : Module.finrank (ZMod 2) W = 2 := by
    simpa [W] using finrank_span_eq_card hli
  have hiso : IsIsotropic W := by
    rw [isIsotropic_iff_le_orthogonalSubspace, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, mem_orthogonalSubspace_iff]
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨i, rfl⟩
      fin_cases i <;> fin_cases j <;> decide
    · simp
    · intro x y _ _ hx hy
      rw [add_dotProduct, hx, hy, add_zero]
    · intro c x _ hx
      rw [smul_dotProduct, hx, smul_zero]
  have hdim_orth : Module.finrank (ZMod 2) (orthogonalSubspace W) = 2 := by
    rw [finrank_orthogonalSubspace, hdim, Fintype.card_fin]
  have heq : W = orthogonalSubspace W :=
    Submodule.eq_of_le_of_finrank_eq hiso (by rw [hdim, hdim_orth])
  have hcard : Nat.card (orthogonalSubspace W) = 4 := by
    rw [card_orthogonalSubspace, hdim, Fintype.card_fin]
    decide
  exact ⟨W, hiso, hdim, heq, hcard⟩

end ConcreteWitnesses

end PaperLib.ZMod2Space

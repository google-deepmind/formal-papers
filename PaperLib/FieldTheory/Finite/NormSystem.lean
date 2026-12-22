module

public import PaperLib.NumberTheory.DiophantineApproximation.HilbertBezout
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RingTheory.KrullDimension.Field
import TauCeti.FieldTheory.Finite.Four

/-!
# Segre Multilinear Bézout Bounds and Kollár–Rónyai–Szabó Norm Systems

This module develops the homogeneous coordinate algebra, Hilbert function, and projective degree of
the $r$-fold Segre cube $(\mathbb{P}^1)^r \hookrightarrow \mathbb{P}^{2^r - 1}$, proves the sharp
$r!$ multilinear Bézout bound for systems $\prod_{j = 1}^r (x_j + a_{i, j}) = c_i$ over arbitrary
fields under columnwise injectivity, and deduces the Kollár–Rónyai–Szabó bound $\le [L : K]!$ for
shifted field-norm systems $\mathrm{N}_{L / K}(x + d_i) = c_i$ over finite fields:

1. **Segre cube ideal, Hilbert function, and projective degree (`MvPolynomial`)**:
   `MvPolynomial.segreIndexEquiv r : Fin (2 ^ r) ≃ Finset (Fin r)` and `MvPolynomial.segreEmptyIdx`
   index `MvPolynomial.segreCubeAlgHom K r` and its kernel `MvPolynomial.segreCubeIdeal K r`, which
   is homogeneous for $r \ge 1$ (`MvPolynomial.isHomogeneous_segreCubeIdeal`, sharp at $r = 0$ by
   `MvPolynomial.not_isHomogeneous_segreCubeIdeal_zero`), prime over domains, relevant, and of
   Hilbert function `(t + 1) ^ r` (`MvPolynomial.hilbertFunction_segreCubeIdeal`) and projective
   degree `r!` (`MvPolynomial.hasHilbertDimDeg_segreCubeIdeal`).
2. **Pure-tensor factorization and empty boundary intersection (`MvPolynomial`)**:
   nonzero affine zeros of `segreCubeIdeal L r` admit scaled rank-one factorizations
   (`MvPolynomial.exists_pureTensor_of_eval_segreCubeIdeal`), so slicing by
   `MvPolynomial.multilinearHyperplane a c i` under columnwise injectivity of `a` yields empty
   intersection with $Z_{m_\emptyset} = 0$
   (`MvPolynomial.not_exists_mem_idealZeroLocus_segreCubeIdeal_boundary`).
3. **Multilinear Segre Bézout theorem (`MvPolynomial`)**:
   projective Nullstellensatz nonemptiness
   (`MvPolynomial.nonempty_idealZeroLocus_of_isHomogeneous_isPrime`), zero-dimensional degree bounds
   (`MvPolynomial.card_le_of_hasHilbertDimDeg_zero`), iterative graded Bézout slicing, and base
   change to `AlgebraicClosure K` yield `MvPolynomial.finite_multilinear_prod_eq`,
   `MvPolynomial.ncard_multilinear_prod_eq_le_factorial`, and
   `MvPolynomial.card_filter_multilinear_prod_eq_le_factorial`, with sharpness over `ℚ` when
   columnwise injectivity is dropped (`MvPolynomial.not_finite_multilinear_prod_eq_rat_fin_two`).
4. **Kollár–Rónyai–Szabó norm systems (`FiniteField`)**:
   Frobenius coordinates $x \mapsto (x^{q^j})_{j < r}$ yield
   `FiniteField.ncard_pow_geomSum_add_eq_le_factorial`,
   `FiniteField.card_filter_pow_geomSum_add_eq_le_factorial`,
   `FiniteField.ncard_norm_add_eq_le_factorial`, and
   `FiniteField.card_filter_norm_add_eq_le_factorial`, with sharpness $2 = 2!$ on `GaloisField 2 2`
   and $7 > 3!$ on `GaloisField 2 3`.

## Main declarations

* `MvPolynomial.segreIndexEquiv`, `MvPolynomial.segreEmptyIdx`, `MvPolynomial.segreCubeAlgHom`,
  `MvPolynomial.segreCubeIdeal`: Segre cube indexing, homomorphism, and ideal.
* `MvPolynomial.isHomogeneous_segreCubeIdeal`, `MvPolynomial.not_isHomogeneous_segreCubeIdeal_zero`,
  `MvPolynomial.isPrime_segreCubeIdeal`, `MvPolynomial.X_segreEmptyIdx_notMem_segreCubeIdeal`,
  `MvPolynomial.hilbertFunction_segreCubeIdeal`, `MvPolynomial.hasHilbertDimDeg_segreCubeIdeal`.
* `MvPolynomial.exists_pureTensor_of_eval_segreCubeIdeal`, `MvPolynomial.multilinearHyperplane`,
  `MvPolynomial.isHomogeneous_multilinearHyperplane`,
  `MvPolynomial.not_exists_mem_idealZeroLocus_segreCubeIdeal_boundary`.
* `MvPolynomial.nonempty_idealZeroLocus_of_isHomogeneous_isPrime`,
  `MvPolynomial.card_le_of_hasHilbertDimDeg_zero`, `MvPolynomial.finite_multilinear_prod_eq`,
  `MvPolynomial.ncard_multilinear_prod_eq_le_factorial`,
  `MvPolynomial.card_filter_multilinear_prod_eq_le_factorial`,
  `MvPolynomial.not_finite_multilinear_prod_eq_rat_fin_two`.
* `FiniteField.ncard_pow_geomSum_add_eq_le_factorial`,
  `FiniteField.card_filter_pow_geomSum_add_eq_le_factorial`,
  `FiniteField.ncard_norm_add_eq_le_factorial`,
  `FiniteField.card_filter_norm_add_eq_le_factorial`,
  `FiniteField.ncard_pow_geomSum_add_eq_galoisField_two_two`,
  `FiniteField.ncard_norm_add_eq_galoisField_two_two`,
  `FiniteField.ncard_pow_geomSum_add_gt_factorial_galoisField_two_three`.

## References

* Ivan Livinsky, *A construction for bipatite Tur\'an numbers*, arXiv:2101.06726 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Topology MvPolynomial
open scoped LinearAlgebra.Projectivization

attribute [local instance] MvPolynomial.gradedAlgebra

namespace MvPolynomial

/-! ### 1. Segre Cube Ideal, Hilbert Function, and Projective Degree -/

section SegreCubeDefs

/-- Equivalence `Fin (2 ^ r) ≃ Finset (Fin r)` indexing the homogeneous coordinates of the
$r$-fold Segre cube $(\mathbb{P}^1)^r \hookrightarrow \mathbb{P}^{2^r - 1}$ by subsets of
`Fin r`. -/
noncomputable def segreIndexEquiv (r : ℕ) : Fin (2 ^ r) ≃ Finset (Fin r) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

/-- Unfolding equation for `MvPolynomial.segreIndexEquiv`. -/
theorem segreIndexEquiv_def (r : ℕ) :
    segreIndexEquiv r = (Fintype.equivFinOfCardEq (by simp)).symm := by rfl

/-- The coordinate index in `Fin (2 ^ r)` corresponding to the empty subset `∅ : Finset (Fin r)`. -/
noncomputable def segreEmptyIdx (r : ℕ) : Fin (2 ^ r) :=
  (segreIndexEquiv r).symm ∅

/-- Unfolding equation for `MvPolynomial.segreEmptyIdx`. -/
theorem segreEmptyIdx_def (r : ℕ) :
    segreEmptyIdx r = (segreIndexEquiv r).symm ∅ := by rfl

@[simp, grind =]
theorem segreIndexEquiv_segreEmptyIdx (r : ℕ) :
    segreIndexEquiv r (segreEmptyIdx r) = ∅ :=
  (segreIndexEquiv r).apply_symm_apply ∅

/-- The $K$-algebra homomorphism $K[Z_0, \dots, Z_{2^r - 1}] \to K[X_{j, 1}, X_{j, 0}]$ defining the
$r$-fold Segre cube $(\mathbb{P}^1)^r \hookrightarrow \mathbb{P}^{2^r - 1}$. -/
noncomputable def segreCubeAlgHom (K : Type*) [CommSemiring K] (r : ℕ) :
    MvPolynomial (Fin (2 ^ r)) K →ₐ[K] MvPolynomial (Fin r × Bool) K :=
  MvPolynomial.aeval fun m ↦
    (∏ j ∈ segreIndexEquiv r m, X (j, true)) *
      (∏ j ∈ Finset.univ \ segreIndexEquiv r m, X (j, false))

/-- Unfolding equation for `MvPolynomial.segreCubeAlgHom`. -/
theorem segreCubeAlgHom_def (K : Type*) [CommSemiring K] (r : ℕ) :
    segreCubeAlgHom K r =
      MvPolynomial.aeval fun m ↦
        (∏ j ∈ segreIndexEquiv r m, X (j, true)) *
          (∏ j ∈ Finset.univ \ segreIndexEquiv r m, X (j, false)) := by rfl

@[simp, grind =]
theorem segreCubeAlgHom_X (K : Type*) [CommSemiring K] (r : ℕ) (m : Fin (2 ^ r)) :
    segreCubeAlgHom K r (X m) =
      (∏ j ∈ segreIndexEquiv r m, X (j, true)) *
        (∏ j ∈ Finset.univ \ segreIndexEquiv r m, X (j, false)) := by
  rw [segreCubeAlgHom_def, aeval_X]

/-- Constants map to constants under `MvPolynomial.segreCubeAlgHom`. -/
@[grind =]
theorem segreCubeAlgHom_C (K : Type*) [CommSemiring K] (r : ℕ) (c : K) :
    segreCubeAlgHom K r (C c) = C c := by
  rw [segreCubeAlgHom_def, aeval_C, algebraMap_eq]

/-- The empty-subset Segre variable maps to the product of the second-slot variables
`∏ j : Fin r, X (j, false)`. -/
theorem segreCubeAlgHom_X_segreEmptyIdx (K : Type*) [CommSemiring K] (r : ℕ) :
    segreCubeAlgHom K r (X (segreEmptyIdx r)) = ∏ j : Fin r, X (j, false) := by
  simp [segreCubeAlgHom_X]

/-- Every coordinate image `segreCubeAlgHom K r (X m)` is homogeneous of total degree `r`. -/
theorem isHomogeneous_segreCubeAlgHom_X (K : Type*) [CommSemiring K] (r : ℕ) (m : Fin (2 ^ r)) :
    (segreCubeAlgHom K r (X m)).IsHomogeneous r := by
  rw [segreCubeAlgHom_X]
  set S := segreIndexEquiv r m
  have h1 : (∏ j ∈ S, (X (j, true) : MvPolynomial (Fin r × Bool) K)).IsHomogeneous S.card := by
    simpa using IsHomogeneous.prod S (fun j ↦ (X (j, true) : MvPolynomial (Fin r × Bool) K))
      (fun _ ↦ 1) (fun j _ ↦ isHomogeneous_X K (j, true))
  have h2 : (∏ j ∈ Finset.univ \ S,
      (X (j, false) : MvPolynomial (Fin r × Bool) K)).IsHomogeneous (Finset.univ \ S).card := by
    simpa using IsHomogeneous.prod (Finset.univ \ S)
      (fun j ↦ (X (j, false) : MvPolynomial (Fin r × Bool) K))
      (fun _ ↦ 1) (fun j _ ↦ isHomogeneous_X K (j, false))
  have hcard : S.card + (Finset.univ \ S).card = r := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S), Finset.card_fin]
  simpa [hcard] using h1.mul h2

/-- `segreCubeAlgHom K r` maps degree-`t` homogeneous polynomials to degree-`r * t` homogeneous
polynomials. -/
theorem isHomogeneous_segreCubeAlgHom {K : Type*} [CommSemiring K] {r t : ℕ}
    {f : MvPolynomial (Fin (2 ^ r)) K} (hf : f.IsHomogeneous t) :
    (segreCubeAlgHom K r f).IsHomogeneous (r * t) := by
  rw [segreCubeAlgHom_def, aeval_def, algebraMap_eq]
  exact hf.eval₂ C _ (isHomogeneous_C _) fun m ↦ by
    simpa [segreCubeAlgHom_X] using isHomogeneous_segreCubeAlgHom_X K r m

/-- The defining ideal of the $r$-fold Segre cube in `MvPolynomial (Fin (2 ^ r)) K`, defined as the
kernel of `segreCubeAlgHom K r`. -/
noncomputable def segreCubeIdeal (K : Type*) [CommRing K] (r : ℕ) :
    Ideal (MvPolynomial (Fin (2 ^ r)) K) :=
  RingHom.ker (segreCubeAlgHom K r).toRingHom

/-- Unfolding equation for `MvPolynomial.segreCubeIdeal`. -/
theorem segreCubeIdeal_def (K : Type*) [CommRing K] (r : ℕ) :
    segreCubeIdeal K r = RingHom.ker (segreCubeAlgHom K r).toRingHom := by rfl

@[simp, grind =]
theorem mem_segreCubeIdeal_iff {K : Type*} [CommRing K] {r : ℕ}
    {f : MvPolynomial (Fin (2 ^ r)) K} :
    f ∈ segreCubeIdeal K r ↔ segreCubeAlgHom K r f = 0 := Iff.rfl

end SegreCubeDefs

section SegreCubeProperties

private noncomputable def segreVertexExp {r : ℕ} (S : Finset (Fin r)) : (Fin r × Bool) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun p ↦
    if p.2 then (if p.1 ∈ S then 1 else 0) else (if p.1 ∈ S then 0 else 1)

private lemma segreVertexExp_apply {r : ℕ} (S : Finset (Fin r)) (j : Fin r) (b : Bool) :
    segreVertexExp S (j, b) =
      if b then (if j ∈ S then 1 else 0) else (if j ∈ S then 0 else 1) := by
  simp [segreVertexExp]

private lemma segreVertexExp_sum_bool {r : ℕ} (S : Finset (Fin r)) (j : Fin r) :
    segreVertexExp S (j, true) + segreVertexExp S (j, false) = 1 := by
  rw [segreVertexExp_apply, segreVertexExp_apply]
  by_cases hj : j ∈ S <;> simp [hj]

private lemma finsupp_sum_apply {α β M : Type*} [AddCommMonoid M] (A : Finset α)
    (f : α → (β →₀ M)) (b : β) :
    (∑ a ∈ A, f a) b = ∑ a ∈ A, f a b := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma segreCubeAlgHom_X_eq_monomial (K : Type*) [CommSemiring K] (r : ℕ)
    (m : Fin (2 ^ r)) :
    segreCubeAlgHom K r (X m) = monomial (segreVertexExp (segreIndexEquiv r m)) 1 := by
  classical
  rw [segreCubeAlgHom_X, monomial_eq, C_1, one_mul]
  set S := segreIndexEquiv r m
  have hprod : (segreVertexExp S).prod
      (fun p e ↦ (X p : MvPolynomial (Fin r × Bool) K) ^ e) =
      ∏ j : Fin r, if j ∈ S then X (j, true) else X (j, false) := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Fintype.prod_bool, segreVertexExp_apply, segreVertexExp_apply]
    by_cases hj : j ∈ S <;> simp [hj]
  rw [hprod]
  have hsdiff : Finset.univ \ S = Finset.univ.filter (fun j : Fin r ↦ j ∉ S) := by ext j; simp
  have hfilt : S = Finset.univ.filter (fun j : Fin r ↦ j ∈ S) := by ext j; simp
  have hlhs1 : (∏ j ∈ S, (X (j, true) : MvPolynomial (Fin r × Bool) K)) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ j ∈ S), X (j, true) := by rw [← hfilt]
  rw [hlhs1, hsdiff, Finset.prod_ite]

private lemma segreCubeAlgHom_homogeneousComponent {K : Type*} [CommRing K] {r : ℕ} (hr : 1 ≤ r)
    (t : ℕ) (f : MvPolynomial (Fin (2 ^ r)) K) :
    homogeneousComponent (r * t) (segreCubeAlgHom K r f) =
      segreCubeAlgHom K r (homogeneousComponent t f) := by
  conv_lhs => rw [← sum_homogeneousComponent f]
  rw [map_sum, map_sum]
  have hterm : ∀ i ∈ Finset.range (f.totalDegree + 1),
      homogeneousComponent (r * t) (segreCubeAlgHom K r (homogeneousComponent i f)) =
        if i = t then segreCubeAlgHom K r (homogeneousComponent i f) else 0 := fun i _ ↦ by
    rw [homogeneousComponent_of_mem
      (isHomogeneous_segreCubeAlgHom (homogeneousComponent_isHomogeneous i f))]
    have heq : (r * t = r * i) ↔ i = t :=
      ⟨fun h ↦ (Nat.eq_of_mul_eq_mul_left (by omega) h).symm, fun h ↦ by rw [h]⟩
    simp [heq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with ht
  · rfl
  · have hge : f.totalDegree < t := by have := Finset.mem_range.not.mp ht; omega
    rw [homogeneousComponent_eq_zero t f hge, map_zero]

/-- For `1 ≤ r`, `segreCubeIdeal K r` is a homogeneous ideal in `MvPolynomial (Fin (2 ^ r)) K`. -/
theorem isHomogeneous_segreCubeIdeal {K : Type*} [CommRing K] {r : ℕ} (hr : 1 ≤ r) :
    (segreCubeIdeal K r).IsHomogeneous (homogeneousSubmodule (Fin (2 ^ r)) K) := by
  intro t f hf
  rw [mem_segreCubeIdeal_iff] at hf
  have hcoe : (DirectSum.decompose (homogeneousSubmodule (Fin (2 ^ r)) K) f t :
      MvPolynomial (Fin (2 ^ r)) K) = homogeneousComponent t f := by
    rw [← DirectSum.Decomposition.decompose'_eq]
    exact MvPolynomial.decomposition.decompose'_apply f t
  rw [hcoe, mem_segreCubeIdeal_iff, ← segreCubeAlgHom_homogeneousComponent hr t f, hf, map_zero]

/-- Sharpness of `1 ≤ r` in `isHomogeneous_segreCubeIdeal`: over any nontrivial commutative ring
`K`, `segreCubeIdeal K 0` contains `X 0 - 1` and is therefore not homogeneous. -/
theorem not_isHomogeneous_segreCubeIdeal_zero (K : Type*) [CommRing K] [Nontrivial K] :
    ¬ (segreCubeIdeal K 0).IsHomogeneous (homogeneousSubmodule (Fin (2 ^ 0)) K) := by
  intro hhom
  have hmem : (X 0 - 1 : MvPolynomial (Fin (2 ^ 0)) K) ∈ segreCubeIdeal K 0 := by
    rw [mem_segreCubeIdeal_iff, map_sub, map_one, segreCubeAlgHom_X]
    have hempty1 : segreIndexEquiv 0 0 = ∅ := Subsingleton.elim _ _
    simp [hempty1]
  have h0 := homogeneousComponent_mem_of_mem hhom hmem 0
  rw [map_sub, homogeneousComponent_of_mem (isHomogeneous_X K 0),
    homogeneousComponent_of_mem (isHomogeneous_one _ K), mem_segreCubeIdeal_iff] at h0
  simp at h0

/-- Over an integral domain `K`, `segreCubeIdeal K r` is a prime ideal for every `r : ℕ`. -/
theorem isPrime_segreCubeIdeal (K : Type*) [CommRing K] [IsDomain K] (r : ℕ) :
    (segreCubeIdeal K r).IsPrime := by
  rw [segreCubeIdeal_def]
  exact RingHom.ker_isPrime (segreCubeAlgHom K r).toRingHom

/-- Over any nontrivial commutative ring `K`, `X (segreEmptyIdx r)` does not belong to
`segreCubeIdeal K r`. -/
theorem X_segreEmptyIdx_notMem_segreCubeIdeal (K : Type*) [CommRing K] [Nontrivial K] (r : ℕ) :
    (X (segreEmptyIdx r) : MvPolynomial (Fin (2 ^ r)) K) ∉ segreCubeIdeal K r := by
  rw [mem_segreCubeIdeal_iff, segreCubeAlgHom_X_segreEmptyIdx]
  intro h0
  have hev := congrArg (MvPolynomial.eval (fun _ : Fin r × Bool ↦ (1 : K))) h0
  simp at hev

/-- Over any nontrivial commutative ring `K`, `segreCubeIdeal K r` is relevant (`∃ m, X m ∉ I`). -/
theorem exists_X_notMem_segreCubeIdeal (K : Type*) [CommRing K] [Nontrivial K] (r : ℕ) :
    ∃ m : Fin (2 ^ r), (X m : MvPolynomial (Fin (2 ^ r)) K) ∉ segreCubeIdeal K r :=
  ⟨segreEmptyIdx r, X_segreEmptyIdx_notMem_segreCubeIdeal K r⟩

private noncomputable def multidegreeExp {r t : ℕ} (a : Fin r → Fin (t + 1)) :
    (Fin r × Bool) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun p ↦ if p.2 then (a p.1 : ℕ) else t - (a p.1 : ℕ)

private lemma multidegreeExp_apply {r t : ℕ} (a : Fin r → Fin (t + 1)) (j : Fin r) (b : Bool) :
    multidegreeExp a (j, b) = if b then (a j : ℕ) else t - (a j : ℕ) := by
  simp [multidegreeExp]

private lemma multidegreeExp_injective (r t : ℕ) :
    Function.Injective (multidegreeExp (r := r) (t := t)) := by
  intro a₁ a₂ h
  funext j
  have hj := Finsupp.ext_iff.mp h (j, true)
  simp only [multidegreeExp_apply, ↓reduceIte] at hj
  exact Fin.ext hj

private noncomputable def ferrersMonomial (K : Type*) [CommSemiring K] (r t : ℕ)
    (a : Fin r → Fin (t + 1)) : MvPolynomial (Fin (2 ^ r)) K :=
  ∏ k : Fin t,
    X ((segreIndexEquiv r).symm (Finset.univ.filter fun j : Fin r ↦ (k : ℕ) < (a j : ℕ)))

private lemma isHomogeneous_ferrersMonomial (K : Type*) [CommSemiring K] (r t : ℕ)
    (a : Fin r → Fin (t + 1)) :
    (ferrersMonomial K r t a).IsHomogeneous t := by
  simpa [ferrersMonomial] using IsHomogeneous.prod (Finset.univ : Finset (Fin t))
    (fun k : Fin t ↦ (X ((segreIndexEquiv r).symm
      (Finset.univ.filter fun j : Fin r ↦ (k : ℕ) < (a j : ℕ))) : MvPolynomial (Fin (2 ^ r)) K))
    (fun _ ↦ 1) (fun _ _ ↦ isHomogeneous_X K _)

private lemma segreCubeAlgHom_ferrersMonomial (K : Type*) [CommSemiring K] (r t : ℕ)
    (a : Fin r → Fin (t + 1)) :
    segreCubeAlgHom K r (ferrersMonomial K r t a) = monomial (multidegreeExp a) 1 := by
  classical
  rw [ferrersMonomial, map_prod]
  have hstep : ∀ k : Fin t,
      segreCubeAlgHom K r (X ((segreIndexEquiv r).symm
        (Finset.univ.filter fun j : Fin r ↦ (k : ℕ) < (a j : ℕ)))) =
        ∏ j : Fin r, if (k : ℕ) < (a j : ℕ) then X (j, true) else X (j, false) := fun k ↦ by
    rw [segreCubeAlgHom_X, (segreIndexEquiv r).apply_symm_apply]
    have hsdiff : Finset.univ \ (Finset.univ.filter fun j : Fin r ↦ (k : ℕ) < (a j : ℕ)) =
        Finset.univ.filter (fun j : Fin r ↦ ¬ (k : ℕ) < (a j : ℕ)) := by ext j; simp
    rw [hsdiff, Finset.prod_ite]
  simp_rw [hstep]
  rw [Finset.prod_comm]
  have hmon : (monomial (multidegreeExp a) (1 : K) : MvPolynomial (Fin r × Bool) K) =
      ∏ j : Fin r,
        (X (j, true) : MvPolynomial (Fin r × Bool) K) ^ (a j : ℕ) *
          (X (j, false) : MvPolynomial (Fin r × Bool) K) ^ (t - (a j : ℕ)) := by
    rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Fintype.prod_bool, multidegreeExp_apply, multidegreeExp_apply]; simp
  rw [hmon]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hlt_card : (Finset.univ.filter fun k : Fin t ↦ (k : ℕ) < (a j : ℕ)).card = (a j : ℕ) := by
    have haj : (a j : ℕ) ≤ t := Nat.lt_succ_iff.mp (a j).isLt
    let e : Fin (a j : ℕ) ≃ {k : Fin t // (k : ℕ) < (a j : ℕ)} :=
      { toFun := fun k ↦ ⟨⟨k.val, lt_of_lt_of_le k.isLt haj⟩, k.isLt⟩
        invFun := fun k ↦ ⟨k.val.val, k.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    simpa [Fintype.card_subtype] using (Fintype.card_congr e).symm
  have hge_card : (Finset.univ.filter fun k : Fin t ↦ ¬ (k : ℕ) < (a j : ℕ)).card =
      t - (a j : ℕ) := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin t)))
      (fun k : Fin t ↦ (k : ℕ) < (a j : ℕ))
    rw [hlt_card, Finset.card_fin] at hsum; omega
  rw [hlt_card, hge_card]

private lemma segreCubeAlgHom_monomial_exists_multidegreeExp {K : Type*} [CommSemiring K]
    {r t : ℕ} {d : Fin (2 ^ r) →₀ ℕ} (hd : ∑ m ∈ d.support, d m = t) (c : K) :
    ∃ a : Fin r → Fin (t + 1),
      segreCubeAlgHom K r (monomial d c) = c • monomial (multidegreeExp a) 1 := by
  classical
  let s : (Fin r × Bool) →₀ ℕ := ∑ m ∈ d.support, d m • segreVertexExp (segreIndexEquiv r m)
  have hhom_mon : segreCubeAlgHom K r (monomial d c) = monomial s c := by
    rw [monomial_eq, map_mul, segreCubeAlgHom_C, Finsupp.prod, map_prod]
    have hpow : ∀ m ∈ d.support,
        segreCubeAlgHom K r (X m ^ d m) =
          monomial (d m • segreVertexExp (segreIndexEquiv r m)) (1 : K) := fun m _ ↦ by
      rw [map_pow, segreCubeAlgHom_X_eq_monomial, monomial_pow, one_pow]
    rw [Finset.prod_congr rfl hpow]
    have hprod_mon : ∀ (A : Finset (Fin (2 ^ r))) (f : Fin (2 ^ r) → ((Fin r × Bool) →₀ ℕ)),
        (∏ m ∈ A, (monomial (f m) (1 : K) : MvPolynomial (Fin r × Bool) K)) =
          monomial (∑ m ∈ A, f m) 1 := by
      intro A f
      induction A using Finset.induction_on with
      | empty => simp
      | insert m A hm ih =>
        rw [Finset.prod_insert hm, Finset.sum_insert hm, ih, monomial_mul_monomial, one_mul]
    rw [hprod_mon, ← smul_eq_C_mul, smul_monomial, smul_eq_mul, mul_one]
  have hs_sum : ∀ j : Fin r, s (j, true) + s (j, false) = t := fun j ↦ by
    simp only [s, finsupp_sum_apply, smul_apply, smul_eq_mul,
      ← Finset.sum_add_distrib, ← mul_add, segreVertexExp_sum_bool, mul_one, hd]
  let a : Fin r → Fin (t + 1) := fun j ↦ ⟨s (j, true), by have := hs_sum j; omega⟩
  refine ⟨a, ?_⟩
  rw [hhom_mon, smul_monomial, smul_eq_mul, mul_one]
  refine congrArg (fun u ↦ monomial u c) (Finsupp.ext fun ⟨j, b⟩ ↦ ?_)
  rw [multidegreeExp_apply]
  cases b
  · have := hs_sum j; simp [a]; omega
  · simp [a]

/-- Over any field `K`, the Hilbert function of `segreCubeIdeal K r` in degree `t` is exact:
`hilbertFunction (segreCubeIdeal K r) t = (t + 1) ^ r`. -/
theorem hilbertFunction_segreCubeIdeal {K : Type*} [Field K] (r t : ℕ) :
    hilbertFunction (segreCubeIdeal K r) t = (t + 1) ^ r := by
  let ψ₀ : homogeneousSubmodule (Fin (2 ^ r)) K t →ₗ[K] MvPolynomial (Fin r × Bool) K :=
    (segreCubeAlgHom K r).toLinearMap.comp (homogeneousSubmodule (Fin (2 ^ r)) K t).subtype
  let ψ : GradedQuotient (segreCubeIdeal K r) t →ₗ[K] MvPolynomial (Fin r × Bool) K :=
    (idealHomogeneousSubmodule (segreCubeIdeal K r) t).liftQ ψ₀ fun g hg ↦
      mem_segreCubeIdeal_iff.mp ((mem_idealHomogeneousSubmodule_iff _ t g).mp hg)
  have hψ_inj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨g, rfl⟩ := mkGradedQuotient_surjective (segreCubeIdeal K r) t x
    change segreCubeAlgHom K r g.val = 0 at hx
    exact (mkGradedQuotient_eq_zero_iff (segreCubeIdeal K r) t g).mpr
      (mem_segreCubeIdeal_iff.mpr hx)
  let b : (Fin r → Fin (t + 1)) → GradedQuotient (segreCubeIdeal K r) t := fun a ↦
    mkGradedQuotient (segreCubeIdeal K r) t
      ⟨ferrersMonomial K r t a,
        (mem_homogeneousSubmodule t _).mpr (isHomogeneous_ferrersMonomial K r t a)⟩
  have hψb : ∀ a : Fin r → Fin (t + 1), ψ (b a) = monomial (multidegreeExp a) (1 : K) :=
    segreCubeAlgHom_ferrersMonomial K r t
  have hli_comp : LinearIndependent K (ψ ∘ b) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a₀
    have hcoeff : (∑ i, c i • (ψ ∘ b) i).coeff (multidegreeExp a₀) = 0 := by rw [hc]; simp
    simp only [Function.comp_apply, hψb, coeff_sum, AddMonoidAlgebra.coeff_smul,
      smul_apply] at hcoeff
    rw [Finset.sum_eq_single a₀] at hcoeff
    · simpa using hcoeff
    · intro a _ ha
      have hne : multidegreeExp a₀ ≠ multidegreeExp a :=
        fun h ↦ ha (multidegreeExp_injective r t h.symm)
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ a₀))
  have hli : LinearIndependent K b := LinearIndependent.of_comp ψ hli_comp
  have hspan : ⊤ ≤ Submodule.span K (Set.range b) := by
    rintro x -
    obtain ⟨⟨F, hF⟩, rfl⟩ := mkGradedQuotient_surjective (segreCubeIdeal K r) t x
    induction hF using IsWeightedHomogeneous.induction_on with
    | zero =>
      change mkGradedQuotient (segreCubeIdeal K r) t 0 ∈ _
      rw [map_zero]; exact Submodule.zero_mem _
    | add p q hp hq ihp ihq =>
      change mkGradedQuotient (segreCubeIdeal K r) t (⟨p, hp⟩ + ⟨q, hq⟩) ∈ _
      rw [map_add]; exact Submodule.add_mem _ ihp ihq
    | monomial d c hd =>
      have hsum : ∑ m ∈ d.support, d m = t := by
        simpa [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul] using hd
      obtain ⟨a, ha⟩ := segreCubeAlgHom_monomial_exists_multidegreeExp hsum c
      have hmem : monomial d c ∈ homogeneousSubmodule (Fin (2 ^ r)) K t :=
        (mem_homogeneousSubmodule t _).mpr
          (isHomogeneous_monomial c (by rw [Finsupp.degree_eq_weight_one]; exact hd))
      have heq : mkGradedQuotient (segreCubeIdeal K r) t ⟨monomial d c, hmem⟩ = c • b a :=
        hψ_inj (by rw [map_smul, hψb]; exact ha)
      rw [heq]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨a, rfl⟩)
  let B : Module.Basis (Fin r → Fin (t + 1)) K (GradedQuotient (segreCubeIdeal K r) t) :=
    Module.Basis.mk hli hspan
  rw [hilbertFunction_def, Module.finrank_eq_card_basis B]
  simp

/-- Over any field `K`, `segreCubeIdeal K r` has asymptotic Hilbert dimension `r` and projective
degree `r.factorial`. -/
theorem hasHilbertDimDeg_segreCubeIdeal {K : Type*} [Field K] (r : ℕ) :
    HasHilbertDimDeg (segreCubeIdeal K r) r r.factorial := by
  rw [hasHilbertDimDeg_iff]
  refine ⟨Nat.factorial_pos r, ?_⟩
  have h1 : Tendsto (fun t : ℕ ↦ ((1 : ℝ) + (t : ℝ)⁻¹) ^ r * (r.factorial : ℝ))
      atTop (𝓝 (((1 : ℝ) + 0) ^ r * (r.factorial : ℝ))) :=
    ((tendsto_const_nhds.add
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).pow r).mul
      tendsto_const_nhds
  simp only [add_zero, one_pow, one_mul] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hilbertFunction_segreCubeIdeal, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  have hpow : (((t : ℝ) + 1) / (t : ℝ)) ^ r = ((1 : ℝ) + (t : ℝ)⁻¹) ^ r := by
    congr 1; field_simp [ht0]
  rw [← hpow, div_pow]
  field_simp [ht0]

end SegreCubeProperties

/-! ### 2. Pure-Tensor Factorization and Empty Boundary Intersection -/

section PureTensorAndBoundary

private lemma segre_pureTensor_poly_mem (L : Type*) [CommRing L] (r : ℕ)
    (m₀ m : Fin (2 ^ r)) :
    X m₀ ^ (r - 1) * X m -
      (∏ j ∈ segreIndexEquiv r m,
        (X ((segreIndexEquiv r).symm (insert j (segreIndexEquiv r m₀))) :
          MvPolynomial (Fin (2 ^ r)) L)) *
      (∏ j ∈ Finset.univ \ segreIndexEquiv r m,
        (X ((segreIndexEquiv r).symm ((segreIndexEquiv r m₀).erase j)) :
          MvPolynomial (Fin (2 ^ r)) L)) ∈ segreCubeIdeal L r := by
  classical
  rw [mem_segreCubeIdeal_iff, map_sub, sub_eq_zero, map_mul, map_mul, map_pow, map_prod, map_prod]
  have hprod_mon : ∀ (A : Finset (Fin r)) (f : Fin r → Finset (Fin r)),
      (∏ j ∈ A, segreCubeAlgHom L r (X ((segreIndexEquiv r).symm (f j)))) =
        monomial (∑ j ∈ A, segreVertexExp (f j)) (1 : L) := by
    intro A f
    induction A using Finset.induction_on with
    | empty => simp
    | insert j A hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, segreCubeAlgHom_X_eq_monomial,
        (segreIndexEquiv r).apply_symm_apply, monomial_mul_monomial, one_mul]
  rw [segreCubeAlgHom_X_eq_monomial L r m₀, segreCubeAlgHom_X_eq_monomial L r m,
    monomial_pow, one_pow, monomial_mul_monomial, one_mul, hprod_mon, hprod_mon,
    monomial_mul_monomial, one_mul]
  set S₀ := segreIndexEquiv r m₀
  set S := segreIndexEquiv r m
  refine congrArg (fun u ↦ monomial u (1 : L)) (Finsupp.ext fun ⟨k, b⟩ ↦ ?_)
  have hr : 1 ≤ r := by have := k.isLt; omega
  have hcard : S.card + (Finset.univ \ S).card = r := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S), Finset.card_fin]
  have htrue : (r - 1) * segreVertexExp S₀ (k, true) + segreVertexExp S (k, true) =
      (∑ j ∈ S, segreVertexExp (insert j S₀) (k, true)) +
        ∑ j ∈ Finset.univ \ S, segreVertexExp (S₀.erase j) (k, true) := by
    simp only [segreVertexExp_apply, ↓reduceIte]
    have hins : ∑ j ∈ S, (if k ∈ insert j S₀ then (1 : ℕ) else 0) =
        if k ∈ S₀ then S.card else (if k ∈ S then 1 else 0) := by
      by_cases hk0 : k ∈ S₀
      · have h1 : ∀ j ∈ S, (if k ∈ insert j S₀ then (1 : ℕ) else 0) = 1 :=
          fun _ _ ↦ by simp [Finset.mem_insert_of_mem hk0]
        rw [Finset.sum_congr rfl h1]; simp [hk0]
      · have h1 : ∀ j ∈ S, (if k ∈ insert j S₀ then (1 : ℕ) else 0) = if j = k then 1 else 0 :=
          fun j _ ↦ by
            by_cases hjk : j = k
            · subst hjk; simp
            · simp [hjk, Ne.symm hjk, hk0]
        rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']; simp [hk0]
    have hera : ∑ j ∈ Finset.univ \ S, (if k ∈ S₀.erase j then (1 : ℕ) else 0) =
        if k ∈ S₀ then (if k ∈ S then (Finset.univ \ S).card else (Finset.univ \ S).card - 1)
        else 0 := by
      by_cases hk0 : k ∈ S₀
      · by_cases hkS : k ∈ S
        · have hall : ∀ j ∈ Finset.univ \ S, (if k ∈ S₀.erase j then (1 : ℕ) else 0) = 1 :=
            fun j hj ↦ by
              have hkj : k ≠ j := fun h ↦ (Finset.mem_sdiff.mp hj).2 (h ▸ hkS)
              simp [hkj, hk0]
          rw [Finset.sum_congr rfl hall]; simp [hk0, hkS]
        · have hk_mem : k ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hkS⟩
          have hrew : ∀ j ∈ Finset.univ \ S,
              (if k ∈ S₀.erase j then (1 : ℕ) else 0) = if j ≠ k then 1 else 0 := fun j _ ↦ by
            by_cases hjk : j = k
            · subst hjk; simp
            · simp [hjk, Ne.symm hjk, hk0]
          rw [Finset.sum_congr rfl hrew, Finset.sum_ite, Finset.sum_const, Finset.sum_const]
          have hfilt : (Finset.univ \ S).filter (fun j ↦ j ≠ k) = (Finset.univ \ S).erase k := by
            ext j; simp [and_comm]
          simp [hk0, hkS, hfilt, Finset.card_erase_of_mem hk_mem]
      · have h0 : ∀ j ∈ Finset.univ \ S, (if k ∈ S₀.erase j then (1 : ℕ) else 0) = 0 :=
          fun j _ ↦ by
            have hnot : k ∉ S₀.erase j := fun h ↦ hk0 (Finset.mem_of_mem_erase h)
            simp [hnot]
        rw [Finset.sum_congr rfl h0]; simp [hk0]
    rw [hins, hera]
    by_cases hk0 : k ∈ S₀ <;> by_cases hkS : k ∈ S
    · simp [hk0, hkS, hcard]; omega
    · have hpos : 1 ≤ (Finset.univ \ S).card :=
        Finset.card_pos.mpr ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hkS⟩⟩
      simp [hk0, hkS]; omega
    · simp [hk0, hkS]
    · simp [hk0, hkS]
  simp only [FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul, finsupp_sum_apply]
  cases b
  · have hlhs1 := segreVertexExp_sum_bool S₀ k
    have hlhs2 := segreVertexExp_sum_bool S k
    have hrhs1 : (∑ j ∈ S, segreVertexExp (insert j S₀) (k, true)) +
        ∑ j ∈ S, segreVertexExp (insert j S₀) (k, false) = S.card := by
      simp_rw [← Finset.sum_add_distrib, segreVertexExp_sum_bool, Finset.sum_const, smul_eq_mul,
        mul_one]
    have hrhs2 : (∑ j ∈ Finset.univ \ S, segreVertexExp (S₀.erase j) (k, true)) +
        ∑ j ∈ Finset.univ \ S, segreVertexExp (S₀.erase j) (k, false) =
          (Finset.univ \ S).card := by
      simp_rw [← Finset.sum_add_distrib, segreVertexExp_sum_bool, Finset.sum_const, smul_eq_mul,
        mul_one]
    have hmul : (r - 1) * segreVertexExp S₀ (k, true) +
        (r - 1) * segreVertexExp S₀ (k, false) = r - 1 := by
      rw [← mul_add, hlhs1, mul_one]
    omega
  · exact htrue

/-- **Pure-Tensor Factorization on the Segre Cone**: for any nonzero tuple `z : Fin (2 ^ r) → L`
over a field `L` vanishing on `segreCubeIdeal L r`, there exist an index `m₀` with `z m₀ ≠ 0` and
vectors `u, v : Fin r → L` with `(u j, v j) ≠ (0, 0)` for all `j` such that
`z m₀ ^ (r - 1) * z m = (∏ j ∈ S, u j) * (∏ j ∈ univ \ S, v j)` for all `m`. -/
theorem exists_pureTensor_of_eval_segreCubeIdeal {L : Type*} [Field L] {r : ℕ}
    {z : Fin (2 ^ r) → L} (hz_ne : z ≠ 0)
    (hzI : ∀ g ∈ segreCubeIdeal L r, MvPolynomial.eval z g = 0) :
    ∃ (m₀ : Fin (2 ^ r)) (u v : Fin r → L),
      z m₀ ≠ 0 ∧
      (∀ j : Fin r, (u j, v j) ≠ (0, 0)) ∧
      ∀ m : Fin (2 ^ r),
        z m₀ ^ (r - 1) * z m =
          (∏ j ∈ segreIndexEquiv r m, u j) *
            (∏ j ∈ Finset.univ \ segreIndexEquiv r m, v j) := by
  classical
  obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp hz_ne
  let S₀ := segreIndexEquiv r m₀
  let u : Fin r → L := fun j ↦ z ((segreIndexEquiv r).symm (insert j S₀))
  let v : Fin r → L := fun j ↦ z ((segreIndexEquiv r).symm (S₀.erase j))
  refine ⟨m₀, u, v, hm₀, fun j hj0 ↦ ?_, fun m ↦ ?_⟩
  · have hu0 : u j = 0 := congrArg Prod.fst hj0
    have hv0 : v j = 0 := congrArg Prod.snd hj0
    by_cases hj : j ∈ S₀
    · exact hm₀ ((by simp [u, S₀, Finset.insert_eq_of_mem hj] : u j = z m₀) ▸ hu0)
    · exact hm₀ ((by simp [v, S₀, Finset.erase_eq_of_notMem hj] : v j = z m₀) ▸ hv0)
  · have hmem := hzI _ (segre_pureTensor_poly_mem L r m₀ m)
    simpa [sub_eq_zero] using hmem

/-- The `i`-th multilinear hyperplane section
`∑_m (∏_{j ∉ S_m} a i j) Z_m - c_i Z_{m_∅}` in `MvPolynomial (Fin (2 ^ r)) L`. -/
noncomputable def multilinearHyperplane {L : Type*} [CommRing L] {r : ℕ}
    (a : Fin r → Fin r → L) (c : Fin r → L) (i : Fin r) :
    MvPolynomial (Fin (2 ^ r)) L :=
  (∑ m : Fin (2 ^ r), C (∏ j ∈ Finset.univ \ segreIndexEquiv r m, a i j) * X m) -
    C (c i) * X (segreEmptyIdx r)

/-- Unfolding equation for `MvPolynomial.multilinearHyperplane`. -/
theorem multilinearHyperplane_def {L : Type*} [CommRing L] {r : ℕ}
    (a : Fin r → Fin r → L) (c : Fin r → L) (i : Fin r) :
    multilinearHyperplane a c i =
      (∑ m : Fin (2 ^ r), C (∏ j ∈ Finset.univ \ segreIndexEquiv r m, a i j) * X m) -
        C (c i) * X (segreEmptyIdx r) := by rfl

@[simp]
theorem eval_multilinearHyperplane {L : Type*} [CommRing L] {r : ℕ}
    (a : Fin r → Fin r → L) (c : Fin r → L) (i : Fin r) (z : Fin (2 ^ r) → L) :
    MvPolynomial.eval z (multilinearHyperplane a c i) =
      (∑ m : Fin (2 ^ r), (∏ j ∈ Finset.univ \ segreIndexEquiv r m, a i j) * z m) -
        c i * z (segreEmptyIdx r) := by
  simp [multilinearHyperplane_def]

/-- Every `multilinearHyperplane a c i` is homogeneous of degree `1`. -/
theorem isHomogeneous_multilinearHyperplane {L : Type*} [CommRing L] {r : ℕ}
    (a : Fin r → Fin r → L) (c : Fin r → L) (i : Fin r) :
    (multilinearHyperplane a c i).IsHomogeneous 1 := by
  rw [multilinearHyperplane_def]
  exact (IsHomogeneous.sum _ _ 1 fun m _ ↦ isHomogeneous_C_mul_X _ m).sub
    (isHomogeneous_C_mul_X (c i) (segreEmptyIdx r))

private lemma mul_eval_multilinearHyperplane_of_pureTensor {L : Type*} [CommRing L] {r : ℕ}
    (a : Fin r → Fin r → L) (c : Fin r → L) (i : Fin r)
    {z : Fin (2 ^ r) → L} {m₀ : Fin (2 ^ r)} {u v : Fin r → L}
    (hz : ∀ m : Fin (2 ^ r),
      z m₀ ^ (r - 1) * z m =
        (∏ j ∈ segreIndexEquiv r m, u j) *
          (∏ j ∈ Finset.univ \ segreIndexEquiv r m, v j)) :
    z m₀ ^ (r - 1) * MvPolynomial.eval z (multilinearHyperplane a c i) =
      (∏ j : Fin r, (u j + a i j * v j)) - c i * (∏ j : Fin r, v j) := by
  classical
  rw [eval_multilinearHyperplane, mul_sub, Finset.mul_sum]
  have hsum : (∑ m : Fin (2 ^ r),
      z m₀ ^ (r - 1) * ((∏ j ∈ Finset.univ \ segreIndexEquiv r m, a i j) * z m)) =
      ∏ j : Fin r, (u j + a i j * v j) := by
    have hrew : ∀ m : Fin (2 ^ r),
        z m₀ ^ (r - 1) * ((∏ j ∈ Finset.univ \ segreIndexEquiv r m, a i j) * z m) =
          (∏ j ∈ segreIndexEquiv r m, u j) *
            (∏ j ∈ Finset.univ \ segreIndexEquiv r m, (a i j * v j)) := fun m ↦ by
      rw [mul_left_comm, hz m, Finset.prod_mul_distrib]; ring
    simp_rw [hrew]
    have heq := Equiv.sum_comp (segreIndexEquiv r) fun S : Finset (Fin r) ↦
      (∏ j ∈ S, u j) * (∏ j ∈ Finset.univ \ S, (a i j * v j))
    have hpow : (Finset.univ : Finset (Fin r)).powerset = Finset.univ := by ext S; simp
    rw [heq, Finset.prod_add, hpow]
  have hempty : z m₀ ^ (r - 1) * (c i * z (segreEmptyIdx r)) = c i * (∏ j : Fin r, v j) := by
    rw [mul_left_comm, hz (segreEmptyIdx r), segreIndexEquiv_segreEmptyIdx]; simp
  rw [hsum, hempty]

/-- **Empty Boundary Intersection**: for `1 ≤ r` and columnwise-injective `a : Fin r → Fin r → L`,
the Segre cube `V(segreCubeIdeal L r)` has no projective zero common to all `r` hyperplanes
`multilinearHyperplane a c i` on the boundary hyperplane `Z_{m_∅} = 0`. -/
theorem not_exists_mem_idealZeroLocus_segreCubeIdeal_boundary {L : Type*} [Field L] {r : ℕ}
    (hr : 1 ≤ r) {a : Fin r → Fin r → L} (c : Fin r → L)
    (ha : ∀ j : Fin r, Function.Injective (fun i ↦ a i j)) :
    ¬ ∃ p : ℙ L (Fin (2 ^ r) → L),
      p ∈ Projectivization.idealZeroLocus (segreCubeIdeal L r) ∧
      (∀ i : Fin r, MvPolynomial.eval p.rep (multilinearHyperplane a c i) = 0) ∧
      p.rep (segreEmptyIdx r) = 0 := by
  classical
  rintro ⟨p, hpI, hpL, hp0⟩
  have hzI : ∀ g ∈ segreCubeIdeal L r, MvPolynomial.eval p.rep g = 0 :=
    (Projectivization.mem_idealZeroLocus_iff_eval_rep (isHomogeneous_segreCubeIdeal hr) p).mp hpI
  obtain ⟨m₀, u, v, -, huv, hz⟩ := exists_pureTensor_of_eval_segreCubeIdeal p.rep_ne_zero hzI
  have hv_prod : (∏ j : Fin r, v j) = 0 := by simpa [hp0] using (hz (segreEmptyIdx r)).symm
  obtain ⟨j₀, -, hj₀⟩ := Finset.prod_eq_zero_iff.mp hv_prod
  let J₁ : Finset (Fin r) := Finset.univ.filter (fun j : Fin r ↦ v j ≠ 0)
  have hJ₁_lt : J₁.card < r := by
    have hssub : J₁ ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ J₁, fun heq ↦ by
        have hmem : j₀ ∈ J₁ := heq ▸ Finset.mem_univ j₀
        exact (Finset.mem_filter.mp hmem).2 hj₀⟩
    simpa using Finset.card_lt_card hssub
  have hex_col : ∀ i : Fin r, ∃ j ∈ J₁, a i j = -u j / v j := fun i ↦ by
    have h0 := mul_eval_multilinearHyperplane_of_pureTensor a c i hz
    rw [hpL i, mul_zero, hv_prod, mul_zero, sub_zero] at h0
    obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp h0.symm
    have hvj : v j ≠ 0 := fun hvj0 ↦ by
      rw [hvj0, mul_zero, add_zero] at hj
      exact huv j (Prod.ext hj hvj0)
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hvj⟩, ?_⟩
    rw [eq_div_iff hvj]
    linear_combination hj
  let φ : Fin r → J₁ := fun i ↦ ⟨(hex_col i).choose, (hex_col i).choose_spec.1⟩
  obtain ⟨i₁, i₂, hne, hφ⟩ := Fintype.exists_ne_map_eq_of_card_lt φ (by simpa using hJ₁_lt)
  let j : Fin r := (φ i₁).val
  have hij1 : a i₁ j = -u j / v j := (hex_col i₁).choose_spec.2
  have hij2 : a i₂ j = -u j / v j := by
    have hj_eq : (hex_col i₂).choose = j := (congrArg Subtype.val hφ).symm
    simpa [hj_eq] using (hex_col i₂).choose_spec.2
  exact hne (ha j (hij1.trans hij2.symm))

end PureTensorAndBoundary

/-! ### 3. Projective Nullstellensatz, Zero-Dimensional Bound, and Multilinear Bézout Theorem -/

section MultilinearBezout

/-- **Projective Nullstellensatz Nonemptiness**: over an algebraically closed field `L`, every
relevant homogeneous prime ideal `P ⊆ L[X_0, ..., X_{M - 1}]` has a nonempty projective zero locus
`Projectivization.idealZeroLocus P`. -/
theorem nonempty_idealZeroLocus_of_isHomogeneous_isPrime {L : Type*} [Field L] [IsAlgClosed L]
    {M : ℕ} {P : Ideal (MvPolynomial (Fin M) L)}
    (hPHom : P.IsHomogeneous (homogeneousSubmodule (Fin M) L))
    (hPPrime : P.IsPrime) (hPRel : ∃ m : Fin M, X m ∉ P) :
    (Projectivization.idealZeroLocus P).Nonempty := by
  rcases hPRel with ⟨m₀, hm₀⟩
  have hvan : MvPolynomial.vanishingIdeal L (MvPolynomial.zeroLocus L P) = P :=
    MvPolynomial.IsPrime.vanishingIdeal_zeroLocus P
  rw [← hvan, MvPolynomial.mem_vanishingIdeal_iff] at hm₀
  push Not at hm₀
  rcases hm₀ with ⟨z, hzP, hzm₀⟩
  rw [aeval_X] at hzm₀
  have hz_ne : z ≠ 0 := fun h0 ↦ hzm₀ (by simp [h0])
  exact ⟨Projectivization.mk L z hz_ne,
    (Projectivization.mem_idealZeroLocus_mk_iff hPHom hz_ne).mpr fun F hF ↦ by simpa using hzP F hF⟩

private lemma exists_linear_separator_of_ne {K : Type*} [Field K] {M : ℕ}
    {p q : ℙ K (Fin M → K)} (hpq : p ≠ q) :
    ∃ Lf : MvPolynomial (Fin M) K,
      Lf.IsHomogeneous 1 ∧ MvPolynomial.eval q.rep Lf = 0 ∧ MvPolynomial.eval p.rep Lf ≠ 0 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp q.rep_ne_zero
  simp only [Pi.zero_apply] at hi₀
  by_contra hall
  push Not at hall
  have hv_eq : ∀ j : Fin M, p.rep j = (p.rep i₀ / q.rep i₀) * q.rep j := fun j ↦ by
    have h0 := hall (C (q.rep i₀) * X j - C (q.rep j) * X i₀)
      ((isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)) (by simp; ring)
    simp only [map_sub, map_mul, eval_C, eval_X, sub_eq_zero] at h0
    rw [div_mul_eq_mul_div, eq_div_iff hi₀]
    linear_combination h0
  have hscale : p.rep = (p.rep i₀ / q.rep i₀) • q.rep := funext hv_eq
  have hc_ne : p.rep i₀ / q.rep i₀ ≠ 0 := fun h0 ↦ p.rep_ne_zero (by simpa [h0] using hscale)
  exact hpq <| by
    rw [← p.mk_rep, ← q.mk_rep, Projectivization.mk_eq_mk_iff]
    exact ⟨Units.mk0 _ hc_ne, hscale.symm⟩

/-- **Zero-Dimensional Projective Degree Bound**: over any field `K`, if `P` is a homogeneous ideal
with `HasHilbertDimDeg P 0 deg`, then every finite subset `T ⊆ Projectivization.idealZeroLocus P`
has cardinality `T.card ≤ deg`. -/
theorem card_le_of_hasHilbertDimDeg_zero {K : Type*} [Field K] {M deg : ℕ}
    {P : Ideal (MvPolynomial (Fin M) K)}
    (hPHom : P.IsHomogeneous (homogeneousSubmodule (Fin M) K))
    (hPDim : HasHilbertDimDeg P 0 deg)
    (T : Finset (ℙ K (Fin M → K)))
    (hT : (T : Set (ℙ K (Fin M → K))) ⊆ Projectivization.idealZeroLocus P) :
    T.card ≤ deg := by
  classical
  have hcard_le : ∀ t : ℕ, T.card ≤ t → T.card ≤ hilbertFunction P t := fun t ht ↦ by
    have hsep : ∀ p : T, ∃ H : MvPolynomial (Fin M) K,
        H.IsHomogeneous t ∧ MvPolynomial.eval p.val.rep H ≠ 0 ∧
          ∀ q : T, q ≠ p → MvPolynomial.eval q.val.rep H = 0 := fun p ↦ by
      have hpair : ∀ q ∈ T.erase p.val, ∃ Lf : MvPolynomial (Fin M) K,
          Lf.IsHomogeneous 1 ∧ MvPolynomial.eval q.rep Lf = 0 ∧
            MvPolynomial.eval p.val.rep Lf ≠ 0 :=
        fun q hq ↦ exists_linear_separator_of_ne (Finset.ne_of_mem_erase hq).symm
      let Lfn : (q : ℙ K (Fin M → K)) → q ∈ T.erase p.val → MvPolynomial (Fin M) K :=
        fun q hq ↦ (hpair q hq).choose
      let G : MvPolynomial (Fin M) K := (T.erase p.val).attach.prod fun q ↦ Lfn q.val q.property
      have hG_hom : G.IsHomogeneous (T.erase p.val).card := by
        simpa [G] using IsHomogeneous.prod (T.erase p.val).attach
          (fun q ↦ Lfn q.val q.property) (fun _ ↦ 1) (fun q _ ↦
              (hpair q.val q.property).choose_spec.1)
      obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp p.val.rep_ne_zero
      simp only [Pi.zero_apply] at hk₀
      let H : MvPolynomial (Fin M) K := G * X k₀ ^ (t - (T.erase p.val).card)
      have hH_hom : H.IsHomogeneous t := by
        have hmul := hG_hom.mul (isHomogeneous_X_pow k₀ (t - (T.erase p.val).card))
        rwa [Nat.add_sub_of_le (Finset.card_erase_le.trans ht)] at hmul
      have hH_p : MvPolynomial.eval p.val.rep H ≠ 0 := by
        simp only [H, G, map_mul, map_pow, eval_X, map_prod]
        exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun q _ ↦
            (hpair q.val q.property).choose_spec.2.2)
          (pow_ne_zero _ hk₀)
      have hH_q : ∀ q : T, q ≠ p → MvPolynomial.eval q.val.rep H = 0 := fun q hqp ↦ by
        have hq_mem : q.val ∈ T.erase p.val :=
          Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hqp, q.property⟩
        simp only [H, G, map_mul, map_prod]
        exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_attach _ ⟨q.val, hq_mem⟩)
          (f := fun r : {x // x ∈ T.erase p.val} ↦ MvPolynomial.eval q.val.rep
              (Lfn r.val r.property))
          (hpair q.val hq_mem).choose_spec.2.1) _
      exact ⟨H, hH_hom, hH_p, hH_q⟩
    let b : T → GradedQuotient P t := fun p ↦
      mkGradedQuotient P t ⟨(hsep p).choose,
        (mem_homogeneousSubmodule t _).mpr (hsep p).choose_spec.1⟩
    have hli : LinearIndependent K b := by
      rw [Fintype.linearIndependent_iff]
      intro c hc p₀
      have hsum_mem : (∑ p : T, c p • (hsep p).choose) ∈ P := by
        let gsum : homogeneousSubmodule (Fin M) K t :=
          ⟨∑ p : T, c p • (hsep p).choose,
            Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ (c p)
              ((mem_homogeneousSubmodule t _).mpr (hsep p).choose_spec.1)⟩
        have hgsum : gsum = ∑ p : T, c p • ⟨(hsep p).choose,
            (mem_homogeneousSubmodule t _).mpr (hsep p).choose_spec.1⟩ := by ext; simp [gsum]
        have hq0 : mkGradedQuotient P t gsum = 0 := by
          rw [hgsum, map_sum]; simp_rw [map_smul]; exact hc
        exact (mkGradedQuotient_eq_zero_iff P t gsum).mp hq0
      have hp₀_zero : MvPolynomial.eval p₀.val.rep (∑ p : T, c p • (hsep p).choose) = 0 :=
        (Projectivization.mem_idealZeroLocus_iff_eval_rep hPHom p₀.val).mp
            (hT p₀.property) _ hsum_mem
      rw [map_sum, Finset.sum_eq_single p₀] at hp₀_zero
      · rw [smul_eq_C_mul, map_mul, eval_C] at hp₀_zero
        exact (mul_eq_zero.mp hp₀_zero).resolve_right (hsep p₀).choose_spec.2.1
      · intro p _ hpp₀
        rw [smul_eq_C_mul, map_mul, eval_C, (hsep p).choose_spec.2.2 p₀ hpp₀.symm, mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ p₀))
    simpa [hilbertFunction_def] using hli.fintype_card_le_finrank
  have hlim : Tendsto (fun t : ℕ ↦ (hilbertFunction P t : ℝ)) atTop (𝓝 (deg : ℝ)) := by
    simpa using hPDim.tendsto
  have hreal : (T.card : ℝ) ≤ (deg : ℝ) := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop T.card] with t ht
    exact_mod_cast hcard_le t ht
  exact_mod_cast hreal

private noncomputable def idealHilbertDimDeg {σ K : Type*} [Field K]
    (I : Ideal (MvPolynomial σ K)) : ℕ × ℕ := by
  classical
  exact if h : ∃ p : ℕ × ℕ, HasHilbertDimDeg I p.1 p.2 then h.choose else (0, 0)

private lemma hasHilbertDimDeg_idealHilbert_of_exists {σ K : Type*} [Field K]
    {I : Ideal (MvPolynomial σ K)} (hex : ∃ p : ℕ × ℕ, HasHilbertDimDeg I p.1 p.2) :
    HasHilbertDimDeg I (idealHilbertDimDeg I).1 (idealHilbertDimDeg I).2 := by
  have heq : idealHilbertDimDeg I = hex.choose := by simp [idealHilbertDimDeg, hex]
  rw [heq]
  exact hex.choose_spec

private lemma hasHilbertDimDeg_idealHilbert {M : ℕ} {K : Type*} [Field K]
    {P : Ideal (MvPolynomial (Fin M) K)}
    (hPHom : P.IsHomogeneous (homogeneousSubmodule (Fin M) K))
    (hPPrime : P.IsPrime) (hPRel : ∃ i : Fin M, X i ∉ P) :
    HasHilbertDimDeg P (idealHilbertDimDeg P).1 (idealHilbertDimDeg P).2 := by
  obtain ⟨m, deg, h⟩ := exists_hasHilbertDimDeg_of_relevant_prime hPHom hPPrime hPRel
  exact hasHilbertDimDeg_idealHilbert_of_exists ⟨(m, deg), h⟩

private lemma idealHilbertDeg_eq_of_hasHilbertDimDeg {σ K : Type*} [Field K]
    {I : Ideal (MvPolynomial σ K)} {m deg : ℕ} (h : HasHilbertDimDeg I m deg) :
    (idealHilbertDimDeg I).2 = deg :=
  (hasHilbertDimDeg_idealHilbert_of_exists ⟨(m, deg), h⟩).deg_eq h

private lemma homogeneous_prime_le_ker_eval_zero_aux {M : ℕ} {K : Type*} [Field K]
    {Q : Ideal (MvPolynomial (Fin M) K)}
    (hQHom : Q.IsHomogeneous (homogeneousSubmodule (Fin M) K)) (hQPrime : Q.IsPrime) :
    Q ≤ RingHom.ker (MvPolynomial.eval (0 : Fin M → K)) := by
  intro f hf
  rw [RingHom.mem_ker]
  have h0 : homogeneousComponent 0 f ∈ Q := homogeneousComponent_mem_of_mem hQHom hf 0
  have hconst : homogeneousComponent 0 f = C (MvPolynomial.eval 0 f) := by
    rw [homogeneousComponent_zero, eval_zero, constantCoeff_eq]
  rw [hconst] at h0
  by_contra hne
  exact hQPrime.ne_top (Ideal.eq_top_of_isUnit_mem Q h0 ((IsUnit.mk0 _ hne).map C))

private lemma not_eval_rep_eq_zero_of_hilbertDim_zero {M deg D : ℕ} {K : Type*} [Field K]
    {P : Ideal (MvPolynomial (Fin M) K)}
    (hPHom : P.IsHomogeneous (homogeneousSubmodule (Fin M) K))
    (hPPrime : P.IsPrime) (hPRel : ∃ i : Fin M, X i ∉ P)
    (hPDim : HasHilbertDimDeg P 0 deg)
    {F : MvPolynomial (Fin M) K} (hF : F.IsHomogeneous D) (hFP : F ∉ P)
    {p : ℙ K (Fin M → K)} (hp : p ∈ Projectivization.idealZeroLocus P) :
    MvPolynomial.eval p.rep F ≠ 0 := by
  intro hev0
  have hkrull := ringKrullDim_quotient_eq_hilbertDim_add_one hPHom hPPrime hPRel hPDim
  have : IsDomain (MvPolynomial (Fin M) K ⧸ P) := (Ideal.Quotient.isDomain_iff_prime P).mpr hPPrime
  have : Ring.KrullDimLE 1 (MvPolynomial (Fin M) K ⧸ P) :=
    Ring.krullDimLE_iff.mpr (by simp [hkrull])
  let 𝔭 : Ideal (MvPolynomial (Fin M) K) := RingHom.ker (MvPolynomial.eval p.rep)
  have h𝔭_prime : 𝔭.IsPrime := RingHom.ker_isPrime (MvPolynomial.eval p.rep)
  let 𝔮 : Ideal (MvPolynomial (Fin M) K) :=
    (𝔭.homogeneousCore (homogeneousSubmodule (Fin M) K)).toIdeal
  have h𝔮_hom : 𝔮.IsHomogeneous (homogeneousSubmodule (Fin M) K) :=
    (𝔭.homogeneousCore (homogeneousSubmodule (Fin M) K)).isHomogeneous
  have h𝔮_prime : 𝔮.IsPrime := h𝔭_prime.homogeneousCore
  have hP_le_𝔭 : P ≤ 𝔭 := fun g hg ↦
    (Projectivization.mem_idealZeroLocus_iff_eval_rep hPHom p).mp hp g hg
  have hP_le_𝔮 : P ≤ 𝔮 :=
    hPHom.toIdeal_homogeneousCore_eq_self.symm.trans_le (Ideal.homogeneousCore_mono _ hP_le_𝔭)
  have hF_mem_𝔮 : F ∈ 𝔮 :=
    Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨D, (mem_homogeneousSubmodule D F).mpr hF⟩ hev0
  let 𝔪 : Ideal (MvPolynomial (Fin M) K) := RingHom.ker (MvPolynomial.eval (0 : Fin M → K))
  have : 𝔪.IsPrime := RingHom.ker_isPrime _
  have h𝔮_le_𝔪 : 𝔮 ≤ 𝔪 := homogeneous_prime_le_ker_eval_zero_aux h𝔮_hom h𝔮_prime
  let π := Ideal.Quotient.mk P
  have h𝔮_map_prime : (𝔮.map π).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  have h𝔮_map_ne_bot : 𝔮.map π ≠ ⊥ := fun hbot ↦ hFP <| by
    have hmem : π F ∈ 𝔮.map π := Ideal.mem_map_of_mem π hF_mem_𝔮
    rwa [hbot, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hmem
  have h𝔮_max : (𝔮.map π).IsMaximal := h𝔮_map_prime.isMaximal_of_ne_bot h𝔮_map_ne_bot
  have h𝔪_map_ne_top : 𝔪.map π ≠ ⊤ :=
    (Ideal.map_isPrime_of_surjective (I := 𝔪) Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact hP_le_𝔮.trans h𝔮_le_𝔪)).ne_top
  obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp p.rep_ne_zero
  simp only [Pi.zero_apply] at hm₀
  have hlt : 𝔮.map π < 𝔪.map π := by
    refine lt_of_le_of_ne (Ideal.map_mono h𝔮_le_𝔪) fun heq ↦ ?_
    have hX_𝔪 : π (X m₀) ∈ 𝔪.map π := Ideal.mem_map_of_mem π (by simp [𝔪])
    rw [← heq] at hX_𝔪
    rcases (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp hX_𝔪 with
      ⟨g, hg𝔮, hgeq⟩
    have hX_𝔮 : X m₀ ∈ 𝔮 := by
      simpa using 𝔮.add_mem hg𝔮 (hP_le_𝔮 (Ideal.Quotient.eq.mp hgeq.symm))
    have hX_𝔭 : X m₀ ∈ 𝔭 := Ideal.toIdeal_homogeneousCore_le _ 𝔭 hX_𝔮
    exact hm₀ (by simpa [𝔭] using hX_𝔭)
  exact hlt.ne (h𝔮_max.eq_of_le h𝔪_map_ne_top hlt.le)

private lemma sum_biUnion_nat_le {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℕ) :
    (∑ b ∈ s.biUnion t, f b) ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    omega

private lemma exists_slice_deg_one_step {M : ℕ} {L : Type*} [Field L]
    (Pset : Finset (Ideal (MvPolynomial (Fin M) L)))
    (hPset : ∀ P ∈ Pset,
      P.IsHomogeneous (homogeneousSubmodule (Fin M) L) ∧
      P.IsPrime ∧ (∃ m : Fin M, X m ∉ P))
    {F : MvPolynomial (Fin M) L} (hF : F.IsHomogeneous 1) :
    ∃ Qset : Finset (Ideal (MvPolynomial (Fin M) L)),
      (∀ Q ∈ Qset,
        Q.IsHomogeneous (homogeneousSubmodule (Fin M) L) ∧
        Q.IsPrime ∧ (∃ m : Fin M, X m ∉ Q) ∧
        F ∈ Q ∧ ∃ P ∈ Pset, P ≤ Q) ∧
      (∑ Q ∈ Qset, (idealHilbertDimDeg Q).2) ≤ ∑ P ∈ Pset, (idealHilbertDimDeg P).2 ∧
      ∀ p : ℙ L (Fin M → L),
        (∃ P ∈ Pset, p ∈ Projectivization.idealZeroLocus P) →
        MvPolynomial.eval p.rep F = 0 →
        ∃ Q ∈ Qset, p ∈ Projectivization.idealZeroLocus Q := by
  classical
  have hstep : ∀ P : Ideal (MvPolynomial (Fin M) L), P ∈ Pset →
      ∃ S : Finset (Ideal (MvPolynomial (Fin M) L)),
        (∀ Q ∈ S,
          Q.IsHomogeneous (homogeneousSubmodule (Fin M) L) ∧
          Q.IsPrime ∧ (∃ m : Fin M, X m ∉ Q) ∧ F ∈ Q ∧ P ≤ Q) ∧
        (∑ Q ∈ S, (idealHilbertDimDeg Q).2) ≤ (idealHilbertDimDeg P).2 ∧
        ∀ p : ℙ L (Fin M → L),
          p ∈ Projectivization.idealZeroLocus P →
          MvPolynomial.eval p.rep F = 0 →
          ∃ Q ∈ S, p ∈ Projectivization.idealZeroLocus Q := fun P hP ↦ by
    obtain ⟨hPHom, hPPrime, hPRel⟩ := hPset P hP
    have hPDim := hasHilbertDimDeg_idealHilbert hPHom hPPrime hPRel
    by_cases hFP : F ∈ P
    · refine ⟨{P}, ?_, by simp, fun p hp _ ↦ ⟨P, Finset.mem_singleton_self P, hp⟩⟩
      intro Q hQ; rw [Finset.mem_singleton] at hQ; subst hQ
      exact ⟨hPHom, hPPrime, hPRel, hFP, le_rfl⟩
    · by_cases hn : 1 ≤ (idealHilbertDimDeg P).1
      · obtain ⟨S, degOf, -, -, hS_info, hS_sum, hS_cov⟩ :=
          exists_minimalPrimes_bezout_decomp hPHom hPPrime hPRel hPDim hn hF hFP
        refine ⟨S, fun Q hQ ↦ ?_, ?_, hS_cov⟩
        · obtain ⟨h1, h2, h3, h4, h5, -⟩ := hS_info Q hQ
          exact ⟨h1, h2, h3, h5, h4⟩
        · have heq : ∀ Q ∈ S, (idealHilbertDimDeg Q).2 = degOf Q := fun Q hQ ↦
            idealHilbertDeg_eq_of_hasHilbertDimDeg (hS_info Q hQ).2.2.2.2.2
          rw [Finset.sum_congr rfl heq]; simpa using hS_sum
      · have hdim0 : (idealHilbertDimDeg P).1 = 0 := by omega
        have hPDim0 : HasHilbertDimDeg P 0 (idealHilbertDimDeg P).2 := hdim0 ▸ hPDim
        exact ⟨∅, by simp, by simp, fun p hp hev0 ↦ False.elim
          (not_eval_rep_eq_zero_of_hilbertDim_zero hPHom hPPrime hPRel hPDim0 hF hFP hp hev0)⟩
  let nextSet : Ideal (MvPolynomial (Fin M) L) → Finset (Ideal (MvPolynomial (Fin M) L)) :=
    fun P ↦ if hP : P ∈ Pset then (hstep P hP).choose else ∅
  refine ⟨Pset.biUnion nextSet, ?_, ?_, ?_⟩
  · intro Q hQ
    rcases Finset.mem_biUnion.mp hQ with ⟨P, hP, hQP⟩
    simp only [nextSet, hP, ↓reduceDIte] at hQP
    obtain ⟨h1, h2, h3, h4, h5⟩ := (hstep P hP).choose_spec.1 Q hQP
    exact ⟨h1, h2, h3, h4, P, hP, h5⟩
  · refine (sum_biUnion_nat_le Pset nextSet _).trans (Finset.sum_le_sum fun P hP ↦ ?_)
    simp only [nextSet, hP, ↓reduceDIte]
    exact (hstep P hP).choose_spec.2.1
  · rintro p ⟨P, hP, hpP⟩ hev0
    obtain ⟨Q, hQS, hpQ⟩ := (hstep P hP).choose_spec.2.2 p hpP hev0
    exact ⟨Q, Finset.mem_biUnion.mpr ⟨P, hP, by simpa [nextSet, hP] using hQS⟩, hpQ⟩

private noncomputable def segreAffineLift {L : Type*} [CommSemiring L] {r : ℕ} (x : Fin r → L) :
    Fin (2 ^ r) → L :=
  fun m ↦ ∏ j ∈ segreIndexEquiv r m, x j

private lemma segreAffineLift_segreEmptyIdx {L : Type*} [CommSemiring L] {r : ℕ} (x : Fin r → L) :
    segreAffineLift x (segreEmptyIdx r) = 1 := by
  simp [segreAffineLift]

private lemma segreAffineLift_ne_zero {L : Type*} [CommSemiring L] [Nontrivial L] {r : ℕ}
    (x : Fin r → L) : segreAffineLift x ≠ 0 := fun h0 ↦
  one_ne_zero (segreAffineLift_segreEmptyIdx x ▸ congrFun h0 (segreEmptyIdx r))

private lemma eval_segreAffineLift_eq {L : Type*} [CommSemiring L] {r : ℕ}
    (x : Fin r → L) (g : MvPolynomial (Fin (2 ^ r)) L) :
    MvPolynomial.eval (segreAffineLift x) g =
      MvPolynomial.eval (fun p : Fin r × Bool ↦ if p.2 then x p.1 else 1)
        (segreCubeAlgHom L r g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p m hp => simp [hp, segreAffineLift]

private lemma eval_segreAffineLift_multilinearHyperplane {L : Type*} [CommRing L] {r : ℕ}
    (a : Fin r → Fin r → L) (c : Fin r → L) (i : Fin r) (x : Fin r → L) :
    MvPolynomial.eval (segreAffineLift x) (multilinearHyperplane a c i) =
      (∏ j : Fin r, (x j + a i j)) - c i := by
  classical
  rw [eval_multilinearHyperplane, segreAffineLift_segreEmptyIdx, mul_one]
  congr 1
  have hrew : ∀ m : Fin (2 ^ r),
      (∏ j ∈ Finset.univ \ segreIndexEquiv r m, a i j) * segreAffineLift x m =
        (∏ j ∈ segreIndexEquiv r m, x j) *
          (∏ j ∈ Finset.univ \ segreIndexEquiv r m, a i j) := fun _ ↦ mul_comm _ _
  simp_rw [hrew]
  have heq := Equiv.sum_comp (segreIndexEquiv r) fun S : Finset (Fin r) ↦
    (∏ j ∈ S, x j) * (∏ j ∈ Finset.univ \ S, a i j)
  have hpow : (Finset.univ : Finset (Fin r)).powerset = Finset.univ := by ext S; simp
  rw [heq, Finset.prod_add, hpow]

private lemma segreAffineLift_mk_injective {L : Type*} [Field L] (r : ℕ) :
    Function.Injective (fun x : Fin r → L ↦
      Projectivization.mk L (segreAffineLift x) (segreAffineLift_ne_zero x)) := by
  intro x y hxy
  obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff L _ _ _ _).mp hxy
  have h1 := congrFun hu (segreEmptyIdx r)
  simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, segreAffineLift_segreEmptyIdx,
    mul_one] at h1
  have hlift_eq : segreAffineLift x = segreAffineLift y :=
    funext fun m ↦ by simpa [Units.smul_def, smul_eq_mul, h1] using (congrFun hu m).symm
  funext j
  simpa [segreAffineLift] using congrFun hlift_eq ((segreIndexEquiv r).symm {j})

private lemma card_subset_multilinear_prod_eq_le_algClosed {L : Type*} [Field L] [IsAlgClosed L]
    {r : ℕ} (hr : 1 ≤ r) {a : Fin r → Fin r → L} (c : Fin r → L)
    (ha : ∀ j : Fin r, Function.Injective (fun i ↦ a i j))
    (A : Finset (Fin r → L))
    (hA : ∀ x ∈ A, ∀ i : Fin r, ∏ j : Fin r, (x j + a i j) = c i) :
    A.card ≤ r.factorial := by
  classical
  have hslice : ∀ (k : ℕ) (hk : k ≤ r),
      ∃ Pset : Finset (Ideal (MvPolynomial (Fin (2 ^ r)) L)),
        (∀ P ∈ Pset,
          P.IsHomogeneous (homogeneousSubmodule (Fin (2 ^ r)) L) ∧
          P.IsPrime ∧ (∃ m : Fin (2 ^ r), X m ∉ P) ∧
          segreCubeIdeal L r ≤ P ∧
          ∀ (i : ℕ) (hi : i < k), multilinearHyperplane a c ⟨i, hi.trans_le hk⟩ ∈ P) ∧
        (∑ P ∈ Pset, (idealHilbertDimDeg P).2) ≤ r.factorial ∧
        ∀ p : ℙ L (Fin (2 ^ r) → L),
          p ∈ Projectivization.idealZeroLocus (segreCubeIdeal L r) →
          (∀ (i : ℕ) (hi : i < k),
            MvPolynomial.eval p.rep (multilinearHyperplane a c ⟨i, hi.trans_le hk⟩) = 0) →
          ∃ P ∈ Pset, p ∈ Projectivization.idealZeroLocus P := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨{segreCubeIdeal L r}, ?_, ?_, fun p hp _ ↦ ⟨_, Finset.mem_singleton_self _, hp⟩⟩
      · intro P hP; rw [Finset.mem_singleton] at hP; subst hP
        exact ⟨isHomogeneous_segreCubeIdeal hr, isPrime_segreCubeIdeal L r,
          exists_X_notMem_segreCubeIdeal L r, le_rfl, fun _ hi ↦ False.elim (Nat.not_lt_zero _ hi)⟩
      · simp [idealHilbertDeg_eq_of_hasHilbertDimDeg (hasHilbertDimDeg_segreCubeIdeal (K := L) r)]
    | succ k ih =>
      obtain ⟨Pset, hPset, hsum, hcov⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨Qset, hQset, hQsum, hQcov⟩ := exists_slice_deg_one_step Pset
        (fun P hP ↦ ⟨(hPset P hP).1, (hPset P hP).2.1, (hPset P hP).2.2.1⟩)
        (isHomogeneous_multilinearHyperplane a c ⟨k, hk⟩)
      refine ⟨Qset, ?_, hQsum.trans hsum, fun p hpI hpL ↦
        hQcov p (hcov p hpI fun i hi ↦ hpL i (Nat.lt_succ_of_lt hi)) (hpL k (Nat.lt_succ_self k))⟩
      intro Q hQ
      obtain ⟨h1, h2, h3, hFk, P, hP, hPQ⟩ := hQset Q hQ
      refine ⟨h1, h2, h3, (hPset P hP).2.2.2.1.trans hPQ, fun i hi ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact hPQ ((hPset P hP).2.2.2.2 i hlt)
      · exact hFk
  obtain ⟨Pset, hPset, hsum, hcov⟩ := hslice r le_rfl
  have hdim0 : ∀ P ∈ Pset, HasHilbertDimDeg P 0 (idealHilbertDimDeg P).2 := fun P hP ↦ by
    obtain ⟨hPHom, hPPrime, hPRel, hSegP, hLP⟩ := hPset P hP
    have hPDim := hasHilbertDimDeg_idealHilbert hPHom hPPrime hPRel
    suffices h0 : (idealHilbertDimDeg P).1 = 0 by rwa [h0] at hPDim
    by_contra hne0
    have hn : 1 ≤ (idealHilbertDimDeg P).1 := by omega
    let X₀ : MvPolynomial (Fin (2 ^ r)) L := X (segreEmptyIdx r)
    by_cases hX₀ : X₀ ∈ P
    · obtain ⟨p, hp⟩ := nonempty_idealZeroLocus_of_isHomogeneous_isPrime hPHom hPPrime hPRel
      have hp_eval := (Projectivization.mem_idealZeroLocus_iff_eval_rep hPHom p).mp hp
      exact not_exists_mem_idealZeroLocus_segreCubeIdeal_boundary hr c ha
        ⟨p, Projectivization.idealZeroLocus_anti hSegP hp,
          fun i ↦ hp_eval _ (hLP i.val i.isLt), by simpa [X₀] using hp_eval X₀ hX₀⟩
    · obtain ⟨Qset, degQ, -, hQmin, hQinfo, -, -⟩ :=
        exists_minimalPrimes_bezout_decomp hPHom hPPrime hPRel hPDim hn
          (isHomogeneous_X L (segreEmptyIdx r)) hX₀
      let 𝔪 : Ideal (MvPolynomial (Fin (2 ^ r)) L) :=
        RingHom.ker (MvPolynomial.eval (0 : Fin (2 ^ r) → L))
      have h𝔪_prime : 𝔪.IsPrime := RingHom.ker_isPrime _
      have hsup_le_𝔪 : P ⊔ Ideal.span {X₀} ≤ 𝔪 :=
        sup_le (homogeneous_prime_le_ker_eval_zero_aux hPHom hPPrime)
          (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by simp [𝔪, X₀])))
      obtain ⟨Q, hQ_mp⟩ := Ideal.nonempty_minimalPrimes
        (fun htop ↦ h𝔪_prime.ne_top (top_le_iff.mp (htop ▸ hsup_le_𝔪)))
      obtain ⟨hQHom, hQPrime, hQRel, hPQ, hX₀Q, -⟩ := hQinfo Q (hQmin Q hQ_mp)
      obtain ⟨p, hp⟩ := nonempty_idealZeroLocus_of_isHomogeneous_isPrime hQHom hQPrime hQRel
      have hp_eval := (Projectivization.mem_idealZeroLocus_iff_eval_rep hQHom p).mp hp
      exact not_exists_mem_idealZeroLocus_segreCubeIdeal_boundary hr c ha
        ⟨p, Projectivization.idealZeroLocus_anti (hSegP.trans hPQ) hp,
          fun i ↦ hp_eval _ (hPQ (hLP i.val i.isLt)), by simpa [X₀] using hp_eval X₀ hX₀Q⟩
  let φ : (Fin r → L) → ℙ L (Fin (2 ^ r) → L) := fun x ↦
    Projectivization.mk L (segreAffineLift x) (segreAffineLift_ne_zero x)
  let B : Finset (ℙ L (Fin (2 ^ r) → L)) := A.image φ
  have hB_card : B.card = A.card :=
    Finset.card_image_of_injective A (segreAffineLift_mk_injective r)
  have hB_sub :
      B ⊆ Pset.biUnion (fun P ↦ B.filter fun p ↦ p ∈ Projectivization.idealZeroLocus P) := by
    intro p hpB
    rcases Finset.mem_image.mp hpB with ⟨x, hxA, rfl⟩
    have hpI : φ x ∈ Projectivization.idealZeroLocus (segreCubeIdeal L r) := by
      rw [Projectivization.mem_idealZeroLocus_mk_iff (isHomogeneous_segreCubeIdeal hr)]
      intro g hg
      rw [eval_segreAffineLift_eq, mem_segreCubeIdeal_iff.mp hg, map_zero]
    have hpL : ∀ i : Fin r, MvPolynomial.eval (φ x).rep (multilinearHyperplane a c i) = 0 := by
      intro i
      have hspan_hom : (Ideal.span ({multilinearHyperplane a c i} :
          Set (MvPolynomial (Fin (2 ^ r)) L))).IsHomogeneous
          (homogeneousSubmodule (Fin (2 ^ r)) L) := by
        refine Ideal.homogeneous_span _ _ ?_
        rintro g hg; rw [Set.mem_singleton_iff] at hg; subst hg
        exact ⟨1, (mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_multilinearHyperplane a c i)⟩
      have hmem : φ x ∈ Projectivization.idealZeroLocus
          (Ideal.span ({multilinearHyperplane a c i} : Set (MvPolynomial (Fin (2 ^ r)) L))) := by
        rw [Projectivization.mem_idealZeroLocus_mk_iff hspan_hom]
        intro g hg
        obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hg
        rw [map_mul, eval_segreAffineLift_multilinearHyperplane, hA x hxA i, sub_self, zero_mul]
      exact (Projectivization.mem_idealZeroLocus_iff_eval_rep hspan_hom (φ x)).mp hmem _
        (Ideal.subset_span (Set.mem_singleton _))
    obtain ⟨P, hP, hpP⟩ := hcov (φ x) hpI (fun i hi ↦ hpL ⟨i, hi⟩)
    exact Finset.mem_biUnion.mpr ⟨P, hP, Finset.mem_filter.mpr ⟨hpB, hpP⟩⟩
  calc A.card = B.card := hB_card.symm
    _ ≤ (Pset.biUnion fun P ↦ B.filter fun p ↦ p ∈ Projectivization.idealZeroLocus P).card :=
        Finset.card_le_card hB_sub
    _ ≤ ∑ P ∈ Pset, (B.filter fun p ↦ p ∈ Projectivization.idealZeroLocus P).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ P ∈ Pset, (idealHilbertDimDeg P).2 :=
        Finset.sum_le_sum fun P hP ↦ card_le_of_hasHilbertDimDeg_zero (hPset P hP).1 (hdim0 P hP) _
          (fun p hp ↦ (Finset.mem_filter.mp hp).2)
    _ ≤ r.factorial := hsum

private lemma card_subset_multilinear_prod_eq_le {K : Type*} [Field K] {r : ℕ}
    {a : Fin r → Fin r → K} (c : Fin r → K)
    (ha : ∀ j : Fin r, Function.Injective (fun i ↦ a i j))
    (A : Finset (Fin r → K))
    (hA : ∀ x ∈ A, ∀ i : Fin r, ∏ j : Fin r, (x j + a i j) = c i) :
    A.card ≤ r.factorial := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simpa using Finset.card_le_univ A
  · let L := AlgebraicClosure K
    let ι : K →+* L := algebraMap K L
    let a' : Fin r → Fin r → L := fun i j ↦ ι (a i j)
    let c' : Fin r → L := fun i ↦ ι (c i)
    have ha' : ∀ j : Fin r, Function.Injective (fun i ↦ a' i j) :=
      fun j _ _ h ↦ ha j (ι.injective h)
    let emb : (Fin r → K) → (Fin r → L) := fun x j ↦ ι (x j)
    have hemb_inj : Function.Injective emb :=
      fun _ _ h ↦ funext fun j ↦ ι.injective (congrFun h j)
    rw [← Finset.card_image_of_injective A hemb_inj]
    refine card_subset_multilinear_prod_eq_le_algClosed hr c' ha' (A.image emb) fun y hy i ↦ ?_
    rcases Finset.mem_image.mp hy with ⟨x, hxA, rfl⟩
    simpa [emb, a', c', map_prod, map_add] using congrArg ι (hA x hxA i)

/-- **Multilinear Segre Bézout Finiteness**: over any field `K` and for any `r : ℕ`, if every
column `i ↦ a i j` is injective, then `{x : Fin r → K | ∀ i, ∏ j, (x j + a i j) = c i}` is
finite. -/
theorem finite_multilinear_prod_eq {K : Type*} [Field K] {r : ℕ}
    {a : Fin r → Fin r → K} (c : Fin r → K)
    (ha : ∀ j : Fin r, Function.Injective (fun i ↦ a i j)) :
    {x : Fin r → K | ∀ i : Fin r, ∏ j : Fin r, (x j + a i j) = c i}.Finite := by
  by_contra hinf
  obtain ⟨A, hAS, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (r.factorial + 1)
  have hle := card_subset_multilinear_prod_eq_le c ha A fun x hx ↦ hAS hx
  omega

/-- **Multilinear Segre Bézout Bound**: over any field `K` and for any `r : ℕ`, if every column
`i ↦ a i j` is injective, then `{x : Fin r → K | ∀ i, ∏ j, (x j + a i j) = c i}` has cardinality at
most `r.factorial`. -/
theorem ncard_multilinear_prod_eq_le_factorial {K : Type*} [Field K] {r : ℕ}
    {a : Fin r → Fin r → K} (c : Fin r → K)
    (ha : ∀ j : Fin r, Function.Injective (fun i ↦ a i j)) :
    Set.ncard {x : Fin r → K | ∀ i : Fin r, ∏ j : Fin r, (x j + a i j) = c i} ≤ r.factorial := by
  have hfin := finite_multilinear_prod_eq c ha
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact card_subset_multilinear_prod_eq_le c ha hfin.toFinset fun x hx ↦ hfin.mem_toFinset.mp hx

/-- `Finset.filter` version of `MvPolynomial.ncard_multilinear_prod_eq_le_factorial` over a finite
field `K`. -/
theorem card_filter_multilinear_prod_eq_le_factorial {K : Type*} [Field K] [Fintype K] {r : ℕ}
    {a : Fin r → Fin r → K} (c : Fin r → K)
    (ha : ∀ j : Fin r, Function.Injective (fun i ↦ a i j))
    [DecidablePred fun x : Fin r → K ↦ ∀ i : Fin r, ∏ j : Fin r, (x j + a i j) = c i] :
    (Finset.univ.filter fun x : Fin r → K ↦
      ∀ i : Fin r, ∏ j : Fin r, (x j + a i j) = c i).card ≤ r.factorial :=
  card_subset_multilinear_prod_eq_le c ha _ fun _ hx ↦ (Finset.mem_filter.mp hx).2

/-- **Hypothesis sharpness of columnwise injectivity**: over `ℚ` at `r = 2`, dropping injectivity
in the second column (`a = Matrix.of ![![0, 0], ![1, 0]]`, `c = 0`) produces an infinite solution
set containing the affine line `{![t, 0] | t : ℚ}`. -/
theorem not_finite_multilinear_prod_eq_rat_fin_two :
    ¬ {x : Fin 2 → ℚ |
        ∀ i : Fin 2, ∏ j : Fin 2, (x j + Matrix.of ![![(0 : ℚ), 0], ![1, 0]] i j) = 0}.Finite := by
  refine Set.Infinite.not_finite ?_
  refine Set.infinite_of_injective_forall_mem (f := fun t : ℚ ↦ ![t, 0])
    (fun s t h ↦ by simpa using congrFun h 0) fun t i ↦ ?_
  fin_cases i <;> simp [Fin.prod_univ_two]

end MultilinearBezout

end MvPolynomial

/-! ### 4. Kollár–Rónyai–Szabó Finite-Field Norm-System Bounds and Sharpness -/

namespace FiniteField

section NormSystem

private lemma frobenius_pow_apply {F : Type*} [CommSemiring F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (e : ℕ) (x : F) :
    ((frobenius F p) ^ e) x = x ^ (p ^ e) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ', RingHom.coe_mul, Function.comp_apply, ih, frobenius_def, ← pow_mul, pow_succ]

/-- **Kollár–Rónyai–Szabó Geometric-Sum Power System Bound (`Set.ncard` form)**: over a finite
field `F` of cardinality `Nat.card F = q ^ r` (`1 ≤ r`), for any `c : Fin r → F` and any injective
tuple `d : Fin r → F`, at most `r.factorial` elements `x : F` satisfy
`(x + d i) ^ (∑ k ∈ Finset.range r, q ^ k) = c i` for all `i : Fin r`. -/
theorem ncard_pow_geomSum_add_eq_le_factorial {F : Type*} [Field F] [Finite F]
    {q r : ℕ} (hr : 1 ≤ r) (hF : Nat.card F = q ^ r) (c d : Fin r → F)
    (hd : Function.Injective d) :
    Set.ncard {x : F | ∀ i : Fin r, (x + d i) ^ (∑ k ∈ Finset.range r, q ^ k) = c i} ≤
      r.factorial := by
  let _ : Fintype F := Fintype.ofFinite F
  let p := ringChar F
  have hp : p.Prime := CharP.char_is_prime F p
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨N, _, hcardF⟩ := FiniteField.card F p
  have hqr : q ^ r = p ^ (N : ℕ) := by rw [← hF, Nat.card_eq_fintype_card, hcardF]
  obtain ⟨m, -, rfl⟩ := (Nat.dvd_prime_pow hp).mp (hqr ▸ dvd_pow_self q (by omega))
  let φ : ℕ → (F →+* F) := fun j ↦ (frobenius F p) ^ (m * j)
  have hφ_apply : ∀ (j : ℕ) (z : F), φ j z = z ^ ((p ^ m) ^ j) := fun j z ↦ by
    rw [frobenius_pow_apply, pow_mul]
  let a : Fin r → Fin r → F := fun i j ↦ φ j.val (d i)
  have ha : ∀ j : Fin r, Function.Injective (fun i ↦ a i j) :=
    fun j _ _ h ↦ hd ((φ j.val).injective h)
  let emb : F → (Fin r → F) := fun x j ↦ φ j.val x
  have hemb_inj : Function.Injective emb :=
    fun _ _ h ↦ by simpa [emb, φ] using congrFun h ⟨0, hr⟩
  let S_F : Set F :=
    {x : F | ∀ i : Fin r, (x + d i) ^ (∑ k ∈ Finset.range r, (p ^ m) ^ k) = c i}
  let S_prod : Set (Fin r → F) :=
    {y : Fin r → F | ∀ i : Fin r, ∏ j : Fin r, (y j + a i j) = c i}
  have himg : emb '' S_F ⊆ S_prod := by
    rintro _ ⟨x, hx, rfl⟩ i
    have hterm : ∀ j : Fin r, emb x j + a i j = (x + d i) ^ ((p ^ m) ^ (j : ℕ)) := fun j ↦ by
      rw [← map_add (φ j.val), hφ_apply]
    simp_rw [hterm]
    rw [Fin.prod_univ_eq_prod_range (fun k ↦ (x + d i) ^ ((p ^ m) ^ k)) r,
      Finset.prod_pow_eq_pow_sum, hx i]
  calc S_F.ncard = (emb '' S_F).ncard := (Set.ncard_image_of_injective S_F hemb_inj).symm
    _ ≤ S_prod.ncard := Set.ncard_le_ncard himg (MvPolynomial.finite_multilinear_prod_eq c ha)
    _ ≤ r.factorial := MvPolynomial.ncard_multilinear_prod_eq_le_factorial c ha

/-- **Kollár–Rónyai–Szabó Geometric-Sum Power System Bound (`Finset.filter` form)**: over a finite
field `F` of cardinality `Fintype.card F = q ^ r` (`1 ≤ r`), for any `c : Fin r → F` and any
injective tuple `d : Fin r → F`, at most `r.factorial` elements `x : F` satisfy
`(x + d i) ^ (∑ k ∈ Finset.range r, q ^ k) = c i` for all `i : Fin r`. -/
theorem card_filter_pow_geomSum_add_eq_le_factorial {F : Type*} [Field F] [Fintype F]
    {q r : ℕ} (hr : 1 ≤ r) (hF : Fintype.card F = q ^ r) (c d : Fin r → F)
    (hd : Function.Injective d)
    [DecidablePred fun x : F ↦ ∀ i : Fin r, (x + d i) ^ (∑ k ∈ Finset.range r, q ^ k) = c i] :
    (Finset.univ.filter fun x : F ↦
      ∀ i : Fin r, (x + d i) ^ (∑ k ∈ Finset.range r, q ^ k) = c i).card ≤ r.factorial := by
  have hcard : (Finset.univ.filter fun x : F ↦
      ∀ i : Fin r, (x + d i) ^ (∑ k ∈ Finset.range r, q ^ k) = c i).card =
      Set.ncard {x : F | ∀ i : Fin r, (x + d i) ^ (∑ k ∈ Finset.range r, q ^ k) = c i} := by
    rw [← Set.ncard_coe_finset]; congr 1; ext x; simp
  rw [hcard]
  exact ncard_pow_geomSum_add_eq_le_factorial hr (Nat.card_eq_fintype_card.trans hF) c d hd

/-- **Kollár–Rónyai–Szabó Relative Norm-System Bound (`Set.ncard` form)**: for any extension `L / K`
of fields with `L` finite, any `c : Fin (Module.finrank K L) → L`, and any injective tuple
`d : Fin (Module.finrank K L) → L`, at most `(Module.finrank K L).factorial` elements `x : L`
satisfy `algebraMap K L (Algebra.norm K (x + d i)) = c i` for all `i`. -/
theorem ncard_norm_add_eq_le_factorial {K L : Type*} [Field K] [Field L] [Finite L] [Algebra K L]
    (c d : Fin (Module.finrank K L) → L) (hd : Function.Injective d) :
    Set.ncard {x : L | ∀ i : Fin (Module.finrank K L),
        algebraMap K L (Algebra.norm K (x + d i)) = c i} ≤
      (Module.finrank K L).factorial := by
  have : Finite K := Finite.of_injective _ (FaithfulSMul.algebraMap_injective K L)
  have hset : {x : L | ∀ i : Fin (Module.finrank K L),
        algebraMap K L (Algebra.norm K (x + d i)) = c i} =
      {x : L | ∀ i : Fin (Module.finrank K L),
        (x + d i) ^ (∑ k ∈ Finset.range (Module.finrank K L), Nat.card K ^ k) = c i} := by
    ext x; simp_rw [FiniteField.algebraMap_norm_eq_pow_sum]
  rw [hset]
  exact ncard_pow_geomSum_add_eq_le_factorial Module.finrank_pos Module.natCard_eq_pow_finrank
    c d hd

/-- **Kollár–Rónyai–Szabó Relative Norm-System Bound (`Finset.filter` form)**: for any extension
`L / K` of fields with `L` finite (`[Fintype L]`), any `c : Fin (Module.finrank K L) → L`, and any
injective tuple `d : Fin (Module.finrank K L) → L`, at most `(Module.finrank K L).factorial`
elements `x : L` satisfy `algebraMap K L (Algebra.norm K (x + d i)) = c i` for all `i`. -/
theorem card_filter_norm_add_eq_le_factorial {K L : Type*} [Field K] [Field L] [Fintype L]
    [Algebra K L] (c d : Fin (Module.finrank K L) → L) (hd : Function.Injective d)
    [DecidablePred fun x : L ↦
      ∀ i : Fin (Module.finrank K L), algebraMap K L (Algebra.norm K (x + d i)) = c i] :
    (Finset.univ.filter fun x : L ↦
      ∀ i : Fin (Module.finrank K L),
        algebraMap K L (Algebra.norm K (x + d i)) = c i).card ≤
      (Module.finrank K L).factorial := by
  have hcard : (Finset.univ.filter fun x : L ↦
      ∀ i : Fin (Module.finrank K L),
        algebraMap K L (Algebra.norm K (x + d i)) = c i).card =
      Set.ncard {x : L | ∀ i : Fin (Module.finrank K L),
        algebraMap K L (Algebra.norm K (x + d i)) = c i} := by
    rw [← Set.ncard_coe_finset]; congr 1; ext x; simp
  rw [hcard]
  exact ncard_norm_add_eq_le_factorial c d hd

/-! ### 5. Concrete Sharpness and Hypothesis-Necessity Benchmarks -/

/-- **Exact sharpness at `r = 2` on `GaloisField 2 2`**: with distinct shifts `d = ![0, 1]` and
targets `c = ![1, 1]`, the geometric-sum power system `(x + d i) ^ (1 + 2) = 1` over
`GaloisField 2 2` has exact cardinality `2 = (2).factorial`. -/
theorem ncard_pow_geomSum_add_eq_galoisField_two_two :
    Set.ncard {x : GaloisField 2 2 |
      ∀ i : Fin 2,
        (x + (![(0 : GaloisField 2 2), 1] : Fin 2 → GaloisField 2 2) i) ^
          (∑ k ∈ Finset.range 2, 2 ^ k) = 1} = Nat.factorial 2 := by
  classical
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hnat4 : Nat.card (GaloisField 2 2) = 4 := by
    simpa using GaloisField.card 2 2 (by norm_num)
  have hcard4 : Fintype.card (GaloisField 2 2) = 4 :=
    Nat.card_eq_fintype_card.symm.trans hnat4
  have htwo0 : (2 : GaloisField 2 2) = 0 := TauCeti.two_eq_zero_of_natCard_eq_four hnat4
  have hsum3 : (∑ k ∈ Finset.range 2, 2 ^ k) = 3 := by decide
  have hpow3 : ∀ z : GaloisField 2 2, z ^ 3 = 1 ↔ z ≠ 0 := fun z ↦
    ⟨fun h hz ↦ by simp [hz] at h, fun hz ↦ by
      simpa [hcard4] using FiniteField.pow_card_sub_one_eq_one z hz⟩
  have hset : {x : GaloisField 2 2 |
      ∀ i : Fin 2,
        (x + (![(0 : GaloisField 2 2), 1] : Fin 2 → GaloisField 2 2) i) ^
          (∑ k ∈ Finset.range 2, 2 ^ k) = 1} =
      ↑(Finset.univ \ ({0, 1} : Finset (GaloisField 2 2))) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.coe_sdiff, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ,
      true_and, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
      not_or, hsum3, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, add_zero, hpow3]
    exact ⟨fun ⟨hx0, hx1⟩ ↦ ⟨hx0, fun h1 ↦ hx1 (by subst h1; linear_combination htwo0)⟩,
      fun ⟨hx0, hx1⟩ ↦ ⟨hx0, fun h ↦ hx1 (by linear_combination h - htwo0)⟩⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
    hcard4, Finset.card_pair zero_ne_one]
  rfl

/-- **Exact sharpness of `FiniteField.ncard_norm_add_eq_le_factorial` on `GaloisField 2 2` over
`ZMod 2`**: with distinct shifts `d = ![0, 1]` and target `c = 1`, the relative norm system
`Algebra.norm (ZMod 2) (x + d i) = 1` achieves exact cardinality
`(Module.finrank (ZMod 2) (GaloisField 2 2)).factorial = 2`. -/
theorem ncard_norm_add_eq_galoisField_two_two :
    let d : Fin (Module.finrank (ZMod 2) (GaloisField 2 2)) → GaloisField 2 2 :=
      ![0, 1] ∘ Fin.cast (GaloisField.finrank 2 (by norm_num))
    Function.Injective d ∧
      Set.ncard {x : GaloisField 2 2 |
        ∀ i : Fin (Module.finrank (ZMod 2) (GaloisField 2 2)),
          algebraMap (ZMod 2) (GaloisField 2 2) (Algebra.norm (ZMod 2) (x + d i)) = 1} =
        (Module.finrank (ZMod 2) (GaloisField 2 2)).factorial := by
  dsimp only
  have hfr : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 := GaloisField.finrank 2 (by norm_num)
  set e : Fin (Module.finrank (ZMod 2) (GaloisField 2 2)) ≃ Fin 2 := finCongr hfr
  refine ⟨?_, ?_⟩
  · have hvec_inj : Function.Injective (![(0 : GaloisField 2 2), 1] : Fin 2 → _) := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · exact False.elim (zero_ne_one hab)
      · exact False.elim (zero_ne_one hab.symm)
      · rfl
    exact hvec_inj.comp e.injective
  · have hcardZ2 : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
    have hset : {x : GaloisField 2 2 |
        ∀ i : Fin (Module.finrank (ZMod 2) (GaloisField 2 2)),
          algebraMap (ZMod 2) (GaloisField 2 2)
            (Algebra.norm (ZMod 2) (x + (![0, 1] ∘ e) i)) = 1} =
        {x : GaloisField 2 2 |
          ∀ j : Fin 2,
            (x + (![(0 : GaloisField 2 2), 1] : Fin 2 → GaloisField 2 2) j) ^
              (∑ k ∈ Finset.range 2, 2 ^ k) = 1} := by
      ext x
      simp only [Set.mem_ofPred_eq, FiniteField.algebraMap_norm_eq_pow_sum, hcardZ2, hfr]
      exact ⟨fun h j ↦ by simpa using h (e.symm j), fun h i ↦ by simpa using h (e i)⟩
    change Set.ncard {x : GaloisField 2 2 |
        ∀ i : Fin (Module.finrank (ZMod 2) (GaloisField 2 2)),
          algebraMap (ZMod 2) (GaloisField 2 2)
            (Algebra.norm (ZMod 2) (x + (![0, 1] ∘ e) i)) = 1} = _
    rw [hset, hfr, ncard_pow_geomSum_add_eq_galoisField_two_two]

/-- **Sharpness of `Function.Injective d` over finite fields (`GaloisField 2 3`)**: dropping
injectivity of `d` at `q = 2, r = 3` (`d = 0`, `c = 1`) yields `7` solutions (`GaloisField 2 3 \
{0}`), strictly exceeding `(3).factorial = 6`. -/
theorem ncard_pow_geomSum_add_gt_factorial_galoisField_two_three :
    Nat.factorial 3 <
      Set.ncard {x : GaloisField 2 3 |
        ∀ i : Fin 3,
          (x + (0 : Fin 3 → GaloisField 2 3) i) ^ (∑ k ∈ Finset.range 3, 2 ^ k) =
            (1 : GaloisField 2 3)} := by
  classical
  let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  have hcard8 : Fintype.card (GaloisField 2 3) = 8 :=
    Nat.card_eq_fintype_card.symm.trans (by simpa using GaloisField.card 2 3 (by norm_num))
  have hsum7 : (∑ k ∈ Finset.range 3, 2 ^ k) = 7 := by decide
  have hset : {x : GaloisField 2 3 |
      ∀ i : Fin 3,
        (x + (0 : Fin 3 → GaloisField 2 3) i) ^ (∑ k ∈ Finset.range 3, 2 ^ k) =
          (1 : GaloisField 2 3)} =
      ↑(Finset.univ.erase (0 : GaloisField 2 3)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, add_zero, hsum7, Finset.coe_erase,
      Finset.coe_univ, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
    refine ⟨fun h hx0 ↦ by have h0 := h 0; simp [hx0] at h0, fun hx0 _ ↦ ?_⟩
    simpa [hcard8] using FiniteField.pow_card_sub_one_eq_one x hx0
  rw [hset, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ 0),
    Finset.card_univ, hcard8]
  decide

end NormSystem

end FiniteField

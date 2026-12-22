module

public import TauCeti.RingTheory.PolynomialLaw.Coeff

import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Homogeneous Components and Direct-Sum Decomposition of Polynomial Laws

For a polynomial law `f : M →ₚₗ[R] N` between modules over a commutative semiring `R` and a
natural number `d : ℕ`, Roby's degree-`d` homogeneous component `f.homogeneousComponent d` sends
`x : S ⊗[R] M` to the coefficient of `X ^ d` in `f_{S[X]}(X • ι_S(x))`, where
`ι_S : S →ₐ[R] S[X]` is the scalar inclusion.

We establish the coefficient formula for `f.homogeneousComponent d`, prove that the projections
`f ↦ f.homogeneousComponent d` are `R`-linear pairwise orthogonal idempotents onto
`PolynomialLaw.homogeneousSubmodule R M N d` (whose degree-`0` piece is constant with value
`1 ⊗ₜ f.ground 0`), and prove that every polynomial law is locally a finite sum of its homogeneous
components at each tensor element `x : S ⊗[R] M`. We then introduce bounded-degree polynomial laws
(`PolynomialLaw.HasDegreeLe`), prove submultiplicativity of degree bounds under composition, deduce
Roby's internal direct-sum isomorphism
`(⨁ d : ℕ, homogeneousSubmodule R M N d) ≃ₗ[R] (M →ₚₗ[R] N)` when `M` is finitely generated, and
construct the canonical unbounded-degree polynomial law on `ℕ →₀ R` witnessing sharpness when `M`
is not finitely generated.

## Main declarations

* `PolynomialLaw.homogeneousComponent`: the degree-`d` homogeneous component of `f : M →ₚₗ[R] N`.
* `PolynomialLaw.homogeneousComponentLinearMap`, `PolynomialLaw.homogeneousProj`: bundled `R`-linear
  endomorphism and projection onto `PolynomialLaw.homogeneousSubmodule R M N d`.
* `PolynomialLaw.coeff_homogeneousComponent`: `coeff R N m (f.homogeneousComponent d) k` equals
  `coeff R N m f k` when `∑ j, k j = d` and `0` otherwise.
* `PolynomialLaw.isHomogeneousOfDegree_homogeneousComponent`,
  `PolynomialLaw.isHomogeneousOfDegree_iff_homogeneousComponent_eq`,
  `PolynomialLaw.homogeneousComponent_homogeneousComponent`: homogeneity, fixed-point
  characterization, and orthogonal idempotence of homogeneous component projections.
* `PolynomialLaw.iSupIndep_homogeneousSubmodule`: supremum independence of the homogeneous
  submodules across all degrees.
* `PolynomialLaw.finite_support_homogeneousComponent_toFun`,
  `PolynomialLaw.finsum_homogeneousComponent_toFun`, `PolynomialLaw.ext_homogeneousComponent`:
  pointwise local finiteness, pointwise `∑ᶠ` reconstruction, and componentwise extensionality.
* `PolynomialLaw.HasDegreeLe`, `PolynomialLaw.degreeLeSubmodule`, `PolynomialLaw.HasDegreeLe.comp`:
  polynomial laws of degree at most `n`, their `R`-submodule, and degree-bound multiplication
  under composition.
* `PolynomialLaw.finite_support_homogeneousComponent`, `PolynomialLaw.exists_hasDegreeLe`,
  `PolynomialLaw.isInternal_homogeneousSubmodule`, `PolynomialLaw.homogeneousDirectSumEquiv`:
  global degree boundedness and Roby's internal/external direct-sum decomposition when
  `[Module.Finite R M]`.
* `PolynomialLaw.infiniteDegreeLaw`,
  `PolynomialLaw.infinite_support_homogeneousComponent_infiniteDegreeLaw`,
  `PolynomialLaw.not_exists_hasDegreeLe_infiniteDegreeLaw`: sharpness witness on `ℕ →₀ R` over any
  `[Nontrivial R]`.

## References

* Francesca Balestrieri, *Degrees of closed points on hypersurfaces*, arXiv:2304.04562 (2023)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

universe u

open TensorProduct DirectSum
open scoped Polynomial

namespace PolynomialLaw

section HomogeneousComponent

variable {R : Type u} [CommSemiring R] {M N P : Type*} [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

private theorem mapAlgHom_rTensor_X_smul {A B : Type*} [CommSemiring A] [Algebra R A]
    [CommSemiring B] [Algebra R B] (φ : A →ₐ[R] B) (x : A ⊗[R] M) :
    (Polynomial.mapAlgHom φ).toLinearMap.rTensor M
        ((Polynomial.X : Polynomial A) •
          (IsScalarTower.toAlgHom R A (Polynomial A)).toLinearMap.rTensor M x) =
      (Polynomial.X : Polynomial B) •
        (IsScalarTower.toAlgHom R B (Polynomial B)).toLinearMap.rTensor M
          (φ.toLinearMap.rTensor M x) := by
  have hcomp : (Polynomial.mapAlgHom φ).comp (IsScalarTower.toAlgHom R A (Polynomial A)) =
      (IsScalarTower.toAlgHom R B (Polynomial B)).comp φ := by
    ext a : 1
    simp only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, Polynomial.coe_mapAlgHom,
      ← Polynomial.C_eq_algebraMap, Polynomial.map_C, RingHom.coe_coe]
  rw [AlgHom.rTensor_toLinearMap_apply_smul, Polynomial.coe_mapAlgHom, Polynomial.map_X,
    ← LinearMap.rTensor_comp_apply, ← AlgHom.comp_toLinearMap, hcomp,
    AlgHom.comp_toLinearMap, LinearMap.rTensor_comp_apply]

/-- The degree-`d` homogeneous component of a polynomial law `f : M →ₚₗ[R] N`, sending
`x : S ⊗[R] M` to the coefficient of `X ^ d` in `f.toFun S[X] (X • ι_S(x))`. -/
def homogeneousComponent (d : ℕ) (f : M →ₚₗ[R] N) : M →ₚₗ[R] N where
  toFun' S _ _ x :=
    ((Polynomial.lcoeff S d).restrictScalars R).rTensor N
      (f.toFun' (Polynomial S)
        ((Polynomial.X : Polynomial S) •
          (IsScalarTower.toAlgHom R S (Polynomial S)).toLinearMap.rTensor M x))
  isCompat' φ := by
    ext x
    simp only [Function.comp_apply, ← LinearMap.rTensor_comp_apply,
      ← Polynomial.lcoeff_comp_mapAlgHom_eq φ d]
    rw [LinearMap.rTensor_comp_apply, f.isCompat_apply' (Polynomial.mapAlgHom φ),
      mapAlgHom_rTensor_X_smul, LinearMap.rTensor_comp_apply]

/-- Definitional formula for `PolynomialLaw.homogeneousComponent` on `S : Type u`. -/
theorem homogeneousComponent_def (d : ℕ) (f : M →ₚₗ[R] N) (S : Type u) [CommSemiring S]
    [Algebra R S] :
    (f.homogeneousComponent d).toFun' S =
      fun x ↦ ((Polynomial.lcoeff S d).restrictScalars R).rTensor N
        (f.toFun' (Polynomial S)
          ((Polynomial.X : Polynomial S) •
            (IsScalarTower.toAlgHom R S (Polynomial S)).toLinearMap.rTensor M x)) :=
  (rfl)

/-- Evaluation of `PolynomialLaw.homogeneousComponent` at a commutative `R`-algebra `S : Type u`:
`(f.homogeneousComponent d).toFun' S x` extracts the `X ^ d`-coefficient of
`f.toFun' S[X] (X • ι_S(x))`. -/
theorem homogeneousComponent_toFun' (d : ℕ) (f : M →ₚₗ[R] N) (S : Type u) [CommSemiring S]
    [Algebra R S] (x : S ⊗[R] M) :
    (f.homogeneousComponent d).toFun' S x =
      ((Polynomial.lcoeff S d).restrictScalars R).rTensor N
        (f.toFun' (Polynomial S)
          ((Polynomial.X : Polynomial S) •
            (IsScalarTower.toAlgHom R S (Polynomial S)).toLinearMap.rTensor M x)) :=
  (rfl)

/-- Universe-polymorphic evaluation of `PolynomialLaw.homogeneousComponent`: at any commutative
`R`-algebra `S`, `(f.homogeneousComponent d).toFun S x` extracts the `X ^ d`-coefficient of
`f.toFun S[X] (X • ι_S(x))`. -/
@[simp, grind =]
theorem homogeneousComponent_toFun (d : ℕ) (f : M →ₚₗ[R] N) (S : Type*) [CommSemiring S]
    [Algebra R S] (x : S ⊗[R] M) :
    (f.homogeneousComponent d).toFun S x =
      ((Polynomial.lcoeff S d).restrictScalars R).rTensor N
        (f.toFun (Polynomial S)
          ((Polynomial.X : Polynomial S) •
            (IsScalarTower.toAlgHom R S (Polynomial S)).toLinearMap.rTensor M x)) := by
  obtain ⟨n, ψ, p, rfl⟩ := exists_lift x
  rw [← isCompat_apply, ← toFun'_eq_toFun, homogeneousComponent_toFun',
    ← LinearMap.rTensor_comp_apply, ← Polynomial.lcoeff_comp_mapAlgHom_eq ψ d,
    LinearMap.rTensor_comp_apply, toFun'_eq_toFun, f.isCompat_apply (Polynomial.mapAlgHom ψ),
    mapAlgHom_rTensor_X_smul]

@[simp, grind =]
theorem homogeneousComponent_zero (d : ℕ) :
    (0 : M →ₚₗ[R] N).homogeneousComponent d = 0 := by
  ext S _ _ x
  simp

@[simp, grind =]
theorem homogeneousComponent_add (d : ℕ) (f g : M →ₚₗ[R] N) :
    (f + g).homogeneousComponent d = f.homogeneousComponent d + g.homogeneousComponent d := by
  ext S _ _ x
  simp [toFun_add_apply]

@[simp, grind =]
theorem homogeneousComponent_smul (d : ℕ) (r : R) (f : M →ₚₗ[R] N) :
    (r • f).homogeneousComponent d = r • f.homogeneousComponent d := by
  ext S _ _ x
  simp [toFun_smul]

variable (R M N) in
/-- `PolynomialLaw.homogeneousComponent d` bundled as an `R`-linear endomorphism of `M →ₚₗ[R] N`. -/
def homogeneousComponentLinearMap (d : ℕ) : (M →ₚₗ[R] N) →ₗ[R] (M →ₚₗ[R] N) where
  toFun := homogeneousComponent d
  map_add' := homogeneousComponent_add d
  map_smul' := homogeneousComponent_smul d

@[simp, grind =]
theorem homogeneousComponentLinearMap_apply (d : ℕ) (f : M →ₚₗ[R] N) :
    homogeneousComponentLinearMap R M N d f = f.homogeneousComponent d :=
  (rfl)

/-- The monomial coefficients of `f.homogeneousComponent d` agree with those of `f` in total degree
`d` and vanish in all other total degrees. -/
@[simp, grind =]
theorem coeff_homogeneousComponent {ι : Type*} [Fintype ι] (m : ι → M) (d : ℕ)
    (f : M →ₚₗ[R] N) (k : ι →₀ ℕ) :
    coeff R N m (f.homogeneousComponent d) k =
      if ∑ j, k j = d then coeff R N m f k else 0 := by
  classical
  rw [coeff_apply, homogeneousComponent_toFun]
  have harg : (Polynomial.X : Polynomial (MvPolynomial ι R)) •
      (IsScalarTower.toAlgHom R (MvPolynomial ι R)
        (Polynomial (MvPolynomial ι R))).toLinearMap.rTensor M
        (∑ j, MvPolynomial.X j ⊗ₜ[R] m j) =
      ∑ j, (Polynomial.X * Polynomial.C (MvPolynomial.X j)) ⊗ₜ[R] m j := by
    simp [Finset.smul_sum, TensorProduct.smul_tmul', Polynomial.C_eq_algebraMap]
  rw [harg, toFun_sum_tmul_eq_coeff_sum, map_finsuppSum, map_finsuppSum, map_finsuppSum]
  have hterm (a : ι →₀ ℕ) (b : N) :
      TensorProduct.lid R N ((MvPolynomial.lcoeff R k).rTensor N
        (((Polynomial.lcoeff (MvPolynomial ι R) d).restrictScalars R).rTensor N
          ((∏ j, (Polynomial.X * Polynomial.C (MvPolynomial.X j : MvPolynomial ι R)) ^ a j) ⊗ₜ[R]
            b))) =
        if a = k ∧ ∑ j, k j = d then b else 0 := by
    have hprod : ∏ j, (Polynomial.X * Polynomial.C (MvPolynomial.X j : MvPolynomial ι R)) ^ a j =
        Polynomial.C (MvPolynomial.monomial a (1 : R)) * Polynomial.X ^ ∑ j, a j := by
      have hmon : ∏ j, (MvPolynomial.X j : MvPolynomial ι R) ^ a j =
          MvPolynomial.monomial a 1 := by
        rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
          Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
      rw [Finset.prod_congr rfl fun j _ ↦ mul_pow _ _ (a j), Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum, mul_comm]
      congr 1
      rw [← hmon, map_prod]
      exact Finset.prod_congr rfl fun j _ ↦ (map_pow Polynomial.C _ (a j)).symm
    rw [hprod]
    simp only [LinearMap.rTensor_tmul, LinearMap.restrictScalars_apply, Polynomial.lcoeff_apply,
      Polynomial.coeff_C_mul_X_pow]
    by_cases hd : d = ∑ j, a j
    · rw [ite_eq_left hd]
      by_cases h1 : a = k ∧ ∑ j, k j = d
      · obtain ⟨rfl, rfl⟩ := h1
        simp [MvPolynomial.coeff_monomial]
      · have hne : k ≠ a := fun hka ↦ h1 ⟨hka.symm, (hka ▸ hd).symm⟩
        rw [ite_eq_right h1]
        simp [MvPolynomial.coeff_monomial, hne]
    · have h1 : ¬ (a = k ∧ ∑ j, k j = d) := fun ⟨hak, hkd⟩ ↦ hd (hak ▸ hkd).symm
      rw [ite_eq_right hd, ite_eq_right h1]
      simp
  simp_rw [hterm]
  by_cases hkd : ∑ j, k j = d
  · simp only [hkd, and_true, ite_true, Finsupp.sum]
    rw [Finset.sum_ite_eq', Finsupp.if_mem_support]
  · simp [hkd]

/-- For every `d : ℕ` and `f : M →ₚₗ[R] N`, `f.homogeneousComponent d` is homogeneous of degree
`d`. -/
theorem isHomogeneousOfDegree_homogeneousComponent (d : ℕ) (f : M →ₚₗ[R] N) :
    (f.homogeneousComponent d).IsHomogeneousOfDegree d := by
  rw [isHomogeneousOfDegree_iff]
  intro S _ _ s x
  obtain ⟨n, t, m, rfl⟩ := TensorProduct.exists_sum_tmul_eq x
  have hsmul : s • ∑ j, t j ⊗ₜ[R] m j = ∑ j, (s * t j) ⊗ₜ[R] m j := by
    simp [Finset.smul_sum, TensorProduct.smul_tmul']
  rw [toFun'_eq_toFun, hsmul, toFun_sum_tmul_eq_coeff_sum, toFun_sum_tmul_eq_coeff_sum,
    Finsupp.smul_sum]
  refine Finsupp.sum_congr fun k hk ↦ ?_
  have hmem : coeff R N m (f.homogeneousComponent d) k ≠ 0 := Finsupp.mem_support_iff.mp hk
  rw [coeff_homogeneousComponent] at hmem
  have hkd : ∑ j, k j = d := by
    by_contra hne
    simp [hne] at hmem
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hkd,
    TensorProduct.smul_tmul', smul_eq_mul]

variable (R M N) in
/-- Bundled `R`-linear projection from `M →ₚₗ[R] N` onto the degree-`d` homogeneous submodule
`PolynomialLaw.homogeneousSubmodule R M N d`. -/
def homogeneousProj (d : ℕ) : (M →ₚₗ[R] N) →ₗ[R] homogeneousSubmodule R M N d :=
  (homogeneousComponentLinearMap R M N d).codRestrict (homogeneousSubmodule R M N d) fun f ↦
    mem_homogeneousSubmodule.mpr (isHomogeneousOfDegree_homogeneousComponent d f)

@[simp, grind =]
theorem coe_homogeneousProj_apply (d : ℕ) (f : M →ₚₗ[R] N) :
    (homogeneousProj R M N d f : M →ₚₗ[R] N) = f.homogeneousComponent d :=
  (rfl)

/-- A polynomial law homogeneous of degree `d` equals its `d`-th homogeneous component. -/
theorem IsHomogeneousOfDegree.homogeneousComponent_self {d : ℕ} {f : M →ₚₗ[R] N}
    (hf : f.IsHomogeneousOfDegree d) : f.homogeneousComponent d = f := by
  refine ext_coeff fun n m ↦ Finsupp.ext fun k ↦ ?_
  rw [coeff_homogeneousComponent]
  split_ifs with hk
  · rfl
  · exact (hf.coeff_eq_zero m hk).symm

/-- A polynomial law is homogeneous of degree `d` if and only if it equals its `d`-th homogeneous
component. -/
theorem isHomogeneousOfDegree_iff_homogeneousComponent_eq {d : ℕ} {f : M →ₚₗ[R] N} :
    f.IsHomogeneousOfDegree d ↔ f.homogeneousComponent d = f :=
  ⟨IsHomogeneousOfDegree.homogeneousComponent_self,
    fun h ↦ h ▸ isHomogeneousOfDegree_homogeneousComponent d f⟩

/-- A polynomial law homogeneous of degree `d'` has vanishing `d`-th homogeneous component for
every `d ≠ d'`. -/
theorem IsHomogeneousOfDegree.homogeneousComponent_of_ne {d d' : ℕ} {f : M →ₚₗ[R] N}
    (hf : f.IsHomogeneousOfDegree d') (hd : d ≠ d') : f.homogeneousComponent d = 0 := by
  refine ext_coeff fun n m ↦ Finsupp.ext fun k ↦ ?_
  rw [coeff_homogeneousComponent, map_zero, _root_.zero_apply]
  split_ifs with hk
  · exact hf.coeff_eq_zero m (hk.trans_ne hd)
  · rfl

/-- The homogeneous component operators are pairwise orthogonal idempotents. -/
@[simp, grind =]
theorem homogeneousComponent_homogeneousComponent (d d' : ℕ) (f : M →ₚₗ[R] N) :
    (f.homogeneousComponent d).homogeneousComponent d' =
      if d' = d then f.homogeneousComponent d else 0 := by
  split_ifs with h
  · subst h
    exact (isHomogeneousOfDegree_homogeneousComponent d' f).homogeneousComponent_self
  · exact (isHomogeneousOfDegree_homogeneousComponent d f).homogeneousComponent_of_ne h

/-- The degree-`0` homogeneous component of `f` is the constant law `x ↦ 1 ⊗ₜ f.ground 0`. -/
@[grind =]
theorem homogeneousComponent_zero_toFun (f : M →ₚₗ[R] N) (S : Type*) [CommSemiring S]
    [Algebra R S] (x : S ⊗[R] M) :
    (f.homogeneousComponent 0).toFun S x = 1 ⊗ₜ[R] f.ground 0 := by
  let ε : Polynomial S →ₐ[R] S := (Polynomial.aeval (0 : S)).restrictScalars R
  have hε : (Polynomial.lcoeff S 0).restrictScalars R = ε.toLinearMap := by
    apply LinearMap.ext
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, hp, hq]
    | monomial n s =>
      cases n <;> simp [ε]
  rw [homogeneousComponent_toFun, hε, f.isCompat_apply ε, AlgHom.rTensor_toLinearMap_apply_smul]
  have hεX : ε Polynomial.X = 0 := by simp [ε]
  rw [hεX, _root_.zero_smul, show (0 : S ⊗[R] M) = 1 ⊗ₜ[R] 0 by simp, ← one_tmul_ground]

/-- The ground map of `f.homogeneousComponent 0` is constant with value `f.ground 0`. -/
@[simp, grind =]
theorem ground_homogeneousComponent_zero (f : M →ₚₗ[R] N) (m : M) :
    (f.homogeneousComponent 0).ground m = f.ground 0 := by
  rw [ground_apply, toFun'_eq_toFun, homogeneousComponent_zero_toFun, TensorProduct.lid_tmul,
    _root_.one_smul]

/-- The homogeneous submodules `PolynomialLaw.homogeneousSubmodule R M N d` are supremum-independent
over `d : ℕ`. -/
theorem iSupIndep_homogeneousSubmodule : iSupIndep (homogeneousSubmodule R M N) := by
  intro d
  rw [Submodule.disjoint_def]
  intro f hfd hfsup
  have hker : ⨆ (d') (_ : d' ≠ d), homogeneousSubmodule R M N d' ≤
      LinearMap.ker (homogeneousComponentLinearMap R M N d) :=
    iSup₂_le fun d' hd' g hg ↦
      LinearMap.mem_ker.mpr ((mem_homogeneousSubmodule.mp hg).homogeneousComponent_of_ne hd'.symm)
  have hf0 : f.homogeneousComponent d = 0 := LinearMap.mem_ker.mp (hker hfsup)
  rwa [(mem_homogeneousSubmodule.mp hfd).homogeneousComponent_self] at hf0

end HomogeneousComponent

section CommRing

variable {R : Type u} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

@[simp, grind =]
theorem homogeneousComponent_neg (d : ℕ) (f : M →ₚₗ[R] N) :
    (-f).homogeneousComponent d = -f.homogeneousComponent d :=
  map_neg (homogeneousComponentLinearMap R M N d) f

@[simp, grind =]
theorem homogeneousComponent_sub (d : ℕ) (f g : M →ₚₗ[R] N) :
    (f - g).homogeneousComponent d = f.homogeneousComponent d - g.homogeneousComponent d :=
  map_sub (homogeneousComponentLinearMap R M N d) f g

end CommRing

section LocallyFinite

variable {R : Type u} [CommSemiring R] {M N : Type*} [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

private theorem toFun_homogeneousComponent_sum_tmul_eq_zero {ι : Type*} [Fintype ι]
    (f : M →ₚₗ[R] N) (m : ι → M) {S : Type*} [CommSemiring S] [Algebra R S] (s : ι → S)
    {d : ℕ} (hd : d ∉ ((coeff R N m f).support.image fun k ↦ ∑ j, k j)) :
    (f.homogeneousComponent d).toFun S (∑ j, s j ⊗ₜ[R] m j) = 0 := by
  classical
  rw [toFun_sum_tmul_eq_coeff_sum, Finsupp.sum]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hcoeff : coeff R N m (f.homogeneousComponent d) k ≠ 0 := Finsupp.mem_support_iff.mp hk
  rw [coeff_homogeneousComponent] at hcoeff
  split_ifs at hcoeff with hkd
  · exact absurd (Finset.mem_image.mpr ⟨k, Finsupp.mem_support_iff.mpr hcoeff, hkd⟩) hd
  · exact absurd rfl hcoeff

/-- At each fixed tensor `x : S ⊗[R] M`, only finitely many homogeneous components of `f` are
nonzero. -/
theorem finite_support_homogeneousComponent_toFun (f : M →ₚₗ[R] N) (S : Type*) [CommSemiring S]
    [Algebra R S] (x : S ⊗[R] M) :
    (Function.support fun d : ℕ ↦ (f.homogeneousComponent d).toFun S x).Finite := by
  obtain ⟨n, s, m, rfl⟩ := TensorProduct.exists_sum_tmul_eq x
  refine ((coeff R N m f).support.image fun k ↦ ∑ j, k j).finite_toSet.subset fun d hd ↦ ?_
  by_contra hnot
  exact Function.mem_support.mp hd
    (toFun_homogeneousComponent_sum_tmul_eq_zero f m s (Finset.mem_coe.not.mp hnot))

/-- At each element `m : M`, only finitely many homogeneous components of `f` have nonzero ground
value. -/
theorem finite_support_homogeneousComponent_ground (f : M →ₚₗ[R] N) (m : M) :
    (Function.support fun d : ℕ ↦ (f.homogeneousComponent d).ground m).Finite := by
  refine (finite_support_homogeneousComponent_toFun f R (1 ⊗ₜ[R] m)).subset fun d hd ↦ ?_
  rw [Function.mem_support] at hd ⊢
  intro h0
  apply hd
  rw [ground_apply, toFun'_eq_toFun, h0, map_zero]

/-- Every polynomial law evaluates at `x : S ⊗[R] M` as the locally finite sum of its homogeneous
components. -/
theorem finsum_homogeneousComponent_toFun (f : M →ₚₗ[R] N) (S : Type*) [CommSemiring S]
    [Algebra R S] (x : S ⊗[R] M) :
    ∑ᶠ d : ℕ, (f.homogeneousComponent d).toFun S x = f.toFun S x := by
  classical
  obtain ⟨n, s, m, rfl⟩ := TensorProduct.exists_sum_tmul_eq x
  let D : Finset ℕ := (coeff R N m f).support.image fun k ↦ ∑ j, k j
  have hsupp : (Function.support fun d : ℕ ↦
      (f.homogeneousComponent d).toFun S (∑ j, s j ⊗ₜ[R] m j)) ⊆ (D : Set ℕ) := fun d hd ↦ by
    by_contra hnot
    exact Function.mem_support.mp hd
      (toFun_homogeneousComponent_sum_tmul_eq_zero f m s (Finset.mem_coe.not.mp hnot))
  rw [finsum_eq_sum_of_support_subset _ hsupp, toFun_sum_tmul_eq_coeff_sum, Finsupp.sum]
  have hterm (d : ℕ) : (f.homogeneousComponent d).toFun S (∑ j, s j ⊗ₜ[R] m j) =
      ∑ k ∈ (coeff R N m f).support,
        if ∑ j, k j = d then (∏ j, s j ^ k j) ⊗ₜ[R] coeff R N m f k else 0 := by
    rw [toFun_sum_tmul_eq_coeff_sum]
    have hsub : (coeff R N m (f.homogeneousComponent d)).support ⊆ (coeff R N m f).support := by
      intro k hk
      rw [Finsupp.mem_support_iff] at hk ⊢
      intro h0
      rw [coeff_homogeneousComponent, h0, ite_self] at hk
      exact hk rfl
    rw [Finsupp.sum_of_support_subset _ hsub _ fun _ _ ↦ tmul_zero _ _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_homogeneousComponent]
    split_ifs <;> simp
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkD : ∑ j, k j ∈ D := Finset.mem_image_of_mem _ hk
  simp [hkD]

/-- The ground map of a polynomial law is the locally finite sum of the ground maps of its
homogeneous components. -/
theorem finsum_homogeneousComponent_ground (f : M →ₚₗ[R] N) (m : M) :
    ∑ᶠ d : ℕ, (f.homogeneousComponent d).ground m = f.ground m := by
  simp_rw [ground_apply, toFun'_eq_toFun]
  have hfin := finite_support_homogeneousComponent_toFun f R (1 ⊗ₜ[R] m)
  rw [← map_finsum (TensorProduct.lid R N) hfin, finsum_homogeneousComponent_toFun]

/-- Two polynomial laws are equal if and only if all of their homogeneous components coincide. -/
theorem ext_homogeneousComponent {f g : M →ₚₗ[R] N} :
    f = g ↔ ∀ d : ℕ, f.homogeneousComponent d = g.homogeneousComponent d := by
  refine ⟨fun h _ ↦ h ▸ rfl, fun h ↦ ?_⟩
  ext S _ _ x
  rw [toFun'_eq_toFun, toFun'_eq_toFun, ← finsum_homogeneousComponent_toFun f S x,
    ← finsum_homogeneousComponent_toFun g S x]
  simp_rw [h]

end LocallyFinite

section BoundedDegree

variable {R : Type u} [CommSemiring R] {M N P : Type*} [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

/-- A polynomial law `f : M →ₚₗ[R] N` has degree at most `n` if its homogeneous components of
every degree `d > n` vanish. -/
def HasDegreeLe (n : ℕ) (f : M →ₚₗ[R] N) : Prop :=
  ∀ ⦃d : ℕ⦄, n < d → f.homogeneousComponent d = 0

theorem hasDegreeLe_def {n : ℕ} {f : M →ₚₗ[R] N} :
    f.HasDegreeLe n = (∀ ⦃d : ℕ⦄, n < d → f.homogeneousComponent d = 0) :=
  (rfl)

@[simp, grind =]
theorem hasDegreeLe_iff {n : ℕ} {f : M →ₚₗ[R] N} :
    f.HasDegreeLe n ↔ ∀ ⦃d : ℕ⦄, n < d → f.homogeneousComponent d = 0 :=
  Iff.rfl

/-- A polynomial law homogeneous of degree `d ≤ n` has degree at most `n`. -/
theorem IsHomogeneousOfDegree.hasDegreeLe {d n : ℕ} {f : M →ₚₗ[R] N}
    (hf : f.IsHomogeneousOfDegree d) (hdn : d ≤ n) : f.HasDegreeLe n :=
  fun _ hd ↦ hf.homogeneousComponent_of_ne (ne_of_gt (lt_of_le_of_lt hdn hd))

/-- The zero polynomial law has degree at most `n` for every `n : ℕ`. -/
theorem hasDegreeLe_zero (n : ℕ) : (0 : M →ₚₗ[R] N).HasDegreeLe n :=
  fun _ _ ↦ homogeneousComponent_zero _

/-- A polynomial law has degree at most `0` if and only if it is homogeneous of degree `0`. -/
theorem hasDegreeLe_zero_iff {f : M →ₚₗ[R] N} :
    f.HasDegreeLe 0 ↔ f.IsHomogeneousOfDegree 0 := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf.hasDegreeLe le_rfl⟩
  rw [isHomogeneousOfDegree_iff_homogeneousComponent_eq, ext_homogeneousComponent]
  intro d
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [homogeneousComponent_homogeneousComponent, ite_eq_right hd.ne', hf hd]

namespace HasDegreeLe

/-- Monotonicity of degree bounds: if `f` has degree at most `m` and `m ≤ n`, then `f` has degree
at most `n`. -/
theorem mono {m n : ℕ} {f : M →ₚₗ[R] N} (hf : f.HasDegreeLe m) (hmn : m ≤ n) :
    f.HasDegreeLe n :=
  fun _ hd ↦ hf (lt_of_le_of_lt hmn hd)

/-- The sum of two polynomial laws of degree at most `n` has degree at most `n`. -/
theorem add {n : ℕ} {f g : M →ₚₗ[R] N} (hf : f.HasDegreeLe n) (hg : g.HasDegreeLe n) :
    (f + g).HasDegreeLe n :=
  fun d hd ↦ by rw [homogeneousComponent_add, hf hd, hg hd, add_zero]

/-- Scaling a polynomial law of degree at most `n` by `r : R` preserves the degree bound `n`. -/
theorem smul {n : ℕ} {f : M →ₚₗ[R] N} (hf : f.HasDegreeLe n) (r : R) :
    (r • f).HasDegreeLe n :=
  fun d hd ↦ by rw [homogeneousComponent_smul, hf hd, smul_zero]

/-- A polynomial law of degree at most `n` equals the finite sum of its homogeneous components of
degrees `0, …, n`. -/
theorem sum_range_homogeneousComponent {n : ℕ} {f : M →ₚₗ[R] N} (hf : f.HasDegreeLe n) :
    ∑ d ∈ Finset.range (n + 1), f.homogeneousComponent d = f := by
  rw [ext_homogeneousComponent]
  intro d
  rw [← homogeneousComponentLinearMap_apply, map_sum]
  simp only [homogeneousComponentLinearMap_apply, homogeneousComponent_homogeneousComponent]
  by_cases hdn : d ≤ n
  · have hmem : d ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hdn)
    simp [hmem]
  · rw [Finset.sum_eq_zero, hf (Nat.lt_of_not_ge hdn)]
    intro d' hd'
    rw [ite_eq_right]
    rintro rfl
    exact hdn (Nat.le_of_lt_succ (Finset.mem_range.mp hd'))

private theorem toFun_finset_sum {ι : Type*} (s : Finset ι) (g : ι → M →ₚₗ[R] N)
    (S : Type*) [CommSemiring S] [Algebra R S] (x : S ⊗[R] M) :
    (∑ i ∈ s, g i).toFun S x = ∑ i ∈ s, (g i).toFun S x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-- Taylor expansion of a bounded-degree polynomial law over `S[X]`: if `f` has degree at most `p`,
then `f_{S[X]}(X • ι_S(x)) = ∑_{d = 0}^p X ^ d • ι_S((f.homogeneousComponent d)_S(x))`. -/
theorem toFun_polynomial_X_smul {p : ℕ} {f : M →ₚₗ[R] N} (hf : f.HasDegreeLe p) (S : Type*)
    [CommSemiring S] [Algebra R S] (x : S ⊗[R] M) :
    f.toFun (Polynomial S)
        ((Polynomial.X : Polynomial S) •
          (IsScalarTower.toAlgHom R S (Polynomial S)).toLinearMap.rTensor M x) =
      ∑ d ∈ Finset.range (p + 1),
        (Polynomial.X : Polynomial S) ^ d •
          (IsScalarTower.toAlgHom R S (Polynomial S)).toLinearMap.rTensor N
            ((f.homogeneousComponent d).toFun S x) := by
  conv_lhs => rw [← hf.sum_range_homogeneousComponent]
  rw [toFun_finset_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [(isHomogeneousOfDegree_homogeneousComponent d f).toFun_smul, isCompat_apply]

/-- Composing a polynomial law of degree at most `q` with one of degree at most `p` produces a
polynomial law of degree at most `p * q`. -/
theorem comp {p q : ℕ} {g : N →ₚₗ[R] P} {f : M →ₚₗ[R] N} (hg : g.HasDegreeLe q)
    (hf : f.HasDegreeLe p) : (g.comp f).HasDegreeLe (p * q) := by
  intro D hD
  ext S _ _ x
  rw [homogeneousComponent_toFun', zero_def, Pi.zero_apply, comp_toFun', Function.comp_apply,
    toFun'_eq_toFun, toFun'_eq_toFun, hf.toFun_polynomial_X_smul, ← Fin.sum_univ_eq_sum_range]
  have hex (i : Fin (p + 1)) :
      ∃ (k : ℕ) (c : Fin k → S) (v : Fin k → N),
        (f.homogeneousComponent i).toFun S x = ∑ r, c r ⊗ₜ[R] v r :=
    TensorProduct.exists_sum_tmul_eq _
  choose k c v hv using hex
  let κ := Σ i : Fin (p + 1), Fin (k i)
  let t : κ → Polynomial S := fun u ↦ Polynomial.C (c u.1 u.2) * Polynomial.X ^ (u.1 : ℕ)
  let w : κ → N := fun u ↦ v u.1 u.2
  have hsum : (∑ i : Fin (p + 1),
        (Polynomial.X : Polynomial S) ^ (i : ℕ) •
          (IsScalarTower.toAlgHom R S (Polynomial S)).toLinearMap.rTensor N
            ((f.homogeneousComponent i).toFun S x)) =
      ∑ u : κ, t u ⊗ₜ[R] w u := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hv i, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [t, w, TensorProduct.smul_tmul', Polynomial.C_eq_algebraMap, mul_comm]
  rw [hsum, toFun_sum_tmul_eq_coeff_sum, map_finsuppSum, Finsupp.sum]
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  have hl_ne : coeff R P w g l ≠ 0 := Finsupp.mem_support_iff.mp hl
  have hlq : ∑ u : κ, l u ≤ q := by
    by_contra hgt
    have hzero := hg (Nat.lt_of_not_ge hgt)
    have hc := congr(coeff R P w $hzero l)
    rw [coeff_homogeneousComponent, ite_eq_left rfl, map_zero, _root_.zero_apply] at hc
    exact hl_ne hc
  have hprod : ∏ u : κ, t u ^ l u =
      Polynomial.C (∏ u : κ, c u.1 u.2 ^ l u) *
        Polynomial.X ^ (∑ u : κ, (u.1 : ℕ) * l u) := by
    simp only [t, mul_pow, map_pow, ← pow_mul, Finset.prod_mul_distrib, map_prod,
      Finset.prod_pow_eq_pow_sum]
  have hdeg : ∑ u : κ, (u.1 : ℕ) * l u < D :=
    calc
      ∑ u : κ, (u.1 : ℕ) * l u ≤ ∑ u : κ, p * l u :=
        Finset.sum_le_sum fun u _ ↦ Nat.mul_le_mul_right (l u) (Nat.le_of_lt_succ u.1.isLt)
      _ = p * ∑ u : κ, l u := (Finset.mul_sum Finset.univ l p).symm
      _ ≤ p * q := Nat.mul_le_mul_left p hlq
      _ < D := hD
  rw [hprod, LinearMap.rTensor_tmul, LinearMap.restrictScalars_apply, Polynomial.lcoeff_apply,
    Polynomial.coeff_C_mul_X_pow, ite_eq_right hdeg.ne', zero_tmul]

end HasDegreeLe

variable (R M N) in
/-- The `R`-submodule of polynomial laws `M →ₚₗ[R] N` of degree at most `n`. -/
def degreeLeSubmodule (n : ℕ) : Submodule R (M →ₚₗ[R] N) where
  carrier := {f | f.HasDegreeLe n}
  add_mem' hf hg := hf.add hg
  zero_mem' := hasDegreeLe_zero n
  smul_mem' r _ hf := hf.smul r

@[simp, grind =]
theorem mem_degreeLeSubmodule {n : ℕ} {f : M →ₚₗ[R] N} :
    f ∈ degreeLeSubmodule R M N n ↔ f.HasDegreeLe n :=
  Iff.rfl

/-- The identity polynomial law `PolynomialLaw.id : M →ₚₗ[R] M` has degree at most `1`. -/
theorem hasDegreeLe_id_one : (PolynomialLaw.id : M →ₚₗ[R] M).HasDegreeLe 1 :=
  isHomogeneousOfDegree_id.hasDegreeLe le_rfl

/-- Over any nontrivial commutative semiring `R`, the identity law on `R` does not have degree at
most `0` (non-tautology witness for `PolynomialLaw.HasDegreeLe`). -/
theorem not_hasDegreeLe_id_zero [Nontrivial R] :
    ¬ (PolynomialLaw.id : R →ₚₗ[R] R).HasDegreeLe 0 := by
  intro h
  have hid1 : (PolynomialLaw.id : R →ₚₗ[R] R).homogeneousComponent 1 = PolynomialLaw.id :=
    isHomogeneousOfDegree_id.homogeneousComponent_self
  have hzero : (PolynomialLaw.id : R →ₚₗ[R] R) = 0 := hid1.symm.trans (h Nat.zero_lt_one)
  have h10 := congr(ground $hzero (1 : R))
  rw [ground_id_apply, ground_apply, zero_def, Pi.zero_apply, map_zero] at h10
  exact one_ne_zero h10

/-- Non-vacuity witness: over any nontrivial commutative semiring `R`, there exists a nonzero
polynomial law on `R` of degree at most `1`. -/
theorem exists_hasDegreeLe_and_ne_zero [Nontrivial R] :
    ∃ f : R →ₚₗ[R] R, f.HasDegreeLe 1 ∧ f ≠ 0 := by
  refine ⟨PolynomialLaw.id, hasDegreeLe_id_one, fun h ↦ ?_⟩
  exact not_hasDegreeLe_id_zero (R := R) (h ▸ hasDegreeLe_zero 0)

end BoundedDegree

section FiniteModuleDirectSum

variable {R : Type u} [CommSemiring R] {M N : Type*} [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

private theorem exists_sum_tmul_of_span_eq_top {r : ℕ} {m : Fin r → M}
    (hm : Submodule.span R (Set.range m) = ⊤) (S : Type*) [CommSemiring S] [Algebra R S]
    (x : S ⊗[R] M) : ∃ s : Fin r → S, x = ∑ i : Fin r, s i ⊗ₜ[R] m i := by
  induction x using TensorProduct.inductionOn with
  | tmul a v =>
    obtain ⟨c, rfl⟩ := (Submodule.top_le_span_range_iff_forall_exists_fun R).mp hm.ge v
    refine ⟨fun i ↦ c i • a, ?_⟩
    simp [tmul_sum, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  | add x y hx hy =>
    obtain ⟨sx, rfl⟩ := hx
    obtain ⟨sy, rfl⟩ := hy
    exact ⟨sx + sy, by simp [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]⟩

/-- Over a finitely generated `R`-module `M`, every polynomial law `f : M →ₚₗ[R] N` has only
finitely many nonzero homogeneous components. -/
theorem finite_support_homogeneousComponent [Module.Finite R M] (f : M →ₚₗ[R] N) :
    (Function.support fun d : ℕ ↦ f.homogeneousComponent d).Finite := by
  obtain ⟨r, m, hm⟩ := Module.Finite.exists_fin (R := R) (M := M)
  refine ((coeff R N m f).support.image fun k ↦ ∑ j, k j).finite_toSet.subset fun d hd ↦ ?_
  by_contra hnot
  refine Function.mem_support.mp hd ?_
  ext S _ _ x
  obtain ⟨s, rfl⟩ := exists_sum_tmul_of_span_eq_top hm S x
  rw [toFun'_eq_toFun, zero_def, Pi.zero_apply]
  exact toFun_homogeneousComponent_sum_tmul_eq_zero f m s (Finset.mem_coe.not.mp hnot)

/-- Over a finitely generated `R`-module `M`, every polynomial law `f : M →ₚₗ[R] N` has bounded
degree. -/
theorem exists_hasDegreeLe [Module.Finite R M] (f : M →ₚₗ[R] N) :
    ∃ n : ℕ, f.HasDegreeLe n := by
  let hfin := finite_support_homogeneousComponent f
  refine ⟨hfin.toFinset.sup _root_.id, fun d hd ↦ ?_⟩
  by_contra hne
  have hmem : d ∈ hfin.toFinset := hfin.mem_toFinset.mpr hne
  exact not_le_of_gt hd (Finset.le_sup (f := _root_.id) hmem)

private theorem homogeneousProj_coeLinearMap (x : ⨁ d : ℕ, homogeneousSubmodule R M N d)
    (d : ℕ) :
    homogeneousProj R M N d (DirectSum.coeLinearMap (homogeneousSubmodule R M N) x) = x d := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of d' g =>
    apply Subtype.ext
    rw [DirectSum.coeLinearMap_of, coe_homogeneousProj_apply]
    by_cases h : d' = d
    · subst h
      rw [DirectSum.of_eq_same]
      exact (mem_homogeneousSubmodule.mp g.property).homogeneousComponent_self
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), ZeroMemClass.coe_zero]
      exact (mem_homogeneousSubmodule.mp g.property).homogeneousComponent_of_ne (Ne.symm h)
  | add x y hx hy => simp [hx, hy]

/-- Roby's internal direct-sum theorem: when `M` is finitely generated over `R`, the module
`M →ₚₗ[R] N` is the internal direct sum of its homogeneous submodules
`PolynomialLaw.homogeneousSubmodule R M N d`. -/
theorem isInternal_homogeneousSubmodule [Module.Finite R M] :
    DirectSum.IsInternal (homogeneousSubmodule R M N) := by
  change Function.Bijective (DirectSum.coeLinearMap (homogeneousSubmodule R M N))
  refine ⟨fun x y hxy ↦ DirectSum.ext fun d ↦ ?_, fun f ↦ ?_⟩
  · rw [← homogeneousProj_coeLinearMap x d, ← homogeneousProj_coeLinearMap y d, hxy]
  · obtain ⟨n, hn⟩ := exists_hasDegreeLe f
    refine ⟨∑ d ∈ Finset.range (n + 1),
      DirectSum.lof R ℕ (fun d ↦ homogeneousSubmodule R M N d) d
        (homogeneousProj R M N d f), ?_⟩
    rw [map_sum]
    simpa [DirectSum.coeLinearMap_lof] using hn.sum_range_homogeneousComponent

variable (R M N) in
/-- Roby's `R`-linear isomorphism `(⨁ d : ℕ, homogeneousSubmodule R M N d) ≃ₗ[R] (M →ₚₗ[R] N)` for
a finitely generated `R`-module `M`. -/
def homogeneousDirectSumEquiv [Module.Finite R M] :
    (⨁ d : ℕ, homogeneousSubmodule R M N d) ≃ₗ[R] (M →ₚₗ[R] N) :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap (homogeneousSubmodule R M N))
    isInternal_homogeneousSubmodule

@[simp, grind =]
theorem homogeneousDirectSumEquiv_apply [Module.Finite R M]
    (x : ⨁ d : ℕ, homogeneousSubmodule R M N d) :
    homogeneousDirectSumEquiv R M N x =
      DirectSum.coeLinearMap (homogeneousSubmodule R M N) x :=
  (rfl)

/-- `homogeneousDirectSumEquiv R M N` sends a single-degree summand `DirectSum.of ... d f` to the
underlying polynomial law `f`. -/
theorem homogeneousDirectSumEquiv_of [Module.Finite R M] (d : ℕ)
    (f : homogeneousSubmodule R M N d) :
    homogeneousDirectSumEquiv R M N
      (DirectSum.of (fun d ↦ homogeneousSubmodule R M N d) d f) = f :=
  DirectSum.coeLinearMap_of (homogeneousSubmodule R M N) d f

/-- `homogeneousDirectSumEquiv R M N` sends a linear single-degree summand `DirectSum.lof ... d f`
to the underlying polynomial law `f`. -/
theorem homogeneousDirectSumEquiv_lof [Module.Finite R M] (d : ℕ)
    (f : homogeneousSubmodule R M N d) :
    homogeneousDirectSumEquiv R M N
      (DirectSum.lof R ℕ (fun d ↦ homogeneousSubmodule R M N d) d f) = f :=
  DirectSum.coeLinearMap_lof (homogeneousSubmodule R M N) d f

@[simp, grind =]
theorem homogeneousDirectSumEquiv_symm_apply [Module.Finite R M] (f : M →ₚₗ[R] N) (d : ℕ) :
    (homogeneousDirectSumEquiv R M N).symm f d = homogeneousProj R M N d f := by
  have h := homogeneousProj_coeLinearMap ((homogeneousDirectSumEquiv R M N).symm f) d
  rw [← homogeneousDirectSumEquiv_apply, LinearEquiv.apply_symm_apply] at h
  exact h.symm

end FiniteModuleDirectSum

section InfiniteDegreeCounterexample

private theorem finsuppScalarRight_rTensor {R : Type u} [CommSemiring R] {A B : Type*}
    [CommSemiring A] [Algebra R A] [CommSemiring B] [Algebra R B] (φ : A →ₐ[R] B)
    (x : A ⊗[R] (ℕ →₀ R)) :
    TensorProduct.finsuppScalarRight R B B ℕ (φ.toLinearMap.rTensor (ℕ →₀ R) x) =
      (TensorProduct.finsuppScalarRight R A A ℕ x).mapRange φ (map_zero φ) := by
  induction x using TensorProduct.inductionOn with
  | tmul a p =>
    ext n
    simp [map_smul]
  | add x y hx hy =>
    ext n
    simp [hx, hy]

/-- Canonical polynomial law `(ℕ →₀ R) →ₚₗ[R] R` of unbounded degree, sending a finitely supported
sequence `(s_n)_{n ∈ ℕ}` over any commutative `R`-algebra `S` to `∑_n s_n ^ (n + 1) ⊗ₜ 1`. -/
def infiniteDegreeLaw (R : Type u) [CommSemiring R] : (ℕ →₀ R) →ₚₗ[R] R where
  toFun' S _ _ x :=
    ((TensorProduct.finsuppScalarRight R S S ℕ x).sum fun n s ↦ s ^ (n + 1)) ⊗ₜ[R] (1 : R)
  isCompat' φ := by
    ext x
    simp only [Function.comp_apply, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
      finsuppScalarRight_rTensor]
    congr 1
    rw [Finsupp.sum_mapRange_index fun n ↦ zero_pow (Nat.succ_ne_zero n), map_finsuppSum]
    exact Finsupp.sum_congr fun n _ ↦ map_pow φ _ (n + 1)

theorem infiniteDegreeLaw_def (R : Type u) [CommSemiring R] (S : Type u) [CommSemiring S]
    [Algebra R S] (x : S ⊗[R] (ℕ →₀ R)) :
    (infiniteDegreeLaw R).toFun' S x =
      ((TensorProduct.finsuppScalarRight R S S ℕ x).sum fun n s ↦ s ^ (n + 1)) ⊗ₜ[R] (1 : R) :=
  (rfl)

/-- Evaluating the `(d + 1)`-th homogeneous component of `PolynomialLaw.infiniteDegreeLaw R` on the
basis vector `Finsupp.single d 1` produces `1 : R`. -/
@[simp, grind =]
theorem ground_homogeneousComponent_infiniteDegreeLaw_single (R : Type u) [CommSemiring R]
    (d : ℕ) :
    ((infiniteDegreeLaw R).homogeneousComponent (d + 1)).ground (Finsupp.single d 1) = 1 := by
  rw [ground_apply, homogeneousComponent_toFun', infiniteDegreeLaw_def]
  have hsingle : TensorProduct.finsuppScalarRight R (Polynomial R) (Polynomial R) ℕ
      ((Polynomial.X : Polynomial R) •
        (IsScalarTower.toAlgHom R R (Polynomial R)).toLinearMap.rTensor (ℕ →₀ R)
          ((1 : R) ⊗ₜ[R] Finsupp.single d (1 : R))) =
      Finsupp.single d (Polynomial.X : Polynomial R) := by
    ext n
    simp [TensorProduct.smul_tmul', Finsupp.single_apply]
  rw [hsingle, Finsupp.sum_single_index (zero_pow (Nat.succ_ne_zero d))]
  simp

/-- Over any nontrivial commutative semiring `R`, every positive-degree homogeneous component of
`PolynomialLaw.infiniteDegreeLaw R` is nonzero. -/
theorem homogeneousComponent_infiniteDegreeLaw_succ_ne_zero {R : Type u} [CommSemiring R]
    [Nontrivial R] (d : ℕ) :
    (infiniteDegreeLaw R).homogeneousComponent (d + 1) ≠ 0 := by
  intro h
  have h1 := ground_homogeneousComponent_infiniteDegreeLaw_single R d
  rw [h] at h1
  simpa [ground_apply] using h1.symm

/-- Sharpness of `[Module.Finite R M]` in `PolynomialLaw.finite_support_homogeneousComponent`: over
any nontrivial commutative semiring `R`, `PolynomialLaw.infiniteDegreeLaw R` has infinitely many
nonzero homogeneous components. -/
theorem infinite_support_homogeneousComponent_infiniteDegreeLaw {R : Type u} [CommSemiring R]
    [Nontrivial R] :
    (Function.support fun d : ℕ ↦ (infiniteDegreeLaw R).homogeneousComponent d).Infinite := by
  refine (Set.infinite_range_of_injective Nat.succ_injective).mono ?_
  rintro _ ⟨d, rfl⟩
  exact homogeneousComponent_infiniteDegreeLaw_succ_ne_zero d

/-- Sharpness of `[Module.Finite R M]` in `PolynomialLaw.exists_hasDegreeLe`: over any nontrivial
commutative semiring `R`, `PolynomialLaw.infiniteDegreeLaw R` has no finite degree bound. -/
theorem not_exists_hasDegreeLe_infiniteDegreeLaw {R : Type u} [CommSemiring R] [Nontrivial R] :
    ¬ ∃ n : ℕ, (infiniteDegreeLaw R).HasDegreeLe n := by
  rintro ⟨n, hn⟩
  exact homogeneousComponent_infiniteDegreeLaw_succ_ne_zero n (hn (Nat.lt_succ_self n))

end InfiniteDegreeCounterexample

end PolynomialLaw

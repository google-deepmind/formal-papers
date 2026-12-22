/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Polynomial.BivariateLaurent
public import PaperLib.RingTheory.Valuation.LaurentGauss
public import TauCeti.Algebra.Polynomial.Laurent.Basic

import PaperLib.RingTheory.UniqueFactorizationDomain.Nagata
import TauCeti.Algebra.Polynomial.Laurent.Augmentation
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import TauCeti.RingTheory.Valuation.Discrete.Order

/-!
# Bivariate Laurent Polynomials, Non-Bézout Factoriality, and Bivariate Gauss Valuations

This module develops the ideal theory and Gauss valuation theory of the bivariate Laurent
polynomial ring `BivariateLaurent R := (R[T;T⁻¹])[T;T⁻¹]` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), building directly on the coordinate units `varX R`
and `varY R`, coordinate-swap involution `swapXY`, specializations `substXOne` and `evalOneOne`,
and unique factorization infrastructure of `PaperLib.Algebra.Polynomial.BivariateLaurent` together
with the univariate Gauss valuation infrastructure of `PaperLib.RingTheory.Valuation.LaurentGauss`.

## Main definitions

* `PaperLib.LaurentPolynomial.bivariateC`, `PaperLib.LaurentPolynomial.bivariateMap`: scalar
  inclusion `R →+* BivariateLaurent R` and coefficientwise functorial pushforward.
* `PaperLib.LaurentPolynomial.evalYOne`: partial specialization `Y ↦ 1` from `BivariateLaurent R`
  to `R[T;T⁻¹]`.
* `PaperLib.LaurentPolynomial.quotientSpanVarYSubOneEquiv`,
  `PaperLib.LaurentPolynomial.quotientSpanVarXSubOneEquiv`,
  `PaperLib.LaurentPolynomial.quotientSpanVarSubOneEquiv`,
  `PaperLib.LaurentPolynomial.quotientSpanBivariateCEquiv`: quotient ring equivalences modulo
  `(varY R - 1)`, `(varX R - 1)`, `(varX R - 1, varY R - 1)`, and `(bivariateC r)`.
* `PaperLib.LaurentPolynomial.bivariateGaussValuation`,
  `PaperLib.LaurentPolynomial.bivariateFracGaussValuation`: iterated Gauss valuation on
  `BivariateLaurent R` and its extension to any fraction field `K`.
* `PaperLib.LaurentPolynomial.bivariatePadicGaussValuation`,
  `PaperLib.LaurentPolynomial.bivariatePadicFracGaussValuation`,
  `PaperLib.LaurentPolynomial.bivariateTwoAdicGaussValuation`,
  `PaperLib.LaurentPolynomial.bivariateTwoAdicFracGaussValuation`: `p`-adic and `2`-adic bivariate
  Gauss valuations on `BivariateLaurent ℚ` and `FractionRing (BivariateLaurent ℚ)`.

## Main results

* `PaperLib.LaurentPolynomial.evalYOne_comp_swapXY`,
  `PaperLib.LaurentPolynomial.evalOneOne_eq_comp_evalYOne`,
  `PaperLib.LaurentPolynomial.evalOneOne_eq_comp_substXOne`: specialization compatibility with
  coordinate swap and univariate evaluation.
* `PaperLib.LaurentPolynomial.ker_evalYOne`, `PaperLib.LaurentPolynomial.ker_substXOne`,
  `PaperLib.LaurentPolynomial.ker_evalOneOne`: exact augmentation-kernel identifications.
* `PaperLib.LaurentPolynomial.prime_varY_sub_one`,
  `PaperLib.LaurentPolynomial.prime_varX_sub_one`,
  `PaperLib.LaurentPolynomial.not_isPrincipal_span_varX_varY_sub_one`,
  `PaperLib.LaurentPolynomial.not_isBezout_bivariateLaurent`,
  `PaperLib.LaurentPolynomial.bivariateLaurent_uniqueFactorizationMonoid_iff`: primality of
  coordinate augmentation elements, failure of the Bézout property, and ascent/descent of unique
  factorization.
* `PaperLib.LaurentPolynomial.bivariateC_dvd_iff`,
  `PaperLib.LaurentPolynomial.prime_bivariateC_of_prime`,
  `PaperLib.LaurentPolynomial.prime_bivariateC_of_irreducible`,
  `PaperLib.LaurentPolynomial.iInf_pow_bivariateC_span_eq_bot`,
  `PaperLib.LaurentPolynomial.evalOneOne_mem_pow_two_of_mem_span_triple`,
  `PaperLib.LaurentPolynomial.det_ne_bivariateC_of_mem_maximal_span`: DVR scalar divisibility,
  Krull intersection vanishing, and quadratic determinant obstruction at `(π, X - 1, Y - 1)`.
* `PaperLib.LaurentPolynomial.bivariateGaussValuation_le_one_iff_mem_bivariateMap`,
  `PaperLib.LaurentPolynomial.bivariateGaussValuation_bivariateMap_le_pi_iff_dvd`,
  `PaperLib.LaurentPolynomial.bivariateFracGaussValuation_valuationSubring_isDiscreteValuationRing`,
  `PaperLib.LaurentPolynomial.valuationSubring_bivariateFracGaussValuation_inter_range`,
  `PaperLib.LaurentPolynomial.pi_mul_valuationSubring_bivariate_inter_range`: rank-one discrete
  valuation ring structure and DVR lattice intersections for `BivariateLaurent F` inside `K`.
* `PaperLib.LaurentPolynomial.bivariatePadicFracGaussValuation_isUniformizer_prime`,
  `PaperLib.LaurentPolynomial.instIsDiscreteValuationRingBivariatePadicFracGaussValuation`: DVR
  structure and uniformizer verification for `bivariatePadicFracGaussValuation`.

## References

* Hideyuki Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1987,
  DOI `10.1017/cbo9781139171762`, ISBN `9781139171762`.
* David Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Springer, 1995,
  DOI `10.1007/978-1-4612-5350-1`, ISBN `978-0-387-94268-1`.
* Paulo Ribenboim, *The Theory of Classical Valuations*, Springer-Verlag, New York, 1999,
  DOI `10.1007/978-1-4612-0551-7`.
* Vasiliy Ionin, Artem Semidetnov, *An explicit non-elementary matrix over a bivariate Laurent
  polynomial ring*, arXiv:2609.04275 (2026) (source licensed under CC0 1.0).

## Tags

bivariate Laurent polynomial, Gauss valuation, discrete valuation ring, Bezout ring,
unique factorization domain
-/

public section

open scoped LaurentPolynomial WithZero

namespace PaperLib.LaurentPolynomial

open _root_.LaurentPolynomial

/-! ### 1. Scalar embedding, coefficientwise pushforward, and specializations -/

section GeneratorsAndMap

variable {R S U : Type*} [Semiring R] [Semiring S] [Semiring U]

private lemma eq_sum_support_C_mul_T (p : R[T;T⁻¹]) :
    p = ∑ d ∈ p.coeff.support, C (p.coeff d) * T d := by
  simpa only [Finsupp.sum, single_eq_C_mul_T] using (AddMonoidAlgebra.sum_coeff_single p).symm

/-- Scalar inclusion of `R` into `(R[T;T⁻¹])[T;T⁻¹]` as constant bivariate Laurent polynomials. -/
noncomputable def bivariateC : R →+* (R[T;T⁻¹])[T;T⁻¹] := C.comp C

/-- Definitional unfolding of `PaperLib.LaurentPolynomial.bivariateC`. -/
theorem bivariateC_def : (bivariateC : R →+* (R[T;T⁻¹])[T;T⁻¹]) = C.comp C := by rfl

/-- Unfolding of `PaperLib.LaurentPolynomial.bivariateC` on elements. -/
theorem bivariateC_apply (r : R) : bivariateC r = C (C r) := by rfl

/-- Scalar inclusion `bivariateC` is injective over every semiring `R`. -/
theorem bivariateC_injective : Function.Injective (bivariateC : R →+* (R[T;T⁻¹])[T;T⁻¹]) := by
  intro a b hab
  have h0 := congrArg (fun p : R[T;T⁻¹] ↦ p.coeff 0)
    (congrArg (fun f : (R[T;T⁻¹])[T;T⁻¹] ↦ f.coeff 0) hab)
  simpa [bivariateC_apply] using h0

/-- Coefficientwise pushforward of bivariate Laurent polynomials along `φ : R →+* S`. -/
noncomputable def bivariateMap (φ : R →+* S) : (R[T;T⁻¹])[T;T⁻¹] →+* (S[T;T⁻¹])[T;T⁻¹] :=
  mapRingHom (mapRingHom φ)

/-- Definitional unfolding of `PaperLib.LaurentPolynomial.bivariateMap`. -/
theorem bivariateMap_def (φ : R →+* S) : bivariateMap φ = mapRingHom (mapRingHom φ) := by rfl

@[simp, grind =]
theorem coeff_coeff_bivariateMap (φ : R →+* S) (f : (R[T;T⁻¹])[T;T⁻¹]) (j i : ℤ) :
    ((bivariateMap φ f).coeff j).coeff i = φ ((f.coeff j).coeff i) := by
  rw [bivariateMap_def, coe_mapRingHom, coeff_map, coe_mapRingHom, coeff_map]

@[simp, grind =]
theorem bivariateMap_C (φ : R →+* S) (p : R[T;T⁻¹]) :
    bivariateMap φ (C p) = C (mapRingHom φ p) := by
  rw [bivariateMap_def, coe_mapRingHom, map_C]

@[simp, grind =]
theorem bivariateMap_T (φ : R →+* S) (n : ℤ) : bivariateMap φ (T n) = T n := by
  rw [bivariateMap_def, coe_mapRingHom, map_T]

@[simp, grind =]
theorem bivariateMap_bivariateC (φ : R →+* S) (r : R) :
    bivariateMap φ (bivariateC r) = bivariateC (φ r) := by
  rw [bivariateC_apply, bivariateC_apply, bivariateMap_C, coe_mapRingHom, map_C]

@[simp, grind =]
theorem bivariateMap_id : bivariateMap (RingHom.id R) = RingHom.id (R[T;T⁻¹])[T;T⁻¹] := by
  rw [bivariateMap_def, mapRingHom_id, mapRingHom_id]

/-- Functoriality of `bivariateMap` under composition of ring homomorphisms. -/
theorem bivariateMap_comp (ψ : S →+* U) (φ : R →+* S) :
    bivariateMap (ψ.comp φ) = (bivariateMap ψ).comp (bivariateMap φ) := by
  rw [bivariateMap_def, mapRingHom_comp, mapRingHom_comp, ← bivariateMap_def, ← bivariateMap_def]

/-- `bivariateMap φ` is injective whenever `φ` is injective. -/
theorem bivariateMap_injective {φ : R →+* S} (hφ : Function.Injective φ) :
    Function.Injective (bivariateMap φ) := fun f g h ↦ by
  ext j i
  apply hφ
  simpa only [coeff_coeff_bivariateMap] using
    congrArg (fun p : S[T;T⁻¹] ↦ p.coeff i) (congrArg (fun q ↦ q.coeff j) h)

private lemma mapRingHom_surjective {φ : R →+* S} (hφ : Function.Surjective φ) :
    Function.Surjective (mapRingHom φ) := fun g ↦ by
  choose lift hlift using fun d : ℤ ↦ hφ (g.coeff d)
  refine ⟨∑ d ∈ g.coeff.support, C (lift d) * T d, ?_⟩
  rw [_root_.map_sum]
  conv_rhs => rw [eq_sum_support_C_mul_T g]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [coe_mapRingHom, map_C_mul_T, hlift]

/-- `bivariateMap φ` is surjective whenever `φ` is surjective. -/
theorem bivariateMap_surjective {φ : R →+* S} (hφ : Function.Surjective φ) :
    Function.Surjective (bivariateMap φ) := by
  rw [bivariateMap_def]
  exact mapRingHom_surjective (mapRingHom_surjective hφ)

/-- Subsemiring range characterization of `bivariateMap φ` via coefficientwise membership. -/
theorem mem_rangeS_bivariateMap_iff {φ : R →+* S} {f : (S[T;T⁻¹])[T;T⁻¹]} :
    f ∈ (bivariateMap φ).rangeS ↔ ∀ i j : ℤ, (f.coeff j).coeff i ∈ Set.range φ := by
  rw [bivariateMap_def, mem_rangeS_mapRingHom_iff]
  have hinner (p : S[T;T⁻¹]) :
      p ∈ Set.range (mapRingHom φ) ↔ ∀ i : ℤ, p.coeff i ∈ Set.range φ :=
    mem_rangeS_mapRingHom_iff
  simp_rw [hinner]
  exact forall_comm

end GeneratorsAndMap

section BivariateMapVars

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

@[simp, grind =]
theorem bivariateMap_varX (φ : R →+* S) : bivariateMap φ (varX R) = varX S := by
  rw [varX_def, varX_def, bivariateMap_C, coe_mapRingHom, map_T]

@[simp, grind =]
theorem bivariateMap_varY (φ : R →+* S) : bivariateMap φ (varY R) = varY S := by
  rw [varY_def, varY_def, bivariateMap_T]

end BivariateMapVars

section MapRing

variable {R S : Type*} [Ring R] [Ring S]

/-- Subring range characterization of `bivariateMap φ` via coefficientwise membership in `φ.range`.
-/
theorem mem_range_bivariateMap_iff {φ : R →+* S} {f : (S[T;T⁻¹])[T;T⁻¹]} :
    f ∈ (bivariateMap φ).range ↔ ∀ i j : ℤ, (f.coeff j).coeff i ∈ φ.range :=
  mem_rangeS_bivariateMap_iff

end MapRing

section Specializations

variable {R : Type*} [CommSemiring R]

/-- Partial specialization sending `varY R ↦ 1` and fixing `C p` for `p : R[T;T⁻¹]`. -/
noncomputable def evalYOne : BivariateLaurent R →+* R[T;T⁻¹] :=
  (TauCeti.laurentEval (1 : R[T;T⁻¹]ˣ)).toRingHom

/-- Definitional unfolding of `PaperLib.LaurentPolynomial.evalYOne`. -/
theorem evalYOne_def : evalYOne (R := R) = (TauCeti.laurentEval (1 : R[T;T⁻¹]ˣ)).toRingHom := by
  rfl

@[simp, grind =]
theorem evalYOne_C (p : R[T;T⁻¹]) : evalYOne (C p) = p := by
  rw [evalYOne_def, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.apply_laurentPolynomial_C,
    Algebra.algebraMap_self, RingHom.id_apply]

@[simp, grind =]
theorem evalYOne_T (n : ℤ) : evalYOne (T n : BivariateLaurent R) = 1 := by
  rw [evalYOne_def, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, TauCeti.laurentEval_T, one_zpow,
    Units.val_one]

@[simp, grind =]
theorem evalYOne_varX : evalYOne (varX R) = T 1 := by
  rw [varX_def, evalYOne_C]

@[simp, grind =]
theorem evalYOne_varY : evalYOne (varY R) = 1 := by
  rw [varY_def, evalYOne_T]

@[simp, grind =]
theorem evalYOne_bivariateC (r : R) : evalYOne (bivariateC r) = C r := by
  rw [bivariateC_apply, evalYOne_C]

/-- Specializing `Y = 1` after swapping coordinates equals `substXOne`. -/
theorem evalYOne_comp_swapXY :
    (evalYOne (R := R)).comp (swapXY (S := R)).toAlgHom.toRingHom = substXOne := by
  refine bivariate_ringHom_ext (fun r ↦ ?_) ?_ ?_ <;> simp

/-- `evalOneOne` factors through `evalYOne` followed by univariate evaluation at `1`. -/
theorem evalOneOne_eq_comp_evalYOne :
    (TauCeti.laurentEval (1 : Rˣ)).toRingHom.comp (evalYOne (R := R)) = evalOneOne := by
  refine bivariate_ringHom_ext (fun r ↦ ?_) ?_ ?_ <;> simp

/-- `evalOneOne` also factors through `substXOne` followed by univariate evaluation at `1`. -/
theorem evalOneOne_eq_comp_substXOne :
    (TauCeti.laurentEval (1 : Rˣ)).toRingHom.comp (substXOne (S := R)) = evalOneOne := by
  refine bivariate_ringHom_ext (fun r ↦ ?_) ?_ ?_ <;> simp

@[simp, grind =]
theorem evalOneOne_C (p : R[T;T⁻¹]) :
    evalOneOne (C p) = TauCeti.laurentEval (1 : Rˣ) p := by
  rw [← evalOneOne_eq_comp_evalYOne, RingHom.comp_apply, evalYOne_C, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe]

@[simp, grind =]
theorem evalOneOne_T (n : ℤ) : evalOneOne (T n : BivariateLaurent R) = 1 := by
  rw [← evalOneOne_eq_comp_evalYOne, RingHom.comp_apply, evalYOne_T, _root_.map_one]

@[simp, grind =]
theorem evalOneOne_bivariateC (r : R) : evalOneOne (bivariateC r) = r := by
  rw [bivariateC_apply, evalOneOne_C_C]

end Specializations

/-! ### 2. Augmentation kernels, primality, non-Bézout structure, and DVR ideals -/

section AugmentationKernels

variable {R : Type*} [CommRing R]

/-- `evalOneOne` vanishes on `varX R - 1`. -/
theorem evalOneOne_sub_one_X : evalOneOne (varX R - 1 : BivariateLaurent R) = 0 := by
  rw [_root_.map_sub, evalOneOne_varX, _root_.map_one, sub_self]

/-- `evalOneOne` vanishes on `varY R - 1`. -/
theorem evalOneOne_sub_one_Y : evalOneOne (varY R - 1 : BivariateLaurent R) = 0 := by
  rw [_root_.map_sub, evalOneOne_varY, _root_.map_one, sub_self]

/-- In any Laurent polynomial ring `R[T;T⁻¹]`, `T 1 - 1` divides `T n - 1` for every `n : ℤ`. -/
theorem T_one_sub_one_dvd_T_sub_one (n : ℤ) : (T 1 - 1 : R[T;T⁻¹]) ∣ T n - 1 := by
  have hker : RingHom.ker (TauCeti.laurentEval (1 : Rˣ)).toRingHom =
      Ideal.span ({T 1 - 1} : Set R[T;T⁻¹]) := by
    simpa using TauCeti.ker_laurentEval (1 : Rˣ)
  rw [← Ideal.mem_span_singleton, ← hker, RingHom.mem_ker, _root_.map_sub,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, TauCeti.laurentEval_T, one_zpow, Units.val_one,
    _root_.map_one, sub_self]

/-- The kernel of `evalYOne` on `BivariateLaurent R` is `Ideal.span {varY R - 1}`. -/
theorem ker_evalYOne : RingHom.ker (evalYOne (R := R)) = Ideal.span {varY R - 1} := by
  rw [evalYOne_def, varY_def]
  simpa using TauCeti.ker_laurentEval (1 : R[T;T⁻¹]ˣ)

/-- `evalYOne` is surjective onto `R[T;T⁻¹]`. -/
theorem evalYOne_surjective : Function.Surjective (evalYOne (R := R)) :=
  fun p ↦ ⟨C p, evalYOne_C p⟩

/-- Quotienting `BivariateLaurent R` by `(varY R - 1)` recovers `R[T;T⁻¹]`. -/
noncomputable def quotientSpanVarYSubOneEquiv :
    (BivariateLaurent R ⧸ Ideal.span ({varY R - 1} : Set (BivariateLaurent R))) ≃+* R[T;T⁻¹] :=
  (Ideal.quotEquivOfEq (ker_evalYOne (R := R)).symm).trans
    (RingHom.quotientKerEquivOfSurjective evalYOne_surjective)

@[simp, grind =]
theorem quotientSpanVarYSubOneEquiv_mk (f : BivariateLaurent R) :
    quotientSpanVarYSubOneEquiv (Ideal.Quotient.mk _ f) = evalYOne f := by rfl

/-- The kernel of `substXOne` on `BivariateLaurent R` is `Ideal.span {varX R - 1}`. -/
theorem ker_substXOne : RingHom.ker (substXOne (S := R)) = Ideal.span {varX R - 1} := by
  ext f
  rw [← evalYOne_comp_swapXY, RingHom.mem_ker, RingHom.comp_apply, ← RingHom.mem_ker,
    ker_evalYOne, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  change varY R - 1 ∣ swapXY f ↔ varX R - 1 ∣ f
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hswap := map_dvd (swapXY (S := R)) h
    rwa [_root_.map_sub, swapXY_varY, _root_.map_one, swapXY_swapXY] at hswap
  · have hswap := map_dvd (swapXY (S := R)) h
    rwa [_root_.map_sub, swapXY_varX, _root_.map_one] at hswap

/-- Quotienting `BivariateLaurent R` by `(varX R - 1)` recovers `R[T;T⁻¹]`. -/
noncomputable def quotientSpanVarXSubOneEquiv :
    (BivariateLaurent R ⧸ Ideal.span ({varX R - 1} : Set (BivariateLaurent R))) ≃+* R[T;T⁻¹] :=
  (Ideal.quotEquivOfEq (ker_substXOne (R := R)).symm).trans
    (RingHom.quotientKerEquivOfSurjective substXOne_surjective)

@[simp, grind =]
theorem quotientSpanVarXSubOneEquiv_mk (f : BivariateLaurent R) :
    quotientSpanVarXSubOneEquiv (Ideal.Quotient.mk _ f) = substXOne f := by rfl

/-- The kernel of `evalOneOne` is `Ideal.span {varX R - 1, varY R - 1}` over every commutative
ring `R`. -/
theorem ker_evalOneOne :
    RingHom.ker (evalOneOne (S := R)) = Ideal.span {varX R - 1, varY R - 1} := by
  refine le_antisymm (fun f hf ↦ ?_) (Ideal.span_le.mpr ?_)
  · rw [RingHom.mem_ker, ← evalOneOne_eq_comp_evalYOne, RingHom.comp_apply, ← RingHom.mem_ker,
      AlgHom.toRingHom_eq_coe, TauCeti.ker_laurentEval (1 : Rˣ), Units.val_one, _root_.map_one,
      Ideal.mem_span_singleton] at hf
    obtain ⟨q, hq⟩ := hf
    have hY : f - C (evalYOne f) ∈ Ideal.span ({varX R - 1, varY R - 1} :
        Set (BivariateLaurent R)) := by
      refine Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ rfl)) ?_
      rw [← ker_evalYOne, RingHom.mem_ker, _root_.map_sub, evalYOne_C, sub_self]
    have hX : C (evalYOne f) ∈ Ideal.span ({varX R - 1, varY R - 1} :
        Set (BivariateLaurent R)) := by
      rw [hq, _root_.map_mul, _root_.map_sub, _root_.map_one, ← varX_def]
      exact Ideal.mul_mem_right (C q) _ (Ideal.subset_span (Set.mem_insert _ _))
    simpa only [sub_add_cancel] using add_mem hY hX
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hxY
    · exact evalOneOne_sub_one_X
    · rw [Set.mem_singleton_iff.mp hxY]
      exact evalOneOne_sub_one_Y

/-- `evalOneOne` is surjective onto `R`. -/
theorem evalOneOne_surjective : Function.Surjective (evalOneOne (S := R)) :=
  fun r ↦ ⟨bivariateC r, evalOneOne_bivariateC r⟩

/-- Quotienting `BivariateLaurent R` by `(varX R - 1, varY R - 1)` recovers `R`. -/
noncomputable def quotientSpanVarSubOneEquiv :
    (BivariateLaurent R ⧸
      Ideal.span ({varX R - 1, varY R - 1} : Set (BivariateLaurent R))) ≃+* R :=
  (Ideal.quotEquivOfEq (ker_evalOneOne (R := R)).symm).trans
    (RingHom.quotientKerEquivOfSurjective evalOneOne_surjective)

@[simp, grind =]
theorem quotientSpanVarSubOneEquiv_mk (f : BivariateLaurent R) :
    quotientSpanVarSubOneEquiv (Ideal.Quotient.mk _ f) = evalOneOne f := by rfl

end AugmentationKernels

section PrimalityAndNonBezout

/-- Over any nontrivial commutative ring `R`, `varY R - 1` does not divide `varX R - 1`. -/
theorem not_varY_sub_one_dvd_varX_sub_one {R : Type*} [CommRing R] [Nontrivial R] :
    ¬ (varY R - 1 : BivariateLaurent R) ∣ (varX R - 1) := by
  intro hdvd
  have hev := map_dvd (evalYOne (R := R)) hdvd
  rw [_root_.map_sub, _root_.map_sub, evalYOne_varY, evalYOne_varX, _root_.map_one,
    sub_self, zero_dvd_iff, ← T_zero] at hev
  exact T_sub_T_ne_zero (by decide : (1 : ℤ) ≠ 0) hev

/-- Over any nontrivial commutative ring `R`, `varX R - 1` does not divide `varY R - 1`. -/
theorem not_varX_sub_one_dvd_varY_sub_one {R : Type*} [CommRing R] [Nontrivial R] :
    ¬ (varX R - 1 : BivariateLaurent R) ∣ (varY R - 1) := by
  intro hdvd
  have hswap := map_dvd (swapXY (S := R)) hdvd
  rw [_root_.map_sub, _root_.map_sub, swapXY_varX, swapXY_varY, _root_.map_one] at hswap
  exact not_varY_sub_one_dvd_varX_sub_one hswap

section Domain

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Over an integral domain `R`, `varY R - 1` is prime in `BivariateLaurent R`. -/
theorem prime_varY_sub_one : Prime (varY R - 1 : BivariateLaurent R) := by
  have hne : (varY R - 1 : BivariateLaurent R) ≠ 0 := by
    rw [varY_def, ← T_zero]
    exact T_sub_T_ne_zero (by decide : (1 : ℤ) ≠ 0)
  have hdom : IsDomain
      (BivariateLaurent R ⧸ Ideal.span ({varY R - 1} : Set (BivariateLaurent R))) :=
    (quotientSpanVarYSubOneEquiv (R := R)).toMulEquiv.isDomain R[T;T⁻¹]
  exact (Ideal.span_singleton_prime hne).mp ((Ideal.Quotient.isDomain_iff_prime _).mp hdom)

/-- Over an integral domain `R`, `varX R - 1` is prime in `BivariateLaurent R`. -/
theorem prime_varX_sub_one : Prime (varX R - 1 : BivariateLaurent R) := by
  have himg : swapXY (varY R - 1 : BivariateLaurent R) = varX R - 1 := by
    rw [_root_.map_sub, swapXY_varY, _root_.map_one]
  rw [← himg]
  exact (MulEquiv.prime_iff (swapXY (S := R)).toRingEquiv.toMulEquiv).mpr prime_varY_sub_one

/-- Over an integral domain `R`, `Ideal.span {varX R - 1, varY R - 1}` is not principal. -/
theorem not_isPrincipal_span_varX_varY_sub_one :
    ¬ (Ideal.span ({varX R - 1, varY R - 1} : Set (BivariateLaurent R))).IsPrincipal := by
  rintro ⟨⟨d, hd⟩⟩
  rw [Ideal.submodule_span_eq] at hd
  have hdX : d ∣ varX R - 1 :=
    Ideal.mem_span_singleton.mp (hd ▸ Ideal.subset_span (Set.mem_insert _ _))
  have hdY : d ∣ varY R - 1 :=
    Ideal.mem_span_singleton.mp (hd ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  obtain ⟨c, hc⟩ := hdX
  rcases prime_varX_sub_one.irreducible.isUnit_or_isUnit hc with hud | huc
  · have htop : Ideal.span ({varX R - 1, varY R - 1} : Set (BivariateLaurent R)) = ⊤ :=
      hd.trans (Ideal.span_singleton_eq_top.mpr hud)
    have hmem : (1 : BivariateLaurent R) ∈ RingHom.ker (evalOneOne (S := R)) := by
      rw [ker_evalOneOne, htop]
      exact Submodule.mem_top
    rw [RingHom.mem_ker, _root_.map_one] at hmem
    exact one_ne_zero hmem
  · obtain ⟨u, rfl⟩ := huc
    have hXd : varX R - 1 ∣ d := ⟨↑u⁻¹, by rw [hc, mul_assoc, Units.mul_inv, mul_one]⟩
    exact not_varX_sub_one_dvd_varY_sub_one (dvd_trans hXd hdY)

/-- Over any integral domain `R`, `BivariateLaurent R` is not a Bézout ring. -/
theorem not_isBezout_bivariateLaurent : ¬ IsBezout (BivariateLaurent R) := fun hB ↦
  not_isPrincipal_span_varX_varY_sub_one
    ((IsBezout.iff_span_pair_isPrincipal.mp hB) (varX R - 1) (varY R - 1))

end Domain

/-- For any commutative ring `R`, `BivariateLaurent R` is a `UniqueFactorizationMonoid` iff `R` is.
-/
theorem bivariateLaurent_uniqueFactorizationMonoid_iff {R : Type*} [CommRing R] :
    UniqueFactorizationMonoid (BivariateLaurent R) ↔ UniqueFactorizationMonoid R :=
  PaperLib.LaurentPolynomial.uniqueFactorizationMonoid_iff.trans
    PaperLib.LaurentPolynomial.uniqueFactorizationMonoid_iff

end PrimalityAndNonBezout

/-! ### 3. Scalar divisibility, DVR uniformizer primality, and determinant obstructions -/

section ScalarAndDVRIdeals

/-- A scalar `bivariateC r` divides `f : BivariateLaurent R` iff `r` divides every coefficient
`(f.coeff j).coeff i`. -/
theorem bivariateC_dvd_iff {R : Type*} [CommSemiring R] {r : R} {f : BivariateLaurent R} :
    bivariateC r ∣ f ↔ ∀ i j : ℤ, r ∣ (f.coeff j).coeff i := by
  refine ⟨?_, fun hdvd ↦ ?_⟩
  · rintro ⟨g, rfl⟩ i j
    rw [bivariateC_apply, coeff_C_mul, coeff_C_mul]
    exact dvd_mul_right r _
  · have hinner (j : ℤ) : C r ∣ f.coeff j := by
      rw [eq_sum_support_C_mul_T (f.coeff j)]
      exact Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_left (map_dvd C (hdvd i j)) (T i)
    rw [eq_sum_support_C_mul_T f]
    exact Finset.dvd_sum fun j _ ↦ by
      rw [bivariateC_apply]
      exact dvd_mul_of_dvd_left (map_dvd C (hinner j)) (T j)

/-- Kernel of the reduction map `BivariateLaurent R →+* BivariateLaurent (R ⧸ (r))`. -/
theorem ker_bivariateMap_quotientMk_span_singleton {R : Type*} [CommRing R] (r : R) :
    RingHom.ker (bivariateMap (Ideal.Quotient.mk (Ideal.span ({r} : Set R)))) =
      Ideal.span {bivariateC r} := by
  ext f
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, bivariateC_dvd_iff]
  refine ⟨fun h0 i j ↦ ?_, fun hdvd ↦ ?_⟩
  · have hij := congrArg (fun p ↦ p.coeff i) (congrArg (fun q ↦ q.coeff j) h0)
    simp only [coeff_coeff_bivariateMap, AddMonoidAlgebra.coeff_zero, FunLike.coe_zero,
      Pi.zero_apply] at hij
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hij)
  · ext j i
    simp only [coeff_coeff_bivariateMap, AddMonoidAlgebra.coeff_zero, FunLike.coe_zero,
      Pi.zero_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hdvd i j))

/-- Quotienting `BivariateLaurent R` by `(bivariateC r)` is isomorphic to
`BivariateLaurent (R ⧸ (r))`. -/
noncomputable def quotientSpanBivariateCEquiv {R : Type*} [CommRing R] (r : R) :
    (BivariateLaurent R ⧸ Ideal.span ({bivariateC r} : Set (BivariateLaurent R))) ≃+*
      BivariateLaurent (R ⧸ Ideal.span ({r} : Set R)) :=
  (Ideal.quotEquivOfEq (ker_bivariateMap_quotientMk_span_singleton r).symm).trans
    (RingHom.quotientKerEquivOfSurjective (bivariateMap_surjective Ideal.Quotient.mk_surjective))

@[simp, grind =]
theorem quotientSpanBivariateCEquiv_mk {R : Type*} [CommRing R] (r : R)
    (f : BivariateLaurent R) :
    quotientSpanBivariateCEquiv r (Ideal.Quotient.mk _ f) =
      bivariateMap (Ideal.Quotient.mk (Ideal.span ({r} : Set R))) f := by rfl

/-- Over any commutative ring `R`, every prime `p : R` remains prime as `bivariateC p`. -/
theorem prime_bivariateC_of_prime {R : Type*} [CommRing R] {p : R} (hp : Prime p) :
    Prime (bivariateC p) := by
  have hne : (bivariateC p : BivariateLaurent R) ≠ 0 :=
    (_root_.map_ne_zero_iff bivariateC bivariateC_injective).mpr hp.ne_zero
  have hdomR : IsDomain (R ⧸ Ideal.span ({p} : Set R)) :=
    (Ideal.Quotient.isDomain_iff_prime _).mpr ((Ideal.span_singleton_prime hp.ne_zero).mpr hp)
  have hdomQ : IsDomain
      (BivariateLaurent R ⧸ Ideal.span ({bivariateC p} : Set (BivariateLaurent R))) :=
    (quotientSpanBivariateCEquiv p).toMulEquiv.isDomain _
  exact (Ideal.span_singleton_prime hne).mp ((Ideal.Quotient.isDomain_iff_prime _).mp hdomQ)

/-- Every element of `Ideal.span {bivariateC r, varX R - 1, varY R - 1}` evaluates under
`evalOneOne` into `Ideal.span {r}`. -/
theorem evalOneOne_mem_span_of_mem_span_triple {R : Type*} [CommRing R] {r : R}
    {c : BivariateLaurent R}
    (hc : c ∈ Ideal.span ({bivariateC r, varX R - 1, varY R - 1} :
      Set (BivariateLaurent R))) : evalOneOne c ∈ Ideal.span ({r} : Set R) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hc
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx'
    · rw [evalOneOne_bivariateC]
      exact Ideal.subset_span (Set.mem_singleton r)
    · rcases Set.mem_insert_iff.mp hx' with rfl | hxY
      · rw [evalOneOne_sub_one_X]
        exact zero_mem _
      · rw [Set.mem_singleton_iff.mp hxY, evalOneOne_sub_one_Y]
        exact zero_mem _
  · rw [_root_.map_zero]
    exact zero_mem _
  · intro x y _ _ hx hy
    rw [_root_.map_add]
    exact add_mem hx hy
  · intro a x _ hx
    rw [smul_eq_mul, _root_.map_mul]
    exact Ideal.mul_mem_left _ (evalOneOne a) hx

/-- For any `c₁₁, c₁₂, c₂₁, c₂₂` in `Ideal.span {bivariateC π, varX A - 1, varY A - 1}`,
`evalOneOne (c₁₁ * c₂₂ - c₁₂ * c₂₁) ∈ Ideal.span {π ^ 2}`. -/
theorem evalOneOne_mem_pow_two_of_mem_span_triple {A : Type*} [CommRing A] {π : A}
    {c₁₁ c₁₂ c₂₁ c₂₂ : BivariateLaurent A}
    (h₁₁ : c₁₁ ∈ Ideal.span ({bivariateC π, varX A - 1, varY A - 1} :
      Set (BivariateLaurent A)))
    (h₁₂ : c₁₂ ∈ Ideal.span ({bivariateC π, varX A - 1, varY A - 1} :
      Set (BivariateLaurent A)))
    (h₂₁ : c₂₁ ∈ Ideal.span ({bivariateC π, varX A - 1, varY A - 1} :
      Set (BivariateLaurent A)))
    (h₂₂ : c₂₂ ∈ Ideal.span ({bivariateC π, varX A - 1, varY A - 1} :
      Set (BivariateLaurent A))) :
    evalOneOne (c₁₁ * c₂₂ - c₁₂ * c₂₁) ∈ Ideal.span ({π ^ 2} : Set A) := by
  obtain ⟨a₁₁, ha₁₁⟩ := Ideal.mem_span_singleton.mp (evalOneOne_mem_span_of_mem_span_triple h₁₁)
  obtain ⟨a₁₂, ha₁₂⟩ := Ideal.mem_span_singleton.mp (evalOneOne_mem_span_of_mem_span_triple h₁₂)
  obtain ⟨a₂₁, ha₂₁⟩ := Ideal.mem_span_singleton.mp (evalOneOne_mem_span_of_mem_span_triple h₂₁)
  obtain ⟨a₂₂, ha₂₂⟩ := Ideal.mem_span_singleton.mp (evalOneOne_mem_span_of_mem_span_triple h₂₂)
  refine Ideal.mem_span_singleton.mpr ⟨a₁₁ * a₂₂ - a₁₂ * a₂₁, ?_⟩
  rw [_root_.map_sub, _root_.map_mul, _root_.map_mul, ha₁₁, ha₁₂, ha₂₁, ha₂₂]
  ring

/-- Over an integral domain `A`, if `π : A` is irreducible and `c₁₁, c₁₂, c₂₁, c₂₂` belong to
`Ideal.span {bivariateC π, varX A - 1, varY A - 1}`, then
`c₁₁ * c₂₂ - c₁₂ * c₂₁ ≠ bivariateC π`. -/
theorem det_ne_bivariateC_of_mem_maximal_span {A : Type*} [CommRing A] [IsDomain A] {π : A}
    (hπ : Irreducible π) {c₁₁ c₁₂ c₂₁ c₂₂ : BivariateLaurent A}
    (h₁₁ : c₁₁ ∈ Ideal.span ({bivariateC π, varX A - 1, varY A - 1} :
      Set (BivariateLaurent A)))
    (h₁₂ : c₁₂ ∈ Ideal.span ({bivariateC π, varX A - 1, varY A - 1} :
      Set (BivariateLaurent A)))
    (h₂₁ : c₂₁ ∈ Ideal.span ({bivariateC π, varX A - 1, varY A - 1} :
      Set (BivariateLaurent A)))
    (h₂₂ : c₂₂ ∈ Ideal.span ({bivariateC π, varX A - 1, varY A - 1} :
      Set (BivariateLaurent A))) : c₁₁ * c₂₂ - c₁₂ * c₂₁ ≠ bivariateC π := by
  intro heq
  have hmem := evalOneOne_mem_pow_two_of_mem_span_triple h₁₁ h₁₂ h₂₁ h₂₂
  rw [heq, evalOneOne_bivariateC, Ideal.mem_span_singleton] at hmem
  obtain ⟨q, hq⟩ := hmem
  have hmul : π * 1 = π * (π * q) := by linear_combination hq
  exact hπ.not_isUnit (isUnit_iff_exists_inv.mpr ⟨q, (mul_left_cancel₀ hπ.ne_zero hmul).symm⟩)

section DVR

variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]

/-- Over a DVR `A`, any uniformizer `π` (`Irreducible π`) embeds as a prime `bivariateC π`. -/
theorem prime_bivariateC_of_irreducible {π : A} (hπ : Irreducible π) : Prime (bivariateC π) :=
  prime_bivariateC_of_prime hπ.prime

/-- Over a DVR `A` with uniformizer `π` (`Irreducible π`),
`⨅ n : ℕ, Ideal.span {bivariateC π ^ n} = ⊥` in `BivariateLaurent A`. -/
theorem iInf_pow_bivariateC_span_eq_bot {π : A} (hπ : Irreducible π) :
    (⨅ n : ℕ, Ideal.span ({bivariateC π ^ n} : Set (BivariateLaurent A))) = ⊥ := by
  ext f
  rw [Ideal.mem_iInf, Ideal.mem_bot]
  refine ⟨fun hf ↦ ?_, fun hf n ↦ hf ▸ zero_mem _⟩
  ext j i
  simp only [AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply]
  rw [← IsDiscreteValuationRing.addVal_eq_top_iff (R := A), ENat.eq_top_iff_forall_ge]
  intro n
  have hmem := hf n
  rw [← _root_.map_pow, Ideal.mem_span_singleton, bivariateC_dvd_iff] at hmem
  have hdvd : π ^ n ∣ (f.coeff j).coeff i := hmem i j
  rwa [← IsDiscreteValuationRing.addVal_le_iff_dvd, hπ.addVal_pow] at hdvd

end DVR

end ScalarAndDVRIdeals

/-! ### 4. Bivariate Gauss valuation and fraction-field extension -/

section BivariateGaussValuation

variable {R Γ₀ : Type*} [CommRing R] [LinearOrderedCommGroupWithZero Γ₀]

/-- The bivariate Laurent Gauss valuation on `BivariateLaurent R`, defined by iterating
`LaurentPolynomial.gaussValuation`. -/
noncomputable def bivariateGaussValuation (v : Valuation R Γ₀) :
    Valuation (BivariateLaurent R) Γ₀ :=
  gaussValuation (gaussValuation v)

/-- Definitional unfolding of `PaperLib.LaurentPolynomial.bivariateGaussValuation`. -/
theorem bivariateGaussValuation_def (v : Valuation R Γ₀) :
    bivariateGaussValuation v = gaussValuation (gaussValuation v) := by rfl

/-- `bivariateGaussValuation v f ≤ γ` iff `v ((f.coeff j).coeff i) ≤ γ` for all `i, j : ℤ`. -/
theorem bivariateGaussValuation_le_iff {v : Valuation R Γ₀} {f : BivariateLaurent R} {γ : Γ₀} :
    bivariateGaussValuation v f ≤ γ ↔ ∀ i j : ℤ, v ((f.coeff j).coeff i) ≤ γ := by
  rw [bivariateGaussValuation_def, gaussValuation_le_iff]
  simp_rw [gaussValuation_le_iff]
  exact forall_comm

/-- Every coefficient valuation `v ((f.coeff j).coeff i)` is at most
`bivariateGaussValuation v f`. -/
theorem coeff_coeff_le_bivariateGaussValuation (v : Valuation R Γ₀) (f : BivariateLaurent R)
    (i j : ℤ) : v ((f.coeff j).coeff i) ≤ bivariateGaussValuation v f :=
  bivariateGaussValuation_le_iff.mp le_rfl i j

@[simp, grind =]
theorem bivariateGaussValuation_C (v : Valuation R Γ₀) (p : R[T;T⁻¹]) :
    bivariateGaussValuation v (C p) = gaussValuation v p := by
  rw [bivariateGaussValuation_def, gaussValuation_C]

@[simp, grind =]
theorem bivariateGaussValuation_T (v : Valuation R Γ₀) (n : ℤ) :
    bivariateGaussValuation v (T n) = 1 := by
  rw [bivariateGaussValuation_def, gaussValuation_T]

@[simp, grind =]
theorem bivariateGaussValuation_bivariateC (v : Valuation R Γ₀) (r : R) :
    bivariateGaussValuation v (bivariateC r) = v r := by
  rw [bivariateC_apply, bivariateGaussValuation_C, gaussValuation_C]

@[simp, grind =]
theorem bivariateGaussValuation_varX (v : Valuation R Γ₀) :
    bivariateGaussValuation v (varX R) = 1 := by
  rw [varX_def, bivariateGaussValuation_C, gaussValuation_T]

@[simp, grind =]
theorem bivariateGaussValuation_varY (v : Valuation R Γ₀) :
    bivariateGaussValuation v (varY R) = 1 := by
  rw [varY_def, bivariateGaussValuation_T]

@[simp, grind =]
theorem bivariateGaussValuation_swapXY (v : Valuation R Γ₀) (f : BivariateLaurent R) :
    bivariateGaussValuation v (swapXY f) = bivariateGaussValuation v f := by
  refine le_antisymm (bivariateGaussValuation_le_iff.mpr fun i j ↦ ?_)
    (bivariateGaussValuation_le_iff.mpr fun i j ↦ ?_)
  · rw [coeff_coeff_swapXY]
    exact coeff_coeff_le_bivariateGaussValuation v f j i
  · have hle := coeff_coeff_le_bivariateGaussValuation v (swapXY f) j i
    rwa [coeff_coeff_swapXY] at hle

/-- `varY R - 1` has Gauss valuation `1` for every valuation `v : Valuation R Γ₀`. -/
@[simp, grind =]
theorem bivariateGaussValuation_varY_sub_one (v : Valuation R Γ₀) :
    bivariateGaussValuation v (varY R - 1) = 1 := by
  refine le_antisymm (((bivariateGaussValuation v).map_sub (varY R) 1).trans (by simp)) ?_
  have hcoeff : (((varY R - 1 : BivariateLaurent R).coeff 1).coeff 0) = 1 := by
    rw [varY_def, AddMonoidAlgebra.coeff_sub, sub_apply, T_apply, coeff_one]
    simp
  have hle := coeff_coeff_le_bivariateGaussValuation v (varY R - 1) 0 1
  rwa [hcoeff, Valuation.map_one] at hle

/-- `varX R - 1` has Gauss valuation `1` for every valuation `v : Valuation R Γ₀`. -/
@[simp, grind =]
theorem bivariateGaussValuation_varX_sub_one (v : Valuation R Γ₀) :
    bivariateGaussValuation v (varX R - 1) = 1 := by
  have himg : swapXY (varY R - 1 : BivariateLaurent R) = varX R - 1 := by
    rw [_root_.map_sub, swapXY_varY, _root_.map_one]
  rw [← himg, bivariateGaussValuation_swapXY, bivariateGaussValuation_varY_sub_one]

/-- If `v` vanishes only at `0`, then `bivariateGaussValuation v` vanishes only at `0`. -/
theorem bivariateGaussValuation_eq_zero_iff {v : Valuation R Γ₀} (hv : ∀ r : R, v r = 0 → r = 0)
    {f : BivariateLaurent R} : bivariateGaussValuation v f = 0 ↔ f = 0 := by
  rw [bivariateGaussValuation_def]
  exact gaussValuation_eq_zero_iff fun p hp ↦ (gaussValuation_eq_zero_iff hv).mp hp

/-- If `v.supp = ⊥`, then `(bivariateGaussValuation v).supp = ⊥`. -/
theorem bivariateGaussValuation_supp_eq_bot {v : Valuation R Γ₀} (hv : v.supp = ⊥) :
    (bivariateGaussValuation v).supp = ⊥ := by
  rw [bivariateGaussValuation_def]
  exact gaussValuation_supp_eq_bot (gaussValuation_supp_eq_bot hv)

/-- Surjectivity of `v` implies surjectivity of `bivariateGaussValuation v`. -/
theorem bivariateGaussValuation_surjective {v : Valuation R Γ₀} (hv : Function.Surjective v) :
    Function.Surjective (bivariateGaussValuation v) := by
  rw [bivariateGaussValuation_def]
  exact gaussValuation_surjective (gaussValuation_surjective hv)

end BivariateGaussValuation

section DVRBivariateGaussValuation

variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  {F : Type*} [Field F] [Algebra A F] [IsFractionRing A F]

/-- Over the fraction field `F` of a DVR `A`, `f : BivariateLaurent F` has bivariate Gauss
valuation at most `1` iff `f ∈ (bivariateMap (algebraMap A F)).range`. -/
theorem bivariateGaussValuation_le_one_iff_mem_bivariateMap (f : BivariateLaurent F) :
    bivariateGaussValuation ((IsDiscreteValuationRing.maximalIdeal A).valuation F) f ≤ 1 ↔
      f ∈ (bivariateMap (algebraMap A F)).range := by
  rw [bivariateGaussValuation_le_iff, mem_range_bivariateMap_iff]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦
    ⟨fun h ↦ IsDiscreteValuationRing.exists_lift_of_le_one h, ?_⟩
  rintro ⟨a, ha⟩
  rw [← ha]
  exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ a

/-- Over a DVR `A` with fraction field `F` and any `π : A`,
`bivariateGaussValuation v (bivariateMap (algebraMap A F) f) ≤ v (algebraMap A F π)` iff
`bivariateC π ∣ f`. -/
theorem bivariateGaussValuation_bivariateMap_le_pi_iff_dvd (π : A) (f : BivariateLaurent A) :
    bivariateGaussValuation ((IsDiscreteValuationRing.maximalIdeal A).valuation F)
        (bivariateMap (algebraMap A F) f) ≤
      (IsDiscreteValuationRing.maximalIdeal A).valuation F (algebraMap A F π) ↔
      bivariateC π ∣ f := by
  rw [bivariateGaussValuation_le_iff, bivariateC_dvd_iff]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
  rw [coeff_coeff_bivariateMap, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    TauCeti.IsDiscreteValuationRing.intValuation_le_intValuation_iff_dvd]

/-- Ideal-membership reformulation of `bivariateGaussValuation_bivariateMap_le_pi_iff_dvd`. -/
theorem bivariateGaussValuation_bivariateMap_le_pi_iff_mem_span (π : A)
    (f : BivariateLaurent A) :
    bivariateGaussValuation ((IsDiscreteValuationRing.maximalIdeal A).valuation F)
        (bivariateMap (algebraMap A F) f) ≤
      (IsDiscreteValuationRing.maximalIdeal A).valuation F (algebraMap A F π) ↔
      f ∈ Ideal.span {bivariateC π} := by
  rw [bivariateGaussValuation_bivariateMap_le_pi_iff_dvd π f, Ideal.mem_span_singleton]

end DVRBivariateGaussValuation

section BivariateFracGaussValuation

variable {R Γ₀ : Type*} [CommRing R] [IsDomain R] [LinearOrderedCommGroupWithZero Γ₀]

/-- Canonical extension of `bivariateGaussValuation v` from `BivariateLaurent R` (over an integral
domain `R` with `v.supp = ⊥`) to a fraction field `K` of `BivariateLaurent R`. -/
noncomputable def bivariateFracGaussValuation (v : Valuation R Γ₀) (hv : v.supp = ⊥)
    (K : Type*) [Field K] [Algebra (BivariateLaurent R) K]
    [IsFractionRing (BivariateLaurent R) K] : Valuation K Γ₀ :=
  fracGaussValuation (gaussValuation v) (gaussValuation_supp_eq_bot hv) K

section ExplicitVal

variable (v : Valuation R Γ₀) (hv : v.supp = ⊥)
  (K : Type*) [Field K] [Algebra (BivariateLaurent R) K] [IsFractionRing (BivariateLaurent R) K]

/-- Definitional unfolding of `PaperLib.LaurentPolynomial.bivariateFracGaussValuation`. -/
theorem bivariateFracGaussValuation_def :
    bivariateFracGaussValuation v hv K =
      fracGaussValuation (gaussValuation v) (gaussValuation_supp_eq_bot hv) K := by rfl

@[simp, grind =]
theorem bivariateFracGaussValuation_algebraMap (f : BivariateLaurent R) :
    bivariateFracGaussValuation v hv K (algebraMap (BivariateLaurent R) K f) =
      bivariateGaussValuation v f := by
  rw [bivariateFracGaussValuation_def, fracGaussValuation_algebraMap, bivariateGaussValuation_def]

@[grind =]
theorem bivariateFracGaussValuation_mk'
    (f : BivariateLaurent R) (g : nonZeroDivisors (BivariateLaurent R)) :
    bivariateFracGaussValuation v hv K (IsLocalization.mk' K f g) =
      bivariateGaussValuation v f * (bivariateGaussValuation v g)⁻¹ := by
  rw [bivariateFracGaussValuation_def, fracGaussValuation_mk', bivariateGaussValuation_def]

/-- `bivariateFracGaussValuation` evaluates to `v r` on scalar constants `bivariateC r`. -/
@[grind =]
theorem bivariateFracGaussValuation_bivariateC (r : R) :
    bivariateFracGaussValuation v hv K (algebraMap (BivariateLaurent R) K (bivariateC r)) =
      v r := by
  rw [bivariateFracGaussValuation_algebraMap, bivariateGaussValuation_bivariateC]

/-- `bivariateFracGaussValuation` evaluates to `1` on `varX R`. -/
@[grind =]
theorem bivariateFracGaussValuation_varX :
    bivariateFracGaussValuation v hv K (algebraMap (BivariateLaurent R) K (varX R)) = 1 := by
  rw [bivariateFracGaussValuation_algebraMap, bivariateGaussValuation_varX]

/-- `bivariateFracGaussValuation` evaluates to `1` on `varY R`. -/
@[grind =]
theorem bivariateFracGaussValuation_varY :
    bivariateFracGaussValuation v hv K (algebraMap (BivariateLaurent R) K (varY R)) = 1 := by
  rw [bivariateFracGaussValuation_algebraMap, bivariateGaussValuation_varY]

/-- `bivariateFracGaussValuation` evaluates to `1` on `varX R - 1`. -/
theorem bivariateFracGaussValuation_varX_sub_one :
    bivariateFracGaussValuation v hv K (algebraMap (BivariateLaurent R) K (varX R - 1)) = 1 := by
  rw [bivariateFracGaussValuation_algebraMap, bivariateGaussValuation_varX_sub_one]

/-- `bivariateFracGaussValuation` evaluates to `1` on `varY R - 1`. -/
theorem bivariateFracGaussValuation_varY_sub_one :
    bivariateFracGaussValuation v hv K (algebraMap (BivariateLaurent R) K (varY R - 1)) = 1 := by
  rw [bivariateFracGaussValuation_algebraMap, bivariateGaussValuation_varY_sub_one]

/-- `bivariateFracGaussValuation v hv K` vanishes only at `0`. -/
theorem bivariateFracGaussValuation_eq_zero_iff {x : K} :
    bivariateFracGaussValuation v hv K x = 0 ↔ x = 0 := by
  rw [bivariateFracGaussValuation_def]
  exact fracGaussValuation_eq_zero_iff (gaussValuation v) (gaussValuation_supp_eq_bot hv) K

/-- `bivariateFracGaussValuation v hv K` has trivial support (`supp = ⊥`). -/
theorem bivariateFracGaussValuation_supp_eq_bot :
    (bivariateFracGaussValuation v hv K).supp = ⊥ := by
  rw [bivariateFracGaussValuation_def]
  exact fracGaussValuation_supp_eq_bot (gaussValuation v) (gaussValuation_supp_eq_bot hv) K

end ExplicitVal

/-- Surjectivity of `v` implies surjectivity of `bivariateFracGaussValuation v hv K`. -/
theorem bivariateFracGaussValuation_surjective {v : Valuation R Γ₀} (hv : v.supp = ⊥)
    (K : Type*) [Field K] [Algebra (BivariateLaurent R) K] [IsFractionRing (BivariateLaurent R) K]
    (hsurj : Function.Surjective v) : Function.Surjective (bivariateFracGaussValuation v hv K) := by
  rw [bivariateFracGaussValuation_def]
  exact fracGaussValuation_surjective (gaussValuation_supp_eq_bot hv) K
    (gaussValuation_surjective hsurj)

end BivariateFracGaussValuation

/-! ### 5. Discrete bivariate Gauss valuation rings and DVR intersections -/

section DiscreteBivariateFracGaussValuation

variable {R : Type*} [CommRing R] [IsDomain R] {v : Valuation R ℤᵐ⁰} (hv : v.supp = ⊥)
  (K : Type*) [Field K] [Algebra (BivariateLaurent R) K] [IsFractionRing (BivariateLaurent R) K]

/-- Surjective `ℤᵐ⁰`-valued `v` with `v.supp = ⊥` makes `bivariateFracGaussValuation v hv K`
rank-one discrete. -/
theorem bivariateFracGaussValuation_isRankOneDiscrete_of_surjective
    (hsurj : Function.Surjective v) :
    (bivariateFracGaussValuation v hv K).IsRankOneDiscrete := by
  rw [bivariateFracGaussValuation_def]
  exact fracGaussValuation_isRankOneDiscrete_of_surjective (gaussValuation_supp_eq_bot hv) K
    (gaussValuation_surjective hsurj)

/-- If `v r = WithZero.exp (-1)`, then `bivariateFracGaussValuation v hv K` is rank-one discrete. -/
theorem bivariateFracGaussValuation_isRankOneDiscrete_of_map_eq_exp_neg_one
    {r : R} (hr : v r = WithZero.exp (-1)) :
    (bivariateFracGaussValuation v hv K).IsRankOneDiscrete := by
  rw [bivariateFracGaussValuation_def]
  exact fracGaussValuation_isRankOneDiscrete_of_map_eq_exp_neg_one
    (gaussValuation_supp_eq_bot hv) K (r := C r) ((gaussValuation_C v r).trans hr)

/-- When `v : Valuation R ℤᵐ⁰` has `v.supp = ⊥` and is surjective onto `ℤᵐ⁰`, the valuation subring
of `bivariateFracGaussValuation v hv K` is a discrete valuation ring. -/
theorem bivariateFracGaussValuation_valuationSubring_isDiscreteValuationRing
    (hsurj : Function.Surjective v) :
    IsDiscreteValuationRing (bivariateFracGaussValuation v hv K).valuationSubring := by
  rw [bivariateFracGaussValuation_def]
  exact fracGaussValuation_valuationSubring_isDiscreteValuationRing
    (gaussValuation_supp_eq_bot hv) K (gaussValuation_surjective hsurj)

/-- If `v r = WithZero.exp (-1)`, then `algebraMap (BivariateLaurent R) K (bivariateC r)` is a
uniformizer for `bivariateFracGaussValuation v hv K`. -/
theorem bivariateFracGaussValuation_isUniformizer_of_map_eq_exp_neg_one
    {r : R} (hr : v r = WithZero.exp (-1))
    [(bivariateFracGaussValuation v hv K).IsRankOneDiscrete] :
    (bivariateFracGaussValuation v hv K).IsUniformizer
      (algebraMap (BivariateLaurent R) K (bivariateC r)) := by
  have hval :
      bivariateFracGaussValuation v hv K (algebraMap (BivariateLaurent R) K (bivariateC r)) =
        WithZero.exp (-1) := (bivariateFracGaussValuation_bivariateC v hv K r).trans hr
  have hsurj : Function.Surjective (bivariateFracGaussValuation v hv K) :=
    Valuation.surjective_of_map_eq_exp_neg_one (bivariateFracGaussValuation v hv K) hval
  rw [Valuation.IsUniformizer,
    Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective hsurj, Units.val_mk0, hval]

/-- If `v r = WithZero.exp (-1)`, then `algebraMap (BivariateLaurent R) K (bivariateC r)` generates
the maximal ideal of `(bivariateFracGaussValuation v hv K).valuationSubring`. -/
theorem maximalIdeal_valuationSubring_bivariateFracGaussValuation_eq_span
    {r : R} (hr : v r = WithZero.exp (-1)) :
    ∃ hmem : algebraMap (BivariateLaurent R) K (bivariateC r) ∈
        (bivariateFracGaussValuation v hv K).valuationSubring,
      IsLocalRing.maximalIdeal (bivariateFracGaussValuation v hv K).valuationSubring =
        Ideal.span {(⟨algebraMap (BivariateLaurent R) K (bivariateC r), hmem⟩ :
          (bivariateFracGaussValuation v hv K).valuationSubring)} := by
  rw [bivariateC_apply, bivariateFracGaussValuation_def]
  exact maximalIdeal_valuationSubring_fracGaussValuation_eq_span
    (gaussValuation_supp_eq_bot hv) K ((gaussValuation_C v r).trans hr)

end DiscreteBivariateFracGaussValuation

section DVRBivariateIntersections

variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  {F : Type*} [Field F] [Algebra A F] [IsFractionRing A F]
  (K : Type*) [Field K] [Algebra (BivariateLaurent F) K] [IsFractionRing (BivariateLaurent F) K]

/-- `f : BivariateLaurent F` maps into the bivariate Gauss valuation subring on `K` iff `f` lies in
`(bivariateMap (algebraMap A F)).range`. -/
theorem algebraMap_mem_valuationSubring_bivariateFracGaussValuation_iff (f : BivariateLaurent F) :
    algebraMap (BivariateLaurent F) K f ∈
        (bivariateFracGaussValuation ((IsDiscreteValuationRing.maximalIdeal A).valuation F)
          dvrValuation_supp_eq_bot K).valuationSubring ↔
      f ∈ (bivariateMap (algebraMap A F)).range := by
  rw [Valuation.mem_valuationSubring_iff, bivariateFracGaussValuation_algebraMap,
    bivariateGaussValuation_le_one_iff_mem_bivariateMap]

/-- Intersecting the bivariate Gauss valuation subring `O ⊆ K` with the image of
`BivariateLaurent F` in `K` recovers the image of `BivariateLaurent A`. -/
theorem valuationSubring_bivariateFracGaussValuation_inter_range :
    ((bivariateFracGaussValuation ((IsDiscreteValuationRing.maximalIdeal A).valuation F)
        dvrValuation_supp_eq_bot K).valuationSubring : Set K) ∩
      (algebraMap (BivariateLaurent F) K).range =
      Set.range (fun f : BivariateLaurent A ↦
        algebraMap (BivariateLaurent F) K (bivariateMap (algebraMap A F) f)) := by
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨hxO, f, rfl⟩
    obtain ⟨g, rfl⟩ := (algebraMap_mem_valuationSubring_bivariateFracGaussValuation_iff K f).mp hxO
    exact ⟨g, rfl⟩
  · rintro ⟨g, rfl⟩
    refine ⟨?_, bivariateMap (algebraMap A F) g, rfl⟩
    exact (algebraMap_mem_valuationSubring_bivariateFracGaussValuation_iff K
      (bivariateMap (algebraMap A F) g)).mpr ⟨g, rfl⟩

/-- For `f : BivariateLaurent A` and a uniformizer `π : A` (`Irreducible π`), the image of `f` in
`K` lies in `π O` iff `bivariateC π ∣ f` in `BivariateLaurent A`. -/
theorem pi_mul_valuationSubring_bivariate_inter_iff {π : A} (hπ : Irreducible π)
    (f : BivariateLaurent A) :
    algebraMap (BivariateLaurent F) K (bivariateMap (algebraMap A F) f) ∈
        (fun x : K ↦ algebraMap (BivariateLaurent F) K (bivariateC (algebraMap A F π)) * x) ''
          ((bivariateFracGaussValuation ((IsDiscreteValuationRing.maximalIdeal A).valuation F)
            dvrValuation_supp_eq_bot K).valuationSubring : Set K) ↔ bivariateC π ∣ f := by
  let v := (IsDiscreteValuationRing.maximalIdeal A).valuation F
  let w := bivariateFracGaussValuation v dvrValuation_supp_eq_bot K
  let πK := algebraMap (BivariateLaurent F) K (bivariateC (algebraMap A F π))
  have hπF : algebraMap A F π ≠ 0 :=
    (_root_.map_ne_zero_iff (algebraMap A F) (IsFractionRing.injective A F)).mpr hπ.ne_zero
  have hπC : (bivariateC (algebraMap A F π) : BivariateLaurent F) ≠ 0 :=
    (_root_.map_ne_zero_iff bivariateC bivariateC_injective).mpr hπF
  have hπK : πK ≠ 0 := (_root_.map_ne_zero_iff (algebraMap (BivariateLaurent F) K)
    (IsFractionRing.injective (BivariateLaurent F) K)).mpr hπC
  have hwπ : w πK = v (algebraMap A F π) :=
    bivariateFracGaussValuation_bivariateC v dvrValuation_supp_eq_bot K _
  have hwπ_pos : 0 < w πK := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff w).mpr hπK)
  rw [← bivariateGaussValuation_bivariateMap_le_pi_iff_dvd (F := F) π f]
  change algebraMap (BivariateLaurent F) K (bivariateMap (algebraMap A F) f) ∈
      (fun x : K ↦ πK * x) '' (w.valuationSubring : Set K) ↔
    bivariateGaussValuation v (bivariateMap (algebraMap A F) f) ≤ v (algebraMap A F π)
  refine ⟨?_, fun hle ↦ ?_⟩
  · rintro ⟨x, hxO, hx_eq⟩
    have hx_le : w x ≤ 1 := hxO
    have hval : w (algebraMap (BivariateLaurent F) K (bivariateMap (algebraMap A F) f)) ≤
        v (algebraMap A F π) := by
      rw [← hx_eq, Valuation.map_mul, hwπ]
      exact (mul_le_mul_right hx_le _).trans_eq (mul_one _)
    rwa [bivariateFracGaussValuation_algebraMap] at hval
  · refine ⟨algebraMap (BivariateLaurent F) K (bivariateMap (algebraMap A F) f) / πK, ?_,
      mul_div_cancel₀ _ hπK⟩
    rw [SetLike.mem_coe, Valuation.mem_valuationSubring_iff, map_div₀, div_le_one₀ hwπ_pos,
      bivariateFracGaussValuation_algebraMap, hwπ]
    exact hle

/-- Set-equality form of `pi_mul_valuationSubring_bivariate_inter_iff`: intersecting `π O` with the
image of `BivariateLaurent F` inside `K` yields the image of
`(bivariateC π) ⊆ BivariateLaurent A`. -/
theorem pi_mul_valuationSubring_bivariate_inter_range {π : A} (hπ : Irreducible π) :
    ((fun x : K ↦ algebraMap (BivariateLaurent F) K (bivariateC (algebraMap A F π)) * x) ''
        ((bivariateFracGaussValuation ((IsDiscreteValuationRing.maximalIdeal A).valuation F)
          dvrValuation_supp_eq_bot K).valuationSubring : Set K)) ∩
      (algebraMap (BivariateLaurent F) K).range =
      Set.range (fun g : BivariateLaurent A ↦
        algebraMap (BivariateLaurent F) K (bivariateMap (algebraMap A F) (bivariateC π * g))) := by
  let v := (IsDiscreteValuationRing.maximalIdeal A).valuation F
  let w := bivariateFracGaussValuation v dvrValuation_supp_eq_bot K
  let πK := algebraMap (BivariateLaurent F) K (bivariateC (algebraMap A F π))
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨x, hxO, rfl⟩, f, hf⟩
    have hπ_le : w πK ≤ 1 := by
      rw [bivariateFracGaussValuation_bivariateC]
      exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ π
    have hfO : algebraMap (BivariateLaurent F) K f ∈ w.valuationSubring := by
      rw [hf, Valuation.mem_valuationSubring_iff, Valuation.map_mul]
      exact mul_le_one hπ_le hxO
    obtain ⟨fA, rfl⟩ := (algebraMap_mem_valuationSubring_bivariateFracGaussValuation_iff K f).mp hfO
    have hmem : algebraMap (BivariateLaurent F) K (bivariateMap (algebraMap A F) fA) ∈
        (fun z : K ↦ πK * z) '' (w.valuationSubring : Set K) := ⟨x, hxO, hf.symm⟩
    obtain ⟨g, rfl⟩ := (pi_mul_valuationSubring_bivariate_inter_iff K hπ fA).mp hmem
    exact ⟨g, hf⟩
  · rintro ⟨g, rfl⟩
    refine ⟨?_, bivariateMap (algebraMap A F) (bivariateC π * g), rfl⟩
    exact (pi_mul_valuationSubring_bivariate_inter_iff K hπ (bivariateC π * g)).mpr ⟨g, rfl⟩

end DVRBivariateIntersections

/-! ### 6. Domain-authentic `p`-adic and `2`-adic bivariate Gauss valuation witnesses -/

section PadicBivariateWitnesses

/-- The `p`-adic bivariate Gauss valuation on `BivariateLaurent ℚ` (`[Fact p.Prime]`). -/
noncomputable def bivariatePadicGaussValuation (p : ℕ) [Fact p.Prime] :
    Valuation (BivariateLaurent ℚ) ℤᵐ⁰ :=
  bivariateGaussValuation (Rat.padicValuation p)

/-- Definitional unfolding of `PaperLib.LaurentPolynomial.bivariatePadicGaussValuation`. -/
theorem bivariatePadicGaussValuation_def (p : ℕ) [Fact p.Prime] :
    bivariatePadicGaussValuation p = bivariateGaussValuation (Rat.padicValuation p) := by rfl

/-- The `p`-adic bivariate Gauss valuation on `FractionRing (BivariateLaurent ℚ)`. -/
noncomputable def bivariatePadicFracGaussValuation (p : ℕ) [Fact p.Prime] :
    Valuation (FractionRing (BivariateLaurent ℚ)) ℤᵐ⁰ :=
  bivariateFracGaussValuation (Rat.padicValuation p) (padicValuation_supp_eq_bot p)
    (FractionRing (BivariateLaurent ℚ))

/-- Definitional unfolding of `PaperLib.LaurentPolynomial.bivariatePadicFracGaussValuation`. -/
theorem bivariatePadicFracGaussValuation_def (p : ℕ) [Fact p.Prime] :
    bivariatePadicFracGaussValuation p =
      bivariateFracGaussValuation (Rat.padicValuation p) (padicValuation_supp_eq_bot p)
        (FractionRing (BivariateLaurent ℚ)) := by rfl

@[simp, grind =]
theorem bivariatePadicGaussValuation_varX (p : ℕ) [Fact p.Prime] :
    bivariatePadicGaussValuation p (varX ℚ) = 1 := by
  rw [bivariatePadicGaussValuation_def, bivariateGaussValuation_varX]

@[simp, grind =]
theorem bivariatePadicGaussValuation_varY (p : ℕ) [Fact p.Prime] :
    bivariatePadicGaussValuation p (varY ℚ) = 1 := by
  rw [bivariatePadicGaussValuation_def, bivariateGaussValuation_varY]

@[simp, grind =]
theorem bivariatePadicGaussValuation_prime (p : ℕ) [Fact p.Prime] :
    bivariatePadicGaussValuation p (p : BivariateLaurent ℚ) = WithZero.exp (-1) := by
  rw [← map_natCast bivariateC p, bivariatePadicGaussValuation_def,
    bivariateGaussValuation_bivariateC, Rat.padicValuation_self]

@[simp, grind =]
theorem bivariatePadicFracGaussValuation_varX (p : ℕ) [Fact p.Prime] :
    bivariatePadicFracGaussValuation p
      (algebraMap (BivariateLaurent ℚ) (FractionRing (BivariateLaurent ℚ)) (varX ℚ)) = 1 := by
  rw [bivariatePadicFracGaussValuation_def, bivariateFracGaussValuation_varX]

@[simp, grind =]
theorem bivariatePadicFracGaussValuation_varY (p : ℕ) [Fact p.Prime] :
    bivariatePadicFracGaussValuation p
      (algebraMap (BivariateLaurent ℚ) (FractionRing (BivariateLaurent ℚ)) (varY ℚ)) = 1 := by
  rw [bivariatePadicFracGaussValuation_def, bivariateFracGaussValuation_varY]

@[simp, grind =]
theorem bivariatePadicFracGaussValuation_prime (p : ℕ) [Fact p.Prime] :
    bivariatePadicFracGaussValuation p (p : FractionRing (BivariateLaurent ℚ)) =
      WithZero.exp (-1) := by
  rw [← map_natCast (algebraMap (BivariateLaurent ℚ) (FractionRing (BivariateLaurent ℚ))) p,
    ← map_natCast (bivariateC : ℚ →+* BivariateLaurent ℚ) p,
    bivariatePadicFracGaussValuation_def, bivariateFracGaussValuation_bivariateC,
    Rat.padicValuation_self]

/-- The `p`-adic bivariate Gauss valuation on `FractionRing (BivariateLaurent ℚ)` is rank-one
discrete. -/
instance instIsRankOneDiscreteBivariatePadicFracGaussValuation (p : ℕ) [Fact p.Prime] :
    (bivariatePadicFracGaussValuation p).IsRankOneDiscrete := by
  rw [bivariatePadicFracGaussValuation_def]
  exact bivariateFracGaussValuation_isRankOneDiscrete_of_surjective (padicValuation_supp_eq_bot p)
    (FractionRing (BivariateLaurent ℚ)) (Rat.surjective_padicValuation p)

/-- The rational prime `p` is a uniformizer for `bivariatePadicFracGaussValuation p`. -/
theorem bivariatePadicFracGaussValuation_isUniformizer_prime (p : ℕ) [Fact p.Prime] :
    (bivariatePadicFracGaussValuation p).IsUniformizer
      (p : FractionRing (BivariateLaurent ℚ)) := by
  have hp : (p : FractionRing (BivariateLaurent ℚ)) =
      algebraMap (BivariateLaurent ℚ) (FractionRing (BivariateLaurent ℚ))
        (bivariateC (p : ℚ)) := by
    rw [map_natCast, map_natCast]
  let _ : (bivariateFracGaussValuation (Rat.padicValuation p) (padicValuation_supp_eq_bot p)
      (FractionRing (BivariateLaurent ℚ))).IsRankOneDiscrete :=
    bivariateFracGaussValuation_isRankOneDiscrete_of_surjective (padicValuation_supp_eq_bot p)
      (FractionRing (BivariateLaurent ℚ)) (Rat.surjective_padicValuation p)
  rw [hp]
  exact bivariateFracGaussValuation_isUniformizer_of_map_eq_exp_neg_one
    (padicValuation_supp_eq_bot p) (FractionRing (BivariateLaurent ℚ)) (Rat.padicValuation_self p)

/-- The valuation subring of `bivariatePadicFracGaussValuation p` on
`FractionRing (BivariateLaurent ℚ)` is a discrete valuation ring. -/
instance instIsDiscreteValuationRingBivariatePadicFracGaussValuation (p : ℕ) [Fact p.Prime] :
    IsDiscreteValuationRing (bivariatePadicFracGaussValuation p).valuationSubring := by
  rw [bivariatePadicFracGaussValuation_def]
  exact bivariateFracGaussValuation_valuationSubring_isDiscreteValuationRing
    (padicValuation_supp_eq_bot p) (FractionRing (BivariateLaurent ℚ))
    (Rat.surjective_padicValuation p)

/-- The `2`-adic bivariate Gauss valuation on `BivariateLaurent ℚ`. -/
noncomputable abbrev bivariateTwoAdicGaussValuation : Valuation (BivariateLaurent ℚ) ℤᵐ⁰ :=
  bivariatePadicGaussValuation 2

/-- Definitional unfolding of `PaperLib.LaurentPolynomial.bivariateTwoAdicGaussValuation`. -/
theorem bivariateTwoAdicGaussValuation_def :
    bivariateTwoAdicGaussValuation = bivariatePadicGaussValuation 2 := by rfl

/-- The `2`-adic bivariate Gauss valuation on `FractionRing (BivariateLaurent ℚ)`. -/
noncomputable abbrev bivariateTwoAdicFracGaussValuation :
    Valuation (FractionRing (BivariateLaurent ℚ)) ℤᵐ⁰ :=
  bivariatePadicFracGaussValuation 2

/-- Definitional unfolding of `PaperLib.LaurentPolynomial.bivariateTwoAdicFracGaussValuation`. -/
theorem bivariateTwoAdicFracGaussValuation_def :
    bivariateTwoAdicFracGaussValuation = bivariatePadicFracGaussValuation 2 := by rfl

/-- `bivariateTwoAdicGaussValuation` evaluates to `1` on `varX ℚ`. -/
theorem bivariateTwoAdicGaussValuation_varX :
    bivariateTwoAdicGaussValuation (varX ℚ) = 1 := by
  rw [bivariateTwoAdicGaussValuation_def, bivariatePadicGaussValuation_varX]

/-- `bivariateTwoAdicGaussValuation` evaluates to `1` on `varY ℚ`. -/
theorem bivariateTwoAdicGaussValuation_varY :
    bivariateTwoAdicGaussValuation (varY ℚ) = 1 := by
  rw [bivariateTwoAdicGaussValuation_def, bivariatePadicGaussValuation_varY]

/-- `bivariateTwoAdicGaussValuation` evaluates to `WithZero.exp (-1)` on `2`. -/
theorem bivariateTwoAdicGaussValuation_two :
    bivariateTwoAdicGaussValuation (2 : BivariateLaurent ℚ) = WithZero.exp (-1) := by
  rw [bivariateTwoAdicGaussValuation_def]
  simpa using bivariatePadicGaussValuation_prime 2

/-- `bivariateTwoAdicFracGaussValuation` evaluates to `1` on `varX ℚ`. -/
theorem bivariateTwoAdicFracGaussValuation_varX :
    bivariateTwoAdicFracGaussValuation
      (algebraMap (BivariateLaurent ℚ) (FractionRing (BivariateLaurent ℚ)) (varX ℚ)) = 1 := by
  rw [bivariateTwoAdicFracGaussValuation_def, bivariatePadicFracGaussValuation_varX]

/-- `bivariateTwoAdicFracGaussValuation` evaluates to `1` on `varY ℚ`. -/
theorem bivariateTwoAdicFracGaussValuation_varY :
    bivariateTwoAdicFracGaussValuation
      (algebraMap (BivariateLaurent ℚ) (FractionRing (BivariateLaurent ℚ)) (varY ℚ)) = 1 := by
  rw [bivariateTwoAdicFracGaussValuation_def, bivariatePadicFracGaussValuation_varY]

/-- `bivariateTwoAdicFracGaussValuation` evaluates to `WithZero.exp (-1)` on `2`. -/
theorem bivariateTwoAdicFracGaussValuation_two :
    bivariateTwoAdicFracGaussValuation (2 : FractionRing (BivariateLaurent ℚ)) =
      WithZero.exp (-1) := by
  rw [bivariateTwoAdicFracGaussValuation_def]
  simpa using bivariatePadicFracGaussValuation_prime 2

/-- `2` is a uniformizer for `bivariateTwoAdicFracGaussValuation` on
`FractionRing (BivariateLaurent ℚ)`. -/
theorem bivariateTwoAdicFracGaussValuation_isUniformizer_two :
    bivariateTwoAdicFracGaussValuation.IsUniformizer
      (2 : FractionRing (BivariateLaurent ℚ)) := by
  simpa using bivariatePadicFracGaussValuation_isUniformizer_prime 2

end PadicBivariateWitnesses

end PaperLib.LaurentPolynomial

end

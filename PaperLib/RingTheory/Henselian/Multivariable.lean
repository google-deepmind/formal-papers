module

public import Mathlib.RingTheory.Henselian
public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic
public import TauCeti.RingTheory.MvPolynomial.OrderAt
public import TauCeti.RingTheory.MvPolynomial.Rescale

import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.RingTheory.Henselian.Ideal
import TauCeti.RingTheory.Henselian.Section
import TauCeti.RingTheory.Smooth.Jacobian

/-!
# Multivariable Hensel–Newton Lifting over General Henselian Pairs

For an arbitrary Henselian pair `(R, I)`—without completeness, locality, or Noetherian hypotheses—
and any subideal `J ≤ I`, this module develops multivariate Taylor linearization and quadratic
rescaling, qualitative square and submersive rectangular multivariable Hensel lifting, quantitative
Cramer–Bourbaki multivariable Hensel–Newton lifting along a non-zero-divisor Jacobian determinant
`Δ`, `HenselianLocalRing` specializations, and concrete `ZMod 25` / `ZMod 8` witnesses.

## Main declarations

- `MvPolynomial.quadraticTaylorRemainder`, `MvPolynomial.rescaledQuadraticRemainder`,
  `MvPolynomial.eval_add_eq_eval_add_jacobiMatrixAt_add_quadraticTaylorRemainder`,
  `MvPolynomial.rescale_quadraticTaylorRemainder`,
  `MvPolynomial.eval_smul_quadraticTaylorRemainder`,
  `MvPolynomial.eval_zero_rescaledQuadraticRemainder`,
  `MvPolynomial.pderiv_eval_zero_rescaledQuadraticRemainder`.
- `TauCeti.HenselianRing.isUnit_det_jacobiMatrixAt`,
  `TauCeti.HenselianRing.existsUnique_mvPolynomial_eval_eq_zero`,
  `TauCeti.HenselianRing.mem_of_mvPolynomial_eval_eq_zero`,
  `TauCeti.HenselianRing.existsUnique_mvPolynomial_eval_eq_zero_of_le`,
  `TauCeti.HenselianRing.existsUnique_mvPolynomial_eval_eq_zero_of_injective`,
  `TauCeti.HenselianRing.mem_of_mvPolynomial_eval_eq_zero_of_injective`,
  `TauCeti.HenselianRing.existsUnique_mvPolynomial_eval_eq_zero_of_injective_of_le`,
  `TauCeti.HenselianLocalRing.existsUnique_mvPolynomial_eval_eq_zero_of_le`,
  `TauCeti.HenselianLocalRing.existsUnique_mvPolynomial_eval_eq_zero`,
  `TauCeti.HenselianLocalRing.existsUnique_mvPolynomial_eval_eq_zero_of_injective_of_le`,
  `TauCeti.HenselianLocalRing.existsUnique_mvPolynomial_eval_eq_zero_of_injective`.
- `TauCeti.HenselianRing.existsUnique_mvPolynomial_eval_eq_zero_of_det_mem_nonZeroDivisors`,
  `TauCeti.HenselianRing.mem_span_det_mul_of_mvPolynomial_eval_eq_zero`,
  `TauCeti.HenselianRing.existsUnique_mvPolynomial_eval_eq_zero_of_det_mem_nonZeroDivisors_of_le`,
  `TauCeti.HenselianLocalRing.existsUnique_mvPolynomial_eval_eq_zero_of_det_nonZeroDivisors_of_le`,
  `TauCeti.HenselianLocalRing.existsUnique_mvPolynomial_eval_eq_zero_of_det_mem_nonZeroDivisors`.
- `TauCeti.HenselianRing.henselianRing_zmod25_span_five`,
  `TauCeti.HenselianRing.coupledZMod25System`,
  `TauCeti.HenselianRing.existsUnique_coupledZMod25System_solution`,
  `TauCeti.HenselianRing.henselianRing_zmod8_span_two`,
  `TauCeti.HenselianRing.zmod8ZeroDivisorSystem`,
  `TauCeti.HenselianRing.not_unique_zmod8ZeroDivisorSystem`.
-/

@[expose] public section

/-! ### 1. Multivariate Taylor Linearization and Quadratic Rescaling -/

namespace MvPolynomial

open Matrix

section TaylorRemainder

variable {ι R : Type*} [CommRing R] [Fintype ι]

/-- The quadratic Taylor remainder `Q(Y)` of `p : MvPolynomial ι R` at `a₀ : ι → R`, obtained from
`taylor a₀ p` (`Y ↦ p(Y + a₀)`) by subtracting its constant and linear Taylor terms. -/
noncomputable def quadraticTaylorRemainder (a₀ : ι → R) (p : MvPolynomial ι R) :
    MvPolynomial ι R :=
  taylor a₀ p - C (eval a₀ p) - ∑ i, C (eval a₀ (pderiv i p)) * X i

/-- Defining formula for `MvPolynomial.quadraticTaylorRemainder`. -/
theorem quadraticTaylorRemainder_def (a₀ : ι → R) (p : MvPolynomial ι R) :
    quadraticTaylorRemainder a₀ p =
      taylor a₀ p - C (eval a₀ p) - ∑ i, C (eval a₀ (pderiv i p)) * X i := rfl

/-- The constant coefficient of `quadraticTaylorRemainder a₀ p` is `0`. -/
@[simp, grind =]
theorem constantCoeff_quadraticTaylorRemainder (a₀ : ι → R) (p : MvPolynomial ι R) :
    constantCoeff (quadraticTaylorRemainder a₀ p) = 0 := by simp [quadraticTaylorRemainder_def]

/-- The quadratic Taylor remainder vanishes at `0`. -/
@[grind =]
theorem eval_zero_quadraticTaylorRemainder (a₀ : ι → R) (p : MvPolynomial ι R) :
    eval 0 (quadraticTaylorRemainder a₀ p) = 0 := by simp

/-- The constant coefficient of every first partial derivative of `quadraticTaylorRemainder a₀ p`
is `0`. -/
@[simp, grind =]
theorem constantCoeff_pderiv_quadraticTaylorRemainder (a₀ : ι → R) (i : ι)
    (p : MvPolynomial ι R) :
    constantCoeff (pderiv i (quadraticTaylorRemainder a₀ p)) = 0 := by
  classical
  have hp : pderiv i (quadraticTaylorRemainder a₀ p) =
      taylor a₀ (pderiv i p) - C (eval a₀ (pderiv i p)) := by
    rw [quadraticTaylorRemainder_def, map_sub, map_sub, pderiv_taylor, pderiv_C, sub_zero,
      map_sum, Finset.sum_eq_single i]
    · simp [pderiv_X]
    · intro j _ hji
      simp [pderiv_X, Pi.single_eq_of_ne hji]
    · exact fun hi ↦ (hi (Finset.mem_univ i)).elim
  rw [hp]
  simp

/-- Every first partial derivative of `quadraticTaylorRemainder a₀ p` vanishes at `0`. -/
@[grind =]
theorem pderiv_eval_zero_quadraticTaylorRemainder (a₀ : ι → R) (i : ι) (p : MvPolynomial ι R) :
    eval 0 (pderiv i (quadraticTaylorRemainder a₀ p)) = 0 := by simp

/-- Multivariate Taylor expansion of `f : σ → MvPolynomial ι R` at `a₀ + y` into value at `a₀`,
Jacobian linear part `(TauCeti.jacobiMatrixAt f a₀ *ᵥ y) j`, and quadratic Taylor remainder. -/
theorem eval_add_eq_eval_add_jacobiMatrixAt_add_quadraticTaylorRemainder {σ : Type*}
    (f : σ → MvPolynomial ι R) (a₀ y : ι → R) (j : σ) :
    eval (a₀ + y) (f j) =
      eval a₀ (f j) + (TauCeti.jacobiMatrixAt f a₀ *ᵥ y) j +
        eval y (quadraticTaylorRemainder a₀ (f j)) := by
  have ht : eval y (taylor a₀ (f j)) = eval (a₀ + y) (f j) := by rw [eval_taylor, add_comm]
  have hq := congrArg (eval y) (quadraticTaylorRemainder_def a₀ (f j))
  simp only [map_sub, eval_C, eval_sum, map_mul, eval_X, ht] at hq
  have hm : (TauCeti.jacobiMatrixAt f a₀ *ᵥ y) j = ∑ i, eval a₀ (pderiv i (f j)) * y i := by
    simp [Matrix.mulVec, dotProduct]
  rw [hm]
  linear_combination -hq

/-- Homogeneous-component form of `quadraticTaylorRemainder a₀ p`. -/
theorem quadraticTaylorRemainder_eq_taylor_sub_homogeneousComponent
    (a₀ : ι → R) (p : MvPolynomial ι R) :
    quadraticTaylorRemainder a₀ p =
      taylor a₀ p - homogeneousComponent 0 (taylor a₀ p) -
        homogeneousComponent 1 (taylor a₀ p) := by
  rw [quadraticTaylorRemainder_def, homogeneousComponent_zero, ← constantCoeff_eq,
    constantCoeff_taylor, homogeneousComponent_one_taylor]
  simp [Algebra.smul_def]

/-- Every monomial of total degree `< 2` has zero coefficient in `quadraticTaylorRemainder a₀ p`. -/
theorem coeff_quadraticTaylorRemainder_eq_zero_of_lt {a₀ : ι → R} {p : MvPolynomial ι R}
    {d : ι →₀ ℕ} (hd : d.degree < 2) :
    (quadraticTaylorRemainder a₀ p).coeff d = 0 := by
  rw [quadraticTaylorRemainder_eq_taylor_sub_homogeneousComponent, AddMonoidAlgebra.coeff_sub,
    AddMonoidAlgebra.coeff_sub, sub_apply, sub_apply, coeff_homogeneousComponent,
    coeff_homogeneousComponent]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hd) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- For every multi-index `d` of total degree `≥ 2`, `(quadraticTaylorRemainder a₀ p).coeff d`
coincides with `(taylor a₀ p).coeff d`. -/
theorem coeff_quadraticTaylorRemainder_of_le {a₀ : ι → R} {p : MvPolynomial ι R}
    {d : ι →₀ ℕ} (hd : 2 ≤ d.degree) :
    (quadraticTaylorRemainder a₀ p).coeff d = (taylor a₀ p).coeff d := by
  rw [quadraticTaylorRemainder_eq_taylor_sub_homogeneousComponent, AddMonoidAlgebra.coeff_sub,
    AddMonoidAlgebra.coeff_sub, sub_apply, sub_apply, coeff_homogeneousComponent,
    coeff_homogeneousComponent]
  have h0 : d.degree ≠ 0 := by omega
  have h1 : d.degree ≠ 1 := by omega
  simp [h0, h1]

/-- The `Δ`-rescaled quadratic Taylor remainder `H(Z)` of `p` at `a₀`, scaling each degree-`d`
monomial (`d.degree ≥ 2`) of `quadraticTaylorRemainder a₀ p` by `Δ ^ (d.degree - 2)`. -/
noncomputable def rescaledQuadraticRemainder (a₀ : ι → R) (Δ : R) (p : MvPolynomial ι R) :
    MvPolynomial ι R :=
  ∑ d ∈ (quadraticTaylorRemainder a₀ p).support,
    monomial d (Δ ^ (d.degree - 2) * (quadraticTaylorRemainder a₀ p).coeff d)

/-- Defining sum over support for `MvPolynomial.rescaledQuadraticRemainder`. -/
theorem rescaledQuadraticRemainder_def (a₀ : ι → R) (Δ : R) (p : MvPolynomial ι R) :
    rescaledQuadraticRemainder a₀ Δ p =
      ∑ d ∈ (quadraticTaylorRemainder a₀ p).support,
        monomial d (Δ ^ (d.degree - 2) * (quadraticTaylorRemainder a₀ p).coeff d) := rfl

/-- Coefficient formula for `rescaledQuadraticRemainder a₀ Δ p` at a multi-index `d`. -/
@[simp, grind =]
theorem coeff_rescaledQuadraticRemainder (a₀ : ι → R) (Δ : R) (p : MvPolynomial ι R)
    (d : ι →₀ ℕ) :
    (rescaledQuadraticRemainder a₀ Δ p).coeff d =
      Δ ^ (d.degree - 2) * (quadraticTaylorRemainder a₀ p).coeff d := by
  classical
  rw [rescaledQuadraticRemainder_def, coeff_sum]
  by_cases hd : d ∈ (quadraticTaylorRemainder a₀ p).support
  · rw [Finset.sum_eq_single d]
    · simp
    · intro d' _ hd'
      simp [coeff_monomial, hd'.symm]
    · exact fun h ↦ (h hd).elim
  · rw [Finset.sum_eq_zero]
    · rw [notMem_support_iff.mp hd, mul_zero]
    · intro d' hd'
      have hne : d ≠ d' := fun h ↦ hd (h ▸ hd')
      simp [coeff_monomial, hne]

/-- Rescaling all variables by `Δ` factors `C (Δ ^ 2)` out of `quadraticTaylorRemainder a₀ p`. -/
@[simp, grind =]
theorem rescale_quadraticTaylorRemainder (a₀ : ι → R) (Δ : R) (p : MvPolynomial ι R) :
    rescale (Function.const ι Δ) (quadraticTaylorRemainder a₀ p) =
      C (Δ ^ 2) * rescaledQuadraticRemainder a₀ Δ p := by
  ext d
  rw [coeff_rescale, coeff_C_mul, coeff_rescaledQuadraticRemainder]
  by_cases hd : d.degree < 2
  · simp [coeff_quadraticTaylorRemainder_eq_zero_of_lt hd]
  · push Not at hd
    have hprod : (d.prod fun i k ↦ Function.const ι Δ i ^ k) = Δ ^ d.degree := by
      simp only [Function.const_apply, Finsupp.prod, Finset.prod_pow_eq_pow_sum]
      rfl
    rw [hprod, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hd]

/-- Evaluating `quadraticTaylorRemainder a₀ p` at `Δ • z` factors out `Δ ^ 2` against
`rescaledQuadraticRemainder a₀ Δ p`. -/
@[simp, grind =]
theorem eval_smul_quadraticTaylorRemainder (a₀ z : ι → R) (Δ : R) (p : MvPolynomial ι R) :
    eval (Δ • z) (quadraticTaylorRemainder a₀ p) =
      Δ ^ 2 * eval z (rescaledQuadraticRemainder a₀ Δ p) := by
  have h := congrArg (eval z) (rescale_quadraticTaylorRemainder a₀ Δ p)
  have hr : eval z (rescale (Function.const ι Δ) (quadraticTaylorRemainder a₀ p)) =
      eval (Δ • z) (quadraticTaylorRemainder a₀ p) := by
    simpa [aeval_eq_eval, Pi.smul_def] using
      aeval_rescale (S := R) (Function.const ι Δ) z (quadraticTaylorRemainder a₀ p)
  rw [hr, map_mul, eval_C] at h
  exact h

/-- The constant coefficient of `rescaledQuadraticRemainder a₀ Δ p` is `0`. -/
@[simp, grind =]
theorem constantCoeff_rescaledQuadraticRemainder (a₀ : ι → R) (Δ : R) (p : MvPolynomial ι R) :
    constantCoeff (rescaledQuadraticRemainder a₀ Δ p) = 0 := by
  rw [constantCoeff_eq, coeff_rescaledQuadraticRemainder,
    coeff_quadraticTaylorRemainder_eq_zero_of_lt (by simp), mul_zero]

/-- The `Δ`-rescaled quadratic Taylor remainder vanishes at `0`. -/
@[grind =]
theorem eval_zero_rescaledQuadraticRemainder (a₀ : ι → R) (Δ : R) (p : MvPolynomial ι R) :
    eval 0 (rescaledQuadraticRemainder a₀ Δ p) = 0 := by simp

/-- The constant coefficient of every first partial derivative of
`rescaledQuadraticRemainder a₀ Δ p` is `0`. -/
@[simp, grind =]
theorem constantCoeff_pderiv_rescaledQuadraticRemainder (a₀ : ι → R) (Δ : R) (i : ι)
    (p : MvPolynomial ι R) :
    constantCoeff (pderiv i (rescaledQuadraticRemainder a₀ Δ p)) = 0 := by
  classical
  rw [constantCoeff_eq, coeff_pderiv, zero_add, coeff_rescaledQuadraticRemainder,
    coeff_quadraticTaylorRemainder_eq_zero_of_lt (by simp)]
  simp

/-- Every first partial derivative of `rescaledQuadraticRemainder a₀ Δ p` vanishes at `0`. -/
@[grind =]
theorem pderiv_eval_zero_rescaledQuadraticRemainder (a₀ : ι → R) (Δ : R) (i : ι)
    (p : MvPolynomial ι R) :
    eval 0 (pderiv i (rescaledQuadraticRemainder a₀ Δ p)) = 0 := by simp

end TaylorRemainder

end MvPolynomial

/-! ### 2. Multivariable Hensel's Lemma and Submersive Minor Lifting -/

namespace TauCeti.HenselianRing

open MvPolynomial Matrix

private lemma mvPolynomial_eval_sub_mem {R τ : Type*} [CommRing R] {J : Ideal R}
    (p : MvPolynomial τ R) {a b : τ → R} (hab : ∀ i, a i - b i ∈ J) :
    eval a p - eval b p ∈ J := by
  rw [← Ideal.Quotient.eq]
  have hev (x : τ → R) :
      Ideal.Quotient.mk J (eval x p) = aeval (fun i ↦ Ideal.Quotient.mk J (x i)) p := by
    induction p using MvPolynomial.induction_on <;> simp_all
  rw [hev, hev]
  rw [show (fun i ↦ Ideal.Quotient.mk J (a i)) = fun i ↦ Ideal.Quotient.mk J (b i) from
    funext fun i ↦ Ideal.Quotient.eq.mpr (hab i)]

section Square

variable {R ι : Type*} [CommRing R] (I : Ideal R) [HenselianRing R I]
  [Fintype ι] [DecidableEq ι]

/-- Over a Henselian pair `(R, I)`, if `(TauCeti.jacobiMatrixAt f a₀).det` maps to a unit in
`R ⧸ I`, then it is already a unit in `R` because `I ≤ Ring.jacobson R`. -/
theorem isUnit_det_jacobiMatrixAt {f : ι → MvPolynomial ι R} {a₀ : ι → R}
    (hu : IsUnit (Ideal.Quotient.mk I (TauCeti.jacobiMatrixAt f a₀).det)) :
    IsUnit (TauCeti.jacobiMatrixAt f a₀).det := by
  have := isLocalHom_of_le_jacobson (HenselianRing.jac (R := R) (I := I))
  exact isUnit_of_map_unit (Ideal.Quotient.mk I) _ hu

/-- Core square multivariable Hensel lifting with nested-ideal congruence `J ≤ I`. -/
private theorem exists_mvPolynomial_eval_eq_zero_and_mem_and_unique
    {J : Ideal R} (hJI : J ≤ I) {f : ι → MvPolynomial ι R} {a₀ : ι → R}
    (hf : ∀ j, eval a₀ (f j) ∈ J)
    (hu : IsUnit (Ideal.Quotient.mk I (TauCeti.jacobiMatrixAt f a₀).det)) :
    ∃ a : ι → R,
      ((∀ j, eval a (f j) = 0) ∧ (∀ i, a i - a₀ i ∈ J)) ∧
      ∀ a' : ι → R, ((∀ j, eval a' (f j) = 0) ∧ (∀ i, a' i - a₀ i ∈ I)) → a' = a := by
  have hdet_unit : IsUnit (TauCeti.jacobiMatrixAt f a₀).det := isUnit_det_jacobiMatrixAt I hu
  let S := MvPolynomial ι R ⧸ Ideal.span (Set.range f)
  let P : Algebra.PreSubmersivePresentation R S ι ι :=
    Algebra.PreSubmersivePresentation.naive (v := f) id Function.injective_id
  let T := Localization.Away P.jacobian
  have hdim : P.dimension = 0 := by simp [Algebra.Presentation.dimension]
  have hetale : Algebra.Etale R T :=
    Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.mpr
      (hdim ▸ P.isStandardSmoothOfRelativeDimension_localizationAway T)
  have hjac_eval (x : ι → R) :
      eval x P.jacobiMatrix.det = (TauCeti.jacobiMatrixAt f x).det := by
    rw [RingHom.map_det (eval x) P.jacobiMatrix, ← Matrix.det_transpose]
    refine congrArg Matrix.det ?_
    ext j i
    simp only [Matrix.transpose_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      TauCeti.jacobiMatrixAt_apply]
    exact congrArg (eval x)
      (Algebra.PreSubmersivePresentation.jacobiMatrix_naive (v := f) id Function.injective_id _ _
        i j)
  have hP_algMap (p : MvPolynomial ι R) :
      algebraMap P.Ring S p = Ideal.Quotient.mk (Ideal.span (Set.range f)) p := by
    rw [P.algebraMap_apply, ← Ideal.Quotient.mkₐ_eq_mk R]
    have hcomp : aeval P.val = Ideal.Quotient.mkₐ R (Ideal.span (Set.range f)) := by
      ext i
      rw [aeval_X, Ideal.Quotient.mkₐ_eq_mk]
      rfl
    exact AlgHom.congr_fun hcomp p
  have hHensJ : HenselianRing R J := Ideal.henselianRing_of_le hJI
  let evJ : MvPolynomial ι R →ₐ[R] R ⧸ J := aeval (fun i ↦ Ideal.Quotient.mk J (a₀ i))
  have hevJ_eq (p : MvPolynomial ι R) : evJ p = Ideal.Quotient.mk J (eval a₀ p) := by
    induction p using MvPolynomial.induction_on <;> simp_all [evJ]
  let ψS : S →ₐ[R] R ⧸ J :=
    Ideal.Quotient.liftₐ (Ideal.span (Set.range f)) evJ (by
      have hle : Ideal.span (Set.range f) ≤ RingHom.ker evJ.toRingHom :=
        Ideal.span_le.mpr (by
          rintro _ ⟨j, rfl⟩
          simp [SetLike.mem_coe, RingHom.mem_ker, hevJ_eq,
            Ideal.Quotient.eq_zero_iff_mem.mpr (hf j)])
      exact fun p hp ↦ hle hp)
  have hψS_jac : IsUnit (ψS P.jacobian) := by
    rw [P.jacobian_eq_jacobiMatrix_det, hP_algMap]
    change IsUnit (evJ P.jacobiMatrix.det)
    rw [hevJ_eq, hjac_eval]
    exact hdet_unit.map (Ideal.Quotient.mk J)
  let ψT : T →ₐ[R] R ⧸ J := IsLocalization.Away.liftAlgHom P.jacobian (f := ψS) hψS_jac
  obtain ⟨φ, hφ⟩ := (TauCeti.HenselianRing.comp_bijective J (A := T)).2 ψT
  let qmap : MvPolynomial ι R →ₐ[R] S := Ideal.Quotient.mkₐ R (Ideal.span (Set.range f))
  let a : ι → R := fun i ↦ φ (algebraMap S T (qmap (X i)))
  have hφ_mv (p : MvPolynomial ι R) : φ (algebraMap S T (qmap p)) = eval a p := by
    have hcomp : (φ.comp (IsScalarTower.toAlgHom R S T)).comp qmap = aeval a := by
      ext i
      simp [a]
    simpa [aeval_eq_eval] using AlgHom.congr_fun hcomp p
  have ha_eval (j : ι) : eval a (f j) = 0 := by
    rw [← hφ_mv]
    have hzero : qmap (f j) = 0 := by
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span ⟨j, rfl⟩
    simp [hzero]
  have ha_memJ (i : ι) : a i - a₀ i ∈ J := by
    rw [← Ideal.Quotient.eq]
    have h := AlgHom.congr_fun hφ (algebraMap S T (qmap (X i)))
    have h_rhs : ψT (algebraMap S T (qmap (X i))) = Ideal.Quotient.mk J (a₀ i) := by
      rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
      exact aeval_X _ i
    simpa [a, Ideal.Quotient.mkₐ_eq_mk, h_rhs] using h
  refine ⟨a, ⟨ha_eval, ha_memJ⟩, fun a' ⟨ha'_eval, ha'_memI⟩ ↦ ?_⟩
  let S_map : S →ₐ[R] R :=
    Ideal.Quotient.liftₐ (Ideal.span (Set.range f)) (aeval a') (by
      have hle : Ideal.span (Set.range f) ≤ RingHom.ker (aeval a').toRingHom :=
        Ideal.span_le.mpr (by
          rintro _ ⟨j, rfl⟩
          simp [SetLike.mem_coe, RingHom.mem_ker, ha'_eval j])
      exact fun p hp ↦ hle hp)
  have hS_jac : IsUnit (S_map P.jacobian) := by
    rw [P.jacobian_eq_jacobiMatrix_det, hP_algMap]
    change IsUnit (aeval a' P.jacobiMatrix.det)
    rw [aeval_eq_eval]
    have := isLocalHom_of_le_jacobson (HenselianRing.jac (R := R) (I := I))
    apply isUnit_of_map_unit (Ideal.Quotient.mk I)
    rw [Ideal.Quotient.eq.mpr (mvPolynomial_eval_sub_mem P.jacobiMatrix.det ha'_memI), hjac_eval]
    exact hu
  let φ' : T →ₐ[R] R := IsLocalization.Away.liftAlgHom P.jacobian (f := S_map) hS_jac
  have hφ'_xi (i : ι) : φ' (algebraMap S T (qmap (X i))) = a' i := by
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    exact aeval_X _ i
  have hφ_eq : φ' = φ := by
    apply (TauCeti.HenselianRing.comp_bijective I (A := T)).1
    apply IsLocalization.algHom_ext (Submonoid.powers P.jacobian)
    apply Ideal.Quotient.algHom_ext
    ext i
    change Ideal.Quotient.mk I (φ' (algebraMap S T (qmap (X i)))) =
      Ideal.Quotient.mk I (φ (algebraMap S T (qmap (X i))))
    rw [hφ'_xi]
    change Ideal.Quotient.mk I (a' i) = Ideal.Quotient.mk I (a i)
    exact Ideal.Quotient.eq.mpr (by simpa using I.sub_mem (ha'_memI i) (hJI (ha_memJ i)))
  ext i
  rw [← hφ'_xi, hφ_eq]

/-- **Multivariable Hensel's lemma (square systems).** Over a Henselian pair `(R, I)`, if a square
polynomial system `f : ι → MvPolynomial ι R` satisfies `∀ j, eval a₀ (f j) ∈ I` and its Jacobian
determinant at `a₀` maps to a unit in `R ⧸ I`, then there exists a unique `a : ι → R` such that
`∀ j, eval a (f j) = 0` and `∀ i, a i - a₀ i ∈ I`. -/
theorem existsUnique_mvPolynomial_eval_eq_zero
    {f : ι → MvPolynomial ι R} {a₀ : ι → R}
    (hf : ∀ j, eval a₀ (f j) ∈ I)
    (hu : IsUnit (Ideal.Quotient.mk I (TauCeti.jacobiMatrixAt f a₀).det)) :
    ∃! a : ι → R, (∀ j, eval a (f j) = 0) ∧ (∀ i, a i - a₀ i ∈ I) :=
  exists_mvPolynomial_eval_eq_zero_and_mem_and_unique I le_rfl hf hu

/-- **Automatic `J`-congruence sharpening for square systems.** If `J ≤ I`,
`∀ j, eval a₀ (f j) ∈ J`, and `(TauCeti.jacobiMatrixAt f a₀).det` is a unit modulo `I`, then any
solution `a` of `f(a) = 0` with `∀ i, a i - a₀ i ∈ I` automatically satisfies
`∀ i, a i - a₀ i ∈ J`. -/
theorem mem_of_mvPolynomial_eval_eq_zero
    {J : Ideal R} (hJI : J ≤ I) {f : ι → MvPolynomial ι R} {a₀ a : ι → R}
    (hf : ∀ j, eval a₀ (f j) ∈ J)
    (hu : IsUnit (Ideal.Quotient.mk I (TauCeti.jacobiMatrixAt f a₀).det))
    (ha : ∀ j, eval a (f j) = 0) (haI : ∀ i, a i - a₀ i ∈ I) :
    ∀ i, a i - a₀ i ∈ J := by
  obtain ⟨b, ⟨_, hbJ⟩, hb_uniq⟩ :=
    exists_mvPolynomial_eval_eq_zero_and_mem_and_unique I hJI hf hu
  rwa [hb_uniq a ⟨ha, haI⟩]

/-- **Multivariable Hensel's lemma along a nested subideal `J ≤ I` (square systems).** -/
theorem existsUnique_mvPolynomial_eval_eq_zero_of_le
    {J : Ideal R} (hJI : J ≤ I) {f : ι → MvPolynomial ι R} {a₀ : ι → R}
    (hf : ∀ j, eval a₀ (f j) ∈ J)
    (hu : IsUnit (Ideal.Quotient.mk I (TauCeti.jacobiMatrixAt f a₀).det)) :
    ∃! a : ι → R, (∀ j, eval a (f j) = 0) ∧ (∀ i, a i - a₀ i ∈ J) := by
  obtain ⟨a, ⟨ha_eval, haJ⟩, ha_uniq⟩ :=
    exists_mvPolynomial_eval_eq_zero_and_mem_and_unique I hJI hf hu
  exact ⟨a, ⟨ha_eval, haJ⟩, fun a' ⟨ha'_eval, ha'J⟩ ↦
    ha_uniq a' ⟨ha'_eval, fun i ↦ hJI (ha'J i)⟩⟩

end Square

section Rectangular

variable {R ι σ : Type*} [CommRing R] (I : Ideal R) [HenselianRing R I]
  [Fintype σ] [DecidableEq σ]

/-- Core submersive rectangular Hensel lifting with prescribed free coordinates and `J ≤ I`. -/
private theorem exists_mvPolynomial_eval_eq_zero_of_injective_and_mem_and_unique
    {J : Ideal R} (hJI : J ≤ I) {f : σ → MvPolynomial ι R} {a₀ : ι → R}
    (hf : ∀ j, eval a₀ (f j) ∈ J) {μ : σ → ι} (hμ : Function.Injective μ)
    (hu : IsUnit (Ideal.Quotient.mk I ((TauCeti.jacobiMatrixAt f a₀).submatrix id μ).det))
    {c : ι → R} (hc : ∀ i ∉ Set.range μ, c i - a₀ i ∈ J) :
    ∃ a : ι → R,
      ((∀ j, eval a (f j) = 0) ∧ (∀ i ∉ Set.range μ, a i = c i) ∧ (∀ i, a i - a₀ i ∈ J)) ∧
      ∀ a' : ι → R,
        ((∀ j, eval a' (f j) = 0) ∧ (∀ i ∉ Set.range μ, a' i = c i) ∧ (∀ i, a' i - a₀ i ∈ I)) →
          a' = a := by
  classical
  let s : ι → MvPolynomial σ R := Function.extend μ X (fun i ↦ C (c i))
  have hs_apply (k : σ) : s (μ k) = X k := hμ.extend_apply X _ k
  have hs_notMem {i : ι} (hi : i ∉ Set.range μ) : s i = C (c i) :=
    Function.extend_apply' _ _ _ hi
  let g : σ → MvPolynomial σ R := fun j ↦ aeval s (f j)
  let extPt (b : σ → R) : ι → R := Function.extend μ b c
  have hext_mu (b : σ → R) (k : σ) : extPt b (μ k) = b k := hμ.extend_apply b c k
  have hext_notMem (b : σ → R) {i : ι} (hi : i ∉ Set.range μ) : extPt b i = c i :=
    Function.extend_apply' _ _ _ hi
  have heval_s (b : σ → R) (p : MvPolynomial ι R) : eval b (aeval s p) = eval (extPt b) p := by
    have hcomp : (aeval b).comp (aeval s) = aeval (extPt b) := by
      ext i
      by_cases hi : i ∈ Set.range μ
      · obtain ⟨k, rfl⟩ := hi
        simp [hs_apply, hext_mu]
      · simp [hs_notMem hi, hext_notMem b hi]
    simpa [aeval_eq_eval] using AlgHom.congr_fun hcomp p
  let b₀ : σ → R := fun k ↦ a₀ (μ k)
  have hext_b₀_sub (i : ι) : extPt b₀ i - a₀ i ∈ J := by
    by_cases hi : i ∈ Set.range μ
    · obtain ⟨k, rfl⟩ := hi
      simp [hext_mu, b₀]
    · rw [hext_notMem b₀ hi]
      exact hc i hi
  have hg_b₀ (j : σ) : eval b₀ (g j) ∈ J := by
    rw [heval_s]
    simpa using J.add_mem (mvPolynomial_eval_sub_mem (f j) hext_b₀_sub) (hf j)
  have hpderiv_s (i : ι) (k : σ) : pderiv k (s i) = if μ k = i then 1 else 0 := by
    classical
    by_cases hi : i ∈ Set.range μ
    · obtain ⟨m, rfl⟩ := hi
      rw [hs_apply]
      by_cases hkm : k = m
      · subst hkm
        simp
      · simp [pderiv_X_of_ne (Ne.symm hkm), hμ.ne_iff.mpr hkm]
    · rw [hs_notMem hi, pderiv_C]
      have hne : μ k ≠ i := fun h ↦ hi ⟨k, h⟩
      simp [hne]
  have hjac_g (j k : σ) :
      TauCeti.jacobiMatrixAt g b₀ j k = eval (extPt b₀) (pderiv (μ k) (f j)) := by
    classical
    rw [TauCeti.jacobiMatrixAt_apply]
    have hchain : pderiv k (g j) = aeval s (pderiv (μ k) (f j)) := by
      rw [pderiv_aeval_of_vars_subset s k (Finset.subset_insert (μ k) (f j).vars)]
      simp_rw [hpderiv_s, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single (μ k)]
      · simp
      · intro i _ hi
        simp [hi.symm]
      · exact fun h ↦ (h (Finset.mem_insert_self (μ k) (f j).vars)).elim
    rw [hchain, heval_s]
  have hdet_cong :
      Ideal.Quotient.mk I (TauCeti.jacobiMatrixAt g b₀).det =
        Ideal.Quotient.mk I ((TauCeti.jacobiMatrixAt f a₀).submatrix id μ).det := by
    rw [RingHom.map_det, RingHom.map_det]
    congr 1
    ext j k
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq]
    rw [hjac_g, TauCeti.jacobiMatrixAt_apply]
    exact Ideal.Quotient.eq.mpr
      (hJI (mvPolynomial_eval_sub_mem (pderiv (μ k) (f j)) hext_b₀_sub))
  have hu_g : IsUnit (Ideal.Quotient.mk I (TauCeti.jacobiMatrixAt g b₀).det) := by rwa [hdet_cong]
  obtain ⟨b, ⟨hb_eval, hb_memJ⟩, hb_uniq⟩ :=
    exists_mvPolynomial_eval_eq_zero_and_mem_and_unique I hJI hg_b₀ hu_g
  refine ⟨extPt b, ⟨fun j ↦ (heval_s b (f j)).symm.trans (hb_eval j),
      fun i hi ↦ hext_notMem b hi, fun i ↦ ?_⟩,
    fun a' ⟨ha'_eval, ha'_notMem, ha'_memI⟩ ↦ ?_⟩
  · by_cases hi : i ∈ Set.range μ
    · obtain ⟨k, rfl⟩ := hi
      simpa [hext_mu, b₀] using hb_memJ k
    · rw [hext_notMem b hi]
      exact hc i hi
  · let b' : σ → R := fun k ↦ a' (μ k)
    have ha'_eq : a' = extPt b' := by
      ext i
      by_cases hi : i ∈ Set.range μ
      · obtain ⟨k, rfl⟩ := hi
        simp [hext_mu, b']
      · rw [hext_notMem b' hi, ha'_notMem i hi]
    have hb'_eq : b' = b := by
      apply hb_uniq
      refine ⟨fun j ↦ ?_, fun k ↦ ha'_memI (μ k)⟩
      change eval b' (aeval s (f j)) = 0
      rw [heval_s, ← ha'_eq]
      exact ha'_eval j
    rw [ha'_eq, hb'_eq]

/-- **Submersive rectangular Hensel lifting with prescribed free coordinates.** Over `(R, I)` with
`J ≤ I`, if `∀ j, eval a₀ (f j) ∈ J` and `((TauCeti.jacobiMatrixAt f a₀).submatrix id μ).det` maps
to a unit in `R ⧸ I` along `μ : σ ↪ ι`, then every `c` with `∀ i ∉ Set.range μ, c i - a₀ i ∈ J`
determines a unique root `a` with `∀ i ∉ Set.range μ, a i = c i` and `∀ i, a i - a₀ i ∈ I`. -/
theorem existsUnique_mvPolynomial_eval_eq_zero_of_injective
    {J : Ideal R} (hJI : J ≤ I) {f : σ → MvPolynomial ι R} {a₀ : ι → R}
    (hf : ∀ j, eval a₀ (f j) ∈ J) {μ : σ → ι} (hμ : Function.Injective μ)
    (hu : IsUnit (Ideal.Quotient.mk I ((TauCeti.jacobiMatrixAt f a₀).submatrix id μ).det))
    {c : ι → R} (hc : ∀ i ∉ Set.range μ, c i - a₀ i ∈ J) :
    ∃! a : ι → R,
      (∀ j, eval a (f j) = 0) ∧ (∀ i ∉ Set.range μ, a i = c i) ∧ (∀ i, a i - a₀ i ∈ I) := by
  obtain ⟨a, ⟨ha_eval, ha_free, haJ⟩, ha_uniq⟩ :=
    exists_mvPolynomial_eval_eq_zero_of_injective_and_mem_and_unique I hJI hf hμ hu hc
  exact ⟨a, ⟨ha_eval, ha_free, fun i ↦ hJI (haJ i)⟩, ha_uniq⟩

/-- **Automatic `J`-congruence sharpening for submersive rectangular systems.** -/
theorem mem_of_mvPolynomial_eval_eq_zero_of_injective
    {J : Ideal R} (hJI : J ≤ I) {f : σ → MvPolynomial ι R} {a₀ a : ι → R}
    (hf : ∀ j, eval a₀ (f j) ∈ J) {μ : σ → ι} (hμ : Function.Injective μ)
    (hu : IsUnit (Ideal.Quotient.mk I ((TauCeti.jacobiMatrixAt f a₀).submatrix id μ).det))
    {c : ι → R} (hc : ∀ i ∉ Set.range μ, c i - a₀ i ∈ J)
    (ha : ∀ j, eval a (f j) = 0) (hac : ∀ i ∉ Set.range μ, a i = c i)
    (haI : ∀ i, a i - a₀ i ∈ I) :
    ∀ i, a i - a₀ i ∈ J := by
  obtain ⟨b, ⟨_, _, hbJ⟩, hb_uniq⟩ :=
    exists_mvPolynomial_eval_eq_zero_of_injective_and_mem_and_unique I hJI hf hμ hu hc
  rwa [hb_uniq a ⟨ha, hac, haI⟩]

/-- **Submersive rectangular Hensel lifting modulo `J ≤ I`.** -/
theorem existsUnique_mvPolynomial_eval_eq_zero_of_injective_of_le
    {J : Ideal R} (hJI : J ≤ I) {f : σ → MvPolynomial ι R} {a₀ : ι → R}
    (hf : ∀ j, eval a₀ (f j) ∈ J) {μ : σ → ι} (hμ : Function.Injective μ)
    (hu : IsUnit (Ideal.Quotient.mk I ((TauCeti.jacobiMatrixAt f a₀).submatrix id μ).det))
    {c : ι → R} (hc : ∀ i ∉ Set.range μ, c i - a₀ i ∈ J) :
    ∃! a : ι → R,
      (∀ j, eval a (f j) = 0) ∧ (∀ i ∉ Set.range μ, a i = c i) ∧ (∀ i, a i - a₀ i ∈ J) := by
  obtain ⟨a, ⟨ha_eval, ha_free, haJ⟩, ha_uniq⟩ :=
    exists_mvPolynomial_eval_eq_zero_of_injective_and_mem_and_unique I hJI hf hμ hu hc
  exact ⟨a, ⟨ha_eval, ha_free, haJ⟩, fun a' ⟨ha'_eval, ha'_free, ha'J⟩ ↦
    ha_uniq a' ⟨ha'_eval, ha'_free, fun i ↦ hJI (ha'J i)⟩⟩

end Rectangular

/-! ### 3. Quantitative Cramer–Bourbaki Multivariable Hensel Lifting -/

section CramerBourbaki

variable {R ι : Type*} [CommRing R] (I : Ideal R) [HenselianRing R I]
  [Fintype ι] [DecidableEq ι]

/-- Core quantitative Cramer–Bourbaki multivariable Hensel lifting with nested-ideal congruence
`J ≤ I`. -/
private theorem exists_mvPolynomial_eval_eq_zero_of_det_mem_nonZeroDivisors_and_unique
    {J : Ideal R} (hJI : J ≤ I) {f : ι → MvPolynomial ι R} {a₀ : ι → R}
    (hΔ : (TauCeti.jacobiMatrixAt f a₀).det ∈ nonZeroDivisors R)
    (hf : ∀ j, eval a₀ (f j) ∈ Ideal.span {(TauCeti.jacobiMatrixAt f a₀).det ^ 2} * J) :
    ∃ a : ι → R,
      ((∀ j, eval a (f j) = 0) ∧
        (∀ i, a i - a₀ i ∈ Ideal.span {(TauCeti.jacobiMatrixAt f a₀).det} * J)) ∧
      ∀ a' : ι → R,
        ((∀ j, eval a' (f j) = 0) ∧
          (∀ i, a' i - a₀ i ∈ Ideal.span {(TauCeti.jacobiMatrixAt f a₀).det} * I)) →
          a' = a := by
  let M := TauCeti.jacobiMatrixAt f a₀
  let Δ := M.det
  let A := M.adjugate
  choose r hrJ hr_eq using fun j ↦ Ideal.mem_span_singleton_mul.mp (hf j)
  let H : ι → MvPolynomial ι R := fun j ↦ rescaledQuadraticRemainder a₀ Δ (f j)
  let g : ι → MvPolynomial ι R := fun i ↦
    C (∑ j, A i j * r j) + X i + ∑ j, C (A i j) * H j
  have hAg (z : ι → R) (i : ι) :
      (A *ᵥ fun j ↦ eval (a₀ + Δ • z) (f j)) i = Δ ^ 2 * eval z (g i) := by
    have hexp (j : ι) :
        eval (a₀ + Δ • z) (f j) =
          Δ ^ 2 * r j + Δ * (M *ᵥ z) j + Δ ^ 2 * eval z (H j) := by
      rw [eval_add_eq_eval_add_jacobiMatrixAt_add_quadraticTaylorRemainder,
        ← hr_eq j, eval_smul_quadraticTaylorRemainder]
      have hlin : (M *ᵥ (Δ • z)) j = Δ * (M *ᵥ z) j := by simp [Matrix.mulVec_smul]
      rw [hlin]
    have hAM : (A *ᵥ fun j ↦ Δ * (M *ᵥ z) j) i = Δ ^ 2 * z i := by
      have h1 : (fun j ↦ Δ * (M *ᵥ z) j) = Δ • (M *ᵥ z) := rfl
      rw [h1, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.adjugate_mul]
      simp only [Pi.smul_apply, Matrix.smul_mulVec, Matrix.one_mulVec, smul_eq_mul, Δ]
      ring
    have hsplit :
        (A *ᵥ fun j ↦ eval (a₀ + Δ • z) (f j)) i =
          (A *ᵥ fun j ↦ Δ ^ 2 * r j) i + (A *ᵥ fun j ↦ Δ * (M *ᵥ z) j) i +
            (A *ᵥ fun j ↦ Δ ^ 2 * eval z (H j)) i := by
      simp only [hexp, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
    have hr_sum : (A *ᵥ fun j ↦ Δ ^ 2 * r j) i = Δ ^ 2 * ∑ j, A i j * r j := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hH_sum : (A *ᵥ fun j ↦ Δ ^ 2 * eval z (H j)) i = Δ ^ 2 * ∑ j, A i j * eval z (H j) := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, hr_sum, hAM, hH_sum]
    simp only [g, map_add, eval_C, eval_X, eval_sum, map_mul]
    ring
  have hg0 (i : ι) : eval 0 (g i) ∈ J := by
    have hev : eval 0 (g i) = ∑ j, A i j * r j := by
      simp only [g, H, map_add, eval_C, eval_X, Pi.zero_apply, add_zero, eval_sum, map_mul,
        eval_zero_rescaledQuadraticRemainder, mul_zero, Finset.sum_const_zero]
    rw [hev]
    exact Submodule.sum_mem J fun j _ ↦ J.mul_mem_left (A i j) (hrJ j)
  have hjac_g : TauCeti.jacobiMatrixAt g 0 = 1 := by
    ext i k
    simp only [TauCeti.jacobiMatrixAt_apply, g, H, map_add, pderiv_C, zero_add, pderiv_X,
      map_sum, Derivation.leibniz, smul_eq_mul, mul_zero, map_mul, eval_C,
      pderiv_eval_zero_rescaledQuadraticRemainder, Finset.sum_const_zero, add_zero,
      Matrix.one_apply, Pi.single_apply]
    split_ifs with hik
    · subst hik; simp
    · simp
  have hu_g : IsUnit (Ideal.Quotient.mk I (TauCeti.jacobiMatrixAt g 0).det) := by
    simp [hjac_g]
  obtain ⟨z, ⟨hz_eval, hz_memJ⟩, hz_uniq⟩ :=
    exists_mvPolynomial_eval_eq_zero_and_mem_and_unique I hJI hg0 hu_g
  let a : ι → R := a₀ + Δ • z
  have ha_eval (j : ι) : eval a (f j) = 0 := by
    have hMA : (M *ᵥ (A *ᵥ fun k ↦ eval a (f k))) j = Δ * eval a (f j) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate]
      simp [Matrix.smul_mulVec, Δ]
    have hzero_vec : (A *ᵥ fun k ↦ eval a (f k)) = 0 := by
      ext i
      rw [Pi.zero_apply, hAg z i, hz_eval i, mul_zero]
    rw [hzero_vec, Matrix.mulVec_zero, Pi.zero_apply] at hMA
    exact (mul_right_mem_nonZeroDivisors_eq_zero_iff hΔ).mp (by simpa [mul_comm, Δ] using hMA.symm)
  have ha_memJ : ∀ i, a i - a₀ i ∈ Ideal.span {Δ} * J := fun i ↦
    Ideal.mem_span_singleton_mul.mpr ⟨z i, by simpa using hz_memJ i, by simp [a]⟩
  refine ⟨a, ⟨ha_eval, ha_memJ⟩, fun a' ⟨ha'_eval, ha'_memI⟩ ↦ ?_⟩
  choose z' hz'I hz'_eq using fun i ↦ Ideal.mem_span_singleton_mul.mp (ha'_memI i)
  have ha'_eq : a' = a₀ + Δ • z' := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Δ, M]
    linear_combination -(hz'_eq i)
  have hz'_g (i : ι) : eval z' (g i) = 0 := by
    have h0 : Δ ^ 2 * eval z' (g i) = 0 := by
      rw [← hAg z' i, ← ha'_eq]
      have hfv : (fun j ↦ eval a' (f j)) = 0 := funext ha'_eval
      rw [hfv, Matrix.mulVec_zero, Pi.zero_apply]
    have hΔ2 : Δ ^ 2 ∈ nonZeroDivisors R := Submonoid.pow_mem _ hΔ 2
    exact (mul_right_mem_nonZeroDivisors_eq_zero_iff hΔ2).mp (by simpa [mul_comm] using h0)
  have hz'_eq_z : z' = z := hz_uniq z' ⟨hz'_g, fun i ↦ by simpa using hz'I i⟩
  rw [ha'_eq, hz'_eq_z]

/-- **Quantitative Cramer–Bourbaki multivariable Hensel lifting.** Over a Henselian pair `(R, I)`
with subideal `J ≤ I`, let `f : ι → MvPolynomial ι R` be a square polynomial system and `a₀ : ι → R`
satisfy `Δ := (TauCeti.jacobiMatrixAt f a₀).det ∈ nonZeroDivisors R` and
`∀ j, eval a₀ (f j) ∈ Ideal.span {Δ ^ 2} * J`. Then there exists a unique tuple `a : ι → R` such
that `∀ j, eval a (f j) = 0` and `∀ i, a i - a₀ i ∈ Ideal.span {Δ} * I`. -/
theorem existsUnique_mvPolynomial_eval_eq_zero_of_det_mem_nonZeroDivisors
    {J : Ideal R} (hJI : J ≤ I) {f : ι → MvPolynomial ι R} {a₀ : ι → R}
    (hΔ : (TauCeti.jacobiMatrixAt f a₀).det ∈ nonZeroDivisors R)
    (hf : ∀ j, eval a₀ (f j) ∈ Ideal.span {(TauCeti.jacobiMatrixAt f a₀).det ^ 2} * J) :
    ∃! a : ι → R,
      (∀ j, eval a (f j) = 0) ∧
        (∀ i, a i - a₀ i ∈ Ideal.span {(TauCeti.jacobiMatrixAt f a₀).det} * I) := by
  obtain ⟨a, ⟨ha_eval, haJ⟩, ha_uniq⟩ :=
    exists_mvPolynomial_eval_eq_zero_of_det_mem_nonZeroDivisors_and_unique I hJI hΔ hf
  exact ⟨a, ⟨ha_eval, fun i ↦ Ideal.mul_mono_right hJI (haJ i)⟩, ha_uniq⟩

/-- **Automatic `Δ J`-congruence sharpening in Cramer–Bourbaki Hensel lifting.** -/
theorem mem_span_det_mul_of_mvPolynomial_eval_eq_zero
    {J : Ideal R} (hJI : J ≤ I) {f : ι → MvPolynomial ι R} {a₀ a : ι → R}
    (hΔ : (TauCeti.jacobiMatrixAt f a₀).det ∈ nonZeroDivisors R)
    (hf : ∀ j, eval a₀ (f j) ∈ Ideal.span {(TauCeti.jacobiMatrixAt f a₀).det ^ 2} * J)
    (ha : ∀ j, eval a (f j) = 0)
    (haI : ∀ i, a i - a₀ i ∈ Ideal.span {(TauCeti.jacobiMatrixAt f a₀).det} * I) :
    ∀ i, a i - a₀ i ∈ Ideal.span {(TauCeti.jacobiMatrixAt f a₀).det} * J := by
  obtain ⟨b, ⟨_, hbJ⟩, hb_uniq⟩ :=
    exists_mvPolynomial_eval_eq_zero_of_det_mem_nonZeroDivisors_and_unique I hJI hΔ hf
  rwa [hb_uniq a ⟨ha, haI⟩]

/-- **Quantitative Cramer–Bourbaki multivariable Hensel lifting modulo `Δ J`.** -/
theorem existsUnique_mvPolynomial_eval_eq_zero_of_det_mem_nonZeroDivisors_of_le
    {J : Ideal R} (hJI : J ≤ I) {f : ι → MvPolynomial ι R} {a₀ : ι → R}
    (hΔ : (TauCeti.jacobiMatrixAt f a₀).det ∈ nonZeroDivisors R)
    (hf : ∀ j, eval a₀ (f j) ∈ Ideal.span {(TauCeti.jacobiMatrixAt f a₀).det ^ 2} * J) :
    ∃! a : ι → R,
      (∀ j, eval a (f j) = 0) ∧
        (∀ i, a i - a₀ i ∈ Ideal.span {(TauCeti.jacobiMatrixAt f a₀).det} * J) := by
  obtain ⟨a, ⟨ha_eval, haJ⟩, ha_uniq⟩ :=
    exists_mvPolynomial_eval_eq_zero_of_det_mem_nonZeroDivisors_and_unique I hJI hΔ hf
  exact ⟨a, ⟨ha_eval, haJ⟩, fun a' ⟨ha'_eval, ha'J⟩ ↦
    ha_uniq a' ⟨ha'_eval, fun i ↦ Ideal.mul_mono_right hJI (ha'J i)⟩⟩

end CramerBourbaki

end TauCeti.HenselianRing

/-! ### 4. Specializations to Henselian Local Rings -/

namespace TauCeti.HenselianLocalRing

open _root_.IsLocalRing MvPolynomial Matrix

section Square

variable {R ι : Type*} [CommRing R] [HenselianLocalRing R] [Fintype ι] [DecidableEq ι]

/-- **Multivariable Hensel's lemma over a Henselian local ring along `J ≤ maximalIdeal R`.** -/
theorem existsUnique_mvPolynomial_eval_eq_zero_of_le
    {J : Ideal R} (hJ : J ≤ maximalIdeal R) {f : ι → MvPolynomial ι R} {a₀ : ι → R}
    (hf : ∀ j, eval a₀ (f j) ∈ J)
    (hu : IsUnit (TauCeti.jacobiMatrixAt f a₀).det) :
    (∃! a : ι → R, (∀ j, eval a (f j) = 0) ∧ (∀ i, a i - a₀ i ∈ maximalIdeal R)) ∧
      ∃! a : ι → R, (∀ j, eval a (f j) = 0) ∧ (∀ i, a i - a₀ i ∈ J) :=
  have hu_bar : IsUnit (Ideal.Quotient.mk (maximalIdeal R) (TauCeti.jacobiMatrixAt f a₀).det) :=
    hu.map (Ideal.Quotient.mk (maximalIdeal R))
  ⟨TauCeti.HenselianRing.existsUnique_mvPolynomial_eval_eq_zero (maximalIdeal R)
      (fun j ↦ hJ (hf j)) hu_bar,
    TauCeti.HenselianRing.existsUnique_mvPolynomial_eval_eq_zero_of_le (maximalIdeal R) hJ hf
      hu_bar⟩

/-- **Multivariable Hensel's lemma over a Henselian local ring.** -/
theorem existsUnique_mvPolynomial_eval_eq_zero
    {f : ι → MvPolynomial ι R} {a₀ : ι → R}
    (hf : ∀ j, eval a₀ (f j) ∈ maximalIdeal R)
    (hu : IsUnit (TauCeti.jacobiMatrixAt f a₀).det) :
    ∃! a : ι → R, (∀ j, eval a (f j) = 0) ∧ (∀ i, a i - a₀ i ∈ maximalIdeal R) :=
  (existsUnique_mvPolynomial_eval_eq_zero_of_le le_rfl hf hu).1

/-- **Quantitative Cramer–Bourbaki multivariable Hensel lifting over a Henselian local ring** along
`J ≤ maximalIdeal R`. -/
theorem existsUnique_mvPolynomial_eval_eq_zero_of_det_nonZeroDivisors_of_le
    {J : Ideal R} (hJ : J ≤ maximalIdeal R) {f : ι → MvPolynomial ι R} {a₀ : ι → R}
    (hΔ : (TauCeti.jacobiMatrixAt f a₀).det ∈ nonZeroDivisors R)
    (hf : ∀ j, eval a₀ (f j) ∈ Ideal.span {(TauCeti.jacobiMatrixAt f a₀).det ^ 2} * J) :
    (∃! a : ι → R,
        (∀ j, eval a (f j) = 0) ∧
          (∀ i, a i - a₀ i ∈
            Ideal.span {(TauCeti.jacobiMatrixAt f a₀).det} * maximalIdeal R)) ∧
      ∃! a : ι → R,
        (∀ j, eval a (f j) = 0) ∧
          (∀ i, a i - a₀ i ∈ Ideal.span {(TauCeti.jacobiMatrixAt f a₀).det} * J) :=
  ⟨TauCeti.HenselianRing.existsUnique_mvPolynomial_eval_eq_zero_of_det_mem_nonZeroDivisors
      (maximalIdeal R) hJ hΔ hf,
    TauCeti.HenselianRing.existsUnique_mvPolynomial_eval_eq_zero_of_det_mem_nonZeroDivisors_of_le
      (maximalIdeal R) hJ hΔ hf⟩

/-- **Quantitative Cramer–Bourbaki multivariable Hensel lifting over a Henselian local ring** at
`J = maximalIdeal R`. -/
theorem existsUnique_mvPolynomial_eval_eq_zero_of_det_mem_nonZeroDivisors
    {f : ι → MvPolynomial ι R} {a₀ : ι → R}
    (hΔ : (TauCeti.jacobiMatrixAt f a₀).det ∈ nonZeroDivisors R)
    (hf : ∀ j,
      eval a₀ (f j) ∈ Ideal.span {(TauCeti.jacobiMatrixAt f a₀).det ^ 2} * maximalIdeal R) :
    ∃! a : ι → R,
      (∀ j, eval a (f j) = 0) ∧
        (∀ i, a i - a₀ i ∈ Ideal.span {(TauCeti.jacobiMatrixAt f a₀).det} * maximalIdeal R) :=
  (existsUnique_mvPolynomial_eval_eq_zero_of_det_nonZeroDivisors_of_le le_rfl hΔ hf).1

end Square

section Rectangular

variable {R ι σ : Type*} [CommRing R] [HenselianLocalRing R]
  [Fintype σ] [DecidableEq σ]

/-- **Submersive rectangular Hensel lifting over a Henselian local ring** along
`J ≤ maximalIdeal R` with prescribed free coordinates `c`. -/
theorem existsUnique_mvPolynomial_eval_eq_zero_of_injective_of_le
    {J : Ideal R} (hJ : J ≤ maximalIdeal R) {f : σ → MvPolynomial ι R} {a₀ : ι → R}
    (hf : ∀ j, eval a₀ (f j) ∈ J) {μ : σ → ι} (hμ : Function.Injective μ)
    (hu : IsUnit ((TauCeti.jacobiMatrixAt f a₀).submatrix id μ).det)
    {c : ι → R} (hc : ∀ i ∉ Set.range μ, c i - a₀ i ∈ J) :
    (∃! a : ι → R,
        (∀ j, eval a (f j) = 0) ∧ (∀ i ∉ Set.range μ, a i = c i) ∧
          (∀ i, a i - a₀ i ∈ maximalIdeal R)) ∧
      ∃! a : ι → R,
        (∀ j, eval a (f j) = 0) ∧ (∀ i ∉ Set.range μ, a i = c i) ∧ (∀ i, a i - a₀ i ∈ J) :=
  have hu_bar : IsUnit (Ideal.Quotient.mk (maximalIdeal R)
      ((TauCeti.jacobiMatrixAt f a₀).submatrix id μ).det) :=
    hu.map (Ideal.Quotient.mk (maximalIdeal R))
  ⟨TauCeti.HenselianRing.existsUnique_mvPolynomial_eval_eq_zero_of_injective (maximalIdeal R) hJ hf
      hμ hu_bar hc,
    TauCeti.HenselianRing.existsUnique_mvPolynomial_eval_eq_zero_of_injective_of_le
      (maximalIdeal R) hJ hf hμ hu_bar hc⟩

/-- **Submersive rectangular Hensel lifting over a Henselian local ring** at `J = maximalIdeal R`
with prescribed free coordinates `c`. -/
theorem existsUnique_mvPolynomial_eval_eq_zero_of_injective
    {f : σ → MvPolynomial ι R} {a₀ : ι → R}
    (hf : ∀ j, eval a₀ (f j) ∈ maximalIdeal R) {μ : σ → ι} (hμ : Function.Injective μ)
    (hu : IsUnit ((TauCeti.jacobiMatrixAt f a₀).submatrix id μ).det)
    {c : ι → R} (hc : ∀ i ∉ Set.range μ, c i - a₀ i ∈ maximalIdeal R) :
    ∃! a : ι → R,
      (∀ j, eval a (f j) = 0) ∧ (∀ i ∉ Set.range μ, a i = c i) ∧
        (∀ i, a i - a₀ i ∈ maximalIdeal R) :=
  (existsUnique_mvPolynomial_eval_eq_zero_of_injective_of_le le_rfl hf hμ hu hc).1

end Rectangular

end TauCeti.HenselianLocalRing

/-! ### 5. Concrete Multivariable Witnesses and Regularity Sharpness -/

namespace TauCeti.HenselianRing

open MvPolynomial Matrix

/-- `(ZMod 25, Ideal.span {5})` is a Henselian pair because `(5)` lies in the nilradical of
`ZMod 25` (`5 ^ 2 = 0`). -/
theorem henselianRing_zmod25_span_five :
    HenselianRing (ZMod 25) (Ideal.span {(5 : ZMod 25)}) := by
  refine Ideal.henselianRing_of_le (I := (⊥ : Ideal (ZMod 25)).radical) ?_
  rw [Ideal.span_singleton_le_iff_mem]
  exact ⟨2, by rw [Ideal.mem_bot]; decide⟩

/-- The coupled nonlinear polynomial system `f₀(X₀, X₁) = X₀² + X₁ - 1`,
`f₁(X₀, X₁) = X₀ + X₁² - 6` over `ZMod 25`. -/
noncomputable def coupledZMod25System : Fin 2 → MvPolynomial (Fin 2) (ZMod 25) :=
  ![X 0 ^ 2 + X 1 - C 1, X 0 + X 1 ^ 2 - C 6]

/-- Defining tuple equation for `TauCeti.HenselianRing.coupledZMod25System`. -/
theorem coupledZMod25System_def :
    coupledZMod25System = ![X 0 ^ 2 + X 1 - C 1, X 0 + X 1 ^ 2 - C 6] := rfl

/-- First equation of `coupledZMod25System`: `X 0 ^ 2 + X 1 - C 1`. -/
@[simp, grind =]
theorem coupledZMod25System_zero : coupledZMod25System 0 = X 0 ^ 2 + X 1 - C 1 := rfl

/-- Second equation of `coupledZMod25System`: `X 0 + X 1 ^ 2 - C 6`. -/
@[simp, grind =]
theorem coupledZMod25System_one : coupledZMod25System 1 = X 0 + X 1 ^ 2 - C 6 := rfl

private lemma eval_pderiv_sq_add_sub_C {R : Type*} [CommRing R] (v : Fin 2 → R) (a b k : Fin 2)
    (ha : a ≠ b) (c : R) :
    eval v (pderiv k (X a ^ 2 + X b - C c)) =
      if k = a then 2 * v a else if k = b then 1 else 0 := by
  rw [map_sub, pderiv_C, sub_zero, map_add, sq, Derivation.leibniz]
  by_cases hka : k = a
  · subst hka
    simp [pderiv_X, Pi.single_eq_of_ne ha.symm, two_mul]
  · by_cases hkb : k = b
    · subst hkb
      simp [pderiv_X, hka]
    · simp [pderiv_X, hka, hkb]

/-- Active non-vacuity witness on `(ZMod 25, Ideal.span {5})`: `ZMod 25` is nontrivial,
`coupledZMod25System` at `a₀ = ![1, 0]` has residuals in `(5)` and Jacobian determinant `-1`, and
`existsUnique_mvPolynomial_eval_eq_zero` lifts `a₀` uniquely to `![6, 15] ≠ ![1, 0]`. -/
theorem existsUnique_coupledZMod25System_solution :
    Nontrivial (ZMod 25) ∧
      (∀ j, eval (![1, 0] : Fin 2 → ZMod 25) (coupledZMod25System j) ∈
        Ideal.span {(5 : ZMod 25)}) ∧
      (TauCeti.jacobiMatrixAt coupledZMod25System (![1, 0] : Fin 2 → ZMod 25)).det = -1 ∧
      (![6, 15] : Fin 2 → ZMod 25) ≠ ![1, 0] ∧
      (∀ j, eval (![6, 15] : Fin 2 → ZMod 25) (coupledZMod25System j) = 0) ∧
      (∀ i : Fin 2, (![6, 15] : Fin 2 → ZMod 25) i - (![1, 0] : Fin 2 → ZMod 25) i ∈
        Ideal.span {(5 : ZMod 25)}) ∧
      ∃! a : Fin 2 → ZMod 25,
        (∀ j, eval a (coupledZMod25System j) = 0) ∧
          (∀ i, a i - (![1, 0] : Fin 2 → ZMod 25) i ∈ Ideal.span {(5 : ZMod 25)}) := by
  have hHens : HenselianRing (ZMod 25) (Ideal.span {(5 : ZMod 25)}) :=
    henselianRing_zmod25_span_five
  have hf0 (j : Fin 2) : eval (![1, 0] : Fin 2 → ZMod 25) (coupledZMod25System j) ∈
      Ideal.span {(5 : ZMod 25)} := by
    fin_cases j
    · simp [coupledZMod25System_zero]
    · change eval (![1, 0] : Fin 2 → ZMod 25) (coupledZMod25System 1) ∈
        Ideal.span {(5 : ZMod 25)}
      rw [coupledZMod25System_one]
      simp only [map_sub, map_add, map_pow, eval_X, eval_C, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Ideal.mem_span_singleton]
      exact ⟨-1, by decide⟩
  have heq1 : coupledZMod25System 1 = X 1 ^ 2 + X 0 - C 6 := by
    rw [coupledZMod25System_one, add_comm (X 0) (X 1 ^ 2)]
  have hdet :
      (TauCeti.jacobiMatrixAt coupledZMod25System (![1, 0] : Fin 2 → ZMod 25)).det = -1 := by
    rw [Matrix.det_fin_two]
    simp only [TauCeti.jacobiMatrixAt_apply, coupledZMod25System_zero, heq1,
      eval_pderiv_sq_add_sub_C (![1, 0] : Fin 2 → ZMod 25) 0 1 _ (by decide) 1,
      eval_pderiv_sq_add_sub_C (![1, 0] : Fin 2 → ZMod 25) 1 0 _ (by decide) 6]
    decide
  have hu : IsUnit (Ideal.Quotient.mk (Ideal.span {(5 : ZMod 25)})
      (TauCeti.jacobiMatrixAt coupledZMod25System (![1, 0] : Fin 2 → ZMod 25)).det) := by
    rw [hdet, map_neg, map_one]
    exact isUnit_one.neg
  refine ⟨⟨⟨0, 1, by decide⟩⟩, hf0, hdet, ?_, ?_, ?_,
    existsUnique_mvPolynomial_eval_eq_zero (Ideal.span {(5 : ZMod 25)}) hf0 hu⟩
  · intro h; exact absurd (congrFun h 0) (by decide)
  · intro j
    fin_cases j
    · change eval (![6, 15] : Fin 2 → ZMod 25) (coupledZMod25System 0) = 0
      rw [coupledZMod25System_zero]
      simp only [map_sub, map_add, map_pow, eval_X, eval_C, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      decide
    · change eval (![6, 15] : Fin 2 → ZMod 25) (coupledZMod25System 1) = 0
      rw [coupledZMod25System_one]
      simp only [map_sub, map_add, map_pow, eval_X, eval_C, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      decide
  · intro i
    fin_cases i
    · exact Ideal.mem_span_singleton.mpr ⟨1, by decide⟩
    · exact Ideal.mem_span_singleton.mpr ⟨3, by decide⟩

/-- `(ZMod 8, Ideal.span {2})` is a Henselian pair because `(2)` lies in the nilradical of `ZMod 8`
(`2 ^ 3 = 0`). -/
theorem henselianRing_zmod8_span_two :
    HenselianRing (ZMod 8) (Ideal.span {(2 : ZMod 8)}) := by
  refine Ideal.henselianRing_of_le (I := (⊥ : Ideal (ZMod 8)).radical) ?_
  rw [Ideal.span_singleton_le_iff_mem]
  exact ⟨3, by rw [Ideal.mem_bot]; decide⟩

/-- Single linear polynomial system `f₀(X₀) = 2 * X₀` over `ZMod 8`, whose Jacobian determinant at
`0` is the zero-divisor `Δ = 2`. -/
noncomputable def zmod8ZeroDivisorSystem : Fin 1 → MvPolynomial (Fin 1) (ZMod 8) :=
  fun _ ↦ C 2 * X 0

/-- Defining formula for `TauCeti.HenselianRing.zmod8ZeroDivisorSystem`. -/
theorem zmod8ZeroDivisorSystem_def : zmod8ZeroDivisorSystem = fun _ ↦ C 2 * X 0 := rfl

/-- Evaluation of `zmod8ZeroDivisorSystem` at `j : Fin 1` gives `C 2 * X 0`. -/
@[simp, grind =]
theorem zmod8ZeroDivisorSystem_apply (j : Fin 1) : zmod8ZeroDivisorSystem j = C 2 * X 0 := rfl

/-- Sharpness witness for `Δ ∈ nonZeroDivisors R` in Cramer–Bourbaki multivariable Hensel lifting:
over `(ZMod 8, Ideal.span {2})`, `zmod8ZeroDivisorSystem` at `a₀ = 0` has
`Δ = 2 ∉ nonZeroDivisors (ZMod 8)` and `eval 0 (f j) = 0 ∈ Ideal.span {Δ ^ 2} * Ideal.span {2}`, yet
admits two distinct solutions `![0] ≠ ![4]` congruent to `0` modulo
`Ideal.span {Δ} * Ideal.span {2}`. -/
theorem not_unique_zmod8ZeroDivisorSystem :
    Nontrivial (ZMod 8) ∧
      HenselianRing (ZMod 8) (Ideal.span {(2 : ZMod 8)}) ∧
      (TauCeti.jacobiMatrixAt zmod8ZeroDivisorSystem (0 : Fin 1 → ZMod 8)).det = 2 ∧
      (2 : ZMod 8) ∉ nonZeroDivisors (ZMod 8) ∧
      (∀ j, eval (0 : Fin 1 → ZMod 8) (zmod8ZeroDivisorSystem j) ∈
        Ideal.span {(2 : ZMod 8) ^ 2} * Ideal.span {(2 : ZMod 8)}) ∧
      (∀ j, eval (![0] : Fin 1 → ZMod 8) (zmod8ZeroDivisorSystem j) = 0) ∧
      (∀ j, eval (![4] : Fin 1 → ZMod 8) (zmod8ZeroDivisorSystem j) = 0) ∧
      (∀ i : Fin 1, (![0] : Fin 1 → ZMod 8) i - (0 : Fin 1 → ZMod 8) i ∈
        Ideal.span {(2 : ZMod 8)} * Ideal.span {(2 : ZMod 8)}) ∧
      (∀ i : Fin 1, (![4] : Fin 1 → ZMod 8) i - (0 : Fin 1 → ZMod 8) i ∈
        Ideal.span {(2 : ZMod 8)} * Ideal.span {(2 : ZMod 8)}) ∧
      (![0] : Fin 1 → ZMod 8) ≠ ![4] := by
  refine ⟨⟨⟨0, 1, by decide⟩⟩, henselianRing_zmod8_span_two, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [TauCeti.jacobiMatrixAt_apply, pderiv_X]
  · exact fun hmem ↦ absurd ((mem_nonZeroDivisors_iff.mp hmem).2 4 (by decide)) (by decide)
  · intro j; fin_cases j; simp
  · intro j; fin_cases j; simp
  · intro j
    fin_cases j
    simp only [zmod8ZeroDivisorSystem_apply, map_mul, eval_C, eval_X, Matrix.cons_val_fin_one]
    decide
  · intro i; fin_cases i; simp
  · intro i
    fin_cases i
    rw [Pi.zero_apply, sub_zero, Matrix.cons_val_fin_one, Ideal.mem_span_singleton_mul]
    exact ⟨2, Ideal.mem_span_singleton_self 2, by decide⟩
  · intro h; exact absurd (congrFun h 0) (by decide)

end TauCeti.HenselianRing

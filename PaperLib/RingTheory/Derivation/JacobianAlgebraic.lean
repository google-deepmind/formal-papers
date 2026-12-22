module

public import PaperLib.RingTheory.PowerSeries.DFinite
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Kaehler.Basic

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Etale.Field
import TauCeti.RingTheory.Derivation.FormallyEtale
import TauCeti.RingTheory.Derivation.Localization
import TauCeti.RingTheory.LaurentSeries.Derivative

/-!
# The Jacobian Criterion for Algebraic Systems and Power Series

This module establishes the multivariate polynomial chain rule for derivations, the Jacobian
criterion for vanishing of Kähler differentials and algebraicity of solutions to finite polynomial
systems in characteristic zero, and its specialization to algebraic and D-finite formal power
series:

1. **Multivariate chain rule & adjoin vanishing** (`Derivation.map_mvPolynomial_aeval_tower`,
   `Derivation.map_mvPolynomial_aeval_of_algebraMap`, `Derivation.map_mvPolynomial_aeval`,
   `Derivation.eq_zero_of_adjoin`): chain rule for `D (MvPolynomial.aeval x P)` and vanishing of
   a `K`-derivation on `IntermediateField.adjoin K s` when it vanishes on `s`.
2. **Jacobian matrix & Kähler vanishing** (`MvPolynomial.jacobiMatrixAeval`,
   `Derivation.eq_zero_of_jacobiDet_ne_zero`,
   `MvPolynomial.subsingleton_kaehlerDifferential_of_jacobiDet_ne_zero`): when `P(x) = 0` and
   `det J_P(x) ≠ 0`, every `K`-derivation on `K(x)` vanishes identically and `Ω[K(x)⁄K]` is
   trivial.
3. **Characteristic-zero Jacobian algebraicity criterion**
   (`MvPolynomial.isAlgebraic_adjoin_of_jacobiDet_ne_zero`,
   `MvPolynomial.isAlgebraic_of_jacobiDet_ne_zero`): in characteristic zero, a nondegenerate
   Jacobian forces `K(x)/K` to be algebraic, proved by extracting a transcendence basis of `K(x)/K`
   from `x` (`exists_isTranscendenceBasis_subset`) and extending a partial derivation across the
   localization `A₀ → F₀` (`Derivation.extendOfIsLocalization`) and the separable algebraic
   extension `F₀ → K(x)` (`Algebra.FormallyEtale.of_isSeparable`,
   `Derivation.extendOfFormallyEtale`).
4. **Power-series & Laurent-series specialization** (`PowerSeries.isAlgebraic_of_jacobiDet_ne_zero`,
   `PowerSeries.isAlgebraic_of_constantCoeff_jacobiDet_ne_zero`,
   `PowerSeries.isDFinite_of_constantCoeff_jacobiDet_ne_zero`,
   `PowerSeries.derivative_mem_adjoin_of_constantCoeff_jacobiDet_ne_zero`,
   `PowerSeries.coe_mem_adjoin_of_linear_system`,
   `PowerSeries.isAlgebraic_of_linear_system_of_jacobiDet_ne_zero`,
   `PowerSeries.isDFinite_of_linear_system_of_jacobiDet_ne_zero`): solutions in `F⟦X⟧` to
   polynomial systems over `k[X]` with invertible constant-term Jacobian are algebraic over `k[X]`
   and D-finite over `k`, generate a derivative-stable field `E₀ ⊆ F⸨X⸩` over `RatFunc k`, and
   lift linearized systems over `E₀` to algebraic and D-finite power series.
5. **Non-vacuity and sharpness witnesses** (`PowerSeries.isAlgebraic_catalanSeries_rat`,
   `PowerSeries.isDFinite_catalanSeries_rat`,
   `PowerSeries.jacobiMatrixAeval_zero_superExpSeries_det`,
   `PowerSeries.jacobiMatrixAeval_singular_superExpSeries_det`): positive Catalan witness and
   zero-Jacobian sharpness witnesses on `PowerSeries.superExpSeries`.

## Main declarations

* `Derivation.map_mvPolynomial_aeval_tower`, `Derivation.map_mvPolynomial_aeval_of_algebraMap`,
  `Derivation.map_mvPolynomial_aeval`, `Derivation.eq_zero_of_adjoin`,
  `Derivation.eq_zero_of_jacobiDet_ne_zero`.
* `MvPolynomial.jacobiMatrixAeval`, `MvPolynomial.jacobiMatrixAeval_def`,
  `MvPolynomial.jacobiMatrixAeval_apply`, `MvPolynomial.mapMatrix_jacobiMatrixAeval`,
  `MvPolynomial.jacobiMatrixAeval_map`,
  `MvPolynomial.subsingleton_kaehlerDifferential_of_jacobiDet_ne_zero`,
  `MvPolynomial.isAlgebraic_adjoin_of_jacobiDet_ne_zero`,
  `MvPolynomial.isAlgebraic_of_jacobiDet_ne_zero`.
* `PowerSeries.isAlgebraic_of_jacobiDet_ne_zero`,
  `PowerSeries.isAlgebraic_of_constantCoeff_jacobiDet_ne_zero`,
  `PowerSeries.isDFinite_of_constantCoeff_jacobiDet_ne_zero`,
  `PowerSeries.derivative_mem_adjoin_of_constantCoeff_jacobiDet_ne_zero`,
  `PowerSeries.coe_mem_adjoin_of_linear_system`,
  `PowerSeries.isAlgebraic_of_linear_system_of_jacobiDet_ne_zero`,
  `PowerSeries.isDFinite_of_linear_system_of_jacobiDet_ne_zero`.
* `PowerSeries.isAlgebraic_catalanSeries_rat`, `PowerSeries.isDFinite_catalanSeries_rat`,
  `PowerSeries.jacobiMatrixAeval_zero_superExpSeries_det`,
  `PowerSeries.jacobiMatrixAeval_singular_superExpSeries_det`.

## References

* AJ Bu, Doron Zeilberger, *Using Symbolic Computation to Explore Generalized Dyck Paths and
  Their Areas*, arXiv:2305.09030 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial PowerSeries LaurentSeries

/-! ### Part 1: Multivariate polynomial chain rule and vanishing on adjoined fields -/

namespace Derivation

section ChainRule

variable {K R A M σ : Type*} [CommSemiring K] [CommSemiring R] [CommSemiring A]
  [Algebra K A] [Algebra R A] [AddCommMonoid M] [Module A M] [Module K M]

private noncomputable def coeffDerivSum (D : Derivation K A M) (x : σ → A)
    (P : MvPolynomial σ R) : M :=
  ∑ s ∈ P.support, MvPolynomial.aeval x (MvPolynomial.monomial s (1 : R)) •
    D (algebraMap R A (P.coeff s))

private lemma coeffDerivSum_eq_sum_subset (D : Derivation K A M) (x : σ → A)
    (P : MvPolynomial σ R) {t : Finset (σ →₀ ℕ)} (ht : P.support ⊆ t) :
    coeffDerivSum D x P =
      ∑ s ∈ t, MvPolynomial.aeval x (MvPolynomial.monomial s (1 : R)) •
        D (algebraMap R A (P.coeff s)) := by
  refine Finset.sum_subset ht fun s _ hs ↦ ?_
  rw [MvPolynomial.notMem_support_iff.mp hs, map_zero, D.map_zero, smul_zero]

private lemma coeffDerivSum_add (D : Derivation K A M) (x : σ → A)
    (P Q : MvPolynomial σ R) :
    coeffDerivSum D x (P + Q) = coeffDerivSum D x P + coeffDerivSum D x Q := by
  classical
  let t := P.support ∪ Q.support
  have hpq : (P + Q).support ⊆ t := MvPolynomial.support_add
  rw [coeffDerivSum_eq_sum_subset D x (P + Q) hpq,
    coeffDerivSum_eq_sum_subset D x P Finset.subset_union_left,
    coeffDerivSum_eq_sum_subset D x Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hc : (P + Q).coeff s = P.coeff s + Q.coeff s :=
    (MvPolynomial.coeffAddMonoidHom s).map_add P Q
  rw [hc, map_add, D.map_add, smul_add]

private lemma coeffDerivSum_monomial (D : Derivation K A M) (x : σ → A)
    (s : σ →₀ ℕ) (r : R) :
    coeffDerivSum D x (MvPolynomial.monomial s r) =
      MvPolynomial.aeval x (MvPolynomial.monomial s (1 : R)) • D (algebraMap R A r) := by
  classical
  by_cases hr : r = 0
  · simp [coeffDerivSum, hr]
  · rw [coeffDerivSum, MvPolynomial.support_monomial,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hr),
      Finset.sum_singleton, MvPolynomial.coeff_monomial,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

private lemma coeffDerivSum_C (D : Derivation K A M) (x : σ → A) (r : R) :
    coeffDerivSum D x (MvPolynomial.C r) = D (algebraMap R A r) := by
  rw [MvPolynomial.C_apply, coeffDerivSum_monomial, MvPolynomial.monomial_zero', MvPolynomial.C_1,
    map_one, one_smul]

private lemma coeffDerivSum_mul_X (D : Derivation K A M) (x : σ → A)
    (P : MvPolynomial σ R) (i : σ) :
    coeffDerivSum D x (P * MvPolynomial.X i) = x i • coeffDerivSum D x P := by
  induction P using MvPolynomial.induction_on' with
  | add p q ihp ihq =>
    rw [add_mul, coeffDerivSum_add, coeffDerivSum_add, smul_add, ihp, ihq]
  | monomial s r =>
    have hmul :
        MvPolynomial.aeval x (MvPolynomial.monomial (s + Finsupp.single i 1) (1 : R)) =
          x i * MvPolynomial.aeval x (MvPolynomial.monomial s (1 : R)) := by
      have hX : MvPolynomial.X i = MvPolynomial.monomial (Finsupp.single i 1) (1 : R) := rfl
      rw [← one_mul (1 : R), ← MvPolynomial.monomial_mul_monomial, ← hX, map_mul,
        MvPolynomial.aeval_X, mul_comm, one_mul]
    rw [show MvPolynomial.X i = MvPolynomial.monomial (Finsupp.single i 1) (1 : R) from rfl,
      MvPolynomial.monomial_mul_monomial, mul_one, coeffDerivSum_monomial, coeffDerivSum_monomial,
      smul_smul]
    exact congrArg (· • D (algebraMap R A r)) hmul

/-- **Multivariate polynomial chain rule for derivations (general coefficient-ring form).**
For a `K`-derivation `D : A → M` and `P ∈ R[X_σ]` evaluated at `x : σ → A`, `D (P(x))` splits
into the coefficientwise derivation sum over `P.support` plus the `pderiv` chain-rule sum over
`σ`. -/
theorem map_mvPolynomial_aeval_tower [Fintype σ] (D : Derivation K A M) (P : MvPolynomial σ R)
    (x : σ → A) :
    D (MvPolynomial.aeval x P) =
      (∑ s ∈ P.support, MvPolynomial.aeval x (MvPolynomial.monomial s (1 : R)) •
        D (algebraMap R A (P.coeff s))) +
        ∑ j : σ, MvPolynomial.aeval x (MvPolynomial.pderiv j P) • D (x j) := by
  classical
  change D (MvPolynomial.aeval x P) =
    coeffDerivSum D x P + ∑ j : σ, MvPolynomial.aeval x (MvPolynomial.pderiv j P) • D (x j)
  induction P using MvPolynomial.induction_on with
  | C r =>
    simp [coeffDerivSum_C]
  | add p q ihp ihq =>
    simp only [map_add, ihp, ihq, coeffDerivSum_add, add_smul, Finset.sum_add_distrib]
    abel
  | mul_X p i ih =>
    simp only [map_mul, MvPolynomial.aeval_X, D.leibniz, ih, smul_add, coeffDerivSum_mul_X]
    have hpderiv :
        ∑ j : σ, MvPolynomial.aeval x (MvPolynomial.pderiv j (p * MvPolynomial.X i)) • D (x j) =
          MvPolynomial.aeval x p • D (x i) +
            x i • ∑ j : σ, MvPolynomial.aeval x (MvPolynomial.pderiv j p) • D (x j) := by
      have hterm : ∀ j : σ,
          MvPolynomial.aeval x (MvPolynomial.pderiv j (p * MvPolynomial.X i)) • D (x j) =
            (MvPolynomial.aeval x p *
              MvPolynomial.aeval x (MvPolynomial.pderiv j (MvPolynomial.X i : MvPolynomial σ R))) •
              D (x j) +
              x i • (MvPolynomial.aeval x (MvPolynomial.pderiv j p) • D (x j)) := by
        intro j
        rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, MvPolynomial.aeval_X,
          add_smul, smul_smul, mul_comm (x i), add_comm]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum]
      congr 1
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by
        rw [MvPolynomial.pderiv_X_of_ne hji.symm, map_zero, mul_zero, zero_smul])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      rw [MvPolynomial.pderiv_X_self, map_one, mul_one]
    rw [hpderiv]
    abel

/-- **Multivariate polynomial chain rule for derivations vanishing on the coefficient ring.**
If `D : Derivation K A M` vanishes on `algebraMap R A '' Set.univ`, then
`D (MvPolynomial.aeval x P) = ∑ j, MvPolynomial.aeval x (MvPolynomial.pderiv j P) • D (x j)`. -/
theorem map_mvPolynomial_aeval_of_algebraMap [Fintype σ] (D : Derivation K A M)
    (hR : ∀ r : R, D (algebraMap R A r) = 0) (P : MvPolynomial σ R) (x : σ → A) :
    D (MvPolynomial.aeval x P) =
      ∑ j : σ, MvPolynomial.aeval x (MvPolynomial.pderiv j P) • D (x j) := by
  rw [map_mvPolynomial_aeval_tower]
  simp [hR]

end ChainRule

section ChainRuleBase

variable {K A M σ : Type*} [CommSemiring K] [CommSemiring A] [Algebra K A]
  [AddCommMonoid M] [Module A M] [Module K M] [Fintype σ]

/-- **Multivariate polynomial chain rule for `K`-derivations on `MvPolynomial σ K`.** -/
theorem map_mvPolynomial_aeval (D : Derivation K A M) (P : MvPolynomial σ K) (x : σ → A) :
    D (MvPolynomial.aeval x P) =
      ∑ j : σ, MvPolynomial.aeval x (MvPolynomial.pderiv j P) • D (x j) :=
  map_mvPolynomial_aeval_of_algebraMap D D.map_algebraMap P x

end ChainRuleBase

section AdjoinVanishing

variable {K L M : Type*} [Field K] [Field L] [Algebra K L]

/-- A `K`-derivation on an intermediate field `IntermediateField.adjoin K s` that vanishes on the
generating set `s` vanishes identically. -/
theorem eq_zero_of_adjoin {s : Set L} [AddCommGroup M]
    [Module (IntermediateField.adjoin K s) M] [Module K M]
    (D : Derivation K (IntermediateField.adjoin K s) M)
    (hD : ∀ x (hx : x ∈ s), D ⟨x, IntermediateField.subset_adjoin K s hx⟩ = 0) :
    D = 0 := by
  ext ⟨y, hy⟩
  change D ⟨y, hy⟩ = 0
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx => exact hD x hx
  | algebraMap k => exact D.map_algebraMap k
  | add a b ha hb iha ihb =>
    change D (⟨a, ha⟩ + ⟨b, hb⟩) = 0
    rw [D.map_add, iha, ihb, add_zero]
  | inv a ha iha =>
    change D (⟨a, ha⟩ : IntermediateField.adjoin K s)⁻¹ = 0
    rw [D.leibniz_inv, iha, smul_zero]
  | mul a b ha hb iha ihb =>
    change D (⟨a, ha⟩ * ⟨b, hb⟩) = 0
    rw [D.leibniz, iha, ihb, smul_zero, smul_zero, add_zero]

end AdjoinVanishing

end Derivation

/-! ### Part 2: Jacobian matrices and vanishing of derivations and Kähler differentials -/

namespace MvPolynomial

section JacobiMatrix

/-- The Jacobian matrix of a square polynomial system `P : Fin m → MvPolynomial (Fin m) K`
evaluated at `x : Fin m → A`: entry `(i, j)` is
`MvPolynomial.aeval x (MvPolynomial.pderiv j (P i))`. -/
noncomputable def jacobiMatrixAeval {K A : Type*} [CommSemiring K] [CommSemiring A] [Algebra K A]
    {m : ℕ} (P : Fin m → MvPolynomial (Fin m) K) (x : Fin m → A) : Matrix (Fin m) (Fin m) A :=
  Matrix.of fun i j ↦ MvPolynomial.aeval x (MvPolynomial.pderiv j (P i))

/-- Definitional unfolding of `MvPolynomial.jacobiMatrixAeval`. -/
theorem jacobiMatrixAeval_def {K A : Type*} [CommSemiring K] [CommSemiring A] [Algebra K A]
    {m : ℕ} (P : Fin m → MvPolynomial (Fin m) K) (x : Fin m → A) :
    jacobiMatrixAeval P x =
      Matrix.of fun i j ↦ MvPolynomial.aeval x (MvPolynomial.pderiv j (P i)) := by rfl

/-- Entry formula for `MvPolynomial.jacobiMatrixAeval`. -/
@[simp, grind =]
theorem jacobiMatrixAeval_apply {K A : Type*} [CommSemiring K] [CommSemiring A] [Algebra K A]
    {m : ℕ} (P : Fin m → MvPolynomial (Fin m) K) (x : Fin m → A) (i j : Fin m) :
    jacobiMatrixAeval P x i j = MvPolynomial.aeval x (MvPolynomial.pderiv j (P i)) := by rfl

/-- Mapping the evaluated Jacobian matrix along a `K`-algebra homomorphism evaluates the Jacobian
at the mapped tuple. -/
theorem mapMatrix_jacobiMatrixAeval {K A B : Type*} [CommSemiring K] [CommSemiring A]
    [CommSemiring B] [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) {m : ℕ}
    (P : Fin m → MvPolynomial (Fin m) K) (x : Fin m → A) :
    f.toRingHom.mapMatrix (jacobiMatrixAeval P x) = jacobiMatrixAeval P (f ∘ x) := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, jacobiMatrixAeval_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.comp_aeval_apply]
  rfl

/-- Mapping coefficients of `P` along `algebraMap K K'` in a scalar tower `K → K' → A` preserves
the evaluated Jacobian matrix. -/
theorem jacobiMatrixAeval_map {K K' A : Type*} [CommSemiring K] [CommSemiring K']
    [CommSemiring A] [Algebra K K'] [Algebra K A] [Algebra K' A] [IsScalarTower K K' A]
    {m : ℕ} (P : Fin m → MvPolynomial (Fin m) K) (x : Fin m → A) :
    jacobiMatrixAeval (fun i ↦ MvPolynomial.map (algebraMap K K') (P i)) x =
      jacobiMatrixAeval P x := by
  ext i j
  simp [jacobiMatrixAeval_apply, MvPolynomial.pderiv_map, MvPolynomial.aeval_map_algebraMap]

end JacobiMatrix

end MvPolynomial

namespace Derivation

section VanishingJacobian

private lemma aeval_adjoin_eq_zero {K L : Type*} [Field K] [Field L] [Algebra K L]
    {m : ℕ} {P : Fin m → MvPolynomial (Fin m) K} {x : Fin m → L}
    (hx : ∀ i, MvPolynomial.aeval x (P i) = 0) (i : Fin m) :
    MvPolynomial.aeval (fun j ↦ (⟨x j, IntermediateField.subset_adjoin K (Set.range x)
      (Set.mem_range_self j)⟩ : IntermediateField.adjoin K (Set.range x))) (P i) = 0 := by
  let E := IntermediateField.adjoin K (Set.range x)
  apply E.val.injective
  rw [map_zero]
  change E.val (MvPolynomial.aeval (fun j ↦ (⟨x j, IntermediateField.subset_adjoin K (Set.range x)
    (Set.mem_range_self j)⟩ : E)) (P i)) = 0
  rw [MvPolynomial.comp_aeval_apply]
  exact hx i

private lemma jacobiMatrixAeval_adjoin_det_ne_zero {K L : Type*} [Field K] [Field L] [Algebra K L]
    {m : ℕ} {P : Fin m → MvPolynomial (Fin m) K} {x : Fin m → L}
    (hdet : (MvPolynomial.jacobiMatrixAeval P x).det ≠ 0) :
    (MvPolynomial.jacobiMatrixAeval P (fun j ↦ (⟨x j, IntermediateField.subset_adjoin K
      (Set.range x) (Set.mem_range_self j)⟩ : IntermediateField.adjoin K (Set.range x)))).det ≠
      0 := by
  let E := IntermediateField.adjoin K (Set.range x)
  let xE : Fin m → E := fun j ↦ ⟨x j, IntermediateField.subset_adjoin K (Set.range x)
    (Set.mem_range_self j)⟩
  intro h0
  apply hdet
  have hmat := MvPolynomial.mapMatrix_jacobiMatrixAeval E.val P xE
  have hval : E.val.toRingHom (MvPolynomial.jacobiMatrixAeval P xE).det =
      (MvPolynomial.jacobiMatrixAeval P x).det := by
    rw [RingHom.map_det, hmat]
    rfl
  rw [← hval, h0, map_zero]

/-- If `x : Fin m → L` is a common zero of `P : Fin m → MvPolynomial (Fin m) K` whose Jacobian
determinant `(jacobiMatrixAeval P x).det` is nonzero, then every `K`-derivation on
`IntermediateField.adjoin K (Set.range x)` into any module vanishes identically. -/
theorem eq_zero_of_jacobiDet_ne_zero {K L M : Type*} [Field K] [Field L] [Algebra K L]
    {m : ℕ} {P : Fin m → MvPolynomial (Fin m) K} {x : Fin m → L}
    (hx : ∀ i, MvPolynomial.aeval x (P i) = 0)
    (hdet : (MvPolynomial.jacobiMatrixAeval P x).det ≠ 0)
    [AddCommGroup M] [Module (IntermediateField.adjoin K (Set.range x)) M] [Module K M]
    (D : Derivation K (IntermediateField.adjoin K (Set.range x)) M) : D = 0 := by
  let xE : Fin m → IntermediateField.adjoin K (Set.range x) := fun j ↦
    ⟨x j, IntermediateField.subset_adjoin K (Set.range x) (Set.mem_range_self j)⟩
  let J : Matrix (Fin m) (Fin m) (IntermediateField.adjoin K (Set.range x)) :=
    MvPolynomial.jacobiMatrixAeval P xE
  have hJdet : J.det ≠ 0 := jacobiMatrixAeval_adjoin_det_ne_zero hdet
  have hlin : ∀ i : Fin m, ∑ j : Fin m, J i j • D (xE j) = 0 := fun i ↦ by
    have h0 := congrArg D (aeval_adjoin_eq_zero hx i)
    rw [D.map_zero, map_mvPolynomial_aeval] at h0
    simpa [J, xE] using h0
  have hxE0 : ∀ k : Fin m, D (xE k) = 0 := fun k ↦ by
    have hsum : ∑ i : Fin m, J.adjugate k i • (∑ j : Fin m, J i j • D (xE j)) = 0 := by
      simp [hlin]
    simp_rw [Finset.smul_sum, smul_smul] at hsum
    rw [Finset.sum_comm] at hsum
    simp_rw [← Finset.sum_smul] at hsum
    have hmul : ∀ j : Fin m, ∑ i : Fin m, J.adjugate k i * J i j =
        (if k = j then J.det else 0) := fun j ↦ by
      have h := congrFun (congrFun (Matrix.adjugate_mul J) k) j
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    have hleft : ∑ j : Fin m, (∑ i : Fin m, J.adjugate k i * J i j) • D (xE j) =
        J.det • D (xE k) := by
      have hterm : ∀ j : Fin m,
          (∑ i : Fin m, J.adjugate k i * J i j) • D (xE j) =
            (if k = j then J.det else 0) • D (xE j) := fun j ↦ by
        rw [hmul j]
      simp_rw [hterm]
      rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm])
        (fun hk ↦ absurd (Finset.mem_univ k) hk)]
      simp
    have hdet_smul : J.det • D (xE k) = 0 := hleft.symm.trans hsum
    exact (smul_eq_zero.mp hdet_smul).resolve_left hJdet
  refine eq_zero_of_adjoin D ?_
  rintro y ⟨j, rfl⟩
  exact hxE0 j

end VanishingJacobian

end Derivation

namespace MvPolynomial

section JacobianCriterion

/-- If `x : Fin m → L` is a common zero of `P : Fin m → MvPolynomial (Fin m) K` with nonzero
Jacobian determinant, then the module of Kähler differentials `Ω[(IntermediateField.adjoin K
(Set.range x))⁄K]` is trivial (`Subsingleton`). -/
theorem subsingleton_kaehlerDifferential_of_jacobiDet_ne_zero {K L : Type*} [Field K] [Field L]
    [Algebra K L] {m : ℕ} {P : Fin m → MvPolynomial (Fin m) K} {x : Fin m → L}
    (hx : ∀ i, MvPolynomial.aeval x (P i) = 0)
    (hdet : (jacobiMatrixAeval P x).det ≠ 0) :
    Subsingleton Ω[(IntermediateField.adjoin K (Set.range x))⁄K] := by
  let E := IntermediateField.adjoin K (Set.range x)
  have hD : KaehlerDifferential.D K E = 0 :=
    Derivation.eq_zero_of_jacobiDet_ne_zero hx hdet (KaehlerDifferential.D K E)
  rw [subsingleton_iff_forall_eq 0]
  intro ω
  have hmem : ω ∈ Submodule.span E (Set.range (KaehlerDifferential.D K E)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  induction hmem using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨y, rfl⟩ := h
    rw [hD]
    rfl
  | zero => rfl
  | add _ _ _ _ ha hb => rw [ha, hb, add_zero]
  | smul a _ _ h => rw [h, smul_zero]

private lemma isAlgebraic_adjoin_range_adjoin {K L : Type*} [Field K] [Field L] [Algebra K L]
    {m : ℕ} (x : Fin m → L) :
    Algebra.IsAlgebraic (Algebra.adjoin K (Set.range fun j ↦
      (⟨x j, IntermediateField.subset_adjoin K (Set.range x) (Set.mem_range_self j)⟩ :
        IntermediateField.adjoin K (Set.range x))))
      (IntermediateField.adjoin K (Set.range x)) := by
  let E := IntermediateField.adjoin K (Set.range x)
  let xE : Fin m → E := fun j ↦
    ⟨x j, IntermediateField.subset_adjoin K (Set.range x) (Set.mem_range_self j)⟩
  let A := Algebra.adjoin K (Set.range xE)
  have hmap : A.map E.val = Algebra.adjoin K (Set.range x) := by
    rw [AlgHom.map_adjoin, ← Set.range_comp]
    rfl
  refine ⟨fun y ↦ ?_⟩
  by_cases hy0 : y = 0
  · subst hy0; exact isAlgebraic_zero
  · obtain ⟨r, hr, s, hs, hy_eq⟩ := IntermediateField.mem_adjoin_iff_div.mp y.property
    have hrs_ne : s ≠ 0 := fun hs0 ↦ hy0 (Subtype.ext (by simp [hy_eq, hs0]))
    rw [← hmap, Subalgebra.mem_map] at hr hs
    obtain ⟨r', hr', rfl⟩ := hr
    obtain ⟨s', hs', rfl⟩ := hs
    have hs'_ne : (⟨s', hs'⟩ : A) ≠ 0 := fun h0 ↦
      hrs_ne (by simpa using congrArg Subtype.val h0)
    refine ⟨Polynomial.C (⟨s', hs'⟩ : A) * Polynomial.X - Polynomial.C (⟨r', hr'⟩ : A), ?_, ?_⟩
    · intro h0
      have hc := congrArg (fun p : Polynomial A ↦ p.coeff 1) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
        Polynomial.coeff_C_succ, sub_zero, Polynomial.coeff_zero] at hc
      exact hs'_ne hc
    · dsimp only [A, xE, E]
      simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      apply Subtype.ext
      have hrs_ne' : (s' : L) ≠ 0 := hrs_ne
      change (s' : L) * y.val - (r' : L) = 0
      rw [hy_eq]
      change (s' : L) * ((r' : L) / (s' : L)) - (r' : L) = 0
      rw [mul_div_cancel₀ _ hrs_ne', sub_self]

/-- **Jacobian criterion for algebraicity in characteristic zero (field adjunction).**
If `K` is a field of characteristic zero and `x : Fin m → L` solves `P(x) = 0` with nonzero
Jacobian determinant `(jacobiMatrixAeval P x).det ≠ 0`, then `IntermediateField.adjoin K
(Set.range x)` is algebraic over `K`. -/
theorem isAlgebraic_adjoin_of_jacobiDet_ne_zero {K L : Type*} [Field K] [CharZero K] [Field L]
    [Algebra K L] {m : ℕ} {P : Fin m → MvPolynomial (Fin m) K} {x : Fin m → L}
    (hx : ∀ i, MvPolynomial.aeval x (P i) = 0)
    (hdet : (jacobiMatrixAeval P x).det ≠ 0) :
    Algebra.IsAlgebraic K (IntermediateField.adjoin K (Set.range x)) := by
  classical
  open scoped IntermediateField.algebraAdjoinAdjoin in
  let E := IntermediateField.adjoin K (Set.range x)
  let xE : Fin m → E := fun j ↦
    ⟨x j, IntermediateField.subset_adjoin K (Set.range x) (Set.mem_range_self j)⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range xE)) E :=
    isAlgebraic_adjoin_range_adjoin x
  obtain ⟨t, _, ht⟩ := exists_isTranscendenceBasis_subset (R := K) (A := E) (Set.range xE)
  by_cases ht_empty : IsEmpty t
  · exact ht.isEmpty_iff_isAlgebraic.mp ht_empty
  · rw [not_isEmpty_iff] at ht_empty
    obtain ⟨y₀⟩ := ht_empty
    let A₀ := Algebra.adjoin K (Set.range ((↑) : t → E))
    let F₀ := IntermediateField.adjoin K (Set.range ((↑) : t → E))
    let e : MvPolynomial t K ≃ₐ[K] A₀ := ht.1.aevalEquiv
    let d₀ : Derivation K (MvPolynomial t K) (MvPolynomial t K) := MvPolynomial.pderiv y₀
    let D_A₀ : Derivation K A₀ A₀ :=
      { toLinearMap := e.toLinearMap ∘ₗ d₀.toLinearMap ∘ₗ e.symm.toLinearMap
        map_one_eq_zero' := by simp [d₀]
        leibniz' := fun a b ↦ by
          change e (d₀ (e.symm (a * b))) = a * e (d₀ (e.symm b)) + b * e (d₀ (e.symm a))
          rw [map_mul, d₀.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
            e.apply_symm_apply, e.apply_symm_apply] }
    have hD_A₀_y₀ : D_A₀ (e (MvPolynomial.X y₀)) = 1 := by
      simp [D_A₀, d₀]
    let D₀ : Derivation K A₀ E :=
      { toLinearMap := (IsScalarTower.toAlgHom K A₀ E).toLinearMap ∘ₗ D_A₀.toLinearMap
        map_one_eq_zero' := by simp
        leibniz' := fun a b ↦ by
          simp only [LinearMap.coe_comp, AlgHom.toLinearMap_apply, Function.comp_apply,
            Derivation.coeFn_coe, D_A₀.leibniz, smul_eq_mul, map_add, map_mul]
          rfl }
    have hD₀_y₀ : D₀ (e (MvPolynomial.X y₀)) = 1 := by
      simp [D₀, hD_A₀_y₀]
    let D₁ : Derivation K F₀ E := D₀.extendOfIsLocalization (nonZeroDivisors A₀)
    have hD₁_y₀ : D₁ (algebraMap A₀ F₀ (e (MvPolynomial.X y₀))) = 1 := by
      rw [Derivation.extendOfIsLocalization_algebraMap, hD₀_y₀]
    have : Algebra.IsAlgebraic F₀ E := ht.isAlgebraic_field
    have : CharZero F₀ := charZero_of_injective_algebraMap (algebraMap K F₀).injective
    have : PerfectField F₀ := PerfectField.ofCharZero
    have : Algebra.IsSeparable F₀ E := Algebra.IsAlgebraic.isSeparable_of_perfectField
    have : Algebra.FormallyEtale F₀ E := Algebra.FormallyEtale.of_isSeparable F₀ E
    let D₂ : Derivation K E E := D₁.extendOfFormallyEtale E
    have hD₂_y₀ : D₂ (algebraMap F₀ E (algebraMap A₀ F₀ (e (MvPolynomial.X y₀)))) = 1 := by
      rw [Derivation.extendOfFormallyEtale_algebraMap, hD₁_y₀]
    have hD₂_zero : D₂ = 0 := Derivation.eq_zero_of_jacobiDet_ne_zero hx hdet D₂
    rw [hD₂_zero] at hD₂_y₀
    exact absurd hD₂_y₀.symm one_ne_zero

/-- **Jacobian criterion for algebraicity in characteristic zero (coordinatewise form).**
Under the hypotheses of `isAlgebraic_adjoin_of_jacobiDet_ne_zero`, every solution coordinate
`x j` is algebraic over `K`. -/
theorem isAlgebraic_of_jacobiDet_ne_zero {K L : Type*} [Field K] [CharZero K] [Field L]
    [Algebra K L] {m : ℕ} {P : Fin m → MvPolynomial (Fin m) K} {x : Fin m → L}
    (hx : ∀ i, MvPolynomial.aeval x (P i) = 0)
    (hdet : (jacobiMatrixAeval P x).det ≠ 0) :
    ∀ j : Fin m, IsAlgebraic K (x j) := by
  have : Algebra.IsAlgebraic K (IntermediateField.adjoin K (Set.range x)) :=
    isAlgebraic_adjoin_of_jacobiDet_ne_zero hx hdet
  intro j
  let xj : IntermediateField.adjoin K (Set.range x) :=
    ⟨x j, IntermediateField.subset_adjoin K (Set.range x) (Set.mem_range_self j)⟩
  exact (Algebra.IsAlgebraic.isAlgebraic xj).algHom (IntermediateField.val _)

end JacobianCriterion

end MvPolynomial

/-! ### Part 4: Power-series and Laurent-series specialization -/

namespace PowerSeries

section PowerSeriesJacobian

private lemma charZero_ratFunc_of_charZero_ext {k F : Type*} [Field k] [Field F] [Algebra k F]
    [CharZero F] : CharZero (RatFunc k) :=
  charZero_of_inj_zero fun n hn ↦ by
    have h1 : RatFunc.C (n : k) = 0 := by simpa [RatFunc.algebraMap_eq_C] using hn
    have hk : (n : k) = 0 := RatFunc.C_injective (h1.trans (map_zero _).symm)
    exact Nat.cast_eq_zero.mp (by rw [← map_natCast (algebraMap k F), hk, map_zero] : (n : F) = 0)

private lemma coe_aeval_mvPolynomial {k F : Type*} [Field k] [Field F] [Algebra k F]
    {m : ℕ} (P : MvPolynomial (Fin m) k[X]) (x : Fin m → F⟦X⟧) :
    ((MvPolynomial.aeval x P : F⟦X⟧) : F⸨X⸩) =
      MvPolynomial.aeval (fun j ↦ (x j : F⸨X⸩))
        (MvPolynomial.map (algebraMap k[X] (RatFunc k)) P) := by
  let φ : F⟦X⟧ →ₐ[k[X]] F⸨X⸩ :=
    { toRingHom := HahnSeries.ofPowerSeries ℤ F
      commutes' := fun _ ↦ rfl }
  change φ (MvPolynomial.aeval x P) = _
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_map_algebraMap]
  rfl

private lemma coe_jacobiMatrixAeval_det {k F : Type*} [Field k] [Field F] [Algebra k F]
    {m : ℕ} (P : Fin m → MvPolynomial (Fin m) k[X]) (x : Fin m → F⟦X⟧) :
    (((MvPolynomial.jacobiMatrixAeval P x).det : F⟦X⟧) : F⸨X⸩) =
      (MvPolynomial.jacobiMatrixAeval
        (fun i ↦ MvPolynomial.map (algebraMap k[X] (RatFunc k)) (P i))
        (fun j ↦ (x j : F⸨X⸩))).det := by
  let φ : F⟦X⟧ →ₐ[k[X]] F⸨X⸩ :=
    { toRingHom := HahnSeries.ofPowerSeries ℤ F
      commutes' := fun _ ↦ rfl }
  rw [show (((MvPolynomial.jacobiMatrixAeval P x).det : F⟦X⟧) : F⸨X⸩) =
      φ.toRingHom (MvPolynomial.jacobiMatrixAeval P x).det from rfl,
    RingHom.map_det, MvPolynomial.mapMatrix_jacobiMatrixAeval, MvPolynomial.jacobiMatrixAeval_map]
  rfl

/-- **Jacobian criterion for algebraic power series.** Let `k → F` be a field extension with
`CharZero F`, and let `x : Fin m → F⟦X⟧` satisfy a polynomial system `P : Fin m → MvPolynomial
(Fin m) k[X]` with nonzero Jacobian determinant `(jacobiMatrixAeval P x).det ≠ 0`. Then every
coordinate `x j` is algebraic over `k[X]`. -/
theorem isAlgebraic_of_jacobiDet_ne_zero {k F : Type*} [Field k] [Field F] [Algebra k F]
    [CharZero F] {m : ℕ} {P : Fin m → MvPolynomial (Fin m) k[X]} {x : Fin m → F⟦X⟧}
    (hx : ∀ i, MvPolynomial.aeval x (P i) = 0)
    (hdet : (MvPolynomial.jacobiMatrixAeval P x).det ≠ 0) :
    ∀ j : Fin m, IsAlgebraic k[X] (x j) := by
  have : CharZero (RatFunc k) := charZero_ratFunc_of_charZero_ext (k := k) (F := F)
  let P' : Fin m → MvPolynomial (Fin m) (RatFunc k) :=
    fun i ↦ MvPolynomial.map (algebraMap k[X] (RatFunc k)) (P i)
  let x' : Fin m → F⸨X⸩ := fun j ↦ (x j : F⸨X⸩)
  have hx' : ∀ i, MvPolynomial.aeval x' (P' i) = 0 := fun i ↦ by
    rw [← coe_aeval_mvPolynomial, hx i, coe_zero]
  have hdet' : (MvPolynomial.jacobiMatrixAeval P' x').det ≠ 0 := by
    rw [← coe_jacobiMatrixAeval_det]
    exact fun h0 ↦ hdet (HahnSeries.ofPowerSeries_injective (h0.trans coe_zero.symm))
  intro j
  rw [← isAlgebraic_coe_iff (k := k)]
  exact MvPolynomial.isAlgebraic_of_jacobiDet_ne_zero hx' hdet' j

/-- **Jacobian criterion for algebraic power series (invertible constant-term Jacobian).**
If `constantCoeff (jacobiMatrixAeval P x).det ≠ 0` at a solution `x : Fin m → F⟦X⟧` of
`P(x) = 0` over `k[X]` with `CharZero F`, then every coordinate `x j` is algebraic over `k[X]`. -/
theorem isAlgebraic_of_constantCoeff_jacobiDet_ne_zero {k F : Type*} [Field k] [Field F]
    [Algebra k F] [CharZero F] {m : ℕ} {P : Fin m → MvPolynomial (Fin m) k[X]}
    {x : Fin m → F⟦X⟧} (hx : ∀ i, MvPolynomial.aeval x (P i) = 0)
    (hdet : constantCoeff (MvPolynomial.jacobiMatrixAeval P x).det ≠ 0) :
    ∀ j : Fin m, IsAlgebraic k[X] (x j) :=
  isAlgebraic_of_jacobiDet_ne_zero hx fun h0 ↦ hdet (by rw [h0, map_zero])

/-- **Jacobian criterion for D-finite power series.** Every solution `x : Fin m → F⟦X⟧` of a
polynomial system `P(x) = 0` over `k[X]` (`CharZero F`) with nonzero constant-term Jacobian
determinant consists of D-finite power series over `k`. -/
theorem isDFinite_of_constantCoeff_jacobiDet_ne_zero {k F : Type*} [Field k] [Field F]
    [Algebra k F] [CharZero F] {m : ℕ} {P : Fin m → MvPolynomial (Fin m) k[X]}
    {x : Fin m → F⟦X⟧} (hx : ∀ i, MvPolynomial.aeval x (P i) = 0)
    (hdet : constantCoeff (MvPolynomial.jacobiMatrixAeval P x).det ≠ 0) :
    ∀ j : Fin m, IsDFinite k (x j) := fun j ↦
  isDFinite_of_isAlgebraic (isAlgebraic_of_constantCoeff_jacobiDet_ne_zero hx hdet j)

private lemma derivative_mem_adjoin_of_forall_isAlgebraic {k F : Type*} [Field k] [Field F]
    [Algebra k F] [CharZero F] {s : Set F⸨X⸩}
    (hs : ∀ f ∈ s, IsAlgebraic (RatFunc k) f) :
    ∀ y ∈ IntermediateField.adjoin (RatFunc k) s,
      LaurentSeries.derivative F y ∈ IntermediateField.adjoin (RatFunc k) s := by
  let E₀ := IntermediateField.adjoin (RatFunc k) s
  intro y hy
  induction hy using IntermediateField.adjoin_induction with
  | mem f hf =>
    have hle : IntermediateField.adjoin (RatFunc k) ({f} : Set F⸨X⸩) ≤ E₀ :=
      IntermediateField.adjoin_le_iff.mpr
        (Set.singleton_subset_iff.mpr (IntermediateField.subset_adjoin _ _ hf))
    exact hle (LaurentSeries.derivative_mem_adjoin_of_isAlgebraic (hs f hf) f
      (IntermediateField.mem_adjoin_simple_self _ f))
  | algebraMap r =>
    obtain ⟨r', hr'⟩ := LaurentSeries.exists_derivative_algebraMap_ratFunc (K := F) r
    rw [hr']
    exact E₀.algebraMap_mem r'
  | add a b _ _ iha ihb =>
    rw [map_add]
    exact E₀.add_mem iha ihb
  | inv a ha iha =>
    rw [LaurentSeries.derivative_inv]
    exact E₀.neg_mem (E₀.mul_mem (E₀.pow_mem (E₀.inv_mem ha) 2) iha)
  | mul a b ha hb iha ihb =>
    rw [LaurentSeries.derivative_mul]
    exact E₀.add_mem (E₀.mul_mem iha hb) (E₀.mul_mem ha ihb)

/-- **Derivative stability of the solution field.** For a solution `x : Fin m → F⟦X⟧` of
`P(x) = 0` over `k[X]` (`CharZero F`) with `constantCoeff (jacobiMatrixAeval P x).det ≠ 0`, the
intermediate field `E₀ = k(X)(x₀, …, x_{m-1}) ⊆ F⸨X⸩` is closed under
`LaurentSeries.derivative F`. -/
theorem derivative_mem_adjoin_of_constantCoeff_jacobiDet_ne_zero {k F : Type*} [Field k] [Field F]
    [Algebra k F] [CharZero F] {m : ℕ} {P : Fin m → MvPolynomial (Fin m) k[X]}
    {x : Fin m → F⟦X⟧} (hx : ∀ i, MvPolynomial.aeval x (P i) = 0)
    (hdet : constantCoeff (MvPolynomial.jacobiMatrixAeval P x).det ≠ 0) :
    ∀ y ∈ IntermediateField.adjoin (RatFunc k) (Set.range fun j ↦ (x j : F⸨X⸩)),
      LaurentSeries.derivative F y ∈
        IntermediateField.adjoin (RatFunc k) (Set.range fun j ↦ (x j : F⸨X⸩)) := by
  refine derivative_mem_adjoin_of_forall_isAlgebraic ?_
  rintro _ ⟨j, rfl⟩
  exact isAlgebraic_coe_iff.mpr (isAlgebraic_of_constantCoeff_jacobiDet_ne_zero hx hdet j)

/-- **Linearized lifting inside `IntermediateField.adjoin`.** If a square matrix `M` over `F⸨X⸩`
has entries in `E₀ := IntermediateField.adjoin (RatFunc k) (Set.range fun j ↦ (x j : F⸨X⸩))` and
`M.det ≠ 0`, and `b : Fin m → F⸨X⸩` has entries in `E₀`, then every `y : Fin m → F⟦X⟧` solving
`M *ᵥ y = b` has `(y j : F⸨X⸩) ∈ E₀` for all `j`. -/
theorem coe_mem_adjoin_of_linear_system {k F : Type*} [Field k] [Field F] [Algebra k F]
    {m : ℕ} (x : Fin m → F⟦X⟧) {M : Matrix (Fin m) (Fin m) F⸨X⸩}
    (hM : ∀ i j, M i j ∈
      IntermediateField.adjoin (RatFunc k) (Set.range fun j ↦ (x j : F⸨X⸩)))
    (hMdet : M.det ≠ 0) {b : Fin m → F⸨X⸩}
    (hb : ∀ i, b i ∈ IntermediateField.adjoin (RatFunc k) (Set.range fun j ↦ (x j : F⸨X⸩)))
    {y : Fin m → F⟦X⟧} (hy : ∀ i, ∑ j, M i j * (y j : F⸨X⸩) = b i) :
    ∀ j, (y j : F⸨X⸩) ∈
      IntermediateField.adjoin (RatFunc k) (Set.range fun j ↦ (x j : F⸨X⸩)) := by
  let E₀ := IntermediateField.adjoin (RatFunc k) (Set.range fun j ↦ (x j : F⸨X⸩))
  let M₀ : Matrix (Fin m) (Fin m) E₀ := Matrix.of fun i j ↦ ⟨M i j, hM i j⟩
  have hM_eq : E₀.val.toRingHom.mapMatrix M₀ = M := by
    ext i j
    rfl
  have hdet_mem : M.det ∈ E₀ := by
    rw [← hM_eq, ← RingHom.map_det]
    exact (M₀.det).property
  have hadj_mem : ∀ j i, M.adjugate j i ∈ E₀ := fun j i ↦ by
    rw [← hM_eq, ← RingHom.map_adjugate]
    exact (M₀.adjugate j i).property
  have hsys : M.mulVec (fun j ↦ (y j : F⸨X⸩)) = b := funext hy
  have hcramer := congrArg (M.adjugate.mulVec) hsys
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hcramer
  intro j
  have hj := congrFun hcramer j
  simp only [Pi.smul_apply, smul_eq_mul] at hj
  rw [show (y j : F⸨X⸩) = M.det⁻¹ * (M.adjugate.mulVec b j) by
    rw [← hj, inv_mul_cancel_left₀ hMdet]]
  refine E₀.mul_mem (E₀.inv_mem hdet_mem) ?_
  rw [Matrix.mulVec, dotProduct]
  exact E₀.sum_mem fun i _ ↦ E₀.mul_mem (hadj_mem j i) (hb i)

/-- **Linearized higher-order lifting (algebraicity).** Solutions `y : Fin m → F⟦X⟧` of a
nonsingular linear system `M *ᵥ y = b` with coefficients in the solution field `E₀` of a
nondegenerate polynomial system `P(x) = 0` are algebraic over `k[X]`. -/
theorem isAlgebraic_of_linear_system_of_jacobiDet_ne_zero {k F : Type*} [Field k] [Field F]
    [Algebra k F] [CharZero F] {m : ℕ} {P : Fin m → MvPolynomial (Fin m) k[X]}
    {x : Fin m → F⟦X⟧} (hx : ∀ i, MvPolynomial.aeval x (P i) = 0)
    (hdet : constantCoeff (MvPolynomial.jacobiMatrixAeval P x).det ≠ 0)
    {M : Matrix (Fin m) (Fin m) F⸨X⸩}
    (hM : ∀ i j, M i j ∈
      IntermediateField.adjoin (RatFunc k) (Set.range fun j ↦ (x j : F⸨X⸩)))
    (hMdet : M.det ≠ 0) {b : Fin m → F⸨X⸩}
    (hb : ∀ i, b i ∈ IntermediateField.adjoin (RatFunc k) (Set.range fun j ↦ (x j : F⸨X⸩)))
    {y : Fin m → F⟦X⟧} (hy : ∀ i, ∑ j, M i j * (y j : F⸨X⸩) = b i) :
    ∀ j : Fin m, IsAlgebraic k[X] (y j) := by
  let E₀ := IntermediateField.adjoin (RatFunc k) (Set.range fun j ↦ (x j : F⸨X⸩))
  have halg_gen : ∀ z ∈ Set.range (fun j ↦ (x j : F⸨X⸩)), IsIntegral (RatFunc k) z := by
    rintro _ ⟨j, rfl⟩
    exact isAlgebraic_iff_isIntegral.mp
      (isAlgebraic_coe_iff.mpr (isAlgebraic_of_constantCoeff_jacobiDet_ne_zero hx hdet j))
  have : Algebra.IsAlgebraic (RatFunc k) E₀ := IntermediateField.isAlgebraic_adjoin halg_gen
  have hy_mem := coe_mem_adjoin_of_linear_system x hM hMdet hb hy
  intro j
  rw [← isAlgebraic_coe_iff (k := k)]
  exact (Algebra.IsAlgebraic.isAlgebraic (⟨(y j : F⸨X⸩), hy_mem j⟩ : E₀)).algHom E₀.val

/-- **Linearized higher-order lifting (D-finiteness).** Under the hypotheses of
`isAlgebraic_of_linear_system_of_jacobiDet_ne_zero`, every component `y j` is D-finite over `k`. -/
theorem isDFinite_of_linear_system_of_jacobiDet_ne_zero {k F : Type*} [Field k] [Field F]
    [Algebra k F] [CharZero F] {m : ℕ} {P : Fin m → MvPolynomial (Fin m) k[X]}
    {x : Fin m → F⟦X⟧} (hx : ∀ i, MvPolynomial.aeval x (P i) = 0)
    (hdet : constantCoeff (MvPolynomial.jacobiMatrixAeval P x).det ≠ 0)
    {M : Matrix (Fin m) (Fin m) F⸨X⸩}
    (hM : ∀ i j, M i j ∈
      IntermediateField.adjoin (RatFunc k) (Set.range fun j ↦ (x j : F⸨X⸩)))
    (hMdet : M.det ≠ 0) {b : Fin m → F⸨X⸩}
    (hb : ∀ i, b i ∈ IntermediateField.adjoin (RatFunc k) (Set.range fun j ↦ (x j : F⸨X⸩)))
    {y : Fin m → F⟦X⟧} (hy : ∀ i, ∑ j, M i j * (y j : F⸨X⸩) = b i) :
    ∀ j : Fin m, IsDFinite k (y j) := fun j ↦
  isDFinite_of_isAlgebraic
    (isAlgebraic_of_linear_system_of_jacobiDet_ne_zero hx hdet hM hMdet hb hy j)

end PowerSeriesJacobian

/-! ### Part 5: Non-vacuity and sharpness witnesses -/

section Witnesses

private noncomputable def catalanPoly : Fin 1 → MvPolynomial (Fin 1) ℚ[X] :=
  fun _ ↦ MvPolynomial.C Polynomial.X * MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0 + 1

private lemma aeval_catalanPoly :
    ∀ i : Fin 1, MvPolynomial.aeval (fun _ ↦ catalanSeries.map (Nat.castRingHom ℚ))
      (catalanPoly i) = 0 := fun _ ↦ by
  have hcat := congrArg (PowerSeries.map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_mul, map_pow, map_one, map_X] at hcat
  have hX : algebraMap ℚ[X] ℚ⟦X⟧ Polynomial.X = X := by
    rw [algebraMap_apply', Polynomial.coe_X, map_X]
  simp only [catalanPoly, map_add, map_sub, map_mul, map_pow, map_one,
    MvPolynomial.aeval_C, MvPolynomial.aeval_X, hX]
  linear_combination hcat

private lemma constantCoeff_jacobiDet_catalanPoly :
    constantCoeff (MvPolynomial.jacobiMatrixAeval catalanPoly
      (fun _ ↦ catalanSeries.map (Nat.castRingHom ℚ))).det ≠ 0 := by
  have hp : MvPolynomial.pderiv 0 (catalanPoly 0) =
      MvPolynomial.C Polynomial.X * (2 * MvPolynomial.X 0) - 1 := by
    simp only [catalanPoly, map_add, map_sub, MvPolynomial.pderiv_one, add_zero,
      MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow,
      Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
  have hX : algebraMap ℚ[X] ℚ⟦X⟧ Polynomial.X = X := by
    rw [algebraMap_apply', Polynomial.coe_X, map_X]
  rw [Matrix.det_fin_one, MvPolynomial.jacobiMatrixAeval_apply, hp]
  simp only [map_sub, map_mul, map_one, map_ofNat, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    hX, constantCoeff_X, zero_mul, zero_sub, neg_ne_zero]
  exact one_ne_zero

/-- **Positive witness (Catalan generating function).** Applying the Jacobian criterion to the
Catalan quadratic equation `X₀² t - X₀ + 1 = 0` (`m = 1`) proves that `catalanSeries.map
(Nat.castRingHom ℚ)` is algebraic over `ℚ[X]`. -/
theorem isAlgebraic_catalanSeries_rat :
    IsAlgebraic ℚ[X] (catalanSeries.map (Nat.castRingHom ℚ)) :=
  isAlgebraic_of_constantCoeff_jacobiDet_ne_zero
    aeval_catalanPoly constantCoeff_jacobiDet_catalanPoly 0

/-- **Positive witness (Catalan generating function, D-finite).** The rational Catalan generating
series is D-finite over `ℚ`. -/
theorem isDFinite_catalanSeries_rat :
    IsDFinite ℚ (catalanSeries.map (Nat.castRingHom ℚ)) :=
  isDFinite_of_isAlgebraic isAlgebraic_catalanSeries_rat

/-- **Sharpness witness (`det J = 0`, zero equation).** On `superExpSeries`, the trivial polynomial
system `P₀ = 0` (`m = 1`) vanishes identically with zero Jacobian determinant. -/
theorem jacobiMatrixAeval_zero_superExpSeries_det :
    (MvPolynomial.jacobiMatrixAeval (fun _ : Fin 1 ↦ (0 : MvPolynomial (Fin 1) ℚ[X]))
      (fun _ ↦ superExpSeries)).det = 0 := by
  simp only [Matrix.det_fin_one, MvPolynomial.jacobiMatrixAeval_apply, map_zero]

private lemma not_isAlgebraic_superExpSeries_aux : ¬ IsAlgebraic ℚ[X] superExpSeries :=
  fun h ↦ not_isDFinite_superExpSeries (isDFinite_of_isAlgebraic h)

/-- **Sharpness witness (`det J = 0`, nonzero linear system).** The `2 × 2` system
`P₀ = P₁ = X₀ - X₁` has nonzero equations vanishing at `(superExpSeries, superExpSeries)`, yet its
Jacobian determinant vanishes and its solution coordinate `superExpSeries` fails to be algebraic
over `ℚ[X]`. -/
theorem jacobiMatrixAeval_singular_superExpSeries_det :
    let P : Fin 2 → MvPolynomial (Fin 2) ℚ[X] := fun _ ↦ MvPolynomial.X 0 - MvPolynomial.X 1
    let x : Fin 2 → ℚ⟦X⟧ := fun _ ↦ superExpSeries
    (∀ i, P i ≠ 0) ∧ (∀ i, MvPolynomial.aeval x (P i) = 0) ∧
      (MvPolynomial.jacobiMatrixAeval P x).det = 0 ∧ ¬ IsAlgebraic ℚ[X] (x 0) := by
  let P : Fin 2 → MvPolynomial (Fin 2) ℚ[X] := fun _ ↦ MvPolynomial.X 0 - MvPolynomial.X 1
  let x : Fin 2 → ℚ⟦X⟧ := fun _ ↦ superExpSeries
  refine ⟨fun _ h0 ↦ ?_, fun _ ↦ by simp, ?_, not_isAlgebraic_superExpSeries_aux⟩
  · have hc := congrArg (MvPolynomial.eval ![1, 0]) h0
    simp at hc
  · rw [Matrix.det_fin_two]
    simp

end Witnesses

end PowerSeries

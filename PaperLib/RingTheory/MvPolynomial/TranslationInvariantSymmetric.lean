module

public import PaperLib.RingTheory.MvPolynomial.DifferenceGraph
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Homogeneous

import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Order.Interval.Set.SuccPred
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.OrzechProperty
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Basis
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Translation-Invariant Symmetric Polynomials and Liptrap's Centered Power-Sum Basis

This module develops scalar translation endomorphisms on multivariate polynomials, bridges them
to `MvPolynomial.IsTranslationInvariant` (from
`PaperLib.RingTheory.MvPolynomial.DifferenceGraph`), and establishes the centering projection,
centered power sums, Liptrap's centered power-sum basis theorem, and the exact discriminant
identity in three variables.

## Main declarations

* **Scalar translation endomorphisms and bridges**:
  * `MvPolynomial.translateAlgHom`: the `R`-algebra endomorphism `X i ↦ X i + C t`.
  * `MvPolynomial.eval_translateAlgHom`, `MvPolynomial.aeval_translateAlgHom`,
    `MvPolynomial.IsTranslationInvariant.translateAlgHom`,
    `MvPolynomial.translationInvariantSubalgebra`,
    `MvPolynomial.toSubmodule_translationInvariantSubalgebra`,
    `MvPolynomial.isTranslationInvariant_iff_forall_translateAlgHom`,
    `MvPolynomial.isTranslationInvariant_iff_forall_translateAlgHom_of_algebraRat`,
    `MvPolynomial.isTranslationInvariant_iff_forall_eval`,
    `MvPolynomial.aeval_add_const_of_isTranslationInvariant`.
* **Centering projection**:
  * `MvPolynomial.meanVar`: the arithmetic mean variable `(1 / |σ|) ∑ i, X i`.
  * `MvPolynomial.centerEndo`: the centering endomorphism `X i ↦ X i - meanVar σ R`.
  * `MvPolynomial.translateAlgHom_meanVar`, `MvPolynomial.translateAlgHom_centerEndo`,
    `MvPolynomial.isTranslationInvariant_centerEndo`, `MvPolynomial.centerEndo_meanVar`,
    `MvPolynomial.centerEndo_idem`, `MvPolynomial.centerEndo_eq_self_iff`,
    `MvPolynomial.IsSymmetric.centerEndo`, `MvPolynomial.IsHomogeneous.centerEndo`,
    `MvPolynomial.centerEndo_psum_one`, `MvPolynomial.eval_centerEndo`.
* **Centered power sums**:
  * `MvPolynomial.centeredPsum`: the `ℓ`-th centered power sum
    `W_ℓ = ∑ j, (X j - meanVar σ R) ^ ℓ`.
  * `MvPolynomial.centeredPsum_eq_sum`, `MvPolynomial.centeredPsum_zero`,
    `MvPolynomial.centeredPsum_one`, `MvPolynomial.isSymmetric_centeredPsum`,
    `MvPolynomial.isHomogeneous_centeredPsum`, `MvPolynomial.isTranslationInvariant_centeredPsum`.
* **Liptrap's theorem**:
  * `MvPolynomial.symmTranslationInvariantSubalgebra`,
    `MvPolynomial.symmTranslationInvariantHomogeneousSubmodule`,
    `MvPolynomial.symmTranslationInvariantHomogeneousSubmodule_eq_pstSubmodule`,
    `MvPolynomial.algebraicIndependent_psum`,
    `MvPolynomial.adjoin_centeredPsum_Icc_eq_symmTranslationInvariantSubalgebra`,
    `MvPolynomial.algebraicIndependent_centeredPsum`,
    `MvPolynomial.centeredExponents`, `MvPolynomial.mem_centeredExponents_iff`,
    `MvPolynomial.centeredPsumMonomial`, `MvPolynomial.centeredPsumBasis`.
* **Discriminant polynomial and `n = 3` identity**:
  * `MvPolynomial.diffProdPoly`, `MvPolynomial.diffProdPoly_def`,
    `MvPolynomial.isSymmetric_diffProdPoly`, `MvPolynomial.isHomogeneous_diffProdPoly`,
    `MvPolynomial.isTranslationInvariant_diffProdPoly`, `MvPolynomial.diffProdPoly_fin_three_eq`,
    `MvPolynomial.diffProdPoly_fin_two_eq`, `MvPolynomial.not_isTranslationInvariant_X_add_X`.

## References

* Riccardo Camerlo, Carla Massaza, *Reducibility by polynomial functions*, arXiv:2301.12771
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MvPolynomial

/-! ### 1. Translation Invariance -/

section TranslationInvariant

variable {σ R : Type*}

section CommSemiring

variable [CommSemiring R]

variable (σ R) in
/-- The `R`-algebra endomorphism translating every variable by a constant `t : R`, sending
`X i ↦ X i + C t`. -/
noncomputable def translateAlgHom (t : R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun i ↦ X i + C t

/-- Definitional unfolding of `MvPolynomial.translateAlgHom`. -/
theorem translateAlgHom_def (t : R) :
    translateAlgHom σ R t = aeval fun i ↦ X i + C t :=
  rfl

@[simp, grind =]
theorem translateAlgHom_X (t : R) (i : σ) :
    translateAlgHom σ R t (X i) = X i + C t :=
  aeval_X _ i

@[grind =]
theorem translateAlgHom_C (t r : R) :
    translateAlgHom σ R t (C r : MvPolynomial σ R) = C r :=
  aeval_C _ r

@[simp, grind =]
theorem translateAlgHom_zero :
    translateAlgHom σ R (0 : R) = AlgHom.id R (MvPolynomial σ R) :=
  algHom_ext fun _ ↦ by simp

theorem translateAlgHom_comp (s t : R) :
    (translateAlgHom σ R s).comp (translateAlgHom σ R t) = translateAlgHom σ R (s + t) := by
  refine algHom_ext fun i ↦ ?_
  simp only [AlgHom.comp_apply, translateAlgHom_X, map_add, translateAlgHom_C]; ring

@[simp]
theorem translateAlgHom_translateAlgHom (s t : R) (p : MvPolynomial σ R) :
    translateAlgHom σ R s (translateAlgHom σ R t p) = translateAlgHom σ R (s + t) p := by
  rw [← AlgHom.comp_apply, translateAlgHom_comp]

/-- Evaluating the shifted polynomial `translateAlgHom σ R t p` at `a : σ → R` equals evaluating
`p` at `fun i ↦ a i + t`. -/
@[simp]
theorem eval_translateAlgHom (t : R) (a : σ → R) (p : MvPolynomial σ R) :
    eval a (translateAlgHom σ R t p) = eval (fun i ↦ a i + t) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- Evaluating `translateAlgHom σ R t p` in any commutative `R`-algebra `S` along `f : σ → S`
equals evaluating `p` at `fun i ↦ f i + algebraMap R S t`. -/
theorem aeval_translateAlgHom {S : Type*} [CommSemiring S] [Algebra R S]
    (t : R) (f : σ → S) (p : MvPolynomial σ R) :
    aeval f (translateAlgHom σ R t p) = aeval (fun i ↦ f i + algebraMap R S t) p := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine algHom_ext fun i ↦ ?_
  simp

end CommSemiring

section CommRing

variable [CommRing R]

/-- Any translation-invariant polynomial is fixed by every scalar translation endomorphism
`translateAlgHom σ R t`. -/
theorem IsTranslationInvariant.translateAlgHom {p : MvPolynomial σ R}
    (hp : p.IsTranslationInvariant) (t : R) :
    MvPolynomial.translateAlgHom σ R t p = p := by
  rw [translateAlgHom_def]
  simpa [aeval_X_left] using hp.aeval_add_const (fun i ↦ (X i : MvPolynomial σ R)) (C t)

variable (σ R) in
/-- The `R`-subalgebra of translation-invariant polynomials in `MvPolynomial σ R`. -/
noncomputable def translationInvariantSubalgebra : Subalgebra R (MvPolynomial σ R) where
  carrier := Set.ofPred IsTranslationInvariant
  algebraMap_mem' r := isTranslationInvariant_C r
  mul_mem' ha hb := ha.mul hb
  add_mem' ha hb := ha.add hb

/-- Definitional unfolding of `MvPolynomial.translationInvariantSubalgebra`. -/
theorem translationInvariantSubalgebra_def :
    translationInvariantSubalgebra σ R =
      { carrier := Set.ofPred IsTranslationInvariant
        algebraMap_mem' := fun r ↦ isTranslationInvariant_C r
        mul_mem' := fun ha hb ↦ ha.mul hb
        add_mem' := fun ha hb ↦ ha.add hb } :=
  rfl

@[simp, grind =]
theorem mem_translationInvariantSubalgebra (p : MvPolynomial σ R) :
    p ∈ translationInvariantSubalgebra σ R ↔ p.IsTranslationInvariant :=
  Iff.rfl

@[simp]
theorem toSubmodule_translationInvariantSubalgebra :
    (translationInvariantSubalgebra σ R).toSubmodule = translationInvariantSubmodule σ R := by
  ext p
  simp [mem_translationInvariantSubmodule_iff]

/-- If `p : MvPolynomial σ R` is translation invariant over a commutative ring `R`, then
shifting variables by a uniform element `s : S` in any commutative `R`-algebra `S` preserves
`aeval` evaluation. -/
theorem aeval_add_const_of_isTranslationInvariant {S : Type*} [CommRing S] [Algebra R S]
    {p : MvPolynomial σ R} (hp : p.IsTranslationInvariant) (f : σ → S) (s : S) :
    aeval (fun i ↦ f i + s) p = aeval f p :=
  hp.aeval_add_const f s

private lemma eval_C_translationDefect (p : MvPolynomial σ R) (t : R) :
    Polynomial.eval (C t)
        (aeval (fun i : σ ↦ Polynomial.C (X i : MvPolynomial σ R) + Polynomial.X) p -
          Polynomial.C p) =
      translateAlgHom σ R t p - p := by
  let ev : Polynomial (MvPolynomial σ R) →ₐ[R] MvPolynomial σ R :=
    { toRingHom := Polynomial.evalRingHom (C t)
      commutes' := fun r ↦ by
        simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
          MonoidHom.coe_ofClass, Polynomial.coe_evalRingHom, ← algebraMap_eq,
          Polynomial.algebraMap_apply, Polynomial.eval_C] }
  have hcomp :
      ev.comp (aeval (fun i : σ ↦ Polynomial.C (X i : MvPolynomial σ R) + Polynomial.X)) =
        translateAlgHom σ R t := by
    refine algHom_ext fun i ↦ ?_
    simp [ev, translateAlgHom_X]
  have hev : ∀ q : Polynomial (MvPolynomial σ R), ev q = Polynomial.eval (C t) q := fun _ ↦ rfl
  rw [← hev, map_sub, ← AlgHom.comp_apply, hcomp]
  change translateAlgHom σ R t p - Polynomial.eval (C t) (Polynomial.C p) = _
  rw [Polynomial.eval_C]

end CommRing

section InfiniteDomain

/-- Over an infinite field `k`, formal translation invariance is equivalent to invariance under
every scalar translation endomorphism `translateAlgHom σ k t`. -/
theorem isTranslationInvariant_iff_forall_translateAlgHom {k : Type*} [Field k] [Infinite k]
    (p : MvPolynomial σ k) :
    p.IsTranslationInvariant ↔ ∀ t : k, translateAlgHom σ k t p = p := by
  refine ⟨fun hp t ↦ hp.translateAlgHom t, fun h ↦ ?_⟩
  rw [isTranslationInvariant_def, ← sub_eq_zero]
  set Q : Polynomial (MvPolynomial σ k) :=
    aeval (fun i : σ ↦ Polynomial.C (X i : MvPolynomial σ k) + Polynomial.X) p - Polynomial.C p
  have hQ_eval : ∀ t : k, Polynomial.eval (C t) Q = 0 := fun t ↦ by
    rw [eval_C_translationDefect, h t, sub_self]
  ext j μ
  simp only [AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply]
  let cμ : Polynomial k :=
    ∑ i ∈ Q.support, Polynomial.C ((Q.coeff i).coeff μ) * Polynomial.X ^ i
  have hcμ_eval : ∀ t : k, cμ.eval t = (Polynomial.eval (C t) Q).coeff μ := fun t ↦ by
    rw [← Polynomial.coe_evalRingHom t]
    conv_rhs => rw [Polynomial.eval_eq_sum, Polynomial.sum_def, ← lcoeff_apply]
    simp only [cμ, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      Polynomial.eval_X, lcoeff_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← C_pow, mul_comm (Q.coeff i) (C (t ^ i)), coeff_C_mul, mul_comm]
  have hcμ_zero : cμ = 0 := Polynomial.eq_zero_of_infinite_isRoot cμ
    (Set.infinite_univ.mono fun t _ ↦ by
      simp [Polynomial.IsRoot.def, hcμ_eval, hQ_eval])
  have hcμ_coeff := congrArg (Polynomial.lcoeff k j) hcμ_zero
  simp only [cμ, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow,
    map_zero, Finset.sum_ite_eq] at hcμ_coeff
  split_ifs at hcμ_coeff with hj
  · exact hcμ_coeff
  · simp [Polynomial.notMem_support_iff.mp hj]

/-- Over an infinite field `k`, translation invariance is equivalent to invariance of polynomial
evaluation under uniform shifts `a i ↦ a i + t`. -/
theorem isTranslationInvariant_iff_forall_eval {k : Type*} [Field k] [Infinite k]
    (p : MvPolynomial σ k) :
    p.IsTranslationInvariant ↔ ∀ (a : σ → k) (t : k), eval (fun i ↦ a i + t) p = eval a p := by
  rw [isTranslationInvariant_iff_forall_translateAlgHom]
  constructor
  · intro hp a t
    rw [← eval_translateAlgHom, hp t]
  · intro h t
    refine MvPolynomial.funext fun a ↦ ?_
    rw [eval_translateAlgHom, h a t]

end InfiniteDomain

section RatAlgebra

/-- Over any commutative `ℚ`-algebra `R`, formal translation invariance is equivalent to
invariance under every scalar translation endomorphism `translateAlgHom σ R t`. -/
theorem isTranslationInvariant_iff_forall_translateAlgHom_of_algebraRat [CommRing R] [Algebra ℚ R]
    (p : MvPolynomial σ R) :
    p.IsTranslationInvariant ↔ ∀ t : R, translateAlgHom σ R t p = p := by
  refine ⟨fun hp t ↦ hp.translateAlgHom t, fun h ↦ ?_⟩
  rw [isTranslationInvariant_def, ← sub_eq_zero]
  rcases subsingleton_or_nontrivial R with _ | _
  · have : Subsingleton (MvPolynomial σ R) := subsingleton_of_zero_eq_one <| by
      rw [← C_0, ← C_1, Subsingleton.elim (0 : R) 1]
    exact Subsingleton.elim _ _
  set Q : Polynomial (MvPolynomial σ R) :=
    aeval (fun i : σ ↦ Polynomial.C (X i : MvPolynomial σ R) + Polynomial.X) p - Polynomial.C p
  have hQ_zero : ∀ (m : ℕ) (P : Polynomial (MvPolynomial σ R)),
      (∀ q : ℕ, m ≤ q → Polynomial.eval (C (algebraMap ℚ R q)) P = 0) → P = 0 := by
    intro m P hP
    induction hdeg : P.natDegree using Nat.strong_induction_on generalizing m P with
    | _ d ih =>
      by_cases hP0 : P = 0
      · exact hP0
      rcases eq_or_ne d 0 with rfl | hd0
      · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg] at hP ⊢
        simpa using hP m le_rfl
      · let r : MvPolynomial σ R := C (algebraMap ℚ R m)
        have hm : P.IsRoot r := hP m le_rfl
        obtain ⟨P', hPP'⟩ := Polynomial.dvd_iff_isRoot.mpr hm
        have hP'0 : P' ≠ 0 := by
          rintro rfl
          rw [mul_zero] at hPP'
          exact hP0 hPP'
        have hP'deg : P'.natDegree < d := by
          have hdeg' : P.natDegree = 1 + P'.natDegree := by
            rw [hPP', (Polynomial.monic_X_sub_C r).natDegree_mul' hP'0,
              Polynomial.natDegree_X_sub_C]
          omega
        have hP'_eval : ∀ q : ℕ, m + 1 ≤ q → Polynomial.eval (C (algebraMap ℚ R q)) P' = 0 := by
          intro q hq
          have hqq := hP q (by omega)
          rw [hPP', Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C] at hqq
          have hdiff :
              C (algebraMap ℚ R (q : ℚ)) - r = C (algebraMap ℚ R ((q - m : ℕ) : ℚ)) := by
            have hqm : (q : ℚ) - (m : ℚ) = ((q - m : ℕ) : ℚ) := by
              rw [Nat.cast_sub (by omega)]
            simp only [r, ← map_sub, ← hqm]
          have hunit : IsUnit (C (algebraMap ℚ R (q : ℚ)) - r) := by
            rw [hdiff]
            have hu : IsUnit ((q - m : ℕ) : R) :=
              TauCeti.isUnit_natCast_of_ne_zero ℚ (by omega)
            simpa [map_natCast] using hu.map (C : R →+* MvPolynomial σ R)
          exact hunit.mul_right_eq_zero.mp hqq
        have hP'zero := ih P'.natDegree hP'deg (m + 1) P' hP'_eval rfl
        rw [hPP', hP'zero, mul_zero]
  refine hQ_zero 0 Q fun q _ ↦ ?_
  rw [eval_C_translationDefect, h _, sub_self]

end RatAlgebra

end TranslationInvariant

/-! ### 2. Centering Projection -/

section CenterEndo

variable (σ R : Type*) [Fintype σ] [CommRing R] [Algebra ℚ R]

/-- The arithmetic mean variable `(1 / |σ|) ∑ i, X i` in `MvPolynomial σ R`. -/
noncomputable def meanVar : MvPolynomial σ R :=
  C (algebraMap ℚ R (Fintype.card σ : ℚ)⁻¹) * ∑ i : σ, X i

/-- Definitional unfolding of `MvPolynomial.meanVar`. -/
theorem meanVar_def :
    meanVar σ R = C (algebraMap ℚ R (Fintype.card σ : ℚ)⁻¹) * ∑ i : σ, X i :=
  rfl

/-- The centering `R`-algebra endomorphism `X i ↦ X i - meanVar σ R`. -/
noncomputable def centerEndo : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun i ↦ X i - meanVar σ R

/-- Definitional unfolding of `MvPolynomial.centerEndo`. -/
theorem centerEndo_def :
    centerEndo σ R = aeval fun i ↦ X i - meanVar σ R :=
  rfl

@[simp, grind =]
theorem centerEndo_X (i : σ) :
    centerEndo σ R (X i) = X i - meanVar σ R :=
  aeval_X _ i

@[grind =]
theorem centerEndo_C (r : R) :
    centerEndo σ R (C r : MvPolynomial σ R) = C r :=
  aeval_C _ r

variable {σ R}

theorem meanVar_isSymmetric : (meanVar σ R).IsSymmetric := by
  rw [meanVar_def]
  exact (IsSymmetric.C _).mul (by simpa [psum_one] using psum_isSymmetric σ R 1)

theorem isHomogeneous_meanVar : (meanVar σ R).IsHomogeneous 1 := by
  rw [meanVar_def]
  exact (IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_X R i).C_mul _

/-- `centerEndo σ R` preserves symmetry. -/
theorem IsSymmetric.centerEndo {p : MvPolynomial σ R} (hp : p.IsSymmetric) :
    (centerEndo σ R p).IsSymmetric := by
  intro e
  rw [centerEndo_def, rename_eq_aeval, ← AlgHom.comp_apply, comp_aeval]
  have hm : aeval (X ∘ ⇑e) (meanVar σ R) = meanVar σ R := by
    rw [← rename_eq_aeval]
    exact meanVar_isSymmetric e
  have hcomm :
      (aeval fun i ↦ aeval (X ∘ ⇑e) (X i - meanVar σ R)) =
        (aeval fun i ↦ X i - meanVar σ R).comp (rename (R := R) ⇑e) := by
    refine algHom_ext fun i ↦ ?_
    simp only [map_sub, aeval_X, Function.comp_apply, AlgHom.coe_comp, rename_X, hm]
  rw [hcomm, AlgHom.comp_apply, hp e]

/-- `centerEndo σ R` preserves homogeneity of any degree `d`. -/
theorem IsHomogeneous.centerEndo {p : MvPolynomial σ R} {d : ℕ} (hp : p.IsHomogeneous d) :
    (centerEndo σ R p).IsHomogeneous d := by
  rw [centerEndo_def, ← one_mul d]
  exact hp.aeval _ fun i ↦ (isHomogeneous_X R i).sub isHomogeneous_meanVar

/-- Evaluating `centerEndo σ R p` at `a : σ → R` equals evaluating `p` at the centered tuple
`fun i ↦ a i - (Fintype.card σ : ℚ)⁻¹ • ∑ j, a j`. -/
@[simp]
theorem eval_centerEndo (a : σ → R) (p : MvPolynomial σ R) :
    eval a (centerEndo σ R p) = eval (fun i ↦ a i - (Fintype.card σ : ℚ)⁻¹ • ∑ j, a j) p := by
  have hev : ∀ i : σ,
      eval a (X i - meanVar σ R) = a i - (Fintype.card σ : ℚ)⁻¹ • ∑ j, a j := by
    intro i
    simp only [meanVar_def, map_sub, map_mul, eval_X, eval_C, map_sum, Algebra.smul_def]
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, hev i]

section Nonempty

variable [Nonempty σ]

private theorem inv_card_mul_card_C :
    C (algebraMap ℚ R (Fintype.card σ : ℚ)⁻¹) * (Fintype.card σ : MvPolynomial σ R) = 1 := by
  have hcard : (Fintype.card σ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hnat : (Fintype.card σ : MvPolynomial σ R) =
      C (algebraMap ℚ R (Fintype.card σ : ℚ)) := by
    simp
  rw [hnat, ← C_mul, ← map_mul, inv_mul_cancel₀ hcard, map_one, C_1]

@[simp]
theorem translateAlgHom_meanVar (t : R) :
    translateAlgHom σ R t (meanVar σ R) = meanVar σ R + C t := by
  rw [meanVar_def, map_mul, translateAlgHom_C, map_sum]
  simp only [translateAlgHom_X, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_add]
  rw [← mul_assoc, inv_card_mul_card_C, one_mul, ← meanVar_def]

@[simp]
theorem translateAlgHom_centerEndo (t : R) (p : MvPolynomial σ R) :
    translateAlgHom σ R t (centerEndo σ R p) = centerEndo σ R p := by
  rw [← AlgHom.comp_apply]
  have hcomp : (translateAlgHom σ R t).comp (centerEndo σ R) = centerEndo σ R := by
    refine algHom_ext fun i ↦ ?_
    simp only [AlgHom.comp_apply, centerEndo_X, map_sub, translateAlgHom_X, translateAlgHom_meanVar]
    ring
  rw [hcomp]

/-- Every polynomial in the image of `centerEndo` is translation invariant. -/
theorem isTranslationInvariant_centerEndo (p : MvPolynomial σ R) :
    (centerEndo σ R p).IsTranslationInvariant :=
  (isTranslationInvariant_iff_forall_translateAlgHom_of_algebraRat _).mpr fun t ↦
    translateAlgHom_centerEndo t p

@[simp]
theorem centerEndo_meanVar : centerEndo σ R (meanVar σ R) = 0 := by
  rw [meanVar_def, map_mul, centerEndo_C, map_sum]
  simp only [centerEndo_X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_sub]
  rw [← mul_assoc, inv_card_mul_card_C, one_mul, ← meanVar_def, sub_self]

/-- `centerEndo σ R` is idempotent. -/
@[simp]
theorem centerEndo_idem (p : MvPolynomial σ R) :
    centerEndo σ R (centerEndo σ R p) = centerEndo σ R p := by
  rw [← AlgHom.comp_apply]
  have hcomp : (centerEndo σ R).comp (centerEndo σ R) = centerEndo σ R := by
    refine algHom_ext fun i ↦ ?_
    simp only [AlgHom.comp_apply, centerEndo_X, map_sub, centerEndo_meanVar, sub_zero]
  rw [hcomp]

/-- `∑ i, X i = (Fintype.card σ : MvPolynomial σ R) * meanVar σ R`. -/
theorem sum_X_eq_card_mul_meanVar :
    (∑ i : σ, X i : MvPolynomial σ R) = (Fintype.card σ : MvPolynomial σ R) * meanVar σ R := by
  rw [meanVar_def]
  calc
    (∑ i : σ, X i : MvPolynomial σ R) = 1 * ∑ i : σ, X i := (one_mul _).symm
    _ = (C (algebraMap ℚ R (Fintype.card σ : ℚ)⁻¹) * (Fintype.card σ : MvPolynomial σ R)) *
          ∑ i : σ, X i := by
      rw [inv_card_mul_card_C]
    _ = (Fintype.card σ : MvPolynomial σ R) *
          (C (algebraMap ℚ R (Fintype.card σ : ℚ)⁻¹) * ∑ i : σ, X i) := by
      ring

/-- `centerEndo σ R` kills the first power sum `psum σ R 1 = ∑ i, X i`. -/
theorem centerEndo_psum_one : centerEndo σ R (psum σ R 1) = 0 := by
  rw [psum_one, sum_X_eq_card_mul_meanVar, map_mul, centerEndo_meanVar, mul_zero]

/-- Over any commutative `ℚ`-algebra `R` (in particular any field of characteristic zero), a
polynomial is fixed by `centerEndo` if and only if it is translation invariant. -/
theorem centerEndo_eq_self_iff {p : MvPolynomial σ R} :
    centerEndo σ R p = p ↔ p.IsTranslationInvariant := by
  constructor
  · intro hp
    rw [← hp]
    exact isTranslationInvariant_centerEndo p
  · intro hp
    rw [centerEndo_def]
    simpa only [aeval_X_left_apply, sub_eq_add_neg] using
      hp.aeval_add_const X (-meanVar σ R)

end Nonempty

end CenterEndo

/-! ### 3. Centered Power Sums -/

section CenteredPsum

variable (σ R : Type*) [Fintype σ] [CommRing R] [Algebra ℚ R]

/-- The `ℓ`-th centered power sum `W_ℓ = ∑ j, (X j - meanVar σ R) ^ ℓ` in `MvPolynomial σ R`. -/
noncomputable def centeredPsum (ℓ : ℕ) : MvPolynomial σ R :=
  centerEndo σ R (psum σ R ℓ)

/-- Definitional unfolding of `MvPolynomial.centeredPsum`. -/
theorem centeredPsum_def (ℓ : ℕ) :
    centeredPsum σ R ℓ = centerEndo σ R (psum σ R ℓ) :=
  rfl

/-- Explicit expansion `centeredPsum σ R ℓ = ∑ j : σ, (X j - meanVar σ R) ^ ℓ`. -/
theorem centeredPsum_eq_sum (ℓ : ℕ) :
    centeredPsum σ R ℓ = ∑ j : σ, (X j - meanVar σ R) ^ ℓ := by
  simp [centeredPsum_def, psum, map_sum, map_pow, centerEndo_X]

@[simp]
theorem centeredPsum_zero :
    centeredPsum σ R 0 = Fintype.card σ := by
  simp [centeredPsum_def, psum_zero]

@[simp]
theorem centeredPsum_one [Nonempty σ] :
    centeredPsum σ R 1 = 0 := by
  rw [centeredPsum_def, centerEndo_psum_one]

variable {σ R}

/-- Every centered power sum `centeredPsum σ R ℓ` is symmetric. -/
theorem isSymmetric_centeredPsum (ℓ : ℕ) :
    (centeredPsum σ R ℓ).IsSymmetric :=
  (psum_isSymmetric σ R ℓ).centerEndo

/-- Every centered power sum `centeredPsum σ R ℓ` is homogeneous of degree `ℓ`. -/
theorem isHomogeneous_centeredPsum (ℓ : ℕ) :
    (centeredPsum σ R ℓ).IsHomogeneous ℓ := by
  rw [centeredPsum_def]
  exact (TauCeti.isHomogeneous_psum R ℓ).centerEndo

/-- For nonempty `σ`, every centered power sum `centeredPsum σ R ℓ` is translation invariant. -/
theorem isTranslationInvariant_centeredPsum [Nonempty σ] (ℓ : ℕ) :
    (centeredPsum σ R ℓ).IsTranslationInvariant :=
  isTranslationInvariant_centerEndo (psum σ R ℓ)

end CenteredPsum

/-! ### 4. Liptrap's Centered Power-Sum Basis Theorem -/

section LiptrapTheorem

section SubalgebraAndSubmodule

variable (σ R : Type*) [CommRing R]

/-- The `R`-subalgebra of symmetric and translation-invariant polynomials in `MvPolynomial σ R`. -/
noncomputable def symmTranslationInvariantSubalgebra : Subalgebra R (MvPolynomial σ R) :=
  symmetricSubalgebra σ R ⊓ translationInvariantSubalgebra σ R

/-- Definitional unfolding of `MvPolynomial.symmTranslationInvariantSubalgebra`. -/
theorem symmTranslationInvariantSubalgebra_def :
    symmTranslationInvariantSubalgebra σ R =
      symmetricSubalgebra σ R ⊓ translationInvariantSubalgebra σ R :=
  rfl

@[simp, grind =]
theorem mem_symmTranslationInvariantSubalgebra (p : MvPolynomial σ R) :
    p ∈ symmTranslationInvariantSubalgebra σ R ↔ p.IsSymmetric ∧ p.IsTranslationInvariant :=
  Iff.rfl

/-- The `R`-submodule of symmetric, translation-invariant, and degree-`d` homogeneous
polynomials in `MvPolynomial σ R`. -/
noncomputable def symmTranslationInvariantHomogeneousSubmodule (d : ℕ) :
    Submodule R (MvPolynomial σ R) :=
  TauCeti.symmetricHomogeneousSubmodule σ R d ⊓
    (translationInvariantSubalgebra σ R).toSubmodule

/-- Definitional unfolding of `MvPolynomial.symmTranslationInvariantHomogeneousSubmodule`. -/
theorem symmTranslationInvariantHomogeneousSubmodule_def (d : ℕ) :
    symmTranslationInvariantHomogeneousSubmodule σ R d =
      TauCeti.symmetricHomogeneousSubmodule σ R d ⊓
        (translationInvariantSubalgebra σ R).toSubmodule :=
  rfl

@[simp, grind =]
theorem mem_symmTranslationInvariantHomogeneousSubmodule (d : ℕ) (p : MvPolynomial σ R) :
    p ∈ symmTranslationInvariantHomogeneousSubmodule σ R d ↔
      p.IsSymmetric ∧ p.IsHomogeneous d ∧ p.IsTranslationInvariant := by
  simp only [symmTranslationInvariantHomogeneousSubmodule_def, Submodule.mem_inf,
    TauCeti.mem_symmetricHomogeneousSubmodule, Subalgebra.mem_toSubmodule,
    mem_translationInvariantSubalgebra, and_assoc]

/-- The homogeneous symmetric translation-invariant submodule equals
`MvPolynomial.pstSubmodule`. -/
theorem symmTranslationInvariantHomogeneousSubmodule_eq_pstSubmodule (d : ℕ) :
    symmTranslationInvariantHomogeneousSubmodule σ R d = pstSubmodule σ R d := by
  rw [symmTranslationInvariantHomogeneousSubmodule_def, pstSubmodule_def,
    toSubmodule_translationInvariantSubalgebra]

end SubalgebraAndSubmodule

section PowerSumIndependence

variable {σ R : Type*} [Fintype σ] [CommRing R]

private theorem psum_mem_adjoin_esymm_Icc (n k : ℕ) (hk : k ≤ n) :
    psum σ R k ∈ Algebra.adjoin R (Set.range fun i : Fin n ↦ esymm σ R ((i : ℕ) + 1)) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp only [psum_zero]
      exact Subalgebra.natCast_mem _ _
    · rw [psum_eq_mul_esymm_sub_sum σ R k hk0]
      refine Subalgebra.sub_mem _ ?_ (Subalgebra.sum_mem _ fun a ha ↦ ?_)
      · refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _
          (Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _)
          (Subalgebra.natCast_mem _ _)) ?_
        have hlt : k - 1 < n := by omega
        refine Algebra.subset_adjoin ⟨⟨k - 1, hlt⟩, ?_⟩
        dsimp only
        rw [Nat.sub_add_cancel hk0]
      · rw [Finset.mem_filter, Finset.mem_antidiagonal, Set.mem_Ioo] at ha
        refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _
          (Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _) ?_) ?_
        · have ha1_pos : 0 < a.1 := ha.2.1
          have hlt : a.1 - 1 < n := by omega
          refine Algebra.subset_adjoin ⟨⟨a.1 - 1, hlt⟩, ?_⟩
          dsimp only
          rw [Nat.sub_add_cancel ha1_pos]
        · have ha2 : a.2 ≤ n := (Nat.le_add_left a.2 a.1 |>.trans_eq ha.1).trans hk
          exact ih a.2 (by have := ha.2.1; omega) ha2

/-- Over a commutative `ℚ`-algebra `R`, the power sums `p₁, …, pₙ` (`n ≤ |σ|`) are
algebraically independent over `R`. -/
theorem algebraicIndependent_psum [Algebra ℚ R] {n : ℕ} (hn : n ≤ Fintype.card σ) :
    AlgebraicIndependent R (fun i : Fin n ↦ psum σ R ((i : ℕ) + 1)) := by
  classical
  let A_e : Subalgebra R (MvPolynomial σ R) :=
    Algebra.adjoin R (Set.range fun i : Fin n ↦ esymm σ R ((i : ℕ) + 1))
  let A_p : Subalgebra R (MvPolynomial σ R) :=
    Algebra.adjoin R (Set.range fun i : Fin n ↦ psum σ R ((i : ℕ) + 1))
  have hAe_le_Ap : A_e ≤ A_p := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    refine Algebra.adjoin_mono ?_ (TauCeti.esymm_mem_adjoin_psum σ R ((i : ℕ) + 1))
    rintro _ ⟨k, hk, rfl⟩
    rw [Set.mem_Icc] at hk
    have hk_pos : 0 < k := hk.1
    have hlt : k - 1 < n := by
      have hi : (i : ℕ) < n := i.isLt
      have hk_le : k ≤ n := hk.2.trans hi
      omega
    refine ⟨⟨k - 1, hlt⟩, ?_⟩
    dsimp only
    rw [Nat.sub_add_cancel hk_pos]
  have hAp_le_Ae : A_p ≤ A_e := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    exact psum_mem_adjoin_esymm_Icc n ((i : ℕ) + 1) i.isLt
  have he_ai : AlgebraicIndependent R (fun i : Fin n ↦ esymm σ R ((i : ℕ) + 1)) :=
    algebraicIndependent_esymm R hn
  have hf_ex : ∀ i : Fin n, ∃ q : MvPolynomial (Fin n) R,
      aeval (fun j : Fin n ↦ psum σ R ((j : ℕ) + 1)) q = esymm σ R ((i : ℕ) + 1) := by
    intro i
    have hmem :
        esymm σ R ((i : ℕ) + 1) ∈
          (aeval (R := R) (fun j : Fin n ↦ psum σ R ((j : ℕ) + 1))).range := by
      rw [aeval_range]
      exact hAe_le_Ap (Algebra.subset_adjoin ⟨i, rfl⟩)
    exact hmem
  choose f hf using hf_ex
  let g : Fin n → MvPolynomial (Fin n) R := fun i ↦
    he_ai.repr ⟨psum σ R ((i : ℕ) + 1), hAp_le_Ae (Algebra.subset_adjoin ⟨i, rfl⟩)⟩
  have hg : ∀ i : Fin n, aeval (fun j : Fin n ↦ esymm σ R ((j : ℕ) + 1)) (g i) =
      psum σ R ((i : ℕ) + 1) := fun i ↦
    he_ai.aeval_repr ⟨psum σ R ((i : ℕ) + 1), hAp_le_Ae (Algebra.subset_adjoin ⟨i, rfl⟩)⟩
  have hcomp_p : (aeval (fun j : Fin n ↦ esymm σ R ((j : ℕ) + 1))).comp (aeval g) =
      aeval (fun j : Fin n ↦ psum σ R ((j : ℕ) + 1)) := by
    refine algHom_ext fun i ↦ ?_
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    exact hg i
  have hgf : (aeval g).comp (aeval f) = AlgHom.id R (MvPolynomial (Fin n) R) := by
    refine algHom_ext fun i ↦ ?_
    apply algebraicIndependent_iff_injective_aeval.mp he_ai
    rw [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, aeval_X]
    have h1 : (aeval fun j : Fin n ↦ esymm σ R ((j : ℕ) + 1)) ((aeval g) (f i)) =
        ((aeval fun j : Fin n ↦ esymm σ R ((j : ℕ) + 1)).comp (aeval g)) (f i) := rfl
    rw [h1, hcomp_p, hf]
  let w : Fin n → ℕ := fun i ↦ (i : ℕ) + 1
  have hg_hom : ∀ i : Fin n, (g i).IsWeightedHomogeneous w (w i) := by
    intro i
    have hp_hom : (aeval (fun j : Fin n ↦ esymm σ R ((j : ℕ) + 1)) (g i)).IsHomogeneous (w i) := by
      rw [hg]
      exact TauCeti.isHomogeneous_psum R (w i)
    exact isWeightedHomogeneous_of_isHomogeneous_aeval (w := w)
      (fun j ↦ isHomogeneous_esymm (w j))
      (algebraicIndependent_iff_injective_aeval.mp he_ai) hp_hom
  have hinj_g : Function.Injective (aeval (R := R) g) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    suffices hdeg : ∀ d : ℕ, weightedHomogeneousComponent w d p = 0 by
      rw [← sum_weightedHomogeneousComponent w p]
      exact finsum_eq_zero_of_forall_eq_zero hdeg
    intro d
    let M : Submodule R (MvPolynomial (Fin n) R) := weightedHomogeneousSubmodule R w d
    have hM_fg : Module.Finite R M := by
      rw [Module.Finite.iff_fg]
      exact weightedHomogeneousSubmodule_fg R w (fun i ↦ Nat.succ_ne_zero i) d
    let Φ : M →ₗ[R] M :=
      (aeval (R := R) g).toLinearMap.restrict fun q hq ↦
        (mem_weightedHomogeneousSubmodule R w d _).mpr
          (((mem_weightedHomogeneousSubmodule R w d _).mp hq).aeval hg_hom)
    have hΦ_surj : Function.Surjective Φ := by
      rintro ⟨y, hy⟩
      refine ⟨⟨weightedHomogeneousComponent w d (aeval f (y : MvPolynomial (Fin n) R)),
        weightedHomogeneousComponent_mem w _ d⟩, Subtype.ext ?_⟩
      change aeval g (weightedHomogeneousComponent w d (aeval f (y : MvPolynomial (Fin n) R))) =
        (y : MvPolynomial (Fin n) R)
      rw [← weightedHomogeneousComponent_aeval hg_hom]
      have hgy : aeval g (aeval f (y : MvPolynomial (Fin n) R)) = y := by
        rw [← AlgHom.comp_apply, hgf, AlgHom.id_apply]
      rw [hgy]
      exact weightedHomogeneousComponent_eq_self ((mem_weightedHomogeneousSubmodule R w d _).mp hy)
    have hΦ_inj : Function.Injective Φ :=
      OrzechProperty.injective_of_surjective_endomorphism Φ hΦ_surj
    have hp_d :
        Φ ⟨weightedHomogeneousComponent w d p, weightedHomogeneousComponent_mem w p d⟩ = Φ 0 := by
      rw [map_zero]
      apply Subtype.ext
      change aeval g (weightedHomogeneousComponent w d p) = 0
      rw [← weightedHomogeneousComponent_aeval hg_hom, hp, map_zero]
    exact congrArg Subtype.val (hΦ_inj hp_d)
  rw [algebraicIndependent_iff_injective_aeval, ← hcomp_p, AlgHom.coe_comp]
  exact (algebraicIndependent_iff_injective_aeval.mp he_ai).comp hinj_g

end PowerSumIndependence

section LiptrapCore

variable {σ R : Type*} [Fintype σ] [Nonempty σ] [CommRing R] [Algebra ℚ R]

/-- **Liptrap's subalgebra generation theorem**: over any commutative `ℚ`-algebra `R` (in
particular any field of characteristic zero) and finite nonempty variable set `σ`, the centered
power sums `W₂, …, W_{|σ|}` generate `symmTranslationInvariantSubalgebra σ R`. -/
theorem adjoin_centeredPsum_Icc_eq_symmTranslationInvariantSubalgebra :
    Algebra.adjoin R (centeredPsum σ R '' Set.Icc 2 (Fintype.card σ)) =
      symmTranslationInvariantSubalgebra σ R := by
  refine le_antisymm (Algebra.adjoin_le ?_) fun p hp ↦ ?_
  · rintro _ ⟨ℓ, _, rfl⟩
    exact (mem_symmTranslationInvariantSubalgebra _ _ _).mpr
      ⟨isSymmetric_centeredPsum ℓ, isTranslationInvariant_centeredPsum ℓ⟩
  · obtain ⟨hsymm, htrans⟩ := (mem_symmTranslationInvariantSubalgebra _ _ _).mp hp
    have hmem : p ∈ Algebra.adjoin R (psum σ R '' Set.Icc 1 (Fintype.card σ)) := by
      rw [TauCeti.adjoin_psum_Icc_eq_symmetricSubalgebra σ R le_rfl]
      exact hsymm
    have hmap : centerEndo σ R p ∈
        (Algebra.adjoin R (psum σ R '' Set.Icc 1 (Fintype.card σ))).map (centerEndo σ R) :=
      Subalgebra.mem_map.mpr ⟨p, hmem, rfl⟩
    rw [centerEndo_eq_self_iff.mpr htrans, AlgHom.map_adjoin, Set.image_image] at hmap
    have hsub : (fun x ↦ centerEndo σ R (psum σ R x)) '' Set.Icc 1 (Fintype.card σ) ⊆
        insert (0 : MvPolynomial σ R) (centeredPsum σ R '' Set.Icc 2 (Fintype.card σ)) := by
      rintro _ ⟨k, hk, rfl⟩
      rcases eq_or_ne k 1 with rfl | hk1
      · left
        exact centerEndo_psum_one
      · right
        rw [Set.mem_Icc] at hk
        exact ⟨k, ⟨by omega, hk.2⟩, rfl⟩
    have hle :
        Algebra.adjoin R
            (insert (0 : MvPolynomial σ R) (centeredPsum σ R '' Set.Icc 2 (Fintype.card σ))) ≤
          Algebra.adjoin R (centeredPsum σ R '' Set.Icc 2 (Fintype.card σ)) := by
      refine Algebra.adjoin_le ?_
      rintro x (rfl | hx)
      · exact Subalgebra.zero_mem _
      · exact Algebra.subset_adjoin hx
    exact hle (Algebra.adjoin_mono hsub hmap)

/-- **Liptrap's algebraic independence theorem**: over any commutative `ℚ`-algebra `R` (in
particular any field of characteristic zero) and finite nonempty variable set `σ` of cardinality
`n = Fintype.card σ`, the centered power sums `W₂, …, Wₙ` are algebraically independent over `R`. -/
theorem algebraicIndependent_centeredPsum :
    AlgebraicIndependent R
      (fun i : Fin (Fintype.card σ - 1) ↦ centeredPsum σ R ((i : ℕ) + 2)) := by
  classical
  let n := Fintype.card σ
  have hn_pos : 0 < n := Fintype.card_pos
  rw [algebraicIndependent_iff]
  intro F hF
  let shiftEmb : Fin (n - 1) → Fin n := fun i ↦ ⟨(i : ℕ) + 1, by omega⟩
  have hshift_inj : Function.Injective shiftEmb := fun i j hij ↦ by
    ext
    have hval := congrArg Fin.val hij
    simpa [shiftEmb] using hval
  let F_p : MvPolynomial σ R := aeval (fun i : Fin (n - 1) ↦ psum σ R ((i : ℕ) + 2)) F
  have hdvd_diff : ∀ ℓ : ℕ, meanVar σ R ∣ centeredPsum σ R ℓ - psum σ R ℓ := by
    intro ℓ
    rw [centeredPsum_eq_sum, psum, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun j _ ↦ ?_
    have hd : (X j - meanVar σ R) - X j ∣ (X j - meanVar σ R) ^ ℓ - X j ^ ℓ :=
      sub_dvd_pow_sub_pow _ _ ℓ
    have hneg : -meanVar σ R ∣ (X j - meanVar σ R) ^ ℓ - X j ^ ℓ := by
      simpa only [sub_sub_cancel_left] using hd
    exact neg_dvd.mp hneg
  have hdvd_aeval : ∀ G : MvPolynomial (Fin (n - 1)) R,
      meanVar σ R ∣
        aeval (fun i : Fin (n - 1) ↦ centeredPsum σ R ((i : ℕ) + 2)) G -
          aeval (fun i : Fin (n - 1) ↦ psum σ R ((i : ℕ) + 2)) G := by
    intro G
    induction G using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq =>
      simp only [map_add]
      have heq :
          (aeval (fun i : Fin (n - 1) ↦ centeredPsum σ R ((i : ℕ) + 2)) p +
              aeval (fun i : Fin (n - 1) ↦ centeredPsum σ R ((i : ℕ) + 2)) q) -
            (aeval (fun i : Fin (n - 1) ↦ psum σ R ((i : ℕ) + 2)) p +
              aeval (fun i : Fin (n - 1) ↦ psum σ R ((i : ℕ) + 2)) q) =
            (aeval (fun i : Fin (n - 1) ↦ centeredPsum σ R ((i : ℕ) + 2)) p -
              aeval (fun i : Fin (n - 1) ↦ psum σ R ((i : ℕ) + 2)) p) +
            (aeval (fun i : Fin (n - 1) ↦ centeredPsum σ R ((i : ℕ) + 2)) q -
              aeval (fun i : Fin (n - 1) ↦ psum σ R ((i : ℕ) + 2)) q) := by
        ring
      rw [heq]
      exact dvd_add hp hq
    | mul_X p i hp =>
      simp only [map_mul, aeval_X]
      set a1 := aeval (fun i : Fin (n - 1) ↦ centeredPsum σ R ((i : ℕ) + 2)) p
      set a2 := aeval (fun i : Fin (n - 1) ↦ psum σ R ((i : ℕ) + 2)) p
      set b1 := centeredPsum σ R ((i : ℕ) + 2)
      set b2 := psum σ R ((i : ℕ) + 2)
      have heq : a1 * b1 - a2 * b2 = (a1 - a2) * b1 + a2 * (b1 - b2) := by ring
      rw [heq]
      exact dvd_add (dvd_mul_of_dvd_left hp b1) (dvd_mul_of_dvd_right (hdvd_diff ((i : ℕ) + 2)) a2)
  have hdvd_F := hdvd_aeval F
  change meanVar σ R ∣
    aeval (fun i : Fin (n - 1) ↦ centeredPsum σ R ((i : ℕ) + 2)) F - F_p at hdvd_F
  rw [hF, zero_sub, dvd_neg] at hdvd_F
  obtain ⟨Q, hQ⟩ := hdvd_F
  let cardPerm : ℕ := Fintype.card (Equiv.Perm σ)
  have hcardPerm_ne : cardPerm ≠ 0 := Fintype.card_ne_zero
  let Q_sym : MvPolynomial σ R :=
    C (algebraMap ℚ R (cardPerm : ℚ)⁻¹) * ∑ e : Equiv.Perm σ, rename e Q
  have hQ_sym_symm : Q_sym.IsSymmetric := by
    intro π
    simp only [Q_sym, map_mul, rename_C, map_sum]
    congr 1
    simp_rw [rename_rename]
    change (∑ e : Equiv.Perm σ, rename (π * e) Q) = ∑ e : Equiv.Perm σ, rename e Q
    exact Equiv.sum_comp (Equiv.mulLeft π) (fun e : Equiv.Perm σ ↦ rename e Q)
  have hF_symm : F_p.IsSymmetric := by
    have hmem : aeval (fun i : Fin (n - 1) ↦ psum σ R ((i : ℕ) + 2)) F ∈
        Algebra.adjoin R (Set.range fun i : Fin (n - 1) ↦ psum σ R ((i : ℕ) + 2)) := by
      rw [← aeval_range]
      exact AlgHom.mem_range_self _ F
    have hsub : Algebra.adjoin R (Set.range fun i : Fin (n - 1) ↦ psum σ R ((i : ℕ) + 2)) ≤
        symmetricSubalgebra σ R := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨i, rfl⟩
      exact psum_isSymmetric σ R ((i : ℕ) + 2)
    exact (mem_symmetricSubalgebra F_p).mp (hsub hmem)
  have hFp_eq : F_p = meanVar σ R * Q_sym := by
    have hperm : ∀ e : Equiv.Perm σ, F_p = meanVar σ R * rename e Q := by
      intro e
      have h1 := congrArg (rename e) hQ
      rw [hF_symm e, map_mul, meanVar_isSymmetric e] at h1
      exact h1
    have hsum : (cardPerm : MvPolynomial σ R) * F_p =
        meanVar σ R * ∑ e : Equiv.Perm σ, rename e Q := by
      calc
        (cardPerm : MvPolynomial σ R) * F_p = ∑ _e : Equiv.Perm σ, F_p := by
          simp [cardPerm, nsmul_eq_mul]
        _ = ∑ e : Equiv.Perm σ, meanVar σ R * rename e Q :=
          Finset.sum_congr rfl fun e _ ↦ hperm e
        _ = meanVar σ R * ∑ e : Equiv.Perm σ, rename e Q := by
          rw [Finset.mul_sum]
    have hcard_inv :
        C (algebraMap ℚ R (cardPerm : ℚ)⁻¹) * (cardPerm : MvPolynomial σ R) = 1 := by
      have hq : (cardPerm : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hcardPerm_ne
      have hnat : (cardPerm : MvPolynomial σ R) = C (algebraMap ℚ R (cardPerm : ℚ)) := by simp
      rw [hnat, ← C_mul, ← map_mul, inv_mul_cancel₀ hq, map_one, C_1]
    have h2 := congrArg (C (algebraMap ℚ R (cardPerm : ℚ)⁻¹) * ·) hsum
    rw [← mul_assoc, hcard_inv, one_mul, mul_left_comm] at h2
    exact h2
  have hQ_mem : Q_sym ∈ Algebra.adjoin R (Set.range fun i : Fin n ↦ psum σ R ((i : ℕ) + 1)) := by
    have hsub : Algebra.adjoin R (psum σ R '' Set.Icc 1 n) ≤
        Algebra.adjoin R (Set.range fun i : Fin n ↦ psum σ R ((i : ℕ) + 1)) := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨k, hk, rfl⟩
      rw [Set.mem_Icc] at hk
      have hk_pos : 0 < k := hk.1
      have hlt : k - 1 < n := by omega
      refine Algebra.subset_adjoin ⟨⟨k - 1, hlt⟩, ?_⟩
      dsimp only
      rw [Nat.sub_add_cancel hk_pos]
    rw [TauCeti.adjoin_psum_Icc_eq_symmetricSubalgebra σ R le_rfl] at hsub
    exact hsub hQ_sym_symm
  have hG_ex : ∃ G : MvPolynomial (Fin n) R,
      aeval (fun i : Fin n ↦ psum σ R ((i : ℕ) + 1)) G = Q_sym := by
    rw [← AlgHom.mem_range, aeval_range]
    exact hQ_mem
  obtain ⟨G, hG⟩ := hG_ex
  have hFp_shift :
      aeval (fun i : Fin n ↦ psum σ R ((i : ℕ) + 1)) (rename shiftEmb F) = F_p := by
    rw [aeval_rename]
    rfl
  have hmean_eq :
      aeval (fun i : Fin n ↦ psum σ R ((i : ℕ) + 1))
          (C (algebraMap ℚ R (n : ℚ)⁻¹) * X ⟨0, hn_pos⟩) =
        meanVar σ R := by
    rw [map_mul, aeval_C, aeval_X]
    change C (algebraMap ℚ R (n : ℚ)⁻¹) * psum σ R (0 + 1) = meanVar σ R
    rw [zero_add, psum_one, sum_X_eq_card_mul_meanVar, ← mul_assoc]
    have hinv : C (algebraMap ℚ R (n : ℚ)⁻¹) * (n : MvPolynomial σ R) = 1 := inv_card_mul_card_C
    rw [hinv, one_mul]
  have hp_eq :
      aeval (fun i : Fin n ↦ psum σ R ((i : ℕ) + 1)) (rename shiftEmb F) =
        aeval (fun i : Fin n ↦ psum σ R ((i : ℕ) + 1))
          (C (algebraMap ℚ R (n : ℚ)⁻¹) * X ⟨0, hn_pos⟩ * G) := by
    rw [map_mul, hFp_shift, hmean_eq, hG, hFp_eq]
  have hpoly_eq : rename shiftEmb F = C (algebraMap ℚ R (n : ℚ)⁻¹) * X ⟨0, hn_pos⟩ * G :=
    (algebraicIndependent_iff_injective_aeval.mp (algebraicIndependent_psum le_rfl)) hp_eq
  let killZero : Fin n → MvPolynomial (Fin n) R := fun j ↦
    if j = ⟨0, hn_pos⟩ then 0 else X j
  have hkill_lhs : aeval killZero (rename shiftEmb F) = rename shiftEmb F := by
    rw [aeval_rename]
    have hcomp : killZero ∘ shiftEmb = fun i ↦ X (shiftEmb i) := by
      funext i
      have hne : shiftEmb i ≠ ⟨0, hn_pos⟩ := by
        intro h
        have hv := congrArg Fin.val h
        simp [shiftEmb] at hv
      dsimp only [Function.comp_apply, killZero]
      exact ite_eq_right hne
    rw [hcomp]
    have hren : rename shiftEmb F = aeval (fun i ↦ X (shiftEmb i)) F := by
      rw [rename_eq_aeval]
      rfl
    exact hren.symm
  have hkill_rhs : aeval killZero (C (algebraMap ℚ R (n : ℚ)⁻¹) * X ⟨0, hn_pos⟩ * G) = 0 := by
    rw [map_mul, map_mul, aeval_X]
    have h0 : killZero ⟨0, hn_pos⟩ = 0 := by simp [killZero]
    rw [h0, mul_zero, zero_mul]
  have hren0 : rename shiftEmb F = 0 := by
    have h1 := congrArg (aeval killZero) hpoly_eq
    rw [hkill_lhs, hkill_rhs] at h1
    exact h1
  exact rename_injective shiftEmb hshift_inj (hren0.trans (map_zero _).symm)

omit [Nonempty σ] in
/-- The finite set of weighted exponent tuples `(e₂, …, eₙ)` with total weighted degree
`∑ i, (i + 2) * eᵢ = d`, indexing Liptrap's centered power-sum basis in degree `d`. -/
def centeredExponents (n d : ℕ) : Finset (Fin (n - 1) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (n - 1) ↦ Finset.Iic d).filter fun e ↦
    ∑ i : Fin (n - 1), ((i : ℕ) + 2) * e i = d

@[simp, grind =]
theorem mem_centeredExponents_iff {n d : ℕ} {e : Fin (n - 1) → ℕ} :
    e ∈ centeredExponents n d ↔ ∑ i : Fin (n - 1), ((i : ℕ) + 2) * e i = d := by
  simp only [centeredExponents, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic,
    and_iff_right_iff_imp]
  intro h i
  have hle1 : e i ≤ ((i : ℕ) + 2) * e i := Nat.le_mul_of_pos_left (e i) (by omega)
  have hle2 : ((i : ℕ) + 2) * e i ≤ ∑ j : Fin (n - 1), ((j : ℕ) + 2) * e j :=
    Finset.single_le_sum (f := fun j : Fin (n - 1) ↦ ((j : ℕ) + 2) * e j)
      (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  exact hle1.trans (hle2.trans_eq h)

omit [Nonempty σ] in
/-- The centered power-sum monomial `∏ i : Fin (|σ| - 1), (centeredPsum σ R (i + 2)) ^ (e i)`. -/
noncomputable def centeredPsumMonomial (e : Fin (Fintype.card σ - 1) → ℕ) : MvPolynomial σ R :=
  ∏ i : Fin (Fintype.card σ - 1), (centeredPsum σ R ((i : ℕ) + 2)) ^ (e i)

end LiptrapCore

section LiptrapBasis

variable {σ R : Type*} [Fintype σ] [CommRing R] [Algebra ℚ R]

/-- Definitional unfolding of `MvPolynomial.centeredPsumMonomial`. -/
theorem centeredPsumMonomial_def (e : Fin (Fintype.card σ - 1) → ℕ) :
    centeredPsumMonomial (σ := σ) (R := R) e =
      ∏ i : Fin (Fintype.card σ - 1), (centeredPsum σ R ((i : ℕ) + 2)) ^ (e i) :=
  rfl

theorem isSymmetric_centeredPsumMonomial (e : Fin (Fintype.card σ - 1) → ℕ) :
    (centeredPsumMonomial (σ := σ) (R := R) e).IsSymmetric := by
  rw [centeredPsumMonomial_def]
  exact (symmetricSubalgebra σ R).prod_mem fun i _ ↦
    (symmetricSubalgebra σ R).pow_mem (isSymmetric_centeredPsum ((i : ℕ) + 2)) _

theorem isTranslationInvariant_centeredPsumMonomial [Nonempty σ]
    (e : Fin (Fintype.card σ - 1) → ℕ) :
    (centeredPsumMonomial (σ := σ) (R := R) e).IsTranslationInvariant := by
  rw [centeredPsumMonomial_def]
  exact IsTranslationInvariant.prod Finset.univ _ fun i _ ↦
    (isTranslationInvariant_centeredPsum ((i : ℕ) + 2)).pow _

theorem isHomogeneous_centeredPsumMonomial {d : ℕ} (e : Fin (Fintype.card σ - 1) → ℕ)
    (he : ∑ i : Fin (Fintype.card σ - 1), ((i : ℕ) + 2) * e i = d) :
    (centeredPsumMonomial (σ := σ) (R := R) e).IsHomogeneous d := by
  rw [centeredPsumMonomial_def, ← he]
  exact IsHomogeneous.prod Finset.univ
    (fun i : Fin (Fintype.card σ - 1) ↦ centeredPsum σ R ((i : ℕ) + 2) ^ e i)
    (fun i : Fin (Fintype.card σ - 1) ↦ ((i : ℕ) + 2) * e i) fun i _ ↦
      (isHomogeneous_centeredPsum ((i : ℕ) + 2)).pow (e i)

theorem centeredPsumMonomial_mem_symmTranslationInvariantHomogeneousSubmodule [Nonempty σ]
    {d : ℕ} (e : centeredExponents (Fintype.card σ) d) :
    centeredPsumMonomial (σ := σ) (R := R) e.val ∈
      symmTranslationInvariantHomogeneousSubmodule σ R d :=
  (mem_symmTranslationInvariantHomogeneousSubmodule _ _ d _).mpr
    ⟨isSymmetric_centeredPsumMonomial e.val,
      isHomogeneous_centeredPsumMonomial e.val (mem_centeredExponents_iff.mp e.property),
      isTranslationInvariant_centeredPsumMonomial e.val⟩

private theorem centeredPsumMonomial_eq_aeval (e : Fin (Fintype.card σ - 1) → ℕ) :
    centeredPsumMonomial (σ := σ) (R := R) e =
      aeval (R := R) (fun i : Fin (Fintype.card σ - 1) ↦ centeredPsum σ R ((i : ℕ) + 2))
        (monomial (Finsupp.equivFunOnFinite.symm e) (1 : R)) := by
  rw [centeredPsumMonomial_def, aeval_monomial, map_one, one_mul,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  simp

/-- The centered power-sum monomials of weighted degree `d` are linearly independent in
`symmTranslationInvariantHomogeneousSubmodule σ R d`. -/
theorem linearIndependent_centeredPsumMonomial [Nonempty σ] (d : ℕ) :
    LinearIndependent R (fun e : centeredExponents (Fintype.card σ) d ↦
      (⟨centeredPsumMonomial (σ := σ) (R := R) e.val,
        centeredPsumMonomial_mem_symmTranslationInvariantHomogeneousSubmodule e⟩ :
        symmTranslationInvariantHomogeneousSubmodule σ R d)) := by
  classical
  have hlin_mon :
      LinearIndependent R (fun e : centeredExponents (Fintype.card σ) d ↦
        monomial (Finsupp.equivFunOnFinite.symm e.val) (1 : R)) :=
    (basisMonomials (Fin (Fintype.card σ - 1)) R).linearIndependent.comp
      (fun e : centeredExponents (Fintype.card σ) d ↦ Finsupp.equivFunOnFinite.symm e.val)
      fun _ _ h ↦ Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h)
  have hinj_aeval :
      Function.Injective
        (aeval (R := R) (fun i : Fin (Fintype.card σ - 1) ↦ centeredPsum σ R ((i : ℕ) + 2))) :=
    algebraicIndependent_iff_injective_aeval.mp algebraicIndependent_centeredPsum
  have hlin_ambient :
      LinearIndependent R (fun e : centeredExponents (Fintype.card σ) d ↦
        centeredPsumMonomial (σ := σ) (R := R) e.val) := by
    let φ : MvPolynomial (Fin (Fintype.card σ - 1)) R →ₗ[R] MvPolynomial σ R :=
      (aeval (R := R)
        (fun i : Fin (Fintype.card σ - 1) ↦ centeredPsum σ R ((i : ℕ) + 2))).toLinearMap
    have hlin_img :
        LinearIndependent R (fun e : centeredExponents (Fintype.card σ) d ↦
          φ (monomial (Finsupp.equivFunOnFinite.symm e.val) (1 : R))) :=
      hlin_mon.map' φ (LinearMap.ker_eq_bot.mpr hinj_aeval)
    have hpt : ∀ e : Fin (Fintype.card σ - 1) → ℕ,
        centeredPsumMonomial (σ := σ) (R := R) e =
          φ (monomial (Finsupp.equivFunOnFinite.symm e) (1 : R)) := fun e ↦ by
      dsimp only [φ]
      rw [AlgHom.toLinearMap_apply]
      exact centeredPsumMonomial_eq_aeval (σ := σ) (R := R) e
    convert hlin_img using 1
    funext e
    exact hpt e.val
  exact LinearIndependent.of_comp (symmTranslationInvariantHomogeneousSubmodule σ R d).subtype
    hlin_ambient

/-- The centered power-sum monomials of weighted degree `d` span
`symmTranslationInvariantHomogeneousSubmodule σ R d`. -/
theorem top_le_span_centeredPsumMonomial [Nonempty σ] (d : ℕ) :
    ⊤ ≤ Submodule.span R (Set.range (fun e : centeredExponents (Fintype.card σ) d ↦
      (⟨centeredPsumMonomial (σ := σ) (R := R) e.val,
        centeredPsumMonomial_mem_symmTranslationInvariantHomogeneousSubmodule e⟩ :
        symmTranslationInvariantHomogeneousSubmodule σ R d))) := by
  classical
  rw [top_le_iff, Submodule.span_range_subtype_eq_top_iff]
  refine le_antisymm (Submodule.span_le.mpr ?_) fun p hp ↦ ?_
  · rintro _ ⟨e, rfl⟩
    exact centeredPsumMonomial_mem_symmTranslationInvariantHomogeneousSubmodule e
  obtain ⟨hsym, hhom, htrans⟩ := (mem_symmTranslationInvariantHomogeneousSubmodule _ _ d p).mp hp
  have hp_mem : p ∈ Algebra.adjoin R (centeredPsum σ R '' Set.Icc 2 (Fintype.card σ)) := by
    rw [adjoin_centeredPsum_Icc_eq_symmTranslationInvariantSubalgebra]
    exact (mem_symmTranslationInvariantSubalgebra _ _ p).mpr ⟨hsym, htrans⟩
  have hrange :
      Algebra.adjoin R (centeredPsum σ R '' Set.Icc 2 (Fintype.card σ)) =
        (aeval (R := R)
          (fun i : Fin (Fintype.card σ - 1) ↦ centeredPsum σ R ((i : ℕ) + 2))).range := by
    rw [aeval_range]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_Icc, Set.mem_range]
    constructor
    · rintro ⟨ℓ, hℓ, rfl⟩
      have hlt : ℓ - 2 < Fintype.card σ - 1 := by omega
      refine ⟨⟨ℓ - 2, hlt⟩, ?_⟩
      dsimp only; congr 1; omega
    · rintro ⟨i, rfl⟩
      exact ⟨(i : ℕ) + 2, ⟨by omega, by omega⟩, rfl⟩
  rw [hrange, AlgHom.mem_range] at hp_mem
  obtain ⟨F, hF⟩ := hp_mem
  let w : Fin (Fintype.card σ - 1) → ℕ := fun i ↦ (i : ℕ) + 2
  have hF_hom : F.IsWeightedHomogeneous w d := by
    refine isWeightedHomogeneous_of_isHomogeneous_aeval (w := w)
      (fun i ↦ isHomogeneous_centeredPsum ((i : ℕ) + 2))
      (algebraicIndependent_iff_injective_aeval.mp algebraicIndependent_centeredPsum) ?_
    rw [hF]; exact hhom
  have hp_sum : p = ∑ s ∈ F.support,
      F.coeff s • centeredPsumMonomial (σ := σ) (R := R) (s : Fin (Fintype.card σ - 1) → ℕ) := by
    rw [← hF]
    conv_lhs => rw [F.as_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [aeval_monomial, algebraMap_eq, centeredPsumMonomial_def, smul_eq_C_mul,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  rw [hp_sum]
  refine Submodule.sum_mem _ fun s hs ↦ Submodule.smul_mem _ _ ?_
  have hs_w : Finsupp.weight w s = d := hF_hom (mem_support_iff.mp hs)
  have hs_exp : (s : Fin (Fintype.card σ - 1) → ℕ) ∈ centeredExponents (Fintype.card σ) d := by
    rw [mem_centeredExponents_iff]
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, w, smul_eq_mul, mul_comm] using hs_w
  exact Submodule.subset_span ⟨⟨s, hs_exp⟩, rfl⟩

variable (σ R) in
/-- **Liptrap's centered power-sum basis**: over any commutative `ℚ`-algebra `R` (in particular
any field of characteristic zero) and finite nonempty variable set `σ`, the monomials
`∏_{ℓ=2}^{|σ|} W_ℓ^{e_ℓ}` with weighted degree `∑ ℓ e_ℓ = d` form an `R`-module basis of
`symmTranslationInvariantHomogeneousSubmodule σ R d`. -/
noncomputable def centeredPsumBasis [Nonempty σ] (d : ℕ) :
    Module.Basis (centeredExponents (Fintype.card σ) d) R
      (symmTranslationInvariantHomogeneousSubmodule σ R d) :=
  Module.Basis.mk (linearIndependent_centeredPsumMonomial (σ := σ) (R := R) d)
    (top_le_span_centeredPsumMonomial (σ := σ) (R := R) d)

@[simp]
theorem coe_centeredPsumBasis [Nonempty σ] (d : ℕ)
    (e : centeredExponents (Fintype.card σ) d) :
    ((centeredPsumBasis σ R d e : symmTranslationInvariantHomogeneousSubmodule σ R d) :
      MvPolynomial σ R) = centeredPsumMonomial (σ := σ) (R := R) e.val := by
  rw [centeredPsumBasis, Module.Basis.mk_apply]

end LiptrapBasis

end LiptrapTheorem

/-! ### 5. Exact `n = 3` Discriminant Identity and Witnesses -/

section Discriminant

variable (n : ℕ) (R : Type*)

/-- The symmetric difference product polynomial `f_n = ∏_{j ≠ j'} (X_j - X_{j'})` in
`MvPolynomial (Fin n) R`. -/
noncomputable def diffProdPoly [CommRing R] : MvPolynomial (Fin n) R :=
  ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2), (X p.1 - X p.2)

/-- Definitional unfolding of `MvPolynomial.diffProdPoly`. -/
theorem diffProdPoly_def [CommRing R] :
    diffProdPoly n R =
      ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2), (X p.1 - X p.2) :=
  rfl

variable {n R}

/-- `diffProdPoly n R` is symmetric under permutations of `Fin n`. -/
theorem isSymmetric_diffProdPoly [CommRing R] : (diffProdPoly n R).IsSymmetric := by
  intro e
  rw [diffProdPoly_def, map_prod]
  refine Finset.prod_bij (fun p _ ↦ (e p.1, e p.2))
    (fun p hp ↦ by
      rw [Finset.mem_filter] at hp ⊢; exact ⟨Finset.mem_univ _, fun h ↦ hp.2 (e.injective h)⟩)
    (fun p1 _ p2 _ h ↦
      Prod.ext (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h)))
    (fun q hq ↦ by
      rw [Finset.mem_filter] at hq
      exact ⟨(e.symm q.1, e.symm q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun h ↦ hq.2 (e.symm.injective h)⟩,
        Prod.ext (e.apply_symm_apply _) (e.apply_symm_apply _)⟩)
    (fun p _ ↦ by simp [rename_X])

/-- `diffProdPoly n R` is homogeneous of degree `n * (n - 1)`. -/
theorem isHomogeneous_diffProdPoly [CommRing R] :
    (diffProdPoly n R).IsHomogeneous (n * (n - 1)) := by
  rw [diffProdPoly_def]
  have hdeg :
      (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2)).card = n * (n - 1) := by
    have hfilt : Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2) =
        (Finset.univ : Finset (Fin n)).offDiag := by
      ext p
      simp [Finset.mem_offDiag]
    rw [hfilt, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub_one]
  have hprod := IsHomogeneous.prod
    (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2))
    (fun p : Fin n × Fin n ↦ (X p.1 - X p.2 : MvPolynomial (Fin n) R))
    (fun _ ↦ 1)
    fun p _ ↦ (isHomogeneous_X R p.1).sub (isHomogeneous_X R p.2)
  simpa [Finset.sum_const, nsmul_eq_mul, hdeg] using hprod

/-- `diffProdPoly n R` is translation invariant. -/
theorem isTranslationInvariant_diffProdPoly [CommRing R] :
    (diffProdPoly n R).IsTranslationInvariant := by
  rw [diffProdPoly_def]
  exact IsTranslationInvariant.prod _ _ fun p _ ↦ isTranslationInvariant_X_sub_X p.1 p.2

private theorem map_diffProdPoly {S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    map f (diffProdPoly n R) = diffProdPoly n S := by simp [diffProdPoly_def, map_prod]

private theorem map_meanVar {τ : Type*} [Fintype τ] [CommRing R] [Algebra ℚ R] :
    map (algebraMap ℚ R) (meanVar τ ℚ) = meanVar τ R := by
  rw [meanVar_def, meanVar_def, map_mul, map_C, map_sum]; simp only [map_X]; rfl

private theorem map_centeredPsum {τ : Type*} [Fintype τ] [CommRing R] [Algebra ℚ R] (ℓ : ℕ) :
    map (algebraMap ℚ R) (centeredPsum τ ℚ ℓ) = centeredPsum τ R ℓ := by
  rw [centeredPsum_eq_sum, centeredPsum_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_pow, map_sub, map_X, map_meanVar]

/-- Exact cubic discriminant identity for `n = 3` over any commutative `ℚ`-algebra `R`. -/
theorem diffProdPoly_fin_three_eq_of_algebraRat [CommRing R] [Algebra ℚ R] :
    diffProdPoly 3 R =
      algebraMap ℚ R (-2⁻¹) • (centeredPsum (Fin 3) R 2) ^ 3 +
        (3 : R) • (centeredPsum (Fin 3) R 3) ^ 2 := by
  suffices hQ :
      diffProdPoly 3 ℚ =
        C (-2⁻¹ : ℚ) * (centeredPsum (Fin 3) ℚ 2) ^ 3 +
          C (3 : ℚ) * (centeredPsum (Fin 3) ℚ 3) ^ 2 by
    have h := congrArg (map (algebraMap ℚ R)) hQ
    rw [map_diffProdPoly, map_add, map_mul, map_mul, map_C, map_C, map_pow, map_pow,
      map_centeredPsum, map_centeredPsum] at h
    simpa only [smul_eq_C_mul, map_ofNat] using h
  have h1 : diffProdPoly 3 ℚ =
      -((X 0 - X 1) ^ 2 * (X 0 - X 2) ^ 2 * (X 1 - X 2) ^ 2 : MvPolynomial (Fin 3) ℚ) := by
    rw [diffProdPoly_def]
    have hset :
        (Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦ p.1 ≠ p.2)) =
          {(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1)} := by
      decide
    rw [hset]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    ring
  have hm : meanVar (Fin 3) ℚ =
      C (3⁻¹ : ℚ) * (X 0 + X 1 + X 2 : MvPolynomial (Fin 3) ℚ) := by
    rw [meanVar_def, Fintype.card_fin, Fin.sum_univ_three]
    rfl
  have hw2 : centeredPsum (Fin 3) ℚ 2 =
      (X 0 - meanVar (Fin 3) ℚ) ^ 2 + (X 1 - meanVar (Fin 3) ℚ) ^ 2 +
        (X 2 - meanVar (Fin 3) ℚ) ^ 2 := by
    rw [centeredPsum_eq_sum, Fin.sum_univ_three]
  have hw3 : centeredPsum (Fin 3) ℚ 3 =
      (X 0 - meanVar (Fin 3) ℚ) ^ 3 + (X 1 - meanVar (Fin 3) ℚ) ^ 3 +
        (X 2 - meanVar (Fin 3) ℚ) ^ 3 := by
    rw [centeredPsum_eq_sum, Fin.sum_univ_three]
  rw [h1, hw2, hw3, hm]
  have h2 : (C (-2⁻¹ : ℚ) : MvPolynomial (Fin 3) ℚ) * 2 = -1 := by
    rw [← map_ofNat (C : ℚ →+* MvPolynomial (Fin 3) ℚ) 2, ← C_mul]
    norm_num
  have h3 : (C (3⁻¹ : ℚ) : MvPolynomial (Fin 3) ℚ) * 3 = 1 := by
    rw [← map_ofNat (C : ℚ →+* MvPolynomial (Fin 3) ℚ) 3, ← C_mul]
    norm_num
  have hc3 : (C (3 : ℚ) : MvPolynomial (Fin 3) ℚ) = 3 :=
    map_ofNat (C : ℚ →+* MvPolynomial (Fin 3) ℚ) 3
  rw [hc3]
  set x0 : MvPolynomial (Fin 3) ℚ := X 0
  set x1 : MvPolynomial (Fin 3) ℚ := X 1
  set x2 : MvPolynomial (Fin 3) ℚ := X 2
  set S : MvPolynomial (Fin 3) ℚ := x0 + x1 + x2
  have key : ∀ t : MvPolynomial (Fin 3) ℚ,
      (3 : MvPolynomial (Fin 3) ℚ) * (t - C (3⁻¹ : ℚ) * S) = 3 * t - S := fun t ↦ by
    rw [mul_sub, ← mul_assoc, mul_comm 3 (C 3⁻¹), h3, one_mul]
  have hsum2 :
      (9 : MvPolynomial (Fin 3) ℚ) *
          ((x0 - C (3⁻¹ : ℚ) * S) ^ 2 + (x1 - C (3⁻¹ : ℚ) * S) ^ 2 +
            (x2 - C (3⁻¹ : ℚ) * S) ^ 2) =
        (3 * x0 - S) ^ 2 + (3 * x1 - S) ^ 2 + (3 * x2 - S) ^ 2 := by
    calc
      (9 : MvPolynomial (Fin 3) ℚ) * ((x0 - C (3⁻¹ : ℚ) * S) ^ 2 + (x1 - C (3⁻¹ : ℚ) * S) ^ 2 +
          (x2 - C (3⁻¹ : ℚ) * S) ^ 2) =
          (3 * (x0 - C (3⁻¹ : ℚ) * S)) ^ 2 + (3 * (x1 - C (3⁻¹ : ℚ) * S)) ^ 2 +
            (3 * (x2 - C (3⁻¹ : ℚ) * S)) ^ 2 := by ring
      _ = (3 * x0 - S) ^ 2 + (3 * x1 - S) ^ 2 + (3 * x2 - S) ^ 2 := by
        rw [key x0, key x1, key x2]
  have hsum3 :
      (27 : MvPolynomial (Fin 3) ℚ) *
          ((x0 - C (3⁻¹ : ℚ) * S) ^ 3 + (x1 - C (3⁻¹ : ℚ) * S) ^ 3 +
            (x2 - C (3⁻¹ : ℚ) * S) ^ 3) =
        (3 * x0 - S) ^ 3 + (3 * x1 - S) ^ 3 + (3 * x2 - S) ^ 3 := by
    calc
      (27 : MvPolynomial (Fin 3) ℚ) * ((x0 - C (3⁻¹ : ℚ) * S) ^ 3 + (x1 - C (3⁻¹ : ℚ) * S) ^ 3 +
          (x2 - C (3⁻¹ : ℚ) * S) ^ 3) =
          (3 * (x0 - C (3⁻¹ : ℚ) * S)) ^ 3 + (3 * (x1 - C (3⁻¹ : ℚ) * S)) ^ 3 +
            (3 * (x2 - C (3⁻¹ : ℚ) * S)) ^ 3 := by ring
      _ = (3 * x0 - S) ^ 3 + (3 * x1 - S) ^ 3 + (3 * x2 - S) ^ 3 := by
        rw [key x0, key x1, key x2]
  have h2' :
      (1458 : MvPolynomial (Fin 3) ℚ) * C (-2⁻¹ : ℚ) = -(9 : MvPolynomial (Fin 3) ℚ) ^ 3 := by
    calc
      (1458 : MvPolynomial (Fin 3) ℚ) * C (-2⁻¹ : ℚ) =
          (729 : MvPolynomial (Fin 3) ℚ) * (C (-2⁻¹ : ℚ) * 2) := by ring
      _ = (729 : MvPolynomial (Fin 3) ℚ) * (-1) := by rw [h2]
      _ = -(9 : MvPolynomial (Fin 3) ℚ) ^ 3 := by ring
  have hscale : (1458 : MvPolynomial (Fin 3) ℚ) *
      (-((x0 - x1) ^ 2 * (x0 - x2) ^ 2 * (x1 - x2) ^ 2)) =
      (1458 : MvPolynomial (Fin 3) ℚ) *
        (C (-2⁻¹ : ℚ) * ((x0 - C (3⁻¹ : ℚ) * S) ^ 2 + (x1 - C (3⁻¹ : ℚ) * S) ^ 2 +
            (x2 - C (3⁻¹ : ℚ) * S) ^ 2) ^ 3 +
          3 * ((x0 - C (3⁻¹ : ℚ) * S) ^ 3 + (x1 - C (3⁻¹ : ℚ) * S) ^ 3 +
            (x2 - C (3⁻¹ : ℚ) * S) ^ 3) ^ 2) := by
    calc
      (1458 : MvPolynomial (Fin 3) ℚ) * (-((x0 - x1) ^ 2 * (x0 - x2) ^ 2 * (x1 - x2) ^ 2)) =
          -((3 * x0 - S) ^ 2 + (3 * x1 - S) ^ 2 + (3 * x2 - S) ^ 2) ^ 3 +
            6 * ((3 * x0 - S) ^ 3 + (3 * x1 - S) ^ 3 + (3 * x2 - S) ^ 3) ^ 2 := by
        dsimp only [S]
        ring
      _ = -(9 * ((x0 - C (3⁻¹ : ℚ) * S) ^ 2 + (x1 - C (3⁻¹ : ℚ) * S) ^ 2 +
              (x2 - C (3⁻¹ : ℚ) * S) ^ 2)) ^ 3 +
            6 * (27 * ((x0 - C (3⁻¹ : ℚ) * S) ^ 3 + (x1 - C (3⁻¹ : ℚ) * S) ^ 3 +
              (x2 - C (3⁻¹ : ℚ) * S) ^ 3)) ^ 2 := by
        rw [hsum2, hsum3]
      _ = (-(9 : MvPolynomial (Fin 3) ℚ) ^ 3) *
            ((x0 - C (3⁻¹ : ℚ) * S) ^ 2 + (x1 - C (3⁻¹ : ℚ) * S) ^ 2 +
              (x2 - C (3⁻¹ : ℚ) * S) ^ 2) ^ 3 +
          1458 * (3 * ((x0 - C (3⁻¹ : ℚ) * S) ^ 3 + (x1 - C (3⁻¹ : ℚ) * S) ^ 3 +
              (x2 - C (3⁻¹ : ℚ) * S) ^ 3) ^ 2) := by ring
      _ = (1458 * C (-2⁻¹ : ℚ)) * ((x0 - C (3⁻¹ : ℚ) * S) ^ 2 + (x1 - C (3⁻¹ : ℚ) * S) ^ 2 +
              (x2 - C (3⁻¹ : ℚ) * S) ^ 2) ^ 3 +
          1458 * (3 * ((x0 - C (3⁻¹ : ℚ) * S) ^ 3 + (x1 - C (3⁻¹ : ℚ) * S) ^ 3 +
              (x2 - C (3⁻¹ : ℚ) * S) ^ 3) ^ 2) := by rw [← h2']
      _ = 1458 * (C (-2⁻¹ : ℚ) * ((x0 - C (3⁻¹ : ℚ) * S) ^ 2 + (x1 - C (3⁻¹ : ℚ) * S) ^ 2 +
              (x2 - C (3⁻¹ : ℚ) * S) ^ 2) ^ 3 +
            3 * ((x0 - C (3⁻¹ : ℚ) * S) ^ 3 + (x1 - C (3⁻¹ : ℚ) * S) ^ 3 +
              (x2 - C (3⁻¹ : ℚ) * S) ^ 3) ^ 2) := by ring
  exact mul_left_cancel₀ (by norm_num) hscale

/-- Exact cubic discriminant identity for `n = 3` over any field `k` of characteristic zero:
`f₃ = -(2 : k)⁻¹ • W₂ ^ 3 + (3 : k) • W₃ ^ 2`. -/
theorem diffProdPoly_fin_three_eq {k : Type*} [Field k] [CharZero k] :
    diffProdPoly 3 k =
      -(2 : k)⁻¹ • (centeredPsum (Fin 3) k 2) ^ 3 + (3 : k) • (centeredPsum (Fin 3) k 3) ^ 2 := by
  have h := diffProdPoly_fin_three_eq_of_algebraRat (R := k)
  rw [map_neg, map_inv₀, map_ofNat] at h
  simpa only [neg_smul] using h

/-- Positive `n = 2` witness: `diffProdPoly 2 R = -(X 0 - X 1) ^ 2 = (-2 : ℚ) • W₂` over any
`ℚ`-algebra `R`. -/
theorem diffProdPoly_fin_two_eq [CommRing R] [Algebra ℚ R] :
    diffProdPoly 2 R = algebraMap ℚ R (-2) • centeredPsum (Fin 2) R 2 := by
  suffices hQ : diffProdPoly 2 ℚ = C (-2 : ℚ) * centeredPsum (Fin 2) ℚ 2 by
    have h := congrArg (map (algebraMap ℚ R)) hQ
    rw [map_diffProdPoly, map_mul, map_C, map_centeredPsum] at h
    simpa only [smul_eq_C_mul] using h
  have h1 : diffProdPoly 2 ℚ = -((X 0 - X 1) ^ 2 : MvPolynomial (Fin 2) ℚ) := by
    rw [diffProdPoly_def]
    have hset : (Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 ≠ p.2)) = {(0, 1), (1, 0)} := by
      decide
    rw [hset, Finset.prod_insert (by decide), Finset.prod_singleton]
    ring
  have hm : meanVar (Fin 2) ℚ =
      C (2⁻¹ : ℚ) * (X 0 + X 1 : MvPolynomial (Fin 2) ℚ) := by
    rw [meanVar_def, Fintype.card_fin, Fin.sum_univ_two]
    rfl
  have hw2 : centeredPsum (Fin 2) ℚ 2 =
      (X 0 - meanVar (Fin 2) ℚ) ^ 2 + (X 1 - meanVar (Fin 2) ℚ) ^ 2 := by
    rw [centeredPsum_eq_sum, Fin.sum_univ_two]
  rw [h1, hw2, hm]
  have hc2inv : (C (2⁻¹ : ℚ) : MvPolynomial (Fin 2) ℚ) * 2 = 1 := by
    rw [← map_ofNat (C : ℚ →+* MvPolynomial (Fin 2) ℚ) 2, ← C_mul]
    norm_num
  have hc2 : (C (-2 : ℚ) : MvPolynomial (Fin 2) ℚ) = -2 := by
    rw [C_neg, map_ofNat (C : ℚ →+* MvPolynomial (Fin 2) ℚ) 2]
  rw [hc2]
  have key : ∀ t : MvPolynomial (Fin 2) ℚ,
      (2 : MvPolynomial (Fin 2) ℚ) * (t - C (2⁻¹ : ℚ) * (X 0 + X 1)) =
        2 * t - (X 0 + X 1) := fun t ↦ by
    rw [mul_sub, ← mul_assoc, mul_comm 2 (C 2⁻¹), hc2inv, one_mul]
  have hscale : (4 : MvPolynomial (Fin 2) ℚ) * (-(X 0 - X 1) ^ 2) =
      (4 : MvPolynomial (Fin 2) ℚ) * (-2 *
        ((X 0 - C (2⁻¹ : ℚ) * (X 0 + X 1)) ^ 2 + (X 1 - C (2⁻¹ : ℚ) * (X 0 + X 1)) ^ 2)) := by
    calc
      (4 : MvPolynomial (Fin 2) ℚ) * (-(X 0 - X 1) ^ 2) =
          -2 * ((2 * X 0 - (X 0 + X 1)) ^ 2 + (2 * X 1 - (X 0 + X 1)) ^ 2) := by ring
      _ = -2 * ((2 * (X 0 - C (2⁻¹ : ℚ) * (X 0 + X 1))) ^ 2 +
            (2 * (X 1 - C (2⁻¹ : ℚ) * (X 0 + X 1))) ^ 2) := by rw [key (X 0), key (X 1)]
      _ = (4 : MvPolynomial (Fin 2) ℚ) * (-2 * ((X 0 - C (2⁻¹ : ℚ) * (X 0 + X 1)) ^ 2 +
            (X 1 - C (2⁻¹ : ℚ) * (X 0 + X 1)) ^ 2)) := by ring
  exact mul_left_cancel₀ (by norm_num) hscale

/-- Sharpness witness: in two variables over a characteristic-zero commutative ring `R`,
`X 0 + X 1` is symmetric and homogeneous of degree `1`, yet not translation invariant. -/
theorem not_isTranslationInvariant_X_add_X [CommRing R] [CharZero R] :
    (X 0 + X 1 : MvPolynomial (Fin 2) R).IsSymmetric ∧
      (X 0 + X 1 : MvPolynomial (Fin 2) R).IsHomogeneous 1 ∧
      ¬ (X 0 + X 1 : MvPolynomial (Fin 2) R).IsTranslationInvariant := by
  refine ⟨by simpa [psum_one, Fin.sum_univ_two] using psum_isSymmetric (Fin 2) R 1,
    (isHomogeneous_X R 0).add (isHomogeneous_X R 1), fun h ↦ ?_⟩
  have h1 := congrArg (eval (0 : Fin 2 → R)) (h.translateAlgHom 1)
  simp only [map_add, eval_translateAlgHom, eval_X, Pi.zero_apply, zero_add] at h1
  norm_num at h1

end Discriminant

end MvPolynomial

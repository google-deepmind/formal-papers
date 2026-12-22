/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Groebner.BlockElimination
public import PaperLib.RingTheory.ReesAlgebra.LinearType
public import Mathlib.Algebra.Module.Torsion.Basic

import PaperLib.RingTheory.ReesAlgebra.Basic
import PaperLib.RingTheory.ReesAlgebra.RegularSequence
import TauCeti.LinearAlgebra.SymmetricAlgebra.BaseChange

/-!
# Domain Torsion, Elimination Ideals, and Gröbner Presentations of Rees Algebras

This module establishes:

1. **Power-annihilation and domain torsion characterization**:
   over any commutative ring `R`, every `z ∈ reesAlgebra.torsionIdeal I` is annihilated by a power
   of every `a ∈ I` (`exists_pow_smul_eq_zero_of_mem_torsionIdeal`). Over an integral domain `R`,
   `torsionIdeal I` equals the `R`-torsion submodule `Submodule.torsion R (SymmetricAlgebra R I)`
   (`mem_torsionIdeal_iff_exists_smul_eq_zero`, `torsionIdeal_restrictScalars_eq_torsion`), with
   non-domain sharpness witnesses over `ZMod 4` and a domain witness on the Veronese ideal.
2. **Universal Rees presentation and elimination ideal theorem**:
   `quotientKerMvPolynomialEvalEquiv`, `eliminationIdeal`, `eliminationEval`,
   `ker_eliminationEval`, `comap_rename_some_eliminationIdeal`, and
   `quotientEliminationComapEquiv` unconditionally over any commutative ring `R`.
3. **Flattened polynomial-ring Rees presentation, Gröbner elimination, and linear type**:
   for `R = MvPolynomial σ K`, `mvPolynomialSumEval`, `quotientKerMvPolynomialSumEvalEquiv`,
   `sumEliminationIdeal`, `comap_rename_some_sumEliminationIdeal`,
   `quotientSumEliminationComapEquiv`, `isGroebnerBasis_ker_mvPolynomialSumEval_of_optionLex`,
   `ker_mvPolynomialSumEval_eq_span_of_optionLex`, `sumLinearSyzygyIdeal`, and
   `isLinearType_iff_ker_mvPolynomialSumEval_eq`.

## Main declarations

* `reesAlgebra.exists_pow_smul_eq_zero_of_mem_torsionIdeal`,
  `reesAlgebra.mem_torsionIdeal_iff_exists_smul_eq_zero`,
  `reesAlgebra.torsionIdeal_restrictScalars_eq_torsion`,
  `reesAlgebra.not_mem_torsionIdeal_algebraMap_two_zmod_four`,
  `reesAlgebra.torsionIdeal_zmodFourTwo_ne_torsion`,
  `reesAlgebra.exists_ne_zero_mem_torsionIdeal_and_smul_eq_zero_domain`.
* `reesAlgebra.quotientKerMvPolynomialEvalEquiv`, `reesAlgebra.eliminationIdeal`,
  `reesAlgebra.eliminationEval`, `reesAlgebra.ker_eliminationEval`,
  `reesAlgebra.comap_rename_some_eliminationIdeal`,
  `reesAlgebra.quotientEliminationComapEquiv`.
* `reesAlgebra.mvPolynomialSumEval`, `reesAlgebra.mvPolynomialSumEval_surjective`,
  `reesAlgebra.quotientKerMvPolynomialSumEvalEquiv`, `reesAlgebra.sumEliminationIdeal`,
  `reesAlgebra.comap_rename_some_sumEliminationIdeal`,
  `reesAlgebra.quotientSumEliminationComapEquiv`,
  `reesAlgebra.isGroebnerBasis_ker_mvPolynomialSumEval_of_optionLex`,
  `reesAlgebra.ker_mvPolynomialSumEval_eq_span_of_optionLex`,
  `reesAlgebra.sumLinearSyzygyIdeal`, `reesAlgebra.isLinearType_iff_ker_mvPolynomialSumEval_eq`.
-/

public section

open Polynomial
open scoped TensorProduct

namespace reesAlgebra

/-! ### Power-annihilation and domain torsion characterization -/

section DomainTorsion

variable {R : Type*} [CommRing R]

private noncomputable def localizedIdealEquiv {I : Ideal R} {a : R} (ha : a ∈ I) :
    Localization.Away a ⊗[R] I ≃ₗ[Localization.Away a] Localization.Away a := by
  let S := Localization.Away a
  let u : S := IsLocalization.Away.invSelf a
  have hu : algebraMap R S a * u = 1 := IsLocalization.Away.mul_invSelf a
  refine LinearEquiv.ofLinearMap
    (LinearMap.liftBaseChange S ((Algebra.linearMap R S).comp I.subtype))
    (LinearMap.toSpanSingleton S (S ⊗[R] I) (u ⊗ₜ[R] ⟨a, ha⟩))
    (LinearMap.ext_ring <| by
      change LinearMap.liftBaseChange S ((Algebra.linearMap R S).comp I.subtype)
          ((1 : S) • (u ⊗ₜ[R] (⟨a, ha⟩ : I))) = 1
      rw [one_smul, LinearMap.liftBaseChange_tmul, LinearMap.comp_apply, Submodule.subtype_apply,
        Algebra.linearMap_apply, smul_eq_mul, mul_comm, hu])
    (LinearMap.restrictScalars_injective R <| TensorProduct.ext' fun s x ↦ ?_)
  change (s * algebraMap R S x.val) • (u ⊗ₜ[R] (⟨a, ha⟩ : I)) = s ⊗ₜ[R] x
  have hxa : x.val • (⟨a, ha⟩ : I) = a • x := Subtype.ext (mul_comm x.val a)
  calc (s * algebraMap R S x.val) • (u ⊗ₜ[R] (⟨a, ha⟩ : I))
      = ((s * algebraMap R S x.val) * u) ⊗ₜ[R] (⟨a, ha⟩ : I) := TensorProduct.smul_tmul' _ _ _
    _ = (x.val • (s * u)) ⊗ₜ[R] (⟨a, ha⟩ : I) := by rw [Algebra.smul_def]; congr 1; ring
    _ = (s * u) ⊗ₜ[R] (x.val • (⟨a, ha⟩ : I)) := TensorProduct.smul_tmul _ _ _
    _ = (s * u) ⊗ₜ[R] (a • x) := by rw [hxa]
    _ = (a • (s * u)) ⊗ₜ[R] x := (TensorProduct.smul_tmul _ _ _).symm
    _ = (s * (algebraMap R S a * u)) ⊗ₜ[R] x := by rw [Algebra.smul_def]; congr 1; ring
    _ = s ⊗ₜ[R] x := by rw [hu, mul_one]

private lemma localizedIdealEquiv_tmul {I : Ideal R} {a : R} (ha : a ∈ I)
    (s : Localization.Away a) (x : I) :
    localizedIdealEquiv ha (s ⊗ₜ[R] x) = s * algebraMap R (Localization.Away a) x.val := by
  change LinearMap.liftBaseChange (Localization.Away a)
      ((Algebra.linearMap R (Localization.Away a)).comp I.subtype) (s ⊗ₜ[R] x) = _
  rw [LinearMap.liftBaseChange_tmul, LinearMap.comp_apply, Submodule.subtype_apply,
    Algebra.linearMap_apply, smul_eq_mul]

private noncomputable def symmSelfEquivPolynomial (S : Type*) [CommRing S] :
    SymmetricAlgebra S S ≃ₐ[S] S[X] :=
  AlgEquiv.ofAlgHom
    (SymmetricAlgebra.lift (LinearMap.toSpanSingleton S S[X] Polynomial.X))
    (Polynomial.aeval (SymmetricAlgebra.ι S S 1))
    (Polynomial.algHom_ext <| by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, Polynomial.aeval_X,
        SymmetricAlgebra.lift_ι_apply, LinearMap.toSpanSingleton_apply, one_smul])
    (SymmetricAlgebra.algHom_ext <| LinearMap.ext fun s ↦ by
      change Polynomial.aeval (SymmetricAlgebra.ι S S 1)
          (SymmetricAlgebra.lift (LinearMap.toSpanSingleton S S[X] Polynomial.X)
            (SymmetricAlgebra.ι S S s)) = SymmetricAlgebra.ι S S s
      rw [SymmetricAlgebra.lift_ι_apply, LinearMap.toSpanSingleton_apply, map_smul,
        Polynomial.aeval_X, ← map_smul, smul_eq_mul, mul_one])

private lemma symmSelfEquivPolynomial_ι (S : Type*) [CommRing S] (s : S) :
    symmSelfEquivPolynomial S (SymmetricAlgebra.ι S S s) = Polynomial.monomial 1 s := by
  change SymmetricAlgebra.lift (LinearMap.toSpanSingleton S S[X] Polynomial.X)
      (SymmetricAlgebra.ι S S s) = Polynomial.monomial 1 s
  rw [SymmetricAlgebra.lift_ι_apply, LinearMap.toSpanSingleton_apply,
    ← Polynomial.monomial_one_one_eq_X, Polynomial.smul_monomial, smul_eq_mul, mul_one]

/-- Over any commutative ring `R`, every element `z ∈ reesAlgebra.torsionIdeal I` is annihilated by
some power of every `a ∈ I`. -/
theorem exists_pow_smul_eq_zero_of_mem_torsionIdeal {I : Ideal R} {z : SymmetricAlgebra R I}
    (hz : z ∈ torsionIdeal I) {a : R} (ha : a ∈ I) :
    ∃ k : ℕ, a ^ k • z = 0 := by
  let S := Localization.Away a
  let Ψ : S ⊗[R] SymmetricAlgebra R I ≃ₐ[S] S[X] :=
    (SymmetricAlgebra.scalarTensorBialgEquiv (k := R) (K := S) (M := I)).toAlgEquiv.trans
      ((SymmetricAlgebra.mapEquiv S (localizedIdealEquiv ha)).trans (symmSelfEquivPolynomial S))
  let incl : SymmetricAlgebra R I →ₐ[R] S ⊗[R] SymmetricAlgebra R I :=
    Algebra.TensorProduct.includeRight
  have hcomm :
      (Ψ.toAlgHom.restrictScalars R).comp incl =
      (Polynomial.mapAlgHom (Algebra.ofId R S)).comp
        ((reesAlgebra I).val.comp (fromSymmetricAlgebra I)) := by
    apply SymmetricAlgebra.algHom_ext
    refine LinearMap.ext fun x ↦ ?_
    change Ψ (1 ⊗ₜ[R] SymmetricAlgebra.ι R I x) =
      Polynomial.map (algebraMap R S) ((fromSymmetricAlgebra I (SymmetricAlgebra.ι R I x) : R[X]))
    simp only [Ψ, AlgEquiv.trans_apply, BialgEquiv.coe_toAlgEquiv,
      SymmetricAlgebra.scalarTensorBialgEquiv_tmul_ι, fromSymmetricAlgebra_ι,
      coe_monomialDegreeOne, Polynomial.map_monomial]
    rw [SymmetricAlgebra.mapEquiv_ι S (localizedIdealEquiv ha), localizedIdealEquiv_tmul, one_mul,
      symmSelfEquivPolynomial_ι]
  have hΨz : Ψ (1 ⊗ₜ[R] z) = 0 := by
    have h := AlgHom.congr_fun hcomm z
    change Ψ (1 ⊗ₜ[R] z) =
      Polynomial.mapAlgHom (Algebra.ofId R S) ((reesAlgebra I).val (fromSymmetricAlgebra I z)) at h
    rw [h, mem_torsionIdeal_iff.mp hz, map_zero, map_zero]
  have htz : (1 : S) ⊗ₜ[R] z = 0 := Ψ.injective (hΨz.trans (map_zero Ψ).symm)
  obtain ⟨⟨s, k, hk⟩, hsz⟩ :=
    (IsLocalizedModule.eq_zero_iff (Submonoid.powers a)
      (TensorProduct.mk R S (SymmetricAlgebra R I) 1)).mp htz
  exact ⟨k, by simpa only [Submonoid.mk_smul, ← hk] using hsz⟩

/-- **Domain torsion characterization of `reesAlgebra.torsionIdeal`**: over an integral domain `R`,
an element `z : SymmetricAlgebra R I` lies in `reesAlgebra.torsionIdeal I` if and only if
`r • z = 0` for some nonzero `r : R`. -/
theorem mem_torsionIdeal_iff_exists_smul_eq_zero [IsDomain R] {I : Ideal R}
    {z : SymmetricAlgebra R I} :
    z ∈ torsionIdeal I ↔ ∃ r : R, r ≠ 0 ∧ r • z = 0 := by
  constructor
  · intro hz
    by_cases hI : I = ⊥
    · subst hI
      have hz0 : z = 0 :=
        (Ideal.isLinearType_iff.mp (inferInstance : (⊥ : Ideal R).IsLinearType))
          ((mem_torsionIdeal_iff.mp hz).trans (map_zero _).symm)
      exact ⟨1, one_ne_zero, by rw [hz0, smul_zero]⟩
    · obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
      obtain ⟨k, hk⟩ := exists_pow_smul_eq_zero_of_mem_torsionIdeal hz haI
      exact ⟨a ^ k, pow_ne_zero k ha0, hk⟩
  · rintro ⟨r, hr0, hrz⟩
    rw [mem_torsionIdeal_iff]
    have hmul : algebraMap R (reesAlgebra I) r * fromSymmetricAlgebra I z = 0 := by
      rw [← Algebra.smul_def, ← map_smul, hrz, map_zero]
    have hreg : algebraMap R (reesAlgebra I) r ≠ 0 := by
      intro h0
      have hc := congr_arg (fun f : reesAlgebra I ↦ (f : R[X]).coeff 0) h0
      simp only [Subalgebra.coe_algebraMap, Polynomial.algebraMap_eq, coeff_C_zero,
        ZeroMemClass.coe_zero, coeff_zero] at hc
      exact hr0 hc
    exact (mul_eq_zero.mp hmul).resolve_left hreg

/-- Over an integral domain `R`, `(reesAlgebra.torsionIdeal I).restrictScalars R` coincides with
the `R`-torsion submodule `Submodule.torsion R (SymmetricAlgebra R I)`. -/
theorem torsionIdeal_restrictScalars_eq_torsion [IsDomain R] (I : Ideal R) :
    (torsionIdeal I).restrictScalars R = Submodule.torsion R (SymmetricAlgebra R I) := by
  ext z
  change z ∈ torsionIdeal I ↔ z ∈ Submodule.torsion R (SymmetricAlgebra R I)
  rw [mem_torsionIdeal_iff_exists_smul_eq_zero, Submodule.mem_torsion_iff z]
  exact ⟨fun ⟨r, hr0, hrz⟩ ↦ ⟨⟨r, mem_nonZeroDivisors_of_ne_zero hr0⟩, hrz⟩,
    fun ⟨⟨r, hr⟩, hrz⟩ ↦ ⟨r, nonZeroDivisors.ne_zero hr, hrz⟩⟩

/-- **Non-domain sharpness (backward direction)**: in `ZMod 4`, for every ideal `I`, the scalar
`2 ≠ 0` annihilates `z = algebraMap (ZMod 4) (SymmetricAlgebra (ZMod 4) I) 2`, yet
`z ∉ reesAlgebra.torsionIdeal I`. -/
theorem not_mem_torsionIdeal_algebraMap_two_zmod_four (I : Ideal (ZMod 4)) :
    let z : SymmetricAlgebra (ZMod 4) I := algebraMap (ZMod 4) (SymmetricAlgebra (ZMod 4) I) 2
    (2 : ZMod 4) ≠ 0 ∧ (2 : ZMod 4) • z = 0 ∧ z ∉ torsionIdeal I := by
  refine ⟨by decide, ?_, ?_⟩
  · rw [Algebra.smul_def, ← map_mul]
    have h4 : (2 : ZMod 4) * 2 = 0 := by decide
    rw [h4, map_zero]
  · intro hz
    rw [mem_torsionIdeal_iff, AlgHom.commutes] at hz
    have hc := congr_arg (fun f : reesAlgebra I ↦ (f : (ZMod 4)[X]).coeff 0) hz
    simp only [Subalgebra.coe_algebraMap, Polynomial.algebraMap_eq, coeff_C_zero,
      ZeroMemClass.coe_zero, coeff_zero] at hc
    exact (by decide : (2 : ZMod 4) ≠ 0) hc

private lemma zmod_four_isUnit_of_mem_nonZeroDivisors {r : ZMod 4}
    (hr : r ∈ nonZeroDivisors (ZMod 4)) : IsUnit r := by
  rw [mem_nonZeroDivisors_iff] at hr
  fin_cases r
  · exact False.elim ((by decide : (1 : ZMod 4) ≠ 0) (hr.2 1 (by decide)))
  · exact isUnit_one
  · exact False.elim ((by decide : (2 : ZMod 4) ≠ 0) (hr.2 2 (by decide)))
  · exact ⟨⟨3, 3, by decide, by decide⟩, rfl⟩

/-- **Non-domain sharpness (forward direction for `Submodule.torsion`)**: in `ZMod 4` with
`I = Ideal.span {2}`, `reesAlgebra.torsionIdeal I` is not equal to
`Submodule.torsion (ZMod 4) (SymmetricAlgebra (ZMod 4) I)`. -/
theorem torsionIdeal_zmodFourTwo_ne_torsion :
    (torsionIdeal (Ideal.span {(2 : ZMod 4)})).restrictScalars (ZMod 4) ≠
      Submodule.torsion (ZMod 4) (SymmetricAlgebra (ZMod 4) (Ideal.span {(2 : ZMod 4)})) := by
  let I : Ideal (ZMod 4) := Ideal.span {(2 : ZMod 4)}
  let z : SymmetricAlgebra (ZMod 4) I :=
    mvPolynomialToSymmetric zmodFourTwoGen zmodFourTwoGen_mem (MvPolynomial.X () ^ 2)
  have hz_mem : z ∈ torsionIdeal I := by
    rw [mem_torsionIdeal_iff, ← AlgHom.comp_apply,
      fromSymmetricAlgebra_comp_mvPolynomialToSymmetric]
    exact X_sq_mem_ker_zmodFourTwo
  have hz_ne : z ≠ 0 := by
    intro h0
    have hker : (MvPolynomial.X () ^ 2 : MvPolynomial Unit (ZMod 4)) ∈
        RingHom.ker (RingHomClass.toRingHom
          (mvPolynomialToSymmetric zmodFourTwoGen zmodFourTwoGen_mem)) := h0
    rw [ker_mvPolynomialToSymmetric zmodFourTwoGen_mem span_range_zmodFourTwoGen] at hker
    exact X_sq_notMem_linearSyzygyIdeal_zmodFourTwo hker
  intro heq
  have htor : z ∈ Submodule.torsion (ZMod 4) (SymmetricAlgebra (ZMod 4) I) := heq ▸ hz_mem
  obtain ⟨⟨r, hr⟩, hrz⟩ := (Submodule.mem_torsion_iff z).mp htor
  obtain ⟨u, rfl⟩ := zmod_four_isUnit_of_mem_nonZeroDivisors hr
  have huz : (u : ZMod 4) • z = 0 := by simpa only [Submonoid.mk_smul] using hrz
  exact hz_ne <| by
    calc z = (u⁻¹ : (ZMod 4)ˣ) • ((u : ZMod 4) • z) := by
            rw [Units.smul_def, ← mul_smul, Units.inv_mul, one_smul]
      _ = 0 := by rw [huz, smul_zero]

/-- **Nontrivial domain torsion witness**: in the integral domain `MvPolynomial (Fin 2) ℤ`, there
exists an ideal `I` and a nonzero `z ∈ reesAlgebra.torsionIdeal I` annihilated by a nonzero scalar
`r : MvPolynomial (Fin 2) ℤ`. -/
theorem exists_ne_zero_mem_torsionIdeal_and_smul_eq_zero_domain :
    ∃ (I : Ideal (MvPolynomial (Fin 2) ℤ)) (z : SymmetricAlgebra (MvPolynomial (Fin 2) ℤ) I),
      z ≠ 0 ∧ z ∈ torsionIdeal I ∧ ∃ r : MvPolynomial (Fin 2) ℤ, r ≠ 0 ∧ r • z = 0 := by
  let z : SymmetricAlgebra (MvPolynomial (Fin 2) ℤ) veroneseIdeal :=
    mvPolynomialToSymmetric veroneseGenerators veroneseGenerators_mem veroneseQuadric
  have hz_mem : z ∈ torsionIdeal veroneseIdeal := by
    rw [mem_torsionIdeal_iff, ← AlgHom.comp_apply,
      fromSymmetricAlgebra_comp_mvPolynomialToSymmetric]
    exact veroneseQuadric_mem_ker
  have hz_ne : z ≠ 0 := by
    intro h0
    have hker : veroneseQuadric ∈
        RingHom.ker (RingHomClass.toRingHom
          (mvPolynomialToSymmetric veroneseGenerators veroneseGenerators_mem)) := h0
    rw [ker_mvPolynomialToSymmetric veroneseGenerators_mem veroneseIdeal_def.symm] at hker
    exact veroneseQuadric_notMem_linearSyzygyIdeal hker
  exact ⟨veroneseIdeal, z, hz_ne, hz_mem, mem_torsionIdeal_iff_exists_smul_eq_zero.mp hz_mem⟩

end DomainTorsion

/-! ### Universal Rees presentation and elimination ideal theorem -/

section UniversalElimination

variable {R : Type*} [CommRing R]

private noncomputable def quotientEquivOfKerEq {A B : Type*} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] {f : A →ₐ[R] B} {J : Ideal A}
    (hker : J = RingHom.ker (RingHomClass.toRingHom f)) (hsurj : Function.Surjective f) :
    (A ⧸ J) ≃ₐ[R] B :=
  AlgEquiv.ofBijective
    (Ideal.Quotient.liftₐ J f fun _ ha ↦ hker.le ha)
    ⟨by
      rw [injective_iff_map_eq_zero]
      intro q hq
      refine Submodule.Quotient.induction_on _ q (fun a ha ↦ ?_) hq
      rw [Submodule.Quotient.mk_eq_zero, hker]; exact ha,
     fun b ↦ by obtain ⟨a, rfl⟩ := hsurj b; exact ⟨Ideal.Quotient.mk J a, rfl⟩⟩

/-- Canonical `R`-algebra isomorphism
`(MvPolynomial Λ R ⧸ RingHom.ker (reesAlgebra.mvPolynomialEval s hs)) ≃ₐ[R] reesAlgebra I` for any
generating family `s : Λ → R` of `I`. -/
noncomputable def quotientKerMvPolynomialEvalEquiv {I : Ideal R} {Λ : Type*} {s : Λ → R}
    (hs : ∀ i, s i ∈ I) (hspan : Ideal.span (Set.range s) = I) :
    (MvPolynomial Λ R ⧸ RingHom.ker (RingHomClass.toRingHom (mvPolynomialEval s hs))) ≃ₐ[R]
      reesAlgebra I :=
  quotientEquivOfKerEq rfl (mvPolynomialEval_surjective hs hspan)

theorem quotientKerMvPolynomialEvalEquiv_def {I : Ideal R} {Λ : Type*} {s : Λ → R}
    (hs : ∀ i, s i ∈ I) (hspan : Ideal.span (Set.range s) = I) :
    (quotientKerMvPolynomialEvalEquiv hs hspan).toAlgHom =
      Ideal.Quotient.liftₐ (RingHom.ker (RingHomClass.toRingHom (mvPolynomialEval s hs)))
        (mvPolynomialEval s hs) (fun _ hP ↦ hP) := (rfl)

@[simp, grind =] theorem quotientKerMvPolynomialEvalEquiv_mk {I : Ideal R} {Λ : Type*} {s : Λ → R}
    (hs : ∀ i, s i ∈ I) (hspan : Ideal.span (Set.range s) = I) (P : MvPolynomial Λ R) :
    quotientKerMvPolynomialEvalEquiv hs hspan
      (Ideal.Quotient.mk (RingHom.ker (RingHomClass.toRingHom (mvPolynomialEval s hs))) P) =
      mvPolynomialEval s hs P := (rfl)

/-- Inverse action of `reesAlgebra.quotientKerMvPolynomialEvalEquiv` on degree-`1` generators. -/
theorem quotientKerMvPolynomialEvalEquiv_symm_monomialDegreeOne {I : Ideal R} {Λ : Type*}
    {s : Λ → R} (hs : ∀ i, s i ∈ I) (hspan : Ideal.span (Set.range s) = I) (i : Λ) :
    (quotientKerMvPolynomialEvalEquiv hs hspan).symm (monomialDegreeOne (hs i)) =
      Ideal.Quotient.mk (RingHom.ker (RingHomClass.toRingHom (mvPolynomialEval s hs)))
        (MvPolynomial.X i) := by
  apply (quotientKerMvPolynomialEvalEquiv hs hspan).injective
  rw [AlgEquiv.apply_symm_apply, quotientKerMvPolynomialEvalEquiv_mk, mvPolynomialEval_X]

/-- The universal Rees elimination ideal in `MvPolynomial (Option Λ) R`, generated by
`X (some i) - X none * C (s i)` for `i : Λ`. -/
noncomputable def eliminationIdeal {Λ : Type*} (s : Λ → R) :
    Ideal (MvPolynomial (Option Λ) R) :=
  Ideal.span (Set.range fun i : Λ ↦
    MvPolynomial.X (some i) - MvPolynomial.X none * MvPolynomial.C (s i))

theorem eliminationIdeal_def {Λ : Type*} (s : Λ → R) :
    eliminationIdeal s =
      Ideal.span (Set.range fun i : Λ ↦
        MvPolynomial.X (some i) - MvPolynomial.X none * MvPolynomial.C (s i)) := (rfl)

/-- Evaluation `R`-algebra homomorphism `MvPolynomial (Option Λ) R →ₐ[R] R[X]` sending
`X none ↦ Polynomial.X` and `X (some i) ↦ Polynomial.C (s i) * Polynomial.X`. -/
noncomputable def eliminationEval {Λ : Type*} (s : Λ → R) :
    MvPolynomial (Option Λ) R →ₐ[R] R[X] :=
  MvPolynomial.aeval (Option.elim' Polynomial.X fun i ↦ Polynomial.C (s i) * Polynomial.X)

theorem eliminationEval_def {Λ : Type*} (s : Λ → R) :
    eliminationEval s =
      MvPolynomial.aeval (Option.elim' Polynomial.X fun i ↦ Polynomial.C (s i) * Polynomial.X) :=
  (rfl)

@[simp, grind =] theorem eliminationEval_X_none {Λ : Type*} (s : Λ → R) :
    eliminationEval s (MvPolynomial.X none) = Polynomial.X :=
  MvPolynomial.aeval_X _ none

@[simp, grind =] theorem eliminationEval_X_some {Λ : Type*} (s : Λ → R) (i : Λ) :
    eliminationEval s (MvPolynomial.X (some i)) = Polynomial.C (s i) * Polynomial.X :=
  MvPolynomial.aeval_X _ (some i)

/-- Restricting `reesAlgebra.eliminationEval s` along `MvPolynomial.rename some` agrees with
`reesAlgebra.mvPolynomialEval s hs` composed with the ambient inclusion `reesAlgebra I →ₐ[R] R[X]`.
-/
theorem eliminationEval_comp_rename_some {I : Ideal R} {Λ : Type*} (s : Λ → R)
    (hs : ∀ i, s i ∈ I) :
    (eliminationEval s).comp (MvPolynomial.rename (R := R) some) =
      (reesAlgebra I).val.comp (mvPolynomialEval s hs) := by
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  rw [AlgHom.comp_apply, MvPolynomial.rename_X, eliminationEval_X_some, AlgHom.comp_apply,
    mvPolynomialEval_X, Subalgebra.coe_val, coe_monomialDegreeOne, C_mul_X_eq_monomial]

/-- The kernel of `reesAlgebra.eliminationEval s` equals `reesAlgebra.eliminationIdeal s` over any
commutative ring `R`. -/
theorem ker_eliminationEval {Λ : Type*} (s : Λ → R) :
    RingHom.ker (RingHomClass.toRingHom (eliminationEval s)) = eliminationIdeal s := by
  let J := eliminationIdeal s
  let q := Ideal.Quotient.mkₐ R J
  let sect : R[X] →ₐ[R] MvPolynomial (Option Λ) R ⧸ J :=
    Polynomial.aeval (q (MvPolynomial.X none))
  have hrel (i : Λ) :
      q (MvPolynomial.X (some i)) = q (MvPolynomial.X none * MvPolynomial.C (s i)) :=
    Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_range_self i))
  have hcomp : sect.comp (eliminationEval s) = q := by
    refine MvPolynomial.algHom_ext fun x ↦ ?_
    cases x with
    | none => rw [AlgHom.comp_apply, eliminationEval_X_none, Polynomial.aeval_X]
    | some i =>
      rw [AlgHom.comp_apply, eliminationEval_X_some, map_mul, Polynomial.aeval_C,
        Polynomial.aeval_X, hrel i, map_mul, mul_comm, MvPolynomial.C_eq_algebraMap,
        AlgHom.commutes]
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · intro p hp
    have hp0 : eliminationEval s p = 0 := hp
    have hq0 : q p = 0 := by rw [← hcomp, AlgHom.comp_apply, hp0, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mp hq0
  · rintro _ ⟨i, rfl⟩
    change eliminationEval s
      (MvPolynomial.X (some i) - MvPolynomial.X none * MvPolynomial.C (s i)) = 0
    rw [map_sub, map_mul, eliminationEval_X_some, eliminationEval_X_none,
      MvPolynomial.C_eq_algebraMap, AlgHom.commutes, Polynomial.algebraMap_eq, mul_comm, sub_self]

/-- **Universal Rees elimination theorem**: for any family `s : Λ → R` with `hs : ∀ i, s i ∈ I`,
the contraction `(reesAlgebra.eliminationIdeal s).comap (MvPolynomial.rename some)` equals the Rees
defining ideal `RingHom.ker (reesAlgebra.mvPolynomialEval s hs)`. -/
theorem comap_rename_some_eliminationIdeal {I : Ideal R} {Λ : Type*} (s : Λ → R)
    (hs : ∀ i, s i ∈ I) :
    (eliminationIdeal s).comap (RingHomClass.toRingHom (MvPolynomial.rename (R := R) some)) =
      RingHom.ker (RingHomClass.toRingHom (mvPolynomialEval s hs)) := by
  rw [← ker_eliminationEval]
  ext p
  change eliminationEval s (MvPolynomial.rename some p) = 0 ↔ mvPolynomialEval s hs p = 0
  rw [← AlgHom.comp_apply, eliminationEval_comp_rename_some s hs, AlgHom.comp_apply,
    Subalgebra.coe_val, ZeroMemClass.coe_eq_zero]

/-- Canonical `R`-algebra isomorphism identifying
`MvPolynomial Λ R ⧸ (reesAlgebra.eliminationIdeal s).comap (MvPolynomial.rename some)` with
`reesAlgebra I` for any generating family `s` of `I`. -/
noncomputable def quotientEliminationComapEquiv {I : Ideal R} {Λ : Type*} {s : Λ → R}
    (hs : ∀ i, s i ∈ I) (hspan : Ideal.span (Set.range s) = I) :
    (MvPolynomial Λ R ⧸ (eliminationIdeal s).comap
        (RingHomClass.toRingHom (MvPolynomial.rename (R := R) some))) ≃ₐ[R]
      reesAlgebra I :=
  quotientEquivOfKerEq (comap_rename_some_eliminationIdeal s hs)
    (mvPolynomialEval_surjective hs hspan)

theorem quotientEliminationComapEquiv_def {I : Ideal R} {Λ : Type*} {s : Λ → R}
    (hs : ∀ i, s i ∈ I) (hspan : Ideal.span (Set.range s) = I) :
    (quotientEliminationComapEquiv hs hspan).toAlgHom =
      Ideal.Quotient.liftₐ
        ((eliminationIdeal s).comap (RingHomClass.toRingHom (MvPolynomial.rename (R := R) some)))
        (mvPolynomialEval s hs)
        (fun _ hP ↦ RingHom.mem_ker.mp ((comap_rename_some_eliminationIdeal s hs).le hP)) := (rfl)

@[simp, grind =] theorem quotientEliminationComapEquiv_mk {I : Ideal R} {Λ : Type*} {s : Λ → R}
    (hs : ∀ i, s i ∈ I) (hspan : Ideal.span (Set.range s) = I) (P : MvPolynomial Λ R) :
    quotientEliminationComapEquiv hs hspan
      (Ideal.Quotient.mk
        ((eliminationIdeal s).comap (RingHomClass.toRingHom (MvPolynomial.rename (R := R) some)))
        P) =
      mvPolynomialEval s hs P := (rfl)

/-- Inverse action of `reesAlgebra.quotientEliminationComapEquiv` on degree-`1` generators. -/
theorem quotientEliminationComapEquiv_symm_monomialDegreeOne {I : Ideal R} {Λ : Type*}
    {s : Λ → R} (hs : ∀ i, s i ∈ I) (hspan : Ideal.span (Set.range s) = I) (i : Λ) :
    (quotientEliminationComapEquiv hs hspan).symm (monomialDegreeOne (hs i)) =
      Ideal.Quotient.mk
        ((eliminationIdeal s).comap (RingHomClass.toRingHom (MvPolynomial.rename (R := R) some)))
        (MvPolynomial.X i) := by
  apply (quotientEliminationComapEquiv hs hspan).injective
  rw [AlgEquiv.apply_symm_apply, quotientEliminationComapEquiv_mk, mvPolynomialEval_X]

end UniversalElimination

/-! ### Flattened polynomial-ring presentation, Gröbner elimination, and linear type -/

private noncomputable def sumSwapEquiv (K σ Λ : Type*) [CommRing K] :
    MvPolynomial (σ ⊕ Λ) K ≃ₐ[K] MvPolynomial Λ (MvPolynomial σ K) :=
  (MvPolynomial.renameEquiv K (Equiv.sumComm σ Λ)).trans (MvPolynomial.sumAlgEquiv K Λ σ)

private def optionSumEquiv (σ Λ : Type*) : Option (σ ⊕ Λ) ≃ Option Λ ⊕ σ where
  toFun
    | none => Sum.inl none
    | some (Sum.inl j) => Sum.inr j
    | some (Sum.inr i) => Sum.inl (some i)
  invFun
    | Sum.inl none => none
    | Sum.inl (some i) => some (Sum.inr i)
    | Sum.inr j => some (Sum.inl j)
  left_inv | none => rfl | some (Sum.inl _) => rfl | some (Sum.inr _) => rfl
  right_inv | Sum.inl none => rfl | Sum.inl (some _) => rfl | Sum.inr _ => rfl

private noncomputable def optionSumAlgEquiv (K σ Λ : Type*) [CommRing K] :
    MvPolynomial (Option (σ ⊕ Λ)) K ≃ₐ[K] MvPolynomial (Option Λ) (MvPolynomial σ K) :=
  (MvPolynomial.renameEquiv K (optionSumEquiv σ Λ)).trans
    (MvPolynomial.sumAlgEquiv K (Option Λ) σ)

section PolynomialRingElimination

variable {K σ Λ : Type*} [CommRing K]

private lemma sumSwapEquiv_X_inl (j : σ) :
    sumSwapEquiv K σ Λ (MvPolynomial.X (Sum.inl j)) = MvPolynomial.C (MvPolynomial.X j) := by
  simp [sumSwapEquiv]

private lemma sumSwapEquiv_X_inr (i : Λ) :
    sumSwapEquiv K σ Λ (MvPolynomial.X (Sum.inr i)) = MvPolynomial.X i := by
  simp [sumSwapEquiv]

private lemma sumSwapEquiv_rename_inl (p : MvPolynomial σ K) :
    sumSwapEquiv K σ Λ (MvPolynomial.rename Sum.inl p) = MvPolynomial.C p := by
  have hcomp : (sumSwapEquiv K σ Λ).toAlgHom.comp (MvPolynomial.rename (R := K) Sum.inl) =
      IsScalarTower.toAlgHom K (MvPolynomial σ K) (MvPolynomial Λ (MvPolynomial σ K)) := by
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    rw [AlgHom.comp_apply, MvPolynomial.rename_X, AlgEquiv.coe_toAlgHom, sumSwapEquiv_X_inl,
      IsScalarTower.coe_toAlgHom', MvPolynomial.C_eq_algebraMap]
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, IsScalarTower.coe_toAlgHom',
    MvPolynomial.C_eq_algebraMap] using AlgHom.congr_fun hcomp p

private lemma optionSumAlgEquiv_rename_some_inl (p : MvPolynomial σ K) :
    optionSumAlgEquiv K σ Λ (MvPolynomial.rename (some ∘ Sum.inl) p) = MvPolynomial.C p := by
  have hcomp :
      (optionSumAlgEquiv K σ Λ).toAlgHom.comp (MvPolynomial.rename (R := K) (some ∘ Sum.inl)) =
        IsScalarTower.toAlgHom K (MvPolynomial σ K)
          (MvPolynomial (Option Λ) (MvPolynomial σ K)) := by
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    simp [optionSumAlgEquiv, optionSumEquiv]
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, IsScalarTower.coe_toAlgHom',
    MvPolynomial.C_eq_algebraMap] using AlgHom.congr_fun hcomp p

private lemma optionSumAlgEquiv_comp_rename_some :
    (optionSumAlgEquiv K σ Λ).toAlgHom.comp (MvPolynomial.rename (R := K) some) =
      ((MvPolynomial.rename (R := MvPolynomial σ K) some).restrictScalars K).comp
        (sumSwapEquiv K σ Λ).toAlgHom := by
  refine MvPolynomial.algHom_ext fun x ↦ ?_
  cases x <;> simp [optionSumAlgEquiv, optionSumEquiv, sumSwapEquiv]

/-- Flattened evaluation `K`-algebra homomorphism `MvPolynomial (σ ⊕ Λ) K →ₐ[K] reesAlgebra I` for
an ideal `I` of `MvPolynomial σ K` with elements `s : Λ → MvPolynomial σ K`, sending
`X (Sum.inl j) ↦ algebraMap (MvPolynomial σ K) (reesAlgebra I) (X j)` and
`X (Sum.inr i) ↦ monomialDegreeOne (hs i)`. -/
noncomputable def mvPolynomialSumEval {I : Ideal (MvPolynomial σ K)} (s : Λ → MvPolynomial σ K)
    (hs : ∀ i, s i ∈ I) : MvPolynomial (σ ⊕ Λ) K →ₐ[K] reesAlgebra I :=
  ((mvPolynomialEval s hs).restrictScalars K).comp (sumSwapEquiv K σ Λ).toAlgHom

theorem mvPolynomialSumEval_def {I : Ideal (MvPolynomial σ K)} (s : Λ → MvPolynomial σ K)
    (hs : ∀ i, s i ∈ I) :
    mvPolynomialSumEval s hs =
      ((mvPolynomialEval s hs).restrictScalars K).comp
        ((MvPolynomial.renameEquiv K (Equiv.sumComm σ Λ)).trans
          (MvPolynomial.sumAlgEquiv K Λ σ)).toAlgHom := (rfl)

@[simp, grind =] theorem mvPolynomialSumEval_X_inl {I : Ideal (MvPolynomial σ K)}
    (s : Λ → MvPolynomial σ K) (hs : ∀ i, s i ∈ I) (j : σ) :
    mvPolynomialSumEval s hs (MvPolynomial.X (Sum.inl j)) =
      algebraMap (MvPolynomial σ K) (reesAlgebra I) (MvPolynomial.X j) := by
  rw [mvPolynomialSumEval, AlgHom.comp_apply, AlgHom.coe_restrictScalars', AlgEquiv.coe_toAlgHom,
    sumSwapEquiv_X_inl, MvPolynomial.C_eq_algebraMap, AlgHom.commutes]

@[simp, grind =] theorem mvPolynomialSumEval_X_inr {I : Ideal (MvPolynomial σ K)}
    (s : Λ → MvPolynomial σ K) (hs : ∀ i, s i ∈ I) (i : Λ) :
    mvPolynomialSumEval s hs (MvPolynomial.X (Sum.inr i)) = monomialDegreeOne (hs i) := by
  rw [mvPolynomialSumEval, AlgHom.comp_apply, AlgHom.coe_restrictScalars', AlgEquiv.coe_toAlgHom,
    sumSwapEquiv_X_inr, mvPolynomialEval_X]

@[simp, grind =] theorem mvPolynomialSumEval_rename_inl {I : Ideal (MvPolynomial σ K)}
    (s : Λ → MvPolynomial σ K) (hs : ∀ i, s i ∈ I) (p : MvPolynomial σ K) :
    mvPolynomialSumEval s hs (MvPolynomial.rename Sum.inl p) =
      algebraMap (MvPolynomial σ K) (reesAlgebra I) p := by
  rw [mvPolynomialSumEval, AlgHom.comp_apply, AlgHom.coe_restrictScalars', AlgEquiv.coe_toAlgHom,
    sumSwapEquiv_rename_inl, MvPolynomial.C_eq_algebraMap, AlgHom.commutes]

/-- When `s` generates `I`, `reesAlgebra.mvPolynomialSumEval s hs` is surjective. -/
theorem mvPolynomialSumEval_surjective {I : Ideal (MvPolynomial σ K)} {s : Λ → MvPolynomial σ K}
    (hs : ∀ i, s i ∈ I) (hspan : Ideal.span (Set.range s) = I) :
    Function.Surjective (mvPolynomialSumEval s hs) :=
  (mvPolynomialEval_surjective hs hspan).comp (sumSwapEquiv K σ Λ).surjective

/-- Canonical `K`-algebra isomorphism
`(MvPolynomial (σ ⊕ Λ) K ⧸ RingHom.ker (mvPolynomialSumEval s hs)) ≃ₐ[K] reesAlgebra I` for any
generating family `s` of `I ⊆ MvPolynomial σ K`. -/
noncomputable def quotientKerMvPolynomialSumEvalEquiv {I : Ideal (MvPolynomial σ K)}
    {s : Λ → MvPolynomial σ K} (hs : ∀ i, s i ∈ I) (hspan : Ideal.span (Set.range s) = I) :
    (MvPolynomial (σ ⊕ Λ) K ⧸ RingHom.ker (RingHomClass.toRingHom (mvPolynomialSumEval s hs)))
      ≃ₐ[K] reesAlgebra I :=
  quotientEquivOfKerEq rfl (mvPolynomialSumEval_surjective hs hspan)

theorem quotientKerMvPolynomialSumEvalEquiv_def {I : Ideal (MvPolynomial σ K)}
    {s : Λ → MvPolynomial σ K} (hs : ∀ i, s i ∈ I) (hspan : Ideal.span (Set.range s) = I) :
    (quotientKerMvPolynomialSumEvalEquiv hs hspan).toAlgHom =
      Ideal.Quotient.liftₐ (RingHom.ker (RingHomClass.toRingHom (mvPolynomialSumEval s hs)))
        (mvPolynomialSumEval s hs) (fun _ hP ↦ hP) := (rfl)

@[simp, grind =] theorem quotientKerMvPolynomialSumEvalEquiv_mk {I : Ideal (MvPolynomial σ K)}
    {s : Λ → MvPolynomial σ K} (hs : ∀ i, s i ∈ I) (hspan : Ideal.span (Set.range s) = I)
    (P : MvPolynomial (σ ⊕ Λ) K) :
    quotientKerMvPolynomialSumEvalEquiv hs hspan
      (Ideal.Quotient.mk (RingHom.ker (RingHomClass.toRingHom (mvPolynomialSumEval s hs))) P) =
      mvPolynomialSumEval s hs P := (rfl)

/-- Inverse action of `reesAlgebra.quotientKerMvPolynomialSumEvalEquiv` on degree-`1` generators. -/
theorem quotientKerMvPolynomialSumEvalEquiv_symm_monomialDegreeOne
    {I : Ideal (MvPolynomial σ K)} {s : Λ → MvPolynomial σ K} (hs : ∀ i, s i ∈ I)
    (hspan : Ideal.span (Set.range s) = I) (i : Λ) :
    (quotientKerMvPolynomialSumEvalEquiv hs hspan).symm (monomialDegreeOne (hs i)) =
      Ideal.Quotient.mk (RingHom.ker (RingHomClass.toRingHom (mvPolynomialSumEval s hs)))
        (MvPolynomial.X (Sum.inr i)) := by
  apply (quotientKerMvPolynomialSumEvalEquiv hs hspan).injective
  rw [AlgEquiv.apply_symm_apply, quotientKerMvPolynomialSumEvalEquiv_mk, mvPolynomialSumEval_X_inr]

/-- Flattened Rees elimination ideal in `MvPolynomial (Option (σ ⊕ Λ)) K`, generated by
`X (some (Sum.inr i)) - X none * rename (some ∘ Sum.inl) (s i)` for `i : Λ`. -/
noncomputable def sumEliminationIdeal (s : Λ → MvPolynomial σ K) :
    Ideal (MvPolynomial (Option (σ ⊕ Λ)) K) :=
  Ideal.span (Set.range fun i : Λ ↦
    MvPolynomial.X (some (Sum.inr i)) -
      MvPolynomial.X none * MvPolynomial.rename (some ∘ Sum.inl) (s i))

theorem sumEliminationIdeal_def (s : Λ → MvPolynomial σ K) :
    sumEliminationIdeal s =
      Ideal.span (Set.range fun i : Λ ↦
        MvPolynomial.X (some (Sum.inr i)) -
          MvPolynomial.X none * MvPolynomial.rename (some ∘ Sum.inl) (s i)) := (rfl)

/-- **Flattened Rees elimination theorem**: for any `s : Λ → MvPolynomial σ K` with
`hs : ∀ i, s i ∈ I`, eliminating `X none` from `reesAlgebra.sumEliminationIdeal s` recovers the
flattened Rees defining ideal `RingHom.ker (reesAlgebra.mvPolynomialSumEval s hs)`. -/
theorem comap_rename_some_sumEliminationIdeal {I : Ideal (MvPolynomial σ K)}
    (s : Λ → MvPolynomial σ K) (hs : ∀ i, s i ∈ I) :
    (sumEliminationIdeal s).comap (RingHomClass.toRingHom (MvPolynomial.rename (R := K) some)) =
      RingHom.ker (RingHomClass.toRingHom (mvPolynomialSumEval s hs)) := by
  let e := optionSumAlgEquiv K σ Λ
  let e₀ := sumSwapEquiv K σ Λ
  have hmap : (sumEliminationIdeal s).map e.toAlgHom.toRingHom = eliminationIdeal s := by
    rw [sumEliminationIdeal_def, eliminationIdeal_def, Ideal.map_span, ← Set.range_comp]
    congr 1; ext p
    simp only [Set.mem_range, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AlgEquiv.coe_toAlgHom, map_sub, map_mul, e, optionSumAlgEquiv_rename_some_inl]
    have h1 (i : Λ) : optionSumAlgEquiv K σ Λ (MvPolynomial.X (some (Sum.inr i))) =
        MvPolynomial.X (some i) := by simp [optionSumAlgEquiv, optionSumEquiv]
    have h0 : optionSumAlgEquiv K σ Λ (MvPolynomial.X none) = MvPolynomial.X none := by
      simp [optionSumAlgEquiv, optionSumEquiv]
    simp only [h1, h0]
  have hsum : sumEliminationIdeal s = (eliminationIdeal s).comap e.toAlgHom.toRingHom := by
    rw [← hmap, Ideal.comap_map_of_bijective e.toAlgHom.toRingHom e.bijective]
  ext p
  rw [Ideal.mem_comap, hsum, Ideal.mem_comap]
  change e (MvPolynomial.rename some p) ∈ eliminationIdeal s ↔ mvPolynomialSumEval s hs p = 0
  have hrew : e (MvPolynomial.rename (R := K) some p) =
      MvPolynomial.rename (R := MvPolynomial σ K) some (e₀ p) :=
    AlgHom.congr_fun (optionSumAlgEquiv_comp_rename_some (K := K) (σ := σ) (Λ := Λ)) p
  rw [hrew]
  change e₀ p ∈ (eliminationIdeal s).comap
      (RingHomClass.toRingHom (MvPolynomial.rename (R := MvPolynomial σ K) some)) ↔ _
  rw [comap_rename_some_eliminationIdeal s hs]
  rfl

/-- Canonical `K`-algebra isomorphism identifying
`MvPolynomial (σ ⊕ Λ) K ⧸ (sumEliminationIdeal s).comap (MvPolynomial.rename some)` with
`reesAlgebra I` for any generating family `s` of `I ⊆ MvPolynomial σ K`. -/
noncomputable def quotientSumEliminationComapEquiv {I : Ideal (MvPolynomial σ K)}
    {s : Λ → MvPolynomial σ K} (hs : ∀ i, s i ∈ I) (hspan : Ideal.span (Set.range s) = I) :
    (MvPolynomial (σ ⊕ Λ) K ⧸ (sumEliminationIdeal s).comap
        (RingHomClass.toRingHom (MvPolynomial.rename (R := K) some)))
      ≃ₐ[K] reesAlgebra I :=
  quotientEquivOfKerEq (comap_rename_some_sumEliminationIdeal s hs)
    (mvPolynomialSumEval_surjective hs hspan)

theorem quotientSumEliminationComapEquiv_def {I : Ideal (MvPolynomial σ K)}
    {s : Λ → MvPolynomial σ K} (hs : ∀ i, s i ∈ I) (hspan : Ideal.span (Set.range s) = I) :
    (quotientSumEliminationComapEquiv hs hspan).toAlgHom =
      Ideal.Quotient.liftₐ ((sumEliminationIdeal s).comap
          (RingHomClass.toRingHom (MvPolynomial.rename (R := K) some)))
        (mvPolynomialSumEval s hs)
        (fun _ hP ↦ RingHom.mem_ker.mp ((comap_rename_some_sumEliminationIdeal s hs).le hP)) :=
  (rfl)

@[simp, grind =] theorem quotientSumEliminationComapEquiv_mk {I : Ideal (MvPolynomial σ K)}
    {s : Λ → MvPolynomial σ K} (hs : ∀ i, s i ∈ I) (hspan : Ideal.span (Set.range s) = I)
    (P : MvPolynomial (σ ⊕ Λ) K) :
    quotientSumEliminationComapEquiv hs hspan
      (Ideal.Quotient.mk ((sumEliminationIdeal s).comap
          (RingHomClass.toRingHom (MvPolynomial.rename (R := K) some))) P) =
      mvPolynomialSumEval s hs P := (rfl)

/-- **Gröbner basis elimination theorem for Rees defining ideals**: if `G` is a Gröbner basis of
`reesAlgebra.sumEliminationIdeal s` with respect to `m₀.optionLex`, then
`MvPolynomial.rename some ⁻¹' G` is an `m₀`-Gröbner basis of
`RingHom.ker (reesAlgebra.mvPolynomialSumEval s hs)`. -/
theorem isGroebnerBasis_ker_mvPolynomialSumEval_of_optionLex {I : Ideal (MvPolynomial σ K)}
    (s : Λ → MvPolynomial σ K) (hs : ∀ i, s i ∈ I) {m₀ : MonomialOrder (σ ⊕ Λ)}
    {G : Set (MvPolynomial (Option (σ ⊕ Λ)) K)}
    (hG : m₀.optionLex.IsGroebnerBasis G (sumEliminationIdeal s)) :
    m₀.IsGroebnerBasis (MvPolynomial.rename (R := K) some ⁻¹' G)
      (RingHom.ker (RingHomClass.toRingHom (mvPolynomialSumEval s hs))) := by
  rw [← comap_rename_some_sumEliminationIdeal s hs]
  exact hG.comap_rename_optionLex

/-- Generating-set corollary of `isGroebnerBasis_ker_mvPolynomialSumEval_of_optionLex`: the
elements of an `m₀.optionLex`-Gröbner basis of `sumEliminationIdeal s` free of `X none` generate
`RingHom.ker (mvPolynomialSumEval s hs)`. -/
theorem ker_mvPolynomialSumEval_eq_span_of_optionLex {I : Ideal (MvPolynomial σ K)}
    (s : Λ → MvPolynomial σ K) (hs : ∀ i, s i ∈ I) {m₀ : MonomialOrder (σ ⊕ Λ)}
    {G : Set (MvPolynomial (Option (σ ⊕ Λ)) K)}
    (hG : m₀.optionLex.IsGroebnerBasis G (sumEliminationIdeal s)) :
    RingHom.ker (RingHomClass.toRingHom (mvPolynomialSumEval s hs)) =
      Ideal.span (MvPolynomial.rename (R := K) some ⁻¹' G) :=
  (isGroebnerBasis_ker_mvPolynomialSumEval_of_optionLex s hs hG).ideal_eq_span

/-- The flattened linear-syzygy ideal in `MvPolynomial (σ ⊕ Λ) K`, generated by polynomials
homogeneous of degree `1` in the `Sum.inr` variables (weighted homogeneous of weight `1` for
`Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)`) lying in `RingHom.ker (mvPolynomialSumEval s hs)`. -/
noncomputable def sumLinearSyzygyIdeal {I : Ideal (MvPolynomial σ K)} (s : Λ → MvPolynomial σ K)
    (hs : ∀ i, s i ∈ I) : Ideal (MvPolynomial (σ ⊕ Λ) K) :=
  Ideal.span {L : MvPolynomial (σ ⊕ Λ) K |
    L.IsWeightedHomogeneous (Sum.elim (fun _ ↦ (0 : ℕ)) (fun _ ↦ 1)) 1 ∧
      mvPolynomialSumEval s hs L = 0}

theorem sumLinearSyzygyIdeal_def {I : Ideal (MvPolynomial σ K)} (s : Λ → MvPolynomial σ K)
    (hs : ∀ i, s i ∈ I) :
    sumLinearSyzygyIdeal s hs =
      Ideal.span {L : MvPolynomial (σ ⊕ Λ) K |
        L.IsWeightedHomogeneous (Sum.elim (fun _ ↦ (0 : ℕ)) (fun _ ↦ 1)) 1 ∧
          mvPolynomialSumEval s hs L = 0} := (rfl)

/-- Every polynomial homogeneous of degree `1` in the `Sum.inr` variables in
`RingHom.ker (mvPolynomialSumEval s hs)` belongs to `reesAlgebra.sumLinearSyzygyIdeal s hs`. -/
theorem mem_sumLinearSyzygyIdeal_of_isWeightedHomogeneous {I : Ideal (MvPolynomial σ K)}
    {s : Λ → MvPolynomial σ K} {hs : ∀ i, s i ∈ I} {L : MvPolynomial (σ ⊕ Λ) K}
    (hL : L.IsWeightedHomogeneous (Sum.elim (fun _ ↦ (0 : ℕ)) (fun _ ↦ 1)) 1)
    (hker : mvPolynomialSumEval s hs L = 0) : L ∈ sumLinearSyzygyIdeal s hs :=
  Ideal.subset_span ⟨hL, hker⟩

/-- `reesAlgebra.sumLinearSyzygyIdeal s hs ≤ RingHom.ker (reesAlgebra.mvPolynomialSumEval s hs)`. -/
theorem sumLinearSyzygyIdeal_le_ker_mvPolynomialSumEval {I : Ideal (MvPolynomial σ K)}
    (s : Λ → MvPolynomial σ K) (hs : ∀ i, s i ∈ I) :
    sumLinearSyzygyIdeal s hs ≤ RingHom.ker (RingHomClass.toRingHom (mvPolynomialSumEval s hs)) :=
  Ideal.span_le.mpr fun _ hL ↦ hL.2

private lemma sumSwapEquiv_monomial_isHomogeneous (e : σ ⊕ Λ →₀ ℕ) (c : K) :
    (sumSwapEquiv K σ Λ (MvPolynomial.monomial e c)).IsHomogeneous
      (Finsupp.weight (Sum.elim (fun _ ↦ (0 : ℕ)) (fun _ ↦ 1)) e) := by
  induction e using Finsupp.induction with
  | zero =>
    rw [map_zero, ← MvPolynomial.C_apply]
    simp only [sumSwapEquiv, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
      MvPolynomial.rename_C, MvPolynomial.sumAlgEquiv_C_inl]
    exact MvPolynomial.isHomogeneous_C _ _
  | single_add a b f _ _ ih =>
    have hmul : MvPolynomial.monomial (Finsupp.single a b + f) c =
        MvPolynomial.X a ^ b * MvPolynomial.monomial f c := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hmul, map_mul, map_pow, map_add, Finsupp.weight_single, smul_eq_mul]
    cases a with
    | inl j =>
      rw [sumSwapEquiv_X_inl, ← map_pow, Sum.elim_inl, mul_zero, zero_add]
      simpa only [zero_add] using (MvPolynomial.isHomogeneous_C _ _).mul ih
    | inr i =>
      rw [sumSwapEquiv_X_inr, Sum.elim_inr, mul_one]
      exact (MvPolynomial.isHomogeneous_X_pow i b).mul ih

private lemma rename_inl_isWeightedHomogeneous_zero (p : MvPolynomial σ K) :
    (MvPolynomial.rename (R := K) (Sum.inl : σ → σ ⊕ Λ) p).IsWeightedHomogeneous
      (Sum.elim (fun _ ↦ (0 : ℕ)) (fun _ ↦ 1)) 0 := by
  induction p using MvPolynomial.induction_on with
  | C k => rw [MvPolynomial.rename_C]; exact MvPolynomial.isWeightedHomogeneous_C _ k
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p j hp =>
    rw [map_mul, MvPolynomial.rename_X]
    simpa only [Sum.elim_inl, add_zero] using hp.mul
      (MvPolynomial.isWeightedHomogeneous_X K (Sum.elim (fun _ ↦ (0 : ℕ)) (fun _ ↦ 1)) (Sum.inl j))

private lemma symm_sumSwapEquiv_isWeightedHomogeneous_one {P : MvPolynomial Λ (MvPolynomial σ K)}
    (hP : P.IsHomogeneous 1) :
    ((sumSwapEquiv K σ Λ).symm P).IsWeightedHomogeneous
      (Sum.elim (fun _ ↦ (0 : ℕ)) (fun _ ↦ 1)) 1 := by
  have hmem : P ∈ Submodule.span (MvPolynomial σ K) (Set.range (MvPolynomial.X : Λ → _)) := by
    rwa [← MvPolynomial.homogeneousSubmodule_one_eq_span_X, MvPolynomial.mem_homogeneousSubmodule]
  clear hP
  induction hmem using Submodule.span_induction with
  | mem Q hQ =>
    obtain ⟨i, rfl⟩ := hQ
    have hX : (sumSwapEquiv K σ Λ).symm (MvPolynomial.X i) = MvPolynomial.X (Sum.inr i) :=
      (sumSwapEquiv K σ Λ).injective <| by rw [AlgEquiv.apply_symm_apply, sumSwapEquiv_X_inr]
    rw [hX]
    exact MvPolynomial.isWeightedHomogeneous_X K (Sum.elim (fun _ ↦ (0 : ℕ)) (fun _ ↦ 1))
      (Sum.inr i)
  | zero => rw [map_zero]; exact MvPolynomial.isWeightedHomogeneous_zero _ _ _
  | add Q₁ Q₂ _ _ h₁ h₂ => rw [map_add]; exact h₁.add h₂
  | smul p Q _ hQ =>
    have hC : (sumSwapEquiv K σ Λ).symm (MvPolynomial.C p) = MvPolynomial.rename Sum.inl p :=
      (sumSwapEquiv K σ Λ).injective <| by rw [AlgEquiv.apply_symm_apply, sumSwapEquiv_rename_inl]
    rw [MvPolynomial.smul_eq_C_mul, map_mul, hC]
    simpa only [zero_add] using (rename_inl_isWeightedHomogeneous_zero p).mul hQ

private lemma isWeightedHomogeneous_one_iff_sumSwapEquiv_isHomogeneous
    {L : MvPolynomial (σ ⊕ Λ) K} :
    L.IsWeightedHomogeneous (Sum.elim (fun _ ↦ (0 : ℕ)) (fun _ ↦ 1)) 1 ↔
      (sumSwapEquiv K σ Λ L).IsHomogeneous 1 := by
  refine ⟨fun hL ↦ ?_, fun hL ↦ ?_⟩
  · rw [← L.support_sum_monomial_coeff, map_sum]
    refine MvPolynomial.IsHomogeneous.sum _ _ 1 fun e he ↦ ?_
    rw [← hL (MvPolynomial.mem_support_iff.mp he)]
    exact sumSwapEquiv_monomial_isHomogeneous e (L.coeff e)
  · simpa only [AlgEquiv.symm_apply_apply] using symm_sumSwapEquiv_isWeightedHomogeneous_one hL

/-- **Flattened polynomial-ring linear-type criterion**: for any generating family
`s : Λ → MvPolynomial σ K` of an ideal `I` of `MvPolynomial σ K`, `I` is of linear type if and only
if `RingHom.ker (mvPolynomialSumEval s hs) = sumLinearSyzygyIdeal s hs`. -/
theorem isLinearType_iff_ker_mvPolynomialSumEval_eq {I : Ideal (MvPolynomial σ K)}
    {s : Λ → MvPolynomial σ K} (hs : ∀ i, s i ∈ I) (hspan : Ideal.span (Set.range s) = I) :
    I.IsLinearType ↔
      RingHom.ker (RingHomClass.toRingHom (mvPolynomialSumEval s hs)) =
        sumLinearSyzygyIdeal s hs := by
  rw [Ideal.isLinearType_iff_ker_mvPolynomialEval_eq_linearSyzygyIdeal hs hspan]
  let e₀ := sumSwapEquiv K σ Λ
  have hmap : (sumLinearSyzygyIdeal s hs).map e₀.toAlgHom.toRingHom = linearSyzygyIdeal s hs := by
    rw [sumLinearSyzygyIdeal_def, linearSyzygyIdeal_def, Ideal.map_span]
    congr 1; ext P
    simp only [Set.mem_image, Set.mem_ofPred_eq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AlgEquiv.coe_toAlgHom]
    refine ⟨fun ⟨L, ⟨hL, hker⟩, hPL⟩ ↦ hPL ▸
        ⟨isWeightedHomogeneous_one_iff_sumSwapEquiv_isHomogeneous.mp hL, hker⟩,
      fun ⟨hP, hker⟩ ↦ ⟨e₀.symm P, ⟨?_, ?_⟩, e₀.apply_symm_apply P⟩⟩
    · rwa [isWeightedHomogeneous_one_iff_sumSwapEquiv_isHomogeneous, e₀.apply_symm_apply]
    · change mvPolynomialEval s hs (e₀ (e₀.symm P)) = 0; rwa [e₀.apply_symm_apply]
  have hker : RingHom.ker (RingHomClass.toRingHom (mvPolynomialSumEval s hs)) =
      (RingHom.ker (RingHomClass.toRingHom (mvPolynomialEval s hs))).comap
        e₀.toAlgHom.toRingHom := rfl
  have hlin : sumLinearSyzygyIdeal s hs =
      (linearSyzygyIdeal s hs).comap e₀.toAlgHom.toRingHom := by
    rw [← hmap, Ideal.comap_map_of_bijective e₀.toAlgHom.toRingHom e₀.bijective]
  rw [hker, hlin]
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  have hm := congr_arg (Ideal.map e₀.toAlgHom.toRingHom) h
  rwa [Ideal.map_comap_of_surjective e₀.toAlgHom.toRingHom e₀.surjective,
    Ideal.map_comap_of_surjective e₀.toAlgHom.toRingHom e₀.surjective] at hm

end PolynomialRingElimination

end reesAlgebra

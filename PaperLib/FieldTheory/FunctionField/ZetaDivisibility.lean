module

public import PaperLib.FieldTheory.FunctionField.Maximal
public import TauCeti.FieldTheory.FunctionField.Automorphism.FixedField

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.CurveRiemannHypothesis
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.CurveZetaEuler
import PaperLib.FieldTheory.FunctionField.ConstantExtensionNorm
import PaperLib.NumberTheory.FunctionField.ConstantClassNumber
import PaperLib.NumberTheory.NumberField.KummerMultisetDivisibility
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.SplittingField.IsSplittingField
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Genus
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.PointPlace
import TauCeti.FieldTheory.FunctionField.Place.ConstantField
import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc
import TauCeti.FieldTheory.Galois.FixedField

/-!
# Kleiman--Serre $L$-Polynomial Divisibility and Subfield Inheritance of Maximality

This module proves the Kleiman--Serre $L$-polynomial divisibility theorem for finite extensions
of algebraic function fields over finite fields unconditionally under standard Lean axioms,
derives subfield and Galois-quotient inheritance of maximality together with genus monotonicity
and class-number divisibility, and establishes unconditional base cases and hypothesis-sharpness
counterexamples:

1. **Exact constant field descent and unconditional base cases**
   (`FunctionField.isIntegrallyClosedIn_of_isScalarTower`,
   `FunctionField.zetaPolynomial_dvd_of_genus_eq_zero`,
   `FunctionField.zetaPolynomial_ratFunc_dvd`): proving under standard Lean axioms that exactness
   of the constant field descends along arbitrary subextensions of fields and that $L$-polynomial
   divisibility holds unconditionally whenever the base function field has genus zero (in
   particular for `RatFunc k`).
2. **Kleiman--Serre $L$-polynomial divisibility and maximality inheritance**
   (`FunctionField.kleiman_serre_zetaPolynomial_dvd`,
   `FunctionField.genus_le_genus_of_finiteDimensional`,
   `FunctionField.classNumber_dvd_classNumber`, `FunctionField.isMaximal_of_subextension`,
   `FunctionField.isMaximal_intermediateField`, `FunctionField.zetaPolynomial_fixedField_dvd`,
   `FunctionField.isMaximal_fixedField`): proving Kleiman--Serre divisibility
   `TauCeti.zetaPolynomial k E ∣ TauCeti.zetaPolynomial k F` in `ℤ[X]` for any finite extension
   `F / E` of function fields with exact finite constant field `k` via constant-extension
   conorm--norm divisibility (`PaperLib.FunctionField`) and Kummer-theoretic
   multiset divisibility (`PaperLib.NumberTheory`), and deducing that every
   subextension and every finite-automorphism fixed field of a maximal function field is maximal.
3. **Hypothesis-sharpness counterexamples under standard Lean axioms**
   (`FunctionField.not_isMaximal_of_not_isSquare_natCard`,
   `FunctionField.not_isMaximal_of_prime_card_of_genus_pos`,
   `FunctionField.not_isMaximal_zmod_of_genus_pos`,
   `FunctionField.not_isMaximal_curveX3SubX_zmod_three`,
   `FunctionField.not_zetaPolynomial_curveX3SubX_dvd_ratFunc_zmod_three`): proving under standard
   Lean axioms that no positive-genus function field over a prime-order field is maximal, and that
   over `ZMod 3` the elliptic curve `y ^ 2 = x ^ 3 - x` and `RatFunc (ZMod 3)` both have exact
   constant field `ZMod 3` yet fail $L$-polynomial divisibility when the subextension hypothesis is
   dropped.

## Main declarations

- `FunctionField.isIntegrallyClosedIn_of_isScalarTower`,
  `FunctionField.isIntegrallyClosedIn_intermediateField`,
  `FunctionField.isIntegrallyClosedIn_fixedField`,
  `FunctionField.zetaPolynomial_dvd_of_genus_eq_zero`,
  `FunctionField.zetaPolynomial_ratFunc_dvd`.
- `FunctionField.kleiman_serre_zetaPolynomial_dvd`,
  `FunctionField.genus_le_genus_of_finiteDimensional`,
  `FunctionField.classNumber_dvd_classNumber`,
  `FunctionField.isMaximal_of_subextension`,
  `FunctionField.isMaximal_intermediateField`,
  `FunctionField.zetaPolynomial_fixedField_dvd`,
  `FunctionField.isMaximal_fixedField`.
- `FunctionField.not_isMaximal_of_not_isSquare_natCard`,
  `FunctionField.not_isMaximal_of_prime_card_of_genus_pos`,
  `FunctionField.not_isMaximal_zmod_of_genus_pos`,
  `FunctionField.not_isMaximal_curveX3SubX_zmod_three`,
  `FunctionField.not_zetaPolynomial_curveX3SubX_dvd_ratFunc_zmod_three`.

## References

* Xubin Hu, Liming Ma, *The automorphism groups of a maximal function field with the second
  largest genus and its algebraic geometry codes*, arXiv:2511.21292 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open scoped Polynomial

namespace FunctionField

universe u v w

/-! ### 1. Exact Constant Field Descent and Unconditional Base Cases -/

section BaseCases

/-- In any tower of fields `k → E → F`, if `k` is integrally closed in `F`, then `k` is integrally
closed in `E`. -/
theorem isIntegrallyClosedIn_of_isScalarTower (k : Type u) (E : Type v) (F : Type w)
    [Field k] [Field E] [Field F] [Algebra k E] [Algebra k F] [Algebra E F]
    [IsScalarTower k E F] (hexF : IsIntegrallyClosedIn k F) :
    IsIntegrallyClosedIn k E :=
  (IsScalarTower.toAlgHom k E F).isIntegrallyClosedIn (algebraMap E F).injective hexF

/-- If `k` is integrally closed in a field `F`, then `k` is integrally closed in every
intermediate field `K : IntermediateField k F`. -/
theorem isIntegrallyClosedIn_intermediateField {k : Type u} {F : Type v}
    [Field k] [Field F] [Algebra k F] (hexF : IsIntegrallyClosedIn k F)
    (K : IntermediateField k F) : IsIntegrallyClosedIn k K :=
  isIntegrallyClosedIn_of_isScalarTower k K F hexF

/-- If `k` is integrally closed in a field `F`, then `k` is integrally closed in the fixed field of
any subgroup `G : Subgroup (F ≃ₐ[k] F)`. -/
theorem isIntegrallyClosedIn_fixedField {k : Type u} {F : Type v}
    [Field k] [Field F] [Algebra k F] (hexF : IsIntegrallyClosedIn k F)
    (G : Subgroup (F ≃ₐ[k] F)) : IsIntegrallyClosedIn k (IntermediateField.fixedField G) :=
  isIntegrallyClosedIn_intermediateField hexF (IntermediateField.fixedField G)

/-- Unconditional genus-zero base case (under standard Lean axioms): whenever `E / k` has genus
zero, its $L$-polynomial divides `TauCeti.zetaPolynomial k F` for any `k`-algebra field `F`. -/
theorem zetaPolynomial_dvd_of_genus_eq_zero {k : Type u} {E : Type v} (F : Type w)
    [Field k] [Field E] [Field F] [Algebra k E] [Algebra k F]
    (hE : TauCeti.IsFunctionField k E) (hgE : TauCeti.genus k E = 0) :
    TauCeti.zetaPolynomial k E ∣ TauCeti.zetaPolynomial k F := by
  rw [zetaPolynomial_eq_one_of_genus_eq_zero hE hgE]
  exact one_dvd _

/-- Unconditional rational-function-field base case (under standard Lean axioms): the
$L$-polynomial of `RatFunc k` divides `TauCeti.zetaPolynomial k F` for every `k`-algebra field `F`.
-/
theorem zetaPolynomial_ratFunc_dvd (k : Type u) (F : Type v) [Field k] [Field F] [Algebra k F] :
    TauCeti.zetaPolynomial k (RatFunc k) ∣ TauCeti.zetaPolynomial k F :=
  zetaPolynomial_dvd_of_genus_eq_zero F (TauCeti.IsFunctionField.ratFunc k)
    (TauCeti.genus_ratFunc k)

end BaseCases

/-! ### 2. Kleiman--Serre $L$-Polynomial Divisibility and Maximality of Subextensions -/

section DivisibilityPillar

private lemma reverse_monic_of_coeff_zero_eq_one {p : ℤ[X]} (hp0 : p.coeff 0 = 1) :
    p.reverse.Monic := by
  have hp_trail : p.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr (by simp [hp0]))
  rw [Polynomial.Monic, Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff, hp_trail, hp0]

private lemma norm_eq_sqrt_of_reverse_eval_eq_zero
    {k : Type*} {G : Type*} [Field k] [Finite k] [Field G] [Algebra k G]
    (hG : TauCeti.IsFunctionField k G) (hexG : IsIntegrallyClosedIn k G)
    {LG : ℤ[X]} (hLG_def : LG = TauCeti.zetaPolynomial k G) (hLG0 : LG.coeff 0 = 1)
    {w : ℂ} (hw : (LG.reverse.map (Int.castRingHom ℂ)).eval w = 0) :
    ‖w‖ = Real.sqrt (Nat.card k) := by
  have hLG_ne : LG ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.coeff_zero] at hLG0; exact zero_ne_one hLG0
  have hlead_ne : (Int.castRingHom ℂ) LG.leadingCoeff ≠ 0 := by
    simp [Polynomial.leadingCoeff_ne_zero.mpr hLG_ne]
  have hw0 : w ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.eval_map, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_reverse] at hw
    exact hlead_ne (by simpa using hw)
  rw [← Polynomial.reverse_map_of_leadingCoeff_ne_zero (Int.castRingHom ℂ) hlead_ne,
    Polynomial.eval_reverse_of_ne_zero _ hw0, mul_eq_zero] at hw
  have haeval : Polynomial.aeval w⁻¹ (TauCeti.zetaPolynomial k G) = 0 := by
    rw [← hLG_def, Polynomial.aeval_def, ← Polynomial.eval_map]
    exact hw.resolve_left (pow_ne_zero _ hw0)
  have hnorm := TauCeti.norm_eq_inv_sqrt_of_aeval_zetaPolynomial_eq_zero hG hexG haeval
  rwa [norm_inv, inv_inj] at hnorm

/-- **Kleiman--Serre $L$-polynomial divisibility for function field extensions**: for any finite
extension `F / E` of algebraic function fields over a finite field `k` in which `k` is integrally
closed in both `E` and `F`, the $L$-polynomial `TauCeti.zetaPolynomial k E` divides
`TauCeti.zetaPolynomial k F` in `ℤ[X]`.

Proved unconditionally under standard Lean axioms via constant-extension conorm--norm class-number
divisibility (`PaperLib.FunctionField.exists_constantExtension_classNumber_factorization_le`) and
Kummer-theoretic multiset divisibility
(`PaperLib.NumberTheory.le_of_forall_prod_one_sub_pow_factorization_le`).

Published references: S. L. Kleiman (1968), "Algebraic cycles and the Weil conjectures", in
*Dix exposés sur la cohomologie des schémas*, North-Holland, Amsterdam, pp. 359--386;
G. Lachaud (1987), "Sommes d'Eisenstein et nombre de points de certaines courbes algébriques sur
les corps finis", *C. R. Acad. Sci. Paris Sér. I Math.* 305, pp. 759--762, Proposition 6;
J. W. P. Hirschfeld, G. Korchmáros, and F. Torres (2008), *Algebraic Curves over a Finite Field*,
Princeton University Press, Theorem 9.69. -/
theorem kleiman_serre_zetaPolynomial_dvd
    {k : Type u} {E : Type v} {F : Type w}
    [Field k] [Finite k] [Field E] [Field F]
    [Algebra k E] [Algebra k F] [Algebra E F] [IsScalarTower k E F]
    [FiniteDimensional E F]
    (hE : TauCeti.IsFunctionField k E) (hF : TauCeti.IsFunctionField k F)
    (hexE : IsIntegrallyClosedIn k E) (hexF : IsIntegrallyClosedIn k F) :
    TauCeti.zetaPolynomial k E ∣ TauCeti.zetaPolynomial k F := by
  classical
  set LE : ℤ[X] := TauCeti.zetaPolynomial k E
  set LF : ℤ[X] := TauCeti.zetaPolynomial k F
  set q : ℕ := Nat.card k
  have hq : 2 ≤ q := Finite.one_lt_card
  have hLE0 : LE.coeff 0 = 1 := TauCeti.coeff_zero_zetaPolynomial hE
  have hLF0 : LF.coeff 0 = 1 := TauCeti.coeff_zero_zetaPolynomial hF
  have hP_int_monic : (LE.reverse * LF.reverse).Monic :=
    (reverse_monic_of_coeff_zero_eq_one hLE0).mul (reverse_monic_of_coeff_zero_eq_one hLF0)
  set P : ℚ[X] := (LE.reverse * LF.reverse).map (Int.castRingHom ℚ)
  have hP_monic : P.Monic := hP_int_monic.map (Int.castRingHom ℚ)
  have hP_ne0 : P ≠ 0 := hP_monic.ne_zero
  set K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (P.rootSet ℂ)
  have hsplit : P.IsSplittingField ℚ K :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits (P.map (algebraMap ℚ ℂ)))
  have _ : FiniteDimensional ℚ K := Polynomial.IsSplittingField.finiteDimensional K P
  have _ : NumberField K := ⟨⟩
  obtain ⟨RE, -, hRE_ne, hRE_prod, -⟩ := TauCeti.exists_reciprocalRoots_and_trace_formula hE hexE
  obtain ⟨RF, -, hRF_ne, hRF_prod, -⟩ := TauCeti.exists_reciprocalRoots_and_trace_formula hF hexF
  have hLE_ne : LE ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.coeff_zero] at hLE0; exact zero_ne_one hLE0
  have hLF_ne : LF ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.coeff_zero] at hLF0; exact zero_ne_one hLF0
  have hroot_mem_E : ∀ α ∈ RE, α ∈ P.rootSet ℂ := fun α hα ↦ by
    have hα0 : α ≠ 0 := hRE_ne α hα
    have hev : (LE.map (Int.castRingHom ℂ)).eval α⁻¹ = 0 := by
      rw [hRE_prod, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff]
      exact Multiset.mem_map.mpr ⟨1 - Polynomial.C α * Polynomial.X,
        Multiset.mem_map_of_mem _ hα, by simp [mul_inv_cancel₀ hα0]⟩
    have hlead : (Int.castRingHom ℂ) LE.leadingCoeff ≠ 0 := by
      simp [Polynomial.leadingCoeff_ne_zero.mpr hLE_ne]
    have hev_rev : (LE.reverse.map (Int.castRingHom ℂ)).eval α = 0 := by
      rw [← Polynomial.reverse_map_of_leadingCoeff_ne_zero (Int.castRingHom ℂ) hlead,
        Polynomial.eval_reverse_of_ne_zero _ hα0, hev, mul_zero]
    rw [Polynomial.mem_rootSet, and_iff_right hP_ne0, Polynomial.aeval_def, ← Polynomial.eval_map,
      Polynomial.map_map, show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ from
        RingHom.ext fun _ ↦ by simp,
      Polynomial.map_mul, Polynomial.eval_mul, hev_rev, zero_mul]
  have hroot_mem_F : ∀ β ∈ RF, β ∈ P.rootSet ℂ := fun β hβ ↦ by
    have hβ0 : β ≠ 0 := hRF_ne β hβ
    have hev : (LF.map (Int.castRingHom ℂ)).eval β⁻¹ = 0 := by
      rw [hRF_prod, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff]
      exact Multiset.mem_map.mpr ⟨1 - Polynomial.C β * Polynomial.X,
        Multiset.mem_map_of_mem _ hβ, by simp [mul_inv_cancel₀ hβ0]⟩
    have hlead : (Int.castRingHom ℂ) LF.leadingCoeff ≠ 0 := by
      simp [Polynomial.leadingCoeff_ne_zero.mpr hLF_ne]
    have hev_rev : (LF.reverse.map (Int.castRingHom ℂ)).eval β = 0 := by
      rw [← Polynomial.reverse_map_of_leadingCoeff_ne_zero (Int.castRingHom ℂ) hlead,
        Polynomial.eval_reverse_of_ne_zero _ hβ0, hev, mul_zero]
    rw [Polynomial.mem_rootSet, and_iff_right hP_ne0, Polynomial.aeval_def, ← Polynomial.eval_map,
      Polynomial.map_map, show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ from
        RingHom.ext fun _ ↦ by simp,
      Polynomial.map_mul, Polynomial.eval_mul, hev_rev, mul_zero]
  have hisInt_of_rootSet : ∀ {z : ℂ} (hz : z ∈ P.rootSet ℂ),
      IsIntegral ℤ (⟨z, IntermediateField.subset_adjoin ℚ _ hz⟩ : ↥K) := fun {z} hz ↦ by
    refine ⟨LE.reverse * LF.reverse, hP_int_monic, ?_⟩
    apply (K.val : ↥K →+* ℂ).injective
    rw [map_zero, Polynomial.hom_eval₂,
      show (K.val : ↥K →+* ℂ).comp (algebraMap ℤ ↥K) = (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)
        from RingHom.ext fun _ ↦ by simp]
    have hz_eval : Polynomial.aeval z P = 0 := (Polynomial.mem_rootSet.mp hz).2
    rw [Polynomial.aeval_def, Polynomial.eval₂_map] at hz_eval
    exact hz_eval
  let liftO : ∀ z ∈ P.rootSet ℂ, NumberField.RingOfIntegers ↥K := fun z hz ↦
    ⟨⟨z, IntermediateField.subset_adjoin ℚ _ hz⟩, hisInt_of_rootSet hz⟩
  let AK : Multiset (NumberField.RingOfIntegers ↥K) := RE.pmap liftO hroot_mem_E
  let BK : Multiset (NumberField.RingOfIntegers ↥K) := RF.pmap liftO hroot_mem_F
  have hpmap_id : ∀ (M : Multiset ℂ) (hM : ∀ z ∈ M, z ∈ P.rootSet ℂ),
      (M.pmap liftO hM).map (fun α : NumberField.RingOfIntegers ↥K ↦ ((α : ↥K) : ℂ)) = M := by
    intro M hM
    induction M using Multiset.induction with
    | empty => simp
    | @cons a s ih =>
      rw [Multiset.pmap_cons, Multiset.map_cons, ih]
      rfl
  have hAK_map : AK.map (fun α : NumberField.RingOfIntegers ↥K ↦ ((α : ↥K) : ℂ)) = RE :=
    hpmap_id RE hroot_mem_E
  have hBK_map : BK.map (fun β : NumberField.RingOfIntegers ↥K ↦ ((β : ↥K) : ℂ)) = RF :=
    hpmap_id RF hroot_mem_F
  have hnorm_of_mem : ∀ {M : Multiset ℂ} (hM : ∀ z ∈ M, z ∈ P.rootSet ℂ),
      ∀ α ∈ M.pmap liftO hM, ∀ σ : ↥K →+* ℂ, ‖σ (α : ↥K)‖ = Real.sqrt q := by
    intro M hM α hα σ
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_pmap.mp hα
    have hz_root := (Polynomial.mem_rootSet.mp (hM z hz)).2
    have hP_K : Polynomial.eval₂ (algebraMap ℤ ↥K) (liftO z (hM z hz) : ↥K)
        (LE.reverse * LF.reverse) = 0 := by
      apply (K.val : ↥K →+* ℂ).injective
      rw [map_zero, Polynomial.hom_eval₂,
        show (K.val : ↥K →+* ℂ).comp (algebraMap ℤ ↥K) = (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)
          from RingHom.ext fun _ ↦ by simp]
      rw [Polynomial.aeval_def, Polynomial.eval₂_map] at hz_root
      exact hz_root
    have hσ_eval := congrArg σ hP_K
    rw [map_zero, Polynomial.hom_eval₂, show σ.comp (algebraMap ℤ ↥K) = Int.castRingHom ℂ from
      RingHom.ext fun n ↦ by simp, ← Polynomial.eval_map, Polynomial.map_mul,
      Polynomial.eval_mul, mul_eq_zero] at hσ_eval
    rcases hσ_eval with hσE | hσF
    · exact norm_eq_sqrt_of_reverse_eval_eq_zero hE hexE rfl hLE0 hσE
    · exact norm_eq_sqrt_of_reverse_eval_eq_zero hF hexF rfl hLF0 hσF
  have h_dvd : ∀ n : ℕ, 1 ≤ n → ∃ hEn hFn : ℕ, 0 < hEn ∧ 0 < hFn ∧
      (AK.map fun α ↦ 1 - α ^ n).prod = (hEn : NumberField.RingOfIntegers ↥K) ∧
      (BK.map fun β ↦ 1 - β ^ n).prod = (hFn : NumberField.RingOfIntegers ↥K) ∧
      ∀ ℓ : ℕ, ℓ.Prime → Module.finrank E F < ℓ →
        hEn.factorization ℓ ≤ hFn.factorization ℓ := by
    intro n hn
    obtain ⟨k', E', F', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, hfin_k', hcompE, hcompF, _, hfac⟩ :=
      PaperLib.FunctionField.exists_constantExtension_classNumber_factorization_le k E F
        (by omega : 0 < n)
    have : Finite k' := Module.finite_of_finite k
    let hE' : TauCeti.IsFunctionField k' E' := hE.of_constantCompositum_eq_top hcompE
    let hF' : TauCeti.IsFunctionField k' F' := hF.of_constantCompositum_eq_top hcompF
    have hposE : 0 < TauCeti.Divisor.classNumber hE' := TauCeti.Divisor.classNumber_pos hE'
    have hposF : 0 < TauCeti.Divisor.classNumber hF' := TauCeti.Divisor.classNumber_pos hF'
    have hclassE := classNumber_constantCompositum_eq_prod hE hexE hcompE hRE_prod
    have hclassF := classNumber_constantCompositum_eq_prod hF hexF hcompF hRF_prod
    rw [hfin_k'] at hclassE hclassF
    let fC : NumberField.RingOfIntegers ↥K →+* ℂ :=
      (K.val : ↥K →+* ℂ).comp (algebraMap (NumberField.RingOfIntegers ↥K) ↥K)
    have hfC_inj : Function.Injective fC :=
      (K.val : ↥K →+* ℂ).injective.comp NumberField.RingOfIntegers.coe_injective
    have hprod_eq : ∀ (M : Multiset (NumberField.RingOfIntegers ↥K)) {N : ℕ},
        ((M.map fun α : NumberField.RingOfIntegers ↥K ↦ ((α : ↥K) : ℂ)).map
          fun z ↦ 1 - z ^ n).prod = (N : ℂ) →
        (M.map fun α ↦ 1 - α ^ n).prod = (N : NumberField.RingOfIntegers ↥K) := by
      intro M N hMC
      apply hfC_inj
      rw [map_multiset_prod, Multiset.map_map]
      calc (M.map (fC ∘ fun α ↦ 1 - α ^ n)).prod
          = ((M.map fun α : NumberField.RingOfIntegers ↥K ↦ ((α : ↥K) : ℂ)).map
              fun z ↦ 1 - z ^ n).prod := by
            rw [Multiset.map_map]; congr 1
        _ = (N : ℂ) := hMC
        _ = fC (N : NumberField.RingOfIntegers ↥K) := by simp [fC]
    refine ⟨TauCeti.Divisor.classNumber hE', TauCeti.Divisor.classNumber hF', hposE, hposF, ?_, ?_,
      fun ℓ hℓ hD ↦ hfac hE' hF' hℓ hD⟩
    · exact hprod_eq AK (by rw [hAK_map]; exact hclassE.symm)
    · exact hprod_eq BK (by rw [hBK_map]; exact hclassF.symm)
  have hAK_le : AK ≤ BK :=
    PaperLib.NumberTheory.le_of_forall_prod_one_sub_pow_factorization_le hq
      (hnorm_of_mem hroot_mem_E) (hnorm_of_mem hroot_mem_F) h_dvd
  have hRE_le : RE ≤ RF := by
    rw [← hAK_map, ← hBK_map]
    exact Multiset.map_le_map hAK_le
  have hdvdC : LE.map (Int.castRingHom ℂ) ∣ LF.map (Int.castRingHom ℂ) := by
    rw [hRE_prod, hRF_prod]
    exact Multiset.prod_dvd_prod_of_le (Multiset.map_le_map hRE_le)
  have hdvdQ : LE.map (Int.castRingHom ℚ) ∣ LF.map (Int.castRingHom ℚ) := by
    refine (Polynomial.map_dvd_map' (Rat.castHom ℂ)).mp ?_
    have hhom : (Rat.castHom ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ :=
      RingHom.ext fun _ ↦ by simp
    rw [Polynomial.map_map, Polynomial.map_map, hhom]
    exact hdvdC
  have hLE_prim : LE.IsPrimitive := fun r ⟨g, hg⟩ ↦ IsUnit.of_mul_eq_one (g.coeff 0) <| by
    have hc := congrArg (fun p : ℤ[X] ↦ p.coeff 0) hg
    simpa [hLE0] using hc.symm
  exact (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast LE LF hLE_prim).mpr hdvdQ

/-- In any finite extension `F / E` of algebraic function fields over a finite exact constant field
`k` (without assuming separability), `TauCeti.genus k E ≤ TauCeti.genus k F`. -/
theorem genus_le_genus_of_finiteDimensional
    {k : Type u} {E : Type v} {F : Type w}
    [Field k] [Finite k] [Field E] [Field F]
    [Algebra k E] [Algebra k F] [Algebra E F] [IsScalarTower k E F]
    [FiniteDimensional E F]
    (hE : TauCeti.IsFunctionField k E) (hF : TauCeti.IsFunctionField k F)
    (hexE : IsIntegrallyClosedIn k E) (hexF : IsIntegrallyClosedIn k F) :
    TauCeti.genus k E ≤ TauCeti.genus k F := by
  have hdeg := Polynomial.natDegree_le_of_dvd
    (kleiman_serre_zetaPolynomial_dvd hE hF hexE hexF) (TauCeti.zetaPolynomial_ne_zero hF)
  rw [TauCeti.natDegree_zetaPolynomial hE (TauCeti.exists_divisor_degree_eq_one hE hexE),
    TauCeti.natDegree_zetaPolynomial hF (TauCeti.exists_divisor_degree_eq_one hF hexF)] at hdeg
  omega

/-- **Class-number divisibility in function field extensions**: for any finite extension `F / E` of
algebraic function fields with finite exact constant field `k`, `TauCeti.Divisor.classNumber hE`
divides `TauCeti.Divisor.classNumber hF`. -/
theorem classNumber_dvd_classNumber
    {k : Type u} {E : Type v} {F : Type w}
    [Field k] [Finite k] [Field E] [Field F]
    [Algebra k E] [Algebra k F] [Algebra E F] [IsScalarTower k E F]
    [FiniteDimensional E F]
    (hE : TauCeti.IsFunctionField k E) (hF : TauCeti.IsFunctionField k F)
    (hexE : IsIntegrallyClosedIn k E) (hexF : IsIntegrallyClosedIn k F) :
    TauCeti.Divisor.classNumber hE ∣ TauCeti.Divisor.classNumber hF := by
  have hdvd : (TauCeti.zetaPolynomial k E).eval 1 ∣ (TauCeti.zetaPolynomial k F).eval 1 :=
    Polynomial.eval_dvd (kleiman_serre_zetaPolynomial_dvd hE hF hexE hexF)
  rw [TauCeti.eval_one_zetaPolynomial hE (TauCeti.exists_divisor_degree_eq_one hE hexE),
    TauCeti.eval_one_zetaPolynomial hF (TauCeti.exists_divisor_degree_eq_one hF hexF)] at hdvd
  exact Int.ofNat_dvd.mp hdvd

/-- For any finite subgroup `G` of `k`-automorphisms of a function field `F / k` with finite exact
constant field `k`, the $L$-polynomial of `IntermediateField.fixedField G` divides
`TauCeti.zetaPolynomial k F`. -/
theorem zetaPolynomial_fixedField_dvd {k : Type u} {F : Type v}
    [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (hexF : IsIntegrallyClosedIn k F)
    (G : Subgroup (F ≃ₐ[k] F)) [Finite G] :
    TauCeti.zetaPolynomial k (IntermediateField.fixedField G) ∣ TauCeti.zetaPolynomial k F :=
  kleiman_serre_zetaPolynomial_dvd (hF.fixedField G) hF (isIntegrallyClosedIn_fixedField hexF G)
    hexF

/-- **Serre--Lachaud subfield theorem**: any subextension `E / k` of a maximal function field
`F / k` over a finite exact constant field `k` is itself maximal. -/
theorem isMaximal_of_subextension
    {k : Type u} {E : Type v} {F : Type w}
    [Field k] [Finite k] [Field E] [Field F]
    [Algebra k E] [Algebra k F] [Algebra E F] [IsScalarTower k E F]
    [FiniteDimensional E F]
    (hE : TauCeti.IsFunctionField k E) (hF : TauCeti.IsFunctionField k F)
    (hexE : IsIntegrallyClosedIn k E) (hexF : IsIntegrallyClosedIn k F)
    (hmax : IsMaximal hF) : IsMaximal hE := by
  rcases eq_or_ne (TauCeti.genus k F) 0 with hgF | hgF
  · have hgE_le := genus_le_genus_of_finiteDimensional hE hF hexE hexF
    exact isMaximal_of_genus_eq_zero hE hexE (by omega)
  · obtain ⟨q, hq_mul⟩ := (genus_eq_zero_or_isSquare_natCard_of_isMaximal hmax).resolve_left hgF
    have hq : Nat.card k = q ^ 2 := by rw [hq_mul, sq]
    have hzetaF := (isMaximal_iff_zetaPolynomial_eq hF hexF hq).mp hmax
    have hdvd : TauCeti.zetaPolynomial k E ∣
        (1 + Polynomial.C (q : ℤ) * Polynomial.X) ^ (2 * TauCeti.genus k F) :=
      hzetaF ▸ kleiman_serre_zetaPolynomial_dvd hE hF hexE hexF
    have hdvdC := Polynomial.map_dvd (Int.castRingHom ℂ) hdvd
    obtain ⟨R, hRcard, hRne, hRprod, -⟩ :=
      TauCeti.exists_reciprocalRoots_and_trace_formula hE hexE
    have hall_eq : ∀ β ∈ R, β = -(q : ℂ) := fun β hβ ↦ by
      have hβ0 : β ≠ 0 := hRne β hβ
      have hevalE : ((TauCeti.zetaPolynomial k E).map (Int.castRingHom ℂ)).eval β⁻¹ = 0 := by
        rw [hRprod, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff]
        exact Multiset.mem_map.mpr ⟨1 - Polynomial.C β * Polynomial.X,
          Multiset.mem_map_of_mem _ hβ, by simp [mul_inv_cancel₀ hβ0]⟩
      have hevalF :
          (((1 + Polynomial.C (q : ℤ) * Polynomial.X) ^ (2 * TauCeti.genus k F)).map
            (Int.castRingHom ℂ)).eval β⁻¹ = 0 :=
        zero_dvd_iff.mp (hevalE ▸ Polynomial.eval_dvd hdvdC)
      rw [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_X, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        eq_intCast, Int.cast_natCast] at hevalF
      have hlin : 1 + (q : ℂ) * β⁻¹ = 0 := eq_zero_of_pow_eq_zero hevalF
      have hmul := congrArg (β * ·) hlin
      rw [mul_add, mul_one, mul_zero, ← mul_assoc, mul_comm β (q : ℂ), mul_assoc,
        mul_inv_cancel₀ hβ0, mul_one] at hmul
      linear_combination hmul
    have hRrep : R = Multiset.replicate (2 * TauCeti.genus k E) (-(q : ℂ)) :=
      Multiset.eq_replicate.mpr ⟨hRcard, hall_eq⟩
    refine (isMaximal_iff_zetaPolynomial_eq hE hexE hq).mpr ?_
    apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
    rw [hRprod, hRrep, Multiset.map_replicate, Multiset.prod_replicate]
    simp [sub_neg_eq_add]

/-- Any intermediate function field `K : IntermediateField k F` of finite codimension in a maximal
function field `F / k` over a finite exact constant field `k` is maximal. -/
theorem isMaximal_intermediateField {k : Type u} {F : Type v}
    [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (hexF : IsIntegrallyClosedIn k F)
    (K : IntermediateField k F) [FiniteDimensional K F] (hK : TauCeti.IsFunctionField k K)
    (hmax : IsMaximal hF) : IsMaximal hK :=
  isMaximal_of_subextension hK hF (isIntegrallyClosedIn_intermediateField hexF K) hexF hmax

/-- **Maximality of finite automorphism quotients**: for any finite subgroup
`G : Subgroup (F ≃ₐ[k] F)` acting on a maximal function field `F / k` with finite exact constant
field `k`, the fixed function field `IntermediateField.fixedField G` is maximal. -/
theorem isMaximal_fixedField {k : Type u} {F : Type v}
    [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (hexF : IsIntegrallyClosedIn k F)
    (G : Subgroup (F ≃ₐ[k] F)) [Finite G] (hmax : IsMaximal hF) :
    IsMaximal (hF.fixedField G) :=
  isMaximal_intermediateField hF hexF (IntermediateField.fixedField G) (hF.fixedField G) hmax

end DivisibilityPillar

/-! ### 3. Hypothesis-Sharpness Counterexamples under Standard Lean Axioms -/

section Sharpness

/-- Over a finite field `k` whose cardinality is not a square, no positive-genus function field is
maximal. -/
theorem not_isMaximal_of_not_isSquare_natCard {k : Type u} {F : Type v}
    [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (hnsq : ¬ IsSquare (Nat.card k))
    (hg : 0 < TauCeti.genus k F) : ¬ IsMaximal hF := fun hmax ↦
  (genus_eq_zero_or_isSquare_natCard_of_isMaximal hmax).elim (by omega) hnsq

/-- Over a finite field of prime cardinality, no positive-genus function field is maximal. -/
theorem not_isMaximal_of_prime_card_of_genus_pos {k : Type u} {F : Type v}
    [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (hp : (Nat.card k).Prime)
    (hg : 0 < TauCeti.genus k F) : ¬ IsMaximal hF := by
  refine not_isMaximal_of_not_isSquare_natCard hF (fun ⟨q, hq⟩ ↦ ?_) hg
  rcases (Nat.dvd_prime hp).mp ⟨q, hq⟩ with rfl | rfl
  · exact hp.ne_one hq
  · have hlt : 1 < Nat.card k := hp.one_lt
    nlinarith

/-- Over `ZMod p` for prime `p`, every function field of positive genus fails maximality. -/
theorem not_isMaximal_zmod_of_genus_pos {p : ℕ} [Fact p.Prime] {F : Type v}
    [Field F] [Algebra (ZMod p) F] (hF : TauCeti.IsFunctionField (ZMod p) F)
    (hg : 0 < TauCeti.genus (ZMod p) F) : ¬ IsMaximal hF :=
  not_isMaximal_of_prime_card_of_genus_pos hF (by rw [Nat.card_zmod]; exact Fact.out) hg

/-- Sharpness of the square-field condition: the supersingular elliptic curve `y ^ 2 = x ^ 3 - x`
is maximal over `GaloisField 3 2` (`isMaximal_curveX3SubX_galoisField`), whereas over `ZMod 3` it
has genus `1` and is not maximal. -/
theorem not_isMaximal_curveX3SubX_zmod_three :
    ¬ IsMaximal (TauCeti.CurveX3SubX.curve (ZMod 3)).toAffine.isFunctionField := by
  have : NeZero (2 : ZMod 3) := ⟨by decide⟩
  have hEll : (TauCeti.CurveX3SubX.curve (ZMod 3)).toAffine.IsElliptic :=
    inferInstanceAs (TauCeti.CurveX3SubX.curve (ZMod 3)).IsElliptic
  have hg : TauCeti.genus (ZMod 3) (TauCeti.CurveX3SubX.curve (ZMod 3)).toAffine.FunctionField =
      1 := (TauCeti.CurveX3SubX.curve (ZMod 3)).toAffine.genus_functionField
  exact not_isMaximal_zmod_of_genus_pos _ (by omega)

/-- Sharpness of the subextension hypothesis in `kleiman_serre_zetaPolynomial_dvd`: over `ZMod 3`,
both `(TauCeti.CurveX3SubX.curve (ZMod 3)).toAffine.FunctionField` (`g = 1`) and
`RatFunc (ZMod 3)` (`g = 0`) are algebraic function fields with exact constant field `ZMod 3`, yet
the $L$-polynomial of the former has degree `2` and does not divide the $L$-polynomial `1` of
`RatFunc (ZMod 3)`. -/
theorem not_zetaPolynomial_curveX3SubX_dvd_ratFunc_zmod_three :
    IsIntegrallyClosedIn (ZMod 3)
        (TauCeti.CurveX3SubX.curve (ZMod 3)).toAffine.FunctionField ∧
      IsIntegrallyClosedIn (ZMod 3) (RatFunc (ZMod 3)) ∧
      ¬ (TauCeti.zetaPolynomial (ZMod 3)
          (TauCeti.CurveX3SubX.curve (ZMod 3)).toAffine.FunctionField ∣
        TauCeti.zetaPolynomial (ZMod 3) (RatFunc (ZMod 3))) := by
  have hexE : IsIntegrallyClosedIn (ZMod 3)
      (TauCeti.CurveX3SubX.curve (ZMod 3)).toAffine.FunctionField :=
    (TauCeti.Place.infinity
      (TauCeti.CurveX3SubX.curve (ZMod 3)).toAffine).isIntegrallyClosedIn_of_degree_eq_one
      TauCeti.Place.degree_infinity
  refine ⟨hexE, TauCeti.isIntegrallyClosedIn_ratFunc, fun hdvd ↦ ?_⟩
  rw [TauCeti.zetaPolynomial_ratFunc] at hdvd
  have hdeg := Polynomial.natDegree_le_of_dvd hdvd one_ne_zero
  rw [TauCeti.natDegree_zetaPolynomial_curveX3SubX_zmod_three.1, Polynomial.natDegree_one] at hdeg
  omega

end Sharpness

end FunctionField

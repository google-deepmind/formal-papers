/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.FunctionFieldWeil
import PaperLib.NumberTheory.FunctionField.QuadraticField
import TauCeti.FieldTheory.FunctionField.Place.Extension.Independence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Kummer

/-!
# The Weil Bound for Quadratic Character Sums over Finite Fields

Over a finite field $F$ of odd characteristic with quadratic character $\chi_F$, this module
establishes the Hasse--Weil character-sum bounds for polynomial evaluations
$\sum_{a \in F} \chi_F(f(a))$ unconditionally under standard Lean axioms.

1. **Squarefree Hasse--Weil bounds**: associating to a squarefree nonconstant polynomial
   $D \in F[X]$ the quadratic function field $K = F(X)[Y]/(Y^2 - D(X))$, counting degree-$1$
   places of $K / F$ above every finite rational place $X - a$ and above the infinite place
   $P_\infty$, and invoking the Hasse--Weil Riemann Hypothesis for function fields yields
   $\left|\sum_{a \in F} \chi_F(D(a)) + \chi_F(\mathrm{lc}(D))\right| \le (\deg D - 2)\sqrt{|F|}$
   for even $\deg D > 0$,
   $\left|\sum_{a \in F} \chi_F(D(a))\right| \le (\deg D - 1)\sqrt{|F|}$ for odd $\deg D$, and
   $\left|\sum_{a \in F} \chi_F(D(a))\right| \le (\deg D - 1)\sqrt{|F|}$ for all squarefree $D$
   with $\deg D \ge 1$.
2. **General polynomial Weil bound**: factoring any nonzero $f \in F[X]$ as $f = D h^2$ with $D$
   squarefree shows that whenever $f$ is not of the scalar-square form $c g^2$ ($c \in F$,
   $g \in F[X]$) and $\deg f \ge 1$, one has
   $\left|\sum_{a \in F} \chi_F(f(a))\right| \le (\deg f - 1)\sqrt{|F|}$. Equivalent formulations
   under $\neg\,\mathrm{IsSquare}(\mathrm{lc}(f)^{-1} f)$ and for monic non-square polynomials are
   deduced as corollaries.
3. **Linear vanishing and scalar-square sharpness**: degree-$1$ polynomials have vanishing
   complete quadratic character sum, whereas $f(X) = c X^2$ satisfies
   $\sum_{a \in F} \chi_F(c a^2) = (|F| - 1)\chi_F(c)$; for non-square $c \in F$ in odd
   characteristic, $c X^2$ is not a square in $F[X]$ yet strictly exceeds the Weil bound
   $(\deg f - 1)\sqrt{|F|} = \sqrt{|F|}$, demonstrating that the exclusion of scalar multiples of
   squares is sharp.

## Main results

* `FiniteField.abs_sum_quadraticChar_eval_add_leadingCoeff_le_of_even_squarefree`:
  refined even-degree Hasse--Weil bound including $\chi_F(\mathrm{lc}(D))$ with factor
  $\deg D - 2$.
* `FiniteField.abs_sum_quadraticChar_eval_le_of_odd_squarefree`: odd-degree squarefree
  Hasse--Weil bound with factor $\deg D - 1$.
* `FiniteField.abs_sum_quadraticChar_eval_le_of_squarefree`: uniform squarefree
  Hasse--Weil bound with factor $\deg D - 1$ for all $\deg D \ge 1$.
* `FiniteField.exists_squarefree_mul_sq`,
  `FiniteField.exists_eq_C_mul_sq_iff_isSquare_leadingCoeff_inv_mul`: squarefree-square
  decomposition of nonzero polynomials and leading-coefficient criterion for $c g^2$.
* `FiniteField.abs_sum_quadraticChar_eval_le_of_not_exists_eq_C_mul_sq`,
  `FiniteField.abs_sum_quadraticChar_eval_le_of_not_isSquare_leadingCoeff_inv_mul`,
  `FiniteField.abs_sum_quadraticChar_eval_le_of_monic_not_isSquare`: the general Weil
  bound for quadratic character sums of polynomials not of the form $c g^2$.
* `FiniteField.sum_quadraticChar_eval_of_natDegree_eq_one`,
  `FiniteField.sum_quadraticChar_C_mul_X_sq`,
  `FiniteField.lt_abs_sum_quadraticChar_C_mul_X_sq_of_not_isSquare`: exact degree-$1$
  vanishing, evaluation on $c X^2$, and strict violation of the naive non-square bound when $c$ is
  a non-square in $F$.

## References

* A. Weil, *On Some Exponential Sums*, *Proc. Natl. Acad. Sci. U.S.A.* **34** (1948), no. 5,
  204--207, doi:10.1073/pnas.34.5.204.
* W. M. Schmidt, *Equations over Finite Fields: An Elementary Approach*, Lecture Notes in
  Mathematics 536, Springer, 1976, doi:10.1007/bfb0080437.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and Its
  Applications 20, Cambridge University Press, 1996, doi:10.1017/cbo9780511525926.
* K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed., Graduate
  Texts in Mathematics 84, Springer, 1990, doi:10.1007/978-1-4757-2103-4.
* Daksh Pandey, *Cryptanalysis of the Legendre Pseudorandom Function over Extension Fields*,
  arXiv:2604.04833 (2026) (source licensed under CC BY 4.0).

## Tags

quadratic character, Weil bound, finite field, Legendre symbol, character sum
-/

open Polynomial
open scoped BigOperators IntermediateField

universe u

namespace FiniteField

/-! ### 1. Odd-characteristic cardinality and quadratic-character helpers -/

section OddCharHelpers

private lemma three_le_card_of_ringChar_ne_two {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) : 3 ≤ Fintype.card F := by
  classical
  have h01 : (0 : F) ≠ 1 := zero_ne_one
  have h0n1 : (0 : F) ≠ -1 := (neg_ne_zero.mpr one_ne_zero).symm
  have h1n1 : (1 : F) ≠ -1 := (Ring.neg_one_ne_one_of_char_ne_two hF).symm
  have hle : ({0, 1, -1} : Finset F).card ≤ Fintype.card F := Finset.card_le_univ _
  have hcard : ({0, 1, -1} : Finset F).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h1n1]
    · simp [h01, h0n1]
  omega

private lemma one_le_sqrt_card_of_ringChar_ne_two {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) : 1 ≤ Real.sqrt (Fintype.card F) := by
  have h3 := three_le_card_of_ringChar_ne_two hF
  exact Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ Fintype.card F))

private lemma abs_cast_quadraticChar_le_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a : F) : |(quadraticChar F a : ℝ)| ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · rcases quadraticChar_dichotomy ha with h | h <;> simp [h]

end OddCharHelpers

/-! ### 2. Rational-place counting in quadratic function fields -/

section QuadraticFunctionFieldPlaces

open TauCeti

variable {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Field K] [Algebra F K] [Algebra (RatFunc F) K] [IsScalarTower F (RatFunc F) K]

private theorem aeval_ratFunc_X_eq_algebraMap {L : Type*} [Field L] (p : L[X]) :
    Polynomial.aeval (RatFunc.X : RatFunc L) p = algebraMap L[X] (RatFunc L) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, aeval_C, aeval_X,
      RatFunc.algebraMap_X, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]

omit [Fintype F] [DecidableEq F] [Algebra F K] [IsScalarTower F (RatFunc F) K] in
private theorem adic_X_sub_C_setup {D : F[X]} (hD : Squarefree D) (hdeg : 0 < D.natDegree)
    {y : K} (hgen : (RatFunc F)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc F) K (algebraMap F[X] (RatFunc F) D)) (a : F) :
    let P_a := Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)
    let x_int : P_a.integers :=
      ⟨RatFunc.X, Place.X_mem_integers_adicOfIrreducible (Polynomial.irreducible_X_sub_C a)⟩
    let d_int : P_a.integers := Polynomial.aeval x_int D
    IsLocalRing.residue P_a.integers d_int = algebraMap F P_a.ResidueField (D.eval a) ∧
      (X ^ 2 - C d_int : P_a.integers[X]).map (algebraMap P_a.integers (RatFunc F)) =
        minpoly (RatFunc F) y := by
  intro P_a x_int d_int
  have hd_coe : (d_int : RatFunc F) = algebraMap F[X] (RatFunc F) D := by
    rw [Place.coe_aeval_integers, aeval_ratFunc_X_eq_algebraMap]
  have hres : IsLocalRing.residue P_a.integers d_int =
      algebraMap F P_a.ResidueField (D.eval a) := by
    rw [Place.residue_aeval, Place.residue_X_adicOfIrreducible_X_sub_C,
      Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
  have hrank := finrank_ratFunc_eq_two_of_sq_eq hD hdeg hgen hy
  have _ : FiniteDimensional (RatFunc F) K := Module.finite_of_finrank_pos (by omega)
  have hmin_deg : (minpoly (RatFunc F) y).natDegree = 2 := by
    rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite (RatFunc F) y), hgen,
      IntermediateField.finrank_top', hrank]
  have hmin_y : minpoly (RatFunc F) y = X ^ 2 - C (algebraMap F[X] (RatFunc F) D) :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (IsIntegral.of_finite _ y))
      (Polynomial.monic_X_pow_sub_C _ two_ne_zero)
      (minpoly.dvd (RatFunc F) y (by simp [hy]))
      (by rw [Polynomial.natDegree_X_pow_sub_C, hmin_deg])).symm
  refine ⟨hres, ?_⟩
  rw [hmin_y]
  simp [ValuationSubring.algebraMap_apply, hd_coe]

omit [Fintype F] [DecidableEq F] in
private theorem natCard_degree_one_above_adic_of_eval_eq_zero
    [Algebra.IsIntegral (RatFunc F) K]
    (h2 : (2 : F) ≠ 0) {D : F[X]} (hD : Squarefree D) (hdeg : 0 < D.natDegree)
    {y : K} (hgen : (RatFunc F)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc F) K (algebraMap F[X] (RatFunc F) D))
    {a : F} (ha0 : D.eval a = 0) :
    (Nat.card {P : Place F K //
        P.restrict F (RatFunc F) = Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a) ∧
          P.degree = 1} : ℤ) = 1 := by
  classical
  set P_a := Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)
  have hPa_deg : P_a.degree = 1 := Place.degree_adicOfIrreducible_X_sub_C a
  obtain ⟨_, _⟩ := finiteDimensional_and_isSeparable_of_sq_eq h2 hD hdeg hgen hy
  have hK : IsFunctionField F K := isFunctionField_of_sq_eq h2 hD hdeg hgen hy
  obtain ⟨P₀, hP₀_res⟩ := Place.restrict_surjective hK P_a
  change P₀.restrict F (RatFunc F) = P_a at hP₀_res
  have hdvd : X - C a ∣ D := Polynomial.dvd_iff_isRoot.mpr ha0
  have hord_D : P_a.ord (algebraMap F[X] (RatFunc F) D) = 1 := by
    rw [Place.ord_adicOfIrreducible_algebraMap_of_squarefree
      (Polynomial.irreducible_X_sub_C a) hD]
    simp [hdvd]
  have habove : ∀ P : Place F K, P.restrict F (RatFunc F) = P_a →
      Place.ramificationIdx (RatFunc F) P = 2 ∧
        Place.relativeDegree F (RatFunc F) P = 1 := by
    intro P hP
    have h2ord : 2 * P.ord y = (Place.ramificationIdx (RatFunc F) P : ℤ) := by
      have hpow : P.ord (y ^ 2) = 2 * P.ord y := by simp [P.ord_pow y 2]
      calc 2 * P.ord y = P.ord (y ^ 2) := hpow.symm
        _ = P.ord (algebraMap (RatFunc F) K (algebraMap F[X] (RatFunc F) D)) := by rw [hy]
        _ = Place.ramificationIdx (RatFunc F) P *
              (P.restrict F (RatFunc F)).ord (algebraMap F[X] (RatFunc F) D) :=
            Place.ord_algebraMap_restrict F (RatFunc F) P _
        _ = Place.ramificationIdx (RatFunc F) P := by rw [hP, hord_D, mul_one]
    have he_pos := Place.ramificationIdx_pos (RatFunc F) P
    have he_ge : 2 ≤ Place.ramificationIdx (RatFunc F) P := by omega
    have hf_pos := Place.one_le_relativeDegree F (RatFunc F) P
    have hef_le : Place.ramificationIdx (RatFunc F) P *
        Place.relativeDegree F (RatFunc F) P ≤ 2 := by
      rw [← finrank_ratFunc_eq_two_of_sq_eq hD hdeg hgen hy]
      exact Place.ramificationIdx_mul_relativeDegree_le_finrank F (RatFunc F) P
    constructor <;> nlinarith
  have hP₀_deg : P₀.degree = 1 := by
    rw [Place.degree_eq_degree_restrict_mul_relativeDegree F (RatFunc F), hP₀_res, hPa_deg,
      (habove P₀ hP₀_res).2, mul_one]
  have hrank := finrank_ratFunc_eq_two_of_sq_eq hD hdeg hgen hy
  have huniq : ∀ P : Place F K, P.restrict F (RatFunc F) = P_a → P = P₀ := by
    intro P hP
    by_contra hne
    have hsum := Place.sum_ramificationIdx_mul_relativeDegree_le_finrank F (RatFunc F)
      P_a {P, P₀} (by
        intro Q hQ
        rcases Finset.mem_insert.mp hQ with rfl | hQ'
        · exact hP
        · exact (Finset.mem_singleton.mp hQ') ▸ hP₀_res)
    rw [Finset.sum_pair hne, (habove P hP).1, (habove P hP).2, (habove P₀ hP₀_res).1,
      (habove P₀ hP₀_res).2, hrank] at hsum
    omega
  let _ : Unique {P : Place F K // P.restrict F (RatFunc F) = P_a ∧ P.degree = 1} :=
    { default := ⟨P₀, hP₀_res, hP₀_deg⟩
      uniq := fun ⟨P, hP_res, _⟩ ↦ Subtype.ext (huniq P hP_res) }
  rw [Nat.card_unique, Nat.cast_one]

omit [Fintype F] [DecidableEq F] in
private theorem natCard_degree_one_above_adic_of_isSquare
    [Algebra.IsIntegral (RatFunc F) K]
    (h2 : (2 : F) ≠ 0) {D : F[X]} (hD : Squarefree D) (hdeg : 0 < D.natDegree)
    {y : K} (hgen : (RatFunc F)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc F) K (algebraMap F[X] (RatFunc F) D))
    {a : F} (ha0 : D.eval a ≠ 0) (hsq : IsSquare (D.eval a)) :
    (Nat.card {P : Place F K //
        P.restrict F (RatFunc F) = Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a) ∧
          P.degree = 1} : ℤ) = 2 := by
  classical
  set P_a := Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)
  have hPa_deg : P_a.degree = 1 := Place.degree_adicOfIrreducible_X_sub_C a
  obtain ⟨_, _⟩ := finiteDimensional_and_isSeparable_of_sq_eq h2 hD hdeg hgen hy
  obtain ⟨hres_d, hφ_min⟩ := adic_X_sub_C_setup hD hdeg hgen hy a
  set x_int : P_a.integers :=
    ⟨RatFunc.X, Place.X_mem_integers_adicOfIrreducible (Polynomial.irreducible_X_sub_C a)⟩
  set d_int : P_a.integers := Polynomial.aeval x_int D
  have hres_d' : IsLocalRing.residue P_a.integers d_int =
      algebraMap F P_a.ResidueField (D.eval a) := hres_d
  obtain ⟨r, hr⟩ := hsq
  have hr0 : r ≠ 0 := fun h ↦ ha0 (by simp [hr, h])
  have hr_ne : r ≠ -r := fun h ↦
    (mul_eq_zero.mp (show (2 : F) * r = 0 by linear_combination h)).elim h2 hr0
  set r' : P_a.ResidueField := algebraMap F P_a.ResidueField r
  have hr'_ne : r' ≠ -r' := fun h ↦
    hr_ne ((algebraMap F P_a.ResidueField).injective (by rw [map_neg]; exact h))
  let γ : Bool → P_a.ResidueField[X] := fun b ↦ if b then X - C r' else X - C (-r')
  have hinj : Function.Injective γ := fun b₁ b₂ h ↦ by
    cases b₁ <;> cases b₂
    · rfl
    · exact False.elim (hr'_ne (by simpa [γ] using congrArg (fun p ↦ p.coeff 0) h))
    · exact False.elim (hr'_ne (by simpa [γ] using (congrArg (fun p ↦ p.coeff 0) h).symm))
    · rfl
  have hprod : ∏ b : Bool, γ b =
      (X ^ 2 - C d_int : P_a.integers[X]).map (IsLocalRing.residue P_a.integers) := by
    rw [Fintype.prod_bool]
    simp only [γ, ite_true, Bool.false_eq_true, ite_false, Polynomial.map_sub,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_neg]
    rw [hres_d', hr, map_mul, map_mul]
    change (X - C r') * (X - -C r') = X ^ 2 - C r' * C r'
    ring
  obtain ⟨e, he⟩ := Place.exists_equiv_restrict_eq_of_prod_eq_map_residue (k' := F)
    (IsFunctionField.ratFunc F) P_a hgen hφ_min
    (fun b ↦ by cases b <;> exact Polynomial.monic_X_sub_C _)
    (fun b ↦ by cases b <;> exact Polynomial.irreducible_X_sub_C _) hinj hprod
  have hdeg_b : ∀ b : Bool, (e b).val.degree = 1 := fun b ↦ by
    rw [Place.degree_eq_degree_restrict_mul_relativeDegree F (RatFunc F), (e b).property,
      hPa_deg, he b]
    cases b <;> simp [γ]
  let e' : Bool ≃ {P : Place F K // P.restrict F (RatFunc F) = P_a ∧ P.degree = 1} :=
    { toFun := fun b ↦ ⟨(e b).val, (e b).property, hdeg_b b⟩
      invFun := fun p ↦ e.symm ⟨p.val, p.property.1⟩
      left_inv := fun b ↦ e.symm_apply_apply b
      right_inv := fun ⟨P, hP_res, _⟩ ↦ by
        simp only [Subtype.mk.injEq]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨P, hP_res⟩) }
  rw [Nat.card_congr e'.symm]
  simp

omit [Fintype F] [DecidableEq F] in
private theorem natCard_degree_one_above_adic_of_not_isSquare
    [Algebra.IsIntegral (RatFunc F) K]
    (h2 : (2 : F) ≠ 0) {D : F[X]} (hD : Squarefree D) (hdeg : 0 < D.natDegree)
    {y : K} (hgen : (RatFunc F)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc F) K (algebraMap F[X] (RatFunc F) D))
    {a : F} (hnsq : ¬ IsSquare (D.eval a)) :
    (Nat.card {P : Place F K //
        P.restrict F (RatFunc F) = Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a) ∧
          P.degree = 1} : ℤ) = 0 := by
  classical
  set P_a := Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)
  have hPa_deg : P_a.degree = 1 := Place.degree_adicOfIrreducible_X_sub_C a
  obtain ⟨_, _⟩ := finiteDimensional_and_isSeparable_of_sq_eq h2 hD hdeg hgen hy
  obtain ⟨hres_d, hφ_min⟩ := adic_X_sub_C_setup hD hdeg hgen hy a
  set x_int : P_a.integers :=
    ⟨RatFunc.X, Place.X_mem_integers_adicOfIrreducible (Polynomial.irreducible_X_sub_C a)⟩
  set d_int : P_a.integers := Polynomial.aeval x_int D
  have hres_d' : IsLocalRing.residue P_a.integers d_int =
      algebraMap F P_a.ResidueField (D.eval a) := hres_d
  set c' : P_a.ResidueField := algebraMap F P_a.ResidueField (D.eval a)
  let e_res := Place.residueFieldEquivOfDegreeEqOne P_a hPa_deg
  have hnsq' : ¬ IsSquare c' := fun ⟨s, hs⟩ ↦
    hnsq ⟨e_res.symm s, e_res.injective (by
      rw [map_mul, e_res.apply_symm_apply, Place.residueFieldEquivOfDegreeEqOne_apply]
      exact hs)⟩
  let γ : Unit → P_a.ResidueField[X] := fun _ ↦ X ^ 2 - C c'
  have hprod : ∏ i : Unit, γ i =
      (X ^ 2 - C d_int : P_a.integers[X]).map (IsLocalRing.residue P_a.integers) := by
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.prod_singleton, γ,
      Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    rw [hres_d']
  obtain ⟨e, he⟩ := Place.exists_equiv_restrict_eq_of_prod_eq_map_residue (k' := F)
    (IsFunctionField.ratFunc F) P_a hgen hφ_min
    (fun _ ↦ Polynomial.monic_X_pow_sub_C c' two_ne_zero)
    (fun _ ↦ irreducible_X_pow_sub_C_of_prime Nat.prime_two
      (fun b hb ↦ hnsq' ⟨b, by rw [← sq]; exact hb.symm⟩))
    (fun _ _ _ ↦ rfl) hprod
  have _ : IsEmpty {P : Place F K // P.restrict F (RatFunc F) = P_a ∧ P.degree = 1} :=
    ⟨fun ⟨P, hP_res, hP_deg⟩ ↦ by
      have hP_eq : P = (e ()).val := by
        have hmem := e.apply_symm_apply ⟨P, hP_res⟩
        rw [show e.symm ⟨P, hP_res⟩ = () from rfl] at hmem
        exact (congrArg Subtype.val hmem).symm
      have hdeg2 : (e ()).val.degree = 2 := by
        rw [Place.degree_eq_degree_restrict_mul_relativeDegree F (RatFunc F), (e ()).property,
          hPa_deg, he (), one_mul]
        exact Polynomial.natDegree_X_pow_sub_C (n := 2) (a := c')
      rw [hP_eq, hdeg2] at hP_deg
      omega⟩
  rw [Nat.card_of_isEmpty, Nat.cast_zero]

private theorem natCard_degree_one_above_adic_X_sub_C [Algebra.IsIntegral (RatFunc F) K]
    (h2 : (2 : F) ≠ 0) {D : F[X]} (hD : Squarefree D) (hdeg : 0 < D.natDegree)
    {y : K} (hgen : (RatFunc F)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc F) K (algebraMap F[X] (RatFunc F) D)) (a : F) :
    (Nat.card {P : Place F K //
        P.restrict F (RatFunc F) = Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a) ∧
          P.degree = 1} : ℤ) =
      1 + quadraticChar F (D.eval a) := by
  by_cases ha0 : D.eval a = 0
  · rw [ha0, quadraticChar_zero, add_zero]
    exact natCard_degree_one_above_adic_of_eval_eq_zero h2 hD hdeg hgen hy ha0
  · by_cases hsq : IsSquare (D.eval a)
    · rw [(quadraticChar_one_iff_isSquare ha0).mpr hsq]
      exact natCard_degree_one_above_adic_of_isSquare h2 hD hdeg hgen hy ha0 hsq
    · rw [quadraticChar_neg_one_iff_not_isSquare.mpr hsq, add_neg_cancel]
      exact natCard_degree_one_above_adic_of_not_isSquare h2 hD hdeg hgen hy hsq

private theorem sum_natCard_degree_one_above_adic [Algebra.IsIntegral (RatFunc F) K]
    (h2 : (2 : F) ≠ 0) {D : F[X]} (hD : Squarefree D) (hdeg : 0 < D.natDegree)
    {y : K} (hgen : (RatFunc F)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc F) K (algebraMap F[X] (RatFunc F) D)) :
    (∑ a : F, (Nat.card {P : Place F K //
        P.restrict F (RatFunc F) = Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a) ∧
          P.degree = 1} : ℤ)) =
      (Fintype.card F : ℤ) + ∑ a : F, quadraticChar F (D.eval a) := by
  calc ∑ a : F, (Nat.card {P : Place F K //
          P.restrict F (RatFunc F) = Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a) ∧
            P.degree = 1} : ℤ)
      = ∑ a : F, (1 + quadraticChar F (D.eval a)) :=
        Finset.sum_congr rfl fun a _ ↦
          natCard_degree_one_above_adic_X_sub_C h2 hD hdeg hgen hy a
    _ = (Fintype.card F : ℤ) + ∑ a : F, quadraticChar F (D.eval a) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

private theorem natCard_degree_one_above_infty_of_even [Algebra.IsIntegral (RatFunc F) K]
    (h2 : (2 : F) ≠ 0) {D : F[X]} (hD : Squarefree D) (hdeg : 0 < D.natDegree)
    (heven : Even D.natDegree) {y : K} (hgen : (RatFunc F)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc F) K (algebraMap F[X] (RatFunc F) D)) :
    (Nat.card {P : Place F K //
        P.restrict F (RatFunc F) = Place.infty F ∧ P.degree = 1} : ℤ) =
      1 + quadraticChar F D.leadingCoeff := by
  have hlc0 : D.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hD.ne_zero
  by_cases hsq : IsSquare D.leadingCoeff
  · rw [(quadraticChar_one_iff_isSquare hlc0).mpr hsq]
    obtain ⟨P₁, P₂, hne, hd₁, hd₂, hset⟩ :=
      Place.exists_two_restrict_eq_infty_of_real_sq_eq h2 hD hdeg heven hsq hgen hy
    have hmem₁ : P₁.restrict F (RatFunc F) = Place.infty F := by
      have : P₁ ∈ ({P₁, P₂} : Set (Place F K)) := Set.mem_insert P₁ {P₂}
      rwa [← hset, Set.mem_ofPred_eq] at this
    have hmem₂ : P₂.restrict F (RatFunc F) = Place.infty F := by
      have : P₂ ∈ ({P₁, P₂} : Set (Place F K)) :=
        Set.mem_insert_of_mem P₁ (Set.mem_singleton P₂)
      rwa [← hset, Set.mem_ofPred_eq] at this
    classical
    let e : Bool ≃ {P : Place F K // P.restrict F (RatFunc F) = Place.infty F ∧ P.degree = 1} :=
      { toFun := fun b ↦ if b then ⟨P₁, hmem₁, hd₁⟩ else ⟨P₂, hmem₂, hd₂⟩
        invFun := fun p ↦ decide (p.val = P₁)
        left_inv := fun b ↦ by cases b <;> simp [hne.symm]
        right_inv := fun ⟨P, hP_res, _⟩ ↦ by
          have hP_pair : P = P₁ ∨ P = P₂ := by
            have : P ∈ {Q : Place F K | Q.restrict F (RatFunc F) = Place.infty F} := hP_res
            rwa [hset, Set.mem_insert_iff, Set.mem_singleton_iff] at this
          rcases hP_pair with rfl | rfl <;> simp [hne.symm] }
    rw [Nat.card_congr e.symm]
    simp
  · rw [quadraticChar_neg_one_iff_not_isSquare.mpr hsq, add_neg_cancel]
    obtain ⟨P₀, _, hd₀, huniq⟩ :=
      Place.existsUnique_restrict_eq_infty_of_inert_sq_eq h2 hD hdeg heven hsq hgen hy
    have _ : IsEmpty {P : Place F K // P.restrict F (RatFunc F) = Place.infty F ∧ P.degree = 1} :=
      ⟨fun ⟨P, hP_res, hP_deg⟩ ↦ by rw [huniq P hP_res, hd₀] at hP_deg; omega⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]

omit [Fintype F] [DecidableEq F] in
private theorem natCard_degree_one_above_infty_of_odd [Algebra.IsIntegral (RatFunc F) K]
    {D : F[X]} (hodd : Odd D.natDegree) {y : K} (hgen : (RatFunc F)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc F) K (algebraMap F[X] (RatFunc F) D)) :
    Nat.card {P : Place F K // P.restrict F (RatFunc F) = Place.infty F ∧ P.degree = 1} = 1 := by
  obtain ⟨P₀, hP₀_res, hP₀_deg, huniq⟩ :=
    Place.existsUnique_restrict_eq_infty_of_ramified_sq_eq hodd hgen hy
  let _ : Unique {P : Place F K // P.restrict F (RatFunc F) = Place.infty F ∧ P.degree = 1} :=
    { default := ⟨P₀, hP₀_res, hP₀_deg⟩
      uniq := fun ⟨P, hP_res, _⟩ ↦ Subtype.ext (huniq P hP_res) }
  exact Nat.card_unique

omit [DecidableEq F] in
private theorem natCard_rationalPlaces_partition [FiniteDimensional (RatFunc F) K] :
    Nat.card {P : Place F K | P.degree = 1} =
      Nat.card {P : Place F K // P.restrict F (RatFunc F) = Place.infty F ∧ P.degree = 1} +
        ∑ a : F, Nat.card {P : Place F K //
          P.restrict F (RatFunc F) = Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a) ∧
            P.degree = 1} := by
  classical
  let B : Option F → Type _ := fun o ↦
    {P : Place F K //
      P.restrict F (RatFunc F) = (Place.ratFuncDegreeOneEquiv F o).val ∧ P.degree = 1}
  have hres_deg : ∀ P : Place F K, P.degree = 1 → (P.restrict F (RatFunc F)).degree = 1 :=
    fun P hP ↦ by
      have hmul := Place.degree_eq_degree_restrict_mul_relativeDegree F (RatFunc F) P
      rw [hP] at hmul
      exact Nat.eq_one_of_mul_eq_one_right hmul.symm
  let e : {P : Place F K | P.degree = 1} ≃ Σ o : Option F, B o :=
    { toFun := fun ⟨P, hP⟩ ↦
        ⟨(Place.ratFuncDegreeOneEquiv F).symm ⟨P.restrict F (RatFunc F), hres_deg P hP⟩,
          ⟨P, (congrArg Subtype.val
            ((Place.ratFuncDegreeOneEquiv F).apply_symm_apply
              ⟨P.restrict F (RatFunc F), hres_deg P hP⟩)).symm, hP⟩⟩
      invFun := fun ⟨_, ⟨P, _, hP⟩⟩ ↦ ⟨P, hP⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨o, ⟨P, hP_res, hP_deg⟩⟩ ↦ by
        have ho : (Place.ratFuncDegreeOneEquiv F).symm
            ⟨P.restrict F (RatFunc F), hres_deg P hP_deg⟩ = o := by
          apply (Place.ratFuncDegreeOneEquiv F).injective
          rw [(Place.ratFuncDegreeOneEquiv F).apply_symm_apply]
          exact Subtype.ext hP_res
        refine Sigma.ext ho ?_
        cases ho
        rfl }
  have hfin : ∀ o : Option F, Finite (B o) := fun o ↦
    Finite.of_injective
      (fun p : B o ↦
        (⟨p.val, p.property.1⟩ :
          {P : Place F K // P.restrict F (RatFunc F) = (Place.ratFuncDegreeOneEquiv F o).val}))
      (fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h))
  let _ : ∀ o : Option F, Fintype (B o) := fun o ↦ Fintype.ofFinite (B o)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.sum_option]
  congr 1
  · simp only [B, ← Nat.card_eq_fintype_card, Place.ratFuncDegreeOneEquiv_none]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [B, ← Nat.card_eq_fintype_card, Place.ratFuncDegreeOneEquiv_some]

end QuadraticFunctionFieldPlaces

private theorem exists_adjoinRoot_sq_eq {L : Type u} [Field L] {D : L[X]}
    (hD : Squarefree D) (hdeg : 0 < D.natDegree) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra L K) (_ : Algebra (RatFunc L) K)
      (_ : IsScalarTower L (RatFunc L) K) (y : K),
      (RatFunc L)⟮y⟯ = ⊤ ∧
        y ^ 2 = algebraMap (RatFunc L) K (algebraMap L[X] (RatFunc L) D) := by
  let f : (RatFunc L)[X] := X ^ 2 - C (algebraMap L[X] (RatFunc L) D)
  have _ : Fact (Irreducible f) :=
    ⟨TauCeti.irreducible_X_sq_sub_C_algebraMap_of_squarefree hD hdeg⟩
  refine ⟨AdjoinRoot f, inferInstance, inferInstance, inferInstance, inferInstance,
    AdjoinRoot.root f, eq_top_iff.mpr fun z _ ↦ ?_, ?_⟩
  · obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
    rw [← AdjoinRoot.aeval_eq]
    exact IntermediateField.algebra_adjoin_le_adjoin (RatFunc L) {AdjoinRoot.root f}
      (Polynomial.aeval_mem_adjoin_singleton (RatFunc L) (AdjoinRoot.root f))
  · have hroot := AdjoinRoot.eval₂_root f
    simp only [f, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
      sub_eq_zero] at hroot
    exact hroot

end FiniteField

public section

namespace FiniteField

/-! ### 3. Squarefree Hasse--Weil character-sum bounds -/

section SquarefreeWeilBounds

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Refined Hasse--Weil bound for even-degree squarefree polynomials over a finite field $F$ of
odd characteristic: if $D \in F[X]$ is squarefree of positive even degree, then
$\left|\sum_{a \in F} \chi_F(D(a)) + \chi_F(\mathrm{lc}(D))\right| \le (\deg D - 2)\sqrt{|F|}$. -/
theorem abs_sum_quadraticChar_eval_add_leadingCoeff_le_of_even_squarefree
    (hF : ringChar F ≠ 2) {D : F[X]} (hD : Squarefree D) (hdeg : 0 < D.natDegree)
    (heven : Even D.natDegree) :
    |(∑ a : F, (quadraticChar F (D.eval a) : ℝ)) + (quadraticChar F D.leadingCoeff : ℝ)| ≤
      ((D.natDegree : ℝ) - 2) * Real.sqrt (Fintype.card F) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  obtain ⟨K, _, _, _, _, y, hgen, hy⟩ := exists_adjoinRoot_sq_eq hD hdeg
  obtain ⟨_, _⟩ := TauCeti.finiteDimensional_and_isSeparable_of_sq_eq h2 hD hdeg hgen hy
  have _ : Algebra.IsIntegral (RatFunc F) K := Algebra.IsIntegral.of_finite (RatFunc F) K
  have hweil := TauCeti.abs_natCard_rationalPlaces_sub_le_two_mul_genus_mul_sqrt
    (TauCeti.isFunctionField_of_sq_eq h2 hD hdeg hgen hy)
    (TauCeti.isIntegrallyClosedIn_of_sq_eq h2 hD hdeg hgen hy)
  have hpart : (Nat.card {P : TauCeti.Place F K | P.degree = 1} : ℤ) =
      (1 + quadraticChar F D.leadingCoeff) +
        ((Fintype.card F : ℤ) + ∑ a : F, quadraticChar F (D.eval a)) := by
    have hp := congrArg (Nat.cast : ℕ → ℤ) (natCard_rationalPlaces_partition (F := F) (K := K))
    rwa [Nat.cast_add, natCard_degree_one_above_infty_of_even h2 hD hdeg heven hgen hy,
      Nat.cast_sum, sum_natCard_degree_one_above_adic h2 hD hdeg hgen hy] at hp
  have hpart_real : (Nat.card {P : TauCeti.Place F K | P.degree = 1} : ℝ) -
      ((Nat.card F : ℝ) + 1) =
      (∑ a : F, (quadraticChar F (D.eval a) : ℝ)) + (quadraticChar F D.leadingCoeff : ℝ) := by
    have hpR := congrArg (Int.cast : ℤ → ℝ) hpart
    push_cast at hpR
    rw [Nat.card_eq_fintype_card (α := F)]
    linarith
  have hgen_eq : 2 * (TauCeti.genus F K : ℝ) = (D.natDegree : ℝ) - 2 := by
    have hg := congrArg (Nat.cast : ℕ → ℝ)
      (TauCeti.two_mul_genus_add_two_eq_of_even_sq_eq h2 hD hdeg heven hgen hy)
    push_cast at hg
    linarith
  rw [hpart_real, hgen_eq, Nat.card_eq_fintype_card (α := F)] at hweil
  exact hweil

/-- Hasse--Weil bound for odd-degree squarefree polynomials over a finite field $F$ of odd
characteristic: if $D \in F[X]$ is squarefree of odd degree, then
$\left|\sum_{a \in F} \chi_F(D(a))\right| \le (\deg D - 1)\sqrt{|F|}$. -/
theorem abs_sum_quadraticChar_eval_le_of_odd_squarefree
    (hF : ringChar F ≠ 2) {D : F[X]} (hD : Squarefree D) (hodd : Odd D.natDegree) :
    |∑ a : F, (quadraticChar F (D.eval a) : ℝ)| ≤
      ((D.natDegree : ℝ) - 1) * Real.sqrt (Fintype.card F) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hdeg : 0 < D.natDegree := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hodd
  obtain ⟨K, _, _, _, _, y, hgen, hy⟩ := exists_adjoinRoot_sq_eq hD hdeg
  obtain ⟨_, _⟩ := TauCeti.finiteDimensional_and_isSeparable_of_sq_eq h2 hD hdeg hgen hy
  have _ : Algebra.IsIntegral (RatFunc F) K := Algebra.IsIntegral.of_finite (RatFunc F) K
  have hweil := TauCeti.abs_natCard_rationalPlaces_sub_le_two_mul_genus_mul_sqrt
    (TauCeti.isFunctionField_of_sq_eq h2 hD hdeg hgen hy)
    (TauCeti.isIntegrallyClosedIn_of_sq_eq h2 hD hdeg hgen hy)
  have hpart : (Nat.card {P : TauCeti.Place F K | P.degree = 1} : ℤ) =
      1 + ((Fintype.card F : ℤ) + ∑ a : F, quadraticChar F (D.eval a)) := by
    have hp := congrArg (Nat.cast : ℕ → ℤ) (natCard_rationalPlaces_partition (F := F) (K := K))
    rwa [Nat.cast_add, natCard_degree_one_above_infty_of_odd hodd hgen hy, Nat.cast_one,
      Nat.cast_sum, sum_natCard_degree_one_above_adic h2 hD hdeg hgen hy] at hp
  have hpart_real : (Nat.card {P : TauCeti.Place F K | P.degree = 1} : ℝ) -
      ((Nat.card F : ℝ) + 1) = ∑ a : F, (quadraticChar F (D.eval a) : ℝ) := by
    have hpR := congrArg (Int.cast : ℤ → ℝ) hpart
    push_cast at hpR
    rw [Nat.card_eq_fintype_card (α := F)]
    linarith
  have hgen_eq : 2 * (TauCeti.genus F K : ℝ) = (D.natDegree : ℝ) - 1 := by
    have hg := congrArg (Nat.cast : ℕ → ℝ)
      (TauCeti.two_mul_genus_add_one_eq_of_odd_sq_eq h2 hD hodd hgen hy)
    push_cast at hg
    linarith
  rw [hpart_real, hgen_eq, Nat.card_eq_fintype_card (α := F)] at hweil
  exact hweil

/-- Uniform Hasse--Weil bound for nonconstant squarefree polynomials over a finite field $F$ of
odd characteristic: if $D \in F[X]$ is squarefree with $\deg D \ge 1$, then
$\left|\sum_{a \in F} \chi_F(D(a))\right| \le (\deg D - 1)\sqrt{|F|}$. -/
theorem abs_sum_quadraticChar_eval_le_of_squarefree
    (hF : ringChar F ≠ 2) {D : F[X]} (hD : Squarefree D) (hd : 1 ≤ D.natDegree) :
    |∑ a : F, (quadraticChar F (D.eval a) : ℝ)| ≤
      ((D.natDegree : ℝ) - 1) * Real.sqrt (Fintype.card F) := by
  rcases Nat.even_or_odd D.natDegree with heven | hodd
  · have hbound :=
      abs_sum_quadraticChar_eval_add_leadingCoeff_le_of_even_squarefree hF hD hd heven
    have hlc := abs_cast_quadraticChar_le_one D.leadingCoeff
    have hsqrt := one_le_sqrt_card_of_ringChar_ne_two hF
    set S : ℝ := ∑ a : F, (quadraticChar F (D.eval a) : ℝ)
    set c : ℝ := (quadraticChar F D.leadingCoeff : ℝ)
    calc |S| = |(S + c) - c| := by ring_nf
      _ ≤ |S + c| + |c| := abs_sub _ _
      _ ≤ ((D.natDegree : ℝ) - 2) * Real.sqrt (Fintype.card F) + 1 := add_le_add hbound hlc
      _ ≤ ((D.natDegree : ℝ) - 2) * Real.sqrt (Fintype.card F) + Real.sqrt (Fintype.card F) :=
          by linarith
      _ = ((D.natDegree : ℝ) - 1) * Real.sqrt (Fintype.card F) := by ring
  · exact abs_sum_quadraticChar_eval_le_of_odd_squarefree hF hD hodd

end SquarefreeWeilBounds

/-! ### 4. Squarefree-square factorization and general Weil bound -/

section GeneralWeilBound

/-- Every nonzero polynomial $f \in F[X]$ over a field $F$ admits a factorization $f = D h^2$ with
$D \in F[X]$ squarefree. -/
theorem exists_squarefree_mul_sq {F : Type*} [Field F] {f : F[X]} (hf : f ≠ 0) :
    ∃ D h : F[X], Squarefree D ∧ f = D * h ^ 2 := by
  generalize hn : f.natDegree = n
  induction n using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    by_cases hsf : Squarefree f
    · exact ⟨f, 1, hsf, by simp⟩
    · rw [Squarefree] at hsf
      push Not at hsf
      obtain ⟨r, ⟨g, hfg⟩, hr_nu⟩ := hsf
      have hr0 : r ≠ 0 := fun h ↦ hf (by rw [hfg, h]; simp)
      have hg0 : g ≠ 0 := fun h ↦ hf (by rw [hfg, h]; simp)
      have hr_deg : 0 < r.natDegree := by
        by_contra hle
        push Not at hle
        have hrC : r = C (r.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
        have hc0 : r.coeff 0 ≠ 0 := fun hc ↦ hr0 (by rw [hrC, hc, map_zero])
        exact hr_nu (hrC ▸ Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
      have hdeg_f : f.natDegree = g.natDegree + 2 * r.natDegree := by
        have hfg' : f = g * r ^ 2 := by rw [hfg]; ring
        rw [hfg', Polynomial.natDegree_mul hg0 (pow_ne_zero 2 hr0), Polynomial.natDegree_pow]
      obtain ⟨D, h₀, hD, hg_eq⟩ := ih g.natDegree (by omega) hg0 rfl
      exact ⟨D, h₀ * r, hD, by rw [hfg, hg_eq]; ring⟩

/-- For any nonzero polynomial $f \in F[X]$ over a field $F$, $f$ has the scalar-square form
$C(c) g^2$ ($c \in F$, $g \in F[X]$) if and only if $C(\mathrm{lc}(f)^{-1}) f$ is a square in
$F[X]$. -/
theorem exists_eq_C_mul_sq_iff_isSquare_leadingCoeff_inv_mul {F : Type*} [Field F] {f : F[X]}
    (hf : f ≠ 0) :
    (∃ (c : F) (g : F[X]), f = C c * g ^ 2) ↔ IsSquare (C f.leadingCoeff⁻¹ * f) := by
  have hlc0 : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  refine ⟨fun ⟨c, g, hfg⟩ ↦ ?_, fun ⟨h, hh⟩ ↦ ?_⟩
  · have hc0 : c ≠ 0 := fun hc ↦ hf (by rw [hfg, hc]; simp)
    have hg0 : g ≠ 0 := fun hg ↦ hf (by rw [hfg, hg]; simp)
    have hug : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg0
    have hflc : f.leadingCoeff = c * g.leadingCoeff ^ 2 := by
      rw [hfg, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        Polynomial.leadingCoeff_pow]
    refine ⟨C g.leadingCoeff⁻¹ * g, ?_⟩
    have hc_eq : f.leadingCoeff⁻¹ * c = (g.leadingCoeff⁻¹) ^ 2 := by
      rw [hflc]
      field_simp [hc0, hug]
    calc C f.leadingCoeff⁻¹ * f
        = C (f.leadingCoeff⁻¹ * c) * g ^ 2 := by rw [hfg, ← mul_assoc, ← map_mul]
      _ = C ((g.leadingCoeff⁻¹) ^ 2) * g ^ 2 := by rw [hc_eq]
      _ = (C g.leadingCoeff⁻¹ * g) * (C g.leadingCoeff⁻¹ * g) := by rw [map_pow]; ring
  · refine ⟨f.leadingCoeff, h, ?_⟩
    calc f = C f.leadingCoeff * (C f.leadingCoeff⁻¹ * f) := by
          rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hlc0, map_one, one_mul]
      _ = C f.leadingCoeff * h ^ 2 := by rw [hh, sq]

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **The Weil bound for quadratic character sums**: over a finite field $F$ of odd
characteristic, if $f \in F[X]$ has $\deg f \ge 1$ and is not of the scalar-square form $c g^2$
($c \in F$, $g \in F[X]$), then
$\left|\sum_{a \in F} \chi_F(f(a))\right| \le (\deg f - 1)\sqrt{|F|}$. -/
theorem abs_sum_quadraticChar_eval_le_of_not_exists_eq_C_mul_sq
    (hF : ringChar F ≠ 2) {f : F[X]} (hd : 1 ≤ f.natDegree)
    (hnsq : ¬ ∃ (c : F) (g : F[X]), f = C c * g ^ 2) :
    |∑ a : F, (quadraticChar F (f.eval a) : ℝ)| ≤
      ((f.natDegree : ℝ) - 1) * Real.sqrt (Fintype.card F) := by
  have hf0 : f ≠ 0 := fun h ↦ by simp [h] at hd
  obtain ⟨D, h, hD, hf_eq⟩ := exists_squarefree_mul_sq hf0
  have hh0 : h ≠ 0 := fun hh ↦ hf0 (by rw [hf_eq, hh]; simp)
  have hD_deg : 1 ≤ D.natDegree := by
    by_contra hle
    push Not at hle
    have hDC : D = C (D.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
    refine hnsq ⟨D.coeff 0, h, ?_⟩
    rw [hf_eq]
    exact congrArg (· * h ^ 2) hDC
  have hf_deg : f.natDegree = D.natDegree + 2 * h.natDegree := by
    rw [hf_eq, Polynomial.natDegree_mul hD.ne_zero (pow_ne_zero 2 hh0), Polynomial.natDegree_pow]
  let Z : Finset F := Finset.univ.filter (fun a : F ↦ h.eval a = 0)
  have hZ_card : Z.card ≤ h.natDegree := by
    have hsub : Z ⊆ h.roots.toFinset := fun a ha ↦ by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hh0]
      exact (Finset.mem_filter.mp ha).2
    exact (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le h.roots).trans (Polynomial.card_roots' h))
  have hdiff_eq : (∑ a : F, (quadraticChar F (f.eval a) : ℝ)) -
      (∑ a : F, (quadraticChar F (D.eval a) : ℝ)) =
      ∑ a ∈ Z, ((quadraticChar F (f.eval a) : ℝ) - (quadraticChar F (D.eval a) : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ haZ ↦ ?_
    have ha0 : h.eval a ≠ 0 := by simpa [Z] using haZ
    have hval : quadraticChar F (f.eval a) = quadraticChar F (D.eval a) := by
      rw [hf_eq, Polynomial.eval_mul, Polynomial.eval_pow, map_mul, quadraticChar_sq_one' ha0,
        mul_one]
    simp [hval]
  have hdiff_le : |(∑ a : F, (quadraticChar F (f.eval a) : ℝ)) -
      (∑ a : F, (quadraticChar F (D.eval a) : ℝ))| ≤ (h.natDegree : ℝ) := by
    rw [hdiff_eq]
    calc |∑ a ∈ Z, ((quadraticChar F (f.eval a) : ℝ) - (quadraticChar F (D.eval a) : ℝ))|
        ≤ ∑ a ∈ Z, |(quadraticChar F (f.eval a) : ℝ) - (quadraticChar F (D.eval a) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ Z, (1 : ℝ) := by
          refine Finset.sum_le_sum fun a ha ↦ ?_
          have ha0 : h.eval a = 0 := (Finset.mem_filter.mp ha).2
          have hfa0 : f.eval a = 0 := by
            rw [hf_eq, Polynomial.eval_mul, Polynomial.eval_pow, ha0]
            simp
          simpa [hfa0] using abs_cast_quadraticChar_le_one (D.eval a)
      _ = (Z.card : ℝ) := by simp
      _ ≤ (h.natDegree : ℝ) := by exact_mod_cast hZ_card
  have hD_bound := abs_sum_quadraticChar_eval_le_of_squarefree hF hD hD_deg
  have hsqrt := one_le_sqrt_card_of_ringChar_ne_two hF
  have hh_sqrt : (h.natDegree : ℝ) ≤ 2 * (h.natDegree : ℝ) * Real.sqrt (Fintype.card F) := by
    calc (h.natDegree : ℝ) = (h.natDegree : ℝ) * 1 := (mul_one _).symm
      _ ≤ (h.natDegree : ℝ) * (2 * Real.sqrt (Fintype.card F)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ = 2 * (h.natDegree : ℝ) * Real.sqrt (Fintype.card F) := by ring
  set Sf : ℝ := ∑ a : F, (quadraticChar F (f.eval a) : ℝ)
  set SD : ℝ := ∑ a : F, (quadraticChar F (D.eval a) : ℝ)
  calc |Sf| = |SD + (Sf - SD)| := by ring_nf
    _ ≤ |SD| + |Sf - SD| := abs_add_le _ _
    _ ≤ ((D.natDegree : ℝ) - 1) * Real.sqrt (Fintype.card F) + (h.natDegree : ℝ) :=
        add_le_add hD_bound hdiff_le
    _ ≤ ((D.natDegree : ℝ) - 1) * Real.sqrt (Fintype.card F) +
          2 * (h.natDegree : ℝ) * Real.sqrt (Fintype.card F) := by linarith
    _ = ((f.natDegree : ℝ) - 1) * Real.sqrt (Fintype.card F) := by
        rw [hf_deg]; push_cast; ring

/-- Weil bound for quadratic character sums under normalized leading-coefficient non-squareness:
if $f \in F[X]$ has $\deg f \ge 1$ and $C(\mathrm{lc}(f)^{-1}) f$ is not a square in $F[X]$, then
$\left|\sum_{a \in F} \chi_F(f(a))\right| \le (\deg f - 1)\sqrt{|F|}$. -/
theorem abs_sum_quadraticChar_eval_le_of_not_isSquare_leadingCoeff_inv_mul
    (hF : ringChar F ≠ 2) {f : F[X]} (hd : 1 ≤ f.natDegree)
    (hnsq : ¬ IsSquare (C f.leadingCoeff⁻¹ * f)) :
    |∑ a : F, (quadraticChar F (f.eval a) : ℝ)| ≤
      ((f.natDegree : ℝ) - 1) * Real.sqrt (Fintype.card F) := by
  have hf0 : f ≠ 0 := fun h ↦ by simp [h] at hd
  exact abs_sum_quadraticChar_eval_le_of_not_exists_eq_C_mul_sq hF hd
    (mt (exists_eq_C_mul_sq_iff_isSquare_leadingCoeff_inv_mul hf0).mp hnsq)

/-- Weil bound for monic non-square polynomials over a finite field $F$ of odd characteristic:
if $f \in F[X]$ is monic of degree $\ge 1$ and not a square in $F[X]$, then
$\left|\sum_{a \in F} \chi_F(f(a))\right| \le (\deg f - 1)\sqrt{|F|}$. -/
theorem abs_sum_quadraticChar_eval_le_of_monic_not_isSquare
    (hF : ringChar F ≠ 2) {f : F[X]} (hmon : f.Monic) (hd : 1 ≤ f.natDegree)
    (hnsq : ¬ IsSquare f) :
    |∑ a : F, (quadraticChar F (f.eval a) : ℝ)| ≤
      ((f.natDegree : ℝ) - 1) * Real.sqrt (Fintype.card F) := by
  refine abs_sum_quadraticChar_eval_le_of_not_isSquare_leadingCoeff_inv_mul hF hd ?_
  simpa [hmon.leadingCoeff] using hnsq

/-! ### 5. Degree-one vanishing and scalar-square sharpness -/

/-- For any polynomial $f \in F[X]$ of degree $1$ over a finite field $F$ of odd characteristic,
$\sum_{a \in F} \chi_F(f(a)) = 0$. -/
theorem sum_quadraticChar_eval_of_natDegree_eq_one
    (hF : ringChar F ≠ 2) {f : F[X]} (hd : f.natDegree = 1) :
    ∑ a : F, quadraticChar F (f.eval a) = 0 := by
  have hf_eq : f = C (f.coeff 1) * X + C (f.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one hd.le
  have hm0 : f.coeff 1 ≠ 0 := by
    rw [← hd]
    exact Polynomial.leadingCoeff_ne_zero.mpr (fun h ↦ by simp [h] at hd)
  have hbij : Function.Bijective (fun a : F ↦ f.coeff 1 * a + f.coeff 0) :=
    ⟨fun _ _ hxy ↦ mul_left_cancel₀ hm0 (add_right_cancel hxy),
      fun y ↦ ⟨(y - f.coeff 0) / f.coeff 1, by
        dsimp only
        rw [mul_div_cancel₀ _ hm0, sub_add_cancel]⟩⟩
  calc ∑ a : F, quadraticChar F (f.eval a)
      = ∑ a : F, quadraticChar F (f.coeff 1 * a + f.coeff 0) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        conv_lhs => rw [hf_eq]
        simp
    _ = ∑ b : F, quadraticChar F b :=
        Fintype.sum_bijective _ hbij _ (quadraticChar F) fun _ ↦ rfl
    _ = 0 := quadraticChar_sum_zero hF

/-- Exact evaluation of the quadratic character sum of $C(c) X^2$ over any finite field $F$:
$\sum_{a \in F} \chi_F(c a^2) = (|F| - 1)\chi_F(c)$. -/
theorem sum_quadraticChar_C_mul_X_sq (c : F) :
    ∑ a : F, quadraticChar F ((C c * X ^ 2).eval a) =
      ((Fintype.card F : ℤ) - 1) * quadraticChar F c := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : F))]
  have h0 : quadraticChar F ((C c * X ^ 2).eval 0) = 0 := by simp
  have hne : ∑ a ∈ Finset.univ.erase (0 : F), quadraticChar F ((C c * X ^ 2).eval a) =
      ∑ _a ∈ Finset.univ.erase (0 : F), quadraticChar F c := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha
    simp [map_mul, quadraticChar_sq_one' ha0]
  rw [h0, add_zero, hne, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : F)),
    Finset.card_univ, nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

/-- Sharpness of excluding scalar multiples of squares: for any non-square $c \in F$ in a finite
field $F$ of odd characteristic, $f(X) = C(c) X^2$ is not a square in $F[X]$, yet
$(\deg f - 1)\sqrt{|F|} < \left|\sum_{a \in F} \chi_F(f(a))\right|$. -/
theorem lt_abs_sum_quadraticChar_C_mul_X_sq_of_not_isSquare
    (hF : ringChar F ≠ 2) {c : F} (hc : ¬ IsSquare c) :
    ¬ IsSquare (C c * X ^ 2 : F[X]) ∧
      (((C c * X ^ 2 : F[X]).natDegree : ℝ) - 1) * Real.sqrt (Fintype.card F) <
        |∑ a : F, (quadraticChar F ((C c * X ^ 2).eval a) : ℝ)| := by
  have hc0 : c ≠ 0 := fun h ↦ hc (h ▸ IsSquare.zero)
  have hnsq_poly : ¬ IsSquare (C c * X ^ 2 : F[X]) := fun ⟨g, hg⟩ ↦
    hc ⟨g.leadingCoeff, by
      have hlc := congrArg Polynomial.leadingCoeff hg
      simpa [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C] using hlc⟩
  refine ⟨hnsq_poly, ?_⟩
  have hdeg : (C c * X ^ 2 : F[X]).natDegree = 2 := by
    rw [Polynomial.natDegree_C_mul hc0, Polynomial.natDegree_X_pow]
  have hsum : (∑ a : F, (quadraticChar F ((C c * X ^ 2).eval a) : ℝ)) =
      -((Fintype.card F : ℝ) - 1) := by
    have hz := congrArg (Int.cast : ℤ → ℝ) (sum_quadraticChar_C_mul_X_sq c)
    rw [quadraticChar_neg_one_iff_not_isSquare.mpr hc] at hz
    push_cast at hz
    linarith
  have hq : (3 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast three_le_card_of_ringChar_ne_two hF
  have habs : |∑ a : F, (quadraticChar F ((C c * X ^ 2).eval a) : ℝ)| =
      (Fintype.card F : ℝ) - 1 := by
    rw [hsum, abs_neg, abs_of_nonneg (by linarith)]
  rw [hdeg, habs]
  have hlt : Real.sqrt (Fintype.card F) < (Fintype.card F : ℝ) - 1 := by
    refine (Real.sqrt_lt' (by linarith)).mpr ?_
    nlinarith [hq]
  push_cast
  linarith

end GeneralWeilBound

end FiniteField

end

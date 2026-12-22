/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.FunctionField.QuadraticZeta
public import PaperLib.NumberTheory.FunctionField.SUnits

/-!
# Analytic Class Number Formulas for Quadratic Function Fields

This module proves Artin's analytic class number formulas for quadratic function fields
$K = \mathbb{F}_q(X)(\sqrt{D})$ over finite fields $\mathbb{F}_q$ ($2 \nmid q$, $D \in
\mathbb{F}_q[X]$ squarefree of positive degree) in all three infinite-place regimes (real, inert,
and ramified), together with strict positivity of $L_{\mathrm{Kr}}(1, D)$ (and $L(1, \chi_D)$ in
the real regime) and explicit genus-$0$ and genus-$1$ witnesses over $\mathbb{F}_3$. All results
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `FunctionField.card_sub_quadInftyChar_mul_classNumber_eq_of_sq_eq`: unified analytic class
  number identity $(|\mathbb{F}_q| - \chi_D(\infty))\,\tilde{h}_K = |\mathbb{F}_q|^{g + 1}\,
  L_{\mathrm{Kr}}(1, D)$.
* `FunctionField.real_classNumber_formula_of_sq_eq`: real quadratic class number formulas
  $(q - 1)\,\tilde{h}_K = (q - 1)\,R_K\,h_K = q^{\deg D / 2}\,L(1, \chi_D)$ and
  $-L'_{\mathrm{poly}}(1, \chi_D) = \tilde{h}_K$.
* `FunctionField.inert_classNumber_formula_of_sq_eq`: inert quadratic class number formulas
  $(q + 1)\,\tilde{h}_K = q^{\deg D / 2}\,L_{\mathrm{Kr}}(1, D)$, $(q + 1)\,h_K =
  2\,q^{\deg D / 2}\,L_{\mathrm{Kr}}(1, D)$, and $h_K = L_{\mathrm{Kr}}(0, D) =
  L_{\mathrm{poly}}(-1, \chi_D)$.
* `FunctionField.ramified_classNumber_formula_of_sq_eq`: ramified quadratic class number formulas
  $h_K = \tilde{h}_K = q^{(\deg D - 1) / 2}\,L_{\mathrm{Kr}}(1, D) = L_{\mathrm{Kr}}(0, D)$.
* `FunctionField.quadKroneckerL_at_one_pos`,
  `FunctionField.dirichletL_quadDirichletChar_at_one_pos_of_real`: strict real positivity
  $L_{\mathrm{Kr}}(1, D) > 0$ (and $L(1, \chi_D) > 0$ in the real regime).
* `FunctionField.quadraticZeta_real_genus0_zmod3_witness`,
  `FunctionField.quadraticZeta_inert_genus0_zmod3_witness`,
  `FunctionField.quadraticZeta_ramified_genus0_zmod3_witness`,
  `FunctionField.quadraticZeta_ramified_genus1_zmod3_witness`: concrete non-vacuity witnesses
  over $\mathbb{F}_3$ in genus $0$ and genus $1$.

## References

* E. Artin, *Quadratische Körper im Gebiete der höheren Kongruenzen. II*, Math. Z. **19** (1924),
  207–246, `doi:10.1007/bf01181075`.
* M. Rosen, *Number Theory in Function Fields*, Graduate Texts in Mathematics **210**, Springer,
  2002, `doi:10.1007/978-1-4757-6046-0`, ISBN `978-1-4419-2954-9`.
* G. D. Villa Salvador, *Topics in the Theory of Algebraic Function Fields*, Birkhäuser, 2006,
  `doi:10.1007/0-8176-4515-2`, ISBN `978-0-8176-4480-2`.
* A. Granville and K. Soundararajan, *The distribution of values of $L(1, \chi_d)$*,
  Geom. Funct. Anal. **13** (2003), 992–1028, `doi:10.1007/s00039-003-0438-3`.
* Allysa Lumley, *Complex Moments and the distribution of Values of $L(1,\chi_D)$ over Function
  Fields with Applications to Class Numbers*, arXiv:1804.09847 (2018) (source licensed under CC
  BY 4.0).

## Tags

function fields, quadratic extensions, analytic class number formula, regulator, zeta polynomial,
Kronecker L-function
-/

public section

open Polynomial
open scoped IntermediateField

private lemma two_ne_zero_of_odd_card_loc {k : Type*} [Field k]
    (hq : ¬ 2 ∣ Nat.card k) : (2 : k) ≠ 0 := by
  intro h2
  have hord : addOrderOf (1 : k) = 2 := (addOrderOf_eq_iff (by norm_num)).mpr
    ⟨by simpa [two_nsmul] using h2, fun m _ hm2 ↦ by interval_cases m; simp⟩
  exact hq (hord ▸ addOrderOf_dvd_natCard (1 : k))

/-! ### 1. Analytic Class Number Formulas and Real Positivity -/

namespace FunctionField

open TauCeti

section AnalyticClassNumber

variable {Fq K : Type*} [Field Fq] [Finite Fq] [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq (RatFunc Fq) K]

private lemma eval_map_intCast_eq_aeval (P : Polynomial ℤ) (x : ℂ) :
    (P.map (Int.castRingHom ℂ)).eval x = Polynomial.aeval x P := by
  rw [Polynomial.eval_map, Polynomial.aeval_def,
    show Int.castRingHom ℂ = algebraMap ℤ ℂ from RingHom.ext fun _ ↦ by simp]

omit [Algebra (RatFunc Fq) K] [IsScalarTower Fq (RatFunc Fq) K] in
private lemma eval_one_zetaPolynomial_ℂ (hK : IsFunctionField Fq K)
    (hD₁ : ∃ D₁ : Divisor Fq K, Divisor.degree D₁ = 1) :
    ((TauCeti.zetaPolynomial Fq K).map (Int.castRingHom ℂ)).eval 1 =
      (Divisor.classNumber hK : ℂ) := by
  have h := congrArg (Int.castRingHom ℂ) (TauCeti.eval_one_zetaPolynomial hK hD₁)
  change (Int.castRingHom ℂ) ((TauCeti.zetaPolynomial Fq K).eval₂ (RingHom.id ℤ) 1) =
    (Divisor.classNumber hK : ℂ) at h
  rw [Polynomial.hom_eval₂, RingHom.comp_id, map_one] at h
  rw [Polynomial.eval_map, h]

/-- **Unified analytic class number relation** for `K = Fq(X, y)` (`y ^ 2 = D`):
$(|F_q| - \chi_D(\infty))\,\tilde{h}_K = |F_q|^{g + 1}\,L_{\mathrm{Kr}}(1, D)$. -/
theorem card_sub_quadInftyChar_mul_classNumber_eq_of_sq_eq (hq : ¬ 2 ∣ Nat.card Fq)
    {D : Fq[X]} (hD : Squarefree D) (hdeg : 0 < D.natDegree) {y : K}
    (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D))
    (hK : IsFunctionField Fq K) :
    ((Nat.card Fq : ℂ) - Polynomial.quadInftyChar D) * (Divisor.classNumber hK : ℂ) =
      (Nat.card Fq : ℂ) ^ (genus Fq K + 1) * Polynomial.quadKroneckerL D 1 := by
  -- Step 1: Extract the degree-1 divisor and express `h̃_K` via `L_{K/Fq}(q⁻¹)`.
  have h2 := two_ne_zero_of_odd_card_loc hq
  obtain ⟨_, _⟩ := finiteDimensional_and_isSeparable_of_sq_eq h2 hD hdeg hgen hy
  have hD₁ := exists_divisor_degree_eq_one hK (isIntegrallyClosedIn_of_sq_eq h2 hD hdeg hgen hy)
  set q : ℂ := (Nat.card Fq : ℂ)
  have hq0 : q ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hfe := TauCeti.aeval_zetaPolynomial_functional_equation hK hD₁ (E := ℂ) (t := 1)
    one_ne_zero
  simp only [one_pow, mul_one, one_div] at hfe
  have hclass_eq : (Divisor.classNumber hK : ℂ) =
      q ^ genus Fq K * ((TauCeti.zetaPolynomial Fq K).map (Int.castRingHom ℂ)).eval q⁻¹ := by
    rw [← eval_one_zetaPolynomial_ℂ hK hD₁, eval_map_intCast_eq_aeval, hfe,
      eval_map_intCast_eq_aeval]
  -- Step 2: Evaluate the zeta-polynomial identity at `T = q⁻¹` and clear `q⁻¹`.
  have hid := congrArg (Polynomial.eval q⁻¹)
    (one_sub_quadInftyChar_mul_zetaPolynomial_eq_quadKroneckerLPoly hq hD hdeg hgen hy)
  have hL1 : (Polynomial.quadKroneckerLPoly D).eval q⁻¹ = Polynomial.quadKroneckerL D 1 := by
    rw [Polynomial.quadKroneckerL_eq_eval hq hD hdeg 1]
    simp [q, Complex.cpow_neg_one]
  rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, hL1] at hid
  calc (q - Polynomial.quadInftyChar D) * (Divisor.classNumber hK : ℂ)
      = q * ((1 - Polynomial.quadInftyChar D * q⁻¹) * (Divisor.classNumber hK : ℂ)) := by
          field_simp [hq0]
    _ = q ^ (genus Fq K + 1) * ((1 - Polynomial.quadInftyChar D * q⁻¹) *
          ((TauCeti.zetaPolynomial Fq K).map (Int.castRingHom ℂ)).eval q⁻¹) := by
          rw [hclass_eq, pow_succ']
          ring
    _ = q ^ (genus Fq K + 1) * Polynomial.quadKroneckerL D 1 := by rw [hid]

/-- **Real quadratic analytic class number formula**:
$(|F_q| - 1)\,R_K\,h_K = (|F_q| - 1)\,\tilde{h}_K = |F_q|^{\deg D / 2}\,L(1, \chi_D)$
and $-L'_{\mathrm{poly}}(1, \chi_D) = \tilde{h}_K = R_K\,h_K$. -/
theorem real_classNumber_formula_of_sq_eq (hq : ¬ 2 ∣ Nat.card Fq) {D : Fq[X]}
    (hD : Squarefree D) (hdeg : 0 < D.natDegree) (heven : Even D.natDegree)
    (hsq : IsSquare D.leadingCoeff) {y : K} (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D))
    (hK : IsFunctionField Fq K) {P₁ P₂ : Place Fq K} (_ : P₁ ≠ P₂)
    (hset : let _ := (finiteDimensional_and_isSeparable_of_sq_eq (fun h2 ↦ by
        let _ := Fintype.ofFinite Fq
        exact hq ((addOrderOf_eq_iff (n := 2) (x := (1 : Fq)) (by norm_num)).mpr
          ⟨by simpa [two_nsmul] using h2, fun m _ hm2 ↦ by interval_cases m; simp⟩ ▸
            addOrderOf_dvd_natCard (1 : Fq)))
        hD hdeg hgen hy).1
      let _ : Algebra.IsIntegral (RatFunc Fq) K := Algebra.IsIntegral.of_finite (RatFunc Fq) K
      {P : Place Fq K | P.restrict Fq (RatFunc Fq) = Place.infty Fq} = {P₁, P₂}) :
    ((Nat.card Fq - 1 : ℕ) : ℂ) * (Divisor.classNumber hK : ℂ) =
        (Nat.card Fq : ℂ) ^ (D.natDegree / 2) *
          Polynomial.dirichletL (Polynomial.quadDirichletChar D) 1 ∧
      ((Nat.card Fq - 1 : ℕ) : ℂ) * (PaperLib.FunctionField.twoPlaceRegulator hK P₁ P₂ : ℂ) *
          (Nat.card (ClassGroup
            (integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K)) : ℂ) =
        (Nat.card Fq : ℂ) ^ (D.natDegree / 2) *
          Polynomial.dirichletL (Polynomial.quadDirichletChar D) 1 ∧
      -(Polynomial.dirichletCharLPoly (Polynomial.quadDirichletChar D)).derivative.eval 1 =
        (Divisor.classNumber hK : ℂ) := by
  -- Step 1: Establish integral-closure instances, degree-1 divisor, and genus identity.
  have h2 := two_ne_zero_of_odd_card_loc hq
  obtain ⟨_, _⟩ := finiteDimensional_and_isSeparable_of_sq_eq h2 hD hdeg hgen hy
  have _ : Algebra.IsIntegral (RatFunc Fq) K := Algebra.IsIntegral.of_finite (RatFunc Fq) K
  have _ := isDedekindDomain_integralClosure_of_sq_eq h2 hD hdeg hgen hy
  have _ := isFractionRing_integralClosure_of_sq_eq h2 hD hdeg hgen hy
  have hD₁ := exists_divisor_degree_eq_one hK (isIntegrallyClosedIn_of_sq_eq h2 hD hdeg hgen hy)
  have hgenus : genus Fq K + 1 = D.natDegree / 2 := by
    have hg := two_mul_genus_add_two_eq_of_even_sq_eq h2 hD hdeg heven hgen hy
    omega
  -- Step 2: Specialize the unified class number relation to the real regime.
  have h1 : ((Nat.card Fq - 1 : ℕ) : ℂ) * (Divisor.classNumber hK : ℂ) =
      (Nat.card Fq : ℂ) ^ (D.natDegree / 2) *
        Polynomial.dirichletL (Polynomial.quadDirichletChar D) 1 := by
    have h := card_sub_quadInftyChar_mul_classNumber_eq_of_sq_eq hq hD hdeg hgen hy hK
    rw [Polynomial.quadInftyChar_of_real heven hsq, hgenus,
      Polynomial.quadKroneckerL_eq_dirichletL_of_real hq hD hdeg heven hsq 1] at h
    simpa [Nat.cast_sub Finite.one_lt_card.le] using h
  -- Step 3: Factor `h̃_K = R_K * h_K` via the two rational infinite places `P₁, P₂`.
  have hreg : Divisor.classNumber hK = PaperLib.FunctionField.twoPlaceRegulator hK P₁ P₂ *
      Nat.card (ClassGroup
        (integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K)) := by
    obtain ⟨Q₁, Q₂, _, hQd1, hQd2, hQset⟩ :=
      Place.exists_two_restrict_eq_infty_of_real_sq_eq h2 hD hdeg heven hsq hgen hy
    have hS : {P : Place Fq K | P.restrict Fq (RatFunc Fq) = Place.infty Fq} = {P₁, P₂} := hset
    have hPd : ∀ P ∈ ({P₁, P₂} : Set (Place Fq K)), P.degree = 1 := fun P hP ↦ by
      have hm : P ∈ ({Q₁, Q₂} : Set (Place Fq K)) := by rwa [← hQset, hS]
      rcases hm with rfl | rfl <;> assumption
    have hPd1 : P₁.degree = 1 := hPd P₁ (Set.mem_insert P₁ _)
    have hPd2 : P₂.degree = 1 := hPd P₂ (Set.mem_insert_of_mem P₁ rfl)
    have hS_inf : {P : Place Fq K |
        ∃ r : integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K,
          algebraMap _ K r ∉ P.integers} = {P₁, P₂} := by
      rw [Place.setOf_exists_notMem_integers_integralClosure_eq_restrict_infty, hS]
    have hc := Divisor.classNumber_eq_addOrderOf_mul_card_classGroup_of_two_infinite_places
      (R := integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K)
      hK hS_inf hPd1 hPd2
    dsimp only at hc
    have hord : addOrderOf (⟨(Place.orderSystem hK).divisorClass
        (AlgebraicGeometry.WeilDivisor.ofPoint P₁) -
        (Place.orderSystem hK).divisorClass (AlgebraicGeometry.WeilDivisor.ofPoint P₂), by
          rw [AddMonoidHom.mem_ker, map_sub, Divisor.degreeClass_divisorClass,
            Divisor.degreeClass_divisorClass, Divisor.degree_ofPoint, Divisor.degree_ofPoint,
            hPd1, hPd2, sub_self]⟩ : (Divisor.degreeClass hK).ker) =
        PaperLib.FunctionField.twoPlaceRegulator hK P₁ P₂ := by
      rw [PaperLib.FunctionField.twoPlaceRegulator_def,
        ← addOrderOf_injective (Divisor.degreeClass hK).ker.subtype Subtype.coe_injective]
      change addOrderOf ((Place.orderSystem hK).divisorClass
          (AlgebraicGeometry.WeilDivisor.ofPoint P₁) -
        (Place.orderSystem hK).divisorClass (AlgebraicGeometry.WeilDivisor.ofPoint P₂)) = _
      rw [← map_sub]
    rwa [hord] at hc
  have h2' : ((Nat.card Fq - 1 : ℕ) : ℂ) * (PaperLib.FunctionField.twoPlaceRegulator hK P₁ P₂ : ℂ) *
      (Nat.card (ClassGroup
        (integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K)) : ℂ) =
      (Nat.card Fq : ℂ) ^ (D.natDegree / 2) *
        Polynomial.dirichletL (Polynomial.quadDirichletChar D) 1 := by
    rw [mul_assoc, ← Nat.cast_mul, ← hreg]
    exact h1
  -- Step 4: Differentiate `(1 - X) * L_{K/Fq}(X) = L_poly(X, χ_D)` at `X = 1`.
  have hderiv :
      -(Polynomial.dirichletCharLPoly (Polynomial.quadDirichletChar D)).derivative.eval 1 =
      (Divisor.classNumber hK : ℂ) := by
    have hid := congrArg Polynomial.derivative
      (one_sub_X_mul_zetaPolynomial_eq_dirichletCharLPoly_of_real_sq_eq hq hD hdeg heven hsq
        hgen hy)
    rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X, zero_sub] at hid
    have hev := congrArg (Polynomial.eval (1 : ℂ)) hid
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_one,
      Polynomial.eval_sub, Polynomial.eval_X, sub_self, zero_mul, add_zero, neg_one_mul] at hev
    rw [← hev, neg_neg, eval_one_zetaPolynomial_ℂ hK hD₁]
  exact ⟨h1, h2', hderiv⟩

/-- **Inert quadratic analytic class number formula**:
$(|F_q| + 1)\,\tilde{h}_K = |F_q|^{\deg D / 2}\,L_{\mathrm{Kr}}(1, D)$,
$(|F_q| + 1)\,h_K = 2\,|F_q|^{\deg D / 2}\,L_{\mathrm{Kr}}(1, D)$, and
$h_K = 2 \tilde{h}_K = L_{\mathrm{Kr}}(0, D) = L_{\mathrm{poly}}(-1, \chi_D)$. -/
theorem inert_classNumber_formula_of_sq_eq (hq : ¬ 2 ∣ Nat.card Fq) {D : Fq[X]}
    (hD : Squarefree D) (hdeg : 0 < D.natDegree) (heven : Even D.natDegree)
    (hnsq : ¬ IsSquare D.leadingCoeff) {y : K} (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D))
    (hK : IsFunctionField Fq K) :
    ((Nat.card Fq + 1 : ℕ) : ℂ) * (Divisor.classNumber hK : ℂ) =
        (Nat.card Fq : ℂ) ^ (D.natDegree / 2) * Polynomial.quadKroneckerL D 1 ∧
      ((Nat.card Fq + 1 : ℕ) : ℂ) *
          (Nat.card (ClassGroup
            (integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K)) : ℂ) =
        2 * (Nat.card Fq : ℂ) ^ (D.natDegree / 2) * Polynomial.quadKroneckerL D 1 ∧
      (Nat.card (ClassGroup
        (integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K)) : ℂ) =
        Polynomial.quadKroneckerL D 0 ∧
      Polynomial.quadKroneckerL D 0 =
        (Polynomial.dirichletCharLPoly (Polynomial.quadDirichletChar D)).eval (-1) := by
  -- Step 1: Establish integral-closure instances, degree-1 divisor, and genus identity.
  have h2 := two_ne_zero_of_odd_card_loc hq
  obtain ⟨_, _⟩ := finiteDimensional_and_isSeparable_of_sq_eq h2 hD hdeg hgen hy
  have _ := isDedekindDomain_integralClosure_of_sq_eq h2 hD hdeg hgen hy
  have _ := isFractionRing_integralClosure_of_sq_eq h2 hD hdeg hgen hy
  have hD₁ := exists_divisor_degree_eq_one hK (isIntegrallyClosedIn_of_sq_eq h2 hD hdeg hgen hy)
  have hgenus : genus Fq K + 1 = D.natDegree / 2 := by
    have hg := two_mul_genus_add_two_eq_of_even_sq_eq h2 hD hdeg heven hgen hy
    omega
  -- Step 2: Derive the `L_{Kr}(1, D)` identities for `h̃_K` and `h_K = 2 h̃_K`.
  have h1 : ((Nat.card Fq + 1 : ℕ) : ℂ) * (Divisor.classNumber hK : ℂ) =
      (Nat.card Fq : ℂ) ^ (D.natDegree / 2) * Polynomial.quadKroneckerL D 1 := by
    have h := card_sub_quadInftyChar_mul_classNumber_eq_of_sq_eq hq hD hdeg hgen hy hK
    rw [Polynomial.quadInftyChar_of_inert heven hnsq, sub_neg_eq_add, hgenus] at h
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hcard_cl := Divisor.card_classGroup_eq_two_mul_classNumber_of_inert_sq_eq h2 hD hdeg heven
    hnsq hgen hy hK
  have h2' : ((Nat.card Fq + 1 : ℕ) : ℂ) * (Nat.card (ClassGroup
      (integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K)) : ℂ) =
      2 * (Nat.card Fq : ℂ) ^ (D.natDegree / 2) * Polynomial.quadKroneckerL D 1 := by
    rw [hcard_cl, Nat.cast_mul, Nat.cast_ofNat]
    linear_combination 2 * h1
  -- Step 3: Evaluate `L_{Kr}(0, D) = L_poly(-1, χ_D) = 2 h̃_K = h_K`.
  have h0_eq : Polynomial.quadKroneckerL D 0 =
      (Polynomial.dirichletCharLPoly (Polynomial.quadDirichletChar D)).eval (-1) := by
    rw [Polynomial.quadKroneckerL_eq_eval hq hD hdeg 0, neg_zero, Complex.cpow_zero,
      Polynomial.quadKroneckerLPoly_eq_comp_dirichletCharLPoly hq hD.ne_zero,
      Polynomial.quadRecipSign_of_inert hq hD.ne_zero heven hnsq, Polynomial.eval_comp]
    simp
  have h0 : (Nat.card (ClassGroup
      (integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K)) : ℂ) =
      Polynomial.quadKroneckerL D 0 := by
    have hid := congrArg (Polynomial.eval (1 : ℂ))
      (one_add_X_mul_zetaPolynomial_eq_of_inert_sq_eq hq hD hdeg heven hnsq hgen hy)
    rw [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
      Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X,
      eval_one_zetaPolynomial_ℂ hK hD₁] at hid
    rw [h0_eq, ← hid, hcard_cl, Nat.cast_mul, Nat.cast_ofNat]
    ring
  exact ⟨h1, h2', h0, h0_eq⟩

/-- **Ramified quadratic analytic class number formula**:
$h_K = \tilde{h}_K = |F_q|^{(\deg D - 1)/2}\,L_{\mathrm{Kr}}(1, D) = L_{\mathrm{Kr}}(0, D)$. -/
theorem ramified_classNumber_formula_of_sq_eq (hq : ¬ 2 ∣ Nat.card Fq) {D : Fq[X]}
    (hD : Squarefree D) (hodd : Odd D.natDegree) {y : K} (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D))
    (hK : IsFunctionField Fq K) :
    (Divisor.classNumber hK : ℂ) =
        (Nat.card Fq : ℂ) ^ ((D.natDegree - 1) / 2) * Polynomial.quadKroneckerL D 1 ∧
      (Nat.card (ClassGroup
        (integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K)) : ℂ) =
        (Nat.card Fq : ℂ) ^ ((D.natDegree - 1) / 2) * Polynomial.quadKroneckerL D 1 ∧
      (Nat.card (ClassGroup
        (integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K)) : ℂ) =
        Polynomial.quadKroneckerL D 0 := by
  -- Step 1: Establish integral-closure instances, degree-1 divisor, and genus identity.
  have h2 := two_ne_zero_of_odd_card_loc hq
  have hdeg : 0 < D.natDegree := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hodd
  obtain ⟨_, _⟩ := finiteDimensional_and_isSeparable_of_sq_eq h2 hD hdeg hgen hy
  have _ := isDedekindDomain_integralClosure_of_sq_eq h2 hD hdeg hgen hy
  have _ := isFractionRing_integralClosure_of_sq_eq h2 hD hdeg hgen hy
  have hD₁ := exists_divisor_degree_eq_one hK (isIntegrallyClosedIn_of_sq_eq h2 hD hdeg hgen hy)
  have hgenus : genus Fq K = (D.natDegree - 1) / 2 := by
    have hg := two_mul_genus_add_one_eq_of_odd_sq_eq h2 hD hodd hgen hy
    omega
  -- Step 2: Cancel `q` in the unified relation using `χ_D(∞) = 0`.
  have h1 : (Divisor.classNumber hK : ℂ) =
      (Nat.card Fq : ℂ) ^ ((D.natDegree - 1) / 2) * Polynomial.quadKroneckerL D 1 := by
    have h := card_sub_quadInftyChar_mul_classNumber_eq_of_sq_eq hq hD hdeg hgen hy hK
    rw [Polynomial.quadInftyChar_of_odd hodd, sub_zero, pow_succ, mul_assoc] at h
    have h1' := mul_left_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
      (show (Nat.card Fq : ℂ) * (Divisor.classNumber hK : ℂ) = (Nat.card Fq : ℂ) *
        ((Nat.card Fq : ℂ) ^ genus Fq K * Polynomial.quadKroneckerL D 1) by rw [h]; ring)
    rwa [hgenus] at h1'
  -- Step 3: Identify `h_K = h̃_K` and evaluate `L_{K/Fq}(1) = L_{Kr}(0, D)`.
  have hcard_cl := Divisor.card_classGroup_eq_classNumber_of_ramified_sq_eq h2 hD hdeg hodd hgen
    hy hK
  have h0 : (Nat.card (ClassGroup
      (integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K)) : ℂ) =
      Polynomial.quadKroneckerL D 0 := by
    have hid := congrArg (Polynomial.eval (1 : ℂ))
      (zetaPolynomial_eq_of_ramified_sq_eq hq hD hodd hgen hy)
    rw [Polynomial.quadKroneckerL_eq_eval hq hD hdeg 0, neg_zero, Complex.cpow_zero, ← hid,
      eval_one_zetaPolynomial_ℂ hK hD₁, hcard_cl]
  exact ⟨h1, by rw [hcard_cl]; exact h1, h0⟩

/-- **Real positivity and nonvanishing of $L_{\mathrm{Kr}}(1, D)$**: `quadKroneckerL D 1` is a
strictly positive real number for squarefree nonconstant `D : Fq[X]` in odd characteristic. -/
theorem quadKroneckerL_at_one_pos (hq : ¬ 2 ∣ Nat.card Fq) {D : Fq[X]} (hD : Squarefree D)
    (hdeg : 1 ≤ D.natDegree) :
    (Polynomial.quadKroneckerL D 1).im = 0 ∧ 0 < (Polynomial.quadKroneckerL D 1).re := by
  -- Step 1: Realize `K = Fq(X)(√D)` and apply the unified analytic class number relation.
  have hdeg0 : 0 < D.natDegree := by omega
  obtain ⟨K, _, _, _, _, y, hgen, hy⟩ := Polynomial.exists_sq_ext_of_squarefree hD hdeg0
  obtain ⟨_, _⟩ := finiteDimensional_and_isSeparable_of_sq_eq
    (two_ne_zero_of_odd_card_loc hq) hD hdeg0 hgen hy
  have hK : IsFunctionField Fq K := isFunctionField_iff_functionField.mpr inferInstance
  have hform := card_sub_quadInftyChar_mul_classNumber_eq_of_sq_eq hq hD hdeg0 hgen hy hK
  -- Step 2: Check `(q - χ_D(∞)) * h̃_K` is real and strictly positive since `q ≥ 2 > χ_D(∞)`.
  have hcls_pos : 0 < Divisor.classNumber hK := Divisor.classNumber_pos hK
  have him_chi : (Polynomial.quadInftyChar D).im = 0 := by
    rw [Polynomial.quadInftyChar_def]
    split_ifs <;> simp
  have hre_chi : (Polynomial.quadInftyChar D).re ≤ 1 := by
    rw [Polynomial.quadInftyChar_def]
    split_ifs <;> norm_num
  have hre_num : 0 < (((Nat.card Fq : ℂ) - Polynomial.quadInftyChar D) *
      (Divisor.classNumber hK : ℂ)).re := by
    simp only [Complex.mul_re, Complex.sub_re, Complex.natCast_re, Complex.natCast_im,
      sub_zero, mul_zero]
    have hq_real : (2 : ℝ) ≤ (Nat.card Fq : ℝ) := by exact_mod_cast Finite.one_lt_card (α := Fq)
    have hc_real : (0 : ℝ) < (Divisor.classNumber hK : ℝ) := by exact_mod_cast hcls_pos
    nlinarith
  rw [show Polynomial.quadKroneckerL D 1 =
      ((Nat.card Fq : ℂ) - Polynomial.quadInftyChar D) * (Divisor.classNumber hK : ℂ) /
        (((Nat.card Fq : ℝ) ^ (genus Fq K + 1) : ℝ) : ℂ) by
      rw [hform]
      push_cast
      rw [mul_div_cancel_left₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))],
    Complex.div_ofReal_im, Complex.div_ofReal_re, show (((Nat.card Fq : ℂ) -
      Polynomial.quadInftyChar D) * (Divisor.classNumber hK : ℂ)).im = 0 by simp [him_chi],
    zero_div]
  exact ⟨rfl, div_pos hre_num (pow_pos (by exact_mod_cast Nat.card_pos (α := Fq)) _)⟩

omit [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] [IsScalarTower Fq (RatFunc Fq) K] in
/-- In the real quadratic regime, `dirichletL (quadDirichletChar D) 1` is strictly positive real. -/
theorem dirichletL_quadDirichletChar_at_one_pos_of_real
    (hq : ¬ 2 ∣ Nat.card Fq) {D : Fq[X]} (hD : Squarefree D) (hdeg : 1 ≤ D.natDegree)
    (heven : Even D.natDegree) (hsq : IsSquare D.leadingCoeff) :
    (Polynomial.dirichletL (Polynomial.quadDirichletChar D) 1).im = 0 ∧
      0 < (Polynomial.dirichletL (Polynomial.quadDirichletChar D) 1).re := by
  rw [← Polynomial.quadKroneckerL_eq_dirichletL_of_real hq hD hdeg heven hsq 1]
  exact quadKroneckerL_at_one_pos hq hD hdeg

end AnalyticClassNumber

/-! ### 2. Concrete Non-Vacuity Witnesses over $\mathbb{F}_3$ -/

section Witnesses

private lemma zmod3_cases_loc (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma zmod3_odd_card : ¬ 2 ∣ Nat.card (ZMod 3) := by rw [Nat.card_zmod]; decide

private lemma zmod3_two_ne_zero : (2 : ZMod 3) ≠ 0 := by decide

private lemma zmod3_X_sq_sub_one_squarefree : Squarefree (X ^ 2 - 1 : (ZMod 3)[X]) := by
  rw [show (X ^ 2 - 1 : (ZMod 3)[X]) = (X - 1) * (X + 1) by ring]
  have hcop : IsCoprime (X - 1 : (ZMod 3)[X]) (X + 1) := ⟨C 1, C 2, by
    calc C 1 * (X - 1) + C 2 * (X + 1) = C (1 + 2 : ZMod 3) * X + C (2 - 1 : ZMod 3) := by
          simp only [map_add, map_sub]
          ring
      _ = 1 := by simp [show (1 + 2 : ZMod 3) = 0 by decide, show (2 - 1 : ZMod 3) = 1 by decide]⟩
  exact squarefree_mul_iff.mpr ⟨hcop.isRelPrime,
    (Polynomial.irreducible_X_sub_C (1 : ZMod 3)).squarefree,
    (show Irreducible (X + 1 : (ZMod 3)[X]) by
      simpa [sub_neg_eq_add] using Polynomial.irreducible_X_sub_C (-1 : ZMod 3)).squarefree⟩

private lemma zmod3_two_mul_X_sq_sub_one_squarefree :
    Squarefree ((C (2 : ZMod 3)) * (X ^ 2 - 1) : (ZMod 3)[X]) := fun r hr ↦
  zmod3_X_sq_sub_one_squarefree r
    ((Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr zmod3_two_ne_zero)).dvd_mul_left.mp hr)

private lemma zmod3_X_pow_three_sub_X_add_one_irred :
    Irreducible (X ^ 3 - X + 1 : (ZMod 3)[X]) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rw [show (X ^ 3 - X + 1 : (ZMod 3)[X]).natDegree = 3 by compute_degree!]; decide)
    fun r hr ↦ ?_
  rw [Polynomial.IsRoot.def, eval_add, eval_sub, eval_pow, eval_X, eval_one] at hr
  rcases zmod3_cases_loc r with rfl | rfl | rfl <;> revert hr <;> decide

private lemma zmod3_sq_ext_setup {D : (ZMod 3)[X]} (hD : Squarefree D) (hdeg : 0 < D.natDegree) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra (ZMod 3) K) (_ : Algebra (RatFunc (ZMod 3)) K)
      (_ : IsScalarTower (ZMod 3) (RatFunc (ZMod 3)) K)
      (_ : Algebra.IsIntegral (RatFunc (ZMod 3)) K)
      (_ : IsDedekindDomain (integralClosure
        (Algebra.adjoin (ZMod 3) {algebraMap (RatFunc (ZMod 3)) K RatFunc.X}) K))
      (_ : IsFractionRing (integralClosure
        (Algebra.adjoin (ZMod 3) {algebraMap (RatFunc (ZMod 3)) K RatFunc.X}) K) K)
      (_ : IsFunctionField (ZMod 3) K) (y : K),
      (RatFunc (ZMod 3))⟮y⟯ = ⊤ ∧
      y ^ 2 = algebraMap (RatFunc (ZMod 3)) K (algebraMap (ZMod 3)[X] (RatFunc (ZMod 3)) D) ∧
      (∃ D₁ : Divisor (ZMod 3) K, Divisor.degree D₁ = 1) := by
  obtain ⟨K, _, _, _, _, y, hgen, hy⟩ := Polynomial.exists_sq_ext_of_squarefree hD hdeg
  obtain ⟨_, _⟩ := finiteDimensional_and_isSeparable_of_sq_eq zmod3_two_ne_zero hD hdeg hgen hy
  have _ : Algebra.IsIntegral (RatFunc (ZMod 3)) K := Algebra.IsIntegral.of_finite _ _
  have _ := isDedekindDomain_integralClosure_of_sq_eq zmod3_two_ne_zero hD hdeg hgen hy
  have _ := isFractionRing_integralClosure_of_sq_eq zmod3_two_ne_zero hD hdeg hgen hy
  have hK : IsFunctionField (ZMod 3) K := isFunctionField_iff_functionField.mpr inferInstance
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hK, y, hgen, hy, exists_divisor_degree_eq_one hK
      (isIntegrallyClosedIn_of_sq_eq zmod3_two_ne_zero hD hdeg hgen hy)⟩

private lemma zeta_one_of_genus_zero {Fq K : Type*} [Field Fq] [Finite Fq] [Field K]
    [Algebra Fq K] (hK : IsFunctionField Fq K) (hD₁ : ∃ D₁ : Divisor Fq K, Divisor.degree D₁ = 1)
    (hg0 : genus Fq K = 0) :
    TauCeti.zetaPolynomial Fq K = 1 ∧ Divisor.classNumber hK = 1 := by
  have hz : TauCeti.zetaPolynomial Fq K = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero (p := TauCeti.zetaPolynomial Fq K)
        (by rw [TauCeti.natDegree_zetaPolynomial hK hD₁, hg0]),
      Polynomial.coeff_zero_eq_eval_zero, TauCeti.eval_zero_zetaPolynomial hK, map_one]
  have hcls : Divisor.classNumber hK = 1 := by
    have hev := TauCeti.eval_one_zetaPolynomial hK hD₁
    rw [hz, Polynomial.eval_one] at hev
    exact_mod_cast hev.symm
  exact ⟨hz, hcls⟩

/-- **Genus-$0$ real quadratic witness over $\mathbb{F}_3$ ($D = X^2 - 1$)**: exhibits
$K = \mathbb{F}_3(X)(\sqrt{X^2 - 1})$ with $g = 0$, $L_{K/\mathbb{F}_3} = 1$,
$L_{\mathrm{poly}}(\cdot, \chi_D) = 1 - u$, $\tilde{h}_K = h_K = R_K = 1$, $L(1, \chi_D) = 2/3$. -/
theorem quadraticZeta_real_genus0_zmod3_witness :
    let D : (ZMod 3)[X] := X ^ 2 - 1
    ∃ (K : Type) (_ : Field K) (_ : Algebra (ZMod 3) K) (_ : Algebra (RatFunc (ZMod 3)) K)
      (_ : IsScalarTower (ZMod 3) (RatFunc (ZMod 3)) K) (hK : IsFunctionField (ZMod 3) K)
      (y : K) (P₁ P₂ : Place (ZMod 3) K), (RatFunc (ZMod 3))⟮y⟯ = ⊤ ∧
      y ^ 2 = algebraMap (RatFunc (ZMod 3)) K (algebraMap (ZMod 3)[X] (RatFunc (ZMod 3)) D) ∧
      genus (ZMod 3) K = 0 ∧ TauCeti.zetaPolynomial (ZMod 3) K = 1 ∧
      Polynomial.quadInftyChar D = 1 ∧ Polynomial.quadRecipSign D = 1 ∧
      Polynomial.dirichletCharLPoly (Polynomial.quadDirichletChar D) = 1 - Polynomial.X ∧
      Divisor.classNumber hK = 1 ∧ Nat.card (ClassGroup (integralClosure
        (Algebra.adjoin (ZMod 3) {algebraMap (RatFunc (ZMod 3)) K RatFunc.X}) K)) = 1 ∧
      PaperLib.FunctionField.twoPlaceRegulator hK P₁ P₂ = 1 ∧
      Polynomial.dirichletL (Polynomial.quadDirichletChar D) 1 = (2 : ℂ) / 3 := by
  intro D
  have hD := zmod3_X_sq_sub_one_squarefree
  have hdegD : D.natDegree = 2 := by dsimp [D]; compute_degree!
  have hdeg : 0 < D.natDegree := by omega
  have heven : Even D.natDegree := ⟨1, by omega⟩
  have hsq : IsSquare D.leadingCoeff := ⟨1, by
    rw [(by dsimp [D]; monicity! : D.Monic).leadingCoeff, mul_one]⟩
  obtain ⟨K, _, _, _, _, _, _, _, hK, y, hgen, hy, hD₁⟩ := zmod3_sq_ext_setup hD hdeg
  obtain ⟨P₁, P₂, hne, _, _, hset⟩ :=
    Place.exists_two_restrict_eq_infty_of_real_sq_eq zmod3_two_ne_zero hD hdeg heven hsq hgen hy
  have hg0 : genus (ZMod 3) K = 0 := by
    rw [genus_eq_of_sq_eq zmod3_two_ne_zero hD hdeg hgen hy, hdegD]
  obtain ⟨hzeta1, hcls1⟩ := zeta_one_of_genus_zero hK hD₁ hg0
  have hdirL :
      Polynomial.dirichletCharLPoly (Polynomial.quadDirichletChar D) = 1 - Polynomial.X := by
    have h := one_sub_X_mul_zetaPolynomial_eq_dirichletCharLPoly_of_real_sq_eq zmod3_odd_card hD
      hdeg heven hsq hgen hy
    rw [hzeta1, Polynomial.map_one, mul_one] at h
    exact h.symm
  have hreal := real_classNumber_formula_of_sq_eq zmod3_odd_card hD hdeg heven hsq hgen hy hK hne
    hset
  have hprod_nat : PaperLib.FunctionField.twoPlaceRegulator hK P₁ P₂ * Nat.card (ClassGroup
      (integralClosure (Algebra.adjoin (ZMod 3) {algebraMap (RatFunc (ZMod 3)) K RatFunc.X}) K)) =
      1 := by
    have hprod_c : (PaperLib.FunctionField.twoPlaceRegulator hK P₁ P₂ : ℂ) * (Nat.card (ClassGroup
        (integralClosure (Algebra.adjoin (ZMod 3) {algebraMap (RatFunc (ZMod 3)) K RatFunc.X}) K)) :
          ℂ) = 1 := by
      apply mul_left_cancel₀ (by rw [Nat.card_zmod]; norm_num :
        ((Nat.card (ZMod 3) - 1 : ℕ) : ℂ) ≠ 0)
      have h1 := hreal.2.1
      rw [← hreal.1, hcls1, Nat.cast_one, mul_one] at h1
      rw [← mul_assoc, h1, mul_one]
    exact_mod_cast hprod_c
  have hLval : Polynomial.dirichletL (Polynomial.quadDirichletChar D) 1 = (2 : ℂ) / 3 := by
    have h1 := hreal.1
    rw [Nat.card_zmod, hcls1, hdegD] at h1
    norm_num at h1
    linear_combination -h1 / 3
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, hK, y, P₁, P₂,
    hgen, hy, hg0, hzeta1, Polynomial.quadInftyChar_of_real heven hsq,
    Polynomial.quadRecipSign_of_real zmod3_odd_card hD.ne_zero heven hsq, hdirL, hcls1,
    Nat.eq_one_of_mul_eq_one_left hprod_nat, Nat.eq_one_of_mul_eq_one_right hprod_nat, hLval⟩

/-- **Genus-$0$ inert quadratic witness over $\mathbb{F}_3$ ($D = 2(X^2 - 1)$)**: $g = 0$,
$L_{K/\mathbb{F}_3} = 1$, $L_{\mathrm{Kr}}(T, D) = 1 + T$, $\tilde{h}_K = 1$, $h_K = 2$,
$L_{\mathrm{Kr}}(1, D) = 4/3$. -/
theorem quadraticZeta_inert_genus0_zmod3_witness :
    let D : (ZMod 3)[X] := C (2 : ZMod 3) * (X ^ 2 - 1)
    ∃ (K : Type) (_ : Field K) (_ : Algebra (ZMod 3) K) (_ : Algebra (RatFunc (ZMod 3)) K)
      (_ : IsScalarTower (ZMod 3) (RatFunc (ZMod 3)) K) (hK : IsFunctionField (ZMod 3) K)
      (y : K), (RatFunc (ZMod 3))⟮y⟯ = ⊤ ∧
      y ^ 2 = algebraMap (RatFunc (ZMod 3)) K (algebraMap (ZMod 3)[X] (RatFunc (ZMod 3)) D) ∧
      genus (ZMod 3) K = 0 ∧ TauCeti.zetaPolynomial (ZMod 3) K = 1 ∧
      Polynomial.quadInftyChar D = -1 ∧ Polynomial.quadRecipSign D = -1 ∧
      Polynomial.quadKroneckerLPoly D = 1 + Polynomial.X ∧ Divisor.classNumber hK = 1 ∧
      Nat.card (ClassGroup (integralClosure
        (Algebra.adjoin (ZMod 3) {algebraMap (RatFunc (ZMod 3)) K RatFunc.X}) K)) = 2 ∧
      Polynomial.quadKroneckerL D 1 = (4 : ℂ) / 3 := by
  intro D
  have hD := zmod3_two_mul_X_sq_sub_one_squarefree
  have hdegD : D.natDegree = 2 := by
    dsimp [D]
    rw [natDegree_C_mul zmod3_two_ne_zero]
    compute_degree!
  have hdeg : 0 < D.natDegree := by omega
  have heven : Even D.natDegree := ⟨1, by omega⟩
  have hnsq : ¬ IsSquare D.leadingCoeff := by
    rw [show D.leadingCoeff = 2 by
      dsimp [D]
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        (by monicity! : (X ^ 2 - 1 : (ZMod 3)[X]).Monic).leadingCoeff, mul_one]]
    rintro ⟨r, hr⟩
    rcases zmod3_cases_loc r with rfl | rfl | rfl <;> revert hr <;> decide
  obtain ⟨K, _, _, _, _, _, _, _, hK, y, hgen, hy, hD₁⟩ := zmod3_sq_ext_setup hD hdeg
  have hg0 : genus (ZMod 3) K = 0 := by
    rw [genus_eq_of_sq_eq zmod3_two_ne_zero hD hdeg hgen hy, hdegD]
  obtain ⟨hzeta1, hcls1⟩ := zeta_one_of_genus_zero hK hD₁ hg0
  have hkrL : Polynomial.quadKroneckerLPoly D = 1 + Polynomial.X := by
    have h := one_sub_quadInftyChar_mul_zetaPolynomial_eq_quadKroneckerLPoly zmod3_odd_card hD hdeg
      hgen hy
    rw [Polynomial.quadInftyChar_of_inert heven hnsq, hzeta1, Polynomial.map_one, mul_one, map_neg,
      map_one, neg_mul, sub_neg_eq_add] at h
    simpa only [one_mul] using h.symm
  have hinert := inert_classNumber_formula_of_sq_eq zmod3_odd_card hD hdeg heven hnsq hgen hy hK
  have hcl_O2 : Nat.card (ClassGroup (integralClosure
      (Algebra.adjoin (ZMod 3) {algebraMap (RatFunc (ZMod 3)) K RatFunc.X}) K)) = 2 := by
    rw [Divisor.card_classGroup_eq_two_mul_classNumber_of_inert_sq_eq zmod3_two_ne_zero hD hdeg
      heven hnsq hgen hy hK, hcls1]
  have hLval : Polynomial.quadKroneckerL D 1 = (4 : ℂ) / 3 := by
    have h1 := hinert.1
    rw [Nat.card_zmod, hcls1, hdegD] at h1
    norm_num at h1
    linear_combination -h1 / 3
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, hK, y, hgen, hy, hg0,
    hzeta1, Polynomial.quadInftyChar_of_inert heven hnsq,
    Polynomial.quadRecipSign_of_inert zmod3_odd_card hD.ne_zero heven hnsq,
    hkrL, hcls1, hcl_O2, hLval⟩

/-- **Genus-$0$ ramified quadratic witness over $\mathbb{F}_3$ ($D = X$)**: $g = 0$,
$L_{K/\mathbb{F}_3} = L_{\mathrm{Kr}}(T, D) = 1$, $\tilde{h}_K = h_K = 1$,
$L_{\mathrm{Kr}}(1, D) = 1$. -/
theorem quadraticZeta_ramified_genus0_zmod3_witness :
    let D : (ZMod 3)[X] := X
    ∃ (K : Type) (_ : Field K) (_ : Algebra (ZMod 3) K) (_ : Algebra (RatFunc (ZMod 3)) K)
      (_ : IsScalarTower (ZMod 3) (RatFunc (ZMod 3)) K) (hK : IsFunctionField (ZMod 3) K)
      (y : K), (RatFunc (ZMod 3))⟮y⟯ = ⊤ ∧
      y ^ 2 = algebraMap (RatFunc (ZMod 3)) K (algebraMap (ZMod 3)[X] (RatFunc (ZMod 3)) D) ∧
      genus (ZMod 3) K = 0 ∧ TauCeti.zetaPolynomial (ZMod 3) K = 1 ∧
      Polynomial.quadInftyChar D = 0 ∧ Polynomial.quadKroneckerLPoly D = 1 ∧
      Divisor.classNumber hK = 1 ∧ Nat.card (ClassGroup (integralClosure
        (Algebra.adjoin (ZMod 3) {algebraMap (RatFunc (ZMod 3)) K RatFunc.X}) K)) = 1 ∧
      Polynomial.quadKroneckerL D 1 = 1 := by
  intro D
  have hD : Squarefree D := Polynomial.irreducible_X.squarefree
  have hdegD : D.natDegree = 1 := Polynomial.natDegree_X
  have hdeg : 0 < D.natDegree := by omega
  have hodd : Odd D.natDegree := ⟨0, by omega⟩
  obtain ⟨K, _, _, _, _, _, _, _, hK, y, hgen, hy, hD₁⟩ := zmod3_sq_ext_setup hD hdeg
  have hg0 : genus (ZMod 3) K = 0 := by
    rw [genus_eq_of_sq_eq zmod3_two_ne_zero hD hdeg hgen hy, hdegD]
  obtain ⟨hzeta1, hcls1⟩ := zeta_one_of_genus_zero hK hD₁ hg0
  have hkrL : Polynomial.quadKroneckerLPoly D = 1 := by
    have h := zetaPolynomial_eq_of_ramified_sq_eq zmod3_odd_card hD hodd hgen hy
    rw [hzeta1, Polynomial.map_one] at h
    exact h.symm
  have hram := ramified_classNumber_formula_of_sq_eq zmod3_odd_card hD hodd hgen hy hK
  have hcl_O1 : Nat.card (ClassGroup (integralClosure
      (Algebra.adjoin (ZMod 3) {algebraMap (RatFunc (ZMod 3)) K RatFunc.X}) K)) = 1 := by
    rw [Divisor.card_classGroup_eq_classNumber_of_ramified_sq_eq zmod3_two_ne_zero hD hdeg hodd
      hgen hy hK, hcls1]
  have hLval : Polynomial.quadKroneckerL D 1 = 1 := by
    have h1 := hram.1
    rw [hcls1, hdegD] at h1
    simpa using h1.symm
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, hK, y, hgen, hy, hg0,
    hzeta1, Polynomial.quadInftyChar_of_odd hodd, hkrL, hcls1, hcl_O1, hLval⟩

/-- **Genus-$1$ ramified quadratic witness over $\mathbb{F}_3$ ($D = X^3 - X + 1$)**: exhibits
an elliptic function field with $g = 1$, $a_1 = 7$, $L_{K/\mathbb{F}_3}(T) = 1 + 3 T + 3 T^2$,
$\tilde{h}_K = h_K = 7$, $L_{\mathrm{Kr}}(1, D) = 7/3$, and
$L_{\mathrm{poly}}(u, \chi_D) = 1 - 3 u + 3 u^2$. -/
theorem quadraticZeta_ramified_genus1_zmod3_witness :
    let D : (ZMod 3)[X] := X ^ 3 - X + 1
    ∃ (K : Type) (_ : Field K) (_ : Algebra (ZMod 3) K) (_ : Algebra (RatFunc (ZMod 3)) K)
      (_ : IsScalarTower (ZMod 3) (RatFunc (ZMod 3)) K) (hK : IsFunctionField (ZMod 3) K)
      (y : K), (RatFunc (ZMod 3))⟮y⟯ = ⊤ ∧
      y ^ 2 = algebraMap (RatFunc (ZMod 3)) K (algebraMap (ZMod 3)[X] (RatFunc (ZMod 3)) D) ∧
      genus (ZMod 3) K = 1 ∧ closedPointCount (ZMod 3) K 1 = 7 ∧
      TauCeti.zetaPolynomial (ZMod 3) K = 1 + 3 * Polynomial.X + 3 * Polynomial.X ^ 2 ∧
      Divisor.classNumber hK = 7 ∧ Nat.card (ClassGroup (integralClosure
        (Algebra.adjoin (ZMod 3) {algebraMap (RatFunc (ZMod 3)) K RatFunc.X}) K)) = 7 ∧
      Polynomial.quadKroneckerL D 1 = (7 : ℂ) / 3 ∧
      Polynomial.dirichletCharLPoly (Polynomial.quadDirichletChar D) =
        1 - 3 * Polynomial.X + 3 * Polynomial.X ^ 2 := by
  -- Step 1: Construct the elliptic function field `K = F₃(X)(√(X³ - X + 1))` of genus `1`.
  intro D
  have hD : Squarefree D := zmod3_X_pow_three_sub_X_add_one_irred.squarefree
  have hdegD : D.natDegree = 3 := by dsimp [D]; compute_degree!
  have hdeg : 0 < D.natDegree := by omega
  have hodd : Odd D.natDegree := ⟨1, by omega⟩
  have hlc : D.leadingCoeff = 1 := (by dsimp [D]; monicity! : D.Monic).leadingCoeff
  obtain ⟨K, _, _, _, _, _, _, _, hK, y, hgen, hy, hD₁⟩ := zmod3_sq_ext_setup hD hdeg
  have hg1 : genus (ZMod 3) K = 1 := by
    rw [genus_eq_of_sq_eq zmod3_two_ne_zero hD hdeg hgen hy, hdegD]
  -- Step 2: Count `F₃`-rational points via Kronecker evaluation (`a₁ = 7`).
  have hcp1 : closedPointCount (ZMod 3) K 1 = 7 := by
    have h := closedPointCount_one_eq_of_sq_eq zmod3_odd_card hD hdeg hgen hy
    dsimp only at h
    have hkr : ∀ a : ZMod 3, Polynomial.quadKroneckerEval D (X - C a) = 1 := fun a ↦ by
      have hev : D.eval a = 1 := by
        dsimp [D]
        rw [eval_add, eval_sub, eval_pow, eval_X, eval_one]
        rcases zmod3_cases_loc a with rfl | rfl | rfl <;> decide
      rw [Polynomial.quadKroneckerEval_X_sub_C zmod3_odd_card D a, hev, Nat.card_zmod]
      simp
    simp only [hkr, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card, Nat.card_zmod,
      nsmul_eq_mul, mul_one, Polynomial.quadInftyChar_of_odd hodd] at h
    norm_num at h
    exact_mod_cast h
  -- Step 3: Determine `L_{K/F₃}(T) = 1 + 3 T + 3 T²` and class numbers `h_K = h̃_K = 7`.
  have hzeta_eq : TauCeti.zetaPolynomial (ZMod 3) K =
      1 + 3 * Polynomial.X + 3 * Polynomial.X ^ 2 := by
    have hc0 : (TauCeti.zetaPolynomial (ZMod 3) K).coeff 0 = 1 :=
      TauCeti.coeff_zero_zetaPolynomial hK
    have hc1 : (TauCeti.zetaPolynomial (ZMod 3) K).coeff 1 = 3 := by
      rw [TauCeti.coeff_one_zetaPolynomial hK hD₁,
        effectiveDivisorCount_one_eq_rationalPlaceCount hK,
        show rationalPlaceCount (ZMod 3) K = closedPointCount (ZMod 3) K 1 from
          Nat.card_congr (Equiv.refl _), hcp1, Nat.card_zmod]
      norm_num
    have hc2 : (TauCeti.zetaPolynomial (ZMod 3) K).coeff 2 = 3 := by
      have h2 := TauCeti.coeff_two_mul_genus_zetaPolynomial hK hD₁
      rw [hg1, mul_one, Nat.card_zmod] at h2
      simpa using h2
    have hdeg_le : (TauCeti.zetaPolynomial (ZMod 3) K).natDegree ≤ 2 := by
      rw [TauCeti.natDegree_zetaPolynomial hK hD₁, hg1]
    rw [AddMonoidAlgebra.ext_iff, DFunLike.ext_iff]
    intro i
    rcases i with _ | _ | _ | k
    · simp [hc0]
    · simp [hc1, Polynomial.coeff_one, Polynomial.coeff_X]
    · simp [hc2, Polynomial.coeff_one, Polynomial.coeff_X]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  have hcls7 : Divisor.classNumber hK = 7 := by
    have hev := TauCeti.eval_one_zetaPolynomial hK hD₁
    rw [hzeta_eq] at hev
    norm_num at hev
    exact_mod_cast hev.symm
  -- Step 4: Evaluate `L_Kr(1, D) = 7/3` and `L_poly(u, χ_D) = 1 - 3 u + 3 u²`.
  have hram := ramified_classNumber_formula_of_sq_eq zmod3_odd_card hD hodd hgen hy hK
  have hcl_O7 : Nat.card (ClassGroup (integralClosure
      (Algebra.adjoin (ZMod 3) {algebraMap (RatFunc (ZMod 3)) K RatFunc.X}) K)) = 7 := by
    rw [Divisor.card_classGroup_eq_classNumber_of_ramified_sq_eq zmod3_two_ne_zero hD hdeg hodd
      hgen hy hK, hcls7]
  have hLval : Polynomial.quadKroneckerL D 1 = (7 : ℂ) / 3 := by
    have h1 := hram.1
    rw [hcls7, hdegD, Nat.card_zmod] at h1
    norm_num at h1
    linear_combination -h1 / 3
  have hsign : Polynomial.quadRecipSign D = -1 := by
    rw [Polynomial.quadRecipSign_def, ite_eq_left ⟨zmod3_odd_card, hD.ne_zero⟩,
      Nat.card_zmod, hdegD, hlc]
    split_ifs with heq
    · exact absurd heq (by decide)
    · rfl
  have hdirL : Polynomial.dirichletCharLPoly (Polynomial.quadDirichletChar D) =
      1 - 3 * Polynomial.X + 3 * Polynomial.X ^ 2 := by
    have h := zetaPolynomial_eq_of_ramified_sq_eq zmod3_odd_card hD hodd hgen hy
    rw [Polynomial.quadKroneckerLPoly_eq_comp_dirichletCharLPoly zmod3_odd_card hD.ne_zero, hsign,
      hzeta_eq] at h
    have hcomp := congrArg (fun p : Polynomial ℂ ↦ p.comp (-Polynomial.X)) h.symm
    have harg : (Polynomial.C (-1 : ℂ) * Polynomial.X).comp (-Polynomial.X) = Polynomial.X := by
      simp [Polynomial.X_comp]
    rw [Polynomial.comp_assoc, harg, Polynomial.comp_X] at hcomp
    rw [hcomp]
    simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_ofNat,
      Polynomial.map_X, Polynomial.map_pow, Polynomial.add_comp, Polynomial.one_comp,
      Polynomial.mul_comp, Polynomial.ofNat_comp, Polynomial.X_comp, Polynomial.pow_comp,
      neg_sq, mul_neg]
    ring
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, hK, y, hgen, hy, hg1,
    hcp1, hzeta_eq, hcls7, hcl_O7, hLval, hdirL⟩

end Witnesses

end FunctionField

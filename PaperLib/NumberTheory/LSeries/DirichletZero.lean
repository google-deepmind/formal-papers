module

public import PaperLib.NumberTheory.LSeries.HurwitzDirichlet
public import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli
public import TauCeti.NumberTheory.NumberField.Quadratic.DedekindZeta

import PaperLib.NumberTheory.DirichletCharacter.RealPrimitive
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Cotangent
import TauCeti.NumberTheory.DirichletCharacter.LValues
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Special Values of Dirichlet $L$-Functions at Zero and Class Numbers

This module evaluates Dirichlet $L$-functions `DirichletCharacter.LFunction` at $s = 0$ and
derives the imaginary quadratic analytic class number formula at $s = 0$:

1. **Functional-equation bridge at $s = 0$**: for a primitive odd complex Dirichlet character
   $\chi$ modulo $N$, applying the primitive functional equation at $s = 1$ with
   $\Gamma_{\mathbb{R}}(1) = 1$ and $\Gamma_{\mathbb{R}}(2) = \pi^{-1}$ expresses $L(0, \chi)$
   in terms of $L(1, \chi^{-1})$, $\tau(\chi)$, and the root number $\varepsilon(\chi)$.
2. **Exact value at $s = 0$ via generalized Bernoulli numbers**: combining the cotangent
   evaluation of $L(1, \chi^{-1})$ with $\tau(\chi)\,\tau(\chi^{-1}) = -N$ yields
   `L(0, χ) = -B_{1, χ}` for primitive odd characters, extending to all primitive characters
   (including $\zeta(0) = -1/2 = -B_{1, 1}$ at $N = 1$ and $L(0, \chi) = 0$ for even characters
   of level $N \ne 1$).
3. **Real primitive odd characters**: using $\varepsilon(\chi) = 1$ for primitive quadratic
   characters, $L(0, \chi) = (\sqrt{N} / \pi)\,L(1, \chi)$.
4. **Imaginary quadratic class number formula at $s = 0$**: for an imaginary quadratic field $K$
   with quadratic character $\chi_K$, rewriting the analytic class number formula at $s = 1$
   gives $h_K = (w_K / 2)\,L(0, \chi_K)$, specializing to $3\,L(0, \chi_{-3})$ for $D = -3$,
   $2\,L(0, \chi_{-4})$ for $D = -4$, and $L(0, \chi_D)$ otherwise, together with the integer
   character-sum identity $|D|\,h_K = -\sum_{a \bmod |D|} \chi_D(a)\,a$ for $D \ne -3, -4$.
5. **Positive and sharpness witnesses**: exact evaluation $L(0, \chi_{-3}) = 1/3 \ne 0$ for
   `DirichletCharacter.oddCharModThree`, $L(0, 1_1) = -1/2$ at level $1$, $L(0, 1_p) = 0$ for
   prime modulus $p$, and $L(0, \psi) = 0$ for the imprimitive odd lift of $\chi_{-3}$ to level
   $21$.

## Main declarations

* `DirichletCharacter.LFunction_zero_eq_mul_LFunction_one_inv_of_odd`,
  `DirichletCharacter.LFunction_zero_eq_gaussSum_mul_LFunction_one_inv_of_odd`
* `DirichletCharacter.LFunction_zero_eq_neg_generalizedBernoulli_one`,
  `DirichletCharacter.LFunction_zero_eq_neg_div_sum_of_odd`,
  `DirichletCharacter.LFunction_zero_ne_zero_of_isPrimitive_of_odd`
* `DirichletCharacter.LFunction_zero_eq_zero_of_even_ne_one`,
  `DirichletCharacter.LFunction_zero_eq_zero_of_even_of_ne_one_level`,
  `DirichletCharacter.LFunction_zero_eq_ite_of_even`,
  `DirichletCharacter.LFunction_zero_eq_neg_generalizedBernoulli_one_of_isPrimitive`
* `DirichletCharacter.LFunction_zero_eq_mul_LFunction_one_of_isQuadratic_of_odd`,
  `DirichletCharacter.LFunction_one_eq_mul_LFunction_zero_of_isQuadratic_of_odd`,
  `DirichletCharacter.LFunction_one_eq_neg_mul_generalizedBernoulli_one_of_isQuadratic_of_odd`
* `NumberField.classNumber_eq_card_units_mul_LFunction_zero`,
  `NumberField.classNumber_eq_LFunction_zero_of_isTotallyComplex_of_discr_eq_neg_three`,
  `NumberField.classNumber_eq_LFunction_zero_of_isTotallyComplex_of_discr_eq_neg_four`,
  `NumberField.classNumber_eq_LFunction_zero_of_isTotallyComplex_of_discr_ne`,
  `NumberField.classNumber_eq_neg_card_units_mul_generalizedBernoulli_one`,
  `NumberField.classNumber_eq_neg_generalizedBernoulli_one_of_isTotallyComplex_of_discr_ne`,
  `NumberField.natAbs_discr_mul_classNumber_eq_neg_sum`
* `DirichletCharacter.oddCharModThree_LFunction_zero`,
  `DirichletCharacter.oddCharModThree_LFunction_zero_ne_zero`,
  `DirichletCharacter.oddCharModThree_LFunction_one`,
  `DirichletCharacter.LFunction_zero_one_modOne`,
  `DirichletCharacter.LFunction_zero_one_prime`,
  `DirichletCharacter.oddCharModThree_changeLevel_twentyOne_LFunction_zero`

## References

* Elizabeth Athaide, Emma Cardwell, Christina Thompson, *Class Number Formulas for Certain
  Biquadratic Fields*, arXiv:2309.04066 (2023) (source licensed under CC BY 4.0).
-/

public section

open Complex

namespace DirichletCharacter

private lemma cpow_half_natCast_eq_sqrt (N : ℕ) :
    (N : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt N : ℂ) := by
  rw [show (N : ℂ) = ((N : ℝ) : ℂ) by norm_cast,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow (Nat.cast_nonneg N), Real.sqrt_eq_rpow]

private lemma odd_inv_of_odd {N : ℕ} {χ : DirichletCharacter ℂ N} (hodd : χ.Odd) :
    χ⁻¹.Odd := by
  rw [Odd, MulChar.inv_apply_eq_inv', hodd, inv_neg, inv_one]

private lemma ne_one_of_odd {N : ℕ} {χ : DirichletCharacter ℂ N} (hodd : χ.Odd) : χ ≠ 1 :=
  fun h ↦ Odd.not_even χ hodd (h ▸ even_one)

private lemma gammaFactor_two_of_odd {N : ℕ} {χ : DirichletCharacter ℂ N} (hodd : χ.Odd) :
    χ.gammaFactor 1 = (Real.pi : ℂ)⁻¹ := by
  rw [hodd.gammaFactor_def, Complex.Gammaℝ_def, show -(1 + 1 : ℂ) / 2 = -1 by ring,
    show (1 + 1 : ℂ) / 2 = 1 by ring, Complex.Gamma_one, mul_one, Complex.cpow_neg_one]

/-! ### Functional-equation relation and generalized Bernoulli value at `s = 0` -/

/-- For a primitive odd complex Dirichlet character `χ` modulo `N`, the functional equation at
`s = 1` expresses `L(0, χ)` in terms of `χ.rootNumber` and `L(1, χ⁻¹)`. -/
theorem LFunction_zero_eq_mul_LFunction_one_inv_of_odd {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (hodd : χ.Odd) :
    χ.LFunction 0 = (Real.sqrt N : ℂ) * χ.rootNumber / Real.pi * χ⁻¹.LFunction 1 := by
  have hχ1 : χ ≠ 1 := ne_one_of_odd hodd
  have hN1 : N ≠ 1 := fun h1 ↦
    hχ1 (eq_one_iff_conductor_eq_one.mpr (((isPrimitive_def χ).mp hχ).trans h1))
  have hinv_odd : χ⁻¹.Odd := odd_inv_of_odd hodd
  have hγ0 : χ.gammaFactor 0 = 1 := by
    rw [hodd.gammaFactor_def, zero_add, Complex.Gammaℝ_one]
  have hγ1 : χ⁻¹.gammaFactor 1 = (Real.pi : ℂ)⁻¹ := gammaFactor_two_of_odd hinv_odd
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hL1 : χ⁻¹.completedLFunction 1 = (Real.pi : ℂ)⁻¹ * χ⁻¹.LFunction 1 := by
    rw [LFunction_eq_completed_div_gammaFactor χ⁻¹ 1 (Or.inl one_ne_zero), hγ1, div_inv_eq_mul,
      mul_comm (χ⁻¹.completedLFunction 1), inv_mul_cancel_left₀ hpi]
  have hfe := hχ.completedLFunction_one_sub 1
  rw [sub_self, show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num, cpow_half_natCast_eq_sqrt, hL1] at hfe
  rw [LFunction_eq_completed_div_gammaFactor χ 0 (Or.inr hN1), hγ0, div_one, hfe]
  ring

/-- Gauss-sum formulation of the functional equation at `s = 0` for a primitive odd complex
Dirichlet character `χ` modulo `N`: `L(0, χ) = (τ(χ) / (i π)) * L(1, χ⁻¹)`. -/
theorem LFunction_zero_eq_gaussSum_mul_LFunction_one_inv_of_odd {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (hodd : χ.Odd) :
    χ.LFunction 0 = gaussSum χ ZMod.stdAddChar / (Complex.I * Real.pi) * χ⁻¹.LFunction 1 := by
  classical
  have hN0 : (Real.sqrt N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))).ne'
  have hroot : χ.rootNumber =
      gaussSum χ ZMod.stdAddChar / Complex.I / (Real.sqrt N : ℂ) := by
    rw [rootNumber, ite_eq_right (Odd.not_even χ hodd), pow_one, cpow_half_natCast_eq_sqrt]
  rw [LFunction_zero_eq_mul_LFunction_one_inv_of_odd hχ hodd, hroot]
  field_simp [hN0]

/-- **Special value at `s = 0` for primitive odd Dirichlet characters**: for any primitive odd
complex Dirichlet character `χ` modulo `N`, `L(0, χ) = -B_{1, χ}`. -/
theorem LFunction_zero_eq_neg_generalizedBernoulli_one {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (hodd : χ.Odd) :
    χ.LFunction 0 = -χ.generalizedBernoulli 1 := by
  have hχ1 : χ ≠ 1 := ne_one_of_odd hodd
  have hinv_odd : χ⁻¹.Odd := odd_inv_of_odd hodd
  have hL := two_mul_LFunction_one_eq_sum_mul_cot χ⁻¹ hinv_odd
  have hsum := hχ.sum_inv_mul_pi_mul_cot (dvd_refl N) hχ1
  simp only [ZMod.natCast_zmod_val] at hsum
  simp_rw [div_mul_eq_mul_div] at hL
  rw [← Finset.sum_div, hsum] at hL
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hL1 : χ⁻¹.LFunction 1 =
      (Real.pi : ℂ) * Complex.I / N * gaussSum χ⁻¹ ZMod.stdAddChar *
        χ.generalizedBernoulli 1 := by
    rw [mul_div_cancel_left₀ _ hN0] at hL
    linear_combination (hL / 2)
  have hprod := gaussSum_mul_gaussSum_inv_eq_neg_one_mul_card_of_isPrimitive hχ
    (ZMod.isPrimitive_stdAddChar N)
  rw [hodd, ZMod.card] at hprod
  rw [LFunction_zero_eq_gaussSum_mul_LFunction_one_inv_of_odd hχ hodd, hL1]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  calc
    gaussSum χ ZMod.stdAddChar / (Complex.I * Real.pi) *
        ((Real.pi : ℂ) * Complex.I / N * gaussSum χ⁻¹ ZMod.stdAddChar *
          χ.generalizedBernoulli 1)
        = (gaussSum χ ZMod.stdAddChar * gaussSum χ⁻¹ ZMod.stdAddChar) / N *
            χ.generalizedBernoulli 1 := by field_simp [hpi, hN0, Complex.I_ne_zero]
    _ = (-1 * (N : ℂ)) / N * χ.generalizedBernoulli 1 := by rw [hprod]
    _ = -χ.generalizedBernoulli 1 := by field_simp [hN0]

/-- Explicit residue-sum formula at `s = 0` for a primitive odd complex Dirichlet character `χ`
modulo `N`: `L(0, χ) = -(∑ a : ZMod N, χ a * a.val) / N`. -/
theorem LFunction_zero_eq_neg_div_sum_of_odd {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (hodd : χ.Odd) :
    χ.LFunction 0 = -(∑ a : ZMod N, χ a * (a.val : ℂ)) / N := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [LFunction_zero_eq_neg_generalizedBernoulli_one hχ hodd,
    ← natCast_mul_generalizedBernoulli_one_of_ne_one (ne_one_of_odd hodd)]
  field_simp [hN0]

/-- Every primitive odd complex Dirichlet character has nonvanishing `L(0, χ)`. -/
theorem LFunction_zero_ne_zero_of_isPrimitive_of_odd {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (hodd : χ.Odd) :
    χ.LFunction 0 ≠ 0 := by
  rw [LFunction_zero_eq_neg_generalizedBernoulli_one hχ hodd, neg_ne_zero]
  exact χ.generalizedBernoulli_one_ne_zero hχ hodd

/-! ### Even characters and unified primitive formula at `s = 0` -/

/-- **Trivial zero at `s = 0` for primitive even nonprincipal characters**: if `χ` is primitive,
even, and nonprincipal, then `L(0, χ) = 0`. -/
theorem LFunction_zero_eq_zero_of_even_ne_one {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (heven : χ.Even) (hne : χ ≠ 1) :
    χ.LFunction 0 = 0 := by
  have hN : N ≠ 1 := fun h1 ↦
    hne (eq_one_iff_conductor_eq_one.mpr (((isPrimitive_def χ).mp hχ).trans h1))
  rw [LFunction_eq_completed_div_gammaFactor χ 0 (Or.inr hN), heven.gammaFactor_def 0,
    Complex.Gammaℝ_def, zero_div, Complex.Gamma_zero, mul_zero, div_zero]

/-- Any even Dirichlet character of level `N ≠ 1` (not necessarily primitive or nonprincipal)
satisfies `L(0, χ) = 0`. -/
theorem LFunction_zero_eq_zero_of_even_of_ne_one_level {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (heven : χ.Even) (hN : N ≠ 1) :
    χ.LFunction 0 = 0 := by
  rw [LFunction_eq_completed_div_gammaFactor χ 0 (Or.inr hN), heven.gammaFactor_def 0,
    Complex.Gammaℝ_def, zero_div, Complex.Gamma_zero, mul_zero, div_zero]

/-- Complete evaluation at `s = 0` for any even Dirichlet character: `L(0, χ)` equals `-1 / 2`
at level `1` and `0` at every level `N ≠ 1`. -/
theorem LFunction_zero_eq_ite_of_even {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (heven : χ.Even) :
    χ.LFunction 0 = if N = 1 then -1 / 2 else 0 := by
  split_ifs with hN
  · subst hN
    rw [LFunction_modOne_eq, riemannZeta_zero]
  · exact LFunction_zero_eq_zero_of_even_of_ne_one_level heven hN

/-- Unified generalized-Bernoulli evaluation at `s = 0`: every primitive complex Dirichlet
character `χ` (odd, even nonprincipal, or trivial modulo `1`) satisfies `L(0, χ) = -B_{1, χ}`. -/
theorem LFunction_zero_eq_neg_generalizedBernoulli_one_of_isPrimitive {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) :
    χ.LFunction 0 = -χ.generalizedBernoulli 1 := by
  by_cases hne : χ = 1
  · subst hne
    have hN1 : N = 1 := by
      simpa only [conductor_one] using ((isPrimitive_def (1 : DirichletCharacter ℂ N)).mp hχ).symm
    subst hN1
    rw [LFunction_modOne_eq, riemannZeta_zero, generalizedBernoulli_modOne, bernoulli'_one]
    norm_num
  · rcases χ.even_or_odd with heven | hodd
    · have hN1 : N ≠ 1 := fun h1 ↦ hne (χ.level_one' h1)
      have hneg1 : χ (-1) = -(-1 : ℂ) ^ 1 := by
        rw [DirichletCharacter.Even] at heven
        rw [heven]
        norm_num
      have hB : χ.generalizedBernoulli 1 = 0 :=
        generalizedBernoulli_eq_zero_of_apply_neg_one_eq_neg (Or.inr hN1) hneg1
      rw [LFunction_zero_eq_zero_of_even_ne_one hχ heven hne, hB, neg_zero]
    · exact LFunction_zero_eq_neg_generalizedBernoulli_one hχ hodd

/-! ### Quadratic odd characters: relation between `L(0, χ)` and `L(1, χ)` -/

/-- **Functional-equation relation at `s = 0` and `s = 1` for real primitive odd characters**:
for a primitive quadratic odd complex character `χ` modulo `N`,
`L(0, χ) = (√N / π) * L(1, χ)`. -/
theorem LFunction_zero_eq_mul_LFunction_one_of_isQuadratic_of_odd {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (hquad : χ.IsQuadratic)
    (hodd : χ.Odd) :
    χ.LFunction 0 = (Real.sqrt N : ℂ) / Real.pi * χ.LFunction 1 := by
  rw [LFunction_zero_eq_mul_LFunction_one_inv_of_odd hprim hodd,
    rootNumber_eq_one_of_isQuadratic_of_isPrimitive hprim hquad, hquad.inv, mul_one]

/-- Inverse relation expressing `L(1, χ)` in terms of `L(0, χ)` for a primitive quadratic odd
complex Dirichlet character `χ` modulo `N`. -/
theorem LFunction_one_eq_mul_LFunction_zero_of_isQuadratic_of_odd {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (hquad : χ.IsQuadratic)
    (hodd : χ.Odd) :
    χ.LFunction 1 = Real.pi / (Real.sqrt N : ℂ) * χ.LFunction 0 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsq : (Real.sqrt N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))).ne'
  rw [LFunction_zero_eq_mul_LFunction_one_of_isQuadratic_of_odd hprim hquad hodd]
  field_simp [hpi, hsq]

/-- Value of `L(1, χ)` in terms of `B_{1, χ}` for a primitive quadratic odd complex Dirichlet
character `χ` modulo `N`. -/
theorem LFunction_one_eq_neg_mul_generalizedBernoulli_one_of_isQuadratic_of_odd {N : ℕ}
    [NeZero N] {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (hquad : χ.IsQuadratic)
    (hodd : χ.Odd) :
    χ.LFunction 1 = -(Real.pi / (Real.sqrt N : ℂ)) * χ.generalizedBernoulli 1 := by
  rw [LFunction_one_eq_mul_LFunction_zero_of_isQuadratic_of_odd hprim hquad hodd,
    LFunction_zero_eq_neg_generalizedBernoulli_one hprim hodd]
  ring

end DirichletCharacter

/-! ### Imaginary quadratic class number formula at `s = 0` -/

section ClassNumberZeroSection

open IsDedekindDomain Module NumberField.InfinitePlace TauCeti.Multiquadratic TauCeti.NumberField
open scoped NumberField Real

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

private lemma odd_fundamentalDiscriminantCharCast_of_isTotallyComplex (hK : finrank ℚ K = 2)
    [IsTotallyComplex K] :
    DirichletCharacter.Odd ((fundamentalDiscriminantChar (discr K)
      (@QuadraticField.isFundamentalDiscr_discr K _ _ ⟨hK⟩)).ringHomComp (Int.castRingHom ℂ) :
      DirichletCharacter ℂ (discr K).natAbs) := by
  have hc : nrComplexPlaces K = 1 :=
    InfinitePlace.nrComplexPlaces_eq_one_of_finrank_eq_two hK
  have hs : (discr K).sign = -1 := by
    rw [sign_discr K, hc, pow_one]
  change ((fundamentalDiscriminantChar (discr K)
    (@QuadraticField.isFundamentalDiscr_discr K _ _ ⟨hK⟩)).ringHomComp
    (Int.castRingHom ℂ)) (-1) = -1
  rw [MulChar.ringHomComp_apply, Int.coe_castRingHom, fundamentalDiscriminantChar_neg_one, hs]
  norm_num

private lemma isPrimitive_fundamentalDiscriminantCharCast_complex (hK : finrank ℚ K = 2) :
    DirichletCharacter.IsPrimitive ((fundamentalDiscriminantChar (discr K)
      (@QuadraticField.isFundamentalDiscr_discr K _ _ ⟨hK⟩)).ringHomComp (Int.castRingHom ℂ) :
      DirichletCharacter ℂ (discr K).natAbs) :=
  (DirichletCharacter.isPrimitive_ringHomComp_iff
    (fundamentalDiscriminantChar (discr K) (@QuadraticField.isFundamentalDiscr_discr K _ _ ⟨hK⟩))
    (Int.castRingHom ℂ) Int.cast_injective).mpr
    (isPrimitive_fundamentalDiscriminantChar
      (@QuadraticField.isFundamentalDiscr_discr K _ _ ⟨hK⟩))

private lemma isQuadratic_fundamentalDiscriminantCharCast_complex (hK : finrank ℚ K = 2) :
    ((fundamentalDiscriminantChar (discr K)
      (@QuadraticField.isFundamentalDiscr_discr K _ _ ⟨hK⟩)).ringHomComp
      (Int.castRingHom ℂ) : DirichletCharacter ℂ (discr K).natAbs).IsQuadratic :=
  (fundamentalDiscriminantChar_isQuadratic
    (@QuadraticField.isFundamentalDiscr_discr K _ _ ⟨hK⟩)).comp _

private lemma sqrt_natAbs_discr_eq :
    (Real.sqrt ((discr K).natAbs : ℝ) : ℂ) = (√|(discr K : ℝ)| : ℂ) := by
  rw [show ((discr K).natAbs : ℝ) = |(discr K : ℝ)| by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]]

private lemma LFunction_zero_fundamentalDiscriminantChar_eq (hK : finrank ℚ K = 2)
    [IsTotallyComplex K] :
    DirichletCharacter.LFunction
      ((fundamentalDiscriminantChar (discr K)
        (@QuadraticField.isFundamentalDiscr_discr K _ _ ⟨hK⟩)).ringHomComp
        (Int.castRingHom ℂ)) 0 =
      (√|(discr K : ℝ)| : ℂ) / π * DirichletCharacter.LFunction
        ((fundamentalDiscriminantChar (discr K)
          (@QuadraticField.isFundamentalDiscr_discr K _ _ ⟨hK⟩)).ringHomComp
          (Int.castRingHom ℂ)) 1 := by
  have hL0 := DirichletCharacter.LFunction_zero_eq_mul_LFunction_one_of_isQuadratic_of_odd
    (isPrimitive_fundamentalDiscriminantCharCast_complex hK)
    (isQuadratic_fundamentalDiscriminantCharCast_complex hK)
    (odd_fundamentalDiscriminantCharCast_of_isTotallyComplex hK)
  rwa [sqrt_natAbs_discr_eq] at hL0

/-- **The analytic class number formula at `s = 0` for an imaginary quadratic field**: if `K`
is imaginary quadratic with quadratic character `χ_K`, then `h_K = (w_K / 2) * L(0, χ_K)`, where
`w_K = Nat.card (𝓞 K)ˣ` is the number of roots of unity in `K`. -/
theorem classNumber_eq_card_units_mul_LFunction_zero (hK : finrank ℚ K = 2)
    [IsTotallyComplex K] :
    (classNumber K : ℂ) = Nat.card (𝓞 K)ˣ * DirichletCharacter.LFunction
      ((fundamentalDiscriminantChar (discr K)
        (@QuadraticField.isFundamentalDiscr_discr K _ _ ⟨hK⟩)).ringHomComp
        (Int.castRingHom ℂ)) 0 / 2 := by
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [LFunction_zero_fundamentalDiscriminantChar_eq hK,
    TauCeti.NumberField.classNumber_eq_card_units_mul_LFunction_one hK]
  field_simp [hpi]

/-- **Class number formula at `s = 0` for `D = -3`**: an imaginary quadratic field of
discriminant `-3` satisfies `h_K = 3 * L(0, χ_{-3})`. -/
theorem classNumber_eq_LFunction_zero_of_isTotallyComplex_of_discr_eq_neg_three
    (hK : finrank ℚ K = 2) [IsTotallyComplex K] (h3 : discr K = -3) :
    (classNumber K : ℂ) = 3 * DirichletCharacter.LFunction
      ((fundamentalDiscriminantChar (discr K)
        (@QuadraticField.isFundamentalDiscr_discr K _ _ ⟨hK⟩)).ringHomComp
        (Int.castRingHom ℂ)) 0 := by
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsqrt : (√|(discr K : ℝ)| : ℝ) = √3 := by rw [h3]; norm_num
  rw [LFunction_zero_fundamentalDiscriminantChar_eq hK,
    TauCeti.NumberField.classNumber_eq_LFunction_one_of_discr_eq_neg_three hK h3, hsqrt]
  field_simp [hpi]

/-- **Class number formula at `s = 0` for `D = -4`**: an imaginary quadratic field of
discriminant `-4` satisfies `h_K = 2 * L(0, χ_{-4})`. -/
theorem classNumber_eq_LFunction_zero_of_isTotallyComplex_of_discr_eq_neg_four
    (hK : finrank ℚ K = 2) [IsTotallyComplex K] (h4 : discr K = -4) :
    (classNumber K : ℂ) = 2 * DirichletCharacter.LFunction
      ((fundamentalDiscriminantChar (discr K)
        (@QuadraticField.isFundamentalDiscr_discr K _ _ ⟨hK⟩)).ringHomComp
        (Int.castRingHom ℂ)) 0 := by
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsqrt : (√|(discr K : ℝ)| : ℝ) = 2 := by
    rw [h4, show |((-4 : ℤ) : ℝ)| = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [LFunction_zero_fundamentalDiscriminantChar_eq hK,
    TauCeti.NumberField.classNumber_eq_LFunction_one_of_discr_eq_neg_four hK h4, hsqrt]
  push_cast
  field_simp [hpi]
  ring

/-- **Class number formula at `s = 0` away from `D = -3, -4`**: an imaginary quadratic field
of discriminant `D ∉ {-3, -4}` satisfies `h_K = L(0, χ_D)`. -/
theorem classNumber_eq_LFunction_zero_of_isTotallyComplex_of_discr_ne
    (hK : finrank ℚ K = 2) [IsTotallyComplex K]
    (h3 : discr K ≠ -3) (h4 : discr K ≠ -4) :
    (classNumber K : ℂ) = DirichletCharacter.LFunction
      ((fundamentalDiscriminantChar (discr K)
        (@QuadraticField.isFundamentalDiscr_discr K _ _ ⟨hK⟩)).ringHomComp
        (Int.castRingHom ℂ)) 0 := by
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [LFunction_zero_fundamentalDiscriminantChar_eq hK,
    TauCeti.NumberField.classNumber_eq_LFunction_one_of_discr_ne hK h3 h4]
  field_simp [hpi]

/-- Generalized-Bernoulli form of the general imaginary quadratic class number formula:
`h_K = -(w_K / 2) * B_{1, χ_K}`, where `w_K = Nat.card (𝓞 K)ˣ`. -/
theorem classNumber_eq_neg_card_units_mul_generalizedBernoulli_one (hK : finrank ℚ K = 2)
    [IsTotallyComplex K] :
    (classNumber K : ℂ) = -(Nat.card (𝓞 K)ˣ : ℂ) *
      DirichletCharacter.generalizedBernoulli
        ((fundamentalDiscriminantChar (discr K)
          (@QuadraticField.isFundamentalDiscr_discr K _ _ ⟨hK⟩)).ringHomComp
          (Int.castRingHom ℂ)) 1 / 2 := by
  rw [classNumber_eq_card_units_mul_LFunction_zero hK,
    DirichletCharacter.LFunction_zero_eq_neg_generalizedBernoulli_one
      (isPrimitive_fundamentalDiscriminantCharCast_complex hK)
      (odd_fundamentalDiscriminantCharCast_of_isTotallyComplex hK)]
  ring

/-- Generalized-Bernoulli form of the imaginary quadratic class number formula for `D ≠ -3, -4`:
`h_K = -B_{1, χ_D}`. -/
theorem classNumber_eq_neg_generalizedBernoulli_one_of_isTotallyComplex_of_discr_ne
    (hK : finrank ℚ K = 2) [IsTotallyComplex K]
    (h3 : discr K ≠ -3) (h4 : discr K ≠ -4) :
    (classNumber K : ℂ) = -DirichletCharacter.generalizedBernoulli
      ((fundamentalDiscriminantChar (discr K)
        (@QuadraticField.isFundamentalDiscr_discr K _ _ ⟨hK⟩)).ringHomComp
        (Int.castRingHom ℂ)) 1 := by
  rw [classNumber_eq_LFunction_zero_of_isTotallyComplex_of_discr_ne hK h3 h4,
    DirichletCharacter.LFunction_zero_eq_neg_generalizedBernoulli_one
      (isPrimitive_fundamentalDiscriminantCharCast_complex hK)
      (odd_fundamentalDiscriminantCharCast_of_isTotallyComplex hK)]

/-- Exact integer class number formula for an imaginary quadratic field of discriminant
`D ≠ -3, -4`: `|D| * h_K = -∑ a : ZMod |D|, χ_D(a) * a`. -/
theorem natAbs_discr_mul_classNumber_eq_neg_sum (hK : finrank ℚ K = 2) [IsTotallyComplex K]
    (h3 : discr K ≠ -3) (h4 : discr K ≠ -4) :
    ((discr K).natAbs : ℤ) * (classNumber K : ℤ) =
      -∑ a : ZMod (discr K).natAbs,
        fundamentalDiscriminantChar (discr K)
          (@QuadraticField.isFundamentalDiscr_discr K _ _ ⟨hK⟩) a * (a.val : ℤ) := by
  apply Int.cast_injective (α := ℂ)
  have hL0 := DirichletCharacter.LFunction_zero_eq_neg_div_sum_of_odd
    (isPrimitive_fundamentalDiscriminantCharCast_complex hK)
    (odd_fundamentalDiscriminantCharCast_of_isTotallyComplex hK)
  have hD0 : (((discr K).natAbs : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hmul : (((discr K).natAbs : ℕ) : ℂ) *
      (classNumber K : ℂ) =
      -∑ a : ZMod (discr K).natAbs,
        ((fundamentalDiscriminantChar (discr K)
          (@QuadraticField.isFundamentalDiscr_discr K _ _ ⟨hK⟩)).ringHomComp
          (Int.castRingHom ℂ)) a * (a.val : ℂ) := by
    rw [classNumber_eq_LFunction_zero_of_isTotallyComplex_of_discr_ne hK h3 h4, hL0]
    field_simp [hD0]
  simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_neg, Int.cast_sum,
    MulChar.ringHomComp_apply, Int.coe_castRingHom] using hmul

end NumberField

end ClassNumberZeroSection

/-! ### Positive and sharpness witnesses -/

namespace DirichletCharacter

/-- Exact special value at `s = 0` for the primitive odd character `oddCharModThree` modulo `3`:
`L(0, χ_{-3}) = 1 / 3`. -/
theorem oddCharModThree_LFunction_zero : oddCharModThree.LFunction 0 = 1 / 3 := by
  have hsum : ∑ a : ZMod 3, oddCharModThree a * (a.val : ℂ) = -1 := by
    change ∑ a : Fin 3, oddCharModThree a * (a.val : ℂ) = -1
    rw [Fin.sum_univ_three]
    change oddCharModThree 0 * ((0 : ℕ) : ℂ) + oddCharModThree 1 * ((1 : ℕ) : ℂ) +
      oddCharModThree 2 * ((2 : ℕ) : ℂ) = -1
    rw [oddCharModThree.map_zero' (by decide), MulChar.map_one, oddCharModThree_two]
    norm_num
  rw [LFunction_zero_eq_neg_div_sum_of_odd isPrimitive_oddCharModThree odd_oddCharModThree, hsum]
  norm_num

/-- Nonvanishing witness at `s = 0`: `L(0, oddCharModThree) ≠ 0`. -/
theorem oddCharModThree_LFunction_zero_ne_zero : oddCharModThree.LFunction 0 ≠ 0 := by
  rw [oddCharModThree_LFunction_zero]
  norm_num

/-- Exact special value at `s = 1` for `oddCharModThree`: `L(1, χ_{-3}) = π / (3 √3)`. -/
theorem oddCharModThree_LFunction_one :
    oddCharModThree.LFunction 1 = Real.pi / (3 * Real.sqrt 3) := by
  rw [LFunction_one_eq_mul_LFunction_zero_of_isQuadratic_of_odd isPrimitive_oddCharModThree
    isQuadratic_oddCharModThree odd_oddCharModThree, oddCharModThree_LFunction_zero]
  norm_num
  ring

/-- Sharpness witness for `LFunction_zero_eq_zero_of_even_ne_one`: the trivial character modulo
`1` is primitive and even, yet `L(0, (1 : DirichletCharacter ℂ 1)) = -1 / 2 ≠ 0` (matching
`-B_{1, 1} = -1 / 2`). -/
theorem LFunction_zero_one_modOne :
    (1 : DirichletCharacter ℂ 1).IsPrimitive ∧
      (1 : DirichletCharacter ℂ 1).Even ∧
      (1 : DirichletCharacter ℂ 1).LFunction 0 = -1 / 2 ∧
      (1 : DirichletCharacter ℂ 1).LFunction 0 ≠ 0 ∧
      (1 : DirichletCharacter ℂ 1).LFunction 0 =
        -(1 : DirichletCharacter ℂ 1).generalizedBernoulli 1 := by
  refine ⟨isPrimitive_one_level_one, even_one, ?_, ?_, ?_⟩
  · rw [LFunction_modOne_eq, riemannZeta_zero]
  · rw [LFunction_modOne_eq, riemannZeta_zero]
    norm_num
  · exact LFunction_zero_eq_neg_generalizedBernoulli_one_of_isPrimitive isPrimitive_one_level_one

/-- Prime-modulus witness: for every prime `p`, the principal character modulo `p` vanishes at
`s = 0` (`L(0, 1_p) = 0`), illustrating that `LFunction_zero_eq_zero_of_even_of_ne_one_level`
requires neither primitivity nor nonprincipality. -/
theorem LFunction_zero_one_prime (p : ℕ) [hp : Fact p.Prime] :
    (1 : DirichletCharacter ℂ p).LFunction 0 = 0 :=
  have : NeZero p := ⟨hp.out.ne_zero⟩
  LFunction_zero_eq_zero_of_even_of_ne_one_level even_one hp.out.ne_one

/-- Sharpness witness for `LFunction_zero_ne_zero_of_isPrimitive_of_odd`: lifting
`oddCharModThree` to modulus `21 = 3 * 7` produces an imprimitive odd character `ψ` modulo `21`
whose Euler factor at `7 ≡ 1 (mod 3)` vanishes at `s = 0`, forcing `L(0, ψ) = 0`. -/
theorem oddCharModThree_changeLevel_twentyOne_LFunction_zero :
    let ψ : DirichletCharacter ℂ 21 := oddCharModThree.changeLevel (by decide : 3 ∣ 21)
    ψ.Odd ∧ ¬ ψ.IsPrimitive ∧ ψ.LFunction 0 = 0 := by
  intro ψ
  have hne : oddCharModThree ≠ 1 := oddCharModThree_ne_one
  have hodd : ψ.Odd := by
    rw [Odd, show (-1 : ZMod 21) = ((-1 : ℤ) : ZMod 21) by rfl,
      changeLevel_eq_cast_of_dvd' oddCharModThree (by decide : 3 ∣ 21) isCoprime_one_left.neg_left]
    exact odd_oddCharModThree
  have hprim : ¬ ψ.IsPrimitive := by
    intro hp
    have hcond := (isPrimitive_def ψ).mp hp
    rw [show ψ = oddCharModThree.changeLevel (by decide : 3 ∣ 21) from rfl,
      conductor_changeLevel,
      (isPrimitive_def oddCharModThree).mp isPrimitive_oddCharModThree] at hcond
    exact absurd hcond (by decide)
  refine ⟨hodd, hprim, ?_⟩
  rw [show ψ = oddCharModThree.changeLevel (by decide : 3 ∣ 21) from rfl,
    LFunction_changeLevel (by decide : 3 ∣ 21) oddCharModThree (.inl hne)]
  have h7 : (7 : ℕ) ∈ (21 : ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_seven, by decide, by decide⟩
  have hfac : 1 - oddCharModThree (7 : ZMod 3) * (7 : ℂ) ^ (-(0 : ℂ)) = 0 := by
    rw [neg_zero, Complex.cpow_zero, mul_one, show (7 : ZMod 3) = 1 by decide, map_one, sub_self]
  rw [Finset.prod_eq_zero h7 hfac, mul_zero]

end DirichletCharacter

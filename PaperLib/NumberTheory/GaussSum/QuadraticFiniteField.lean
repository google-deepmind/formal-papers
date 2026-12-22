module

public import PaperLib.FieldTheory.Finite.QuadraticInvolution
public import PaperLib.NumberTheory.GaussSum.TraceExponentialSum
public import PaperLib.NumberTheory.MulChar.DavenportHasse
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

import PaperLib.NumberTheory.LegendreSymbol.GaussSum
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.RingTheory.Trace.Basic
import TauCeti.NumberTheory.ExponentialSum.Quadratic
import TauCeti.NumberTheory.GaussSum.Basic
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum

/-!
# Prime-Power Quadratic Gauss Sums and Quadratic Polynomial Character Sums

This module develops prime-power quadratic Gauss sums and complete quadratic polynomial additive
character sums over finite fields in both odd and even characteristic (following Lidl–Niederreiter,
*Finite Fields*, Chapter 5, Theorems 5.15 and 5.33 and Corollary 5.35), bridging the finite-field
additive, trace, norm, and multiplicative-character APIs:

1. **Trace-character and norm-character bridges**:
   identifies `AddChar.FiniteField.stdAddChar F` with `FiniteField.traceAddChar p F` when
   `[CharP F p]` (`AddChar.FiniteField.stdAddChar_eq_traceAddChar`), shows that
   `AddChar.traceLift` preserves the canonical additive character across any finite-field extension
   `E / K` (`AddChar.FiniteField.traceLift_stdAddChar`), and proves via Euler's criterion and
   `FiniteField.algebraMap_norm_eq_pow` that `MulChar.normLift` preserves the quadratic character
   (`MulChar.normLift_quadraticChar`).
2. **Prime-power quadratic Gauss sum evaluation**:
   combines the Davenport–Hasse relation (`MulChar.gaussSum_normLift_traceLift`) with the
   prime-field evaluation (`ZMod.gaussSum_quadraticChar_stdAddChar_eq_quadGaussSum` and
   `ZMod.quadGaussSum_one_of_odd_eq_I_pow`) to evaluate
   `gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) (stdAddChar F)` explicitly over
   any finite field `F` of odd characteristic `p` and order `q = p ^ e`, including both
   congruence branches `p % 4 = 1` and `p % 4 = 3` and the exact square identities.
3. **Quadratic polynomial additive character sums**:
   in odd characteristic, completing the square and evaluating the quadratic exponential sum
   (`TauCeti.quadraticExpSum_eq_quadraticChar_mul_gaussSum` and
   `TauCeti.quadraticExpSum_one_eq_gaussSum`) evaluates
   `∑ c : F, φ (a₂ * c ^ 2 + a₁ * c + a₀)` for any primitive additive character `φ : AddChar F ℂ`
   and `a₂ ≠ 0`, yielding the exact Weil norm `√|F|`. In characteristic `2`, Frobenius invariance
   of `AddChar.FiniteField.stdAddChar F` and orthogonality yield the exact dichotomy for
   `(stdAddChar F).mulShift b (a₂ * c ^ 2 + a₁ * c + a₀)` according to whether
   `a₂ = b * a₁ ^ 2`, together with `Polynomial.expSum` specializations.
4. **Concrete non-vacuity and sharpness witnesses**:
   verifies the evaluations on `ZMod 3`, `ZMod 5`, `GaloisField 3 2`, `GaloisField 5 2`, and
   `GaloisField 2 2`, and provides sharpness counterexamples for `ringChar F ≠ 2`, `a₂ ≠ 0`, and
   `b ≠ 0`.

## Main declarations

* `AddChar.FiniteField.stdAddChar_eq_traceAddChar`,
  `AddChar.FiniteField.stdAddChar_pow_char`, `AddChar.FiniteField.stdAddChar_pow_ringChar`,
  `AddChar.FiniteField.traceLift_stdAddChar`: bridges between `stdAddChar`, `traceAddChar`,
  Frobenius invariance, and `AddChar.traceLift`.
* `MulChar.normLift_quadraticChar`, `MulChar.normLift_quadraticChar_ringHomComp`,
  `MulChar.normLift_quadraticChar_complex`: norm lift compatibility with `quadraticChar`.
* `FiniteField.gaussSum_quadraticChar_stdAddChar`,
  `FiniteField.gaussSum_quadraticChar_stdAddChar_of_module`,
  `FiniteField.gaussSum_quadraticChar_stdAddChar_of_card_eq_pow`,
  `FiniteField.gaussSum_quadraticChar_stdAddChar_of_mod_four_eq_one`,
  `FiniteField.gaussSum_quadraticChar_stdAddChar_of_mod_four_eq_three`,
  `FiniteField.gaussSum_quadraticChar_stdAddChar_sq`,
  `FiniteField.gaussSum_quadraticChar_stdAddChar_sq_of_card_eq_pow`,
  `FiniteField.gaussSum_quadraticChar_sq`: explicit prime-power quadratic Gauss sum formulas and
  their exact squares.
* `FiniteField.sum_addChar_sq_eq_gaussSum`, `FiniteField.sum_addChar_quadratic_of_odd`,
  `FiniteField.sum_addChar_quadratic_of_odd_of_ne_one`,
  `FiniteField.sum_stdAddChar_quadratic_of_odd`, `FiniteField.norm_sum_addChar_quadratic_of_odd`,
  `FiniteField.sum_mulShift_stdAddChar_quadratic_of_charTwo`,
  `FiniteField.sum_stdAddChar_quadratic_of_charTwo`,
  `Polynomial.expSum_C_mul_X_sq_add_C_mul_X_add_C_of_odd`,
  `Polynomial.expSum_C_mul_X_sq_add_C_mul_X_add_C_of_charTwo`: quadratic polynomial additive
  character sums in odd and even characteristic.

## References

* Ziling Heng, Dexiang Li, Jiao Du, Fuling Chen, *A family of projective two-weight linear
  codes*, arXiv:2103.13633 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Trace-Character and Norm-Character Bridges -/

namespace AddChar

namespace FiniteField

private lemma zmod_trace_eq_of_eq {F : Type*} [Field F] {m n : ℕ} [NeZero m] [NeZero n]
    (instM : Algebra (ZMod m) F) (instN : Algebra (ZMod n) F) (hmn : m = n) (x : F) :
    ZMod.stdAddChar (@Algebra.trace (ZMod m) F _ _ instM x) =
      ZMod.stdAddChar (@Algebra.trace (ZMod n) F _ _ instN x) := by
  subst hmn
  have hA : instM = instN := Subsingleton.elim instM instN
  subst hA
  rfl

/-- Over any finite field `F` of characteristic `p`, `AddChar.FiniteField.stdAddChar F` coincides
with `FiniteField.traceAddChar p F`. -/
theorem stdAddChar_eq_traceAddChar (F : Type*) [Field F] [Finite F] (p : ℕ) [NeZero p]
    [CharP F p] :
    stdAddChar F = _root_.FiniteField.traceAddChar p F := by
  have hp : ringChar F = p := ringChar.eq F p
  have _ : CharP F (ringChar F) := ringChar.charP F
  have hprime : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  let _ : NeZero (ringChar F) := ⟨hprime.ne_zero⟩
  let instR : Algebra (ZMod (ringChar F)) F :=
    @ZMod.algebra F _ (ringChar F) (ringChar.charP F)
  let instP : Algebra (ZMod p) F := @ZMod.algebra F _ p ‹CharP F p›
  ext x
  rw [@stdAddChar_apply F _ _ ⟨hprime.ne_zero⟩ instR x,
    _root_.FiniteField.traceAddChar_apply]
  exact zmod_trace_eq_of_eq instR instP hp x

/-- Frobenius invariance of `AddChar.FiniteField.stdAddChar`: for a finite field `F` of
characteristic `p`, `stdAddChar F (x ^ p) = stdAddChar F x`. -/
theorem stdAddChar_pow_char {F : Type*} [Field F] [Finite F] {p : ℕ} [Fact p.Prime]
    [CharP F p] (x : F) :
    stdAddChar F (x ^ p) = stdAddChar F x := by
  rw [stdAddChar_eq_traceAddChar F p]
  exact _root_.FiniteField.traceAddChar_pow_char p x

/-- Frobenius invariance of `AddChar.FiniteField.stdAddChar` in terms of `ringChar F`. -/
theorem stdAddChar_pow_ringChar {F : Type*} [Field F] [Finite F] (x : F) :
    stdAddChar F (x ^ ringChar F) = stdAddChar F x := by
  have _ : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  exact stdAddChar_pow_char x

/-- Trace lifting of additive characters is functorial for the canonical finite-field character:
for any extension `E / K` of finite fields, `(stdAddChar K).traceLift E = stdAddChar E`. -/
theorem traceLift_stdAddChar {K E : Type*} [Field K] [Field E] [Finite K] [Finite E]
    [Algebra K E] :
    (stdAddChar K).traceLift E = stdAddChar E := by
  let p := ringChar K
  have hprime : p.Prime := CharP.char_is_prime K p
  have _ : Fact p.Prime := ⟨hprime⟩
  have _ : NeZero p := ⟨hprime.ne_zero⟩
  have hcharE : ringChar E = p := (Algebra.ringChar_eq K E).symm
  have _ : CharP E p := ringChar.of_eq hcharE
  let instK : Algebra (ZMod p) K := ZMod.algebra K p
  let instE : Algebra (ZMod p) E := ZMod.algebra E p
  have _ : IsScalarTower (ZMod p) K E :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have _ : Module.Finite (ZMod p) K := Module.Finite.of_finite
  have _ : Module.Finite K E := Module.Finite.of_finite
  ext x
  rw [AddChar.traceLift_apply, stdAddChar_apply, stdAddChar_eq_traceAddChar E p,
    _root_.FiniteField.traceAddChar_apply]
  congr 1
  exact Algebra.trace_trace (R := ZMod p) (S := K) (T := E) x

end FiniteField

end AddChar

namespace MulChar

/-- Over any finite field extension `E / K`, lifting the quadratic character of `K` along the
field norm `Algebra.norm K` yields the quadratic character of `E`. -/
theorem normLift_quadraticChar {K E : Type*} [Field K] [Fintype K] [DecidableEq K] [Field E]
    [Fintype E] [DecidableEq E] [Algebra K E] [FiniteDimensional K E] :
    (quadraticChar K).normLift E = quadraticChar E := by
  ext x
  rw [normLift_apply]
  have hx : (x : E) ≠ 0 := x.ne_zero
  have hnx : Algebra.norm K (x : E) ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
  by_cases hK2 : ringChar K = 2
  · have hE2 : ringChar E = 2 := (Algebra.ringChar_eq K E).symm.trans hK2
    rw [quadraticChar_eq_one_of_char_two hK2 hnx, quadraticChar_eq_one_of_char_two hE2 hx]
  · have hE2 : ringChar E ≠ 2 := (Algebra.ringChar_eq K E) ▸ hK2
    rw [quadraticChar_eq_pow_of_char_ne_two hK2 hnx, quadraticChar_eq_pow_of_char_ne_two hE2 hx]
    have hdvd : Fintype.card K - 1 ∣ Fintype.card E - 1 := by
      rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card,
        Module.natCard_eq_pow_finrank (K := K) (V := E)]
      simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (Nat.card K) 1 (Module.finrank K E)
    have hmul_div : ((Fintype.card E - 1) / (Fintype.card K - 1)) * (Fintype.card K / 2) =
        Fintype.card E / 2 := by
      have hK_odd : Fintype.card K % 2 = 1 := FiniteField.odd_card_of_char_ne_two hK2
      have hE_odd : Fintype.card E % 2 = 1 := FiniteField.odd_card_of_char_ne_two hE2
      have h1 : 2 * (Fintype.card K / 2) = Fintype.card K - 1 := by
        have := Nat.two_mul_odd_div_two hK_odd
        omega
      have h2 : 2 * (Fintype.card E / 2) = Fintype.card E - 1 := by
        have := Nat.two_mul_odd_div_two hE_odd
        omega
      have h2mul : 2 * (((Fintype.card E - 1) / (Fintype.card K - 1)) *
          (Fintype.card K / 2)) = 2 * (Fintype.card E / 2) := by
        calc 2 * (((Fintype.card E - 1) / (Fintype.card K - 1)) * (Fintype.card K / 2))
            = ((Fintype.card E - 1) / (Fintype.card K - 1)) * (2 * (Fintype.card K / 2)) := by
              ring
          _ = ((Fintype.card E - 1) / (Fintype.card K - 1)) * (Fintype.card K - 1) := by
              rw [h1]
          _ = Fintype.card E - 1 := Nat.div_mul_cancel hdvd
          _ = 2 * (Fintype.card E / 2) := h2.symm
      exact Nat.mul_left_cancel two_pos h2mul
    have heq_iff : (Algebra.norm K (x : E)) ^ (Fintype.card K / 2) = 1 ↔
        (x : E) ^ (Fintype.card E / 2) = 1 := by
      rw [← (algebraMap K E).injective.eq_iff, map_pow, map_one,
        FiniteField.algebraMap_norm_eq_pow, Fintype.card_eq_nat_card, Fintype.card_eq_nat_card,
        ← pow_mul, ← Fintype.card_eq_nat_card, ← Fintype.card_eq_nat_card, hmul_div]
    simp only [heq_iff]

/-- Ring-homomorphism post-composition version of `MulChar.normLift_quadraticChar`. -/
theorem normLift_quadraticChar_ringHomComp {K E R : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Field E] [Fintype E] [DecidableEq E] [Algebra K E] [FiniteDimensional K E] [CommRing R]
    (f : ℤ →+* R) :
    ((quadraticChar K).ringHomComp f).normLift E = (quadraticChar E).ringHomComp f := by
  rw [normLift_ringHomComp, normLift_quadraticChar]

/-- Complex-valued version of `MulChar.normLift_quadraticChar`. -/
theorem normLift_quadraticChar_complex {K E : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Field E] [Fintype E] [DecidableEq E] [Algebra K E] [FiniteDimensional K E] :
    ((quadraticChar K).ringHomComp (Int.castRingHom ℂ)).normLift E =
      (quadraticChar E).ringHomComp (Int.castRingHom ℂ) :=
  normLift_quadraticChar_ringHomComp (Int.castRingHom ℂ)

end MulChar

/-! ### 2. Prime-Power Quadratic Gauss Sum Evaluation -/

namespace FiniteField

private lemma I_pow_mod_two_eq_I_pow_sq (m : ℕ) :
    Complex.I ^ (m % 2) = Complex.I ^ (m ^ 2) := by
  have h4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]
    norm_num
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have hmod : (2 * k) % 2 = 0 := by omega
    have hsq : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    rw [hmod, hsq, pow_zero, pow_mul, h4, one_pow]
  · have hmod : (2 * k + 1) % 2 = 1 := by omega
    have hsq : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
    rw [hmod, hsq, pow_add, pow_mul, h4, one_pow, one_mul]

private lemma ofReal_sqrt_pow (p e : ℕ) :
    ((Real.sqrt p : ℝ) : ℂ) ^ e = (Real.sqrt (p ^ e : ℕ) : ℂ) := by
  rw [← Complex.ofReal_pow]
  congr 1
  symm
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← pow_mul, mul_comm, pow_mul,
    Real.sq_sqrt (Nat.cast_nonneg p), Nat.cast_pow]

private lemma gaussSum_quadraticChar_stdAddChar_zmod {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ))
      (AddChar.FiniteField.stdAddChar (ZMod p)) =
      Complex.I ^ (((p - 1) / 2) ^ 2) * (Real.sqrt p : ℂ) := by
  have hchar : AddChar.FiniteField.stdAddChar (ZMod p) = ZMod.stdAddChar := by
    ext x
    exact AddChar.FiniteField.stdAddChar_zmod_apply x
  rw [hchar, ZMod.gaussSum_quadraticChar_stdAddChar_eq_quadGaussSum hp,
    ZMod.quadGaussSum_one_of_odd_eq_I_pow ((Fact.out : p.Prime).odd_of_ne_two hp),
    I_pow_mod_two_eq_I_pow_sq]

/-- **Prime-power quadratic Gauss sum evaluation (Lidl–Niederreiter)**: over a finite field `F` of
odd characteristic `p = ringChar F` and degree `e = [F : 𝔽_p]`,
`gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) (AddChar.FiniteField.stdAddChar F)`
equals `(-1) ^ (e - 1) * I ^ (((p - 1) / 2) ^ 2 * e) * √|F|`. -/
theorem gaussSum_quadraticChar_stdAddChar {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) :
    let _ := ZMod.algebra F (ringChar F)
    gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ))
      (AddChar.FiniteField.stdAddChar F) =
      (-1 : ℂ) ^ (Module.finrank (ZMod (ringChar F)) F - 1) *
        Complex.I ^ (((ringChar F - 1) / 2) ^ 2 * Module.finrank (ZMod (ringChar F)) F) *
        (Real.sqrt (Fintype.card F) : ℂ) := by
  intro _
  have hprime : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  have _ : Fact (ringChar F).Prime := ⟨hprime⟩
  have _ : FiniteDimensional (ZMod (ringChar F)) F := Module.Finite.of_finite
  have hcard : Fintype.card F = ringChar F ^ Module.finrank (ZMod (ringChar F)) F :=
    (FiniteField.pow_finrank_eq_card (ringChar F) F).symm
  have htr : AddChar.FiniteField.stdAddChar F =
      (AddChar.FiniteField.stdAddChar (ZMod (ringChar F))).traceLift F :=
    (AddChar.FiniteField.traceLift_stdAddChar (K := ZMod (ringChar F)) (E := F)).symm
  have hnr : (quadraticChar F).ringHomComp (Int.castRingHom ℂ) =
      ((quadraticChar (ZMod (ringChar F))).ringHomComp (Int.castRingHom ℂ)).normLift F :=
    (MulChar.normLift_quadraticChar_complex (K := ZMod (ringChar F)) (E := F)).symm
  rw [htr, hnr, MulChar.gaussSum_normLift_traceLift
      (Or.inr (AddChar.FiniteField.stdAddChar_ne_one (ZMod (ringChar F)))),
    gaussSum_quadraticChar_stdAddChar_zmod hF, mul_pow, ← pow_mul, ofReal_sqrt_pow, ← hcard,
    mul_assoc]

/-- Variant of `FiniteField.gaussSum_quadraticChar_stdAddChar` using an ambient
`Module (ZMod (ringChar F)) F` instance. -/
theorem gaussSum_quadraticChar_stdAddChar_of_module {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [instM : Module (ZMod (ringChar F)) F] (hF : ringChar F ≠ 2) :
    gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ))
      (AddChar.FiniteField.stdAddChar F) =
      (-1 : ℂ) ^ (Module.finrank (ZMod (ringChar F)) F - 1) *
        Complex.I ^ (((ringChar F - 1) / 2) ^ 2 * Module.finrank (ZMod (ringChar F)) F) *
        (Real.sqrt (Fintype.card F) : ℂ) := by
  have h := gaussSum_quadraticChar_stdAddChar (F := F) hF
  dsimp only at h
  have hsub : instM = (ZMod.algebra F (ringChar F)).toModule := Subsingleton.elim _ _
  convert h

private lemma finrank_zmod_eq_of_card_eq_pow {F : Type*} [Field F] [Fintype F] {p e : ℕ}
    [Fact p.Prime] [CharP F p] (hF : Fintype.card F = p ^ e) :
    let _ := ZMod.algebra F p
    Module.finrank (ZMod p) F = e := by
  intro _
  have hpow := FiniteField.pow_finrank_eq_card p F
  rw [hF] at hpow
  exact Nat.pow_right_injective (Fact.out : p.Prime).one_lt hpow

/-- Parameterized prime-power quadratic Gauss sum evaluation for `[CharP F p]` and
`Fintype.card F = p ^ e` (`p ≠ 2`). -/
theorem gaussSum_quadraticChar_stdAddChar_of_card_eq_pow {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {p e : ℕ} [Fact p.Prime] [CharP F p] (hp : p ≠ 2)
    (hF : Fintype.card F = p ^ e) :
    gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ))
      (AddChar.FiniteField.stdAddChar F) =
      (-1 : ℂ) ^ (e - 1) * Complex.I ^ (((p - 1) / 2) ^ 2 * e) *
        (Real.sqrt (Fintype.card F) : ℂ) := by
  have hchar : ringChar F = p := ringChar.eq F p
  have hr := gaussSum_quadraticChar_stdAddChar (F := F) (by rwa [hchar])
  dsimp only at hr
  have he : @Module.finrank (ZMod (ringChar F)) F _ _
      (@ZMod.algebra F _ (ringChar F) (ringChar.charP F)).toModule = e := by
    have haux : ∀ (n : ℕ) [CharP F n] (instA : Algebra (ZMod n) F),
        n = p → Fintype.card F = n ^ e →
          @Module.finrank (ZMod n) F _ _ instA.toModule = e := by
      intro n _ instA hnp hcard
      subst hnp
      have hA : instA = ZMod.algebra F n := Subsingleton.elim _ _
      subst hA
      exact finrank_zmod_eq_of_card_eq_pow hcard
    have _ : CharP F (ringChar F) := ringChar.charP F
    exact haux (ringChar F) (@ZMod.algebra F _ (ringChar F) (ringChar.charP F)) hchar
      (hchar ▸ hF)
  rw [hr, he, hchar]

private lemma I_pow_pred_div_two_sq_mul_of_mod_four_eq_one {p : ℕ} (hp : p % 4 = 1) (e : ℕ) :
    Complex.I ^ (((p - 1) / 2) ^ 2 * e) = 1 := by
  have heven : 2 ∣ (p - 1) / 2 := by omega
  obtain ⟨k, hk⟩ := heven
  have hpow : ((p - 1) / 2) ^ 2 * e = 4 * (k ^ 2 * e) := by
    rw [hk]
    ring
  have h4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]
    norm_num
  rw [hpow, pow_mul, h4, one_pow]

private lemma I_pow_pred_div_two_sq_mul_of_mod_four_eq_three {p : ℕ} (hp : p % 4 = 3) (e : ℕ) :
    Complex.I ^ (((p - 1) / 2) ^ 2 * e) = Complex.I ^ e := by
  have hodd : (p - 1) / 2 % 2 = 1 := by omega
  obtain ⟨k, hk⟩ : ∃ k, (p - 1) / 2 = 2 * k + 1 := ⟨(p - 1) / 4, by omega⟩
  have hpow : ((p - 1) / 2) ^ 2 * e = 4 * ((k ^ 2 + k) * e) + e := by
    rw [hk]
    ring
  have h4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]
    norm_num
  rw [hpow, pow_add, pow_mul, h4, one_pow, one_mul]

/-- Prime-power quadratic Gauss sum evaluation in the congruence branch `p % 4 = 1`:
`gaussSum χ (stdAddChar F) = (-1) ^ (e - 1) * √|F|`. -/
theorem gaussSum_quadraticChar_stdAddChar_of_mod_four_eq_one {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {p e : ℕ} [Fact p.Prime] [CharP F p] (hp : p % 4 = 1)
    (hF : Fintype.card F = p ^ e) :
    gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ))
      (AddChar.FiniteField.stdAddChar F) =
      (-1 : ℂ) ^ (e - 1) * (Real.sqrt (Fintype.card F) : ℂ) := by
  rw [gaussSum_quadraticChar_stdAddChar_of_card_eq_pow (by omega) hF,
    I_pow_pred_div_two_sq_mul_of_mod_four_eq_one hp e, mul_one]

/-- Prime-power quadratic Gauss sum evaluation in the congruence branch `p % 4 = 3`:
`gaussSum χ (stdAddChar F) = (-1) ^ (e - 1) * I ^ e * √|F|`. -/
theorem gaussSum_quadraticChar_stdAddChar_of_mod_four_eq_three {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {p e : ℕ} [Fact p.Prime] [CharP F p] (hp : p % 4 = 3)
    (hF : Fintype.card F = p ^ e) :
    gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ))
      (AddChar.FiniteField.stdAddChar F) =
      (-1 : ℂ) ^ (e - 1) * Complex.I ^ e * (Real.sqrt (Fintype.card F) : ℂ) := by
  rw [gaussSum_quadraticChar_stdAddChar_of_card_eq_pow (by omega) hF,
    I_pow_pred_div_two_sq_mul_of_mod_four_eq_three hp e]

/-- Exact square of the quadratic Gauss sum against any primitive complex additive character `φ`:
`gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) φ ^ 2 = quadraticChar F (-1) * |F|`.
-/
theorem gaussSum_quadraticChar_sq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {φ : AddChar F ℂ} (hφ : φ.IsPrimitive) :
    gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) φ ^ 2 =
      (quadraticChar F (-1) : ℂ) * Fintype.card F := by
  have hne : (quadraticChar F).ringHomComp (Int.castRingHom ℂ) ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr (quadraticChar_ne_one hF)
  have hq : ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)).IsQuadratic :=
    (quadraticChar_isQuadratic F).comp _
  simpa using gaussSum_sq hne hq hφ

/-- Exact square of the canonical prime-power quadratic Gauss sum (in terms of `ringChar F` and
`Module.finrank`). -/
theorem gaussSum_quadraticChar_stdAddChar_sq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) :
    let _ := ZMod.algebra F (ringChar F)
    gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ))
        (AddChar.FiniteField.stdAddChar F) ^ 2 =
      (-1 : ℂ) ^ (((ringChar F - 1) / 2) ^ 2 * Module.finrank (ZMod (ringChar F)) F) *
        (Fintype.card F : ℂ) := by
  intro _
  rw [gaussSum_quadraticChar_stdAddChar hF, mul_pow, mul_pow, ← pow_mul, mul_comm (_ - 1) 2,
    pow_mul, neg_one_sq, one_pow, one_mul, ← pow_mul, mul_comm _ 2, pow_mul, Complex.I_sq,
    ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

/-- Exact square of the canonical prime-power quadratic Gauss sum in the parameterized `(p, e)`
form (`[CharP F p]`, `p ≠ 2`, `Fintype.card F = p ^ e`). -/
theorem gaussSum_quadraticChar_stdAddChar_sq_of_card_eq_pow {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {p e : ℕ} [Fact p.Prime] [CharP F p] (hp : p ≠ 2)
    (hF : Fintype.card F = p ^ e) :
    gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ))
        (AddChar.FiniteField.stdAddChar F) ^ 2 =
      (-1 : ℂ) ^ (((p - 1) / 2) ^ 2 * e) * (Fintype.card F : ℂ) := by
  rw [gaussSum_quadraticChar_stdAddChar_of_card_eq_pow hp hF, mul_pow, mul_pow, ← pow_mul,
    mul_comm (e - 1) 2, pow_mul, neg_one_sq, one_pow, one_mul, ← pow_mul, mul_comm _ 2, pow_mul,
    Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

end FiniteField

/-! ### 3. Quadratic Polynomial Additive Character Sums -/

namespace FiniteField

/-- For any finite field `F` of odd characteristic and any primitive additive character
`φ : AddChar F R` into an integral domain `R`, `∑ x : F, φ (x ^ 2)` equals the quadratic Gauss sum
`gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom R)) φ`. -/
theorem sum_addChar_sq_eq_gaussSum {F R : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CommRing R] [IsDomain R] (hF : ringChar F ≠ 2) {φ : AddChar F R} (hφ : φ.IsPrimitive) :
    ∑ x : F, φ (x ^ 2) = gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom R)) φ := by
  have hne : φ ≠ 1 := fun h1 ↦ hφ one_ne_zero (by simp [h1])
  rw [← TauCeti.quadraticExpSum_one, TauCeti.quadraticExpSum_one_eq_gaussSum hF hne]

/-- **Quadratic polynomial additive character sum in odd characteristic (Lidl–Niederreiter
Th. 5.33)**: over a finite field `F` of odd characteristic, for any primitive complex additive
character `φ : AddChar F ℂ`, nonzero leading coefficient `a₂ ≠ 0`, and `a₁, a₀ : F`,
`∑ c : F, φ (a₂ * c ^ 2 + a₁ * c + a₀)` equals
`φ (a₀ - a₁ ^ 2 * (4 * a₂)⁻¹) * quadraticChar F a₂ * gaussSum χ φ`. -/
theorem sum_addChar_quadratic_of_odd {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {φ : AddChar F ℂ} (hφ : φ.IsPrimitive) {a₂ : F} (ha₂ : a₂ ≠ 0)
    (a₁ a₀ : F) :
    ∑ c : F, φ (a₂ * c ^ 2 + a₁ * c + a₀) =
      φ (a₀ - a₁ ^ 2 * (4 * a₂)⁻¹) * (quadraticChar F a₂ : ℂ) *
        gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) φ := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  let s : F := a₁ * (2 * a₂)⁻¹
  have hquad : ∀ c : F, a₂ * c ^ 2 + a₁ * c + a₀ =
      (a₀ - a₁ ^ 2 * (4 * a₂)⁻¹) + a₂ * (c + s) ^ 2 := fun c ↦ by
    dsimp only [s]
    have h4a : 4 * a₂ ≠ 0 := mul_ne_zero h4 ha₂
    have h2a : 2 * a₂ ≠ 0 := mul_ne_zero h2 ha₂
    field_simp [h4a, h2a]
    ring
  simp_rw [hquad, AddChar.map_add_eq_mul, ← Finset.mul_sum]
  have hshift : ∑ c : F, φ (a₂ * (c + s) ^ 2) = ∑ x : F, φ (a₂ * x ^ 2) :=
    Equiv.sum_comp (Equiv.addRight s) (fun x ↦ φ (a₂ * x ^ 2))
  have hne : φ ≠ 1 := fun h1 ↦ hφ one_ne_zero (by simp [h1])
  rw [hshift, ← TauCeti.quadraticExpSum_def,
    TauCeti.quadraticExpSum_eq_quadraticChar_mul_gaussSum hF hne ha₂, mul_assoc]

/-- Nontrivial-character variant of `FiniteField.sum_addChar_quadratic_of_odd` (using `φ ≠ 1`
instead of `φ.IsPrimitive`). -/
theorem sum_addChar_quadratic_of_odd_of_ne_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {φ : AddChar F ℂ} (hφ : φ ≠ 1) {a₂ : F} (ha₂ : a₂ ≠ 0)
    (a₁ a₀ : F) :
    ∑ c : F, φ (a₂ * c ^ 2 + a₁ * c + a₀) =
      φ (a₀ - a₁ ^ 2 * (4 * a₂)⁻¹) * (quadraticChar F a₂ : ℂ) *
        gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) φ :=
  sum_addChar_quadratic_of_odd hF (AddChar.IsPrimitive.of_ne_one hφ) ha₂ a₁ a₀

/-- Canonical additive-character specialization of `FiniteField.sum_addChar_quadratic_of_odd`
with explicit prime-power Gauss sum factor. -/
theorem sum_stdAddChar_quadratic_of_odd {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {a₂ : F} (ha₂ : a₂ ≠ 0) (a₁ a₀ : F) :
    let _ := ZMod.algebra F (ringChar F)
    ∑ c : F, AddChar.FiniteField.stdAddChar F (a₂ * c ^ 2 + a₁ * c + a₀) =
      AddChar.FiniteField.stdAddChar F (a₀ - a₁ ^ 2 * (4 * a₂)⁻¹) *
        (quadraticChar F a₂ : ℂ) *
        ((-1 : ℂ) ^ (Module.finrank (ZMod (ringChar F)) F - 1) *
          Complex.I ^ (((ringChar F - 1) / 2) ^ 2 * Module.finrank (ZMod (ringChar F)) F) *
          (Real.sqrt (Fintype.card F) : ℂ)) := by
  intro _
  rw [sum_addChar_quadratic_of_odd hF (AddChar.FiniteField.isPrimitive_stdAddChar F) ha₂ a₁ a₀]
  congr 1
  exact gaussSum_quadraticChar_stdAddChar hF

/-- Exact Weil norm equality `‖∑ c : F, φ (a₂ * c ^ 2 + a₁ * c + a₀)‖ = √|F|` for nondegenerate
quadratic polynomials over finite fields of odd characteristic. -/
theorem norm_sum_addChar_quadratic_of_odd {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2)
    {φ : AddChar F ℂ} (hφ : φ.IsPrimitive) {a₂ : F} (ha₂ : a₂ ≠ 0) (a₁ a₀ : F) :
    ‖∑ c : F, φ (a₂ * c ^ 2 + a₁ * c + a₀)‖ = Real.sqrt (Fintype.card F) := by
  classical
  rw [sum_addChar_quadratic_of_odd hF hφ ha₂ a₁ a₀, norm_mul, norm_mul]
  have hpos : 0 < ringChar F := Nat.pos_of_ne_zero (CharP.ringChar_ne_zero_of_finite F)
  have hnorm_φ : ‖φ (a₀ - a₁ ^ 2 * (4 * a₂)⁻¹)‖ = 1 :=
    Complex.norm_eq_one_of_mem_rootsOfUnity (φ.val_mem_rootsOfUnity _ hpos)
  have hnorm_χ : ‖(quadraticChar F a₂ : ℂ)‖ = 1 := by
    rw [Complex.norm_intCast]
    rcases quadraticChar_dichotomy ha₂ with h1 | h1 <;> simp [h1]
  have hne : (quadraticChar F).ringHomComp (Int.castRingHom ℂ) ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr (quadraticChar_ne_one hF)
  rw [hnorm_φ, hnorm_χ, one_mul, one_mul, TauCeti.norm_gaussSum hne hφ]

private lemma add_eq_zero_iff_eq_of_char_two {F : Type*} [Field F] (hF : ringChar F = 2)
    (x y : F) : x + y = 0 ↔ x = y := by
  have _ : CharP F 2 := ringChar.of_eq hF
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hy2 : y + y = 0 := by rw [← two_mul, h2, zero_mul]
  constructor
  · intro h
    calc x = x + (y + y) := by rw [hy2, add_zero]
      _ = (x + y) + y := (add_assoc x y y).symm
      _ = y := by rw [h, zero_add]
  · intro h
    rw [h, ← two_mul, h2, zero_mul]

private lemma sq_eq_sq_iff_of_char_two {F : Type*} [Field F] (hF : ringChar F = 2) (x y : F) :
    x ^ 2 = y ^ 2 ↔ x = y := by
  have _ : CharP F 2 := ringChar.of_eq hF
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  constructor
  · intro h
    have hsq : (x - y) ^ 2 = 0 := by
      calc (x - y) ^ 2 = x ^ 2 - 2 * x * y + y ^ 2 := by ring
        _ = x ^ 2 + y ^ 2 := by rw [h2, zero_mul, zero_mul, sub_zero]
        _ = y ^ 2 + y ^ 2 := by rw [h]
        _ = 0 := (add_eq_zero_iff_eq_of_char_two hF _ _).mpr rfl
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h
    rw [h]

/-- **Quadratic polynomial additive character sum in characteristic `2` (Lidl–Niederreiter
Cor. 5.35)**: over a finite field `F` of characteristic `2`, for any nonzero shift `b ≠ 0` and
coefficients `a₂, a₁, a₀ : F`,
`∑ c : F, (stdAddChar F).mulShift b (a₂ * c ^ 2 + a₁ * c + a₀)` equals
`(stdAddChar F).mulShift b a₀ * |F|` if `a₂ = b * a₁ ^ 2`, and `0` otherwise. -/
theorem sum_mulShift_stdAddChar_quadratic_of_charTwo {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F = 2) {b : F} (hb : b ≠ 0) (a₂ a₁ a₀ : F) :
    ∑ c : F, (AddChar.FiniteField.stdAddChar F).mulShift b (a₂ * c ^ 2 + a₁ * c + a₀) =
      if a₂ = b * a₁ ^ 2 then
        (AddChar.FiniteField.stdAddChar F).mulShift b a₀ * (Fintype.card F : ℂ)
      else 0 := by
  have _ : CharP F 2 := ringChar.of_eq hF
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨r, hr⟩ := FiniteField.isSquare_of_char_two hF (b * a₂)
  have hr2 : b * a₂ = r ^ 2 := hr.trans (sq r).symm
  have hterm : ∀ c : F,
      (AddChar.FiniteField.stdAddChar F).mulShift b (a₂ * c ^ 2 + a₁ * c + a₀) =
        (AddChar.FiniteField.stdAddChar F).mulShift b a₀ *
          AddChar.FiniteField.stdAddChar F ((r + b * a₁) * c) := fun c ↦ by
    rw [AddChar.mulShift_apply, AddChar.mulShift_apply,
      show b * (a₂ * c ^ 2 + a₁ * c + a₀) = b * a₀ + ((r * c) ^ 2 + (b * a₁) * c) by
        rw [mul_pow, ← hr2]
        ring,
      AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
      AddChar.FiniteField.stdAddChar_pow_char (r * c), ← AddChar.map_add_eq_mul,
      ← add_mul]
  simp_rw [hterm, ← Finset.mul_sum]
  have hsum : ∑ c : F, AddChar.FiniteField.stdAddChar F ((r + b * a₁) * c) =
      if r + b * a₁ = 0 then (Fintype.card F : ℂ) else 0 := by
    simp_rw [mul_comm (r + b * a₁)]
    have h0 := AddChar.sum_mulShift (r + b * a₁) (AddChar.FiniteField.isPrimitive_stdAddChar F)
    simpa only [apply_ite Nat.cast, Nat.cast_zero] using h0
  have hcond : r + b * a₁ = 0 ↔ a₂ = b * a₁ ^ 2 := by
    rw [add_eq_zero_iff_eq_of_char_two hF, ← sq_eq_sq_iff_of_char_two hF, ← hr2,
      show (b * a₁) ^ 2 = b * (b * a₁ ^ 2) by ring, mul_right_inj' hb]
  rw [hsum]
  simp only [hcond, mul_ite, mul_zero]

/-- Canonical additive-character (`b = 1`) specialization of
`FiniteField.sum_mulShift_stdAddChar_quadratic_of_charTwo`. -/
theorem sum_stdAddChar_quadratic_of_charTwo {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F = 2) (a₂ a₁ a₀ : F) :
    ∑ c : F, AddChar.FiniteField.stdAddChar F (a₂ * c ^ 2 + a₁ * c + a₀) =
      if a₂ = a₁ ^ 2 then
        AddChar.FiniteField.stdAddChar F a₀ * (Fintype.card F : ℂ)
      else 0 := by
  have h := sum_mulShift_stdAddChar_quadratic_of_charTwo hF (one_ne_zero (α := F)) a₂ a₁ a₀
  simpa using h

end FiniteField

namespace Polynomial

/-- Odd-characteristic quadratic polynomial evaluation of `Polynomial.expSum`. -/
theorem expSum_C_mul_X_sq_add_C_mul_X_add_C_of_odd {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] [CharP F p] {a₂ : F} (ha₂ : a₂ ≠ 0)
    (a₁ a₀ : F) :
    let _ := ZMod.algebra F p
    expSum p F (C a₂ * X ^ 2 + C a₁ * X + C a₀) =
      AddChar.FiniteField.stdAddChar F (a₀ - a₁ ^ 2 * (4 * a₂)⁻¹) *
        (quadraticChar F a₂ : ℂ) *
        ((-1 : ℂ) ^ (Module.finrank (ZMod p) F - 1) *
          Complex.I ^ (((p - 1) / 2) ^ 2 * Module.finrank (ZMod p) F) *
          (Real.sqrt (Fintype.card F) : ℂ)) := by
  intro _
  have hchar : ringChar F = p := ringChar.eq F p
  have hF : ringChar F ≠ 2 := by rwa [hchar]
  rw [expSum_def, ← AddChar.FiniteField.stdAddChar_eq_traceAddChar F p]
  simp_rw [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  have hmain := _root_.FiniteField.sum_stdAddChar_quadratic_of_odd hF ha₂ a₁ a₀
  dsimp only at hmain
  rw [hmain]
  have hfin : @Module.finrank (ZMod (ringChar F)) F _ _
      (@ZMod.algebra F _ (ringChar F) (ringChar.charP F)).toModule =
      Module.finrank (ZMod p) F := by
    have haux : ∀ (n : ℕ) [CharP F n] (instA : Algebra (ZMod n) F), n = p →
        @Module.finrank (ZMod n) F _ _ instA.toModule = Module.finrank (ZMod p) F := by
      intro n _ instA hnp
      subst hnp
      congr 1
      exact Subsingleton.elim instA.toModule _
    have _ : CharP F (ringChar F) := ringChar.charP F
    exact haux (ringChar F) (@ZMod.algebra F _ (ringChar F) (ringChar.charP F)) hchar
  rw [hfin, hchar]

/-- Characteristic-`2` quadratic polynomial evaluation of `Polynomial.expSum`. -/
theorem expSum_C_mul_X_sq_add_C_mul_X_add_C_of_charTwo (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] [CharP F 2] (a₂ a₁ a₀ : F) :
    have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    expSum 2 F (C a₂ * X ^ 2 + C a₁ * X + C a₀) =
      if a₂ = a₁ ^ 2 then
        AddChar.FiniteField.stdAddChar F a₀ * (Fintype.card F : ℂ)
      else 0 := by
  intro _
  have hF : ringChar F = 2 := ringChar.eq F 2
  rw [expSum_def, ← AddChar.FiniteField.stdAddChar_eq_traceAddChar F 2]
  simp_rw [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  exact _root_.FiniteField.sum_stdAddChar_quadratic_of_charTwo hF a₂ a₁ a₀

end Polynomial

/-! ### 4. Concrete `[Nontrivial]` Non-Vacuity and Sharpness Witnesses -/

namespace FiniteField

section Witnesses

/-- Non-vacuity witness on `ZMod 3` (`p = 3 ≡ 3 (mod 4)`, `e = 1`):
`gaussSum ((quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)) (stdAddChar (ZMod 3))`
equals `I * √3`. -/
theorem gaussSum_quadraticChar_stdAddChar_zmod_three :
    gaussSum ((quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ))
      (AddChar.FiniteField.stdAddChar (ZMod 3)) =
      Complex.I * (Real.sqrt 3 : ℂ) := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [gaussSum_quadraticChar_stdAddChar_of_mod_four_eq_three (p := 3) (e := 1)
    (by decide) (by rw [ZMod.card]; norm_num)]
  simp [ZMod.card]

/-- Non-vacuity witness on `ZMod 5` (`p = 5 ≡ 1 (mod 4)`, `e = 1`):
`gaussSum ((quadraticChar (ZMod 5)).ringHomComp (Int.castRingHom ℂ)) (stdAddChar (ZMod 5)) = √5`. -/
theorem gaussSum_quadraticChar_stdAddChar_zmod_five :
    have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    gaussSum ((quadraticChar (ZMod 5)).ringHomComp (Int.castRingHom ℂ))
      (AddChar.FiniteField.stdAddChar (ZMod 5)) =
      (Real.sqrt 5 : ℂ) := by
  intro _
  rw [gaussSum_quadraticChar_stdAddChar_of_mod_four_eq_one (p := 5) (e := 1)
    (by decide) (by rw [ZMod.card]; norm_num)]
  simp [ZMod.card]

/-- Non-vacuity witness on `GaloisField 3 2` (`p = 3 ≡ 3 (mod 4)`, `e = 2`, `|F| = 9`):
the Gauss sum evaluates to `(-1) ^ 1 * I ^ 2 * √9 = 3`. -/
theorem gaussSum_quadraticChar_stdAddChar_galoisField_three_two :
    let _ := Fintype.ofFinite (GaloisField 3 2)
    let _ := Classical.decEq (GaloisField 3 2)
    gaussSum ((quadraticChar (GaloisField 3 2)).ringHomComp (Int.castRingHom ℂ))
      (AddChar.FiniteField.stdAddChar (GaloisField 3 2)) = 3 := by
  intro _ _
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hcard : Fintype.card (GaloisField 3 2) = 3 ^ 2 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 3 2 two_ne_zero]
  rw [gaussSum_quadraticChar_stdAddChar_of_mod_four_eq_three (p := 3) (e := 2)
    (by decide) hcard, hcard]
  norm_num [Complex.I_sq]
  rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Non-vacuity witness on `GaloisField 5 2` (`p = 5 ≡ 1 (mod 4)`, `e = 2`, `|F| = 25`):
the Gauss sum evaluates to `(-1) ^ 1 * √25 = -5`. -/
theorem gaussSum_quadraticChar_stdAddChar_galoisField_five_two :
    have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ := Fintype.ofFinite (GaloisField 5 2)
    let _ := Classical.decEq (GaloisField 5 2)
    gaussSum ((quadraticChar (GaloisField 5 2)).ringHomComp (Int.castRingHom ℂ))
      (AddChar.FiniteField.stdAddChar (GaloisField 5 2)) = -5 := by
  intro _ _ _
  have hcard : Fintype.card (GaloisField 5 2) = 5 ^ 2 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 5 2 two_ne_zero]
  rw [gaussSum_quadraticChar_stdAddChar_of_mod_four_eq_one (p := 5) (e := 2)
    (by decide) hcard, hcard]
  norm_num
  rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Non-vacuity witness for odd-characteristic quadratic sums on `ZMod 3`:
`∑ c : ZMod 3, stdAddChar (ZMod 3) (c ^ 2 + 2 * c) = stdAddChar (ZMod 3) 2 * I * √3`. -/
theorem sum_stdAddChar_quadratic_zmod_three :
    ∑ c : ZMod 3, AddChar.FiniteField.stdAddChar (ZMod 3) (c ^ 2 + 2 * c) =
      AddChar.FiniteField.stdAddChar (ZMod 3) 2 * Complex.I * (Real.sqrt 3 : ℂ) := by
  have h3 : ringChar (ZMod 3) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    decide
  have hmain := sum_addChar_quadratic_of_odd h3
    (AddChar.FiniteField.isPrimitive_stdAddChar (ZMod 3))
    (one_ne_zero : (1 : ZMod 3) ≠ 0) 2 0
  simp only [one_mul, mul_one, add_zero] at hmain
  have h4 : (4 : ZMod 3) = 1 := by decide
  rw [hmain, gaussSum_quadraticChar_stdAddChar_zmod_three, h4, inv_one,
    show (0 - 2 ^ 2 * 1 : ZMod 3) = 2 by decide,
    show quadraticChar (ZMod 3) 1 = 1 from map_one _, Int.cast_one, mul_one, mul_assoc]

/-- Non-vacuity witness for characteristic-`2` quadratic sums on `GaloisField 2 2` (showing both
the non-vanishing case `a₂ = a₁ ^ 2` where the sum equals `4`, and the vanishing case `a₂ ≠ a₁ ^ 2`,
plus a non-unit shift `b ≠ 1`). -/
theorem sum_stdAddChar_quadratic_galoisField_two_two :
    let _ := Fintype.ofFinite (GaloisField 2 2)
    (∑ c : GaloisField 2 2, AddChar.FiniteField.stdAddChar (GaloisField 2 2) (c ^ 2 + c) = 4) ∧
      (∑ c : GaloisField 2 2, AddChar.FiniteField.stdAddChar (GaloisField 2 2) (c ^ 2) = 0) ∧
      (∃ b : GaloisField 2 2, b ≠ 0 ∧ b ≠ 1 ∧
        ∑ c : GaloisField 2 2,
          (AddChar.FiniteField.stdAddChar (GaloisField 2 2)).mulShift b (b * c ^ 2 + c) = 4 ∧
        ∑ c : GaloisField 2 2,
          AddChar.FiniteField.stdAddChar (GaloisField 2 2) (b * c ^ 2 + c) = 0) := by
  intro _
  classical
  have h2 : ringChar (GaloisField 2 2) = 2 := ringChar.eq (GaloisField 2 2) 2
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 2 two_ne_zero]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · have h := sum_stdAddChar_quadratic_of_charTwo h2 (1 : GaloisField 2 2) 1 0
    simp only [one_mul, add_zero, one_pow, ↓reduceIte, AddChar.map_zero_eq_one, hcard] at h
    simpa using h
  · have h := sum_stdAddChar_quadratic_of_charTwo h2 (1 : GaloisField 2 2) 0 0
    simp only [one_mul, zero_mul, add_zero, zero_pow two_ne_zero, one_ne_zero, ↓reduceIte] at h
    exact h
  · have hsub : 2 < Fintype.card (GaloisField 2 2) := by omega
    have hnonempty : ({0, 1}ᶜ : Finset (GaloisField 2 2)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_compl]
      have hle : ({0, 1} : Finset (GaloisField 2 2)).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨b, hb⟩ := hnonempty
    rw [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    refine ⟨b, hb.1, hb.2, ?_, ?_⟩
    · have h := sum_mulShift_stdAddChar_quadratic_of_charTwo h2 hb.1 b 1 0
      simp only [one_mul, add_zero, one_pow, mul_one, ↓reduceIte, AddChar.mulShift_apply,
        AddChar.map_zero_eq_one, hcard] at h
      simpa using h
    · have h := sum_stdAddChar_quadratic_of_charTwo h2 b 1 0
      simp only [one_mul, add_zero, one_pow, hb.2, ↓reduceIte] at h
      exact h

/-- Sharpness of `ringChar F ≠ 2` in `FiniteField.gaussSum_quadraticChar_stdAddChar`: on `ZMod 2`,
the Gauss sum equals `-1` rather than `√2`. -/
theorem gaussSum_quadraticChar_stdAddChar_charTwo_counterexample :
    let _ := @ZMod.algebra (ZMod 2) _ (ringChar (ZMod 2)) (ringChar.charP (ZMod 2))
    gaussSum ((quadraticChar (ZMod 2)).ringHomComp (Int.castRingHom ℂ))
        (AddChar.FiniteField.stdAddChar (ZMod 2)) ≠
      (-1 : ℂ) ^ (Module.finrank (ZMod (ringChar (ZMod 2))) (ZMod 2) - 1) *
        Complex.I ^ (((ringChar (ZMod 2) - 1) / 2) ^ 2 *
          Module.finrank (ZMod (ringChar (ZMod 2))) (ZMod 2)) *
        (Real.sqrt (Fintype.card (ZMod 2)) : ℂ) := by
  intro _
  have hchar : ringChar (ZMod 2) = 2 := ZMod.ringChar_zmod_n 2
  have hlhs : gaussSum ((quadraticChar (ZMod 2)).ringHomComp (Int.castRingHom ℂ))
      (AddChar.FiniteField.stdAddChar (ZMod 2)) = -1 := by
    have h1 : (quadraticChar (ZMod 2)).ringHomComp (Int.castRingHom ℂ) = 1 := by
      ext u
      have hu : u = 1 := Subsingleton.elim u 1
      subst hu
      simp
    rw [h1, gaussSum_one_left (AddChar.FiniteField.stdAddChar_ne_one (ZMod 2))]
  have hfin : @Module.finrank (ZMod (ringChar (ZMod 2))) (ZMod 2) _ _
      (@ZMod.algebra (ZMod 2) _ (ringChar (ZMod 2)) (ringChar.charP (ZMod 2))).toModule = 1 := by
    have haux : ∀ (n : ℕ) [CharP (ZMod 2) n] (instA : Algebra (ZMod n) (ZMod 2)), n = 2 →
        @Module.finrank (ZMod n) (ZMod 2) _ _ instA.toModule = 1 := by
      intro n _ instA hn2
      subst hn2
      have hA : instA = ZMod.algebra (ZMod 2) 2 := Subsingleton.elim _ _
      subst hA
      have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact finrank_zmod_eq_of_card_eq_pow (e := 1) (by simp [ZMod.card])
    have _ : CharP (ZMod 2) (ringChar (ZMod 2)) := ringChar.charP (ZMod 2)
    exact haux (ringChar (ZMod 2))
      (@ZMod.algebra (ZMod 2) _ (ringChar (ZMod 2)) (ringChar.charP (ZMod 2))) hchar
  rw [hlhs, hfin, hchar]
  norm_num [ZMod.card]
  intro hneg
  have hsq : ((-1 : ℂ)) ^ 2 = (Real.sqrt 2 : ℂ) ^ 2 := congrArg (· ^ 2) hneg
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- Sharpness of `a₂ ≠ 0` in `FiniteField.sum_addChar_quadratic_of_odd`: over `ZMod 3` with
`a₂ = a₁ = a₀ = 0`, the character sum is `3` whereas the right-hand side evaluates to `0`. -/
theorem sum_addChar_quadratic_of_odd_zero_counterexample :
    ∑ c : ZMod 3, AddChar.FiniteField.stdAddChar (ZMod 3) (0 * c ^ 2 + 0 * c + 0) ≠
      AddChar.FiniteField.stdAddChar (ZMod 3) (0 - 0 ^ 2 * (4 * (0 : ZMod 3))⁻¹) *
        (quadraticChar (ZMod 3) 0 : ℂ) *
        gaussSum ((quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ))
          (AddChar.FiniteField.stdAddChar (ZMod 3)) := by
  simp [ZMod.card]

/-- Sharpness of `b ≠ 0` in `FiniteField.sum_mulShift_stdAddChar_quadratic_of_charTwo`: over
`ZMod 2` at `b = 0`, the sum of `(stdAddChar (ZMod 2)).mulShift 0 (1 * c ^ 2)` is `2 ≠ 0`. -/
theorem sum_mulShift_stdAddChar_quadratic_of_charTwo_zero_counterexample :
    ∑ c : ZMod 2, (AddChar.FiniteField.stdAddChar (ZMod 2)).mulShift 0
        ((1 : ZMod 2) * c ^ 2 + 0 * c + 0) ≠
      if (1 : ZMod 2) = 0 * (0 : ZMod 2) ^ 2 then
        (AddChar.FiniteField.stdAddChar (ZMod 2)).mulShift 0 0 * (Fintype.card (ZMod 2) : ℂ)
      else 0 := by
  simp [ZMod.card]

end Witnesses

end FiniteField

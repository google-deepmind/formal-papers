module

public import PaperLib.AlgebraicGeometry.EllipticCurve.SpecialAut
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import TauCeti.AlgebraicGeometry.EllipticCurve.CurveX3SubX
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
public import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass

import PaperLib.NumberTheory.GaussSum.JacobiSum
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.SumTwoSquares
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.PowTrace
import TauCeti.NumberTheory.JacobiSum.Quartic
import TauCeti.NumberTheory.MulChar.Basic

/-!
# Frobenius Trace of the Congruent-Number Curve $y^2 = x^3 - x$ over Finite Fields

This module computes the Frobenius trace $a_q = q + 1 - \#E(\mathbb{F}_q)$ of the congruent-number
elliptic curve $E : y^2 = x^3 - x$ (`TauCeti.CurveX3SubX.curve`) over every finite field
$\mathbb{F}_q$ of odd characteristic ($q = p^t$), together with the point-count and trace
identification with the rescaled curve $y^2 = 2x(1 + x^2)$ (Weierstrass model $Y^2 = X^3 + 4X$)
whenever $-1$ is a square in the base field:

1. **Quadratic-character trace identity**: over any finite field $F$ with $2 \ne 0$,
   $$a_F(E) = -\sum_{x \in F} \chi_2(x^3 - x),$$
   where $\chi_2$ is Mathlib's `quadraticChar F`.
2. **Supersingular primes $p \equiv 3 \pmod 4$**: $a_p(E) = 0$ over $\mathbb{F}_p$, and over any
   finite field $F$ of characteristic $p$ and order $p^t$,
   $$a_F(E) = \pi^t + \overline{\pi}^t \qquad (\pi = i\sqrt{p} \in \mathbb{C}),$$
   vanishing for odd $t$ and equaling $2(-p)^{t/2}$ for even $t$.
3. **Ordinary primes $p \equiv 1 \pmod 4$**: writing $p = 4m^2 + (2n+1)^2$ ($m, n \in \mathbb{N}$)
   and $\pi = (-1)^{n+m}(2n+1) + 2mi \in \mathbb{Z}[i]$, quartic Jacobi-sum congruences yield
   $a_p(E) = 2(-1)^{n+m}(2n+1)$ over $\mathbb{F}_p$, and over any finite field $F$ of order $p^t$,
   $$a_F(E) = \pi^t + \overline{\pi}^t$$
   both in $\mathbb{Z}[i]$ and in $\mathbb{C}$ (equivalently $a_F(E) = 2\,\mathrm{Re}(\pi^t)$).
4. **Isomorphism with $y^2 = 2x(1 + x^2)$**: over any field $K$ with $2 \ne 0$,
   $(x, y) \mapsto (2x, 2y)$ identifies the solutions of $y^2 = 2x(1 + x^2)$ with those of
   `shortCurve 4 0`, and when $i^2 = -1$ in $K$, the scaling $(1 + i)^{-1}$ carries
   `CurveX3SubX.curve K` to `shortCurve 4 0`, equating their point counts and Frobenius traces.
5. **Concrete witnesses**: explicit verification for $\mathbb{F}_5$, $\mathbb{F}_{13}$, and
   $\mathbb{F}_{29}$.

## Main declarations

- `WeierstrassCurve.frobeniusTrace_curveX3SubX_eq_neg_sum_quadraticChar`: quadratic-character
  formula for `frobeniusTrace (TauCeti.CurveX3SubX.curve F)`.
- `WeierstrassCurve.frobeniusTrace_curveX3SubX_zmod_of_mod_four_eq_three`,
  `WeierstrassCurve.frobeniusTrace_curveX3SubX_of_mod_four_eq_three`,
  `WeierstrassCurve.frobeniusTrace_curveX3SubX_of_mod_four_eq_three_odd`,
  `WeierstrassCurve.frobeniusTrace_curveX3SubX_of_mod_four_eq_three_even`: supersingular CM trace
  formulas for $p \equiv 3 \pmod 4$.
- `WeierstrassCurve.frobeniusTrace_curveX3SubX_zmod_of_mod_four_eq_one`,
  `WeierstrassCurve.frobeniusTrace_curveX3SubX_of_mod_four_eq_one_gaussianInt`,
  `WeierstrassCurve.frobeniusTrace_curveX3SubX_of_mod_four_eq_one`: ordinary CM trace formulas for
  $p \equiv 1 \pmod 4$ via $p = 4m^2 + (2n+1)^2$.
- `WeierstrassCurve.twoMulXOneAddXSqEquivShortCurveFourZero`,
  `WeierstrassCurve.scaleHom_inv_curveX3SubX_eq_shortCurve_four_zero`,
  `WeierstrassCurve.card_twoMulXOneAddXSq_eq_pointCount_curveX3SubX`,
  `WeierstrassCurve.frobeniusTrace_shortCurve_four_zero`: equivalence between
  $y^2 = 2x(1 + x^2)$, $Y^2 = X^3 + 4X$, and $y^2 = x^3 - x$.
- `WeierstrassCurve.frobeniusTrace_curveX3SubX_zmod_five_witness`,
  `WeierstrassCurve.frobeniusTrace_curveX3SubX_zmod_thirteen_witness`,
  `WeierstrassCurve.frobeniusTrace_curveX3SubX_zmod_twentyNine_witness`: concrete witnesses.

## References

* Daniel A. N. Vargas, *Dynamical structure of AGM over finite fields with order congruent to 5
  mod 8*, arXiv:2504.07973 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Finset

namespace WeierstrassCurve

open TauCeti.CurveX3SubX

/-! ### Quadratic-character formula for the Frobenius trace of `y² = x³ - x` -/

section QuadraticCharFormula

private lemma ringChar_ne_two_of_neZero_two {F : Type*} [Field F] [NeZero (2 : F)] :
    ringChar F ≠ 2 := by
  intro h
  have h2 : (2 : F) = 0 := (CharP.cast_eq_zero_iff F (ringChar F) 2).mpr (by rw [h])
  exact NeZero.ne (2 : F) h2

/-- Over any finite field `F` with `2 ≠ 0`, the Frobenius trace of `y² = x³ - x` equals
`- ∑ x : F, quadraticChar F (x ^ 3 - x)`. -/
theorem frobeniusTrace_curveX3SubX_eq_neg_sum_quadraticChar (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] [NeZero (2 : F)] :
    (curve F).frobeniusTrace = -∑ x : F, (quadraticChar F (x ^ 3 - x) : ℤ) := by
  classical
  have hF2 : ringChar F ≠ 2 := ringChar_ne_two_of_neZero_two (F := F)
  have hcard_pts :
      (Nat.card {p : F × F // (curve F).toAffine.Equation p.1 p.2} : ℤ) =
        ∑ x : F, ((quadraticChar F (x ^ 3 - x) : ℤ) + 1) := by
    have heq :
        {p : F × F // (curve F).toAffine.Equation p.1 p.2} ≃
          Σ x : F, {y : F // y ^ 2 = x ^ 3 - x} :=
      { toFun p := ⟨p.val.1, ⟨p.val.2, (equation_iff p.val.1 p.val.2).mp p.property⟩⟩
        invFun q := ⟨(q.1, q.2.val), (equation_iff q.1 q.2.val).mpr q.2.property⟩
        left_inv _ := rfl
        right_inv _ := rfl }
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hfib :
        ({y : F // y ^ 2 = x ^ 3 - x}) ≃ ↥({y : F | y ^ 2 = x ^ 3 - x}.toFinset) :=
      { toFun y := ⟨y.val, by simp [y.property]⟩
        invFun y := ⟨y.val, by simpa using y.property⟩
        left_inv _ := rfl
        right_inv _ := rfl }
    rw [Fintype.card_congr hfib, Fintype.card_coe]
    exact quadraticChar_card_sqrts hF2 (x ^ 3 - x)
  rw [frobeniusTrace_def, pointCount_def, Nat.cast_add, Nat.cast_one, hcard_pts,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_one,
    Nat.card_eq_fintype_card]
  ring

end QuadraticCharFormula

/-! ### Supersingular case: `p ≡ 3 (mod 4)` -/

section ModFourEqThree

/-- For any prime `p ≡ 3 (mod 4)`, the Frobenius trace of `y² = x³ - x` over `ZMod p` is `0`. -/
theorem frobeniusTrace_curveX3SubX_zmod_of_mod_four_eq_three {p : ℕ} [Fact p.Prime]
    (hp : p % 4 = 3) :
    (curve (ZMod p)).frobeniusTrace = 0 := by
  have hp_prime : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by
    intro h2
    subst h2
    norm_num at hp
  have : NeZero (2 : ZMod p) := ⟨by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp_prime.ne_one)⟩
  have hns : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    omega
  have hodd : Function.Odd (fun x : ZMod p ↦ x ^ 3 - x) := fun x ↦ by ring
  rw [frobeniusTrace_curveX3SubX_eq_neg_sum_quadraticChar,
    quadraticChar_sum_comp_eq_zero_of_odd hns hodd, neg_zero]

private lemma frobeniusPowTrace_eq_sum_pow_of_recurrence {R : Type*} [CommRing R]
    {a q : R} {t : ℕ → R} (ht0 : t 0 = 2) (ht1 : t 1 = a)
    (htrec : ∀ n, t (n + 2) = a * t (n + 1) - q * t n)
    {π₁ π₂ : R} (hsum : π₁ + π₂ = a) (hprod : π₁ * π₂ = q) (n : ℕ) :
    t n = π₁ ^ n + π₂ ^ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rw [ht0, pow_zero, pow_zero]; norm_num
    | 1 => simpa using ht1.trans hsum.symm
    | k + 2 =>
      rw [htrec k, ih (k + 1) (by omega), ih k (by omega), ← hsum, ← hprod]
      ring

private lemma neZero_two_of_charP_odd_prime {F : Type*} [Field F] {p : ℕ} (hp : p.Prime)
    [CharP F p] (hp2 : p ≠ 2) : NeZero (2 : F) := ⟨by
  intro h0
  have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp h0
  exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.ne_one)⟩

private lemma curve_baseChange_eq (F K : Type*) [Field F] [Field K] [Algebra F K] :
    (curve F).baseChange K = curve K :=
  map_curve (algebraMap F K)

private lemma star_i_mul_sqrt (p : ℕ) :
    star (Complex.I * (Real.sqrt p : ℂ)) = -(Complex.I * (Real.sqrt p : ℂ)) := by
  rw [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- Over any finite field `F` of characteristic `p ≡ 3 (mod 4)` and order `p ^ t`, the Frobenius
trace of `y² = x³ - x` satisfies `a_{p^t} = π^t + \overline{π}^t` for `π = √(-p) = i√p`. -/
theorem frobeniusTrace_curveX3SubX_of_mod_four_eq_three {F : Type*} [Field F] [Finite F] {p t : ℕ}
    [hp : Fact p.Prime] [CharP F p] (hp4 : p % 4 = 3) (ht : Nat.card F = p ^ t) :
    let π : ℂ := Complex.I * Real.sqrt p
    ((curve F).frobeniusTrace : ℂ) = π ^ t + (star π) ^ t := by
  intro π
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  have hfin : Module.finrank (ZMod p) F = t := by
    have h1 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := F)
    rw [Nat.card_zmod, ht] at h1
    exact (Nat.pow_right_injective hp.out.two_le h1).symm
  have hp2 : p ≠ 2 := by intro h2; subst h2; norm_num at hp4
  have : NeZero (2 : ZMod p) := neZero_two_of_charP_odd_prime hp.out hp2
  have : NeZero (2 : F) := neZero_two_of_charP_odd_prime hp.out hp2
  have hbc : ((curve (ZMod p))⁄F).frobeniusTrace = (curve F).frobeniusTrace := by
    rw [curve_baseChange_eq (ZMod p) F]
  rw [← hbc, ← hfin, ← (curve (ZMod p)).frobeniusPowTrace_finrank F]
  have hstar : star π = -π := star_i_mul_sqrt p
  have hpi_sum : π + star π = 0 := by rw [hstar, add_neg_cancel]
  have hpi_prod : π * star π = (p : ℂ) := by
    have hsq : (Real.sqrt p : ℂ) ^ 2 = p := by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg p)
    rw [hstar]
    calc
      π * (-π) = -(Complex.I ^ 2 * (Real.sqrt p : ℂ) ^ 2) := by dsimp [π]; ring
      _ = -((-1) * (p : ℂ)) := by rw [Complex.I_sq, hsq]
      _ = (p : ℂ) := by ring
  exact frobeniusPowTrace_eq_sum_pow_of_recurrence (R := ℂ)
    (t := fun k ↦ ((curve (ZMod p)).frobeniusPowTrace k : ℂ))
    (a := (0 : ℂ)) (q := (p : ℂ))
    (by rw [frobeniusPowTrace_zero]; norm_num)
    (by
      rw [frobeniusPowTrace_one, frobeniusTrace_curveX3SubX_zmod_of_mod_four_eq_three hp4,
        Int.cast_zero])
    (fun k ↦ by
      have hrec := (curve (ZMod p)).frobeniusPowTrace_add_two k
      rw [frobeniusTrace_curveX3SubX_zmod_of_mod_four_eq_three hp4, Nat.card_zmod] at hrec
      exact_mod_cast hrec)
    hpi_sum hpi_prod _

/-- Over an odd-degree extension of `𝔽_p` (`|F| = p^t`, `t` odd) with `p ≡ 3 (mod 4)`,
`y² = x³ - x` has Frobenius trace `0`. -/
theorem frobeniusTrace_curveX3SubX_of_mod_four_eq_three_odd {F : Type*} [Field F] [Finite F]
    {p t : ℕ} [hp : Fact p.Prime] [CharP F p] (hp4 : p % 4 = 3) (ht : Nat.card F = p ^ t)
    (hodd : Odd t) :
    (curve F).frobeniusTrace = 0 := by
  have hC := frobeniusTrace_curveX3SubX_of_mod_four_eq_three (F := F) hp4 ht
  dsimp only at hC
  rw [star_i_mul_sqrt, hodd.neg_pow, add_neg_cancel] at hC
  exact Int.cast_injective (α := ℂ) (by simpa using hC)

/-- Over an even-degree extension of `𝔽_p` (`|F| = p^t`, `t = 2k`) with `p ≡ 3 (mod 4)`,
`y² = x³ - x` has Frobenius trace `2 * (-p) ^ (t / 2)`. -/
theorem frobeniusTrace_curveX3SubX_of_mod_four_eq_three_even {F : Type*} [Field F] [Finite F]
    {p t : ℕ} [hp : Fact p.Prime] [CharP F p] (hp4 : p % 4 = 3) (ht : Nat.card F = p ^ t)
    (heven : Even t) :
    (curve F).frobeniusTrace = 2 * (-(p : ℤ)) ^ (t / 2) := by
  have hC := frobeniusTrace_curveX3SubX_of_mod_four_eq_three (F := F) hp4 ht
  dsimp only at hC
  obtain ⟨k, hk⟩ := heven
  have hk2 : t = 2 * k := by omega
  have hdiv : t / 2 = k := by omega
  have hpi_sq : (Complex.I * (Real.sqrt p : ℂ)) ^ 2 = -(p : ℂ) := by
    have hsq : (Real.sqrt p : ℂ) ^ 2 = p := by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg p)
    rw [mul_pow, Complex.I_sq, hsq]
    ring
  rw [star_i_mul_sqrt, hk2, pow_mul, pow_mul, neg_sq, hpi_sq] at hC
  rw [hdiv]
  exact Int.cast_injective (α := ℂ) (by push_cast; linear_combination hC)

end ModFourEqThree

/-! ### Ordinary case: `p ≡ 1 (mod 4)` -/

section ModFourEqOne

private def gaussianIUnit : GaussianIntˣ :=
  ⟨⟨0, 1⟩, ⟨0, -1⟩, by ext <;> simp, by ext <;> simp⟩

private lemma gaussianIUnit_pow_four : gaussianIUnit ^ 4 = 1 := by
  ext <;> decide

private lemma gaussianIUnit_orderOf : orderOf gaussianIUnit = 4 := by
  rw [orderOf_eq_iff (by decide : 0 < 4)]
  refine ⟨gaussianIUnit_pow_four, fun m hm4 hm0 hpow ↦ ?_⟩
  have hval : (⟨0, 1⟩ : GaussianInt) ^ m = 1 := by
    simpa [gaussianIUnit] using congrArg (fun u : GaussianIntˣ ↦ (u : GaussianInt)) hpow
  interval_cases m <;> exact absurd hval (by decide)

private lemma isPrimitiveRoot_gaussianI : IsPrimitiveRoot (⟨0, 1⟩ : GaussianInt) 4 := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by decide, fun l hl ↦ ?_⟩
  have hpow : gaussianIUnit ^ l = 1 := Units.ext (by simpa [gaussianIUnit] using hl)
  exact gaussianIUnit_orderOf ▸ orderOf_dvd_of_pow_eq_one hpow

private def zmodFourPowI : Multiplicative (ZMod 4) →* GaussianIntˣ where
  toFun x := gaussianIUnit ^ x.toAdd.val
  map_one' := by simp
  map_mul' x y := by
    change gaussianIUnit ^ (x.toAdd + y.toAdd).val =
      gaussianIUnit ^ x.toAdd.val * gaussianIUnit ^ y.toAdd.val
    rw [ZMod.val_add, ← pow_add]
    have h4 := gaussianIUnit_pow_four
    have hq := Nat.div_add_mod (x.toAdd.val + y.toAdd.val) 4
    conv_rhs => rw [← hq, pow_add, pow_mul, h4, one_pow, one_mul]

private lemma exists_orderFour_mulChar {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1) :
    ∃ χ : MulChar (ZMod p) GaussianInt, orderOf χ = 4 := by
  let _ : Fintype (ZMod p)ˣ := inferInstance
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
  let e : Multiplicative (ZMod (p - 1)) ≃* (ZMod p)ˣ := zmodMulEquivOfGenerator hg hcard
  have hdvd : 4 ∣ p - 1 := by omega
  let hcast : Multiplicative (ZMod (p - 1)) →* Multiplicative (ZMod 4) :=
    AddMonoidHom.toMultiplicative (ZMod.castHom hdvd (ZMod 4))
  let uHom : (ZMod p)ˣ →* GaussianIntˣ := zmodFourPowI.comp (hcast.comp e.symm.toMonoidHom)
  let χ : MulChar (ZMod p) GaussianInt := MulChar.ofUnitHom uHom
  refine ⟨χ, ?_⟩
  have hord_eq : ∀ u : (ZMod p)ˣ, χ (u : ZMod p) = (uHom u : GaussianInt) :=
    fun u ↦ MulChar.ofUnitHom_coe uHom u
  have hχ4 : χ ^ 4 = 1 := by
    apply MulChar.ext
    intro u
    rw [MulChar.pow_apply' χ (by decide), hord_eq, ← Units.val_pow_eq_pow_val]
    have h4 : uHom u ^ 4 = 1 := by
      simp only [uHom, MonoidHom.comp_apply, zmodFourPowI, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [← pow_mul, mul_comm _ 4, pow_mul, gaussianIUnit_pow_four, one_pow]
    rw [h4, Units.val_one, MulChar.one_apply u.isUnit]
  rw [orderOf_eq_iff (by decide : 0 < 4)]
  refine ⟨hχ4, fun m hm4 hm0 hpow ↦ ?_⟩
  have hval : (χ ^ m) (g : ZMod p) = (1 : MulChar (ZMod p) GaussianInt) (g : ZMod p) := by
    rw [hpow]
  rw [MulChar.pow_apply' _ hm0.ne', hord_eq, MulChar.one_apply g.isUnit] at hval
  have hg1 : e (Multiplicative.ofAdd (1 : ZMod (p - 1))) = g := by
    simp [e]
  have hu : uHom g = gaussianIUnit := by
    have h1val : (1 : ZMod 4).val = 1 := by decide
    have hcast1 : hcast (Multiplicative.ofAdd (1 : ZMod (p - 1))) =
        Multiplicative.ofAdd (1 : ZMod 4) := by
      change Multiplicative.ofAdd (ZMod.castHom hdvd (ZMod 4) 1) = _
      rw [map_one]
    simp only [uHom, MonoidHom.comp_apply, ← hg1, MulEquiv.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, MulEquiv.symm_apply_apply, hcast1, zmodFourPowI, MonoidHom.coe_mk,
      OneHom.coe_mk, toAdd_ofAdd, h1val, pow_one]
  rw [hu] at hval
  have hu_pow : gaussianIUnit ^ m = 1 := Units.ext (by simpa [gaussianIUnit] using hval)
  have hdvd_m : 4 ∣ m := gaussianIUnit_orderOf ▸ orderOf_dvd_of_pow_eq_one hu_pow
  exact absurd (Nat.le_of_dvd hm0 hdvd_m) (by omega)

private lemma pow_two_eq_quadraticChar_of_orderOf_eq_four {p : ℕ} [hp : Fact p.Prime]
    (hp4 : p % 4 = 1) {χ : MulChar (ZMod p) GaussianInt} (hχ : orderOf χ = 4) (a : ZMod p) :
    (χ ^ 2) a = ((quadraticChar (ZMod p) a : ℤ) : GaussianInt) := by
  have hp2 : p ≠ 2 := by intro h2; subst h2; norm_num at hp4
  have : NeZero (2 : ZMod p) := neZero_two_of_charP_odd_prime hp.out hp2
  have hF2 : ringChar (ZMod p) ≠ 2 := ringChar_ne_two_of_neZero_two (F := ZMod p)
  have hχ_sq_ne : χ ^ 2 ≠ 1 := fun h ↦ by
    have hd : 4 ∣ 2 := hχ ▸ orderOf_dvd_of_pow_eq_one h
    omega
  have hχ_four : χ ^ 4 = 1 := hχ ▸ pow_orderOf_eq_one χ
  have hsq_unit : ∀ u : (ZMod p)ˣ, (χ ^ 2) u = 1 ∨ (χ ^ 2) u = -1 := by
    intro u
    have h2u : ((χ ^ 2) u) ^ 2 = 1 := by
      rw [MulChar.pow_apply' χ two_ne_zero, ← pow_mul, show 2 * 2 = 4 by rfl,
        ← MulChar.pow_apply' χ (by decide), hχ_four, MulChar.one_apply u.isUnit]
    exact sq_eq_one_iff.mp h2u
  let _ : Fintype (ZMod p)ˣ := inferInstance
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hg_nat : ∀ u : (ZMod p)ˣ, ∃ m : ℕ, g ^ m = u := fun u ↦ by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
    have hord : 0 < (orderOf g : ℤ) := Int.natCast_pos.mpr (orderOf_pos g)
    refine ⟨(k % (orderOf g : ℤ)).toNat, ?_⟩
    rw [← hk, ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k hord.ne'),
      zpow_mod_orderOf]
  have hχ2_g : (χ ^ 2) g = -1 := by
    rcases hsq_unit g with h1 | hm1
    · exfalso
      apply hχ_sq_ne
      apply MulChar.ext
      intro u
      obtain ⟨m, hm⟩ := hg_nat u
      rw [← hm, MulChar.pow_apply' χ two_ne_zero, Units.val_pow_eq_pow_val, map_pow]
      have hχg : (χ g) ^ 2 = 1 := by rwa [← MulChar.pow_apply' χ two_ne_zero]
      rw [← pow_mul, mul_comm m 2, pow_mul, hχg, one_pow]
      exact (MulChar.one_apply (g ^ m).isUnit).symm
    · exact hm1
  have hq_g : quadraticChar (ZMod p) g = -1 := by
    rcases quadraticChar_dichotomy (g.ne_zero) with h1 | hm1
    · exfalso
      apply quadraticChar_ne_one hF2
      apply MulChar.ext
      intro u
      obtain ⟨m, hm⟩ := hg_nat u
      rw [← hm, Units.val_pow_eq_pow_val, map_pow, h1, one_pow]
      exact (MulChar.one_apply (g ^ m).isUnit).symm
    · exact hm1
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    obtain ⟨m, hm⟩ := hg_nat u
    rw [← hm, MulChar.pow_apply' χ two_ne_zero, Units.val_pow_eq_pow_val, map_pow, map_pow,
      ← pow_mul, mul_comm m 2, pow_mul]
    have hχg_sq : χ (g : ZMod p) ^ 2 = (-1 : GaussianInt) := by
      simpa [MulChar.pow_apply' χ two_ne_zero] using hχ2_g
    rw [hχg_sq, hq_g]
    push_cast
    rfl
  · rw [MulChar.pow_apply' χ two_ne_zero, MulChar.map_nonunit χ ha, zero_pow two_ne_zero,
      MulChar.map_nonunit (quadraticChar (ZMod p)) ha, Int.cast_zero]

private lemma star_apply_eq_pow_three_of_orderOf_eq_four {p : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) GaussianInt} (hχ : orderOf χ = 4) (a : ZMod p) :
    star (χ a) = (χ ^ 3) a := by
  by_cases ha : IsUnit a
  · have hχ4 : χ ^ 4 = 1 := hχ ▸ pow_orderOf_eq_one χ
    have h4 : χ a ^ 4 = 1 := by
      rw [← MulChar.pow_apply' χ (by decide), hχ4, MulChar.one_apply ha]
    have hnorm : (χ a).norm = 1 := by
      have hn : ((χ a).norm : ℤ) ^ 4 = 1 := by
        have h1 : (χ a ^ 4).norm = (1 : GaussianInt).norm := congrArg Zsqrtd.norm h4
        have hpow : (χ a ^ 4).norm = (χ a).norm ^ 4 := by
          simp only [pow_succ, pow_zero, one_mul, Zsqrtd.norm_mul]
        rw [hpow, Zsqrtd.norm_one] at h1
        exact h1
      have hnn := GaussianInt.norm_nonneg (χ a)
      have hsq : ((χ a).norm ^ 2) ^ 2 = 1 ^ 2 := by linear_combination hn
      have hsq1 : (χ a).norm ^ 2 = 1 := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
        · exact h
        · exfalso; nlinarith [sq_nonneg (χ a).norm]
      rcases sq_eq_one_iff.mp hsq1 with h | h
      · exact h
      · omega
    have hmul : χ a * star (χ a) = 1 := by
      rw [← Zsqrtd.norm_eq_mul_conj]
      exact_mod_cast hnorm
    have hmul3 : χ a * (χ ^ 3) a = 1 := by
      rw [MulChar.pow_apply' _ (by decide), ← pow_succ', show 3 + 1 = 4 by rfl, h4]
    have ha_ne : χ a ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hmul
      exact one_ne_zero hmul.symm
    exact mul_left_cancel₀ ha_ne (hmul.trans hmul3.symm)
  · rw [MulChar.map_nonunit _ ha, star_zero, MulChar.pow_apply' _ (by decide),
      MulChar.map_nonunit _ ha, zero_pow (by decide)]

private lemma gaussianInt_prime_sq_add_sq_unique {p : ℕ} [Fact p.Prime] {a b : ℤ} {n m : ℕ}
    (hab : a ^ 2 + b ^ 2 = p) (hp_eq : p = 4 * m ^ 2 + (2 * n + 1) ^ 2)
    (hb_even : Even b) :
    a ^ 2 = ((2 * n + 1 : ℤ) ^ 2) ∧ b ^ 2 = ((2 * m : ℤ) ^ 2) := by
  have hp_prime : p.Prime := Fact.out
  let x : GaussianInt := ⟨a, b⟩
  let z : GaussianInt := ⟨(2 * n + 1 : ℤ), (2 * m : ℤ)⟩
  have hxnorm : x.norm = p := by
    rw [Zsqrtd.norm]
    simpa [x, sq] using hab
  have hznorm : z.norm = p := by
    rw [Zsqrtd.norm]
    have hz_eq : ((2 * n + 1 : ℤ) ^ 2 + (2 * m : ℤ) ^ 2 : ℤ) = p := by
      have : (4 * m ^ 2 + (2 * n + 1) ^ 2 : ℕ) = p := hp_eq.symm
      zify at this
      linear_combination this
    simpa [z, sq] using hz_eq
  have hx_irred : Irreducible x := by
    refine ⟨?_, fun u v huv ↦ ?_⟩
    · intro hunit
      rcases hunit with ⟨w, hw⟩
      have hmul := congrArg Zsqrtd.norm (Units.mul_inv w)
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_one, hw, hxnorm] at hmul
      have hw_nn := GaussianInt.norm_nonneg ((w⁻¹ : GaussianIntˣ) : GaussianInt)
      have hpos : 0 < ((w⁻¹ : GaussianIntˣ) : GaussianInt).norm := by
        by_contra hle
        have h0 : ((w⁻¹ : GaussianIntˣ) : GaussianInt).norm = 0 := by omega
        rw [h0, mul_zero] at hmul
        exact one_ne_zero hmul.symm
      have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp_prime.two_le
      nlinarith
    · have hnorm_prod : u.norm * v.norm = p := by
        rw [← Zsqrtd.norm_mul, ← huv, hxnorm]
      have hun := GaussianInt.norm_nonneg u
      have hvn := GaussianInt.norm_nonneg v
      have hdvd : u.norm.natAbs ∣ p :=
        ⟨v.norm.natAbs, by rw [← Int.natAbs_mul, hnorm_prod, Int.natAbs_natCast]⟩
      rcases (Nat.dvd_prime hp_prime).mp hdvd with hu1 | hu_p
      · left
        have hu1' : u.norm = 1 := by omega
        refine IsUnit.of_mul_eq_one (star u) ?_
        rw [← Zsqrtd.norm_eq_mul_conj]
        exact_mod_cast hu1'
      · right
        have hu_eq : u.norm = p := by omega
        rw [hu_eq] at hnorm_prod
        have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
        have hvp : v.norm = 1 := mul_left_cancel₀ hp0 (by rw [hnorm_prod, mul_one])
        refine IsUnit.of_mul_eq_one (star v) ?_
        rw [← Zsqrtd.norm_eq_mul_conj]
        exact_mod_cast hvp
  have hx_prime : Prime x := UniqueFactorizationMonoid.irreducible_iff_prime.mp hx_irred
  have hx_dvd : x ∣ z * star z := by
    have hzz : z * star z = (p : GaussianInt) := by
      rw [← Zsqrtd.norm_eq_mul_conj, hznorm]
      rfl
    have hxx : x * star x = (p : GaussianInt) := by
      rw [← Zsqrtd.norm_eq_mul_conj, hxnorm]
      rfl
    rw [hzz, ← hxx]
    exact dvd_mul_right x (star x)
  have hcase : x ∣ z ∨ x ∣ star z := hx_prime.dvd_or_dvd hx_dvd
  have check_assoc (w : GaussianInt) (hw_norm : w.norm = p) (hw_re_odd : Odd w.re)
      (hw_im_even : Even w.im) (hdvd : x ∣ w) :
      a ^ 2 = w.re ^ 2 ∧ b ^ 2 = w.im ^ 2 := by
    rcases hdvd with ⟨q, hq⟩
    have hqnorm : q.norm = 1 := by
      have hmul := congrArg Zsqrtd.norm hq
      rw [Zsqrtd.norm_mul, hw_norm, hxnorm] at hmul
      have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
      exact mul_left_cancel₀ hp0 (by linear_combination -hmul)
    have hq_sq : q.re ^ 2 + q.im ^ 2 = 1 := by
      simpa [Zsqrtd.norm, sq] using hqnorm
    have hr1 : -1 ≤ q.re := by
      by_contra hlt
      have hlt2 : q.re ≤ -2 := by omega
      nlinarith [sq_nonneg q.im]
    have hr2 : q.re ≤ 1 := by
      by_contra hgt
      have hgt2 : 2 ≤ q.re := by omega
      nlinarith [sq_nonneg q.im]
    have hi1 : -1 ≤ q.im := by
      by_contra hlt
      have hlt2 : q.im ≤ -2 := by omega
      nlinarith [sq_nonneg q.re]
    have hi2 : q.im ≤ 1 := by
      by_contra hgt
      have hgt2 : 2 ≤ q.im := by omega
      nlinarith [sq_nonneg q.re]
    have hq_cases : (q.re = 1 ∧ q.im = 0) ∨ (q.re = -1 ∧ q.im = 0) ∨
        (q.re = 0 ∧ q.im = 1) ∨ (q.re = 0 ∧ q.im = -1) := by
      interval_cases q.re <;> interval_cases q.im <;> simp_all
    rcases hq_cases with ⟨hr, hi⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩
    · have ha' : w.re = a := by
        have := congrArg Zsqrtd.re hq; simpa [x, hr, hi] using this
      have hb' : w.im = b := by
        have := congrArg Zsqrtd.im hq; simpa [x, hr, hi] using this
      rw [ha', hb']; exact ⟨rfl, rfl⟩
    · have ha' : w.re = -a := by
        have := congrArg Zsqrtd.re hq; simpa [x, hr, hi] using this
      have hb' : w.im = -b := by
        have := congrArg Zsqrtd.im hq; simpa [x, hr, hi] using this
      rw [ha', hb', neg_sq, neg_sq]; exact ⟨rfl, rfl⟩
    · exfalso
      have hw' : w.re = -b := by
        have := congrArg Zsqrtd.re hq; simpa [x, hr, hi] using this
      rw [hw'] at hw_re_odd
      exact Int.not_even_iff_odd.mpr hw_re_odd hb_even.neg
    · exfalso
      have hw' : w.re = b := by
        have := congrArg Zsqrtd.re hq; simpa [x, hr, hi] using this
      rw [hw'] at hw_re_odd
      exact Int.not_even_iff_odd.mpr hw_re_odd hb_even
  rcases hcase with hz | hzs
  · exact check_assoc z hznorm ⟨n, rfl⟩ ⟨m, by dsimp [z]; ring⟩ hz
  · have h := check_assoc (star z) (by simpa [Zsqrtd.norm_conj] using hznorm)
      ⟨n, rfl⟩ ⟨-m, by simp [z]; ring⟩ hzs
    simpa [z] using h

/-- For any prime `p ≡ 1 (mod 4)` written as `p = 4 * m ^ 2 + (2 * n + 1) ^ 2` (`m, n : ℕ`),
the Frobenius trace of `y² = x³ - x` over `ZMod p` equals `2 * (-1) ^ (n + m) * (2 * n + 1)`. -/
theorem frobeniusTrace_curveX3SubX_zmod_of_mod_four_eq_one {p m n : ℕ} [hp : Fact p.Prime]
    (hp4 : p % 4 = 1) (hp_eq : p = 4 * m ^ 2 + (2 * n + 1) ^ 2) :
    (curve (ZMod p)).frobeniusTrace = 2 * (-1 : ℤ) ^ (n + m) * (2 * n + 1) := by
  have hp_prime : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by intro h2; subst h2; norm_num at hp4
  have : NeZero (2 : ZMod p) := neZero_two_of_charP_odd_prime hp_prime hp2
  obtain ⟨χ, hχ⟩ := exists_orderFour_mulChar (p := p) hp4
  let χ₂ : MulChar (ZMod p) GaussianInt :=
    (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom GaussianInt)
  have hχ₂_eq : χ ^ 2 = χ₂ := by
    apply MulChar.ext
    intro a
    exact pow_two_eq_quadraticChar_of_orderOf_eq_four hp4 hχ a
  have hχ_four : χ ^ 4 = 1 := hχ ▸ pow_orderOf_eq_one χ
  have hneg1 : quadraticChar (ZMod p) (-1) = 1 :=
    (quadraticChar_one_iff_isSquare (by norm_num)).mpr
      ((ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega))
  -- Step 1: express Frobenius trace in `ℤ[i]` as `π₀ + star π₀` where `π₀ = -χ(-1) * J(χ, χ)`.
  have hχ_three : ∀ a : ZMod p, (χ ^ 3) a = star (χ a) :=
    fun a ↦ (star_apply_eq_pow_three_of_orderOf_eq_four hχ a).symm
  have hχ₂_neg1 : χ₂ (-1) = 1 := by
    simp [χ₂, hneg1]
  have hS :
      ∑ x : ZMod p, ((quadraticChar (ZMod p) (x ^ 3 - x) : ℤ) : GaussianInt) =
        jacobiSum χ χ₂ + star (jacobiSum χ χ₂) := by
    have hterm :
        ∀ x : ZMod p,
          ((quadraticChar (ZMod p) (x ^ 3 - x) : ℤ) : GaussianInt) =
            χ (x ^ 2) * χ₂ (x ^ 2 - 1) := by
      intro x
      have hx3 : x ^ 3 - x = x * (x ^ 2 - 1) := by ring
      have h1 : ((quadraticChar (ZMod p) (x ^ 3 - x) : ℤ) : GaussianInt) = χ₂ (x ^ 3 - x) := rfl
      rw [h1, hx3, map_mul, ← hχ₂_eq, MulChar.pow_apply' _ two_ne_zero, ← map_pow]
    simp_rw [hterm]
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (ZMod p)) (fun x : ZMod p ↦ x ^ 2)
      (fun x ↦ χ (x ^ 2) * χ₂ (x ^ 2 - 1))]
    have hfib :
        ∀ t : ZMod p,
          ∑ x ∈ Finset.univ.filter (fun x : ZMod p ↦ x ^ 2 = t),
              χ (x ^ 2) * χ₂ (x ^ 2 - 1) =
            χ t * χ₂ (1 - t) + star (χ t * χ₂ (1 - t)) := by
      intro t
      have hcongr :
          ∑ x ∈ Finset.univ.filter (fun x : ZMod p ↦ x ^ 2 = t),
              χ (x ^ 2) * χ₂ (x ^ 2 - 1) =
            ∑ _x ∈ Finset.univ.filter (fun x : ZMod p ↦ x ^ 2 = t),
              (χ t * χ₂ (t - 1)) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Finset.mem_filter] at hx
        rw [hx.2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      have hcard_t :
          ((Finset.univ.filter (fun x : ZMod p ↦ x ^ 2 = t)).card : GaussianInt) =
            χ₂ t + 1 := by
        have hF2 : ringChar (ZMod p) ≠ 2 := ringChar_ne_two_of_neZero_two (F := ZMod p)
        have hcs := quadraticChar_card_sqrts hF2 t
        have hfeq : Finset.univ.filter (fun x : ZMod p ↦ x ^ 2 = t) =
            {x : ZMod p | x ^ 2 = t}.toFinset := by
          ext x
          simp
        rw [hfeq]
        have hcs' : ((#{x : ZMod p | x ^ 2 = t}.toFinset : ℕ) : GaussianInt) =
            ((quadraticChar (ZMod p) t + 1 : ℤ) : GaussianInt) := by
          exact_mod_cast hcs
        simpa [χ₂] using hcs'
      rw [hcard_t]
      have hneg_sub : χ₂ (t - 1) = χ₂ (1 - t) := by
        rw [show t - 1 = (-1) * (1 - t) by ring, map_mul, hχ₂_neg1, one_mul]
      have hstar_χ2 : star (χ₂ (1 - t)) = χ₂ (1 - t) :=
        star_intCast _
      have hmul_χ : (χ₂ t + 1) * χ t = χ t + star (χ t) := by
        rw [add_mul, one_mul, ← hχ₂_eq, ← MulChar.mul_apply, ← pow_succ, show 2 + 1 = 3 by rfl,
          hχ_three, add_comm]
      rw [hneg_sub, ← mul_assoc, hmul_χ, add_mul, star_mul, hstar_χ2, mul_comm (χ₂ (1 - t))]
    simp_rw [hfib]
    rw [Finset.sum_add_distrib, ← star_sum]
    rfl
  -- Step 2: relate `J(χ, χ₂)` to `χ(-1) * J(χ, χ)`.
  have hjac : jacobiSum χ χ₂ = χ (-1) * jacobiSum χ χ := by
    have hmul : jacobiSum χ χ = χ (-1) * jacobiSum χ (χ * χ)⁻¹ :=
      MulChar.jacobiSum_eq_mul_inv_right χ χ
    have hχ2_inv : (χ * χ)⁻¹ = χ₂ := by
      rw [← sq, hχ₂_eq]
      apply inv_eq_of_mul_eq_one_right
      rw [← hχ₂_eq, ← pow_add, show 2 + 2 = 4 by rfl, hχ_four]
    rw [hχ2_inv] at hmul
    calc jacobiSum χ χ₂
      _ = (χ (-1) * χ (-1)) * jacobiSum χ χ₂ := by
          rw [MulChar.apply_neg_one_mul_self, one_mul]
      _ = χ (-1) * (χ (-1) * jacobiSum χ χ₂) := mul_assoc _ _ _
      _ = χ (-1) * jacobiSum χ χ := by rw [← hmul]
  let π₀ : GaussianInt := -(χ (-1) * jacobiSum χ χ)
  have htrace_eq : ((curve (ZMod p)).frobeniusTrace : GaussianInt) = π₀ + star π₀ := by
    have h1 := congrArg (Int.cast (R := GaussianInt))
      (frobeniusTrace_curveX3SubX_eq_neg_sum_quadraticChar (ZMod p))
    rw [Int.cast_neg, Int.cast_sum] at h1
    change ((curve (ZMod p)).frobeniusTrace : GaussianInt) =
      -(∑ x : ZMod p, ((quadraticChar (ZMod p) (x ^ 3 - x) : ℤ) : GaussianInt)) at h1
    rw [h1, hS, hjac]
    simp only [π₀, star_neg, neg_add_rev, add_comm]
  have htrace_re : (curve (ZMod p)).frobeniusTrace = 2 * π₀.re := by
    have hre := congrArg Zsqrtd.re htrace_eq
    change (curve (ZMod p)).frobeniusTrace = π₀.re + (star π₀).re at hre
    rw [Zsqrtd.re_star] at hre
    linarith
  -- Step 3: norm of `π₀` is `p`, via complex Weil norm of `J(χ, χ)`.
  have hπ₀_norm : π₀.norm = p := by
    let χc : MulChar (ZMod p) ℂ := χ.ringHomComp GaussianInt.toComplex
    have hχc_ord : orderOf χc = 4 :=
      (MulChar.orderOf_ringHomComp GaussianInt.toComplex_injective χ).trans hχ
    have hχc_ne1 : χc ≠ 1 := fun h ↦ by
      rw [h, orderOf_one] at hχc_ord
      omega
    have hχc_sq_ne1 : χc * χc ≠ 1 := fun h ↦ by
      have hd : 4 ∣ 2 := hχc_ord ▸ orderOf_dvd_of_pow_eq_one (by simpa [sq] using h)
      omega
    have hnormSq : Complex.normSq (jacobiSum χc χc) = p := by
      simpa [ZMod.card] using MulChar.normSq_jacobiSum hχc_ne1 hχc_ne1 hχc_sq_ne1
    have hjac_cast : ((jacobiSum χ χ : GaussianInt) : ℂ) = jacobiSum χc χc := by
      simpa [χc] using (jacobiSum_ringHomComp χ χ GaussianInt.toComplex).symm
    have hJ_norm : (jacobiSum χ χ).norm = p := by
      apply Int.cast_injective (α := ℝ)
      rw [GaussianInt.intCast_real_norm, hjac_cast, hnormSq]
      simp
    have hneg1_norm : (χ (-1)).norm = 1 := by
      have hmul := congrArg Zsqrtd.norm (MulChar.apply_neg_one_mul_self χ)
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_one] at hmul
      have hnn := GaussianInt.norm_nonneg (χ (-1))
      rcases sq_eq_one_iff.mp (by simpa [sq] using hmul) with h | h
      · exact h
      · omega
    calc π₀.norm
      _ = (χ (-1) * jacobiSum χ χ).norm := Zsqrtd.norm_neg _
      _ = (χ (-1)).norm * (jacobiSum χ χ).norm := Zsqrtd.norm_mul _ _
      _ = 1 * p := by rw [hneg1_norm, hJ_norm]
      _ = p := one_mul _
  -- Step 4: quartic congruence `(1 + i)^3 ∣ 1 - π₀` gives parity and mod-4 sign.
  have hdvd3 : (1 + (⟨0, 1⟩ : GaussianInt)) ^ 3 ∣ 1 - π₀ := by
    have hd := TauCeti.one_add_pow_three_dvd_apply_neg_one_mul_jacobiSum_add_one
      hχ_four (by rw [ZMod.card]; omega) isPrimitiveRoot_gaussianI
    simpa [π₀, sub_eq_add_neg, add_comm] using hd
  have hdvd4 : (4 : GaussianInt) ∣ (1 - π₀) * (1 + ⟨0, 1⟩) :=
    (TauCeti.one_add_pow_three_dvd_iff_four_dvd_mul (by decide) (by decide)).mp hdvd3
  obtain ⟨q, hq⟩ := hdvd4
  have hre4 : 4 ∣ 1 - π₀.re + π₀.im := by
    have h := congrArg Zsqrtd.re hq
    have hre_calc : ((1 - π₀) * (1 + (⟨0, 1⟩ : GaussianInt))).re = 1 - π₀.re + π₀.im := by
      simp [Zsqrtd.re_mul]
    rw [hre_calc] at h
    exact ⟨q.re, by simpa [Zsqrtd.re_mul] using h⟩
  have him4 : 4 ∣ 1 - π₀.re - π₀.im := by
    have h := congrArg Zsqrtd.im hq
    have him_calc : ((1 - π₀) * (1 + (⟨0, 1⟩ : GaussianInt))).im = 1 - π₀.re - π₀.im := by
      simp [Zsqrtd.im_mul]
      ring
    rw [him_calc] at h
    exact ⟨q.im, by simpa [Zsqrtd.im_mul] using h⟩
  have ha_odd : Odd π₀.re := by
    have h1 : (4 : ℤ) ∣ 2 * (1 - π₀.re) := by
      have : 2 * (1 - π₀.re) = (1 - π₀.re + π₀.im) + (1 - π₀.re - π₀.im) := by ring
      rw [this]
      exact dvd_add hre4 him4
    rcases h1 with ⟨k, hk⟩
    exact ⟨-k, by omega⟩
  have hab_sq : π₀.re ^ 2 + π₀.im ^ 2 = p := by
    simpa [Zsqrtd.norm, sq] using hπ₀_norm
  have hb_even : Even π₀.im := by
    have hp_odd : Odd (p : ℤ) := by
      have : p % 2 = 1 := by omega
      exact Int.odd_iff.mpr (by omega)
    rcases ha_odd with ⟨u, hu⟩
    by_contra hnot
    obtain ⟨v, hv⟩ := Int.not_even_iff_odd.mp hnot
    have hmod : (π₀.re ^ 2 + π₀.im ^ 2) % 2 = 0 := by
      rw [hu, hv]; omega
    rw [hab_sq] at hmod
    omega
  obtain ⟨ha_sq, hb_sq⟩ := gaussianInt_prime_sq_add_sq_unique hab_sq hp_eq hb_even
  have hb_mod : (π₀.im - (2 * m : ℤ)) % 4 = 0 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb_sq with hb | hb <;> omega
  have ha_mod : (π₀.re + 2 * (m : ℤ) - 1) % 4 = 0 := by
    rcases him4 with ⟨k, hk⟩
    omega
  have ha_val : π₀.re = (-1 : ℤ) ^ (n + m) * (2 * n + 1) := by
    have ha_pm := sq_eq_sq_iff_eq_or_eq_neg.mp ha_sq
    have hpow_nm : ∀ k l : ℕ, ((-1 : ℤ) ^ (k + l) * (2 * k + 1) + 2 * l - 1) % 4 = 0 := by
      intro k l
      rcases Nat.even_or_odd k with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
        rcases Nat.even_or_odd l with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · have h1 : (-1 : ℤ) ^ ((a + a) + (b + b)) = 1 := by
          rw [show (a + a) + (b + b) = 2 * (a + b) by omega, pow_mul]; norm_num
        rw [h1]; omega
      · have h1 : (-1 : ℤ) ^ ((a + a) + (2 * b + 1)) = -1 := by
          rw [show (a + a) + (2 * b + 1) = 2 * (a + b) + 1 by omega, pow_add, pow_mul]; norm_num
        rw [h1]; omega
      · have h1 : (-1 : ℤ) ^ ((2 * a + 1) + (b + b)) = -1 := by
          rw [show (2 * a + 1) + (b + b) = 2 * (a + b) + 1 by omega, pow_add, pow_mul]; norm_num
        rw [h1]; omega
      · have h1 : (-1 : ℤ) ^ ((2 * a + 1) + (2 * b + 1)) = 1 := by
          rw [show (2 * a + 1) + (2 * b + 1) = 2 * (a + b + 1) by omega, pow_mul]; norm_num
        rw [h1]; omega
    have htarget := hpow_nm n m
    rcases Nat.even_or_odd (n + m) with hev | hod
    · rw [hev.neg_one_pow] at htarget ⊢
      rcases ha_pm with ha | ha <;> omega
    · rw [hod.neg_one_pow] at htarget ⊢
      rcases ha_pm with ha | ha <;> omega
  rw [htrace_re, ha_val]
  ring

/-- Over any finite field `F` of characteristic `p ≡ 1 (mod 4)` with order `p ^ t` and
`p = 4 * m ^ 2 + (2 * n + 1) ^ 2`, the Frobenius trace of `y² = x³ - x` satisfies
`a_{p^t} = π^t + \overline{π}^t` in `ℤ[i]`, where `π = (-1)^{n+m}(2n+1) + 2mi`. -/
theorem frobeniusTrace_curveX3SubX_of_mod_four_eq_one_gaussianInt {F : Type*} [Field F] [Finite F]
    {p t m n : ℕ} [hp : Fact p.Prime] [CharP F p] (hp4 : p % 4 = 1)
    (ht : Nat.card F = p ^ t) (hp_eq : p = 4 * m ^ 2 + (2 * n + 1) ^ 2) :
    let π : GaussianInt := ⟨(-1 : ℤ) ^ (n + m) * (2 * n + 1), (2 * m : ℤ)⟩
    ((curve F).frobeniusTrace : GaussianInt) = π ^ t + (star π) ^ t := by
  intro π
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  have hfin : Module.finrank (ZMod p) F = t := by
    have h1 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := F)
    rw [Nat.card_zmod, ht] at h1
    exact (Nat.pow_right_injective hp.out.two_le h1).symm
  have hp2 : p ≠ 2 := by intro h2; subst h2; norm_num at hp4
  have : NeZero (2 : ZMod p) := neZero_two_of_charP_odd_prime hp.out hp2
  have : NeZero (2 : F) := neZero_two_of_charP_odd_prime hp.out hp2
  have hbc : ((curve (ZMod p))⁄F).frobeniusTrace = (curve F).frobeniusTrace := by
    rw [curve_baseChange_eq (ZMod p) F]
  rw [← hbc, ← hfin, ← (curve (ZMod p)).frobeniusPowTrace_finrank F]
  have hpi_sum : π + star π = ((2 * (-1 : ℤ) ^ (n + m) * (2 * n + 1) : ℤ) : GaussianInt) := by
    ext
    · simp only [π, Zsqrtd.re_add, Zsqrtd.re_star, Zsqrtd.re_intCast]
      ring
    · simp only [π, Zsqrtd.im_add, Zsqrtd.im_star, Zsqrtd.im_intCast]
      ring
  have hpi_prod : π * star π = (p : GaussianInt) := by
    rw [← Zsqrtd.norm_eq_mul_conj]
    have hn : π.norm = (p : ℤ) := by
      have hsq_sign : ((-1 : ℤ) ^ (n + m)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      have hπ_re : π.re ^ 2 = (2 * n + 1 : ℤ) ^ 2 := by
        dsimp [π]
        rw [mul_pow, hsq_sign, one_mul]
      have hπ_im : π.im ^ 2 = 4 * (m : ℤ) ^ 2 := by
        dsimp [π]
        ring
      have h_eq : (4 * m ^ 2 + (2 * n + 1) ^ 2 : ℤ) = p := by exact_mod_cast hp_eq.symm
      rw [Zsqrtd.norm_def,
        show π.re * π.re - (-1) * π.im * π.im = π.re ^ 2 + π.im ^ 2 by ring,
        hπ_re, hπ_im, add_comm]
      exact h_eq
    exact_mod_cast hn
  exact frobeniusPowTrace_eq_sum_pow_of_recurrence (R := GaussianInt)
    (t := fun k ↦ ((curve (ZMod p)).frobeniusPowTrace k : GaussianInt))
    (a := ((2 * (-1 : ℤ) ^ (n + m) * (2 * n + 1) : ℤ) : GaussianInt)) (q := (p : GaussianInt))
    (by simp)
    (by
      rw [frobeniusPowTrace_one, frobeniusTrace_curveX3SubX_zmod_of_mod_four_eq_one hp4 hp_eq])
    (fun k ↦ by
      have hrec := (curve (ZMod p)).frobeniusPowTrace_add_two k
      rw [frobeniusTrace_curveX3SubX_zmod_of_mod_four_eq_one hp4 hp_eq, Nat.card_zmod] at hrec
      have hrec' := congrArg (Int.cast (R := GaussianInt)) hrec
      simpa using hrec')
    hpi_sum hpi_prod _

/-- Complex form of `frobeniusTrace_curveX3SubX_of_mod_four_eq_one_gaussianInt`: over any finite
field `F` of characteristic `p ≡ 1 (mod 4)` with order `p ^ t` and
`p = 4 * m ^ 2 + (2 * n + 1) ^ 2`, `a_{p^t} = π^t + \overline{π}^t` in `ℂ` where
`π = (-1)^{n+m}(2n+1) + 2mi`. -/
theorem frobeniusTrace_curveX3SubX_of_mod_four_eq_one {F : Type*} [Field F] [Finite F]
    {p t m n : ℕ} [Fact p.Prime] [CharP F p] (hp4 : p % 4 = 1)
    (ht : Nat.card F = p ^ t) (hp_eq : p = 4 * m ^ 2 + (2 * n + 1) ^ 2) :
    let π : ℂ := ((-1 : ℤ) ^ (n + m) * (2 * n + 1) : ℤ) + (2 * m : ℤ) * Complex.I
    ((curve F).frobeniusTrace : ℂ) = π ^ t + (star π) ^ t := by
  intro π
  have hG := congrArg GaussianInt.toComplex
    (frobeniusTrace_curveX3SubX_of_mod_four_eq_one_gaussianInt (F := F) hp4 ht hp_eq)
  simpa [π, GaussianInt.toComplex_def'] using hG

end ModFourEqOne

/-! ### Equivalence between `y² = 2x(1 + x²)`, `Y² = X³ + 4X`, and `y² = x³ - x` -/

section TwoMulXCurveIso

/-- Over any field `K` with `2 ≠ 0`, the affine curve `y² = 2x(1 + x²)` is in bijection with the
affine points of `WeierstrassCurve.shortCurve 4 0 : Y² = X³ + 4X` via `(x, y) ↦ (2x, 2y)`. -/
def twoMulXOneAddXSqEquivShortCurveFourZero (K : Type*) [Field K] [NeZero (2 : K)] :
    {p : K × K // p.2 ^ 2 = 2 * p.1 * (1 + p.1 ^ 2)} ≃
      {p : K × K // (shortCurve (4 : K) 0).toAffine.Equation p.1 p.2} where
  toFun p := ⟨(2 * p.val.1, 2 * p.val.2), by
    rw [shortCurve_equation_iff]
    linear_combination 4 * p.property⟩
  invFun q := ⟨(q.val.1 / 2, q.val.2 / 2), by
    have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
    have hq := (shortCurve_equation_iff 4 0 q.val.1 q.val.2).mp q.property
    field_simp
    linear_combination hq⟩
  left_inv p := by
    have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
    ext <;> simp [mul_div_cancel_left₀ _ h2]
  right_inv q := by
    have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
    ext <;> simp [mul_div_cancel₀ _ h2]

@[simp]
theorem twoMulXOneAddXSqEquivShortCurveFourZero_apply (K : Type*) [Field K] [NeZero (2 : K)]
    (p : {p : K × K // p.2 ^ 2 = 2 * p.1 * (1 + p.1 ^ 2)}) :
    (twoMulXOneAddXSqEquivShortCurveFourZero K p).val = (2 * p.val.1, 2 * p.val.2) := rfl

@[simp]
theorem twoMulXOneAddXSqEquivShortCurveFourZero_symm_apply (K : Type*) [Field K] [NeZero (2 : K)]
    (q : {p : K × K // (shortCurve (4 : K) 0).toAffine.Equation p.1 p.2}) :
    ((twoMulXOneAddXSqEquivShortCurveFourZero K).symm q).val = (q.val.1 / 2, q.val.2 / 2) := rfl

/-- When `-1` is a square in a field `K` with `2 ≠ 0` (`i² = -1`), `(1 + i)⁴ = -4`, so the pure
scaling `(1 + i)⁻¹` transforms `y² = x³ - x` into `Y² = X³ + 4X`. -/
theorem scaleHom_inv_curveX3SubX_eq_shortCurve_four_zero {K : Type*} [Field K] [NeZero (2 : K)]
    {i : K} (hi : i ^ 2 = -1) (hne : 1 + i ≠ 0 :=
      fun h ↦ NeZero.ne (2 : K) (by linear_combination (1 - i) * h + hi)) :
    VariableChange.scaleHom (Units.mk0 (1 + i) hne)⁻¹ • curve K = shortCurve (4 : K) 0 := by
  have h1i : (1 + i) ^ 4 = (-4 : K) := by linear_combination (i ^ 2 + 4 * i + 5) * hi
  have hcurve : curve K = shortCurve (-1 : K) 0 := by ext <;> simp
  rw [hcurve, VariableChange.scaleHom_smul_shortCurve, inv_inv, mul_zero]
  simp [h1i]

/-- Over any field `K` with `2 ≠ 0` and `-1` a square, `Nat.card` of the affine solutions to
`y² = 2x(1 + x²)` plus one equals `(curve K).pointCount`. -/
theorem card_twoMulXOneAddXSq_eq_pointCount_curveX3SubX {K : Type*} [Field K]
    [NeZero (2 : K)] (hsq : IsSquare (-1 : K)) :
    Nat.card {p : K × K // p.2 ^ 2 = 2 * p.1 * (1 + p.1 ^ 2)} + 1 = (curve K).pointCount := by
  obtain ⟨i, hi⟩ := hsq
  have hi2 : i ^ 2 = -1 := by linear_combination -hi
  have hvc := scaleHom_inv_curveX3SubX_eq_shortCurve_four_zero hi2
  have h1 : (shortCurve (4 : K) 0).pointCount = (curve K).pointCount := by
    rw [← hvc, variableChange_pointCount]
  rw [← h1, pointCount_def, Nat.card_congr (twoMulXOneAddXSqEquivShortCurveFourZero K)]

/-- Over a finite field `F` with `2 ≠ 0` and `-1` a square, `shortCurve 4 0` and `curve F` have the
same Frobenius trace. -/
theorem frobeniusTrace_shortCurve_four_zero {F : Type*} [Field F] [Finite F] [NeZero (2 : F)]
    (hsq : IsSquare (-1 : F)) :
    (shortCurve (4 : F) 0).frobeniusTrace = (curve F).frobeniusTrace := by
  obtain ⟨i, hi⟩ := hsq
  have hi2 : i ^ 2 = -1 := by linear_combination -hi
  have hvc := scaleHom_inv_curveX3SubX_eq_shortCurve_four_zero hi2
  rw [← hvc, variableChange_frobeniusTrace]

end TwoMulXCurveIso

/-! ### Concrete witnesses -/

section Witnesses

/-- Over `𝔽₅` (`5 = 4·1² + 1²`), `y² = x³ - x` has Frobenius trace `a₅ = -2`. -/
theorem frobeniusTrace_curveX3SubX_zmod_five_witness :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    (curve (ZMod 5)).frobeniusTrace = -2 := by
  have _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  simpa using frobeniusTrace_curveX3SubX_zmod_of_mod_four_eq_one (p := 5) (m := 1) (n := 0)
    (by decide) (by decide)

/-- Over `𝔽₁₃` (`13 = 4·1² + 3²`), `y² = x³ - x` has Frobenius trace `a₁₃ = 6`. -/
theorem frobeniusTrace_curveX3SubX_zmod_thirteen_witness :
    let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
    (curve (ZMod 13)).frobeniusTrace = 6 := by
  have _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  simpa using frobeniusTrace_curveX3SubX_zmod_of_mod_four_eq_one (p := 13) (m := 1) (n := 1)
    (by decide) (by decide)

/-- Over `𝔽₂₉` (`29 = 4·1² + 5²`), `y² = x³ - x` has Frobenius trace `a₂₉ = -10`. -/
theorem frobeniusTrace_curveX3SubX_zmod_twentyNine_witness :
    let _ : Fact (Nat.Prime 29) := ⟨by decide⟩
    (curve (ZMod 29)).frobeniusTrace = -10 := by
  have _ : Fact (Nat.Prime 29) := ⟨by decide⟩
  simpa using frobeniusTrace_curveX3SubX_zmod_of_mod_four_eq_one (p := 29) (m := 1) (n := 2)
    (by decide) (by decide)

end Witnesses

end WeierstrassCurve

end

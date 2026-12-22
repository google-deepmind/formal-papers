module

public import PaperLib.NumberTheory.LegendreSymbol.GaussSum
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import PaperLib.NumberTheory.DirichletCharacter.Decomposition
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.NumberTheory.DirichletCharacter.Dyadic.Quadratic
import TauCeti.NumberTheory.DirichletCharacter.GaussSum
import TauCeti.NumberTheory.DirichletCharacter.OddPrimePower.Quadratic
import TauCeti.NumberTheory.DirichletCharacter.Quadratic.OddPart
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Values

/-!
# Quasiperiods, Real-Valued Primitive Characters, Fundamental Discriminants, and Root Numbers

Classical infrastructure for Dirichlet character quasiperiods, real-valued (quadratic) complex
characters, the Kronecker–fundamental discriminant classification of primitive quadratic
characters, and Gauss's sign determination for global root numbers:

1. **Quasiperiods and conductors**: `DirichletCharacter.IsQuasiperiod χ d` encodes a positive
   integer $d$ modulo which $\chi$ is invariant on integers coprime to $n$ (without requiring
   $d \mid n$). For $n \ne 0$, `IsQuasiperiod χ d ↔ 0 < d ∧ χ.conductor ∣ d`, intersecting with
   $d \mid n$ recovers `FactorsThrough`, and the conductor is the least quasiperiod (`TFAE`).
2. **Real-valued / quadratic complex characters**: 5-way `TFAE` for `MulChar.IsQuadratic` modulo
   any $n \in \mathbb{N}$ ($\chi^{-1} = \chi$, conjugation invariance, real values, `{0, 1, -1}`).
3. **Kronecker–fundamental discriminant classification**: over any commutative ring $R$ with
   $2 \ne 0$ and any $q \ne 0$, every primitive quadratic $\chi \in \mathcal{X}(R, q)$ (including
   $q = 1$, $D = 1$) corresponds uniquely to `χ.associatedFundamentalDiscr := if χ.Even then q
   else -q`, a fundamental discriminant with $|D| = q$ and $\chi(n) = (D / n)$ for all
   $n \in \mathbb{Z}$.
4. **Gauss's sign determination and root numbers**: using
   `TauCeti.gaussSum_kroneckerChar_stdAddChar_of_isFundamentalDiscr`, every primitive quadratic
   complex $\chi$ modulo $q \ne 0$ satisfies $\tau(\chi) = i^{a(\chi)} q^{1/2}$ and
   $\varepsilon(\chi) = 1$, alongside `‖χ.rootNumber‖ = 1` for arbitrary primitive $\chi$.
5. **Witnesses**: positive witnesses at $q = 1, 3, 4, 8$ (even and odd), plus negative/sharpness
   witnesses at $q = 4$ (imprimitive principal character, quasiperiod $3 \nmid 4$,
   $\varepsilon = 0$) and $q = 5$ (primitive odd quartic character, non-real, $\varepsilon \ne 1$).

## Main declarations

* `IsQuasiperiod`, `isQuasiperiod_def`, `isQuasiperiod_iff`, `isQuasiperiod_self`,
  `isQuasiperiod_conductor`, `conductor_dvd_of_isQuasiperiod`,
  `isPrimitive_iff_forall_isQuasiperiod`, `isPrimitive_tfae_quasiperiod`.
* `isQuadratic_iff_inv_eq_self`, `isQuadratic_iff_forall_conj_eq`,
  `isQuadratic_iff_forall_im_eq_zero`, `im_apply_eq_zero_of_isQuadratic`, `isQuadratic_tfae`.
* `associatedFundamentalDiscr`, `associatedFundamentalDiscr_def`,
  `natAbs_associatedFundamentalDiscr`, `pos_associatedFundamentalDiscr_iff_even`,
  `neg_associatedFundamentalDiscr_iff_odd`, `sign_associatedFundamentalDiscr`,
  `isFundamentalDiscr_associatedFundamentalDiscr`, `apply_intCast_eq_kroneckerSym`,
  `eq_changeLevel_kroneckerChar_associatedFundamentalDiscr`, `associatedFundamentalDiscr_unique`,
  `existsUnique_isFundamentalDiscr_of_isPrimitive_of_isQuadratic`.
* `norm_rootNumber_of_isPrimitive`, `rootNumber_kroneckerChar_eq_one`,
  `gaussSum_eq_I_pow_mul_sqrt_of_isQuadratic_of_isPrimitive`,
  `rootNumber_eq_one_of_isQuadratic_of_isPrimitive`.
-/

public section

open scoped TauCeti.ExactDivisor

namespace DirichletCharacter

/-! ### Quasiperiods and conductors -/

section Quasiperiod

variable {R : Type*} [CommMonoidWithZero R] {n : ℕ}

/-- A positive natural number `d` is a *quasiperiod* (inducing modulus) of `χ` modulo `n` if
`χ a = χ b` for all integers `a, b` coprime to `n` satisfying `a ≡ b [ZMOD d]`. Unlike
`DirichletCharacter.FactorsThrough`, `d` need not divide `n`. -/
def IsQuasiperiod (χ : DirichletCharacter R n) (d : ℕ) : Prop :=
  0 < d ∧ ∀ a b : ℤ, IsCoprime a n → IsCoprime b n → a ≡ b [ZMOD d] → χ a = χ b

/-- Definitional unfolding of `DirichletCharacter.IsQuasiperiod`. -/
theorem isQuasiperiod_def (χ : DirichletCharacter R n) (d : ℕ) :
    χ.IsQuasiperiod d ↔
      0 < d ∧ ∀ a b : ℤ, IsCoprime a n → IsCoprime b n → a ≡ b [ZMOD d] → χ a = χ b := Iff.rfl

/-- Equivalent characterization of `IsQuasiperiod` using `IsCoprime (a * b) n`. -/
theorem isQuasiperiod_iff_isCoprime_mul (χ : DirichletCharacter R n) (d : ℕ) :
    χ.IsQuasiperiod d ↔
      0 < d ∧ ∀ a b : ℤ, IsCoprime (a * b) n → a ≡ b [ZMOD d] → χ a = χ b :=
  and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ by rw [IsCoprime.mul_left_iff, and_imp]

/-- Zero is never a quasiperiod of any Dirichlet character. -/
theorem not_isQuasiperiod_zero (χ : DirichletCharacter R n) : ¬ χ.IsQuasiperiod 0 :=
  fun h ↦ lt_irrefl 0 h.1

/-- For `n ≠ 0`, `d` is a quasiperiod of `χ` modulo `n` iff `d` is a positive multiple of
`χ.conductor`. -/
@[simp, grind =]
theorem isQuasiperiod_iff [NeZero n] (χ : DirichletCharacter R n) (d : ℕ) :
    χ.IsQuasiperiod d ↔ 0 < d ∧ χ.conductor ∣ d := by
  refine ⟨fun ⟨hd, hper⟩ ↦ ⟨hd, (conductor_dvd_iff_forall_odd χ).mpr fun a _ ha had ↦ ?_⟩,
    fun ⟨hd, hcd⟩ ↦ ⟨hd, fun a b ha hb hab ↦ apply_eq_apply_of_factorsThrough χ
      χ.factorsThrough_conductor ha hb (hab.of_dvd (Int.natCast_dvd_natCast.mpr hcd))⟩⟩
  simpa only [Int.cast_natCast, Int.cast_one, map_one] using hper a 1
    (Nat.isCoprime_iff_coprime.mpr ha) isCoprime_one_left
    (by simpa only [Nat.cast_one] using Int.natCast_modEq_iff.mpr had)

/-- For `n ≠ 0`, the ambient modulus `n` is a quasiperiod of `χ`. -/
theorem isQuasiperiod_self [NeZero n] (χ : DirichletCharacter R n) : χ.IsQuasiperiod n :=
  (isQuasiperiod_iff χ n).mpr ⟨NeZero.pos n, χ.conductor_dvd_level⟩

/-- For `n ≠ 0`, the conductor `χ.conductor` is a quasiperiod of `χ`. -/
theorem isQuasiperiod_conductor [NeZero n] (χ : DirichletCharacter R n) :
    χ.IsQuasiperiod χ.conductor :=
  (isQuasiperiod_iff χ χ.conductor).mpr ⟨Nat.pos_of_ne_zero χ.conductor_ne_zero, dvd_refl _⟩

/-- Every quasiperiod of `χ` modulo `n ≠ 0` is divisible by `χ.conductor`. -/
theorem conductor_dvd_of_isQuasiperiod [NeZero n] {χ : DirichletCharacter R n} {d : ℕ}
    (h : χ.IsQuasiperiod d) : χ.conductor ∣ d := ((isQuasiperiod_iff χ d).mp h).2

/-- Every quasiperiod of `χ` modulo `n ≠ 0` is at least `χ.conductor`. -/
theorem conductor_le_of_isQuasiperiod [NeZero n] {χ : DirichletCharacter R n} {d : ℕ}
    (h : χ.IsQuasiperiod d) : χ.conductor ≤ d :=
  Nat.le_of_dvd ((isQuasiperiod_iff χ d).mp h).1 (conductor_dvd_of_isQuasiperiod h)

/-- For `n ≠ 0`, if `χ` factors through `d`, then `d` is a quasiperiod of `χ`. -/
theorem FactorsThrough.isQuasiperiod [NeZero n] {χ : DirichletCharacter R n} {d : ℕ}
    (h : χ.FactorsThrough d) : χ.IsQuasiperiod d :=
  (isQuasiperiod_iff χ d).mpr
    ⟨Nat.pos_of_ne_zero fun h0 ↦ NeZero.ne n (Nat.eq_zero_of_zero_dvd (h0 ▸ h.dvd)),
      conductor_dvd_of_mem_conductorSet χ h⟩

/-- For `n ≠ 0`, `χ` factors through `d` iff `d` is a quasiperiod of `χ` dividing `n`. -/
theorem factorsThrough_iff_isQuasiperiod_and_dvd [NeZero n] (χ : DirichletCharacter R n) (d : ℕ) :
    χ.FactorsThrough d ↔ χ.IsQuasiperiod d ∧ d ∣ n :=
  ⟨fun h ↦ ⟨h.isQuasiperiod, h.dvd⟩, fun ⟨hq, hd⟩ ↦
    (mem_conductorSet_iff_conductor_dvd χ hd).mpr (conductor_dvd_of_isQuasiperiod hq)⟩

/-- For `n ≠ 0`, the conductor of `χ` is the least quasiperiod of `χ`. -/
theorem isLeast_isQuasiperiod_conductor [NeZero n] (χ : DirichletCharacter R n) :
    IsLeast {d : ℕ | χ.IsQuasiperiod d} χ.conductor :=
  ⟨χ.isQuasiperiod_conductor, fun _ hd ↦ conductor_le_of_isQuasiperiod hd⟩

/-- For `n ≠ 0`, the infimum of the set of quasiperiods of `χ` equals `χ.conductor`. -/
theorem sInf_isQuasiperiod_eq_conductor [NeZero n] (χ : DirichletCharacter R n) :
    sInf {d : ℕ | χ.IsQuasiperiod d} = χ.conductor := χ.isLeast_isQuasiperiod_conductor.csInf_eq

/-- For `n ≠ 0`, `χ` is primitive iff every quasiperiod of `χ` is at least `n`. -/
theorem isPrimitive_iff_forall_isQuasiperiod [NeZero n] (χ : DirichletCharacter R n) :
    χ.IsPrimitive ↔ ∀ d : ℕ, χ.IsQuasiperiod d → n ≤ d :=
  ⟨fun hprim _ hd ↦ (isPrimitive_def χ).mp hprim ▸ conductor_le_of_isQuasiperiod hd,
    fun hmin ↦ (isPrimitive_def χ).mpr <| le_antisymm
      (Nat.le_of_dvd (NeZero.pos n) χ.conductor_dvd_level)
      (hmin χ.conductor χ.isQuasiperiod_conductor)⟩

/-- For `n ≠ 0`, `χ` is primitive iff `n` is the least quasiperiod of `χ`. -/
theorem isPrimitive_iff_isLeast_isQuasiperiod [NeZero n] (χ : DirichletCharacter R n) :
    χ.IsPrimitive ↔ IsLeast {d : ℕ | χ.IsQuasiperiod d} n :=
  ⟨fun h ↦ ⟨χ.isQuasiperiod_self, fun _ hd ↦ (isPrimitive_iff_forall_isQuasiperiod χ).mp h _ hd⟩,
    fun h ↦ (isPrimitive_iff_forall_isQuasiperiod χ).mpr fun _ hd ↦ h.2 hd⟩

/-- Five-way equivalence characterizing primitivity of `χ` modulo `n ≠ 0`. -/
theorem isPrimitive_tfae_quasiperiod [NeZero n] (χ : DirichletCharacter R n) :
    [χ.IsPrimitive, χ.conductor = n, ∀ d : ℕ, d ∣ n → d < n → ¬ χ.FactorsThrough d,
      ∀ d : ℕ, χ.IsQuasiperiod d → n ≤ d, IsLeast {d : ℕ | χ.IsQuasiperiod d} n].TFAE := by
  tfae_have 1 ↔ 2 := isPrimitive_def χ
  tfae_have 1 ↔ 4 := isPrimitive_iff_forall_isQuasiperiod χ
  tfae_have 1 ↔ 5 := isPrimitive_iff_isLeast_isQuasiperiod χ
  tfae_have 2 ↔ 3 := by
    refine ⟨fun hc d _ hlt hf ↦ by have := conductor_le_of_isQuasiperiod hf.isQuasiperiod; omega,
      fun hnf ↦ ?_⟩
    have hle : χ.conductor ≤ n := Nat.le_of_dvd (NeZero.pos n) χ.conductor_dvd_level
    by_contra hne
    exact hnf χ.conductor χ.conductor_dvd_level (lt_of_le_of_ne hle hne) χ.factorsThrough_conductor
  tfae_finish

end Quasiperiod

/-! ### Real-valued and quadratic Dirichlet characters -/

section RealQuadratic

/-- Over an integral domain `R`, a Dirichlet character `χ` is quadratic iff `χ⁻¹ = χ`. -/
theorem isQuadratic_iff_inv_eq_self {R : Type*} [CommRing R] [NoZeroDivisors R] [Nontrivial R]
    {n : ℕ} (χ : DirichletCharacter R n) : χ.IsQuadratic ↔ χ⁻¹ = χ := by
  rw [MulChar.isQuadratic_iff_sq_eq_one, sq, mul_eq_one_iff_eq_inv, eq_comm]

/-- Every value of a quadratic complex Dirichlet character has zero imaginary part. -/
@[simp]
theorem im_apply_eq_zero_of_isQuadratic {n : ℕ} {χ : DirichletCharacter ℂ n}
    (hχ : χ.IsQuadratic) (a : ZMod n) : (χ a).im = 0 := by rcases hχ a with h | h | h <;> simp [h]

/-- Every value of a quadratic complex Dirichlet character is fixed by complex conjugation. -/
theorem conj_apply_eq_of_isQuadratic {n : ℕ} {χ : DirichletCharacter ℂ n}
    (hχ : χ.IsQuadratic) (a : ZMod n) : starRingEnd ℂ (χ a) = χ a :=
  Complex.conj_eq_iff_im.mpr (im_apply_eq_zero_of_isQuadratic hχ a)

/-- A complex Dirichlet character is quadratic iff all its values have zero imaginary part. -/
theorem isQuadratic_iff_forall_im_eq_zero {n : ℕ} (χ : DirichletCharacter ℂ n) :
    χ.IsQuadratic ↔ ∀ a : ZMod n, (χ a).im = 0 :=
  ⟨fun hχ a ↦ im_apply_eq_zero_of_isQuadratic hχ a, isQuadratic_of_forall_im_eq_zero χ⟩

/-- A complex Dirichlet character is quadratic iff all its values are fixed by conjugation. -/
theorem isQuadratic_iff_forall_conj_eq {n : ℕ} (χ : DirichletCharacter ℂ n) :
    χ.IsQuadratic ↔ ∀ a : ZMod n, starRingEnd ℂ (χ a) = χ a := by
  rw [isQuadratic_iff_forall_im_eq_zero]
  exact forall_congr' fun _ ↦ Complex.conj_eq_iff_im.symm

/-- Five-way equivalence characterizing real-valued / quadratic complex Dirichlet characters modulo
any `n : ℕ`: `IsQuadratic`, `χ⁻¹ = χ`, conjugation invariance, vanishing imaginary parts, and
value trichotomy `{0, 1, -1}`. -/
theorem isQuadratic_tfae {n : ℕ} (χ : DirichletCharacter ℂ n) :
    [χ.IsQuadratic, χ⁻¹ = χ, ∀ a : ZMod n, starRingEnd ℂ (χ a) = χ a,
      ∀ a : ZMod n, (χ a).im = 0, ∀ a : ZMod n, χ a = 0 ∨ χ a = 1 ∨ χ a = -1].TFAE := by
  tfae_have 1 ↔ 2 := isQuadratic_iff_inv_eq_self χ
  tfae_have 1 ↔ 3 := isQuadratic_iff_forall_conj_eq χ
  tfae_have 1 ↔ 4 := isQuadratic_iff_forall_im_eq_zero χ
  tfae_have 1 ↔ 5 := Iff.rfl
  tfae_finish

end RealQuadratic

/-! ### Kronecker–fundamental discriminant classification -/

section FundamentalDiscrHelpers

open TauCeti TauCeti.Multiquadratic

private lemma one_ne_neg_one {R : Type*} [CommRing R] [NeZero (2 : R)] : (1 : R) ≠ -1 :=
  fun h ↦ (two_ne_zero (α := R)) (by rw [← one_add_one_eq_two]; linear_combination h)

private lemma oddPrimeDiscriminant_mul {a b : ℕ} (ha : _root_.Odd a) (hb : _root_.Odd b) :
    oddPrimeDiscriminant (a * b) = oddPrimeDiscriminant a * oddPrimeDiscriminant b := by
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp ha) with h | h <;>
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hb) with h' | h' <;>
    simp [Nat.mul_mod, h, h']

private lemma exactDivisor_isQuadratic {R : Type*} [CommRing R] {Q N : ℕ} (h : Q ∥ N)
    {χ : DirichletCharacter R N} (hquad : χ.IsQuadratic) :
    (exactDivisorFst h χ).IsQuadratic ∧ (exactDivisorSnd h χ).IsQuadratic := by
  refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
  · by_cases ha : IsUnit a
    · rw [← ha.unit_spec, exactDivisorFst_apply_unit]; exact hquad _
    · exact Or.inl (MulChar.map_nonunit _ ha)
  · by_cases ha : IsUnit a
    · rw [← ha.unit_spec, exactDivisorSnd_apply_unit]; exact hquad _
    · exact Or.inl (MulChar.map_nonunit _ ha)

private lemma apply_intCast_eq_exactDivisor_mul {R : Type*} [CommMonoidWithZero R]
    {Q N : ℕ} (h : Q ∥ N) (χ : DirichletCharacter R N) (n : ℤ) :
    χ (n : ZMod N) =
      exactDivisorFst h χ (n : ZMod Q) * exactDivisorSnd h χ (n : ZMod (N / Q)) := by
  by_cases hn : IsCoprime n N
  · conv_lhs => rw [eq_changeLevel_exactDivisorFst_mul_snd h χ]
    rw [MulChar.mul_apply, changeLevel_eq_cast_of_dvd' _ h.dvd hn,
      changeLevel_eq_cast_of_dvd' _ (Nat.div_dvd_of_dvd h.dvd) hn]
  · rw [χ.map_nonunit (by rwa [ZMod.isUnit_intCast_iff_isCoprime, isCoprime_comm])]
    have hbad : ¬ IsCoprime n Q ∨ ¬ IsCoprime n (N / Q : ℕ) := by
      by_contra! hb
      exact hn (by simpa only [← Nat.cast_mul, Nat.mul_div_cancel' h.dvd] using hb.1.mul_right hb.2)
    rcases hbad with h1 | h2
    · rw [(exactDivisorFst h χ).map_nonunit
        (by rwa [ZMod.isUnit_intCast_iff_isCoprime, isCoprime_comm]), zero_mul]
    · rw [(exactDivisorSnd h χ).map_nonunit
        (by rwa [ZMod.isUnit_intCast_iff_isCoprime, isCoprime_comm]), mul_zero]

private lemma eq_neg_one_of_isQuadratic_of_ne_one {R : Type*} [CommRing R] [NeZero (2 : R)]
    {n : ℕ} {χ : DirichletCharacter R n} (hquad : χ.IsQuadratic)
    {a : ZMod n} (ha : IsUnit a) (hne : χ a ≠ 1) : χ a = -1 := by
  have : Nontrivial R := nontrivial_of_ne (2 : R) 0 two_ne_zero
  rcases hquad a with h0 | h1 | hneg
  · exact absurd (isUnit_zero_iff.mp (h0 ▸ ha.map χ)) zero_ne_one
  · exact absurd h1 hne
  · exact hneg

private lemma odd_squarefree_kronecker {R : Type*} [CommRing R] :
    ∀ m : ℕ, _root_.Odd m → Squarefree m → ∀ (χ : DirichletCharacter R m),
      χ.IsPrimitive → χ.IsQuadratic →
      ∀ n : ℤ, χ (n : ZMod m) = (kroneckerSym (oddPrimeDiscriminant m) n : R) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm hsf χ hprim hquad n
    rcases eq_or_ne m 1 with rfl | hm1
    · rw [level_one χ, oddPrimeDiscriminant_of_mod_four_eq_one (by decide), Nat.cast_one,
        kroneckerSym_one_left, Int.cast_one, show (n : ZMod 1) = 1 from Subsingleton.elim _ _,
        map_one]
    · set p := m.minFac
      have hp : p.Prime := Nat.minFac_prime hm1
      have hpm : p ∣ m := Nat.minFac_dvd m
      have hp_odd : _root_.Odd p := hm.of_dvd_nat hpm
      have hex : p ∥ m := TauCeti.Nat.IsExactDivisor.of_not_sq_dvd hp hpm
        fun hd ↦ hp.not_isUnit (hsf p (by simpa [sq] using hd))
      have hdiv_odd : _root_.Odd (m / p) := hm.of_dvd_nat (Nat.div_dvd_of_dvd hpm)
      have hprim_both := (isPrimitive_iff_exactDivisor hex χ).mp hprim
      have hquad_both := exactDivisor_isQuadratic hex hquad
      have : Fact p.Prime := ⟨hp⟩
      have : NeZero p := ⟨hp.ne_zero⟩
      have hchar : exactDivisorFst hex χ =
          (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom R) :=
        ((MulChar.isQuadratic_iff_eq_one_or_eq_quadraticChar _).mp hquad_both.1).resolve_left
          (mt hprim_both.1.eq_one_iff.mp hp.ne_one)
      have hp_val : exactDivisorFst hex χ (n : ZMod p) =
          (kroneckerSym (oddPrimeDiscriminant p) n : R) := by
        rw [hchar, MulChar.ringHomComp_apply, Int.coe_castRingHom]
        have hf := fundamentalDiscriminantChar_oddPrimeDiscriminant (p := p) hp_odd n
        rw [fundamentalDiscriminantChar_intCast] at hf; rw [hf]; rfl
      have hr_val := ih (m / p) (Nat.div_lt_self hm.pos hp.one_lt) hdiv_odd
        (hsf.squarefree_of_dvd (Nat.div_dvd_of_dvd hpm))
        (exactDivisorSnd hex χ) hprim_both.2 hquad_both.2 n
      rw [apply_intCast_eq_exactDivisor_mul hex χ n, hp_val, hr_val, ← Int.cast_mul,
        ← kroneckerSym_mul_left (oddPrimeDiscriminant_ne_zero.mpr hp.ne_zero)
          (oddPrimeDiscriminant_ne_zero.mpr hdiv_odd.pos.ne'),
        ← oddPrimeDiscriminant_mul hp_odd hdiv_odd, Nat.mul_div_cancel' hpm]

private lemma dyadic_four_kronecker {R : Type*} [CommRing R] [NeZero (2 : R)]
    {χ : DirichletCharacter R 4} (hprim : χ.IsPrimitive) (hquad : χ.IsQuadratic) (n : ℤ) :
    χ (n : ZMod 4) = (kroneckerSym (-4) n : R) := by
  have hu4 : ∀ u : (ZMod 4)ˣ, (u : ZMod 4) = 1 ∨ (u : ZMod 4) = 3 := by decide
  have h3_ne : χ (3 : ZMod 4) ≠ 1 := fun h3 ↦ mt hprim.eq_one_iff.mp (by decide) <|
    MulChar.ext fun u ↦ by
      rw [MulChar.one_apply u.isUnit]; rcases hu4 u with h | h <;> simp [h, h3]
  have h3 := eq_neg_one_of_isQuadratic_of_ne_one hquad (by decide) h3_ne
  have heq : χ = ZMod.χ₄.ringHomComp (Int.castRingHom R) := MulChar.ext fun u ↦ by
    rcases hu4 u with h | h <;> simp only [h, MulChar.ringHomComp_apply, Int.coe_castRingHom]
    · rw [map_one, map_one, Int.cast_one]
    · rw [h3, show ZMod.χ₄ 3 = -1 by decide, Int.cast_neg, Int.cast_one]
  have h4 := fundamentalDiscriminantChar_neg_four n
  rw [fundamentalDiscriminantChar_intCast] at h4
  rw [heq, MulChar.ringHomComp_apply, Int.coe_castRingHom, h4]

private lemma dyadic_eight_kronecker {R : Type*} [CommRing R] [NeZero (2 : R)]
    {χ : DirichletCharacter R 8} (hprim : χ.IsPrimitive) (hquad : χ.IsQuadratic) :
    ∃ D : ℤ, (D = 8 ∨ D = -8) ∧ ∀ n : ℤ, χ (n : ZMod 8) = (kroneckerSym D n : R) := by
  have hker : ∀ u : (ZMod 8)ˣ, ZMod.unitsMap (by decide : 4 ∣ 8) u = 1 →
      (u : ZMod 8) = 1 ∨ (u : ZMod 8) = 5 := by decide
  have hu8 : ∀ u : (ZMod 8)ˣ, (u : ZMod 8) = 1 ∨ (u : ZMod 8) = 3 ∨
      (u : ZMod 8) = 5 ∨ (u : ZMod 8) = 7 := by decide
  have h5_ne : χ (5 : ZMod 8) ≠ 1 := fun h5 ↦ by
    have hfac : χ.FactorsThrough 4 :=
      (factorsThrough_iff_ker_unitsMap (by decide : 4 ∣ 8)).mpr fun u hu ↦ by
        refine MonoidHom.mem_ker.mpr (Units.ext ?_)
        rw [MulChar.coe_toUnitHom, Units.val_one]
        rcases hker u (MonoidHom.mem_ker.mp hu) with h | h <;> simp [h, h5]
    have hdvd := conductor_dvd_of_mem_conductorSet χ hfac
    rw [(isPrimitive_def χ).mp hprim] at hdvd; exact absurd hdvd (by decide)
  have h5 := eq_neg_one_of_isQuadratic_of_ne_one hquad (by decide) h5_ne
  have hext (ψ : MulChar (ZMod 8) ℤ) (h3 : χ 3 = (ψ 3 : R)) (h5' : χ 5 = (ψ 5 : R))
      (h7 : χ 7 = (ψ 7 : R)) : χ = ψ.ringHomComp (Int.castRingHom R) := MulChar.ext fun u ↦ by
    rcases hu8 u with h | h | h | h <;>
      simp only [h, MulChar.ringHomComp_apply, Int.coe_castRingHom]
    · rw [map_one, map_one, Int.cast_one]
    · exact h3
    · exact h5'
    · exact h7
  by_cases h7 : χ (7 : ZMod 8) = 1
  · refine ⟨8, Or.inl rfl, fun n ↦ ?_⟩
    have h3 : χ 3 = -1 := by rw [show (3 : ZMod 8) = 5 * 7 by decide, map_mul, h5, h7, mul_one]
    have h8 := fundamentalDiscriminantChar_eight n
    rw [fundamentalDiscriminantChar_intCast] at h8
    rw [hext ZMod.χ₈ (by rw [h3, show ZMod.χ₈ 3 = -1 by decide]; simp)
        (by rw [h5, show ZMod.χ₈ 5 = -1 by decide]; simp)
        (by rw [h7, show ZMod.χ₈ 7 = 1 by decide]; simp),
      MulChar.ringHomComp_apply, Int.coe_castRingHom, h8]
  · have h7' := eq_neg_one_of_isQuadratic_of_ne_one hquad (by decide) h7
    refine ⟨-8, Or.inr rfl, fun n ↦ ?_⟩
    have h3 : χ 3 = 1 := by
      rw [show (3 : ZMod 8) = 5 * 7 by decide, map_mul, h5, h7', neg_one_mul, neg_neg]
    have h8' := fundamentalDiscriminantChar_neg_eight n
    rw [fundamentalDiscriminantChar_intCast] at h8'
    rw [hext ZMod.χ₈' (by rw [h3, show ZMod.χ₈' 3 = 1 by decide]; simp)
        (by rw [h5, show ZMod.χ₈' 5 = -1 by decide]; simp)
        (by rw [h7', show ZMod.χ₈' 7 = -1 by decide]; simp),
      MulChar.ringHomComp_apply, Int.coe_castRingHom, h8']

end FundamentalDiscrHelpers

section FundamentalDiscrClassification

open TauCeti TauCeti.Multiquadratic

variable {R : Type*} [CommRing R]

/-- For any commutative ring `R` with `2 ≠ 0` and any fundamental discriminant `D`,
`kroneckerChar R D` has conductor `|D|`. -/
theorem conductor_kroneckerChar_eq_natAbs [NeZero (2 : R)] {D : ℤ} (hD : D.IsFundamentalDiscr) :
    (kroneckerChar R D hD.modEq_four hD.ne_zero).conductor = D.natAbs := by
  have : NeZero D.natAbs := hD.neZero_natAbs
  have hprimZ : (kroneckerChar ℤ D hD.modEq_four hD.ne_zero).conductor = D.natAbs :=
    (isPrimitive_def _).mp (isPrimitive_kroneckerChar_of_isFundamentalDiscr hD)
  refine Nat.dvd_antisymm (conductor_dvd_level _) ?_
  calc D.natAbs = (kroneckerChar ℤ D hD.modEq_four hD.ne_zero).conductor := hprimZ.symm
    _ ∣ (kroneckerChar R D hD.modEq_four hD.ne_zero).conductor :=
      (conductor_kroneckerChar_dvd_iff _ _).mpr <|
        (conductor_kroneckerChar_dvd_iff (R := R) _ _).mp (dvd_refl _)

/-- For any commutative ring `R` with `2 ≠ 0` and any fundamental discriminant `D`,
`kroneckerChar R D` is primitive. -/
theorem isPrimitive_kroneckerChar_of_neZero_two [NeZero (2 : R)] {D : ℤ}
    (hD : D.IsFundamentalDiscr) : (kroneckerChar R D hD.modEq_four hD.ne_zero).IsPrimitive :=
  (isPrimitive_def _).mpr (conductor_kroneckerChar_eq_natAbs hD)

/-- The signed modulus attached to a Dirichlet character `χ` modulo `q`: `(q : ℤ)` if `χ` is even
and `-(q : ℤ)` if `χ` is odd. For primitive quadratic `χ` (`q ≠ 0`, `2 ≠ 0` in `R`), this is the
unique fundamental discriminant representing `χ` via the Kronecker symbol. -/
@[expose] noncomputable def associatedFundamentalDiscr {q : ℕ}
    (χ : DirichletCharacter R q) : ℤ :=
  @ite ℤ χ.Even (Classical.propDecidable _) (q : ℤ) (-(q : ℤ))

/-- Definitional unfolding of `DirichletCharacter.associatedFundamentalDiscr`. -/
theorem associatedFundamentalDiscr_def {q : ℕ} (χ : DirichletCharacter R q) [Decidable χ.Even] :
    χ.associatedFundamentalDiscr = if χ.Even then (q : ℤ) else -(q : ℤ) := by
  by_cases h : χ.Even <;> simp [associatedFundamentalDiscr, h]

/-- For even `χ` modulo `q`, `χ.associatedFundamentalDiscr = (q : ℤ)`. -/
@[simp, grind =]
theorem associatedFundamentalDiscr_of_even {q : ℕ} {χ : DirichletCharacter R q} (h : χ.Even) :
    χ.associatedFundamentalDiscr = (q : ℤ) := by simp [associatedFundamentalDiscr, h]

/-- For odd `χ` modulo `q` over a ring with `2 ≠ 0`, `χ.associatedFundamentalDiscr = -(q : ℤ)`. -/
@[simp, grind =]
theorem associatedFundamentalDiscr_of_odd [NeZero (2 : R)] {q : ℕ} {χ : DirichletCharacter R q}
    (h : χ.Odd) : χ.associatedFundamentalDiscr = -(q : ℤ) := by
  have hne : ¬ χ.Even := fun he ↦ one_ne_neg_one (R := R) (he.symm.trans h)
  simp [associatedFundamentalDiscr, hne]

/-- The absolute value of `χ.associatedFundamentalDiscr` equals the modulus `q`. -/
@[simp, grind =]
theorem natAbs_associatedFundamentalDiscr {q : ℕ} (χ : DirichletCharacter R q) :
    χ.associatedFundamentalDiscr.natAbs = q := by
  unfold associatedFundamentalDiscr; split_ifs <;> simp

/-- For `q ≠ 0`, `associatedFundamentalDiscr χ` is positive iff `χ` is even. -/
theorem pos_associatedFundamentalDiscr_iff_even {q : ℕ} [NeZero q]
    (χ : DirichletCharacter R q) : 0 < χ.associatedFundamentalDiscr ↔ χ.Even := by
  have hq : 0 < q := NeZero.pos q
  unfold associatedFundamentalDiscr
  split_ifs with h
  · exact iff_of_true (by omega) h
  · exact iff_of_false (by omega) h

/-- For `q ≠ 0` over an integral domain `R` with `2 ≠ 0`, `associatedFundamentalDiscr χ` is
negative iff `χ` is odd. -/
theorem neg_associatedFundamentalDiscr_iff_odd [IsDomain R] [NeZero (2 : R)] {q : ℕ} [NeZero q]
    (χ : DirichletCharacter R q) : χ.associatedFundamentalDiscr < 0 ↔ χ.Odd := by
  have hq : 0 < q := NeZero.pos q
  rcases χ.even_or_odd with he | ho
  · rw [associatedFundamentalDiscr_of_even he]
    exact ⟨by omega, fun ho ↦ absurd (he.symm.trans ho) (one_ne_neg_one (R := R))⟩
  · rw [associatedFundamentalDiscr_of_odd ho]; exact ⟨fun _ ↦ ho, fun _ ↦ by omega⟩

/-- For `q ≠ 0`, `χ.associatedFundamentalDiscr.sign = if χ.Even then 1 else -1`. -/
theorem sign_associatedFundamentalDiscr {q : ℕ} [NeZero q] (χ : DirichletCharacter R q)
    [Decidable χ.Even] :
    χ.associatedFundamentalDiscr.sign = if χ.Even then 1 else -1 := by
  have hq : 0 < (q : ℤ) := Int.natCast_pos.mpr (NeZero.pos q)
  rw [associatedFundamentalDiscr_def]; split_ifs
  · exact Int.sign_eq_one_of_pos hq
  · exact Int.sign_eq_neg_one_of_neg (neg_lt_zero.mpr hq)

private lemma exists_isFundamentalDiscr_aux [NeZero (2 : R)] {q : ℕ} [NeZero q]
    {χ : DirichletCharacter R q} (hprim : χ.IsPrimitive) (hquad : χ.IsQuadratic) :
    ∃ D : ℤ, D.IsFundamentalDiscr ∧ D.natAbs = q ∧
      ∀ n : ℤ, χ (n : ZMod q) = (kroneckerSym D n : R) := by
  set v : ℕ := q.factorization 2
  set m : ℕ := ordCompl[2] q
  have hord : 2 ^ v * m = q := Nat.ordProj_mul_ordCompl_eq_self q 2
  have hm_odd : _root_.Odd m := Nat.odd_iff.mpr <| Nat.two_dvd_ne_zero.mp <|
    Nat.not_dvd_ordCompl Nat.prime_two (NeZero.ne q)
  have hm_sf : Squarefree m := hprim.squarefree_ordCompl_two hquad
  have hdiv_eq : q / 2 ^ v = m := by
    rw [← hord, Nat.mul_div_cancel_left _ (pow_pos (by decide) v)]
  have hex : 2 ^ v ∥ q :=
    ⟨⟨m, hord.symm⟩, by rw [hdiv_eq]; exact (Nat.coprime_two_left.mpr hm_odd).pow_left v⟩
  have hprim_both := (isPrimitive_iff_exactDivisor hex χ).mp hprim
  have hquad_both := exactDivisor_isQuadratic hex hquad
  have hodd_cast (n : ℤ) : exactDivisorSnd hex χ (n : ZMod (q / 2 ^ v)) =
      (kroneckerSym (oddPrimeDiscriminant m) n : R) := by
    have haux : ∀ (k : ℕ) (_ : k = m) (ψ : DirichletCharacter R k),
        ψ.IsPrimitive → ψ.IsQuadratic →
        ψ (n : ZMod k) = (kroneckerSym (oddPrimeDiscriminant m) n : R) := by
      rintro k rfl ψ hp hq'; exact odd_squarefree_kronecker m hm_odd hm_sf ψ hp hq' n
    exact haux _ hdiv_eq (exactDivisorSnd hex χ) hprim_both.2 hquad_both.2
  have hD_odd_fd : (oddPrimeDiscriminant m).IsFundamentalDiscr :=
    Int.isFundamentalDiscr_iff_squarefree.mpr <| Or.inl
      ⟨oddPrimeDiscriminant_mod_four_eq_one_iff.mpr hm_odd,
        squarefree_oddPrimeDiscriminant_iff.mpr hm_sf⟩
  have htransport : ∀ (k : ℕ) (hk : 2 ^ v = k),
      (∀ (ψ : DirichletCharacter R k), ψ.IsPrimitive → ψ.IsQuadratic →
        ∃ D₂ : ℤ, D₂.IsFundamentalDiscr ∧ D₂.natAbs = k ∧
          ∀ n : ℤ, ψ (n : ZMod k) = (kroneckerSym D₂ n : R)) →
      ∃ D₂ : ℤ, D₂.IsFundamentalDiscr ∧ D₂.natAbs = 2 ^ v ∧
        ∀ n : ℤ, exactDivisorFst hex χ (n : ZMod (2 ^ v)) = (kroneckerSym D₂ n : R) := by
    rintro k hk H; subst hk; exact H _ hprim_both.1 hquad_both.1
  have hD2 : ∃ D₂ : ℤ, D₂.IsFundamentalDiscr ∧ D₂.natAbs = 2 ^ v ∧
      ∀ n : ℤ, exactDivisorFst hex χ (n : ZMod (2 ^ v)) = (kroneckerSym D₂ n : R) := by
    rcases hprim.factorization_two_eq_zero_or_two_or_three hquad with hv0 | hv2 | hv3
    · refine htransport 1 (by simp [v, hv0]) fun ψ _ _ ↦
        ⟨1, Int.isFundamentalDiscr_iff_squarefree.mpr (Or.inl ⟨by norm_num, isUnit_one.squarefree⟩),
          rfl, fun n ↦ by
            rw [level_one ψ, kroneckerSym_one_left, Int.cast_one,
              show (n : ZMod 1) = 1 from Subsingleton.elim _ _, map_one]⟩
    · exact htransport 4 (by simp [v, hv2]) fun ψ hp hq' ↦
        ⟨-4, isPrimeDiscriminant_neg_four.isFundamentalDiscr, rfl, dyadic_four_kronecker hp hq'⟩
    · refine htransport 8 (by simp [v, hv3]) fun ψ hp hq' ↦ ?_
      obtain ⟨D₂, rfl | rfl, hval⟩ := dyadic_eight_kronecker hp hq'
      · exact ⟨8, isPrimeDiscriminant_eight.isFundamentalDiscr, rfl, hval⟩
      · exact ⟨-8, isPrimeDiscriminant_neg_eight.isFundamentalDiscr, rfl, hval⟩
  obtain ⟨D₂, hD₂_fd, hD₂_abs, hD₂_val⟩ := hD2
  have hcop : IsCoprime D₂ (oddPrimeDiscriminant m) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs_gcd_natAbs, hD₂_abs,
      oddPrimeDiscriminant_natAbs]
    exact ((Nat.coprime_two_left.mpr hm_odd).pow_left v).gcd_eq_one
  refine ⟨D₂ * oddPrimeDiscriminant m, hD₂_fd.mul hD_odd_fd hcop, ?_, fun n ↦ ?_⟩
  · rw [Int.natAbs_mul, hD₂_abs, oddPrimeDiscriminant_natAbs, hord]
  · rw [apply_intCast_eq_exactDivisor_mul hex χ n, hD₂_val n, hodd_cast n, ← Int.cast_mul,
      ← kroneckerSym_mul_left hD₂_fd.ne_zero (oddPrimeDiscriminant_ne_zero.mpr hm_odd.pos.ne')]

/-- **Uniqueness of the associated fundamental discriminant**: if `D` is any fundamental
discriminant whose Kronecker symbol agrees with a primitive Dirichlet character `χ` modulo `q ≠ 0`
at every integer, then `D = χ.associatedFundamentalDiscr`. -/
theorem associatedFundamentalDiscr_unique [NeZero (2 : R)] {q : ℕ} [NeZero q]
    {χ : DirichletCharacter R q} (hprim : χ.IsPrimitive) {D : ℤ} (hD : D.IsFundamentalDiscr)
    (hval : ∀ n : ℤ, χ (n : ZMod q) = (kroneckerSym D n : R)) :
    D = χ.associatedFundamentalDiscr := by
  have : NeZero D.natAbs := hD.neZero_natAbs
  have : NeZero (q * D.natAbs) := ⟨mul_ne_zero (NeZero.ne q) (NeZero.ne D.natAbs)⟩
  have hchg : changeLevel (Nat.dvd_mul_right q D.natAbs) χ =
      changeLevel (Nat.dvd_mul_left D.natAbs q) (kroneckerChar R D hD.modEq_four hD.ne_zero) := by
    refine MulChar.ext fun u ↦ ?_
    set k : ℕ := (u : ZMod (q * D.natAbs)).val
    have hcop : IsCoprime (k : ℤ) (q * D.natAbs : ℕ) := Nat.isCoprime_iff_coprime.mpr <|
      (ZMod.isUnit_iff_coprime _ _).mp (by simpa only [k, ZMod.natCast_zmod_val] using u.isUnit)
    rw [show (u : ZMod (q * D.natAbs)) = ((k : ℤ) : ZMod (q * D.natAbs)) by simp [k],
      changeLevel_eq_cast_of_dvd' χ _ hcop,
      changeLevel_eq_cast_of_dvd' (kroneckerChar R D hD.modEq_four hD.ne_zero) _ hcop,
      hval k, kroneckerChar_intCast]
  have habs : D.natAbs = q := by
    have hc := congrArg conductor hchg
    rw [conductor_changeLevel, conductor_changeLevel, (isPrimitive_def χ).mp hprim,
      conductor_kroneckerChar_eq_natAbs hD] at hc; exact hc.symm
  have hneg : χ (-1) = (if D < 0 then (-1 : R) else 1) := by
    have h := hval (-1); rw [Int.cast_neg, Int.cast_one, kroneckerSym_neg_one_right] at h
    split_ifs at h ⊢ <;> simpa using h
  have hsign : D.sign = χ.associatedFundamentalDiscr.sign := by
    classical
    rw [sign_associatedFundamentalDiscr]
    rcases lt_or_gt_of_ne hD.ne_zero with hlt | hgt
    · rw [ite_eq_left hlt] at hneg
      have hne : ¬ χ.Even := fun he ↦ one_ne_neg_one (R := R) (he.symm.trans hneg)
      rw [ite_eq_right hne, Int.sign_eq_neg_one_of_neg hlt]
    · rw [ite_eq_right (not_lt.mpr hgt.le)] at hneg
      have hev : χ.Even := hneg
      rw [ite_eq_left hev, Int.sign_eq_one_of_pos hgt]
  rw [← Int.sign_mul_natAbs D, ← Int.sign_mul_natAbs χ.associatedFundamentalDiscr,
    hsign, habs, natAbs_associatedFundamentalDiscr]

/-- For `2 ≠ 0` in `R` and fundamental `D`, `kroneckerChar R D` has associated discriminant `D`. -/
@[simp, grind =]
theorem associatedFundamentalDiscr_kroneckerChar [NeZero (2 : R)] {D : ℤ}
    (hD : D.IsFundamentalDiscr) :
    (kroneckerChar R D hD.modEq_four hD.ne_zero).associatedFundamentalDiscr = D := by
  have : NeZero D.natAbs := hD.neZero_natAbs
  exact (associatedFundamentalDiscr_unique (isPrimitive_kroneckerChar_of_neZero_two hD) hD
    (fun n ↦ kroneckerChar_intCast _ _ n)).symm

/-- For primitive quadratic `χ` modulo `q ≠ 0` (`2 ≠ 0` in `R`), `χ.associatedFundamentalDiscr` is
a fundamental discriminant. -/
theorem isFundamentalDiscr_associatedFundamentalDiscr [NeZero (2 : R)] {q : ℕ} [NeZero q]
    {χ : DirichletCharacter R q} (hprim : χ.IsPrimitive) (hquad : χ.IsQuadratic) :
    χ.associatedFundamentalDiscr.IsFundamentalDiscr := by
  obtain ⟨D, hD, _, hval⟩ := exists_isFundamentalDiscr_aux hprim hquad
  rwa [← associatedFundamentalDiscr_unique hprim hD hval]

/-- For primitive quadratic `χ` modulo `q ≠ 0` (`2 ≠ 0` in `R`), `χ` evaluates at every integer `n`
to the Kronecker symbol of `χ.associatedFundamentalDiscr`. -/
theorem apply_intCast_eq_kroneckerSym [NeZero (2 : R)] {q : ℕ} [NeZero q]
    {χ : DirichletCharacter R q} (hprim : χ.IsPrimitive) (hquad : χ.IsQuadratic) (n : ℤ) :
    χ (n : ZMod q) = (kroneckerSym χ.associatedFundamentalDiscr n : R) := by
  obtain ⟨D, hD, _, hval⟩ := exists_isFundamentalDiscr_aux hprim hquad
  rw [← associatedFundamentalDiscr_unique hprim hD hval]; exact hval n

/-- Natural-number cast specialization of `apply_intCast_eq_kroneckerSym`. -/
theorem apply_natCast_eq_kroneckerSym [NeZero (2 : R)] {q : ℕ} [NeZero q]
    {χ : DirichletCharacter R q} (hprim : χ.IsPrimitive) (hquad : χ.IsQuadratic) (n : ℕ) :
    χ (n : ZMod q) = (kroneckerSym χ.associatedFundamentalDiscr n : R) := by
  simpa only [Int.cast_natCast] using apply_intCast_eq_kroneckerSym hprim hquad (n : ℤ)

/-- Transported along `χ.associatedFundamentalDiscr.natAbs = q`, a primitive quadratic `χ` equals
`TauCeti.kroneckerChar` of its associated fundamental discriminant. -/
theorem eq_changeLevel_kroneckerChar_associatedFundamentalDiscr [NeZero (2 : R)] {q : ℕ}
    [NeZero q] {χ : DirichletCharacter R q} (hprim : χ.IsPrimitive) (hquad : χ.IsQuadratic) :
    let hD := isFundamentalDiscr_associatedFundamentalDiscr hprim hquad
    χ = changeLevel (dvd_of_eq χ.natAbs_associatedFundamentalDiscr)
      (kroneckerChar R χ.associatedFundamentalDiscr hD.modEq_four hD.ne_zero) := by
  intro hD
  have haux : ∀ (m : ℕ) (hm : m = q) (ψ : DirichletCharacter R m),
      (∀ n : ℤ, χ (n : ZMod q) = ψ (n : ZMod m)) → χ = changeLevel (dvd_of_eq hm) ψ := by
    rintro m rfl ψ hψ; rw [changeLevel_self]
    exact MulChar.ext' fun x ↦ by obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x; exact hψ n
  exact haux _ χ.natAbs_associatedFundamentalDiscr _
    fun n ↦ by rw [kroneckerChar_intCast]; exact apply_intCast_eq_kroneckerSym hprim hquad n

/-- **Kronecker–fundamental discriminant classification of primitive quadratic characters.** For
every commutative ring `R` with `2 ≠ 0`, every modulus `q ≠ 0`, and every primitive quadratic
Dirichlet character `χ` modulo `q` (including `q = 1`), there exists a unique fundamental
discriminant `D : ℤ` with `D.natAbs = q` and `χ n = (kroneckerSym D n : R)` for all `n : ℤ`. -/
theorem existsUnique_isFundamentalDiscr_of_isPrimitive_of_isQuadratic [NeZero (2 : R)] {q : ℕ}
    [NeZero q] {χ : DirichletCharacter R q} (hprim : χ.IsPrimitive) (hquad : χ.IsQuadratic) :
    ∃! D : ℤ, D.IsFundamentalDiscr ∧ D.natAbs = q ∧
      ∀ n : ℤ, χ (n : ZMod q) = (kroneckerSym D n : R) :=
  ⟨χ.associatedFundamentalDiscr,
    ⟨isFundamentalDiscr_associatedFundamentalDiscr hprim hquad,
      natAbs_associatedFundamentalDiscr χ, apply_intCast_eq_kroneckerSym hprim hquad⟩,
    fun _ ⟨hD, _, hval⟩ ↦ associatedFundamentalDiscr_unique hprim hD hval⟩

end FundamentalDiscrClassification

/-! ### Gauss's sign determination and global root number theorem -/

section RootNumber

open Complex TauCeti

private lemma cpow_half_ofReal_pos {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt x : ℂ) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hx.le,
    Real.sqrt_eq_rpow]

private lemma cpow_half_intCast_eq_I_pow_mul_natAbs {D : ℤ} (hD : D ≠ 0) :
    (D : ℂ) ^ (1 / 2 : ℂ) = I ^ (if 0 < D then 0 else 1) * (D.natAbs : ℂ) ^ (1 / 2 : ℂ) := by
  by_cases hpos : 0 < D
  · rw [ite_eq_left hpos, pow_zero, one_mul]
    have heq : D = (D.natAbs : ℤ) := (Int.natAbs_of_nonneg hpos.le).symm
    conv_lhs => rw [heq, Int.cast_natCast]
  · have hneg : D < 0 := lt_of_le_of_ne (not_lt.mp hpos) hD
    have hx : (0 : ℝ) < (D.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hD)
    have hDx : (D : ℂ) = ((- (D.natAbs : ℝ) : ℝ) : ℂ) := by
      have : D = -(D.natAbs : ℤ) := by omega
      push_cast [Complex.ofReal_neg, Complex.ofReal_natCast]
      conv_lhs => rw [this, Int.cast_neg, Int.cast_natCast]
    rw [ite_eq_right hpos, pow_one, hDx, show (D.natAbs : ℂ) = ((D.natAbs : ℝ) : ℂ) by norm_cast,
      cpow_def_of_ne_zero (ofReal_ne_zero.mpr (neg_ne_zero.mpr hx.ne')),
      cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne')]
    have hlog : Complex.log (((- (D.natAbs : ℝ) : ℝ) : ℂ)) =
        Complex.log ((D.natAbs : ℝ) : ℂ) + (Real.pi : ℂ) * I := by
      apply Complex.ext
      · simp [Complex.log_re]
      · rw [Complex.log_im, Complex.add_im, Complex.log_im,
          Complex.arg_ofReal_of_neg (neg_lt_zero.mpr hx),
          Complex.arg_ofReal_of_nonneg hx.le, zero_add, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
    rw [hlog, add_mul, Complex.exp_add,
      show (Real.pi : ℂ) * I * (1 / 2 : ℂ) = (Real.pi / 2 : ℂ) * I by ring,
      Complex.exp_pi_div_two_mul_I, mul_comm]

private lemma norm_cpow_half_natCast (q : ℕ) :
    ‖(q : ℂ) ^ (1 / 2 : ℂ)‖ = Real.sqrt q := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · rw [show (q : ℂ) = ((q : ℝ) : ℂ) by norm_cast,
      cpow_half_ofReal_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)),
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- For any primitive complex Dirichlet character `χ` modulo `q ≠ 0`, `‖χ.rootNumber‖ = 1`. -/
theorem norm_rootNumber_of_isPrimitive {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hprim : χ.IsPrimitive) : ‖χ.rootNumber‖ = 1 := by
  classical
  have hsqrt_pos : (0 : ℝ) < Real.sqrt q := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos q))
  have hdef : χ.rootNumber =
      gaussSum χ ZMod.stdAddChar / I ^ (if χ.Even then 0 else 1) / (q : ℂ) ^ (1 / 2 : ℂ) := rfl
  rw [hdef, norm_div, norm_div, hprim.norm_gaussSum (ZMod.isPrimitive_stdAddChar q),
    norm_pow, Complex.norm_I, one_pow, div_one, norm_cpow_half_natCast, div_self hsqrt_pos.ne']

/-- **Gauss's sign determination for primitive quadratic Gauss sums**: for every `q ≠ 0` and every
primitive quadratic `χ : DirichletCharacter ℂ q`,
`gaussSum χ ZMod.stdAddChar = I ^ (if χ.Even then 0 else 1) * (q : ℂ) ^ (1 / 2 : ℂ)`. -/
theorem gaussSum_eq_I_pow_mul_sqrt_of_isQuadratic_of_isPrimitive {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} [Decidable χ.Even]
    (hprim : χ.IsPrimitive) (hquad : χ.IsQuadratic) :
    gaussSum χ ZMod.stdAddChar = I ^ (if χ.Even then 0 else 1) * (q : ℂ) ^ (1 / 2 : ℂ) := by
  set D : ℤ := χ.associatedFundamentalDiscr
  have hD : D.IsFundamentalDiscr := isFundamentalDiscr_associatedFundamentalDiscr hprim hquad
  have habs : D.natAbs = q := natAbs_associatedFundamentalDiscr χ
  have : NeZero D.natAbs := hD.neZero_natAbs
  have hsum : gaussSum χ ZMod.stdAddChar =
      gaussSum (kroneckerChar ℂ D hD.modEq_four hD.ne_zero) ZMod.stdAddChar := by
    have haux : ∀ (m : ℕ) [NeZero m] (_ : m = q) (ψ : DirichletCharacter ℂ m),
        (∀ n : ℤ, χ (n : ZMod q) = ψ (n : ZMod m)) →
        gaussSum χ ZMod.stdAddChar = gaussSum ψ ZMod.stdAddChar := by
      rintro m _ rfl ψ hψ
      rw [show χ = ψ from MulChar.ext' fun x ↦ by
        obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x; exact hψ n]
    exact haux D.natAbs habs _ fun n ↦ by
      rw [kroneckerChar_intCast]; exact apply_intCast_eq_kroneckerSym hprim hquad n
  rw [hsum, gaussSum_kroneckerChar_stdAddChar_of_isFundamentalDiscr hD,
    cpow_half_intCast_eq_I_pow_mul_natAbs hD.ne_zero, habs]
  have hev : (0 < D) ↔ χ.Even := pos_associatedFundamentalDiscr_iff_even χ
  simp only [hev]

/-- **Gauss's global root number theorem for real primitive characters**: for every `q ≠ 0`
(including `q = 1`) and every primitive quadratic `χ : DirichletCharacter ℂ q`,
`χ.rootNumber = 1`. -/
theorem rootNumber_eq_one_of_isQuadratic_of_isPrimitive {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) (hquad : χ.IsQuadratic) :
    χ.rootNumber = 1 := by
  classical
  have hdef : χ.rootNumber =
      gaussSum χ ZMod.stdAddChar / I ^ (if χ.Even then 0 else 1) / (q : ℂ) ^ (1 / 2 : ℂ) := rfl
  have hqne : (q : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_cpow_half_natCast]
    exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos q))).ne'
  rw [hdef, gaussSum_eq_I_pow_mul_sqrt_of_isQuadratic_of_isPrimitive hprim hquad,
    mul_div_cancel_left₀ _ (pow_ne_zero _ I_ne_zero), div_self hqne]

/-- **Gauss's root number theorem for Kronecker characters**: for every fundamental discriminant
`D : ℤ`, `(TauCeti.kroneckerChar ℂ D ...).rootNumber = 1`. -/
theorem rootNumber_kroneckerChar_eq_one {D : ℤ} (hD : D.IsFundamentalDiscr) :
    have : NeZero D.natAbs := ⟨Int.natAbs_ne_zero.mpr hD.ne_zero⟩
    (kroneckerChar ℂ D hD.modEq_four hD.ne_zero).rootNumber = 1 := by
  intro _
  exact rootNumber_eq_one_of_isQuadratic_of_isPrimitive
    (isPrimitive_kroneckerChar_of_neZero_two hD) (kroneckerChar_isQuadratic _ _)

end RootNumber

/-! ### Positive and negative non-vacuity witnesses -/

section Witnesses

open Complex TauCeti TauCeti.Multiquadratic

/-- Positive witness at `q = 1` (`D = 1`). -/
theorem witness_primitive_quadratic_one :
    let χ : DirichletCharacter ℂ 1 := 1
    χ.IsPrimitive ∧ χ.IsQuadratic ∧ χ.Even ∧
      χ.associatedFundamentalDiscr = 1 ∧ χ.rootNumber = 1 :=
  ⟨isPrimitive_one_level_one, MulChar.isQuadratic_one, by simp [DirichletCharacter.Even],
    associatedFundamentalDiscr_of_even (by simp [DirichletCharacter.Even]), rootNumber_modOne _⟩

private lemma kronecker_odd_witness (D : ℤ) (hD : D.IsFundamentalDiscr) (hneg : D < 0)
    {q : ℕ} [NeZero q] (hq : D.natAbs = q) :
    ∃ χ : DirichletCharacter ℂ q, χ.IsPrimitive ∧ χ.IsQuadratic ∧ χ.Odd ∧
      χ.associatedFundamentalDiscr = D ∧ χ.rootNumber = 1 := by
  subst hq
  exact ⟨kroneckerChar ℂ D hD.modEq_four hD.ne_zero, isPrimitive_kroneckerChar_of_neZero_two hD,
    kroneckerChar_isQuadratic _ _,
    by rw [DirichletCharacter.Odd, kroneckerChar_neg_one,
      Int.sign_eq_neg_one_of_neg hneg]; norm_num,
    associatedFundamentalDiscr_kroneckerChar hD, rootNumber_kroneckerChar_eq_one hD⟩

/-- Positive witness at `q = 3` (`D = -3`). -/
theorem witness_primitive_quadratic_neg_three :
    ∃ χ : DirichletCharacter ℂ 3, χ.IsPrimitive ∧ χ.IsQuadratic ∧ χ.Odd ∧
      χ.associatedFundamentalDiscr = -3 ∧ χ.rootNumber = 1 :=
  kronecker_odd_witness (-3) (Int.isFundamentalDiscr_iff_squarefree.mpr <| Or.inl ⟨by norm_num,
    Int.squarefree_natAbs.mp (by simpa using Nat.prime_three.squarefree)⟩) (by norm_num) rfl

/-- Positive witness at `q = 4` (`D = -4`). -/
theorem witness_primitive_quadratic_neg_four :
    ∃ χ : DirichletCharacter ℂ 4, χ.IsPrimitive ∧ χ.IsQuadratic ∧ χ.Odd ∧
      χ.associatedFundamentalDiscr = -4 ∧ χ.rootNumber = 1 :=
  kronecker_odd_witness (-4) isPrimeDiscriminant_neg_four.isFundamentalDiscr (by norm_num) rfl

/-- Positive even witness at `q = 8` (`D = 8`). -/
theorem witness_primitive_quadratic_eight :
    ∃ χ : DirichletCharacter ℂ 8, χ.IsPrimitive ∧ χ.IsQuadratic ∧ χ.Even ∧
      χ.associatedFundamentalDiscr = 8 ∧ χ.rootNumber = 1 := by
  have hD : (8 : ℤ).IsFundamentalDiscr := isPrimeDiscriminant_eight.isFundamentalDiscr
  exact ⟨kroneckerChar ℂ 8 hD.modEq_four hD.ne_zero, isPrimitive_kroneckerChar_of_neZero_two hD,
    kroneckerChar_isQuadratic _ _, by rw [DirichletCharacter.Even, kroneckerChar_neg_one]; norm_num,
    associatedFundamentalDiscr_kroneckerChar hD, rootNumber_kroneckerChar_eq_one hD⟩

/-- Positive odd witness at `q = 8` (`D = -8`). -/
theorem witness_primitive_quadratic_neg_eight :
    ∃ χ : DirichletCharacter ℂ 8, χ.IsPrimitive ∧ χ.IsQuadratic ∧ χ.Odd ∧
      χ.associatedFundamentalDiscr = -8 ∧ χ.rootNumber = 1 :=
  kronecker_odd_witness (-8) isPrimeDiscriminant_neg_eight.isFundamentalDiscr (by norm_num) rfl

/-- Negative and sharpness witness at `q = 4`: the principal character modulo `4` is quadratic,
imprimitive, admits quasiperiods `1` (`1 ∣ 4`) and `3` (`3 ∤ 4`, so `¬ FactorsThrough 3`), rejects
`0` as a quasiperiod, and has `rootNumber = 0 ≠ 1`. -/
theorem witness_imprimitive_principal_four :
    let χ : DirichletCharacter ℂ 4 := 1
    χ.IsQuadratic ∧ ¬ χ.IsPrimitive ∧ χ.IsQuasiperiod 1 ∧ χ.IsQuasiperiod 3 ∧
      ¬ χ.FactorsThrough 3 ∧ ¬ χ.IsQuasiperiod 0 ∧ χ.rootNumber ≠ 1 := by
  classical
  intro χ
  have hcond : χ.conductor = 1 := conductor_one
  refine ⟨MulChar.isQuadratic_one, fun hp ↦ by rw [isPrimitive_def, hcond] at hp; omega,
    (isQuasiperiod_iff χ 1).mpr ⟨by omega, by rw [hcond]⟩,
    (isQuasiperiod_iff χ 3).mpr ⟨by omega, by rw [hcond]; exact one_dvd 3⟩,
    fun hf ↦ absurd hf.dvd (by decide), not_isQuasiperiod_zero χ, ?_⟩
  have hg : gaussSum χ ZMod.stdAddChar = 0 := by
    rw [gaussSum]
    trans ∑ k ∈ Finset.range 4, χ (k : ZMod 4) * ZMod.stdAddChar (k : ZMod 4)
    · rw [← ZMod.sum_val_eq_sum_range]; simp_rw [ZMod.natCast_zmod_val]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat]
    rw [MulChar.map_nonunit χ (by decide : ¬ IsUnit (0 : ZMod 4)),
      MulChar.map_nonunit χ (by decide : ¬ IsUnit (2 : ZMod 4)),
      map_one, MulChar.one_apply (by decide : IsUnit (3 : ZMod 4)),
      zero_mul, zero_mul, one_mul, one_mul, zero_add, add_zero,
      show (1 : ZMod 4) = ((1 : ℤ) : ZMod 4) by decide,
      show (3 : ZMod 4) = ((3 : ℤ) : ZMod 4) by decide,
      ZMod.stdAddChar_coe, ZMod.stdAddChar_coe,
      show (2 * Real.pi * I * (1 : ℤ) / (4 : ℕ) : ℂ) = (Real.pi / 2 : ℂ) * I by push_cast; ring,
      show (2 * Real.pi * I * (3 : ℤ) / (4 : ℕ) : ℂ) =
        (Real.pi / 2 : ℂ) * I + Real.pi * I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have hdef : χ.rootNumber =
      gaussSum χ ZMod.stdAddChar / I ^ (if χ.Even then 0 else 1) / (4 : ℂ) ^ (1 / 2 : ℂ) := rfl
  rw [hdef, hg, zero_div, zero_div]; exact zero_ne_one

private def quarticCharFive : DirichletCharacter ℂ 5 where
  toFun a := match a.val with | 1 => 1 | 2 => I | 3 => -I | 4 => -1 | _ => 0
  map_one' := rfl
  map_mul' x y := by
    have hx := x.val_lt; have hy := y.val_lt
    rw [ZMod.val_mul]
    generalize x.val = a at hx ⊢; generalize y.val = b at hy ⊢
    interval_cases a <;> interval_cases b <;> norm_num
  map_nonunit' x hx := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hx0 : x = 0 := not_not.mp fun h ↦ hx (isUnit_iff_ne_zero.mpr h)
    subst hx0; rfl

/-- Negative and sharpness witness at `q = 5`: a primitive odd quartic character modulo `5` is not
quadratic (`(χ 2).im = 1 ≠ 0`) and satisfies `χ.rootNumber ≠ 1`. -/
theorem exists_primitive_not_isQuadratic_mod_five :
    ∃ χ : DirichletCharacter ℂ 5, χ.IsPrimitive ∧ ¬ χ.IsQuadratic ∧
      (∃ a : ZMod 5, (χ a).im ≠ 0) ∧ χ.rootNumber ≠ 1 := by
  classical
  have h0 : quarticCharFive (0 : ZMod 5) = 0 := rfl
  have h1 : quarticCharFive (1 : ZMod 5) = 1 := rfl
  have h2 : quarticCharFive (2 : ZMod 5) = I := rfl
  have h3 : quarticCharFive (3 : ZMod 5) = -I := rfl
  have h4 : quarticCharFive (4 : ZMod 5) = -1 := rfl
  refine ⟨quarticCharFive, ?_, fun hq ↦ one_ne_zero (by
      have := im_apply_eq_zero_of_isQuadratic hq 2; rwa [h2, Complex.I_im] at this),
    ⟨2, by rw [h2, Complex.I_im]; exact one_ne_zero⟩, ?_⟩
  · rw [isPrimitive_def]
    simpa only [pow_one] using
      conductor_eq_prime_pow_of_emod_eq_of_apply_ne_apply (p := 5) (k := 1)
        (by decide) quarticCharFive (a := 1) (b := 2) isCoprime_one_left ⟨-2, 1, by decide⟩
        (by decide) (by
          rw [Int.cast_one, map_one]; change (1 : ℂ) ≠ quarticCharFive 2
          rw [h2]; exact fun h ↦ one_ne_zero (α := ℝ) (by simpa using congrArg Complex.re h))
  · have hodd : ¬ quarticCharFive.Even := by
      rw [DirichletCharacter.Even, show (-1 : ZMod 5) = 4 by decide, h4]; norm_num
    intro hroot
    have hdef : quarticCharFive.rootNumber =
        gaussSum quarticCharFive ZMod.stdAddChar / I ^ (if quarticCharFive.Even then 0 else 1) /
          ((5 : ℕ) : ℂ) ^ (1 / 2 : ℂ) := rfl
    rw [hdef, ite_eq_right hodd, pow_one] at hroot
    have hqne : ((5 : ℕ) : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_cpow_half_natCast]
      exact (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < (5 : ℕ))).ne'
    have hre_rhs : (gaussSum quarticCharFive ZMod.stdAddChar).re = 0 := by
      have h1' := (div_eq_one_iff_eq hqne).mp hroot
      have hgs : gaussSum quarticCharFive ZMod.stdAddChar = (Real.sqrt 5 : ℂ) * I := by
        rw [← cpow_half_ofReal_pos (by norm_num : (0 : ℝ) < 5)]
        exact (div_eq_iff I_ne_zero).mp (by simpa using h1')
      rw [hgs]; simp
    have hre_lhs : (gaussSum quarticCharFive ZMod.stdAddChar).re =
        -2 * Real.sin (4 * Real.pi / 5) := by
      have hsum : gaussSum quarticCharFive ZMod.stdAddChar =
          ∑ k ∈ Finset.range 5, quarticCharFive (k : ZMod 5) * ZMod.stdAddChar (k : ZMod 5) := by
        rw [gaussSum, ← ZMod.sum_val_eq_sum_range]; simp_rw [ZMod.natCast_zmod_val]
      rw [hsum]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
        Nat.cast_one, Nat.cast_ofNat]
      rw [h0, h1, h2, h3, h4, zero_mul, zero_add, one_mul,
        show (1 : ZMod 5) = ((1 : ℤ) : ZMod 5) by decide,
        show (2 : ZMod 5) = ((2 : ℤ) : ZMod 5) by decide,
        show (3 : ZMod 5) = ((3 : ℤ) : ZMod 5) by decide,
        show (4 : ZMod 5) = ((4 : ℤ) : ZMod 5) by decide,
        ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
      have hexp_re (k : ℤ) : (Complex.exp (2 * Real.pi * I * k / (5 : ℕ) : ℂ)).re =
          Real.cos (2 * Real.pi * k / 5) := by
        rw [show (2 * Real.pi * I * k / (5 : ℕ) : ℂ) = ((2 * Real.pi * k / 5 : ℝ) : ℂ) * I by
          push_cast; ring, Complex.exp_ofReal_mul_I_re]
      have hexp_im (k : ℤ) : (Complex.exp (2 * Real.pi * I * k / (5 : ℕ) : ℂ)).im =
          Real.sin (2 * Real.pi * k / 5) := by
        rw [show (2 * Real.pi * I * k / (5 : ℕ) : ℂ) = ((2 * Real.pi * k / 5 : ℝ) : ℂ) * I by
          push_cast; ring, Complex.exp_ofReal_mul_I_im]
      simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.I_im,
        neg_mul, zero_mul, zero_sub, one_mul, hexp_re, hexp_im]
      push_cast
      have hc : Real.cos (2 * Real.pi * 4 / 5) = Real.cos (2 * Real.pi * 1 / 5) := by
        rw [show 2 * Real.pi * 4 / 5 = 2 * Real.pi - 2 * Real.pi * 1 / 5 by ring,
          Real.cos_two_pi_sub]
      have hs : Real.sin (2 * Real.pi * 3 / 5) = -Real.sin (4 * Real.pi / 5) := by
        rw [show 2 * Real.pi * 3 / 5 = 2 * Real.pi - 4 * Real.pi / 5 by ring,
          Real.sin_two_pi_sub]
      rw [hc, show 2 * Real.pi * 2 / 5 = 4 * Real.pi / 5 by ring, hs]; ring
    have hsin_pos : 0 < Real.sin (4 * Real.pi / 5) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    linarith

end Witnesses

end DirichletCharacter

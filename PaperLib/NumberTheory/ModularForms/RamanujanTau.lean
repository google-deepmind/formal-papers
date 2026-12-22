module

public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Defs
public import Mathlib.RingTheory.PowerSeries.Derivative
public import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Series
public import TauCeti.NumberTheory.ModularForms.LevelOne.DiscriminantEigenform
public import TauCeti.NumberTheory.ModularForms.LevelOne.Hecke
public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.NumberTheory.ModularForms.RamanujanFormula
import Mathlib.RingTheory.Polynomial.RationalRoot
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# Ramanujan's Tau Function, Eisenstein $q$-Series, and Lehmer's Conjecture

This module defines Ramanujan's arithmetic function $\tau : \mathbb{N} \to \mathbb{Z}$ as the
integral $n$-th Fourier coefficient of the level-one weight-$12$ modular discriminant
$\Delta(\tau) = \sum_{n=1}^\infty \tau(n) q^n$ ($q = e^{2\pi i\tau}$), exports its low-order
values ($\tau(0) = 0$, $\tau(1) = 1$, $\tau(2) = -24$, $\tau(3) = 252$), $q$-series convergence,
coprime multiplicativity, prime-power Hecke recurrence, level-one Hecke eigenform action, and
cusp-form normalization uniqueness, develops the universal integral power series for
$E_2, E_4, E_6, \Delta$ together with Ramanujan's differential identities, and formalizes Lehmer's
nonvanishing conjecture together with its prime-power and prime-index equivalences.

## Main declarations

- `ModularForm.ramanujanTau`, `ModularForm.ramanujanTau_def`, `ModularForm.ramanujanTau_spec`,
  `ModularForm.coe_ramanujanTau`: Ramanujan's integer tau function $\tau(n) \in \mathbb{Z}$
  extracted from the integrality of the $q$-expansion coefficients of
  `ModularForm.discriminant`.
- `ModularForm.ramanujanTau_zero`, `ModularForm.ramanujanTau_one`,
  `ModularForm.ramanujanTau_two`, `ModularForm.ramanujanTau_three`,
  `ModularForm.hasSum_ramanujanTau_qParam`: initial values $\tau(0) = 0$, $\tau(1) = 1$,
  $\tau(2) = -24$, $\tau(3) = 252$, and pointwise $q$-series convergence to
  `ModularForm.discriminant`.
- `ModularForm.ramanujanTau_mul`, `ModularForm.ramanujanTau_prime_pow_add_two`: coprime
  multiplicativity and Ramanujan's prime-power recurrence
  $\tau(p^{r+2}) = \tau(p)\tau(p^{r+1}) - p^{11}\tau(p^r)$.
- `TauCeti.heckeTCuspLevelOne_discriminant`,
  `CuspForm.eq_discriminant_iff_qExpansion_coeff_one_eq_one`: level-one Hecke eigenrelation
  $T_n \Delta = \tau(n) \Delta$ and characterization of `CuspForm.discriminant` as the unique
  weight-$12$ level-one cusp form with first Fourier coefficient $1$.
- `ModularForm.eisensteinTwoSeries`, `ModularForm.eisensteinFourSeries`,
  `ModularForm.eisensteinSixSeries`, `ModularForm.discriminantSeries`,
  `ModularForm.mul_discriminantSeries_eq`,
  `ModularForm.twelve_mul_X_mul_derivative_eisensteinTwoSeries`,
  `ModularForm.three_mul_X_mul_derivative_eisensteinFourSeries`,
  `ModularForm.two_mul_X_mul_derivative_eisensteinSixSeries`: integral $q$-series of
  $E_2, E_4, E_6, \Delta$ over any commutative ring, complex $q$-expansion identifications,
  $1728\,\Delta = E_4^3 - E_6^2$, and Ramanujan's differential system.
- `ModularForm.LehmerTauConjecture`, `ModularForm.lehmerTauConjecture_def`,
  `ModularForm.lehmerTauConjecture_iff`, `ModularForm.ramanujanTau_prime_pow_ne_zero`,
  `ModularForm.lehmerTauConjecture_iff_forall_prime_pow`,
  `ModularForm.lehmerTauConjecture_iff_forall_prime`: Lehmer's nonvanishing conjecture
  $\forall n \ge 1,\ \tau(n) \neq 0$, its reduction to prime powers and to primes, and the
  conditional consequences and boundary/non-vacuity witnesses
  `ModularForm.LehmerTauConjecture.ramanujanTau_ne_zero`,
  `ModularForm.LehmerTauConjecture.ramanujanTau_prime_ne_zero`,
  `ModularForm.LehmerTauConjecture.hecke_eigenvalue_discriminant_ne_zero`,
  `ModularForm.LehmerTauConjecture.heckeTCuspLevelOne_discriminant_ne_zero`,
  `ModularForm.not_forall_ramanujanTau_ne_zero`, and `ModularForm.ramanujanTau_two_ne_zero`.
-/

public section

open UpperHalfPlane
open scoped MatrixGroups Polynomial

namespace ModularForm

/-! ### Ramanujan's Tau Function and Basic Identities -/

/-- Ramanujan's tau function $\tau(n) \in \mathbb{Z}$, defined as the integer $n$-th Fourier
coefficient of the modular discriminant $\Delta$. -/
noncomputable def ramanujanTau (n : ℕ) : ℤ :=
  (TauCeti.ModularForm.exists_discriminant_qExpansion_coeff_eq_intCast n).choose

/-- Explicit defining formula for `ModularForm.ramanujanTau`. -/
theorem ramanujanTau_def (n : ℕ) :
    ramanujanTau n =
      (TauCeti.ModularForm.exists_discriminant_qExpansion_coeff_eq_intCast n).choose := by
  rw [ramanujanTau]

/-- The $n$-th $q$-expansion coefficient of `ModularForm.discriminant` equals the integer
`ModularForm.ramanujanTau n` cast to `ℂ`. -/
theorem ramanujanTau_spec (n : ℕ) : (qExpansion 1 discriminant).coeff n = ramanujanTau n :=
  (TauCeti.ModularForm.exists_discriminant_qExpansion_coeff_eq_intCast n).choose_spec

/-- Viewing `ModularForm.ramanujanTau n` in `ℂ` yields the $n$-th $q$-expansion coefficient of
`ModularForm.discriminant`. -/
@[simp]
theorem coe_ramanujanTau (n : ℕ) :
    (ramanujanTau n : ℂ) = (qExpansion 1 discriminant).coeff n :=
  (ramanujanTau_spec n).symm

/-- The constant Fourier coefficient of the discriminant vanishes: $\tau(0) = 0$. -/
@[simp]
theorem ramanujanTau_zero : ramanujanTau 0 = 0 :=
  Int.cast_injective (α := ℂ)
    (by simpa using TauCeti.ModularForm.discriminant_qExpansion_coeff_zero)

/-- The first Fourier coefficient of the discriminant is $\tau(1) = 1$. -/
@[simp]
theorem ramanujanTau_one : ramanujanTau 1 = 1 :=
  Int.cast_injective (α := ℂ) (by simpa using discriminant_qExpansion_coeff_one)

/-- The second Fourier coefficient of the discriminant is $\tau(2) = -24$. -/
@[simp]
theorem ramanujanTau_two : ramanujanTau 2 = -24 :=
  Int.cast_injective (α := ℂ)
    (by simpa using TauCeti.ModularForm.discriminant_qExpansion_coeff_two)

/-- The third Fourier coefficient of the discriminant is $\tau(3) = 252$. -/
@[simp]
theorem ramanujanTau_three : ramanujanTau 3 = 252 :=
  Int.cast_injective (α := ℂ)
    (by simpa using TauCeti.ModularForm.discriminant_qExpansion_coeff_three)

/-- Pointwise $q$-expansion convergence $\Delta(\tau) = \sum_{n=0}^\infty \tau(n) q^n$ on the upper
half-plane, where $q = e^{2\pi i \tau}$. -/
theorem hasSum_ramanujanTau_qParam (τ : ℍ) :
    HasSum (fun n ↦ (ramanujanTau n : ℂ) • Function.Periodic.qParam 1 τ ^ n)
      (discriminant τ) := by
  simpa [smul_eq_mul, CuspForm.coe_discriminant] using
    ModularForm.hasSum_qExpansion CuspForm.discriminant one_pos one_mem_strictPeriods_SL τ

/-- Ramanujan's tau function is multiplicative on coprime natural numbers:
$\tau(mn) = \tau(m)\tau(n)$ whenever $\gcd(m, n) = 1$. -/
theorem ramanujanTau_mul {m n : ℕ} (hmn : Nat.Coprime m n) :
    ramanujanTau (m * n) = ramanujanTau m * ramanujanTau n := by
  apply Int.cast_injective (α := ℂ)
  simpa using TauCeti.ModularForm.discriminant_qExpansion_coeff_mul hmn

/-- Ramanujan's prime-power recurrence: for every prime $p$ and $r \in \mathbb{N}$,
$\tau(p^{r+2}) = \tau(p)\tau(p^{r+1}) - p^{11}\tau(p^r)$. -/
theorem ramanujanTau_prime_pow_add_two {p : ℕ} (hp : p.Prime) (r : ℕ) :
    ramanujanTau (p ^ (r + 2)) =
      ramanujanTau p * ramanujanTau (p ^ (r + 1)) - (p : ℤ) ^ 11 * ramanujanTau (p ^ r) := by
  apply Int.cast_injective (α := ℂ)
  simpa using TauCeti.ModularForm.discriminant_qExpansion_coeff_prime_pow_add_two hp r

end ModularForm

/-! ### Hecke Action and Normalization Uniqueness -/

namespace TauCeti

/-- The level-one Hecke operator $T_n$ ($n \ge 1$) acts on `CuspForm.discriminant` by
multiplication by $\tau(n)$. -/
theorem heckeTCuspLevelOne_discriminant (n : ℕ) [NeZero n] :
    TauCeti.heckeTCuspLevelOne 12 n CuspForm.discriminant =
      (ModularForm.ramanujanTau n : ℂ) • CuspForm.discriminant := by
  obtain ⟨c, hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve
    (TauCeti.heckeTCuspLevelOne 12 n CuspForm.discriminant)
  have h1 := TauCeti.qExpansion_coeff_one_heckeTCuspLevelOne 12 n CuspForm.discriminant
  rw [← hc, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
    PowerSeries.coeff_smul, smul_eq_mul, CuspForm.coe_discriminant,
    ModularForm.discriminant_qExpansion_coeff_one, mul_one,
    ← ModularForm.coe_ramanujanTau] at h1
  rw [← hc, h1]

end TauCeti

namespace CuspForm

/-- A weight-$12$ cusp form for $\mathrm{SL}_2(\mathbb{Z})$ equals `CuspForm.discriminant` if and
only if its first $q$-expansion coefficient equals $1$. -/
theorem eq_discriminant_iff_qExpansion_coeff_one_eq_one (f : CuspForm 𝒮ℒ 12) :
    f = CuspForm.discriminant ↔ (qExpansion 1 f).coeff 1 = 1 := by
  constructor
  · rintro rfl
    simpa [CuspForm.coe_discriminant] using ModularForm.discriminant_qExpansion_coeff_one
  · intro h1
    obtain ⟨c, rfl⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve f
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
      PowerSeries.coeff_smul, smul_eq_mul, CuspForm.coe_discriminant,
      ModularForm.discriminant_qExpansion_coeff_one, mul_one] at h1
    simp [h1]

end CuspForm

/-! ### Lehmer's Nonvanishing Conjecture -/

namespace ModularForm

/-- **Lehmer's conjecture** on the nonvanishing of Ramanujan's tau function:
$\tau(n) \neq 0$ for every integer $n \ge 1$. -/
def LehmerTauConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ramanujanTau n ≠ 0

/-- Defining proposition of `ModularForm.LehmerTauConjecture`. -/
theorem lehmerTauConjecture_def :
    LehmerTauConjecture = ∀ n : ℕ, 1 ≤ n → ramanujanTau n ≠ 0 := by
  rw [LehmerTauConjecture]

/-- `ModularForm.LehmerTauConjecture` restated as nonvanishing for all nonzero indices
$n \in \mathbb{N}$. -/
theorem lehmerTauConjecture_iff :
    LehmerTauConjecture ↔ ∀ n : ℕ, n ≠ 0 → ramanujanTau n ≠ 0 := by
  simp only [lehmerTauConjecture_def, Nat.one_le_iff_ne_zero]

/-- Two-step recurrence identity $(\alpha - \beta) \tau(p^m) = \alpha^{m+1} - \beta^{m+1}$ for roots
$\alpha, \beta$ of $X^2 - \tau(p) X + p^{11}$. -/
private lemma sub_mul_ramanujanTau_prime_pow {p : ℕ} (hp : p.Prime) {α β : ℂ}
    (hsum : α + β = (ramanujanTau p : ℂ)) (hprod : α * β = (p : ℂ) ^ 11) (m : ℕ) :
    (α - β) * (ramanujanTau (p ^ m) : ℂ) = α ^ (m + 1) - β ^ (m + 1) := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [pow_one, ← hsum]
    ring
  | more m ih0 ih1 =>
    rw [ramanujanTau_prime_pow_add_two hp m]
    push_cast
    rw [← hsum, ← hprod]
    linear_combination (α + β) * ih1 - α * β * ih0

/-- Repeated-root specialization $\tau(p^m) = (m + 1) \alpha^m$ when $\alpha$ is a double root of
$X^2 - \tau(p) X + p^{11}$. -/
private lemma ramanujanTau_prime_pow_of_double_root {p : ℕ} (hp : p.Prime) {α : ℂ}
    (hsum : α + α = (ramanujanTau p : ℂ)) (hprod : α * α = (p : ℂ) ^ 11) (m : ℕ) :
    (ramanujanTau (p ^ m) : ℂ) = ((m + 1 : ℕ) : ℂ) * α ^ m := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [pow_one, ← hsum]
    ring
  | more m ih0 ih1 =>
    rw [ramanujanTau_prime_pow_add_two hp m]
    push_cast
    rw [← hsum, ← hprod, ih0, ih1]
    push_cast
    ring

/-- Factorization of the Hecke polynomial $X^2 - \tau(p) X + p^{11}$ over $\mathbb{C}$. -/
private lemma exists_roots_ramanujanTau_quadratic (p : ℕ) :
    ∃ α β : ℂ, α + β = (ramanujanTau p : ℂ) ∧ α * β = (p : ℂ) ^ 11 := by
  let t : ℂ := (ramanujanTau p : ℂ)
  let q : ℂ := (p : ℂ) ^ 11
  let P : ℂ[X] := Polynomial.X ^ 2 + (Polynomial.C (-t) * Polynomial.X + Polynomial.C q)
  have hlt : (Polynomial.C (-t) * Polynomial.X + Polynomial.C q).degree <
      (Polynomial.X ^ 2 : ℂ[X]).degree := by
    refine (Polynomial.degree_add_le _ _).trans_lt ?_
    rw [Polynomial.degree_X_pow]
    exact max_lt ((Polynomial.degree_C_mul_X_le (-t)).trans_lt (by norm_num))
      (Polynomial.degree_C_le.trans_lt (by norm_num))
  have hdeg : 0 < P.degree := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
    norm_num
  obtain ⟨α, hα⟩ := Complex.exists_root hdeg
  refine ⟨α, t - α, by ring, ?_⟩
  have hroot : α ^ 2 - t * α + q = 0 := by
    simpa [P, sub_eq_add_neg, add_assoc] using hα
  linear_combination -hroot

/-- Elimination of $\tau(p)^2 = c p^{11}$ for $c \in \{1, 2, 3\}$ via $p$-adic valuation and
the explicit values $\tau(2) = -24$, $\tau(3) = 252$. -/
private lemma ramanujanTau_sq_eq_mul_prime_pow_eleven_false {p : ℕ} (hp : p.Prime) {c : ℤ}
    (hc_pos : 0 < c) (hc_lt : c < 4) (hc_eq : (ramanujanTau p : ℤ) ^ 2 = c * (p : ℤ) ^ 11) :
    False := by
  let a : ℕ := (ramanujanTau p).natAbs
  let b : ℕ := c.toNat
  have hb_cases : b = 1 ∨ b = 2 ∨ b = 3 := by
    dsimp [b]
    omega
  have hb_ne : b ≠ 0 := by
    dsimp [b]
    omega
  have hnat_eq : a ^ 2 = b * p ^ 11 := by
    have ha_sq : (a : ℤ) ^ 2 = (ramanujanTau p : ℤ) ^ 2 := Int.natAbs_sq _
    have hb_int : (b : ℤ) = c := Int.toNat_of_nonneg (by omega)
    have hint : ((a ^ 2 : ℕ) : ℤ) = ((b * p ^ 11 : ℕ) : ℤ) := by
      push_cast
      rw [ha_sq, hb_int, hc_eq]
    exact Int.ofNat.inj hint
  have hfac := congrArg (fun n : ℕ ↦ n.factorization p) hnat_eq
  rw [Nat.factorization_pow, smul_apply, smul_eq_mul,
    Nat.factorization_mul hb_ne (pow_ne_zero 11 hp.ne_zero), add_apply,
    Nat.factorization_pow_self hp] at hfac
  have hp_dvd_b : p ∣ b := Nat.dvd_of_factorization_pos (by omega)
  rcases hb_cases with hb | hb | hb
  · rw [hb] at hp_dvd_b
    exact hp.not_dvd_one hp_dvd_b
  · rw [hb] at hp_dvd_b
    obtain rfl : p = 2 := (Nat.dvd_prime Nat.prime_two).mp hp_dvd_b |>.resolve_left hp.ne_one
    rw [ramanujanTau_two, show c = 2 by omega] at hc_eq
    norm_num at hc_eq
  · rw [hb] at hp_dvd_b
    obtain rfl : p = 3 := (Nat.dvd_prime Nat.prime_three).mp hp_dvd_b |>.resolve_left hp.ne_one
    rw [ramanujanTau_three, show c = 3 by omega] at hc_eq
    norm_num at hc_eq

/-- For a prime $p$ with $\tau(p) \neq 0$, every prime power $\tau(p^r)$ ($r \in \mathbb{N}$)
is nonzero. -/
theorem ramanujanTau_prime_pow_ne_zero {p : ℕ} (hp : p.Prime) (hp₀ : ramanujanTau p ≠ 0)
    (r : ℕ) : ramanujanTau (p ^ r) ≠ 0 := by
  classical
  by_contra hvan
  have hex : ∃ k : ℕ, ramanujanTau (p ^ k) = 0 := ⟨r, hvan⟩
  let k₀ : ℕ := Nat.find hex
  have hk₀ : ramanujanTau (p ^ k₀) = 0 := Nat.find_spec hex
  have hk₀_ne_zero : k₀ ≠ 0 := by
    intro h0
    rw [h0, pow_zero, ramanujanTau_one] at hk₀
    exact one_ne_zero hk₀
  have hk₀_ne_one : k₀ ≠ 1 := by
    intro h1
    rw [h1, pow_one] at hk₀
    exact hp₀ hk₀
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℕ, k₀ = r₀ + 2 := ⟨k₀ - 2, by omega⟩
  rw [hr₀] at hk₀
  obtain ⟨α, β, hsum, hprod⟩ := exists_roots_ramanujanTau_quadratic p
  have hq_ne : (p : ℂ) ^ 11 ≠ 0 := pow_ne_zero 11 (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hα_ne : α ≠ 0 := fun h ↦ hq_ne (by simpa [h] using hprod.symm)
  have hβ_ne : β ≠ 0 := fun h ↦ hq_ne (by simpa [h] using hprod.symm)
  have hα_ne_β : α ≠ β := by
    intro hEq
    subst hEq
    have hdbl := ramanujanTau_prime_pow_of_double_root hp hsum hprod (r₀ + 2)
    rw [hk₀, Int.cast_zero] at hdbl
    have hmul_ne : ((r₀ + 2 + 1 : ℕ) : ℂ) * α ^ (r₀ + 2) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hα_ne)
    exact hmul_ne hdbl.symm
  have hrec := sub_mul_ramanujanTau_prime_pow hp hsum hprod (r₀ + 2)
  rw [hk₀, Int.cast_zero, mul_zero] at hrec
  have hpow_eq : α ^ (r₀ + 3) = β ^ (r₀ + 3) := sub_eq_zero.mp hrec.symm
  let ζ : ℂ := α / β
  have hζ_pow : ζ ^ (r₀ + 3) = 1 := by
    rw [div_pow, hpow_eq, div_self (pow_ne_zero _ hβ_ne)]
  have hζ_norm : ‖ζ‖ = 1 := by
    have hnorm_pow : ‖ζ‖ ^ (r₀ + 3) = 1 := by
      rw [← norm_pow, hζ_pow, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) (by omega)).mp hnorm_pow
  have hζ_inv_pow : (ζ⁻¹) ^ (r₀ + 3) = 1 := by
    rw [inv_pow, hζ_pow, inv_one]
  have hmonic : (Polynomial.X ^ (r₀ + 3) - 1 : ℤ[X]).Monic :=
    Polynomial.monic_X_pow_sub_C _ (by omega)
  have hζ_int : IsIntegral ℤ ζ := ⟨Polynomial.X ^ (r₀ + 3) - 1, hmonic, by simp [hζ_pow]⟩
  have hζ_inv_int : IsIntegral ℤ ζ⁻¹ :=
    ⟨Polynomial.X ^ (r₀ + 3) - 1, hmonic, by simp [hζ_inv_pow]⟩
  have htwo_int : IsIntegral ℤ (2 : ℂ) :=
    ⟨Polynomial.X - 2, Polynomial.monic_X_sub_C 2, by simp⟩
  let cRat : ℚ := (ramanujanTau p : ℚ) ^ 2 / (p : ℚ) ^ 11
  have hsum_ζ : ζ + ζ⁻¹ + 2 = (cRat : ℂ) := by
    have h1 : ζ + ζ⁻¹ + 2 = (α + β) ^ 2 / (α * β) := by
      simp only [ζ, inv_div]
      field_simp [hα_ne, hβ_ne]
      ring
    rw [h1, hsum, hprod]
    simp [cRat]
  have hcRat_int : IsIntegral ℤ (cRat : ℂ) := by
    rw [← hsum_ζ]
    exact (hζ_int.add hζ_inv_int).add htwo_int
  obtain ⟨c, hc⟩ := (IsIntegral.mem_range_ratCast_iff hcRat_int).mp ⟨cRat, rfl⟩
  have hc_rat : (c : ℚ) = cRat := Rat.cast_injective (α := ℂ) (by simpa using hc)
  have hc_pos : 0 < c := by
    have hq_pos : (0 : ℚ) < (p : ℚ) ^ 11 := pow_pos (Nat.cast_pos.mpr hp.pos) 11
    have ht_pos : (0 : ℚ) < (ramanujanTau p : ℚ) ^ 2 :=
      sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hp₀)
    have hc_rat_pos : (0 : ℚ) < cRat := div_pos ht_pos hq_pos
    exact Int.cast_pos.mp (hc_rat.symm ▸ hc_rat_pos)
  have hc_le : c ≤ 4 := by
    have hnorm : ‖((c - 2 : ℤ) : ℂ)‖ ≤ 2 := by
      have heq : ((c - 2 : ℤ) : ℂ) = ζ + ζ⁻¹ := by
        push_cast
        rw [hc, ← hsum_ζ]
        ring
      rw [heq]
      calc ‖ζ + ζ⁻¹‖ ≤ ‖ζ‖ + ‖ζ⁻¹‖ := norm_add_le _ _
        _ = 2 := by
          rw [norm_inv, hζ_norm, inv_one]
          norm_num
    have habs : |((c - 2 : ℤ) : ℝ)| ≤ 2 := by
      simpa only [Complex.norm_intCast] using hnorm
    have hle_int : c - 2 ≤ 2 := by exact_mod_cast (abs_le.mp habs).2
    omega
  have hc_ne_four : c ≠ 4 := by
    intro h4
    have h4C : (4 : ℂ) = (ramanujanTau p : ℂ) ^ 2 / (p : ℂ) ^ 11 := by
      have : ((4 : ℤ) : ℂ) = (cRat : ℂ) := by rw [← h4, hc]
      simpa [cRat] using this
    have hsq : (α - β) ^ 2 = 0 := by
      have htq : (ramanujanTau p : ℂ) ^ 2 = 4 * (p : ℂ) ^ 11 := by
        rw [← div_eq_iff hq_ne]
        exact h4C.symm
      rw [← hsum, ← hprod] at htq
      linear_combination htq
    exact hα_ne_β (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  have hc_eq : (ramanujanTau p : ℤ) ^ 2 = c * (p : ℤ) ^ 11 := by
    have hp_ne_rat : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hrat : (ramanujanTau p : ℚ) ^ 2 = (c : ℚ) * (p : ℚ) ^ 11 := by
      dsimp [cRat] at hc_rat
      rw [hc_rat]
      field_simp [hp_ne_rat]
    exact_mod_cast hrat
  exact ramanujanTau_sq_eq_mul_prime_pow_eleven_false hp hc_pos (by omega) hc_eq

/-- `ModularForm.LehmerTauConjecture` holds if and only if $\tau(p^r) \neq 0$ for every prime $p$
and every exponent $r \in \mathbb{N}$. -/
theorem lehmerTauConjecture_iff_forall_prime_pow :
    LehmerTauConjecture ↔ ∀ p : ℕ, p.Prime → ∀ r : ℕ, ramanujanTau (p ^ r) ≠ 0 := by
  refine ⟨fun h p hp r ↦ h (p ^ r) (Nat.one_le_pow r p hp.pos), fun h ↦ ?_⟩
  rw [lehmerTauConjecture_iff]
  intro n hn
  induction n using Nat.strong_induction_on with | _ n ih =>
  rcases eq_or_ne n 1 with rfl | hn1
  · simp
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime hn1
  let pk := p ^ n.factorization p
  let m := n / pk
  have hcop : Nat.Coprime pk m := (Nat.coprime_ordCompl hp hn).pow_left _
  have hmul : pk * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hord_pos : 1 ≤ n.factorization p :=
    (hp.dvd_iff_one_le_factorization hn).mp (Nat.minFac_dvd n)
  have hord_gt_one : 1 < pk := one_lt_pow₀ hp.one_lt (by omega)
  have hm_pos : 0 < m := Nat.ordCompl_pos p hn
  have hm_lt : m < n := by
    calc m = 1 * m := (one_mul _).symm
      _ < pk * m := Nat.mul_lt_mul_of_pos_right hord_gt_one hm_pos
      _ = n := hmul
  rw [← hmul, ramanujanTau_mul hcop]
  exact mul_ne_zero (h p hp (n.factorization p)) (ih m hm_lt hm_pos.ne')

/-- `ModularForm.LehmerTauConjecture` holds if and only if $\tau(p) \neq 0$ for every prime
$p$. -/
theorem lehmerTauConjecture_iff_forall_prime :
    LehmerTauConjecture ↔ ∀ p : ℕ, p.Prime → ramanujanTau p ≠ 0 := by
  refine ⟨fun h p hp ↦ h p hp.one_lt.le, fun h ↦ ?_⟩
  exact lehmerTauConjecture_iff_forall_prime_pow.mpr
    fun p hp r ↦ ramanujanTau_prime_pow_ne_zero hp (h p hp) r

/-- Under `ModularForm.LehmerTauConjecture`, $\tau(n) \neq 0$ for every $n \ge 1$. -/
theorem LehmerTauConjecture.ramanujanTau_ne_zero
    (h : LehmerTauConjecture) {n : ℕ} (hn : 1 ≤ n) : ramanujanTau n ≠ 0 :=
  h n hn

/-- Under `ModularForm.LehmerTauConjecture`, $\tau(p) \neq 0$ for every prime $p$. -/
theorem LehmerTauConjecture.ramanujanTau_prime_ne_zero
    (h : LehmerTauConjecture) {p : ℕ} (hp : p.Prime) : ramanujanTau p ≠ 0 :=
  h p hp.one_lt.le

/-- Under `ModularForm.LehmerTauConjecture`, every positive-index Hecke eigenvalue of
`TauCeti.discriminantEigenform` is nonzero. -/
theorem LehmerTauConjecture.hecke_eigenvalue_discriminant_ne_zero
    (h : LehmerTauConjecture) (n : ℕ+) :
    TauCeti.discriminantEigenform.eigenvalue n ≠ 0 := by
  rw [TauCeti.discriminantEigenform_eigenvalue_eq_qExpansion_coeff, ← coe_ramanujanTau]
  exact Int.cast_ne_zero.mpr (h n n.pos)

/-- Under `ModularForm.LehmerTauConjecture`, the level-one Hecke operator $T_n$ does not
annihilate `CuspForm.discriminant` for any $n \ge 1$. -/
theorem LehmerTauConjecture.heckeTCuspLevelOne_discriminant_ne_zero
    (h : LehmerTauConjecture) (n : ℕ) [NeZero n] :
    TauCeti.heckeTCuspLevelOne 12 n CuspForm.discriminant ≠ 0 := by
  rw [TauCeti.heckeTCuspLevelOne_discriminant]
  exact smul_ne_zero (Int.cast_ne_zero.mpr (h n (Nat.pos_of_neZero n)))
    (DFunLike.ne_iff.mpr ⟨UpperHalfPlane.I, discriminant_ne_zero _⟩)

/-- Sharpness witness for the lower bound $1 \le n$ in `ModularForm.LehmerTauConjecture`:
$\tau(0) = 0$, so `ramanujanTau` does not avoid zero on all of $\mathbb{N}$. -/
theorem not_forall_ramanujanTau_ne_zero : ¬ ∀ n : ℕ, ramanujanTau n ≠ 0 :=
  fun h ↦ h 0 ramanujanTau_zero

/-- Concrete non-vacuity witness showing $\tau(2) = -24 \neq 0$. -/
theorem ramanujanTau_two_ne_zero : ramanujanTau 2 ≠ 0 := by
  norm_num

/-! ### Formal $q$-Series of Eisenstein Series, Discriminant, and Ramanujan Identities -/

section EisensteinQSeries

open scoped Manifold ModularForm PowerSeries Topology

private lemma map_divisorSumSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (k : ℕ) :
    PowerSeries.map φ (TauCeti.divisorSumSeries (R := R) k) =
      TauCeti.divisorSumSeries (R := S) k := by
  ext n; simp

/-- The integral $q$-expansion of the weight-$2$ Eisenstein series:
$P_R(X) = 1 - 24 \sum_{n=1}^{\infty} \sigma_1(n) X^n \in R\llbracket X \rrbracket$. -/
noncomputable def eisensteinTwoSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  1 - 24 * TauCeti.divisorSumSeries (R := R) 1

/-- Definitional unfolding of `ModularForm.eisensteinTwoSeries`. -/
theorem eisensteinTwoSeries_def (R : Type*) [CommRing R] :
    eisensteinTwoSeries R = 1 - 24 * TauCeti.divisorSumSeries (R := R) 1 := by
  rw [eisensteinTwoSeries]

@[simp, grind =]
theorem coeff_eisensteinTwoSeries (R : Type*) [CommRing R] (n : ℕ) :
    (eisensteinTwoSeries R).coeff n =
      if n = 0 then 1 else -24 * (ArithmeticFunction.sigma 1 n : R) := by
  rw [eisensteinTwoSeries_def]
  rcases eq_or_ne n 0 with rfl | hn <;>
    simp [*, PowerSeries.coeff_one, PowerSeries.coeff_ofNat_mul]

@[simp, grind =]
theorem constantCoeff_eisensteinTwoSeries (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (eisensteinTwoSeries R) = 1 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply]

@[simp]
theorem map_eisensteinTwoSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (eisensteinTwoSeries R) = eisensteinTwoSeries S := by
  simp [eisensteinTwoSeries_def, map_ofNat, map_divisorSumSeries]

/-- The integral $q$-expansion of the weight-$4$ Eisenstein series:
$Q_R(X) = 1 + 240 \sum_{n=1}^{\infty} \sigma_3(n) X^n \in R\llbracket X \rrbracket$. -/
noncomputable def eisensteinFourSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  1 + 240 * TauCeti.divisorSumSeries (R := R) 3

/-- Definitional unfolding of `ModularForm.eisensteinFourSeries`. -/
theorem eisensteinFourSeries_def (R : Type*) [CommRing R] :
    eisensteinFourSeries R = 1 + 240 * TauCeti.divisorSumSeries (R := R) 3 := by
  rw [eisensteinFourSeries]

@[simp, grind =]
theorem coeff_eisensteinFourSeries (R : Type*) [CommRing R] (n : ℕ) :
    (eisensteinFourSeries R).coeff n =
      if n = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 n : R) := by
  rw [eisensteinFourSeries_def]
  rcases eq_or_ne n 0 with rfl | hn <;>
    simp [*, PowerSeries.coeff_one, PowerSeries.coeff_ofNat_mul]

@[simp, grind =]
theorem constantCoeff_eisensteinFourSeries (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (eisensteinFourSeries R) = 1 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply]

@[simp]
theorem map_eisensteinFourSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (eisensteinFourSeries R) = eisensteinFourSeries S := by
  simp [eisensteinFourSeries_def, map_ofNat, map_divisorSumSeries]

/-- The integral $q$-expansion of the weight-$6$ Eisenstein series:
$R_R(X) = 1 - 504 \sum_{n=1}^{\infty} \sigma_5(n) X^n \in R\llbracket X \rrbracket$. -/
noncomputable def eisensteinSixSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  1 - 504 * TauCeti.divisorSumSeries (R := R) 5

/-- Definitional unfolding of `ModularForm.eisensteinSixSeries`. -/
theorem eisensteinSixSeries_def (R : Type*) [CommRing R] :
    eisensteinSixSeries R = 1 - 504 * TauCeti.divisorSumSeries (R := R) 5 := by
  rw [eisensteinSixSeries]

@[simp, grind =]
theorem coeff_eisensteinSixSeries (R : Type*) [CommRing R] (n : ℕ) :
    (eisensteinSixSeries R).coeff n =
      if n = 0 then 1 else -504 * (ArithmeticFunction.sigma 5 n : R) := by
  rw [eisensteinSixSeries_def]
  rcases eq_or_ne n 0 with rfl | hn <;>
    simp [*, PowerSeries.coeff_one, PowerSeries.coeff_ofNat_mul]

@[simp, grind =]
theorem constantCoeff_eisensteinSixSeries (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (eisensteinSixSeries R) = 1 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply]

@[simp]
theorem map_eisensteinSixSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (eisensteinSixSeries R) = eisensteinSixSeries S := by
  simp [eisensteinSixSeries_def, map_ofNat, map_divisorSumSeries]

/-- The integral discriminant power series $\Delta_R(X) = \sum_{n=0}^{\infty} \tau(n) X^n$ over
any commutative ring `R`. -/
noncomputable def discriminantSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (ramanujanTau n : R)

/-- Definitional unfolding of `ModularForm.discriminantSeries`. -/
theorem discriminantSeries_def (R : Type*) [CommRing R] :
    discriminantSeries R = PowerSeries.mk fun n ↦ (ramanujanTau n : R) := by
  rw [discriminantSeries]

@[simp, grind =]
theorem coeff_discriminantSeries (R : Type*) [CommRing R] (n : ℕ) :
    (discriminantSeries R).coeff n = (ramanujanTau n : R) :=
  PowerSeries.coeff_mk n _

@[simp, grind =]
theorem constantCoeff_discriminantSeries (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (discriminantSeries R) = 0 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply]

@[simp]
theorem map_discriminantSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (discriminantSeries R) = discriminantSeries S := by
  ext n; simp

private lemma E2_hasSum_qExpansion (τ : ℍ) :
    HasSum (fun m : ℕ ↦
      (if m = 0 then (1 : ℂ) else -24 * (ArithmeticFunction.sigma 1 m : ℂ)) •
        Function.Periodic.qParam 1 (τ : ℂ) ^ m) (EisensteinSeries.E2 τ) := by
  simpa [Function.Periodic.qParam] using (EisensteinSeries.hasSum_qExpansion_E2 (z := τ))

private lemma E2_isBoundedAtImInfty : IsBoundedAtImInfty EisensteinSeries.E2 :=
  UpperHalfPlane.isBoundedAtImInfty_of_hasSum_qExpansion zero_lt_one E2_hasSum_qExpansion

private lemma periodic_E2_comp_ofComplex :
    Function.Periodic (EisensteinSeries.E2 ∘ UpperHalfPlane.ofComplex) 1 :=
  EisensteinSeries.E2_periodic

private lemma analyticAt_cuspFunction_E2 :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero one_pos periodic_E2_comp_ofComplex
    E2_mdifferentiable E2_isBoundedAtImInfty

private lemma qExpansion_E2 :
    qExpansion 1 EisensteinSeries.E2 = 1 - 24 * TauCeti.divisorSumSeries (R := ℂ) 1 := by
  have h1 := (UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction zero_lt_one
    analyticAt_cuspFunction_E2 E2_hasSum_qExpansion).hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt (cuspFunction 1 EisensteinSeries.E2)
      (.ofScalars ℂ fun m ↦ (qExpansion 1 EisensteinSeries.E2).coeff m) 0 := by
    simpa [UpperHalfPlane.qExpansion_coeff, div_eq_mul_inv, mul_comm] using
      analyticAt_cuspFunction_E2.hasFPowerSeriesAt
  ext n
  have hc := congr_arg (fun s : FormalMultilinearSeries ℂ ℂ ℂ ↦ s.coeff n)
    (h1.eq_formalMultilinearSeries h2)
  rw [← eisensteinTwoSeries_def, coeff_eisensteinTwoSeries]
  simpa using hc.symm

/-- Over $\mathbb{C}$, `eisensteinTwoSeries ℂ` equals `qExpansion 1 EisensteinSeries.E2`. -/
theorem eisensteinTwoSeries_complex_eq :
    eisensteinTwoSeries ℂ = qExpansion 1 EisensteinSeries.E2 := by
  rw [eisensteinTwoSeries_def, qExpansion_E2]

/-- Over $\mathbb{C}$, `eisensteinFourSeries ℂ` equals `qExpansion 1 ModularForm.E₄`. -/
theorem eisensteinFourSeries_complex_eq :
    eisensteinFourSeries ℂ = qExpansion 1 E₄ := by
  simp [TauCeti.ModularForm.qExpansion_E₄_eq, map_ofNat, map_divisorSumSeries,
    eisensteinFourSeries_def]

/-- Over $\mathbb{C}$, `eisensteinSixSeries ℂ` equals `qExpansion 1 ModularForm.E₆`. -/
theorem eisensteinSixSeries_complex_eq :
    eisensteinSixSeries ℂ = qExpansion 1 E₆ := by
  simp [TauCeti.ModularForm.qExpansion_E₆_eq, map_ofNat, map_divisorSumSeries,
    eisensteinSixSeries_def]

/-- Over $\mathbb{C}$, `discriminantSeries ℂ` equals `qExpansion 1 ModularForm.discriminant`. -/
theorem discriminantSeries_complex_eq :
    discriminantSeries ℂ = qExpansion 1 discriminant := by
  ext n; simp [coe_ramanujanTau]

private lemma intCast_eq_of_complex_qExpansion {f g : PowerSeries ℤ}
    (hC : PowerSeries.map (Int.castRingHom ℂ) f = PowerSeries.map (Int.castRingHom ℂ) g) :
    f = g := by
  ext n
  exact Int.cast_injective (α := ℂ)
    (by simpa [PowerSeries.coeff_map] using PowerSeries.ext_iff.mp hC n)

/-- Over every commutative ring `R`, $1728\,\Delta_R(X) = Q_R(X)^3 - R_R(X)^2$. -/
theorem mul_discriminantSeries_eq (R : Type*) [CommRing R] :
    1728 * discriminantSeries R = eisensteinFourSeries R ^ 3 - eisensteinSixSeries R ^ 2 := by
  have hint :
      1728 * discriminantSeries ℤ = eisensteinFourSeries ℤ ^ 3 - eisensteinSixSeries ℤ ^ 2 := by
    have hm := congrArg ((1728 : ℂ) • ·)
      TauCeti.ModularForm.qExpansion_discriminant_eq_E₄_cube_sub_E₆_sq
    rw [← discriminantSeries_complex_eq, ← eisensteinFourSeries_complex_eq,
      ← eisensteinSixSeries_complex_eq, smul_smul, mul_inv_cancel₀ (by norm_num), one_smul] at hm
    refine intCast_eq_of_complex_qExpansion ?_
    rw [map_mul, map_ofNat, map_sub, map_pow, map_pow, map_discriminantSeries,
      map_eisensteinFourSeries, map_eisensteinSixSeries, ← hm, PowerSeries.smul_eq_C_mul,
      map_ofNat]
  simpa [map_mul, map_sub, map_pow, map_ofNat] using
    congrArg (PowerSeries.map (Int.castRingHom R)) hint

private lemma analyticAt_cuspFunction_E4 :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 ⇑E₄) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL

private lemma analyticAt_cuspFunction_E6 :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 ⇑E₆) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero E₆ one_pos one_mem_strictPeriods_SL

private lemma analyticAt_cuspFunction_sub {f g : ℍ → ℂ}
    (hf : AnalyticAt ℂ (cuspFunction 1 f) 0) (hg : AnalyticAt ℂ (cuspFunction 1 g) 0) :
    AnalyticAt ℂ (cuspFunction 1 (f - g)) 0 :=
  (UpperHalfPlane.cuspFunction_sub hf.continuousAt hg.continuousAt).symm ▸ hf.sub hg

private lemma analyticAt_cuspFunction_mul {f g : ℍ → ℂ}
    (hf : AnalyticAt ℂ (cuspFunction 1 f) 0) (hg : AnalyticAt ℂ (cuspFunction 1 g) 0) :
    AnalyticAt ℂ (cuspFunction 1 (f * g)) 0 :=
  (UpperHalfPlane.cuspFunction_mul hf.continuousAt hg.continuousAt).symm ▸ hf.mul hg

private lemma analyticAt_cuspFunction_sq {f : ℍ → ℂ}
    (hf : AnalyticAt ℂ (cuspFunction 1 f) 0) :
    AnalyticAt ℂ (cuspFunction 1 (f ^ 2)) 0 :=
  pow_two f ▸ analyticAt_cuspFunction_mul hf hf

private lemma qExpansion_nat_mul_smul_inv_sub (c : ℕ) (hc : (c : ℂ) ≠ 0) {g h : ℍ → ℂ}
    (hg : AnalyticAt ℂ (cuspFunction 1 g) 0) (hh : AnalyticAt ℂ (cuspFunction 1 h) 0) :
    (c : ℂ⟦X⟧) * qExpansion 1 (((c : ℂ)⁻¹) • (g - h)) = qExpansion 1 g - qExpansion 1 h := by
  rw [UpperHalfPlane.qExpansion_smul (analyticAt_cuspFunction_sub hg hh) ((c : ℂ)⁻¹),
    UpperHalfPlane.qExpansion_sub hg hh, PowerSeries.smul_eq_C_mul, ← mul_assoc,
    ← map_natCast (PowerSeries.C (R := ℂ)) c, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]

private lemma periodic_normalizedDerivOfComplex {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1) :
    Function.Periodic (Derivative.normalizedDerivOfComplex f ∘ UpperHalfPlane.ofComplex) 1 := by
  intro z
  simp only [Function.comp_apply, Derivative.normalizedDerivOfComplex]
  by_cases hz : 0 < z.im
  · rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz,
      UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using hz)]
    congr 1
    have hshift : (fun w : ℂ ↦ f (UpperHalfPlane.ofComplex (w + 1))) =
        f ∘ UpperHalfPlane.ofComplex := by ext w; exact hfper w
    simpa [Function.comp_apply, hshift] using
      (deriv_comp_add_const (f ∘ UpperHalfPlane.ofComplex) (1 : ℂ) z).symm
  · rw [UpperHalfPlane.ofComplex_apply_of_im_nonpos (le_of_not_gt hz),
      UpperHalfPlane.ofComplex_apply_of_im_nonpos (le_of_not_gt (by simpa using hz))]

private lemma normalizedDerivOfComplex_eq_qParam_mul_deriv_cuspFunction {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1)
    (hfhol : MDiff f) (hfbdd : IsBoundedAtImInfty f) (z : ℍ) :
    Derivative.normalizedDerivOfComplex f z = Function.Periodic.qParam 1 (z : ℂ) *
      deriv (cuspFunction 1 f) (Function.Periodic.qParam 1 (z : ℂ)) := by
  let g := cuspFunction 1 f
  have hgdiff := UpperHalfPlane.differentiableAt_cuspFunction zero_lt_one hfper hfhol hfbdd
    (Function.Periodic.norm_qParam_lt_one zero_lt_one z.im_pos)
  have hlin : HasDerivAt (fun w : ℂ ↦ 2 * Real.pi * Complex.I * w)
      (2 * Real.pi * Complex.I) (z : ℂ) := by
    simpa using (hasDerivAt_id (z : ℂ)).const_mul (2 * Real.pi * Complex.I)
  have hqeq : Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) =
      Function.Periodic.qParam 1 (z : ℂ) := by
    simp [Function.Periodic.qParam]
  have hcomp := (hqeq.symm ▸ hgdiff.hasDerivAt).comp (z : ℂ) hlin.cexp
  have heq : (f ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 (z : ℂ)]
      (g ∘ fun w : ℂ ↦ Complex.exp (2 * Real.pi * Complex.I * w)) := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    have hqw : Complex.exp (2 * Real.pi * Complex.I * w) =
        Function.Periodic.qParam 1 (⟨w, hw⟩ : ℍ) := by
      simp [Function.Periodic.qParam]
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw, hqw]
    exact (UpperHalfPlane.eq_cuspFunction ⟨w, hw⟩ one_ne_zero hfper).symm
  rw [Derivative.normalizedDerivOfComplex, heq.deriv_eq, hcomp.deriv, hqeq]
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  field_simp [h2pi]

private lemma cuspFunction_normalizedDerivOfComplex_eq_eventually {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1)
    (hfhol : MDiff f) (hfbdd : IsBoundedAtImInfty f) :
    cuspFunction 1 (Derivative.normalizedDerivOfComplex f) =ᶠ[𝓝 (0 : ℂ)]
      fun q : ℂ ↦ q * deriv (cuspFunction 1 f) q := by
  have hDper := periodic_normalizedDerivOfComplex hfper
  have hDzero := Derivative.isZeroAtImInfty_normalizedDerivOfComplex hfhol hfbdd
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with q hq
  rw [Metric.mem_ball, dist_zero_right] at hq
  by_cases hq0 : q = 0
  · subst hq0; simpa using hDzero.cuspFunction_apply_zero zero_lt_one
  · let τ : ℍ := ⟨Complex.log q / (2 * Real.pi * Complex.I), by
      have hdiv : Complex.log q / (2 * Real.pi * Complex.I) =
          -Complex.I * (Complex.log q / ((2 * Real.pi : ℝ) : ℂ)) := by
        have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
        push_cast; field_simp [h2pi, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
      have him : (Complex.log q / (2 * Real.pi * Complex.I)).im =
          -Real.log ‖q‖ / (2 * Real.pi) := by
        rw [hdiv, Complex.mul_im, Complex.neg_re, Complex.I_re, neg_zero, zero_mul,
          Complex.neg_im, Complex.I_im, Complex.div_ofReal_re, Complex.log_re]; ring
      rw [him]; exact div_pos (neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hq0) hq))
        (by positivity)⟩
    have hqτ : Function.Periodic.qParam 1 (τ : ℂ) = q := by
      simp only [Function.Periodic.qParam, τ, Complex.ofReal_one, div_one]
      rw [mul_div_cancel₀ _ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]), Complex.exp_log hq0]
    rw [← hqτ, UpperHalfPlane.eq_cuspFunction τ one_ne_zero hDper]
    exact normalizedDerivOfComplex_eq_qParam_mul_deriv_cuspFunction hfper hfhol hfbdd τ

private lemma qExpansion_normalizedDerivOfComplex {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1)
    (hfhol : MDiff f) (hfbdd : IsBoundedAtImInfty f) :
    qExpansion 1 (Derivative.normalizedDerivOfComplex f) =
      PowerSeries.X * PowerSeries.derivative (qExpansion 1 f) := by
  let g := cuspFunction 1 f
  have hgevent := cuspFunction_normalizedDerivOfComplex_eq_eventually hfper hfhol hfbdd
  have hderivcont : ContDiffAt ℂ (⊤ : ℕ∞) (deriv g) 0 :=
    (((UpperHalfPlane.differentiableOn_cuspFunction_ball zero_lt_one hfper hfhol hfbdd).deriv
      Metric.isOpen_ball).contDiffOn Metric.isOpen_ball).contDiffAt
      (Metric.ball_mem_nhds 0 zero_lt_one)
  ext n
  have hid : ContDiffAt ℂ (n : ℕ∞) (fun q : ℂ ↦ q) 0 := contDiffAt_id
  rcases n with _ | m
  · simp [UpperHalfPlane.qExpansion_coeff, hgevent.eq_of_nhds, PowerSeries.coeff_zero_X_mul]
  · rw [UpperHalfPlane.qExpansion_coeff, Filter.EventuallyEq.iteratedDeriv_eq (m + 1) hgevent,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, UpperHalfPlane.qExpansion_coeff]
    change (((m + 1).factorial : ℂ)⁻¹) * iteratedDeriv (m + 1) ((fun q : ℂ ↦ q) * deriv g) 0 =
      (((m + 1).factorial : ℂ)⁻¹ * iteratedDeriv (m + 1) g 0) * ((m : ℂ) + 1)
    rw [iteratedDeriv_mul hid (hderivcont.of_le (by exact_mod_cast le_top))]
    have hsum : ∑ i ∈ Finset.range (m + 1 + 1),
        ((m + 1).choose i : ℂ) * iteratedDeriv i (fun q : ℂ ↦ q) 0 *
          iteratedDeriv (m + 1 - i) (deriv g) 0 =
        ((m + 1 : ℕ) : ℂ) * iteratedDeriv (m + 1) g 0 := by
      rw [Finset.sum_eq_single 1]
      · have hid1 : iteratedDeriv 1 (fun q : ℂ ↦ q) (0 : ℂ) = 1 := by simp [iteratedDeriv_succ]
        simp [Nat.choose_one_right, hid1,
          congr_fun (iteratedDeriv_succ' (n := m) (f := g)).symm 0]
      · intro i _ hi
        have hzero : iteratedDeriv i (fun q : ℂ ↦ q) (0 : ℂ) = 0 := match i with
          | 0 => by simp
          | 1 => absurd rfl hi
          | k + 2 => by
            rw [iteratedDeriv_succ', deriv_id'', iteratedDeriv_succ']; simp [deriv_const']
        simp [hzero]
      · exact fun h1 ↦ absurd (Finset.mem_range.mpr (by omega)) h1
    rw [hsum]
    push_cast
    ring

/-- **Ramanujan's first differential identity**: over every commutative ring `R`,
$12 X P_R'(X) = P_R(X)^2 - Q_R(X)$. -/
theorem twelve_mul_X_mul_derivative_eisensteinTwoSeries (R : Type*) [CommRing R] :
    12 * (PowerSeries.X * PowerSeries.derivative (eisensteinTwoSeries R)) =
      eisensteinTwoSeries R ^ 2 - eisensteinFourSeries R := by
  have hint : 12 * (PowerSeries.X * PowerSeries.derivative (eisensteinTwoSeries ℤ)) =
      eisensteinTwoSeries ℤ ^ 2 - eisensteinFourSeries ℤ := by
    refine intCast_eq_of_complex_qExpansion ?_
    simp only [map_mul, map_sub, map_pow, map_ofNat, PowerSeries.map_X,
      ← PowerSeries.derivative_map, map_eisensteinTwoSeries, map_eisensteinFourSeries,
      eisensteinTwoSeries_complex_eq, eisensteinFourSeries_complex_eq,
      ← qExpansion_normalizedDerivOfComplex periodic_E2_comp_ofComplex
        E2_mdifferentiable E2_isBoundedAtImInfty,
      Derivative.normalizedDerivOfComplex_E₂]
    have h := qExpansion_nat_mul_smul_inv_sub 12 (by norm_num)
      (analyticAt_cuspFunction_sq analyticAt_cuspFunction_E2) analyticAt_cuspFunction_E4
    simpa [pow_two, UpperHalfPlane.qExpansion_mul analyticAt_cuspFunction_E2
      analyticAt_cuspFunction_E2] using h
  simpa [map_mul, map_sub, map_pow, map_ofNat, PowerSeries.map_X,
    ← PowerSeries.derivative_map] using congrArg (PowerSeries.map (Int.castRingHom R)) hint

/-- **Ramanujan's second differential identity**: over every commutative ring `R`,
$3 X Q_R'(X) = P_R(X) Q_R(X) - R_R(X)$. -/
theorem three_mul_X_mul_derivative_eisensteinFourSeries (R : Type*) [CommRing R] :
    3 * (PowerSeries.X * PowerSeries.derivative (eisensteinFourSeries R)) =
      eisensteinTwoSeries R * eisensteinFourSeries R - eisensteinSixSeries R := by
  have hint : 3 * (PowerSeries.X * PowerSeries.derivative (eisensteinFourSeries ℤ)) =
      eisensteinTwoSeries ℤ * eisensteinFourSeries ℤ - eisensteinSixSeries ℤ := by
    refine intCast_eq_of_complex_qExpansion ?_
    simp only [map_mul, map_sub, map_ofNat, PowerSeries.map_X, ← PowerSeries.derivative_map,
      map_eisensteinTwoSeries, map_eisensteinFourSeries, map_eisensteinSixSeries,
      eisensteinTwoSeries_complex_eq, eisensteinFourSeries_complex_eq,
      eisensteinSixSeries_complex_eq,
      ← qExpansion_normalizedDerivOfComplex
        (SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL)
        E₄.holo' (ModularFormClass.bdd_at_infty E₄),
      Derivative.normalizedDerivOfComplex_E₄]
    have h := qExpansion_nat_mul_smul_inv_sub 3 (by norm_num)
      (analyticAt_cuspFunction_mul analyticAt_cuspFunction_E2 analyticAt_cuspFunction_E4)
      analyticAt_cuspFunction_E6
    simpa [UpperHalfPlane.qExpansion_mul analyticAt_cuspFunction_E2 analyticAt_cuspFunction_E4]
      using h
  simpa [map_mul, map_sub, map_ofNat, PowerSeries.map_X, ← PowerSeries.derivative_map] using
    congrArg (PowerSeries.map (Int.castRingHom R)) hint

/-- **Ramanujan's third differential identity**: over every commutative ring `R`,
$2 X R_R'(X) = P_R(X) R_R(X) - Q_R(X)^2$. -/
theorem two_mul_X_mul_derivative_eisensteinSixSeries (R : Type*) [CommRing R] :
    2 * (PowerSeries.X * PowerSeries.derivative (eisensteinSixSeries R)) =
      eisensteinTwoSeries R * eisensteinSixSeries R - eisensteinFourSeries R ^ 2 := by
  have hint : 2 * (PowerSeries.X * PowerSeries.derivative (eisensteinSixSeries ℤ)) =
      eisensteinTwoSeries ℤ * eisensteinSixSeries ℤ - eisensteinFourSeries ℤ ^ 2 := by
    refine intCast_eq_of_complex_qExpansion ?_
    simp only [map_mul, map_sub, map_pow, map_ofNat, PowerSeries.map_X,
      ← PowerSeries.derivative_map, map_eisensteinTwoSeries, map_eisensteinFourSeries,
      map_eisensteinSixSeries, eisensteinTwoSeries_complex_eq, eisensteinFourSeries_complex_eq,
      eisensteinSixSeries_complex_eq,
      ← qExpansion_normalizedDerivOfComplex
        (SlashInvariantFormClass.periodic_comp_ofComplex E₆ one_mem_strictPeriods_SL)
        E₆.holo' (ModularFormClass.bdd_at_infty E₆),
      Derivative.normalizedDerivOfComplex_E₆]
    have h := qExpansion_nat_mul_smul_inv_sub 2 (by norm_num)
      (analyticAt_cuspFunction_mul analyticAt_cuspFunction_E2 analyticAt_cuspFunction_E6)
      (analyticAt_cuspFunction_sq analyticAt_cuspFunction_E4)
    simpa [pow_two, UpperHalfPlane.qExpansion_mul analyticAt_cuspFunction_E2
      analyticAt_cuspFunction_E6, UpperHalfPlane.qExpansion_mul analyticAt_cuspFunction_E4
      analyticAt_cuspFunction_E4] using h
  simpa [map_mul, map_sub, map_pow, map_ofNat, PowerSeries.map_X,
    ← PowerSeries.derivative_map] using congrArg (PowerSeries.map (Int.castRingHom R)) hint

end EisensteinQSeries

end ModularForm

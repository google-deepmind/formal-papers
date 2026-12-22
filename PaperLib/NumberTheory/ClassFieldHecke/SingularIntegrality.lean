module

public import PaperLib.NumberTheory.ClassFieldHecke.ModularPolynomial
public import TauCeti.NumberTheory.BinaryQuadraticForm.HilbertClassPolynomial
public import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.RingClassField

import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Sphere
import TauCeti.Analysis.Complex.UpperHalfPlane.Rho
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.NumberField.Frobenius

/-!
# Integrality of Singular Moduli and Hilbert Class Polynomials

This module establishes the first major pillar of the First Main Theorem of Complex Multiplication:
1. A reusable degree-one Chebotarev helper (`exists_degree_one_prime_isArithFrobAt`) producing
   unramified degree-one primes avoiding any finite bad set with prescribed arithmetic Frobenius.
2. Exact endomorphism characterization of `Φ_m(j(τ), j(τ)) = 0` for CM roots `τ = root f` of
   primitive positive-definite binary quadratic forms of discriminant `-n`, together with the
   reverse characterization and discriminant uniqueness for `n ≥ 7`.
3. Algebraic integrality `IsIntegral ℤ (singularModulus n q)` for all `q : PosDefProperClass n`,
   conjugate stability of the singular moduli of discriminant `-n`, and integrality of the
   Hilbert class polynomial `∃ P : ℤ[X], P.map (Int.castRingHom ℂ) = hilbertClassPolynomial n`.

## Main declarations

* `TauCeti.BinaryQuadraticForm.exists_degree_one_prime_isArithFrobAt`,
  `TauCeti.BinaryQuadraticForm.isArithFrobAt_sub_pow_mem`: Chebotarev degree-one Frobenius prime
  selection avoiding finite bad sets.
* `TauCeti.BinaryQuadraticForm.normFormRep`,
  `TauCeti.BinaryQuadraticForm.evalBivar_modularPoly_singularModulus_self_iff`,
  `TauCeti.BinaryQuadraticForm.exists_singularModulus_of_evalBivar_modularPoly_self_eq_zero`,
  `TauCeti.BinaryQuadraticForm.eq_of_normFormRep_iff`: endomorphism characterization of
  `Φ_m(j(q), j(q)) = 0` and discriminant uniqueness.
* `TauCeti.BinaryQuadraticForm.exists_prime_normFormRep`,
  `TauCeti.BinaryQuadraticForm.isIntegral_singularModulus`,
  `TauCeti.BinaryQuadraticForm.exists_singularModulus_eq_of_aeval_minpoly_eq_zero`,
  `TauCeti.BinaryQuadraticForm.exists_intPoly_map_eq_hilbertClassPolynomial`: integrality of
  singular moduli, Galois conjugate stability, and integrality of the Hilbert class polynomial.
-/

public section

open Complex Finset Matrix Polynomial UpperHalfPlane
open scoped NumberField Real

namespace TauCeti.BinaryQuadraticForm

/-! ### 1. Degree-One Chebotarev Helper and Frobenius Congruence -/

/-- For any finite Galois extension `L / K` of number fields, any `σ ∈ Gal(L / K)`, and any finite
set `S` of height-one primes of `𝓞 K`, there exists a height-one prime `𝔭 ∉ S` of residue degree
`1` (so `p := Ideal.absNorm 𝔭.asIdeal` is a rational prime), unramified in `L`, together with a
prime `Q` of `𝓞 L` above `𝔭` at which `σ` is an arithmetic Frobenius and `(p : 𝓞 L) ∈ Q`. -/
theorem exists_degree_one_prime_isArithFrobAt {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (σ : L ≃ₐ[K] L) (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    ∃ (𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
      (Q : 𝔭.asIdeal.primesOver (𝓞 L)),
      𝔭 ∉ S ∧
      (Ideal.absNorm 𝔭.asIdeal).Prime ∧
      IsArithFrobAt (𝓞 K) σ Q.val ∧
      (∀ (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver 𝔭.asIdeal],
        Algebra.IsUnramifiedAt (𝓞 K) P) ∧
      ((Ideal.absNorm 𝔭.asIdeal : ℕ) : 𝓞 L) ∈ Q.val := by
  let C : ConjClasses (L ≃ₐ[K] L) := ConjClasses.mk σ
  have hden := NumberField.Chebotarev.hasDirichletDensity_frobeniusPrimeSet K L C
  have hden1 := TauCeti.hasDirichletDensity_inter_compl_higherDegreePrimes_iff.mpr hden
  have hne : ((Nat.card C.carrier : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ)) ≠ 0 :=
    C.card_carrier_div_card_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hinf :
      (NumberField.Chebotarev.frobeniusPrimeSet K L C ∩ (TauCeti.higherDegreePrimes K)ᶜ).Infinite :=
    hden1.infinite hne
  obtain ⟨𝔭, ⟨h𝔭_frob, h𝔭_deg1⟩, h𝔭_notS⟩ := (hinf.sdiff S.finite_toSet).nonempty
  have hp_prime : (Ideal.absNorm 𝔭.asIdeal).Prime :=
    not_not.mp ((TauCeti.mem_higherDegreePrimes_iff_not_prime_absNorm).not.mp h𝔭_deg1)
  obtain ⟨Q, hQ_frob⟩ := NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk
    h𝔭_frob
  have hur : ∀ (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver 𝔭.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 K) P :=
    fun P _ _ ↦ NumberField.Chebotarev.isUnramifiedAt_of_mem_frobeniusPrimeSet h𝔭_frob P
  have hp_mem_p : ((Ideal.absNorm 𝔭.asIdeal : ℕ) : 𝓞 K) ∈ 𝔭.asIdeal := Ideal.absNorm_mem 𝔭.asIdeal
  have hp_mem_Q : ((Ideal.absNorm 𝔭.asIdeal : ℕ) : 𝓞 L) ∈ Q.val := by
    have hlo : Q.val.LiesOver 𝔭.asIdeal := Q.property.2
    have hmem := (Ideal.mem_of_liesOver Q.val 𝔭.asIdeal ((Ideal.absNorm 𝔭.asIdeal : ℕ) : 𝓞 K)).mp
      hp_mem_p
    simpa [map_natCast] using hmem
  exact ⟨𝔭, Q, fun h ↦ h𝔭_notS (Finset.mem_coe.mpr h), hp_prime, hQ_frob, hur, hp_mem_Q⟩

/-- Unfolded arithmetic Frobenius congruence: if `σ` is an arithmetic Frobenius at a prime `Q` of
`𝓞 L` lying over `𝔭`, then `σ • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ Q` for every `x : 𝓞 L`. -/
theorem isArithFrobAt_sub_pow_mem {K L : Type*} [Field K] [NumberField K]
    [Field L] [Algebra K L]
    {𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} {Q : Ideal (𝓞 L)} [Q.LiesOver 𝔭.asIdeal]
    {σ : L ≃ₐ[K] L} (hσ : IsArithFrobAt (𝓞 K) σ Q) (x : 𝓞 L) :
    σ • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ Q := by
  have hcard : Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) = Ideal.absNorm 𝔭.asIdeal := by
    rw [← Q.over_def 𝔭.asIdeal, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hx := hσ x
  rw [MulSemiringAction.toAlgHom_apply, hcard] at hx
  exact hx

/-- Any height-one prime of `𝓞 K` not dividing `Ideal.absNorm O.conductor` is coprime to the
conductor of the order `O`. -/
theorem mem_integralIdealsPrimeTo_conductorModulus_of_notMem_primesDividing
    {K : Type*} [Field K] [NumberField K] (O : GlobalNumberFields.NumberFieldOrder K)
    {𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
    (hN : (Ideal.absNorm O.conductor : ℤ) ≠ 0)
    (h𝔭 : 𝔭 ∉ TauCeti.primesDividing K (Ideal.absNorm O.conductor : ℤ) hN) :
    𝔭.asIdeal ∈ GlobalNumberFields.integralIdealsPrimeTo O.conductorModulus := by
  rw [O.mem_integralIdealsPrimeTo_conductorModulus_iff]
  refine ⟨𝔭.ne_bot, ?_⟩
  by_contra hsup
  have hle : O.conductor ≤ 𝔭.asIdeal := by
    have hmax := 𝔭.isMaximal
    have heq : 𝔭.asIdeal ⊔ O.conductor = 𝔭.asIdeal :=
      (hmax.eq_of_le hsup le_sup_left).symm
    exact le_sup_right.trans heq.le
  have hmem : ((Ideal.absNorm O.conductor : ℕ) : 𝓞 K) ∈ 𝔭.asIdeal :=
    hle (Ideal.absNorm_mem O.conductor)
  have hdvd : (TauCeti.rationalPrimeBelow 𝔭 : ℤ) ∣ (Ideal.absNorm O.conductor : ℤ) := by
    rw [← 𝔭.intCast_mem_asIdeal_iff]
    simpa [Int.cast_natCast] using hmem
  exact h𝔭 ((TauCeti.mem_primesDividing hN 𝔭).mpr hdvd)

/-- The absolute norm of the conductor of a number field order is nonzero as an integer. -/
theorem absNorm_conductor_intCast_ne_zero {K : Type*} [Field K] [NumberField K]
    (O : GlobalNumberFields.NumberFieldOrder K) :
    (Ideal.absNorm O.conductor : ℤ) ≠ 0 := by
  have hfin : Finite (𝓞 K ⧸ O.conductor) :=
    Ideal.finiteQuotientOfFreeOfNeBot O.conductor O.conductor_ne_bot
  exact_mod_cast (Ideal.absNorm_ne_zero_iff O.conductor).mpr hfin

/-! ### 2. Endomorphism Characterization of `Φ_m(j(τ), j(τ)) = 0` -/

/-- Principal norm-form representation predicate for discriminant `-n` and target integer `m`:
there exist coprime integers `x, y` with `y ≠ 0` such that `x^2 + (n/4) y^2 = m` (when `4 ∣ n`)
or `x^2 + xy + ((n+1)/4) y^2 = m` (when `¬ 4 ∣ n`). -/
def normFormRep (n m : ℕ) : Prop :=
  ∃ x y : ℤ, Int.gcd x y = 1 ∧ y ≠ 0 ∧
    if 4 ∣ n then x ^ 2 + ((n / 4 : ℕ) : ℤ) * y ^ 2 = (m : ℤ)
    else x ^ 2 + x * y + (((n + 1) / 4 : ℕ) : ℤ) * y ^ 2 = (m : ℤ)

/-- Explicit formula for the action of `matToGL M hM` on `ℍ`. -/
theorem coe_matToGL_smul (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : 0 < M.det) (τ : ℍ) :
    ((ModularForm.matToGL M hM • τ : ℍ) : ℂ) =
      ((M 0 0 : ℂ) * (τ : ℂ) + (M 0 1 : ℂ)) / ((M 1 0 : ℂ) * (τ : ℂ) + (M 1 1 : ℂ)) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (ModularForm.det_matToGL_pos M hM)]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom]

private theorem denom_matToGL_ne_zero (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : 0 < M.det) (τ : ℍ) :
    (M 1 0 : ℂ) * (τ : ℂ) + (M 1 1 : ℂ) ≠ 0 := by
  intro h0
  have him := congrArg Complex.im h0
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at him
  have h10 : (M 1 0 : ℝ) = 0 := (mul_eq_zero.mp him).resolve_right τ.im_pos.ne'
  have h10Z : M 1 0 = 0 := Int.cast_eq_zero.mp h10
  simp only [h10Z, Int.cast_zero, zero_mul, zero_add, Int.cast_eq_zero] at h0
  rw [Matrix.det_fin_two, h10Z, h0] at hM
  simp at hM

private theorem matToGL_smul_eq_self_iff (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : 0 < M.det) (τ : ℍ) :
    ModularForm.matToGL M hM • τ = τ ↔
      (M 1 0 : ℂ) * (τ : ℂ) ^ 2 + ((M 1 1 - M 0 0 : ℤ) : ℂ) * (τ : ℂ) - (M 0 1 : ℂ) = 0 := by
  rw [UpperHalfPlane.ext_iff, coe_matToGL_smul, div_eq_iff (denom_matToGL_ne_zero M hM τ)]
  push_cast
  constructor <;> intro h <;> linear_combination -h

private theorem quadratic_eq_zero_of_root {n : ℕ} [NeZero n] (f : posDef n) :
    (f.val.a : ℂ) * (root f : ℂ) ^ 2 + (f.val.b : ℂ) * (root f : ℂ) + (f.val.c : ℂ) = 0 := by
  have h := (eq_root_iff f (root f)).mp rfl
  simpa [mul_comm, mul_left_comm, mul_assoc] using h

private theorem unique_primitive_posDef_of_quadratic {f₁ f₂ : BinaryQuadraticForm ℤ}
    (hp₁ : f₁.IsPrimitive) (hp₂ : f₂.IsPrimitive) (ha₁ : 0 < f₁.a) (ha₂ : 0 < f₂.a) {τ : ℍ}
    (h₁ : (f₁.a : ℂ) * (τ : ℂ) ^ 2 + (f₁.b : ℂ) * (τ : ℂ) + (f₁.c : ℂ) = 0)
    (h₂ : (f₂.a : ℂ) * (τ : ℂ) ^ 2 + (f₂.b : ℂ) * (τ : ℂ) + (f₂.c : ℂ) = 0) :
    f₁ = f₂ := by
  have hlin : ((f₁.a * f₂.b - f₂.a * f₁.b : ℤ) : ℂ) * (τ : ℂ) +
      ((f₁.a * f₂.c - f₂.a * f₁.c : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination (f₁.a : ℂ) * h₂ - (f₂.a : ℂ) * h₁
  have him := congrArg Complex.im hlin
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at him
  have hbR : ((f₁.a * f₂.b - f₂.a * f₁.b : ℤ) : ℝ) = 0 :=
    (mul_eq_zero.mp him).resolve_right τ.im_pos.ne'
  have hbZ : f₁.a * f₂.b = f₂.a * f₁.b := sub_eq_zero.mp (Int.cast_eq_zero.mp hbR)
  have hlin' : ((f₁.a * f₂.c - f₂.a * f₁.c : ℤ) : ℂ) = 0 := by
    simpa [hbZ] using hlin
  have hcZ : f₁.a * f₂.c = f₂.a * f₁.c := sub_eq_zero.mp (Int.cast_eq_zero.mp hlin')
  have hdvd₁ : f₁.a ∣ f₂.a := by
    obtain ⟨u, v, w, huvw⟩ := hp₁.exists_linearCombination_eq_one
    refine ⟨u * f₂.a + v * f₂.b + w * f₂.c, ?_⟩
    linear_combination -f₂.a * huvw - v * hbZ - w * hcZ
  have hdvd₂ : f₂.a ∣ f₁.a := by
    obtain ⟨u, v, w, huvw⟩ := hp₂.exists_linearCombination_eq_one
    refine ⟨u * f₁.a + v * f₁.b + w * f₁.c, ?_⟩
    linear_combination -f₁.a * huvw + v * hbZ + w * hcZ
  have ha_eq : f₁.a = f₂.a := by
    have hnat : f₁.a.natAbs = f₂.a.natAbs :=
      Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr hdvd₁) (Int.natAbs_dvd_natAbs.mpr hdvd₂)
    omega
  have hb_eq : f₁.b = f₂.b := mul_left_cancel₀ ha₁.ne' (by rw [hbZ, ha_eq])
  have hc_eq : f₁.c = f₂.c := mul_left_cancel₀ ha₁.ne' (by rw [hcZ, ha_eq])
  cases f₁; cases f₂
  simp only at ha_eq hb_eq hc_eq
  subst ha_eq; subst hb_eq; subst hc_eq
  rfl

/-- Two primitive positive-definite forms sharing the same upper-half-plane root have the same
discriminant. -/
theorem eq_of_root_eq_root {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (f₁ : ↥(posDef n₁ ⊓ primitiveForms (-n₁))) (f₂ : ↥(posDef n₂ ⊓ primitiveForms (-n₂)))
    (h : root ⟨f₁.val, f₁.property.1⟩ = root ⟨f₂.val, f₂.property.1⟩) : n₁ = n₂ := by
  obtain ⟨hD₁, ha₁, hp₁⟩ := (mem_posDef_inf_primitiveForms n₁).mp f₁.property
  obtain ⟨hD₂, ha₂, hp₂⟩ := (mem_posDef_inf_primitiveForms n₂).mp f₂.property
  have hq₁ := quadratic_eq_zero_of_root ⟨f₁.val, f₁.property.1⟩
  have hq₂ := quadratic_eq_zero_of_root ⟨f₂.val, f₂.property.1⟩
  rw [h] at hq₁
  have hfeq : f₁.val = f₂.val := unique_primitive_posDef_of_quadratic hp₁ hp₂ ha₁ ha₂ hq₁ hq₂
  rw [hfeq] at hD₁
  have hneg : (-(n₁ : ℤ)) = -(n₂ : ℤ) := hD₁.symm.trans hD₂
  omega

private theorem odd_b_of_not_four_dvd {n : ℕ} {a b c : ℤ}
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) (h4 : ¬ 4 ∣ n)
    (hdisc : b ^ 2 - 4 * a * c = -(n : ℤ)) : b % 2 = 1 := by
  have hmod : (-(n : ℤ)) % 4 = 1 := by omega
  have h1 : b ^ 2 % 4 = 1 := by
    have : b ^ 2 = 4 * (a * c) + (-(n : ℤ)) := by linarith
    omega
  have h2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases h2 with h0 | h1'
  · obtain ⟨k, hk⟩ : 2 ∣ b := Int.dvd_of_emod_eq_zero h0
    have : b ^ 2 = 4 * (k * k) := by rw [hk]; ring
    omega
  · exact h1'

/-- **Endomorphism characterization of `Φ_m(j(q), j(q)) = 0`**: for a primitive positive-definite
form class `q` of discriminant `-n` and any `m ≥ 2`, `Φ_m(j(q), j(q)) = 0` holds if and only if
`m` is primitively represented by the principal norm form of `O_{-n}` with `y ≠ 0`. -/
theorem evalBivar_modularPoly_singularModulus_self_iff (n : ℕ) [NeZero n]
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) (q : PosDefProperClass n) {m : ℕ} (hm : 2 ≤ m) :
    ModularForm.evalBivar (ModularForm.modularPoly m) (singularModulus n q) (singularModulus n q) =
      0 ↔ normFormRep n m := by
  induction q using Quotient.inductionOn with | h f =>
  rw [singularModulus_mk]
  obtain ⟨hD, ha, hprim⟩ := (mem_posDef_inf_primitiveForms n).mp f.property
  obtain ⟨u, v, w, huvw⟩ := hprim.exists_linearCombination_eq_one
  set τ : ℍ := root ⟨f.val, f.property.1⟩
  have hquad : (f.val.a : ℂ) * (τ : ℂ) ^ 2 + (f.val.b : ℂ) * (τ : ℂ) + (f.val.c : ℂ) = 0 :=
    quadratic_eq_zero_of_root ⟨f.val, f.property.1⟩
  have hm0 : 0 < m := by omega
  rw [ModularForm.evalBivar_modularPoly_eq_zero_iff hm0 τ τ]
  have hdisc : f.val.b ^ 2 - 4 * f.val.a * f.val.c = -(n : ℤ) := by
    simpa [discrim_def, discrim] using hD
  constructor
  · rintro ⟨M, hdet, hMprim, hfix⟩
    have hfix' := (matToGL_smul_eq_self_iff M (by rw [hdet]; exact_mod_cast hm0) τ).mp hfix
    have hlin : ((f.val.a * (M 1 1 - M 0 0) - f.val.b * M 1 0 : ℤ) : ℂ) * (τ : ℂ) +
        ((-f.val.a * M 0 1 - f.val.c * M 1 0 : ℤ) : ℂ) = 0 := by
      push_cast at hfix' ⊢
      linear_combination (f.val.a : ℂ) * hfix' - (M 1 0 : ℂ) * hquad
    have him := congrArg Complex.im hlin
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
      add_zero, Complex.zero_im] at him
    have h1R : ((f.val.a * (M 1 1 - M 0 0) - f.val.b * M 1 0 : ℤ) : ℝ) = 0 :=
      (mul_eq_zero.mp him).resolve_right τ.im_pos.ne'
    have h1Z : f.val.a * (M 1 1 - M 0 0) = f.val.b * M 1 0 :=
      sub_eq_zero.mp (Int.cast_eq_zero.mp h1R)
    have h2C : ((-f.val.a * M 0 1 - f.val.c * M 1 0 : ℤ) : ℂ) = 0 := by
      simpa [h1Z] using hlin
    have h2Z : -(f.val.a * M 0 1) = f.val.c * M 1 0 := by
      have h2 := Int.cast_eq_zero.mp h2C
      linarith
    have ha_dvd : f.val.a ∣ M 1 0 := by
      refine ⟨u * M 1 0 + v * (M 1 1 - M 0 0) - w * M 0 1, ?_⟩
      linear_combination -M 1 0 * huvw - v * h1Z - w * h2Z
    obtain ⟨y, hy⟩ := ha_dvd
    have hsub : M 1 1 - M 0 0 = f.val.b * y :=
      mul_left_cancel₀ ha.ne' (by rw [h1Z, hy]; ring)
    have h01 : M 0 1 = -f.val.c * y :=
      mul_left_cancel₀ ha.ne' (by linear_combination -h2Z - f.val.c * hy)
    have hdet' : M 0 0 * M 1 1 - M 0 1 * M 1 0 = (m : ℤ) := by
      simpa [Matrix.det_fin_two] using hdet
    by_cases h4 : 4 ∣ n
    · have hb_even : 2 ∣ f.val.b := by
        have h4b : (4 : ℤ) ∣ f.val.b ^ 2 := by
          obtain ⟨k, hk⟩ := h4
          refine ⟨f.val.a * f.val.c - k, ?_⟩
          have hkZ : (n : ℤ) = 4 * (k : ℤ) := by exact_mod_cast hk
          linarith
        have h2b : (2 : ℤ) ∣ f.val.b ^ 2 := dvd_trans (by decide : (2 : ℤ) ∣ 4) h4b
        exact Int.prime_two.dvd_or_dvd (by simpa [sq] using h2b) |>.elim id id
      obtain ⟨b₀, hb₀⟩ := hb_even
      have hsub' : M 1 1 - M 0 0 = 2 * (b₀ * y) := by rw [hsub, hb₀]; ring
      have hsum_even : 2 ∣ (M 0 0 + M 1 1) := ⟨M 0 0 + b₀ * y, by linarith⟩
      obtain ⟨x, hx⟩ := hsum_even
      have h00 : M 0 0 = x - b₀ * y := by linarith
      have h11 : M 1 1 = x + b₀ * y := by linarith
      have hgcd : Int.gcd x y = 1 := by
        have hiff := (ModularForm.isPrimitiveMatrix_iff_forall_dvd M).mp hMprim
        have h1 : ∀ d : ℕ, (d : ℤ) ∣ x → (d : ℤ) ∣ y → d = 1 := fun d hdx hdy ↦
          hiff d (by rw [h00]; exact dvd_sub hdx (dvd_mul_of_dvd_right hdy _))
            (by rw [h01]; exact dvd_mul_of_dvd_right hdy _)
            (by rw [hy]; exact dvd_mul_of_dvd_right hdy _)
            (by rw [h11]; exact dvd_add hdx (dvd_mul_of_dvd_right hdy _))
        exact h1 (Int.gcd x y) (Int.gcd_dvd_left x y) (Int.gcd_dvd_right x y)
      have hrep : x ^ 2 + ((n / 4 : ℕ) : ℤ) * y ^ 2 = (m : ℤ) := by
        have hn4 : 4 * ((n / 4 : ℕ) : ℤ) = (n : ℤ) := by
          exact_mod_cast Nat.mul_div_cancel' h4
        have hdet2 : x ^ 2 - b₀ ^ 2 * y ^ 2 + f.val.a * f.val.c * y ^ 2 = (m : ℤ) := by
          rw [← hdet', h00, h11, h01, hy]; ring
        have h4eq : 4 * (x ^ 2 + ((n / 4 : ℕ) : ℤ) * y ^ 2) = 4 * (m : ℤ) := by
          linear_combination 4 * hdet2 + y ^ 2 * (hn4 + hdisc) - (f.val.b + 2 * b₀) * y ^ 2 * hb₀
        linarith
      have hy0 : y ≠ 0 := by
        intro hyz
        rw [hyz] at hgcd hrep
        simp only [Int.gcd_zero_right, zero_pow two_ne_zero, mul_zero, add_zero] at hgcd hrep
        have hx1 : x ^ 2 = 1 := by
          have : x.natAbs = 1 := hgcd
          rcases Int.natAbs_eq x with hx1 | hx1 <;> rw [hx1, this] <;> norm_num
        omega
      exact ⟨x, y, hgcd, hy0, by simp only [h4, ↓reduceIte]; exact hrep⟩
    · have hb_odd : f.val.b % 2 = 1 := odd_b_of_not_four_dvd hn h4 hdisc
      set b₀ : ℤ := (f.val.b - 1) / 2
      have hb₀ : f.val.b = 2 * b₀ + 1 := by omega
      set x : ℤ := M 0 0 + b₀ * y
      have h00 : M 0 0 = x - b₀ * y := by omega
      have hsub' : M 1 1 - M 0 0 = (2 * b₀ + 1) * y := by rw [hsub, hb₀]
      have h11 : M 1 1 = x + (b₀ + 1) * y := by linear_combination hsub'
      have hgcd : Int.gcd x y = 1 := by
        have hiff := (ModularForm.isPrimitiveMatrix_iff_forall_dvd M).mp hMprim
        have h1 : ∀ d : ℕ, (d : ℤ) ∣ x → (d : ℤ) ∣ y → d = 1 := fun d hdx hdy ↦
          hiff d (by rw [h00]; exact dvd_sub hdx (dvd_mul_of_dvd_right hdy _))
            (by rw [h01]; exact dvd_mul_of_dvd_right hdy _)
            (by rw [hy]; exact dvd_mul_of_dvd_right hdy _)
            (by rw [h11]; exact dvd_add hdx (dvd_mul_of_dvd_right hdy _))
        exact h1 (Int.gcd x y) (Int.gcd_dvd_left x y) (Int.gcd_dvd_right x y)
      have hrep : x ^ 2 + x * y + (((n + 1) / 4 : ℕ) : ℤ) * y ^ 2 = (m : ℤ) := by
        have hn4 : 4 * (((n + 1) / 4 : ℕ) : ℤ) = (n : ℤ) + 1 := by
          have hdiv : 4 ∣ (n + 1) := by omega
          exact_mod_cast Nat.mul_div_cancel' hdiv
        have hdet2 : x ^ 2 + x * y - (b₀ ^ 2 + b₀) * y ^ 2 + f.val.a * f.val.c * y ^ 2 =
            (m : ℤ) := by
          rw [← hdet', h00, h11, h01, hy]; ring
        have h4eq : 4 * (x ^ 2 + x * y + (((n + 1) / 4 : ℕ) : ℤ) * y ^ 2) = 4 * (m : ℤ) := by
          linear_combination 4 * hdet2 + y ^ 2 * (hn4 + hdisc) -
            (f.val.b + 2 * b₀ + 1) * y ^ 2 * hb₀
        linarith
      have hy0 : y ≠ 0 := by
        intro hyz
        rw [hyz] at hgcd hrep
        simp only [Int.gcd_zero_right, zero_pow two_ne_zero, mul_zero, add_zero] at hgcd hrep
        have hx1 : x ^ 2 = 1 := by
          have : x.natAbs = 1 := hgcd
          rcases Int.natAbs_eq x with hx1 | hx1 <;> rw [hx1, this] <;> norm_num
        omega
      exact ⟨x, y, hgcd, hy0, by simp only [h4, ↓reduceIte]; exact hrep⟩
  · rintro ⟨x, y, hgcd, _, hrep⟩
    by_cases h4 : 4 ∣ n
    · simp only [h4, ↓reduceIte] at hrep
      have hb_even : 2 ∣ f.val.b := by
        obtain ⟨k, hk⟩ := h4
        have hkZ : (n : ℤ) = 4 * (k : ℤ) := by exact_mod_cast hk
        have h2b : (2 : ℤ) ∣ f.val.b ^ 2 := ⟨2 * f.val.a * f.val.c - 2 * k, by linarith⟩
        exact Int.prime_two.dvd_or_dvd (by simpa [sq] using h2b) |>.elim id id
      obtain ⟨b₀, hb₀⟩ := hb_even
      let M : Matrix (Fin 2) (Fin 2) ℤ := !![x - b₀ * y, -f.val.c * y; f.val.a * y, x + b₀ * y]
      have hdet : M.det = (m : ℤ) := by
        have hn4 : 4 * ((n / 4 : ℕ) : ℤ) = (n : ℤ) := by
          exact_mod_cast Nat.mul_div_cancel' h4
        simp only [M, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_fin_one, Matrix.cons_val_one]
        have h4eq : 4 * ((x - b₀ * y) * (x + b₀ * y) - -f.val.c * y * (f.val.a * y)) =
            4 * (m : ℤ) := by
          linear_combination 4 * hrep - y ^ 2 * (hn4 + hdisc) + (f.val.b + 2 * b₀) * y ^ 2 * hb₀
        linarith
      have hMprim : ModularForm.IsPrimitiveMatrix M := by
        rw [ModularForm.isPrimitiveMatrix_iff_forall_dvd]
        intro d h00 h01 h10 h11
        simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_fin_one, Matrix.cons_val_one] at h00 h01 h10 h11
        have hby : (d : ℤ) ∣ f.val.b * y := by
          have : f.val.b * y = (x + b₀ * y) - (x - b₀ * y) := by linear_combination y * hb₀
          rw [this]
          exact dvd_sub h11 h00
        have hcy : (d : ℤ) ∣ f.val.c * y := by
          have : f.val.c * y = -(-f.val.c * y) := by ring
          rw [this]
          exact dvd_neg.mpr h01
        have hdy : (d : ℤ) ∣ y := by
          have : y = u * (f.val.a * y) + v * (f.val.b * y) + w * (f.val.c * y) := by
            linear_combination -y * huvw
          rw [this]
          exact dvd_add (dvd_add (dvd_mul_of_dvd_right h10 _) (dvd_mul_of_dvd_right hby _))
            (dvd_mul_of_dvd_right hcy _)
        have hdx : (d : ℤ) ∣ x := by
          have : x = (x + b₀ * y) - b₀ * y := by ring
          rw [this]
          exact dvd_sub h11 (dvd_mul_of_dvd_right hdy _)
        exact Nat.dvd_one.mp (hgcd ▸ Int.dvd_gcd hdx hdy)
      refine ⟨M, hdet, hMprim, (matToGL_smul_eq_self_iff M _ τ).mpr ?_⟩
      simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, Matrix.cons_val_one]
      push_cast
      have hb₀C : (f.val.b : ℂ) = 2 * (b₀ : ℂ) := by exact_mod_cast hb₀
      linear_combination (y : ℂ) * hquad - (y : ℂ) * (τ : ℂ) * hb₀C
    · simp only [h4, ↓reduceIte] at hrep
      have hb_odd : f.val.b % 2 = 1 := odd_b_of_not_four_dvd hn h4 hdisc
      set b₀ : ℤ := (f.val.b - 1) / 2
      have hb₀ : f.val.b = 2 * b₀ + 1 := by omega
      let M : Matrix (Fin 2) (Fin 2) ℤ :=
        !![x - b₀ * y, -f.val.c * y; f.val.a * y, x + (b₀ + 1) * y]
      have hdet : M.det = (m : ℤ) := by
        have hn4 : 4 * (((n + 1) / 4 : ℕ) : ℤ) = (n : ℤ) + 1 := by
          have hdiv : 4 ∣ (n + 1) := by omega
          exact_mod_cast Nat.mul_div_cancel' hdiv
        simp only [M, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_fin_one, Matrix.cons_val_one]
        have h4eq :
            4 * ((x - b₀ * y) * (x + (b₀ + 1) * y) - -f.val.c * y * (f.val.a * y)) =
                4 * (m : ℤ) := by
          linear_combination 4 * hrep - y ^ 2 * (hn4 + hdisc) +
            (f.val.b + 2 * b₀ + 1) * y ^ 2 * hb₀
        linarith
      have hMprim : ModularForm.IsPrimitiveMatrix M := by
        rw [ModularForm.isPrimitiveMatrix_iff_forall_dvd]
        intro d h00 h01 h10 h11
        simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_fin_one, Matrix.cons_val_one] at h00 h01 h10 h11
        have hby : (d : ℤ) ∣ f.val.b * y := by
          have : f.val.b * y = (x + (b₀ + 1) * y) - (x - b₀ * y) := by linear_combination y * hb₀
          rw [this]
          exact dvd_sub h11 h00
        have hcy : (d : ℤ) ∣ f.val.c * y := by
          have : f.val.c * y = -(-f.val.c * y) := by ring
          rw [this]
          exact dvd_neg.mpr h01
        have hdy : (d : ℤ) ∣ y := by
          have : y = u * (f.val.a * y) + v * (f.val.b * y) + w * (f.val.c * y) := by
            linear_combination -y * huvw
          rw [this]
          exact dvd_add (dvd_add (dvd_mul_of_dvd_right h10 _) (dvd_mul_of_dvd_right hby _))
            (dvd_mul_of_dvd_right hcy _)
        have hdx : (d : ℤ) ∣ x := by
          have : x = (x - b₀ * y) + b₀ * y := by ring
          rw [this]
          exact dvd_add h00 (dvd_mul_of_dvd_right hdy _)
        exact Nat.dvd_one.mp (hgcd ▸ Int.dvd_gcd hdx hdy)
      refine ⟨M, hdet, hMprim, (matToGL_smul_eq_self_iff M _ τ).mpr ?_⟩
      simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, Matrix.cons_val_one]
      push_cast
      have hb₀C : (f.val.b : ℂ) = 2 * (b₀ : ℂ) + 1 := by exact_mod_cast hb₀
      linear_combination (y : ℂ) * hquad - (y : ℂ) * (τ : ℂ) * hb₀C

/-- Reverse characterization: if `Φ_m(j(τ), j(τ)) = 0` for some `m ≥ 2`, then `j(τ)` is a singular
modulus for some discriminant `-n₁` with `n₁ > 0` and `-n₁ ≡ 0, 1 (mod 4)`. -/
theorem exists_singularModulus_of_evalBivar_modularPoly_self_eq_zero {m : ℕ} (hm : 2 ≤ m)
    {τ : ℍ} (h : ModularForm.evalBivar (ModularForm.modularPoly m) (ModularForm.j τ)
      (ModularForm.j τ) = 0) :
    ∃ (n₁ : ℕ) (_ : NeZero n₁) (_ : (-n₁ : ℤ) % 4 = 0 ∨ (-n₁ : ℤ) % 4 = 1)
      (q₁ : PosDefProperClass n₁), ModularForm.j τ = singularModulus n₁ q₁ := by
  have hm0 : 0 < m := by omega
  obtain ⟨M, hdet, hMprim, hfix⟩ := (ModularForm.evalBivar_modularPoly_eq_zero_iff hm0 τ τ).mp h
  have hfix' := (matToGL_smul_eq_self_iff M (by rw [hdet]; exact_mod_cast hm0) τ).mp hfix
  have h10_ne : M 1 0 ≠ 0 := by
    intro h10
    have hlin : ((M 1 1 - M 0 0 : ℤ) : ℂ) * (τ : ℂ) - (M 0 1 : ℂ) = 0 := by
      simpa [h10] using hfix'
    have him := congrArg Complex.im hlin
    simp only [Complex.sub_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
      add_zero, sub_zero, Complex.zero_im] at him
    have hdiagR : ((M 1 1 - M 0 0 : ℤ) : ℝ) = 0 :=
      (mul_eq_zero.mp him).resolve_right τ.im_pos.ne'
    have hdiag : M 1 1 = M 0 0 := sub_eq_zero.mp (Int.cast_eq_zero.mp hdiagR)
    have h01 : M 0 1 = 0 := by
      have h' : -(M 0 1 : ℂ) = 0 := by simpa [hdiag] using hlin
      exact Int.cast_eq_zero.mp (neg_eq_zero.mp h')
    have hunit : (M 0 0).natAbs = 1 := by
      have hiff := (ModularForm.isPrimitiveMatrix_iff_forall_dvd M).mp hMprim
      exact hiff (M 0 0).natAbs (Int.natAbs_dvd.mpr dvd_rfl)
        (by rw [h01]; exact dvd_zero _) (by rw [h10]; exact dvd_zero _)
        (by rw [hdiag]; exact Int.natAbs_dvd.mpr dvd_rfl)
    have hdet' : M 0 0 * M 0 0 = (m : ℤ) := by
      simpa [Matrix.det_fin_two, h10, h01, hdiag] using hdet
    have hsq1 : M 0 0 * M 0 0 = 1 := by
      rcases Int.natAbs_eq (M 0 0) with h0 | h0 <;> rw [h0, hunit] <;> norm_num
    omega
  -- Flip sign so the leading coefficient is positive, then divide out the content.
  set sgn : ℤ := if 0 < M 1 0 then 1 else -1
  set A : ℤ := sgn * M 1 0
  set B : ℤ := sgn * (M 1 1 - M 0 0)
  set C : ℤ := sgn * (-M 0 1)
  have hA_pos : 0 < A := by
    dsimp only [A, sgn]
    split_ifs with hpos <;> omega
  set g : ℕ := Int.gcd (Int.gcd A B) C
  have hg_pos : 0 < g := by
    refine Nat.pos_of_ne_zero fun hg0 ↦ ?_
    have hA0 : A = 0 := by
      have h1 : Int.gcd A B = 0 := by
        have := Int.gcd_eq_zero_iff.mp hg0
        exact_mod_cast this.1
      exact (Int.gcd_eq_zero_iff.mp h1).1
    omega
  have hgA : (g : ℤ) ∣ A := dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_left A B)
  have hgB : (g : ℤ) ∣ B := dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right A B)
  have hgC : (g : ℤ) ∣ C := Int.gcd_dvd_right _ _
  let f : BinaryQuadraticForm ℤ := ⟨A / g, B / g, C / g⟩
  have hga : (g : ℤ) * f.a = A := Int.mul_ediv_cancel' hgA
  have hgb : (g : ℤ) * f.b = B := Int.mul_ediv_cancel' hgB
  have hgc : (g : ℤ) * f.c = C := Int.mul_ediv_cancel' hgC
  have hfa_pos : 0 < f.a := by
    have hgZ : (0 : ℤ) < g := by exact_mod_cast hg_pos
    nlinarith
  have hprim : f.IsPrimitive := by
    rw [isPrimitive_iff, content_def]
    set d : ℕ := f.a.gcd (f.b.gcd f.c : ℤ)
    have hd_pos : 0 < d := by
      refine Nat.pos_of_ne_zero fun hd0 ↦ ?_
      have : f.a = 0 := (Int.gcd_eq_zero_iff.mp hd0).1
      omega
    have hdg : g * d ∣ g := by
      have hdA : ((g * d : ℕ) : ℤ) ∣ A := by
        rw [Nat.cast_mul, ← hga]
        exact mul_dvd_mul_left _ (Int.gcd_dvd_left f.a _)
      have hdB : ((g * d : ℕ) : ℤ) ∣ B := by
        rw [Nat.cast_mul, ← hgb]
        exact mul_dvd_mul_left _ (dvd_trans (Int.gcd_dvd_right f.a _) (Int.gcd_dvd_left f.b f.c))
      have hdC : ((g * d : ℕ) : ℤ) ∣ C := by
        rw [Nat.cast_mul, ← hgc]
        exact mul_dvd_mul_left _ (dvd_trans (Int.gcd_dvd_right f.a _) (Int.gcd_dvd_right f.b f.c))
      have hdAB : g * d ∣ Int.gcd A B := by
        simpa [Int.natAbs_natCast] using Int.dvd_gcd hdA hdB
      simpa [Int.natAbs_natCast] using Int.dvd_gcd (Int.natCast_dvd_natCast.mpr hdAB) hdC
    have hgd_le : g * d ≤ g := Nat.le_of_dvd hg_pos hdg
    have hd_le : d ≤ 1 := by nlinarith
    change d = 1
    omega
  have hquad_f : (f.a : ℂ) * (τ : ℂ) ^ 2 + (f.b : ℂ) * (τ : ℂ) + (f.c : ℂ) = 0 := by
    have hmul : (g : ℂ) * ((f.a : ℂ) * (τ : ℂ) ^ 2 + (f.b : ℂ) * (τ : ℂ) + (f.c : ℂ)) = 0 := by
      have hA_C : (g : ℂ) * (f.a : ℂ) = (sgn : ℂ) * (M 1 0 : ℂ) := by exact_mod_cast hga
      have hB_C : (g : ℂ) * (f.b : ℂ) = (sgn : ℂ) * ((M 1 1 - M 0 0 : ℤ) : ℂ) := by
        exact_mod_cast hgb
      have hC_C : (g : ℂ) * (f.c : ℂ) = (sgn : ℂ) * (-(M 0 1 : ℂ)) := by exact_mod_cast hgc
      linear_combination (τ : ℂ) ^ 2 * hA_C + (τ : ℂ) * hB_C + hC_C + (sgn : ℂ) * hfix'
    exact (mul_eq_zero.mp hmul).resolve_left (by exact_mod_cast hg_pos.ne')
  -- The non-real root `τ` forces `f.discrim < 0`.
  have hdisc_neg : f.discrim < 0 := by
    have hsq : (2 * (f.a : ℂ) * (τ : ℂ) + (f.b : ℂ)) ^ 2 = (f.discrim : ℂ) := by
      have hd : (f.discrim : ℂ) = (f.b : ℂ) ^ 2 - 4 * (f.a : ℂ) * (f.c : ℂ) := by
        simp [discrim_def, discrim]
      rw [hd]
      linear_combination 4 * (f.a : ℂ) * hquad_f
    have hre := congrArg Complex.re hsq
    have him := congrArg Complex.im hsq
    simp only [sq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, mul_zero, add_zero, sub_zero] at hre him
    have h2aim : 2 * (f.a : ℝ) * (τ : ℂ).im ≠ 0 := by
      have hfaR : (0 : ℝ) < f.a := by exact_mod_cast hfa_pos
      have him_pos : 0 < (τ : ℂ).im := τ.im_pos
      positivity
    have hre0 : 2 * (f.a : ℝ) * (τ : ℂ).re + (f.b : ℝ) = 0 := by
      have : 2 * ((2 * (f.a : ℝ) * (τ : ℂ).re + (f.b : ℝ)) * (2 * (f.a : ℝ) * (τ : ℂ).im)) = 0 :=
        by linarith
      exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left two_ne_zero)).resolve_right h2aim
    have hdiscR : (f.discrim : ℝ) = -((2 * (f.a : ℝ) * (τ : ℂ).im) ^ 2) := by
      nlinarith
    have hnegR : (f.discrim : ℝ) < 0 := by
      rw [hdiscR]
      exact neg_lt_zero.mpr (sq_pos_of_ne_zero h2aim)
    exact_mod_cast hnegR
  set n₁ : ℕ := (-f.discrim).toNat
  have hn₁_eq : f.discrim = -(n₁ : ℤ) := by omega
  have hn₁_pos : 0 < n₁ := by omega
  have hNe : NeZero n₁ := ⟨hn₁_pos.ne'⟩
  have hn₁_mod : (-n₁ : ℤ) % 4 = 0 ∨ (-n₁ : ℤ) % 4 = 1 :=
    hn₁_eq ▸ f.discrim_emod_four_eq_zero_or_one
  let f₁ : ↥(posDef n₁ ⊓ primitiveForms (-n₁)) :=
    ⟨f, (mem_posDef_inf_primitiveForms n₁).mpr ⟨hn₁_eq, hfa_pos, hprim⟩⟩
  have hroot : τ = root ⟨f₁.val, f₁.property.1⟩ :=
      (eq_root_iff ⟨f₁.val, f₁.property.1⟩ τ).mpr hquad_f
  refine ⟨n₁, hNe, hn₁_mod, Quotient.mk _ f₁, ?_⟩
  rw [singularModulus_mk, ← hroot]

/-! ### 3. Discriminant Uniqueness from `normFormRep` (`n ≥ 7`) -/

private theorem int_one_le_sq_of_ne_zero {y : ℤ} (hy : y ≠ 0) : (1 : ℤ) ≤ y ^ 2 := by
  by_cases h : 0 < y
  · nlinarith
  · have : y ≤ -1 := by omega
    nlinarith

private theorem int_four_le_sq_of_ne_zero_of_sq_ne_one {y : ℤ} (hy : y ≠ 0) (hy1 : y ^ 2 ≠ 1) :
    (4 : ℤ) ≤ y ^ 2 := by
  have hne1 : y ≠ 1 := fun h ↦ hy1 (by rw [h]; norm_num)
  have hne_neg1 : y ≠ -1 := fun h ↦ hy1 (by rw [h]; norm_num)
  by_cases h : 2 ≤ y
  · nlinarith
  · have : y ≤ -2 := by omega
    nlinarith

private theorem normFormRep_min_le {n m : ℕ} (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1)
    (hrep : normFormRep n m) : (if 4 ∣ n then n / 4 else (n + 1) / 4) ≤ m := by
  rcases hrep with ⟨x, y, _, hy0, hxy⟩
  have hy2 : (1 : ℤ) ≤ y ^ 2 := int_one_le_sq_of_ne_zero hy0
  by_cases h4 : 4 ∣ n
  · simp only [h4, ↓reduceIte] at hxy ⊢
    have hle : ((n / 4 : ℕ) : ℤ) ≤ (m : ℤ) := by nlinarith [sq_nonneg x]
    exact_mod_cast hle
  · simp only [h4, ↓reduceIte] at hxy ⊢
    have hn4 : 4 * (((n + 1) / 4 : ℕ) : ℤ) = (n : ℤ) + 1 := by
      have hdiv : 4 ∣ (n + 1) := by omega
      exact_mod_cast Nat.mul_div_cancel' hdiv
    have h4m : 4 * (m : ℤ) = (2 * x + y) ^ 2 + (n : ℤ) * y ^ 2 := by
      linear_combination -4 * hxy + y ^ 2 * hn4
    have hge : (n : ℤ) + 1 ≤ 4 * (m : ℤ) := by
      by_cases hy1 : y ^ 2 = 1
      · have hodd : (1 : ℤ) ≤ (2 * x + y) ^ 2 := by
          have hy_pm : y = 1 ∨ y = -1 := by
            have : (y - 1) * (y + 1) = 0 := by linarith
            rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
          have h2xy : (2 * x + y) ≠ 0 := by rcases hy_pm with rfl | rfl <;> omega
          exact int_one_le_sq_of_ne_zero h2xy
        nlinarith
      · have hy4 : (4 : ℤ) ≤ y ^ 2 := int_four_le_sq_of_ne_zero_of_sq_ne_one hy0 hy1
        have hn3 : 3 ≤ n := by omega
        nlinarith [sq_nonneg (2 * x + y)]
    omega

private theorem normFormRep_min_mem {n : ℕ} :
    normFormRep n (if 4 ∣ n then n / 4 else (n + 1) / 4) := by
  refine ⟨0, 1, by decide, one_ne_zero, ?_⟩
  by_cases h4 : 4 ∣ n <;> simp [h4]

private theorem normFormRep_succ_min_iff {n : ℕ} (hn7 : 7 ≤ n)
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) :
    normFormRep n ((if 4 ∣ n then n / 4 else (n + 1) / 4) + 1) ↔ 4 ∣ n := by
  by_cases h4 : 4 ∣ n
  · simp only [h4, ↓reduceIte, iff_true]
    refine ⟨1, 1, by decide, one_ne_zero, ?_⟩
    simp [h4]
    ring
  · simp only [h4, ↓reduceIte, iff_false]
    rintro ⟨x, y, _, hy0, hxy⟩
    simp only [h4, ↓reduceIte] at hxy
    rw [Nat.cast_add, Nat.cast_one] at hxy
    have hn4 : 4 * (((n + 1) / 4 : ℕ) : ℤ) = (n : ℤ) + 1 := by
      have hdiv : 4 ∣ (n + 1) := by omega
      exact_mod_cast Nat.mul_div_cancel' hdiv
    have h4eq : (2 * x + y) ^ 2 + (n : ℤ) * y ^ 2 = (n : ℤ) + 5 := by
      linear_combination 4 * hxy - y ^ 2 * hn4 + hn4
    have hy1 : y ^ 2 = 1 := by
      by_contra hne
      have hy4 : (4 : ℤ) ≤ y ^ 2 := int_four_le_sq_of_ne_zero_of_sq_ne_one hy0 hne
      nlinarith [sq_nonneg (2 * x + y)]
    have hsq5 : (2 * x + y) ^ 2 = 5 := by nlinarith
    have hb1 : -3 < 2 * x + y := by nlinarith
    have hb2 : 2 * x + y < 3 := by nlinarith
    interval_cases (2 * x + y) <;> norm_num at hsq5

/-- For discriminants `-n, -n₁` with `n, n₁ ≥ 7`, equality of the sets of primitively represented
integers `m ≥ 2` uniquely forces `n = n₁`. -/
theorem eq_of_normFormRep_iff {n n₁ : ℕ} (hn7 : 7 ≤ n) (hn₁7 : 7 ≤ n₁)
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) (hn₁ : (-n₁ : ℤ) % 4 = 0 ∨ (-n₁ : ℤ) % 4 = 1)
    (hiff : ∀ m : ℕ, 2 ≤ m → (normFormRep n m ↔ normFormRep n₁ m)) : n = n₁ := by
  set k := if 4 ∣ n then n / 4 else (n + 1) / 4
  set k₁ := if 4 ∣ n₁ then n₁ / 4 else (n₁ + 1) / 4
  have hk2 : 2 ≤ k := by dsimp [k]; split_ifs <;> omega
  have hk₁2 : 2 ≤ k₁ := by dsimp [k₁]; split_ifs <;> omega
  have hk_eq : k = k₁ := le_antisymm
    (normFormRep_min_le hn ((hiff k₁ hk₁2).mpr normFormRep_min_mem))
    (normFormRep_min_le hn₁ ((hiff k hk2).mp normFormRep_min_mem))
  have h4_iff : 4 ∣ n ↔ 4 ∣ n₁ := by
    rw [← normFormRep_succ_min_iff hn7 hn, ← normFormRep_succ_min_iff hn₁7 hn₁]
    change normFormRep n (k + 1) ↔ normFormRep n₁ (k₁ + 1)
    rw [← hk_eq]
    exact hiff (k + 1) (by omega)
  by_cases h4 : 4 ∣ n
  · have h4' : 4 ∣ n₁ := h4_iff.mp h4
    simp only [k, k₁, h4, h4', ↓reduceIte] at hk_eq
    omega
  · have h4' : ¬ 4 ∣ n₁ := fun h ↦ h4 (h4_iff.mpr h)
    simp only [k, k₁, h4, h4', ↓reduceIte] at hk_eq
    omega

/-! ### 4. Algebraic Integrality of Singular Moduli and Conjugate Stability -/

private theorem normFormRep_of_prime_quad_norm {n p : ℕ} (hp : p.Prime)
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) {a k : ℤ}
    (hnorm : ((a : ℚ) - (n : ℚ) * (k : ℚ) / 2) ^ 2 + (n : ℚ) * ((k : ℚ) / 2) ^ 2 = (p : ℚ)) :
    normFormRep n p := by
  have hd_one : ∀ d : ℕ, d ^ 2 ∣ p → d = 1 := fun d hd2 ↦ by
    rcases (Nat.dvd_prime hp).mp hd2 with h1 | hp2
    · simpa [sq] using h1
    · have h1 : d ∣ p := dvd_trans (dvd_pow_self d two_ne_zero) hd2
      rcases (Nat.dvd_prime hp).mp h1 with hd1 | hdp
      · rw [hd1] at hp2; norm_num at hp2; exact absurd hp2.symm hp.ne_one
      · rw [hdp] at hp2
        have : p * p = p * 1 := by simpa [sq] using hp2
        exact absurd (mul_left_cancel₀ hp.ne_zero this) hp.ne_one
  have hsq_ne_prime : ∀ x : ℤ, x ^ 2 ≠ (p : ℤ) := fun x hx ↦ by
    have hsq : x.natAbs ^ 2 = p := by
      have h1 : ((x.natAbs ^ 2 : ℕ) : ℤ) = (p : ℤ) := by
        rw [Nat.cast_pow, Int.natAbs_sq, hx]
      exact_mod_cast h1
    have h1 : x.natAbs = 1 := hd_one x.natAbs (hsq ▸ dvd_rfl)
    rw [h1] at hsq
    norm_num at hsq
    exact hp.ne_one hsq.symm
  by_cases h4 : 4 ∣ n
  · set t : ℕ := n / 4
    have hn4 : (n : ℤ) = 4 * (t : ℤ) := by exact_mod_cast (Nat.mul_div_cancel' h4).symm
    set x : ℤ := a - 2 * (t : ℤ) * k
    have hrepQ : ((x ^ 2 + (t : ℤ) * k ^ 2 : ℤ) : ℚ) = (p : ℚ) := by
      have hn4Q : (n : ℚ) = 4 * (t : ℚ) := by exact_mod_cast hn4
      have hxQ : (x : ℚ) = (a : ℚ) - 2 * (t : ℚ) * (k : ℚ) := by push_cast [x]; ring
      push_cast
      rw [← hnorm, hn4Q, hxQ]
      ring
    have hrep : x ^ 2 + (t : ℤ) * k ^ 2 = (p : ℤ) := by exact_mod_cast hrepQ
    have hgcd : Int.gcd x k = 1 := by
      set d := Int.gcd x k
      have hd2 : ((d ^ 2 : ℕ) : ℤ) ∣ (p : ℤ) := by
        rw [← hrep]
        have hdx : (d : ℤ) ∣ x := Int.gcd_dvd_left x k
        have hdk : (d : ℤ) ∣ k := Int.gcd_dvd_right x k
        exact dvd_add (by rw [Nat.cast_pow]; exact pow_dvd_pow_of_dvd hdx 2)
          (dvd_mul_of_dvd_right (by rw [Nat.cast_pow]; exact pow_dvd_pow_of_dvd hdk 2) _)
      exact hd_one d (Int.natCast_dvd_natCast.mp hd2)
    have hk0 : k ≠ 0 := by
      intro hkz
      rw [hkz] at hrep
      simp only [zero_pow two_ne_zero, mul_zero, add_zero] at hrep
      exact hsq_ne_prime x hrep
    exact ⟨x, k, hgcd, hk0, by simp only [h4, ↓reduceIte]; exact hrep⟩
  · set t : ℕ := (n + 1) / 4
    have hn4 : (n : ℤ) + 1 = 4 * (t : ℤ) := by
      have hdiv : 4 ∣ (n + 1) := by omega
      exact_mod_cast (Nat.mul_div_cancel' hdiv).symm
    set x : ℤ := a - 2 * (t : ℤ) * k
    have hrepQ : ((x ^ 2 + x * k + (t : ℤ) * k ^ 2 : ℤ) : ℚ) = (p : ℚ) := by
      have hn4Q : (n : ℚ) = 4 * (t : ℚ) - 1 := by
        have : (n : ℚ) + 1 = 4 * (t : ℚ) := by exact_mod_cast hn4
        linarith
      have hxQ : (x : ℚ) = (a : ℚ) - 2 * (t : ℚ) * (k : ℚ) := by push_cast [x]; ring
      push_cast
      rw [← hnorm, hn4Q, hxQ]
      ring
    have hrep : x ^ 2 + x * k + (t : ℤ) * k ^ 2 = (p : ℤ) := by exact_mod_cast hrepQ
    have hgcd : Int.gcd x k = 1 := by
      set d := Int.gcd x k
      have hd2 : ((d ^ 2 : ℕ) : ℤ) ∣ (p : ℤ) := by
        rw [← hrep]
        have hdx : (d : ℤ) ∣ x := Int.gcd_dvd_left x k
        have hdk : (d : ℤ) ∣ k := Int.gcd_dvd_right x k
        exact dvd_add
          (dvd_add (by rw [Nat.cast_pow]; exact pow_dvd_pow_of_dvd hdx 2)
            (by rw [Nat.cast_pow, sq]; exact mul_dvd_mul hdx hdk))
          (dvd_mul_of_dvd_right (by rw [Nat.cast_pow]; exact pow_dvd_pow_of_dvd hdk 2) _)
      exact hd_one d (Int.natCast_dvd_natCast.mp hd2)
    have hk0 : k ≠ 0 := by
      intro hkz
      rw [hkz] at hrep
      simp only [zero_pow two_ne_zero, mul_zero, add_zero] at hrep
      exact hsq_ne_prime x hrep
    exact ⟨x, k, hgcd, hk0, by simp only [h4, ↓reduceIte]; exact hrep⟩

/-- Every imaginary quadratic order `O_{-n}` represents a rational prime `p` primitively via its
principal norm form. -/
theorem exists_prime_normFormRep (n : ℕ) [NeZero n]
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) :
    ∃ p : ℕ, p.Prime ∧ normFormRep n p := by
  let O := QuadraticOrder.numberFieldOrder (-n) hn
  let H₀ := ClassFieldTheory.ringClassField O
  have hN : (Ideal.absNorm O.conductor : ℤ) ≠ 0 := absNorm_conductor_intCast_ne_zero O
  let S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0))) :=
    TauCeti.primesDividing (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)
      (Ideal.absNorm O.conductor : ℤ) hN
  obtain ⟨𝔭, Q, h𝔭S, hp_prime, hQ_frob, hur, _⟩ :=
    exists_degree_one_prime_isArithFrobAt
      (1 : H₀ ≃ₐ[QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0] H₀) S
  have hJmem : 𝔭.asIdeal ∈ GlobalNumberFields.integralIdealsPrimeTo O.conductorModulus :=
    mem_integralIdealsPrimeTo_conductorModulus_of_notMem_primesDividing O hN h𝔭S
  let J : GlobalNumberFields.integralIdealsPrimeTo O.conductorModulus := ⟨𝔭.asIdeal, hJmem⟩
  have hQ_prime : Q.val.IsPrime := Q.property.1
  have hQ_over : Q.val.LiesOver (J : Ideal (𝓞 (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0))) :=
      Q.property.2
  have hQ_unram : Algebra.IsUnramifiedAt (𝓞 (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)) Q.val :=
      hur Q.val
  have hArtin_frob : IsArithFrobAt (𝓞 (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0))
      (ClassFieldTheory.ringClassArtinEquiv O (O.picClass J)) Q.val :=
    ClassFieldTheory.isArithFrobAt_ringClassArtinEquiv_picClass O J Q.val
  have hArtin_one : ClassFieldTheory.ringClassArtinEquiv O (O.picClass J) = 1 :=
    NumberField.isArithFrobAt_eq_of_isUnramifiedAt hArtin_frob hQ_frob
  have hpic_one : O.picClass J = 1 :=
    (ClassFieldTheory.ringClassArtinEquiv O).map_eq_one_iff.mp hArtin_one
  obtain ⟨β, hβO, hJspan⟩ := (O.picClass_eq_one_iff J).mp hpic_one
  have hβsub : (β : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) ∈ QuadraticOrder.toSubalgebra (-n) hn :=
    QuadraticOrder.numberFieldOrder_toSubalgebra (-n) hn ▸ O.mem_toRingOfIntegers.mp hβO
  obtain ⟨a, k, hβeq⟩ := (QuadraticOrder.mem_toSubalgebra_iff (-n) hn
    (β : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)).mp hβsub
  set p : ℕ := Ideal.absNorm 𝔭.asIdeal
  have hp_norm : (Algebra.norm ℤ β).natAbs = p := by
    have h := congrArg Ideal.absNorm hJspan
    rw [Ideal.absNorm_span_singleton] at h
    exact h.symm
  have hnormQ : Algebra.norm ℚ (β : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) =
      (β : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0).re ^ 2 +
        (n : ℚ) * (β : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0).im ^ 2 := by
    rw [Algebra.norm_quadraticAlgebra_apply, QuadraticAlgebra.norm_def]
    simp only [Int.cast_neg, Int.cast_natCast, zero_mul]
    ring
  have hnorm_nonneg : 0 ≤ Algebra.norm ℤ β := by
    have h0 : (0 : ℚ) ≤ (Algebra.norm ℤ β : ℚ) := by
      rw [Algebra.coe_norm_int, hnormQ]
      positivity
    exact_mod_cast h0
  have hnorm_eq : Algebra.norm ℚ (β : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) = (p : ℚ) := by
    rw [← Algebra.coe_norm_int]
    have hZ : Algebra.norm ℤ β = (p : ℤ) := by omega
    exact_mod_cast hZ
  have hre : (β : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0).re = (a : ℚ) - (n : ℚ) * (k : ℚ) / 2 := by
    have h := congrArg QuadraticAlgebra.re hβeq
    simp only [QuadraticAlgebra.re_add, zsmul_eq_mul, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, QuadraticOrder.generator_re,
      QuadraticOrder.generator_im, mul_one, mul_zero, zero_mul, add_zero, Int.cast_neg,
      Int.cast_natCast] at h
    linarith
  have him : (β : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0).im = (k : ℚ) / 2 := by
    have h := congrArg QuadraticAlgebra.im hβeq
    simp only [QuadraticAlgebra.im_add, zsmul_eq_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, QuadraticOrder.generator_re,
      QuadraticOrder.generator_im, mul_one, mul_zero, zero_mul, add_zero, zero_add] at h
    linarith
  have hquad_norm :
      ((a : ℚ) - (n : ℚ) * (k : ℚ) / 2) ^ 2 + (n : ℚ) * ((k : ℚ) / 2) ^ 2 = (p : ℚ) := by
    rw [← hre, ← him, ← hnormQ, hnorm_eq]
  exact ⟨p, hp_prime, normFormRep_of_prime_quad_norm hp_prime hn hquad_norm⟩

/-- **Algebraic integrality of singular moduli**: every singular modulus `singularModulus n q` is
an algebraic integer. -/
theorem isIntegral_singularModulus (n : ℕ) [NeZero n]
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) (q : PosDefProperClass n) :
    IsIntegral ℤ (singularModulus n q) := by
  obtain ⟨p, hp, hrep⟩ := exists_prime_normFormRep n hn
  have h0 := (evalBivar_modularPoly_singularModulus_self_iff n hn q hp.two_le).mpr hrep
  induction q using Quotient.inductionOn with | h f =>
  rw [singularModulus_mk] at h0 ⊢
  exact ModularForm.isIntegral_j_of_evalBivar_modularPoly_eq_zero hp h0

private theorem primitiveReducedForms_three_eq :
    primitiveReducedForms 3 = {⟨1, 1, 1⟩} := by
  ext f
  rw [mem_primitiveReducedForms (by norm_num), Finset.mem_singleton]
  constructor
  · rintro ⟨hD, ⟨hba, hac, hbd⟩, _⟩
    have hdisc : f.b ^ 2 - 4 * f.a * f.c = -3 := by simpa [discrim_def, discrim] using hD
    obtain ⟨hb_lo, hb_hi⟩ := abs_le.mp hba
    have ha_pos : 0 < f.a := by
      by_contra hle
      have ha0 : f.a = 0 := by omega
      have hb0 : f.b = 0 := by omega
      rw [ha0, hb0] at hdisc
      norm_num at hdisc
    have hb2 : f.b ^ 2 ≤ f.a ^ 2 := by nlinarith
    have ha1 : f.a = 1 := by nlinarith
    have hb_pm : f.b = 1 ∨ f.b = -1 := by
      have h1 : -1 ≤ f.b := by omega
      have h2 : f.b ≤ 1 := by omega
      interval_cases f.b
      · right; rfl
      · exfalso; rw [ha1] at hdisc; omega
      · left; rfl
    have hb1 : f.b = 1 := by
      rcases hb_pm with h1 | hm1
      · exact h1
      · exfalso
        have hgeq : 0 ≤ f.b := hbd (Or.inl (by rw [hm1, ha1]; norm_num))
        omega
    have hc1 : f.c = 1 := by nlinarith
    cases f
    simp only at ha1 hb1 hc1
    subst ha1; subst hb1; subst hc1
    rfl
  · rintro rfl
    exact ⟨by norm_num [discrim_def, discrim], ⟨by norm_num, by norm_num, fun _ ↦ by norm_num⟩,
      by norm_num [isPrimitive_iff, content_def]⟩

private theorem primitiveReducedForms_four_eq :
    primitiveReducedForms 4 = {⟨1, 0, 1⟩} := by
  ext f
  rw [mem_primitiveReducedForms (by norm_num), Finset.mem_singleton]
  constructor
  · rintro ⟨hD, ⟨hba, hac, _⟩, _⟩
    have hdisc : f.b ^ 2 - 4 * f.a * f.c = -4 := by simpa [discrim_def, discrim] using hD
    obtain ⟨hb_lo, hb_hi⟩ := abs_le.mp hba
    have ha_pos : 0 < f.a := by
      by_contra hle
      have ha0 : f.a = 0 := by omega
      have hb0 : f.b = 0 := by omega
      rw [ha0, hb0] at hdisc
      norm_num at hdisc
    have hb2 : f.b ^ 2 ≤ f.a ^ 2 := by nlinarith
    have ha1 : f.a = 1 := by nlinarith
    have hb0 : f.b = 0 := by
      have h1 : -1 ≤ f.b := by omega
      have h2 : f.b ≤ 1 := by omega
      interval_cases f.b
      · exfalso; rw [ha1] at hdisc; omega
      · rfl
      · exfalso; rw [ha1] at hdisc; omega
    have hc1 : f.c = 1 := by nlinarith
    cases f
    simp only at ha1 hb0 hc1
    subst ha1; subst hb0; subst hc1
    rfl
  · rintro rfl
    exact ⟨by norm_num [discrim_def, discrim], ⟨by norm_num, by norm_num, fun _ ↦ by norm_num⟩,
      by norm_num [isPrimitive_iff, content_def]⟩

private theorem singularModulus_three_eq_zero (q : PosDefProperClass 3) :
    singularModulus 3 q = 0 := by
  obtain ⟨⟨f, hf⟩, hq⟩ := (posDefProperClass_mk_primitiveReducedForms_bijective (D := 3)).2 q
  have hfeq : f = ⟨1, 1, 1⟩ := by
    rw [primitiveReducedForms_three_eq, Finset.mem_singleton] at hf
    exact hf
  subst hfeq
  rw [← hq, singularModulus_mk]
  have hroot : root ⟨⟨1, 1, 1⟩, (mem_posDef_inf_primitiveForms_of_mem_primitiveReducedForms hf).1⟩ =
      UpperHalfPlane.ρ := by
    refine UpperHalfPlane.ext_re_im ?_ ?_
    · rw [re_root, UpperHalfPlane.re_ρ]; norm_num
    · rw [im_root]; simp [UpperHalfPlane.ρ]
  rw [hroot, ModularForm.j_ρ]

private theorem singularModulus_four_eq_1728 (q : PosDefProperClass 4) :
    singularModulus 4 q = 1728 := by
  obtain ⟨⟨f, hf⟩, hq⟩ := (posDefProperClass_mk_primitiveReducedForms_bijective (D := 4)).2 q
  have hfeq : f = ⟨1, 0, 1⟩ := by
    rw [primitiveReducedForms_four_eq, Finset.mem_singleton] at hf
    exact hf
  subst hfeq
  rw [← hq, singularModulus_mk]
  have hroot : root ⟨⟨1, 0, 1⟩, (mem_posDef_inf_primitiveForms_of_mem_primitiveReducedForms hf).1⟩ =
      UpperHalfPlane.I := by
    refine UpperHalfPlane.ext_re_im ?_ ?_
    · rw [re_root]; norm_num
    · rw [im_root]
      rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
  rw [hroot, ModularForm.j_I]

private theorem singularModulus_ne_zero_of_seven_le {n : ℕ} [NeZero n] (hn7 : 7 ≤ n)
    (q : PosDefProperClass n) : singularModulus n q ≠ 0 := by
  induction q using Quotient.inductionOn with | h f =>
  rw [singularModulus_mk]
  intro h0
  have h3 : (⟨1, 1, 1⟩ : BinaryQuadraticForm ℤ) ∈ posDef 3 ⊓ primitiveForms (-(3 : ℕ)) := by
    rw [mem_posDef_inf_primitiveForms]
    exact ⟨by norm_num [discrim_def, discrim], by norm_num,
      by norm_num [isPrimitive_iff, content_def]⟩
  let f₃ : ↥(posDef 3 ⊓ primitiveForms (-(3 : ℕ))) := ⟨⟨1, 1, 1⟩, h3⟩
  have hroot3 : root ⟨f₃.val, f₃.property.1⟩ = UpperHalfPlane.ρ := by
    refine UpperHalfPlane.ext_re_im ?_ ?_
    · rw [re_root, UpperHalfPlane.re_ρ]; norm_num
    · rw [im_root]; simp [f₃, UpperHalfPlane.ρ]
  have hj : ModularForm.j (root ⟨f.val, f.property.1⟩) =
      ModularForm.j (root ⟨f₃.val, f₃.property.1⟩) := by
    rw [h0, hroot3, ModularForm.j_ρ]
  obtain ⟨γ, hγ⟩ := ModularGroup.j_eq_j_iff.mp hj.symm
  have hγf : root ⟨(γ • f₃).val, (γ • f₃).property.1⟩ = root ⟨f.val, f.property.1⟩ := by
    change root (γ • ⟨f₃.val, f₃.property.1⟩) = _
    rw [root_smul, hγ]
  have heq : 3 = n := eq_of_root_eq_root (γ • f₃) f hγf
  omega

private theorem singularModulus_ne_1728_of_seven_le {n : ℕ} [NeZero n] (hn7 : 7 ≤ n)
    (q : PosDefProperClass n) : singularModulus n q ≠ 1728 := by
  induction q using Quotient.inductionOn with | h f =>
  rw [singularModulus_mk]
  intro h0
  have h4 : (⟨1, 0, 1⟩ : BinaryQuadraticForm ℤ) ∈ posDef 4 ⊓ primitiveForms (-(4 : ℕ)) := by
    rw [mem_posDef_inf_primitiveForms]
    exact ⟨by norm_num [discrim_def, discrim], by norm_num,
      by norm_num [isPrimitive_iff, content_def]⟩
  let f₄ : ↥(posDef 4 ⊓ primitiveForms (-(4 : ℕ))) := ⟨⟨1, 0, 1⟩, h4⟩
  have hroot4 : root ⟨f₄.val, f₄.property.1⟩ = UpperHalfPlane.I := by
    refine UpperHalfPlane.ext_re_im ?_ ?_
    · rw [re_root]; norm_num
    · rw [im_root]
      rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num [f₄]
  have hj : ModularForm.j (root ⟨f.val, f.property.1⟩) =
      ModularForm.j (root ⟨f₄.val, f₄.property.1⟩) := by
    rw [h0, hroot4, ModularForm.j_I]
  obtain ⟨γ, hγ⟩ := ModularGroup.j_eq_j_iff.mp hj.symm
  have hγf : root ⟨(γ • f₄).val, (γ • f₄).property.1⟩ = root ⟨f.val, f.property.1⟩ := by
    change root (γ • ⟨f₄.val, f₄.property.1⟩) = _
    rw [root_smul, hγ]
  have heq : 4 = n := eq_of_root_eq_root (γ • f₄) f hγf
  omega

private theorem minpoly_rat_1728 : minpoly ℚ (1728 : ℂ) = Polynomial.X - Polynomial.C 1728 :=
  (minpoly.eq_of_irreducible_of_monic (Polynomial.irreducible_X_sub_C _) (by simp)
    (Polynomial.monic_X_sub_C _)).symm

/-- **Conjugate stability**: every complex root of `minpoly ℚ (singularModulus n q)` is again a
singular modulus of the same discriminant `-n`. -/
theorem exists_singularModulus_eq_of_aeval_minpoly_eq_zero (n : ℕ) [NeZero n]
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) (q : PosDefProperClass n) {β : ℂ}
    (hβ : Polynomial.aeval β (minpoly ℚ (singularModulus n q)) = 0) :
    ∃ q' : PosDefProperClass n, β = singularModulus n q' := by
  have hn_pos : 0 < n := NeZero.pos n
  have hcases : n = 3 ∨ n = 4 ∨ 7 ≤ n := by omega
  rcases hcases with rfl | rfl | hn7
  · have hq0 : singularModulus 3 q = 0 := singularModulus_three_eq_zero q
    rw [hq0, minpoly.zero] at hβ
    have hβ0 : β = 0 := by simpa using hβ
    exact ⟨q, by rw [hβ0, hq0]⟩
  · have hq4 : singularModulus 4 q = 1728 := singularModulus_four_eq_1728 q
    rw [hq4, minpoly_rat_1728] at hβ
    have hβ4 : β = 1728 := by simpa [sub_eq_zero] using hβ
    exact ⟨q, by rw [hβ4, hq4]⟩
  · set α : ℂ := singularModulus n q
    have hint_α : IsIntegral ℚ α := (isIntegral_singularModulus n hn q).tower_top
    have hirr_α : Irreducible (minpoly ℚ α) := minpoly.irreducible hint_α
    have hmon_α : (minpoly ℚ α).Monic := minpoly.monic hint_α
    have hmp_eq : minpoly ℚ β = minpoly ℚ α :=
      (minpoly.eq_of_irreducible_of_monic hirr_α hβ hmon_α).symm
    have hev_iff : ∀ m : ℕ,
        ModularForm.evalBivar (ModularForm.modularPoly m) α α = 0 ↔
        ModularForm.evalBivar (ModularForm.modularPoly m) β β = 0 := by
      intro m
      set D : ℚ[X] := (ModularForm.diagPoly (ModularForm.modularPoly m)).map (Int.castRingHom ℚ)
      have hD : ∀ x : ℂ, ModularForm.evalBivar (ModularForm.modularPoly m) x x =
          Polynomial.aeval x D := by
        intro x
        rw [← ModularForm.eval₂_diagPoly]
        simp only [D, Polynomial.aeval_def, Polynomial.eval₂_map]
        congr 1
      rw [hD α, hD β, ← minpoly.dvd_iff, ← minpoly.dvd_iff, hmp_eq]
    obtain ⟨τ, hτ⟩ := ModularForm.j_surjective β
    set k := if 4 ∣ n then n / 4 else (n + 1) / 4
    have hk2 : 2 ≤ k := by dsimp [k]; split_ifs <;> omega
    have hkα : ModularForm.evalBivar (ModularForm.modularPoly k) α α = 0 :=
      (evalBivar_modularPoly_singularModulus_self_iff n hn q hk2).mpr normFormRep_min_mem
    have hkβ : ModularForm.evalBivar (ModularForm.modularPoly k) (ModularForm.j τ)
        (ModularForm.j τ) = 0 := by
      rw [hτ]; exact (hev_iff k).mp hkα
    obtain ⟨n₁, hNe₁, hn₁, q₁, hq₁⟩ :=
      exists_singularModulus_of_evalBivar_modularPoly_self_eq_zero hk2 hkβ
    have hβ_eq : β = singularModulus n₁ q₁ := hτ.symm.trans hq₁
    have hn₁_ne3 : n₁ ≠ 3 := by
      rintro rfl
      have hβ0 : β = 0 := hβ_eq.trans (singularModulus_three_eq_zero q₁)
      rw [hβ0, minpoly.zero] at hmp_eq
      have hα0 : α = 0 := by
        have := minpoly.aeval ℚ α
        rw [← hmp_eq] at this
        simpa using this
      exact singularModulus_ne_zero_of_seven_le hn7 q hα0
    have hn₁_ne4 : n₁ ≠ 4 := by
      rintro rfl
      have hβ4 : β = 1728 := hβ_eq.trans (singularModulus_four_eq_1728 q₁)
      rw [hβ4, minpoly_rat_1728] at hmp_eq
      have hα4 : α = 1728 := by
        have := minpoly.aeval ℚ α
        rw [← hmp_eq] at this
        simpa [sub_eq_zero] using this
      exact singularModulus_ne_1728_of_seven_le hn7 q hα4
    have hn₁7 : 7 ≤ n₁ := by
      have := NeZero.pos n₁
      omega
    have hnorm_iff : ∀ m : ℕ, 2 ≤ m → (normFormRep n m ↔ normFormRep n₁ m) := by
      intro m hm2
      rw [← evalBivar_modularPoly_singularModulus_self_iff n hn q hm2,
        ← evalBivar_modularPoly_singularModulus_self_iff n₁ hn₁ q₁ hm2, ← hβ_eq]
      exact hev_iff m
    have hn_eq : n = n₁ := eq_of_normFormRep_iff hn7 hn₁7 hn hn₁ hnorm_iff
    subst hn_eq
    exact ⟨q₁, hβ_eq⟩

/-! ### 5. Integrality of the Hilbert Class Polynomial -/

/-- **Integrality of the Hilbert class polynomial**: for every `n > 0` with `-n ≡ 0, 1 (mod 4)`,
`hilbertClassPolynomial n` is the image of a polynomial in `ℤ[X]`. -/
theorem exists_intPoly_map_eq_hilbertClassPolynomial (n : ℕ) [NeZero n]
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) :
    ∃ P : ℤ[X], P.map (Int.castRingHom ℂ) = hilbertClassPolynomial n := by
  have hbij := posDefProperClass_mk_primitiveReducedForms_bijective (D := n)
  let e : primitiveReducedForms n ≃ PosDefProperClass n := Equiv.ofBijective _ hbij
  let S : Finset ℤ[X] := (primitiveReducedForms n).attach.image
    (fun f ↦ minpoly ℤ (singularModulus n (e f)))
  let P : ℤ[X] := ∏ M ∈ S, M
  refine ⟨P, ?_⟩
  have hM_monic : ∀ M ∈ S, M.Monic := by
    intro M hM
    rcases Finset.mem_image.mp hM with ⟨f, _, rfl⟩
    exact minpoly.monic (isIntegral_singularModulus n hn (e f))
  have hM_mapQ : ∀ M ∈ S, ∃ q : PosDefProperClass n,
      M.map (Int.castRingHom ℚ) = minpoly ℚ (singularModulus n q) := by
    intro M hM
    rcases Finset.mem_image.mp hM with ⟨f, _, rfl⟩
    exact ⟨e f, (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ
      (isIntegral_singularModulus n hn (e f))).symm⟩
  have hM_irrQ : ∀ M ∈ S, Irreducible (M.map (Int.castRingHom ℚ)) := by
    intro M hM
    obtain ⟨q, hq⟩ := hM_mapQ M hM
    rw [hq]
    exact minpoly.irreducible (isIntegral_singularModulus n hn q).tower_top
  have hP_monic : (P.map (Int.castRingHom ℂ)).Monic := by
    have hPm : P.Monic := Polynomial.monic_prod_of_monic S _ hM_monic
    exact hPm.map _
  have hH_monic : (hilbertClassPolynomial n).Monic := monic_hilbertClassPolynomial n
  have hP_map : P.map (Int.castRingHom ℂ) = ∏ M ∈ S, M.map (Int.castRingHom ℂ) := by
    simp [P, Polynomial.map_prod]
  -- Each factor `M.map ℂ` is separable, and distinct factors have disjoint root sets in `ℂ`.
  have hM_sep : ∀ M ∈ S, (M.map (Int.castRingHom ℂ)).Separable := by
    intro M hM
    have hsepQ : (M.map (Int.castRingHom ℚ)).Separable := (hM_irrQ M hM).separable
    have hcomp : M.map (Int.castRingHom ℂ) = (M.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) := by
      rw [Polynomial.map_map]
      congr 1
    rw [hcomp]
    exact hsepQ.map
  have hP_nodup : (P.map (Int.castRingHom ℂ)).roots.Nodup := by
    rw [hP_map]
    have hprod_ne : (∏ M ∈ S, M.map (Int.castRingHom ℂ)) ≠ 0 :=
      (Polynomial.monic_prod_of_monic S _ fun M hM ↦ (hM_monic M hM).map _).ne_zero
    rw [Polynomial.roots_prod _ S hprod_ne, Multiset.nodup_bind]
    refine ⟨fun M hM ↦ Polynomial.nodup_roots (hM_sep M hM), ?_⟩
    refine Multiset.Nodup.pairwise (fun M₁ hM₁ M₂ hM₂ hne ↦ ?_) S.nodup
    dsimp only [Function.onFun]
    rw [Multiset.disjoint_left]
    intro x hx₁ hx₂
    have hr₁ : Polynomial.IsRoot (M₁.map (Int.castRingHom ℂ)) x :=
      Polynomial.isRoot_of_mem_roots hx₁
    have hr₂ : Polynomial.IsRoot (M₂.map (Int.castRingHom ℂ)) x :=
      Polynomial.isRoot_of_mem_roots hx₂
    have haev : ∀ M : ℤ[X], Polynomial.IsRoot (M.map (Int.castRingHom ℂ)) x →
        Polynomial.aeval x (M.map (Int.castRingHom ℚ)) = 0 := by
      intro M hr
      rw [Polynomial.IsRoot.def, Polynomial.eval_map] at hr
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      simpa [Subsingleton.elim ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℂ)]
        using hr
    have hmp₁ : minpoly ℚ x = M₁.map (Int.castRingHom ℚ) :=
      (minpoly.eq_of_irreducible_of_monic (hM_irrQ M₁ hM₁) (haev M₁ hr₁)
        ((hM_monic M₁ hM₁).map _)).symm
    have hmp₂ : minpoly ℚ x = M₂.map (Int.castRingHom ℚ) :=
      (minpoly.eq_of_irreducible_of_monic (hM_irrQ M₂ hM₂) (haev M₂ hr₂)
        ((hM_monic M₂ hM₂).map _)).symm
    have hmap_eq : M₁.map (Int.castRingHom ℚ) = M₂.map (Int.castRingHom ℚ) :=
      hmp₁.symm.trans hmp₂
    exact hne (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective hmap_eq)
  have hH_nodup : (hilbertClassPolynomial n).roots.Nodup :=
    Polynomial.nodup_roots (separable_hilbertClassPolynomial n)
  have hroots_eq : (P.map (Int.castRingHom ℂ)).roots = (hilbertClassPolynomial n).roots := by
    refine (Multiset.Nodup.ext hP_nodup hH_nodup).mpr fun x ↦ ?_
    rw [Polynomial.mem_roots hP_monic.ne_zero, Polynomial.mem_roots hH_monic.ne_zero,
      isRoot_hilbertClassPolynomial_iff, hP_map, Polynomial.IsRoot.def, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨M, hM, hMx⟩
      obtain ⟨q, hq⟩ := hM_mapQ M hM
      have haev : Polynomial.aeval x (minpoly ℚ (singularModulus n q)) = 0 := by
        rw [← hq, Polynomial.aeval_def, Polynomial.eval₂_map]
        rw [Polynomial.eval_map] at hMx
        simpa [Subsingleton.elim ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℂ)]
          using hMx
      obtain ⟨q', rfl⟩ := exists_singularModulus_eq_of_aeval_minpoly_eq_zero n hn q haev
      exact ⟨q', rfl⟩
    · rintro ⟨q, rfl⟩
      refine ⟨minpoly ℤ (singularModulus n q),
        Finset.mem_image.mpr ⟨e.symm q, Finset.mem_attach _ _, by simp⟩, ?_⟩
      rw [Polynomial.eval_map]
      exact minpoly.aeval ℤ (singularModulus n q)
  rw [(IsAlgClosed.splits (P.map (Int.castRingHom ℂ))).eq_prod_roots_of_monic hP_monic,
    (IsAlgClosed.splits (hilbertClassPolynomial n)).eq_prod_roots_of_monic hH_monic, hroots_eq]

end TauCeti.BinaryQuadraticForm

module

public import PaperLib.NumberTheory.Multiquadratic.DedekindZeta.LocalCounts
public import Mathlib.NumberTheory.LSeries.Convolution
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.NormCoeff

import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Basic
import TauCeti.NumberTheory.LSeries.Zeta.Mul
import TauCeti.NumberTheory.Multiquadratic.ResidueDegree
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.NumberField.Quadratic.DedekindZeta

/-!
# Dirichlet Convolution Identities for Multiquadratic Dedekind Zeta Coefficients

For an arbitrary finite Galois number field $K / \mathbb{Q}$ whose Galois group
$\mathrm{Gal}(K / \mathbb{Q})$ has exponent dividing $2$, this module establishes the exact
multiplicative Dirichlet convolution factorization of the ideal-counting arithmetic function
`TauCeti.normCoeff K 1` in `ArithmeticFunction ℂ` across all rational primes (including $p = 2$ and
all ramified primes):
`normCoeff K 1 = ζ * ∏ F, toArithmeticFunction (quadFieldChar F.2 ·)` and the subfield convolution
relation `normCoeff K 1 * ζ ^ (#Φ) = ζ * ∏ F, normCoeff F.1 1`.

## Main declarations

- `TauCeti.Multiquadratic.normCoeff_one_eq_zeta_mul_prod_quadFieldChar`: exact Dirichlet
  convolution factorization of `normCoeff K 1` into `ζ` and the quadratic subfield characters.
- `TauCeti.Multiquadratic.normCoeff_one_mul_zeta_pow_eq_zeta_mul_prod`: subfield Dirichlet
  convolution identity relating `normCoeff K 1` to `∏ F, normCoeff F.1 1`.
-/

public section

open Ideal IntermediateField Module NumberField
open IsDedekindDomain (HeightOneSpectrum)
open TauCeti.Multiquadratic
open scoped NumberField Pointwise

namespace TauCeti.Multiquadratic

/-! ### Formal Dirichlet convolution identity -/

section DirichletConvolution

private lemma prod_quadFieldChar_partition {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : ℕ} [Fact p.Prime] {M : Type*} [CommMonoid M]
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2)
    (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})]
    (A : {F : IntermediateField ℚ K // finrank ℚ F = 2} → M) :
    ∃ s0 s1 sm1 : Finset {F : IntermediateField ℚ K // finrank ℚ F = 2},
      (∀ F ∈ s0, quadFieldChar F.property p = 0) ∧
      (∀ F ∈ s1, quadFieldChar F.property p = 1) ∧
      (∀ F ∈ sm1, quadFieldChar F.property p = -1) ∧
      s1.card = (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard - 1 ∧
      sm1.card = (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard * (Q.inertiaDeg ℤ - 1) ∧
      (∏ F, A F) = (∏ F ∈ s0, A F) * ((∏ F ∈ s1, A F) * (∏ F ∈ sm1, A F)) := by
  classical
  let Φ := {F : IntermediateField ℚ K // finrank ℚ F = 2}
  let s0 := Finset.univ.filter (fun F : Φ ↦ quadFieldChar F.property p = 0)
  let s1 := Finset.univ.filter (fun F : Φ ↦ quadFieldChar F.property p = 1)
  let sm1 := Finset.univ.filter (fun F : Φ ↦ quadFieldChar F.property p = -1)
  have hs_disj01 : Disjoint s0 s1 := Finset.disjoint_left.mpr fun F h0 h1 ↦ by
    simp only [s0, s1, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    rw [h0] at h1; norm_num at h1
  have hs_disj0m : Disjoint s0 sm1 := Finset.disjoint_left.mpr fun F h0 hm ↦ by
    simp only [s0, sm1, Finset.mem_filter, Finset.mem_univ, true_and] at h0 hm
    rw [h0] at hm; norm_num at hm
  have hs_disj1m : Disjoint s1 sm1 := Finset.disjoint_left.mpr fun F h1 hm ↦ by
    simp only [s1, sm1, Finset.mem_filter, Finset.mem_univ, true_and] at h1 hm
    rw [h1] at hm; norm_num at hm
  have huniv : (Finset.univ : Finset Φ) = s0 ∪ (s1 ∪ sm1) := by
    ext F
    simp only [s0, s1, sm1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases quadFieldChar_isQuadratic F.property p with hz | ho | hn
    · simp [hz]
    · simp [ho]
    · simp [hn]
  refine ⟨s0, s1, sm1,
    fun F hF ↦ (Finset.mem_filter.mp hF).2,
    fun F hF ↦ (Finset.mem_filter.mp hF).2,
    fun F hF ↦ (Finset.mem_filter.mp hF).2, ?_, ?_, ?_⟩
  · have hspl := card_quadraticSubfield_split (K := K) (p := p) hexp
    rw [← Fintype.card_coe]
    simpa [s1, Nat.card_eq_fintype_card] using hspl
  · have hinert := card_quadraticSubfield_inert (p := p) hexp Q
    rw [← Fintype.card_coe]
    simpa [sm1, Nat.card_eq_fintype_card] using hinert
  · rw [huniv, Finset.prod_union (Finset.disjoint_union_right.mpr ⟨hs_disj01, hs_disj0m⟩),
      Finset.prod_union hs_disj1m]

private lemma prod_apply_prime_pow_congr {R : Type*} [CommSemiring R] {p : ℕ} (hp : p.Prime)
    {ι : Type*} (s : Finset ι) {f g : ι → ArithmeticFunction R}
    (h : ∀ i ∈ s, ∀ m : ℕ, f i (p ^ m) = g i (p ^ m)) (k : ℕ) :
    (∏ i ∈ s, f i) (p ^ k) = (∏ i ∈ s, g i) (p ^ k) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ArithmeticFunction.mul_apply,
        ArithmeticFunction.mul_apply,
        Nat.sum_divisorsAntidiagonal (fun x y ↦ f a x * (∏ i ∈ s, f i) y),
        Nat.sum_divisorsAntidiagonal (fun x y ↦ g a x * (∏ i ∈ s, g i) y),
        Nat.sum_divisors_prime_pow hp, Nat.sum_divisors_prime_pow hp]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hp.pos,
        h a (Finset.mem_insert_self a s) m,
        ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi)) (k - m)]

private lemma mul_apply_prime_pow_congr {R : Type*} [CommSemiring R] {p : ℕ} (hp : p.Prime)
    {f₁ f₂ g₁ g₂ : ArithmeticFunction R}
    (hf : ∀ m : ℕ, f₁ (p ^ m) = f₂ (p ^ m))
    (hg : ∀ m : ℕ, g₁ (p ^ m) = g₂ (p ^ m)) (k : ℕ) :
    (f₁ * g₁) (p ^ k) = (f₂ * g₂) (p ^ k) := by
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun x y ↦ f₁ x * g₁ y),
    Nat.sum_divisorsAntidiagonal (fun x y ↦ f₂ x * g₂ y),
    Nat.sum_divisors_prime_pow hp, Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hp.pos, hf m, hg (k - m)]

private lemma toArithmeticFunction_prime_pow_of_eq_zero {N : ℕ} {χ : DirichletCharacter ℂ N}
    {p : ℕ} (hp : p.Prime) (h0 : χ p = 0) (m : ℕ) :
    (toArithmeticFunction (χ ·)) (p ^ m) = (1 : ArithmeticFunction ℂ) (p ^ m) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [toArithmeticFunction]
  · have hne1 : p ^ m ≠ 1 := (Nat.one_lt_pow hm hp.one_lt).ne'
    rw [ArithmeticFunction.one_apply_ne hne1]
    simp [toArithmeticFunction, hp.ne_zero, Nat.cast_pow, map_pow, h0, zero_pow hm]

private lemma toArithmeticFunction_prime_pow_of_eq_one {N : ℕ} {χ : DirichletCharacter ℂ N}
    {p : ℕ} (hp : p.Prime) (h1 : χ p = 1) (m : ℕ) :
    (toArithmeticFunction (χ ·)) (p ^ m) =
      (ArithmeticFunction.zeta : ArithmeticFunction ℂ) (p ^ m) := by
  simp [toArithmeticFunction, hp.ne_zero, Nat.cast_pow, map_pow, h1]

private lemma heightOnePrimesOver {K : Type*} [Field K] [NumberField K] {p : ℕ}
    [hp : Fact p.Prime] :
    ∃ T : Finset (HeightOneSpectrum (𝓞 K)),
      T.card = ((span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K)).ncard ∧
      (∀ P : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ P.asIdeal → P ∈ T) ∧
      (∀ P ∈ T, P.asIdeal ∈ (span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K)) := by
  classical
  have hp0 : (span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using hp.out.ne_zero
  let S := IsDedekindDomain.primesOverFinset (span {(p : ℤ)}) (𝓞 K)
  have hcoe := IsDedekindDomain.coe_primesOverFinset hp0 (𝓞 K)
  let f : {I // I ∈ S} → HeightOneSpectrum (𝓞 K) := fun I ↦
    have hmem : I.val ∈ (span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K) := hcoe ▸ I.property
    let _ := hmem.1
    let _ := hmem.2
    TauCeti.NumberField.heightOneSpectrumOfLiesOver p I.val
  have hinj : Function.Injective f := fun I J hIJ ↦
    Subtype.ext (by simpa [f] using congrArg HeightOneSpectrum.asIdeal hIJ)
  refine ⟨S.attach.map ⟨f, hinj⟩, ?_, ?_, ?_⟩
  · rw [Finset.card_map, Finset.card_attach, ← Set.ncard_coe_finset, hcoe]
  · intro P hP
    have hmem : P.asIdeal ∈ (span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K) :=
      ⟨P.isPrime, (Ideal.liesOver_span_iff P.isPrime.ne_top
        (Nat.prime_iff_prime_int.mp hp.out)).mpr (by simpa using hP)⟩
    have hmemS : P.asIdeal ∈ S := by rwa [← Finset.mem_coe, hcoe]
    refine Finset.mem_map.mpr ⟨⟨P.asIdeal, hmemS⟩, Finset.mem_attach _ _, ?_⟩
    exact HeightOneSpectrum.ext (by simp [f])
  · intro P hP
    obtain ⟨I, -, rfl⟩ := Finset.mem_map.mp hP
    have hmem : I.val ∈ (span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K) := hcoe ▸ I.property
    simpa [f] using hmem

private lemma absNorm_eq_pow_inertiaDeg_of_primesOver {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] {p : ℕ} [Fact p.Prime]
    (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})]
    (P : HeightOneSpectrum (𝓞 K))
    (hP : P.asIdeal ∈ (span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K)) :
    absNorm P.asIdeal = p ^ Q.inertiaDeg ℤ := by
  let _ := hP.1
  let _ := hP.2
  have : (span {(p : ℤ)} : Ideal ℤ).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have : P.asIdeal.IsMaximal := P.isMaximal
  rw [← Ideal.pow_inertiaDeg p P.asIdeal,
    ← Ideal.inertiaDegIn_eq_inertiaDeg (span {(p : ℤ)}) P.asIdeal (K ≃ₐ[ℚ] K),
    Ideal.inertiaDegIn_eq_inertiaDeg (span {(p : ℤ)}) Q (K ≃ₐ[ℚ] K)]

private lemma localArithmeticFactor_one_apply_prime_pow_of_absNorm_eq_sq
    {K : Type*} [Field K] [NumberField K] {p : ℕ} (hp : p.Prime)
    {P : HeightOneSpectrum (𝓞 K)} (hN : absNorm P.asIdeal = p ^ 2) (m : ℕ) :
    (1 : TauCeti.IdealArithmeticFunction K).localArithmeticFactor P (p ^ m) =
      if _root_.Even m then 1 else 0 := by
  rcases Nat.even_or_odd m with ⟨r, rfl⟩ | hodd
  · rw [← two_mul, pow_mul, TauCeti.IdealArithmeticFunction.localArithmeticFactor_one_apply_pow hN,
      ite_eq_left (even_two_mul r)]
  · rw [TauCeti.IdealArithmeticFunction.localArithmeticFactor_apply_eq_zero_of_not_exists_pow_eq _ _
      ?_, ite_eq_right (Nat.not_even_iff_odd.mpr hodd)]
    rintro ⟨r, hr⟩
    rw [hN, ← pow_mul, (Nat.pow_right_injective hp.two_le).eq_iff] at hr
    exact Nat.not_even_iff_odd.mpr hodd ⟨r, by omega⟩

variable {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]

/-- **Dirichlet convolution identity for the Dedekind zeta coefficients of an exponent-two Galois
number field.** In `ArithmeticFunction ℂ`, the ideal-counting norm coefficients `normCoeff K 1`
equal the convolution of `ζ` with the product of the quadratic characters `quadFieldChar F.2` over
all quadratic intermediate fields `F` of `K / ℚ`. Every rational prime `p` (including `p = 2` and
all ramified primes) is covered unconditionally. -/
theorem normCoeff_one_eq_zeta_mul_prod_quadFieldChar
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) :
    TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) =
      (ArithmeticFunction.zeta : ArithmeticFunction ℂ) *
        ∏ F : {F : IntermediateField ℚ K // finrank ℚ F = 2},
          toArithmeticFunction (quadFieldChar F.property ·) := by
  classical
  let Φ := {F : IntermediateField ℚ K // finrank ℚ F = 2}
  let A : Φ → ArithmeticFunction ℂ := fun F ↦ toArithmeticFunction (quadFieldChar F.property ·)
  have hmult_rhs :
      ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * ∏ F : Φ, A F).IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_zeta.natCast.mul
      (Finset.prod_induction A (fun f ↦ f.IsMultiplicative) (fun _ _ h₁ h₂ ↦ h₁.mul h₂)
        ArithmeticFunction.isMultiplicative_one fun F _ ↦
          DirichletCharacter.isMultiplicative_toArithmeticFunction (quadFieldChar F.property))
  refine (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
    TauCeti.IdealArithmeticFunction.isMultiplicative_one.normCoeff _ hmult_rhs).mpr
    fun p k hp ↦ ?_
  have := Fact.mk hp
  obtain ⟨⟨Q, hQp, hQlo⟩⟩ :=
    (inferInstance : Nonempty ((span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K)))
  let _ := hQp
  let _ := hQlo
  obtain ⟨T, hTcard, hTmem, hTover⟩ := heightOnePrimesOver (K := K) (p := p)
  set g := (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard
  set f := Q.inertiaDeg ℤ
  have hg_pos : 1 ≤ g := by
    rw [← hTcard]
    have hQmem : (p : 𝓞 K) ∈ Q := by
      have hlo := (Ideal.liesOver_span_iff (‹Q.IsPrime›.ne_top)
        (Nat.prime_iff_prime_int.mp hp)).mp hQlo
      simpa using hlo
    exact Finset.card_pos.mpr ⟨TauCeti.NumberField.heightOneSpectrumOfLiesOver p Q,
      hTmem _ (by simpa using hQmem)⟩
  rw [TauCeti.IdealArithmeticFunction.normCoeff_apply_prime_pow_eq_prod_localArithmeticFactor
    TauCeti.IdealArithmeticFunction.isMultiplicative_one hp T hTmem k]
  obtain ⟨s0, s1, sm1, hs0, hs1, hsm1, hs1_card, hsm1_card, hprod_split⟩ :=
    prod_quadFieldChar_partition (p := p) hexp Q A
  have hs0_pow (m : ℕ) : (∏ F ∈ s0, A F) (p ^ m) = (1 : ArithmeticFunction ℂ) (p ^ m) := by
    rw [prod_apply_prime_pow_congr hp s0 (g := fun _ ↦ 1) (fun F hF m' ↦
      toArithmeticFunction_prime_pow_of_eq_zero hp (hs0 F hF) m') m,
      Finset.prod_const_one]
  have hs1_pow (m : ℕ) : (∏ F ∈ s1, A F) (p ^ m) =
      ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) ^ (g - 1)) (p ^ m) := by
    rw [prod_apply_prime_pow_congr hp s1
      (g := fun _ ↦ (ArithmeticFunction.zeta : ArithmeticFunction ℂ))
      (fun F hF m' ↦ toArithmeticFunction_prime_pow_of_eq_one hp (hs1 F hF) m') m,
      Finset.prod_const, hs1_card]
  have hrhs_pow (m : ℕ) :
      ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * ∏ F : Φ, A F) (p ^ m) =
        (((ArithmeticFunction.zeta : ArithmeticFunction ℂ) ^ g) * ∏ F ∈ sm1, A F) (p ^ m) := by
    have hsub (m' : ℕ) : (∏ F : Φ, A F) (p ^ m') =
        (((ArithmeticFunction.zeta : ArithmeticFunction ℂ) ^ (g - 1)) *
          ∏ F ∈ sm1, A F) (p ^ m') := by
      rw [hprod_split, mul_apply_prime_pow_congr hp hs0_pow
        (fun m'' ↦ mul_apply_prime_pow_congr hp hs1_pow (fun _ ↦ rfl) m'') m', one_mul]
    rw [mul_apply_prime_pow_congr hp (fun _ ↦ rfl) hsub m, ← mul_assoc,
      ← pow_succ', Nat.sub_add_cancel hg_pos]
  rw [hrhs_pow k]
  -- Case split on `f = 1` vs `f = 2` via `inertiaDeg_dvd_two_of_exponent_dvd_two hexp Q`.
  have hf_cases : f = 1 ∨ f = 2 :=
    (Nat.dvd_prime Nat.prime_two).mp (inertiaDeg_dvd_two_of_exponent_dvd_two (p := p) hexp Q)
  rcases hf_cases with hf1 | hf2
  · -- Case `f = 1`: `sm1` is empty, and every `P ∈ T` has norm `p`.
    have hsm1_empty : sm1 = ∅ :=
      Finset.card_eq_zero.mp (by rw [hsm1_card, show Q.inertiaDeg ℤ = 1 from hf1]; simp)
    rw [hsm1_empty, Finset.prod_empty, mul_one]
    rw [prod_apply_prime_pow_congr hp T
      (g := fun _ ↦ (ArithmeticFunction.zeta : ArithmeticFunction ℂ)) ?_ k,
      Finset.prod_const, hTcard]
    intro P hP m
    have hN : absNorm P.asIdeal = p := by
      have h := absNorm_eq_pow_inertiaDeg_of_primesOver Q P (hTover P hP)
      rwa [show Q.inertiaDeg ℤ = 1 from hf1, pow_one] at h
    rw [TauCeti.IdealArithmeticFunction.localArithmeticFactor_one_apply_pow hN,
      ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.zeta_apply_ne (pow_ne_zero m hp.ne_zero), Nat.cast_one]
  · -- Case `f = 2`: `sm1.card = g`, pairing `ζ ^ g` with `∏ F ∈ sm1, A F` into `zetaMul`.
    have hsm1_g : sm1.card = g := by
      rw [hsm1_card, show Q.inertiaDeg ℤ = 2 from hf2]; simp [g]
    have hzeta_pair :
        ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) ^ g) * (∏ F ∈ sm1, A F) =
          ∏ F ∈ sm1, (quadFieldChar F.property).zetaMul := by
      rw [← hsm1_g, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      rfl
    rw [hzeta_pair]
    -- Both `T` and `sm1` have cardinality `g`, and every factor in either product evaluates at
    -- `p ^ m` to `evenFactor (p ^ m) = if Even m then 1 else 0`!
    let E : ArithmeticFunction ℂ :=
      ⟨fun n ↦ if n = 0 then 0 else if ∃ r, p ^ (2 * r) = n then 1 else 0, by simp⟩
    have hE (m : ℕ) : E (p ^ m) = if _root_.Even m then 1 else 0 := by
      have hne0 : p ^ m ≠ 0 := pow_ne_zero m hp.ne_zero
      simp only [E, ArithmeticFunction.coe_mk, hne0, ↓reduceIte]
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | hodd
      · rw [ite_eq_left ⟨r, by rw [two_mul]⟩, ite_eq_left ⟨r, rfl⟩]
      · rw [ite_eq_right ?_, ite_eq_right (Nat.not_even_iff_odd.mpr hodd)]
        rintro ⟨r, hr⟩
        rw [(Nat.pow_right_injective hp.two_le).eq_iff] at hr
        exact Nat.not_even_iff_odd.mpr hodd ⟨r, by omega⟩
    rw [prod_apply_prime_pow_congr hp T (g := fun _ ↦ E) ?_ k,
      prod_apply_prime_pow_congr hp sm1 (g := fun _ ↦ E) ?_ k,
      Finset.prod_const, Finset.prod_const, hTcard, hsm1_g]
    · intro F hF m
      rw [DirichletCharacter.zetaMul_prime_pow_of_eq_neg_one hp (hsm1 F hF) m,
        hE m]
    · intro P hP m
      have hN : absNorm P.asIdeal = p ^ 2 := by
        have h := absNorm_eq_pow_inertiaDeg_of_primesOver Q P (hTover P hP)
        rwa [show Q.inertiaDeg ℤ = 2 from hf2] at h
      rw [localArithmeticFactor_one_apply_prime_pow_of_absNorm_eq_sq hp hN m, hE m]

/-- Ideal-convolution relation between `normCoeff K 1` and the `normCoeff F.1 1` of its quadratic
subfields: `normCoeff K 1 * ζ ^ (#Φ) = ζ * ∏ F, normCoeff F.1 1`. -/
theorem normCoeff_one_mul_zeta_pow_eq_zeta_mul_prod
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) :
    TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℂ) ^
          Nat.card {F : IntermediateField ℚ K // finrank ℚ F = 2} =
      (ArithmeticFunction.zeta : ArithmeticFunction ℂ) *
        ∏ F : {F : IntermediateField ℚ K // finrank ℚ F = 2},
          TauCeti.normCoeff F.val (1 : TauCeti.IdealArithmeticFunction F.val) := by
  let Φ := {F : IntermediateField ℚ K // finrank ℚ F = 2}
  have hcard : Nat.card Φ = (Finset.univ : Finset Φ).card := by
    rw [Nat.card_eq_fintype_card, Finset.card_univ]
  rw [normCoeff_one_eq_zeta_mul_prod_quadFieldChar hexp, hcard, ← Finset.prod_const,
    mul_assoc]
  congr 1
  rw [mul_comm, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun F _ ↦ ?_
  rw [TauCeti.NumberField.normCoeff_one_eq_zetaMul F.property, ← quadFieldChar_def F.property,
    DirichletCharacter.zetaMul]

end DirichletConvolution

end TauCeti.Multiquadratic

end

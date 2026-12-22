module

public import PaperLib.NumberTheory.FunctionField.PolyArith
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Moebius
public import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicative
import TauCeti.FieldTheory.GaloisGroups.Discriminant.Basic
import TauCeti.FieldTheory.GaloisGroups.FrobeniusOrbits

/-!
# Stickelberger–Swan Theorem and Polynomial Möbius Inversion over Finite Fields

Over a finite field `F` of odd characteristic, the Stickelberger–Swan theorem identifies the
quadratic character of the discriminant of any nonzero polynomial `f : F[X]` with the signed
Möbius value `(-1) ^ f.natDegree * UniqueFactorizationMonoid.moebius f`. This yields an
explicit real-valued indicator identity for square discriminants in terms of the polynomial
Möbius function, alongside Möbius inversion formulas for `μ(f)^2` over `Polynomial.monicDivisors`
and degree-sliced sums over `Polynomial.monicPolysOfNatDegree`.

## Main declarations

* `Polynomial.quadraticChar_discr`: the Stickelberger–Swan theorem over finite fields of odd
  characteristic (`quadraticChar F f.discr = (-1 : ℤ) ^ f.natDegree * moebius f` for `f ≠ 0`).
* `Polynomial.Monic.quadraticChar_discr`: monic specialization of Stickelberger–Swan.
* `Polynomial.moebius_eq_zero_iff_not_squarefree`, `Polynomial.moebius_sq_eq_ite_squarefree`,
  `Polynomial.ite_moebius_eq_zero_eq_one_sub_sq`: basic polynomial Möbius identities.
* `Polynomial.isSquare_discr_iff_eq_zero_or_quadraticChar_eq_one`,
  `Polynomial.indicator_isSquare_discr_eq`, `Polynomial.indicator_isSquare_discr_rat_eq`:
  square-discriminant characterization and indicator identities (`ℝ` and `ℚ`).
* `Polynomial.sum_monicDivisors_moebius`, `Polynomial.sum_monicDivisors_sq_dvd_moebius`,
  `Polynomial.sum_monicDivisors_sq_dvd_moebius_eq_ite_squarefree`,
  `Polynomial.ite_not_squarefree_eq_neg_sum_sq_dvd`,
  `Polynomial.ite_not_squarefree_eq_neg_sum_monicPolysOfNatDegree`,
  `Polynomial.ite_not_squarefree_eq_neg_sum_monicPolysOfNatDegree_real`:
  Möbius inversion on `F[X]` over monic divisors and degree slices.
* `Polynomial.quadraticChar_discr_X_sq_add_one_zmod_three`,
  `Polynomial.quadraticChar_discr_X_sq_sub_one_zmod_three`,
  `Polynomial.quadraticChar_discr_X_sq_zmod_three`,
  `Polynomial.quadraticChar_discr_ne_stickelberger_zmod_two`:
  concrete `ZMod 3` witnesses and `ZMod 2` characteristic-sharpness witness.

## References

* Lior Bary-Soroker, Noam Goldgraber, *Full Galois groups of polynomials with slowly growing
  coefficients*, arXiv:2404.13559 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Polynomial

/-! ### 1. Basic Polynomial Möbius Identities -/

section MoebiusBasic

variable {F : Type*} [Field F]

/-- Over a field `F`, `UniqueFactorizationMonoid.moebius f = 0` if and only if `f` is not
squarefree. -/
theorem moebius_eq_zero_iff_not_squarefree (f : F[X]) :
    UniqueFactorizationMonoid.moebius f = 0 ↔ ¬ Squarefree f := by
  by_cases hsf : Squarefree f
  · simp [hsf]
  · simp [hsf]

/-- Over a field `F`, `(UniqueFactorizationMonoid.moebius f) ^ 2` is the indicator of
`Squarefree f`. -/
theorem moebius_sq_eq_ite_squarefree (f : F[X]) [Decidable (Squarefree f)] :
    UniqueFactorizationMonoid.moebius f ^ 2 = if Squarefree f then 1 else 0 := by
  by_cases hsf : Squarefree f
  · rw [ite_eq_left hsf, hsf.moebius_eq, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  · rw [ite_eq_right hsf, UniqueFactorizationMonoid.moebius_of_not_squarefree hsf,
      zero_pow two_ne_zero]

/-- Over a field `F`, the indicator of `UniqueFactorizationMonoid.moebius f = 0` equals
`1 - (UniqueFactorizationMonoid.moebius f) ^ 2`. -/
theorem ite_moebius_eq_zero_eq_one_sub_sq (f : F[X]) :
    (if UniqueFactorizationMonoid.moebius f = 0 then (1 : ℤ) else 0) =
      1 - UniqueFactorizationMonoid.moebius f ^ 2 := by
  classical
  rw [moebius_sq_eq_ite_squarefree]
  by_cases hsf : Squarefree f
  · rw [ite_eq_left hsf,
      ite_eq_right (mt (moebius_eq_zero_iff_not_squarefree f).mp (not_not.mpr hsf)), sub_self]
  · rw [ite_eq_right hsf, ite_eq_left ((moebius_eq_zero_iff_not_squarefree f).mpr hsf), sub_zero]

end MoebiusBasic

/-! ### 2. The Stickelberger–Swan Theorem over Finite Fields of Odd Characteristic -/

section StickelbergerSwan

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private theorem quadraticChar_discr_monic_squarefree (hchar : ringChar F ≠ 2) {f : F[X]}
    (hmon : f.Monic) (hsf : Squarefree f) :
    quadraticChar F f.discr = (-1 : ℤ) ^ f.natDegree * UniqueFactorizationMonoid.moebius f := by
  classical
  have hsep : f.Separable := PerfectField.separable_iff_squarefree.mpr hsf
  let E := f.SplittingField
  let _ : Fact ((f.map (algebraMap F E)).Splits) := ⟨SplittingField.splits f⟩
  have hcard_roots : Fintype.card (f.rootSet E) = f.natDegree :=
    card_rootSet_eq_natDegree hsep Fact.out
  let Frob : E ≃ₐ[F] E := FiniteField.frobeniusAlgEquivOfAlgebraic F E
  let π : Equiv.Perm (f.rootSet E) := Gal.galActionHom f E (Gal.restrict f E Frob)
  have hπ_apply : ∀ x : f.rootSet E, (π x : E) = (x : E) ^ Fintype.card F := fun x ↦ by
    have h1 : (π x : E) = Frob (x : E) := by
      simp [π, Gal.galActionHom, MulAction.toPermHom_apply, MulAction.toPerm_apply]
    rw [h1]
    exact congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic F E) (x : E)
  have hfull :=
    TauCeti.FiniteField.fullCycleType_eq_map_natDegree_normalizedFactors E hsf π hπ_apply
  have hsign_int : (Equiv.Perm.sign π : ℤ) =
      (-1 : ℤ) ^ f.natDegree * UniqueFactorizationMonoid.moebius f := by
    have hsign := Equiv.Perm.sign_of_parts_partition π
    rw [← Equiv.Perm.fullCycleType_def, hfull, Multiset.card_map, hcard_roots] at hsign
    simp only [UniqueFactorizationMonoid.normalizedFactors, Multiset.card_map] at hsign
    have hcoe := congrArg (Units.val : ℤˣ → ℤ) hsign
    simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] at hcoe
    rw [hcoe, pow_add, hsf.moebius_eq]
  obtain ⟨e⟩ : Nonempty (Fin f.natDegree ≃ f.rootSet E) :=
    ⟨(Fintype.equivFinOfCardEq hcard_roots).symm⟩
  let δ : E := TauCeti.discrSqrt e
  have hδ_ne : δ ≠ 0 := TauCeti.discrSqrt_ne_zero e
  have hδ_sq : δ ^ 2 = algebraMap F E f.discr := hmon.discrSqrt_sq e
  have hFrob_δ : Frob δ = (Equiv.Perm.sign π : ℤ) • δ := by
    simp [δ, π, Units.smul_def]
  have hFrob_pow : Frob δ = δ ^ Fintype.card F :=
    congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic F E) δ
  have hcard_odd : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hchar
  have hcard_eq : Fintype.card F = 2 * (Fintype.card F / 2) + 1 := by omega
  have hδ_pow : δ ^ Fintype.card F = algebraMap F E (f.discr ^ (Fintype.card F / 2)) * δ := by
    calc δ ^ Fintype.card F
      _ = δ ^ (2 * (Fintype.card F / 2) + 1) := by rw [← hcard_eq]
      _ = (δ ^ 2) ^ (Fintype.card F / 2) * δ := by rw [pow_succ, pow_mul]
      _ = algebraMap F E (f.discr ^ (Fintype.card F / 2)) * δ := by rw [hδ_sq, map_pow]
  have heuler : (quadraticChar F f.discr : F) = f.discr ^ (Fintype.card F / 2) :=
    quadraticChar_eq_pow_of_char_ne_two' hchar f.discr
  have hEqE : algebraMap F E (quadraticChar F f.discr : F) * δ =
      algebraMap F E ((Equiv.Perm.sign π : ℤ) : F) * δ := by
    calc algebraMap F E (quadraticChar F f.discr : F) * δ
      _ = algebraMap F E (f.discr ^ (Fintype.card F / 2)) * δ := by rw [heuler]
      _ = δ ^ Fintype.card F := hδ_pow.symm
      _ = Frob δ := hFrob_pow.symm
      _ = (Equiv.Perm.sign π : ℤ) • δ := hFrob_δ
      _ = algebraMap F E ((Equiv.Perm.sign π : ℤ) : F) * δ := by
          rw [zsmul_eq_mul, map_intCast]
  have hEqF : (quadraticChar F f.discr : F) = ((Equiv.Perm.sign π : ℤ) : F) :=
    (algebraMap F E).injective (mul_right_cancel₀ hδ_ne hEqE)
  have hdiscr_ne : f.discr ≠ 0 := hmon.discr_ne_zero_iff.mpr hsep
  have hneg1_ne_one : (-1 : F) ≠ 1 := Ring.neg_one_ne_one_of_char_ne_two hchar
  rw [← hsign_int]
  rcases quadraticChar_dichotomy hdiscr_ne with hq | hq <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
  · rw [hq, hs]; rfl
  · exfalso
    rw [hq, hs] at hEqF
    exact hneg1_ne_one (by simpa using hEqF.symm)
  · exfalso
    rw [hq, hs] at hEqF
    exact hneg1_ne_one (by simpa using hEqF)
  · rw [hq, hs]; rfl

/-- **Stickelberger–Swan theorem over finite fields of odd characteristic**: for any finite field
`F` with `ringChar F ≠ 2` and any nonzero polynomial `f : F[X]`,
`quadraticChar F f.discr = (-1 : ℤ) ^ f.natDegree * UniqueFactorizationMonoid.moebius f`. -/
theorem quadraticChar_discr (hchar : ringChar F ≠ 2) {f : F[X]} (hf : f ≠ 0) :
    quadraticChar F f.discr = (-1 : ℤ) ^ f.natDegree * UniqueFactorizationMonoid.moebius f := by
  by_cases hsf : Squarefree f
  · have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
    let g : F[X] := C f.leadingCoeff⁻¹ * f
    have hg_mon : g.Monic := by
      rw [Monic.def, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc]
    have hassoc : Associated f g :=
      (associated_unit_mul_left f _ ((IsUnit.mk0 _ (inv_ne_zero hlc)).map C)).symm
    have hg_sf : Squarefree g := hassoc.squarefree_iff.mp hsf
    have hdeg_eq : g.natDegree = f.natDegree := natDegree_C_mul (inv_ne_zero hlc)
    have hfg : f = C f.leadingCoeff * g := by
      simp [g, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hlc]
    have hdiscr : f.discr = (f.leadingCoeff ^ (g.natDegree - 1)) ^ 2 * g.discr := by
      conv_lhs => rw [hfg, TauCeti.discr_C_mul f.leadingCoeff hlc]
      have hexp : (g.natDegree - 1) * 2 = 2 * g.natDegree - 2 := by omega
      rw [← pow_mul, hexp]
    rw [hdiscr, map_mul, quadraticChar_sq_one' (pow_ne_zero _ hlc), one_mul,
      quadraticChar_discr_monic_squarefree hchar hg_mon hg_sf, hdeg_eq, hassoc.moebius_eq]
  · have hnsep : ¬ f.Separable := fun hsep ↦ hsf (PerfectField.separable_iff_squarefree.mp hsep)
    have hdiscr0 : f.discr = 0 := not_ne_iff.mp fun hne ↦ hnsep ((discr_ne_zero_iff hf).mp hne)
    rw [hdiscr0, quadraticChar_zero, UniqueFactorizationMonoid.moebius_of_not_squarefree hsf,
      mul_zero]

/-- Monic specialization of the Stickelberger–Swan theorem over finite fields of odd
characteristic. -/
theorem Monic.quadraticChar_discr (hchar : ringChar F ≠ 2) {f : F[X]} (hf : f.Monic) :
    quadraticChar F f.discr = (-1 : ℤ) ^ f.natDegree * UniqueFactorizationMonoid.moebius f :=
  Polynomial.quadraticChar_discr hchar hf.ne_zero

/-- Over a finite field `F`, `IsSquare f.discr` holds if and only if `f.discr = 0` or
`quadraticChar F f.discr = 1`. -/
theorem isSquare_discr_iff_eq_zero_or_quadraticChar_eq_one (f : F[X]) :
    IsSquare f.discr ↔ f.discr = 0 ∨ quadraticChar F f.discr = 1 := by
  by_cases hd : f.discr = 0
  · simp [hd]
  · simp only [hd, false_or, quadraticChar_one_iff_isSquare hd]

end StickelbergerSwan

/-! ### 3. Indicator Identity for Square Discriminant -/

section SquareDiscrIndicator

variable {F : Type*} [Field F] [Finite F]

/-- **Square-discriminant indicator identity (over `ℝ`)**: over a finite field `F` of odd
characteristic, for every nonzero polynomial `f : F[X]`,
`(if IsSquare f.discr then 1 else 0) = (1 + (-1)^deg(f) μ(f) + 1_{μ(f) = 0}) / 2`. -/
theorem indicator_isSquare_discr_eq (hchar : ringChar F ≠ 2) {f : F[X]} (hf : f ≠ 0)
    [Decidable (IsSquare f.discr)] :
    (if IsSquare f.discr then (1 : ℝ) else 0) =
      (1 + (-1 : ℝ) ^ f.natDegree * (UniqueFactorizationMonoid.moebius f : ℝ) +
        (if UniqueFactorizationMonoid.moebius f = 0 then (1 : ℝ) else 0)) / 2 := by
  classical
  have _ : Fintype F := Fintype.ofFinite F
  have hss := quadraticChar_discr hchar hf
  have hssR : (quadraticChar F f.discr : ℝ) =
      (-1 : ℝ) ^ f.natDegree * (UniqueFactorizationMonoid.moebius f : ℝ) := by
    exact_mod_cast hss
  rw [← hssR]
  by_cases hd : f.discr = 0
  · have hsf : ¬ Squarefree f := by
      intro hsf
      exact (discr_ne_zero_iff hf).mpr (PerfectField.separable_iff_squarefree.mpr hsf) hd
    have hμ0 : UniqueFactorizationMonoid.moebius f = 0 :=
      UniqueFactorizationMonoid.moebius_of_not_squarefree hsf
    simp [hd, hμ0]
  · have hμne : UniqueFactorizationMonoid.moebius f ≠ 0 := by
      rw [ne_eq, moebius_eq_zero_iff_not_squarefree, not_not]
      exact PerfectField.separable_iff_squarefree.mp ((discr_ne_zero_iff hf).mp hd)
    rw [ite_eq_right hμne]
    rcases quadraticChar_dichotomy hd with hq | hq
    · have hsq : IsSquare f.discr := (quadraticChar_one_iff_isSquare hd).mp hq
      rw [ite_eq_left hsq, hq]; norm_num
    · have hnsq : ¬ IsSquare f.discr := quadraticChar_neg_one_iff_not_isSquare.mp hq
      rw [ite_eq_right hnsq, hq]; norm_num

/-- **Square-discriminant indicator identity (over `ℚ`)**: over a finite field `F` of odd
characteristic, for every nonzero polynomial `f : F[X]`,
`(if IsSquare f.discr then 1 else 0) = (1 + (-1)^deg(f) μ(f) + 1_{μ(f) = 0}) / 2`. -/
theorem indicator_isSquare_discr_rat_eq (hchar : ringChar F ≠ 2) {f : F[X]} (hf : f ≠ 0)
    [Decidable (IsSquare f.discr)] :
    (if IsSquare f.discr then (1 : ℚ) else 0) =
      (1 + (-1 : ℚ) ^ f.natDegree * (UniqueFactorizationMonoid.moebius f : ℚ) +
        (if UniqueFactorizationMonoid.moebius f = 0 then (1 : ℚ) else 0)) / 2 := by
  classical
  have _ : Fintype F := Fintype.ofFinite F
  have hss := quadraticChar_discr hchar hf
  have hssQ : (quadraticChar F f.discr : ℚ) =
      (-1 : ℚ) ^ f.natDegree * (UniqueFactorizationMonoid.moebius f : ℚ) := by
    exact_mod_cast hss
  rw [← hssQ]
  by_cases hd : f.discr = 0
  · have hsf : ¬ Squarefree f := by
      intro hsf
      exact (discr_ne_zero_iff hf).mpr (PerfectField.separable_iff_squarefree.mpr hsf) hd
    have hμ0 : UniqueFactorizationMonoid.moebius f = 0 :=
      UniqueFactorizationMonoid.moebius_of_not_squarefree hsf
    simp [hd, hμ0]
  · have hμne : UniqueFactorizationMonoid.moebius f ≠ 0 := by
      rw [ne_eq, moebius_eq_zero_iff_not_squarefree, not_not]
      exact PerfectField.separable_iff_squarefree.mp ((discr_ne_zero_iff hf).mp hd)
    rw [ite_eq_right hμne]
    rcases quadraticChar_dichotomy hd with hq | hq
    · have hsq : IsSquare f.discr := (quadraticChar_one_iff_isSquare hd).mp hq
      rw [ite_eq_left hsq, hq]; norm_num
    · have hnsq : ¬ IsSquare f.discr := quadraticChar_neg_one_iff_not_isSquare.mp hq
      rw [ite_eq_right hnsq, hq]; norm_num

end SquareDiscrIndicator

/-! ### 4. Möbius Inversion on `F[X]` -/

section MoebiusInversionField

variable {F : Type*} [Field F]

private theorem monicAssociate_spec {f : F[X]} (hf : f ≠ 0) :
    (C f.leadingCoeff⁻¹ * f).Monic ∧ Associated f (C f.leadingCoeff⁻¹ * f) := by
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  refine ⟨?_, (associated_unit_mul_left f _ ((IsUnit.mk0 _ (inv_ne_zero hlc)).map C)).symm⟩
  rw [Monic.def, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc]

private theorem associated_pow {a b : F[X]} (h : Associated a b) (k : ℕ) :
    Associated (a ^ k) (b ^ k) := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨u ^ k, by rw [Units.val_pow_eq_pow_val, ← mul_pow]⟩

private theorem isCoprime_of_dvd_of_dvd {f g a b : F[X]} (hfg : IsCoprime f g)
    (ha : a ∣ f) (hb : b ∣ g) : IsCoprime a b := by
  obtain ⟨u, v, huv⟩ := hfg
  obtain ⟨f', rfl⟩ := ha
  obtain ⟨g', rfl⟩ := hb
  exact ⟨u * f', v * g', by
    calc u * f' * a + v * g' * b = u * (a * f') + v * (b * g') := by ring
      _ = 1 := huv⟩

private theorem injOn_mul_monicDivisors {f g : F[X]} (hfg : IsCoprime f g) :
    Set.InjOn (fun p : F[X] × F[X] ↦ p.1 * p.2) ↑(monicDivisors f ×ˢ monicDivisors g) := by
  rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ (heq : a₁ * b₁ = a₂ * b₂)
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, mem_monicDivisors_iff] at h₁ h₂
  have ha₁₂ := (isCoprime_of_dvd_of_dvd hfg h₁.1.2.2 h₂.2.2.2).dvd_of_dvd_mul_right
    (heq ▸ dvd_mul_right a₁ b₁)
  have ha₂₁ := (isCoprime_of_dvd_of_dvd hfg h₂.1.2.2 h₁.2.2.2).dvd_of_dvd_mul_right
    (heq.symm ▸ dvd_mul_right a₂ b₂)
  obtain rfl : a₁ = a₂ :=
    Polynomial.eq_of_monic_of_associated h₁.1.2.1 h₂.1.2.1 (associated_of_dvd_dvd ha₁₂ ha₂₁)
  exact Prod.ext rfl (mul_left_cancel₀ h₁.1.2.1.ne_zero heq)

private theorem monicDivisors_mul_eq_image [DecidableEq F] {f g : F[X]} (hfg : IsCoprime f g) :
    monicDivisors (f * g) = (monicDivisors f ×ˢ monicDivisors g).image (fun p ↦ p.1 * p.2) := by
  by_cases hf : f = 0; · simp [hf]
  by_cases hg : g = 0; · simp [hg]
  ext d
  simp only [mem_monicDivisors_of_ne_zero (mul_ne_zero hf hg), Finset.mem_image,
    Finset.mem_product, mem_monicDivisors_of_ne_zero hf, mem_monicDivisors_of_ne_zero hg,
    Prod.exists]
  refine ⟨fun ⟨hdm, q, hq⟩ ↦ ?_, fun ⟨a, b, ⟨⟨ham, ha⟩, ⟨hbm, hb⟩⟩, heq⟩ ↦
    heq ▸ ⟨ham.mul hbm, mul_dvd_mul ha hb⟩⟩
  let a₀ := EuclideanDomain.gcd d f
  let b₀ := EuclideanDomain.gcd d g
  have ⟨ham, ha_assoc⟩ := monicAssociate_spec
    (f := a₀) (fun h0 ↦ hdm.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1)
  have ⟨hbm, hb_assoc⟩ := monicAssociate_spec
    (f := b₀) (fun h0 ↦ hdm.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1)
  have ha_d := ha_assoc.dvd_iff_dvd_left.mp (EuclideanDomain.gcd_dvd_left d f)
  have ha_f := ha_assoc.dvd_iff_dvd_left.mp (EuclideanDomain.gcd_dvd_right d f)
  have hb_d := hb_assoc.dvd_iff_dvd_left.mp (EuclideanDomain.gcd_dvd_left d g)
  have hb_g := hb_assoc.dvd_iff_dvd_left.mp (EuclideanDomain.gcd_dvd_right d g)
  have hab_d := (isCoprime_of_dvd_of_dvd hfg ha_f hb_g).mul_dvd ha_d hb_d
  have hd_a₀b₀ : d ∣ a₀ * b₀ := by
    have hab₁ : a₀ = d * EuclideanDomain.gcdA d f + f * EuclideanDomain.gcdB d f :=
      EuclideanDomain.gcd_eq_gcd_ab d f
    have hab₂ : b₀ = d * EuclideanDomain.gcdA d g + g * EuclideanDomain.gcdB d g :=
      EuclideanDomain.gcd_eq_gcd_ab d g
    refine ⟨d * EuclideanDomain.gcdA d f * EuclideanDomain.gcdA d g +
      EuclideanDomain.gcdA d f * g * EuclideanDomain.gcdB d g +
      f * EuclideanDomain.gcdB d f * EuclideanDomain.gcdA d g +
      q * EuclideanDomain.gcdB d f * EuclideanDomain.gcdB d g, ?_⟩
    calc a₀ * b₀ = d * (d * EuclideanDomain.gcdA d f * EuclideanDomain.gcdA d g +
        EuclideanDomain.gcdA d f * g * EuclideanDomain.gcdB d g +
        f * EuclideanDomain.gcdB d f * EuclideanDomain.gcdA d g) +
        (f * g) * (EuclideanDomain.gcdB d f * EuclideanDomain.gcdB d g) := by rw [hab₁, hab₂]; ring
      _ = _ := by rw [hq]; ring
  exact ⟨_, _, ⟨⟨ham, ha_f⟩, ⟨hbm, hb_g⟩⟩, Polynomial.eq_of_monic_of_associated (ham.mul hbm) hdm
    (associated_of_dvd_dvd hab_d ((ha_assoc.mul_mul hb_assoc).dvd_iff_dvd_right.mp hd_a₀b₀))⟩

private theorem pow_injective_of_monic_irreducible {P : F[X]} (hPm : P.Monic)
    (hPi : Irreducible P) : Function.Injective (fun j : ℕ ↦ P ^ j) := fun i j hij ↦ by
  have hdeg : (P ^ i).natDegree = (P ^ j).natDegree := congrArg natDegree hij
  rw [hPm.natDegree_pow, hPm.natDegree_pow] at hdeg
  exact Nat.eq_of_mul_eq_mul_right hPi.natDegree_pos hdeg

private theorem monicDivisors_monic_irreducible_pow [DecidableEq F] {P : F[X]} (hPm : P.Monic)
    (hPi : Irreducible P) (k : ℕ) :
    monicDivisors (P ^ k) = (Finset.range (k + 1)).image (fun j ↦ P ^ j) := by
  ext g
  rw [mem_monicDivisors_of_ne_zero (pow_ne_zero k hPm.ne_zero), Finset.mem_image]
  refine ⟨fun ⟨hgm, hdvd⟩ ↦ ?_, fun ⟨j, hj, heq⟩ ↦
    heq ▸ ⟨hPm.pow j, pow_dvd_pow P (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))⟩⟩
  obtain ⟨j, _, hassoc⟩ := (dvd_prime_pow hPi.prime k).mp hdvd
  exact ⟨j, Finset.mem_range.mpr (by omega),
    Polynomial.eq_of_monic_of_associated (hPm.pow j) hgm hassoc.symm⟩

private theorem moebius_irreducible_pow {P : F[X]} (hPi : Irreducible P) (j : ℕ) :
    UniqueFactorizationMonoid.moebius (P ^ j) =
      if j = 0 then 1 else if j = 1 then -1 else 0 := by
  rcases j with _ | j
  · simp
  · rcases j with _ | j
    · simp [hPi.moebius_eq]
    · have hnsf : ¬ Squarefree (P ^ (j + 2)) := by
        intro hsf
        have hdvd : P * P ∣ P ^ (j + 2) := ⟨P ^ j, by ring⟩
        exact hPi.not_isUnit (hsf P hdvd)
      simp [UniqueFactorizationMonoid.moebius_of_not_squarefree hnsf]

/-- Fundamental Möbius divisor-sum identity on `F[X]`: for every nonzero `f : F[X]`,
`∑ d ∈ monicDivisors f, UniqueFactorizationMonoid.moebius d = if f.natDegree = 0 then 1 else 0`. -/
theorem sum_monicDivisors_moebius {f : F[X]} (hf : f ≠ 0) :
    ∑ d ∈ monicDivisors f, UniqueFactorizationMonoid.moebius d =
      if f.natDegree = 0 then 1 else 0 := by
  classical
  refine UniqueFactorizationMonoid.induction_on_coprime (P := fun q ↦
    q ≠ 0 → ∑ d ∈ monicDivisors q, UniqueFactorizationMonoid.moebius d =
      if q.natDegree = 0 then 1 else 0) f
    (fun h0 ↦ (h0 rfl).elim) ?_ ?_ ?_ hf
  · intro u hu _
    rw [monicDivisors_of_isUnit hu, Finset.sum_singleton, UniqueFactorizationMonoid.moebius_one,
      natDegree_eq_zero_of_isUnit hu, ite_eq_left rfl]
  · intro P k hPp _
    have hPi : Irreducible P := hPp.irreducible
    have ⟨hP₀m, hassoc⟩ := monicAssociate_spec hPi.ne_zero
    have hP₀i : Irreducible (C P.leadingCoeff⁻¹ * P) := hassoc.irreducible_iff.mp hPi
    rw [monicDivisors_associated (associated_pow hassoc k),
      monicDivisors_monic_irreducible_pow hP₀m hP₀i k,
      Finset.sum_image (pow_injective_of_monic_irreducible hP₀m hP₀i).injOn]
    rcases k with _ | k
    · simp
    · have hdeg_pos : 0 < (P ^ (k + 1)).natDegree := by
        rw [natDegree_pow]; exact Nat.mul_pos (Nat.succ_pos k) hPi.natDegree_pos
      rw [ite_eq_right hdeg_pos.ne']
      have h01 : ∑ j ∈ Finset.range (k + 2),
          UniqueFactorizationMonoid.moebius ((C P.leadingCoeff⁻¹ * P) ^ j) =
          ∑ j ∈ Finset.range 2,
            UniqueFactorizationMonoid.moebius ((C P.leadingCoeff⁻¹ * P) ^ j) := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hj2 ↦ ?_
        have hjge : 2 ≤ j := by simp only [Finset.mem_range] at hj2; omega
        rw [moebius_irreducible_pow hP₀i j]
        split_ifs <;> omega
      rw [h01, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
        UniqueFactorizationMonoid.moebius_one, hP₀i.moebius_eq]
      ring
  · intro a b hrel ha hb hab0
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hab0
    have hb0 : b ≠ 0 := right_ne_zero_of_mul hab0
    have hcop : IsCoprime a b := isRelPrime_iff_isCoprime.mp hrel
    rw [monicDivisors_mul_eq_image hcop, Finset.sum_image (injOn_mul_monicDivisors hcop),
      Finset.sum_product]
    have hmul_sum : ∑ d₁ ∈ monicDivisors a, ∑ d₂ ∈ monicDivisors b,
        UniqueFactorizationMonoid.moebius (d₁ * d₂) =
        (∑ d₁ ∈ monicDivisors a, UniqueFactorizationMonoid.moebius d₁) *
        (∑ d₂ ∈ monicDivisors b, UniqueFactorizationMonoid.moebius d₂) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d₁ hd₁ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
      exact (isRelPrime_iff_isCoprime.mpr (isCoprime_of_dvd_of_dvd hcop
        (mem_monicDivisors_iff.mp hd₁).2.2 (mem_monicDivisors_iff.mp hd₂).2.2)).moebius_mul
    rw [hmul_sum, ha ha0, hb hb0, natDegree_mul ha0 hb0]
    by_cases hda : a.natDegree = 0 <;> by_cases hdb : b.natDegree = 0 <;>
      simp [hda, hdb, Nat.add_eq_zero_iff]

private theorem sum_monicDivisors_sq_dvd_moebius_aux {f : F[X]} (hf : f ≠ 0) :
    ∑ d ∈ @Finset.filter F[X] (fun d ↦ d ^ 2 ∣ f) (Classical.decPred _) (monicDivisors f),
        UniqueFactorizationMonoid.moebius d =
      UniqueFactorizationMonoid.moebius f ^ 2 := by
  classical
  refine UniqueFactorizationMonoid.induction_on_coprime (P := fun q ↦
    q ≠ 0 → ∑ d ∈ (monicDivisors q).filter (fun d ↦ d ^ 2 ∣ q),
        UniqueFactorizationMonoid.moebius d = UniqueFactorizationMonoid.moebius q ^ 2) f
    (fun h0 ↦ (h0 rfl).elim) ?_ ?_ ?_ hf
  · intro u hu _
    rw [monicDivisors_of_isUnit hu, hu.moebius_eq, one_pow]
    have h1 : (1 : F[X]) ^ 2 ∣ u := by rw [one_pow]; exact one_dvd u
    rw [Finset.filter_singleton, ite_eq_left h1, Finset.sum_singleton,
      UniqueFactorizationMonoid.moebius_one]
  · intro P k hPp _
    have hPi : Irreducible P := hPp.irreducible
    have ⟨hP₀m, hassoc⟩ := monicAssociate_spec hPi.ne_zero
    have hP₀i : Irreducible (C P.leadingCoeff⁻¹ * P) := hassoc.irreducible_iff.mp hPi
    let P₀ : F[X] := C P.leadingCoeff⁻¹ * P
    have hassoc_k : Associated (P ^ k) (P₀ ^ k) := associated_pow hassoc k
    have hfilt : (monicDivisors (P ^ k)).filter (fun d ↦ d ^ 2 ∣ P ^ k) =
        (Finset.range (k / 2 + 1)).image (fun j ↦ P₀ ^ j) := by
      ext d
      simp only [Finset.mem_filter, mem_monicDivisors_of_ne_zero (pow_ne_zero k hPi.ne_zero),
        Finset.mem_image, Finset.mem_range]
      refine ⟨fun ⟨⟨hdm, hdvd⟩, hsqdvd⟩ ↦ ?_, fun ⟨j, hj, heq⟩ ↦ ?_⟩
      · have hdvd₀ : d ∣ P₀ ^ k := hassoc_k.dvd_iff_dvd_right.mp hdvd
        obtain ⟨j, _, hassoc_d⟩ := (dvd_prime_pow hP₀i.prime k).mp hdvd₀
        have hd_eq : d = P₀ ^ j := Polynomial.eq_of_monic_of_associated hdm (hP₀m.pow j) hassoc_d
        have h2j_dvd : P₀ ^ (2 * j) ∣ P₀ ^ k := by
          have : (P₀ ^ j) ^ 2 ∣ P₀ ^ k := hd_eq ▸ hassoc_k.dvd_iff_dvd_right.mp hsqdvd
          rwa [← pow_mul, mul_comm] at this
        have h2j_le : 2 * j ≤ k := (pow_dvd_pow_iff hP₀i.ne_zero hP₀i.not_isUnit).mp h2j_dvd
        exact ⟨j, by omega, hd_eq.symm⟩
      · subst heq
        have hj_le : 2 * j ≤ k := by omega
        refine ⟨⟨hP₀m.pow j, hassoc_k.dvd_iff_dvd_right.mpr (pow_dvd_pow P₀ (by omega))⟩, ?_⟩
        rw [← pow_mul, mul_comm]
        exact hassoc_k.dvd_iff_dvd_right.mpr (pow_dvd_pow P₀ hj_le)
    rw [hfilt, Finset.sum_image (pow_injective_of_monic_irreducible hP₀m hP₀i).injOn,
      hassoc_k.moebius_eq, moebius_irreducible_pow hP₀i k]
    rcases k with _ | k
    · simp
    · rcases k with _ | k
      · simp
      · have hk2 : 1 ≤ (k + 2) / 2 := by omega
        have h01 : ∑ j ∈ Finset.range ((k + 2) / 2 + 1),
            UniqueFactorizationMonoid.moebius (P₀ ^ j) =
            ∑ j ∈ Finset.range 2, UniqueFactorizationMonoid.moebius (P₀ ^ j) := by
          symm
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hj2 ↦ ?_
          have hjge : 2 ≤ j := by simp only [Finset.mem_range] at hj2; omega
          rw [moebius_irreducible_pow hP₀i j]
          split_ifs <;> omega
        rw [h01, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
          UniqueFactorizationMonoid.moebius_one, hP₀i.moebius_eq]
        simp
  · intro a b hrel ha hb hab0
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hab0
    have hb0 : b ≠ 0 := right_ne_zero_of_mul hab0
    have hcop : IsCoprime a b := isRelPrime_iff_isCoprime.mp hrel
    let Sa := (monicDivisors a).filter (fun d ↦ d ^ 2 ∣ a)
    let Sb := (monicDivisors b).filter (fun d ↦ d ^ 2 ∣ b)
    have hfilt_mul : (monicDivisors (a * b)).filter (fun d ↦ d ^ 2 ∣ a * b) =
        (Sa ×ˢ Sb).image (fun p ↦ p.1 * p.2) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Prod.exists, Sa, Sb]
      constructor
      · rintro ⟨hd_mem, hsq⟩
        rw [monicDivisors_mul_eq_image hcop, Finset.mem_image] at hd_mem
        obtain ⟨⟨d₁, d₂⟩, hp, rfl⟩ := hd_mem
        obtain ⟨hd₁, hd₂⟩ := Finset.mem_product.mp hp
        have hd₁_dvd : d₁ ∣ a := (mem_monicDivisors_iff.mp hd₁).2.2
        have hd₂_dvd : d₂ ∣ b := (mem_monicDivisors_iff.mp hd₂).2.2
        have hcop_d₁b : IsCoprime (d₁ ^ 2) b :=
          (isCoprime_of_dvd_of_dvd hcop hd₁_dvd dvd_rfl).pow_left
        have hcop_d₂a : IsCoprime (d₂ ^ 2) a :=
          (isCoprime_of_dvd_of_dvd hcop.symm hd₂_dvd dvd_rfl).pow_left
        have hd₁_sq : d₁ ^ 2 ∣ a := hcop_d₁b.dvd_of_dvd_mul_right
          (dvd_trans (by rw [mul_pow]; exact dvd_mul_right _ _) hsq)
        have hd₂_sq : d₂ ^ 2 ∣ b := hcop_d₂a.dvd_of_dvd_mul_left
          (dvd_trans (by rw [mul_pow]; exact dvd_mul_left _ _) hsq)
        exact ⟨d₁, d₂, ⟨⟨hd₁, hd₁_sq⟩, ⟨hd₂, hd₂_sq⟩⟩, rfl⟩
      · rintro ⟨d₁, d₂, ⟨⟨hd₁, hd₁_sq⟩, ⟨hd₂, hd₂_sq⟩⟩, rfl⟩
        refine ⟨?_, by rw [mul_pow]; exact mul_dvd_mul hd₁_sq hd₂_sq⟩
        rw [monicDivisors_mul_eq_image hcop]
        exact Finset.mem_image.mpr ⟨(d₁, d₂), Finset.mem_product.mpr ⟨hd₁, hd₂⟩, rfl⟩
    have hinj : Set.InjOn (fun p : F[X] × F[X] ↦ p.1 * p.2) ↑(Sa ×ˢ Sb) :=
      (injOn_mul_monicDivisors hcop).mono (by
        intro p hp
        simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter,
          Sa, Sb] at hp ⊢
        exact ⟨hp.1.1, hp.2.1⟩)
    rw [hfilt_mul, Finset.sum_image hinj, Finset.sum_product, hrel.moebius_mul, mul_pow,
      ← ha ha0, ← hb hb0, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d₁ hd₁ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
    have hd₁_dvd : d₁ ∣ a := (mem_monicDivisors_iff.mp (Finset.mem_filter.mp hd₁).1).2.2
    have hd₂_dvd : d₂ ∣ b := (mem_monicDivisors_iff.mp (Finset.mem_filter.mp hd₂).1).2.2
    exact (isRelPrime_iff_isCoprime.mpr (isCoprime_of_dvd_of_dvd hcop hd₁_dvd hd₂_dvd)).moebius_mul

/-- Square-free Möbius inversion identity on `F[X]`: for every nonzero `f : F[X]`,
`∑ d ∈ (monicDivisors f).filter (fun d ↦ d ^ 2 ∣ f), moebius d = (moebius f) ^ 2`. -/
theorem sum_monicDivisors_sq_dvd_moebius {f : F[X]} (hf : f ≠ 0)
    [DecidablePred (fun d : F[X] ↦ d ^ 2 ∣ f)] :
    ∑ d ∈ (monicDivisors f).filter (fun d ↦ d ^ 2 ∣ f),
        UniqueFactorizationMonoid.moebius d =
      UniqueFactorizationMonoid.moebius f ^ 2 := by
  convert sum_monicDivisors_sq_dvd_moebius_aux hf

/-- Square-free indicator version of Möbius inversion on `F[X]`: for every nonzero `f : F[X]`,
`∑ d ∈ (monicDivisors f).filter (fun d ↦ d ^ 2 ∣ f), moebius d = if Squarefree f then 1 else 0`. -/
theorem sum_monicDivisors_sq_dvd_moebius_eq_ite_squarefree {f : F[X]} (hf : f ≠ 0)
    [DecidablePred (fun d : F[X] ↦ d ^ 2 ∣ f)] [Decidable (Squarefree f)] :
    ∑ d ∈ (monicDivisors f).filter (fun d ↦ d ^ 2 ∣ f),
        UniqueFactorizationMonoid.moebius d =
      if Squarefree f then 1 else 0 := by
  rw [sum_monicDivisors_sq_dvd_moebius hf, moebius_sq_eq_ite_squarefree]

/-- Non-squarefree indicator via nontrivial square monic divisors: for every nonzero `f : F[X]`,
`(if ¬ Squarefree f then 1 else 0) = - ∑ d ∈ (monicDivisors f).filter (d ^ 2 ∣ f ∧ d ≠ 1), μ(d)`. -/
theorem ite_not_squarefree_eq_neg_sum_sq_dvd {f : F[X]} (hf : f ≠ 0)
    [Decidable (Squarefree f)] [DecidablePred (fun d : F[X] ↦ d ^ 2 ∣ f ∧ d ≠ 1)] :
    (if ¬ Squarefree f then (1 : ℤ) else 0) =
      - ∑ d ∈ (monicDivisors f).filter (fun d ↦ d ^ 2 ∣ f ∧ d ≠ 1),
          UniqueFactorizationMonoid.moebius d := by
  classical
  have h1_mem : (1 : F[X]) ∈ (monicDivisors f).filter (fun d ↦ d ^ 2 ∣ f) := by
    simp [mem_monicDivisors_of_ne_zero hf]
  have herase : ((monicDivisors f).filter (fun d ↦ d ^ 2 ∣ f)).erase 1 =
      (monicDivisors f).filter (fun d ↦ d ^ 2 ∣ f ∧ d ≠ 1) := by
    ext d
    simp only [Finset.mem_erase, Finset.mem_filter]
    tauto
  have hsum := sum_monicDivisors_sq_dvd_moebius_eq_ite_squarefree hf
  rw [← Finset.add_sum_erase _ _ h1_mem, herase, UniqueFactorizationMonoid.moebius_one] at hsum
  by_cases hsf : Squarefree f <;> simp [hsf] at hsum ⊢ <;> omega

end MoebiusInversionField

section MoebiusInversionFinite

variable {F : Type*} [Field F] [Finite F]

/-- Degree-sliced non-squarefree Möbius inversion over a finite field `F`: for nonzero `f : F[X]`,
`(if ¬ Squarefree f then 1 else 0)` equals the negated double sum of `μ(d)` over monic `d` of
degree `1 ≤ i ≤ f.natDegree / 2` with `d ^ 2 ∣ f`. -/
theorem ite_not_squarefree_eq_neg_sum_monicPolysOfNatDegree {f : F[X]} (hf : f ≠ 0)
    [Decidable (Squarefree f)] [DecidablePred (fun d : F[X] ↦ d ^ 2 ∣ f)] :
    (if ¬ Squarefree f then (1 : ℤ) else 0) =
      - ∑ i ∈ Finset.Icc 1 (f.natDegree / 2),
          ∑ d ∈ monicPolysOfNatDegree F i,
            if d ^ 2 ∣ f then UniqueFactorizationMonoid.moebius d else 0 := by
  classical
  rw [ite_not_squarefree_eq_neg_sum_sq_dvd hf]
  congr 1
  have hinner : ∀ i ∈ Finset.Icc 1 (f.natDegree / 2),
      ∑ d ∈ monicPolysOfNatDegree F i,
          (if d ^ 2 ∣ f then UniqueFactorizationMonoid.moebius d else 0) =
        ∑ d ∈ (monicPolysOfNatDegree F i).filter (fun d ↦ d ^ 2 ∣ f),
          UniqueFactorizationMonoid.moebius d := fun i _ ↦ (Finset.sum_filter _ _).symm
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext d
    simp only [Finset.mem_filter, mem_monicDivisors_of_ne_zero hf, Finset.mem_biUnion,
      Finset.mem_Icc, mem_monicPolysOfNatDegree]
    constructor
    · rintro ⟨⟨hdm, _⟩, hsq, hdne1⟩
      have hdeg_pos : 1 ≤ d.natDegree := by
        by_contra hlt
        have hd0 : d.natDegree = 0 := by omega
        exact hdne1 (eq_one_of_monic_natDegree_zero hdm hd0)
      have hdeg_le : d.natDegree ≤ f.natDegree / 2 := by
        have hle := Polynomial.natDegree_le_of_dvd hsq hf
        rw [hdm.natDegree_pow] at hle
        omega
      exact ⟨d.natDegree, ⟨hdeg_pos, hdeg_le⟩, ⟨hdm, rfl⟩, hsq⟩
    · rintro ⟨i, ⟨hi1, _⟩, ⟨hdm, rfl⟩, hsq⟩
      refine ⟨⟨hdm, dvd_trans (dvd_pow_self d two_ne_zero) hsq⟩, hsq, ?_⟩
      rintro rfl
      simp at hi1
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro d hdi hdj
    simp only [Finset.mem_filter, mem_monicPolysOfNatDegree] at hdi hdj
    exact hij (hdi.1.2.symm.trans hdj.1.2)

/-- Real-valued degree-sliced non-squarefree Möbius inversion over a finite field `F`. -/
theorem ite_not_squarefree_eq_neg_sum_monicPolysOfNatDegree_real {f : F[X]} (hf : f ≠ 0)
    [Decidable (Squarefree f)] [DecidablePred (fun d : F[X] ↦ d ^ 2 ∣ f)] :
    (if ¬ Squarefree f then (1 : ℝ) else 0) =
      - ∑ i ∈ Finset.Icc 1 (f.natDegree / 2),
          ∑ d ∈ monicPolysOfNatDegree F i,
            if d ^ 2 ∣ f then (UniqueFactorizationMonoid.moebius d : ℝ) else 0 := by
  have hint := congrArg (Int.cast : ℤ → ℝ)
    (ite_not_squarefree_eq_neg_sum_monicPolysOfNatDegree hf)
  simpa only [apply_ite (Int.cast : ℤ → ℝ), Int.cast_one, Int.cast_zero, Int.cast_neg,
    Int.cast_sum] using hint

end MoebiusInversionFinite

/-! ### 5. Concrete Witnesses over `ZMod 3` and `ZMod 2` -/

section Witnesses

private theorem ringChar_zmod_three_ne_two : ringChar (ZMod 3) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; decide

private theorem irreducible_X_sq_add_one_zmod_three :
    Irreducible (X ^ 2 + 1 : (ZMod 3)[X]) := by
  have hdeg : (X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) fun x hx ↦ ?_
  rw [IsRoot.def, eval_add, eval_pow, eval_X, eval_one] at hx
  fin_cases x <;> contradiction

/-- Over `ZMod 3`, `X ^ 2 + 1` is irreducible of degree `2` with `discr = -4 = 2` (nonsquare),
so both sides of Stickelberger–Swan equal `-1`. -/
theorem quadraticChar_discr_X_sq_add_one_zmod_three :
    quadraticChar (ZMod 3) (X ^ 2 + 1 : (ZMod 3)[X]).discr = -1 ∧
      (-1 : ℤ) ^ (X ^ 2 + 1 : (ZMod 3)[X]).natDegree *
        UniqueFactorizationMonoid.moebius (X ^ 2 + 1 : (ZMod 3)[X]) = -1 := by
  have hdeg : (X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
  have hss := quadraticChar_discr (F := ZMod 3) ringChar_zmod_three_ne_two (f := X ^ 2 + 1)
    irreducible_X_sq_add_one_zmod_three.ne_zero
  have hrhs : (-1 : ℤ) ^ (X ^ 2 + 1 : (ZMod 3)[X]).natDegree *
      UniqueFactorizationMonoid.moebius (X ^ 2 + 1 : (ZMod 3)[X]) = -1 := by
    rw [hdeg, irreducible_X_sq_add_one_zmod_three.moebius_eq]; norm_num
  exact ⟨hss.trans hrhs, hrhs⟩

/-- Over `ZMod 3`, `X ^ 2 - 1 = (X - 1)(X + 1)` splits into two distinct linear factors with
`discr = 4 = 1` (nonzero square), so both sides of Stickelberger–Swan equal `1`. -/
theorem quadraticChar_discr_X_sq_sub_one_zmod_three :
    quadraticChar (ZMod 3) (X ^ 2 - 1 : (ZMod 3)[X]).discr = 1 ∧
      (-1 : ℤ) ^ (X ^ 2 - 1 : (ZMod 3)[X]).natDegree *
        UniqueFactorizationMonoid.moebius (X ^ 2 - 1 : (ZMod 3)[X]) = 1 := by
  have hdeg : (X ^ 2 - 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
  have hfac : (X ^ 2 - 1 : (ZMod 3)[X]) = (X - C (1 : ZMod 3)) * (X - C (-1 : ZMod 3)) := by
    simp only [map_one, map_neg, sub_neg_eq_add]; ring
  have hcop : IsRelPrime (X - C (1 : ZMod 3)) (X - C (-1 : ZMod 3)) := by
    rw [isRelPrime_iff_isCoprime]
    refine ⟨C (1 : ZMod 3), C (2 : ZMod 3), ?_⟩
    have h3 : (3 : (ZMod 3)[X]) = 0 := by
      rw [← map_ofNat C 3, show (3 : ZMod 3) = 0 by decide, map_zero]
    calc C (1 : ZMod 3) * (X - C 1) + C (2 : ZMod 3) * (X - C (-1))
      _ = 3 * X + 1 := by
          simp only [map_one, map_neg, map_ofNat]
          ring
      _ = 1 := by rw [h3, zero_mul, zero_add]
  have hμ : UniqueFactorizationMonoid.moebius (X ^ 2 - 1 : (ZMod 3)[X]) = 1 := by
    rw [hfac, hcop.moebius_mul,
      (Polynomial.irreducible_X_sub_C (1 : ZMod 3)).moebius_eq,
      (Polynomial.irreducible_X_sub_C (-1 : ZMod 3)).moebius_eq]
    norm_num
  have hne : (X ^ 2 - 1 : (ZMod 3)[X]) ≠ 0 := by
    intro h0; have := congrArg natDegree h0; simp [hdeg] at this
  have hss := quadraticChar_discr (F := ZMod 3) ringChar_zmod_three_ne_two hne
  have hrhs : (-1 : ℤ) ^ (X ^ 2 - 1 : (ZMod 3)[X]).natDegree *
      UniqueFactorizationMonoid.moebius (X ^ 2 - 1 : (ZMod 3)[X]) = 1 := by
    rw [hdeg, hμ]; norm_num
  exact ⟨hss.trans hrhs, hrhs⟩

/-- Over `ZMod 3`, `X ^ 2` is not squarefree and has `discr = 0`, so both sides of
Stickelberger–Swan equal `0`. -/
theorem quadraticChar_discr_X_sq_zmod_three :
    quadraticChar (ZMod 3) (X ^ 2 : (ZMod 3)[X]).discr = 0 ∧
      (-1 : ℤ) ^ (X ^ 2 : (ZMod 3)[X]).natDegree *
        UniqueFactorizationMonoid.moebius (X ^ 2 : (ZMod 3)[X]) = 0 := by
  have hnsf : ¬ Squarefree (X ^ 2 : (ZMod 3)[X]) := by
    intro hsf
    exact Polynomial.irreducible_X.not_isUnit (hsf X (by rw [sq]))
  have hμ0 : UniqueFactorizationMonoid.moebius (X ^ 2 : (ZMod 3)[X]) = 0 :=
    UniqueFactorizationMonoid.moebius_of_not_squarefree hnsf
  have hne : (X ^ 2 : (ZMod 3)[X]) ≠ 0 := pow_ne_zero 2 X_ne_zero
  have hss := quadraticChar_discr (F := ZMod 3) ringChar_zmod_three_ne_two hne
  have hrhs : (-1 : ℤ) ^ (X ^ 2 : (ZMod 3)[X]).natDegree *
      UniqueFactorizationMonoid.moebius (X ^ 2 : (ZMod 3)[X]) = 0 := by
    rw [hμ0, mul_zero]
  exact ⟨hss.trans hrhs, hrhs⟩

/-- Characteristic-sharpness witness over `ZMod 2`: `X ^ 2 + X + 1` is irreducible of degree `2`
and separable, so its discriminant is nonzero and `quadraticChar (ZMod 2) discr = 1`, whereas
`(-1) ^ 2 * moebius (X ^ 2 + X + 1) = -1 ≠ 1`. Thus the hypothesis `ringChar F ≠ 2` in
`Polynomial.quadraticChar_discr` cannot be dropped. -/
theorem quadraticChar_discr_ne_stickelberger_zmod_two :
    quadraticChar (ZMod 2) (X ^ 2 + X + 1 : (ZMod 2)[X]).discr ≠
      (-1 : ℤ) ^ (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree *
        UniqueFactorizationMonoid.moebius (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  have hdeg : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
  have hirr : Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) fun x hx ↦ ?_
    rw [IsRoot.def, eval_add, eval_add, eval_pow, eval_X, eval_one] at hx
    fin_cases x <;> contradiction
  have hsep : (X ^ 2 + X + 1 : (ZMod 2)[X]).Separable :=
    PerfectField.separable_of_irreducible hirr
  have hdiscr_ne : (X ^ 2 + X + 1 : (ZMod 2)[X]).discr ≠ 0 :=
    (discr_ne_zero_iff hirr.ne_zero).mpr hsep
  have hq : quadraticChar (ZMod 2) (X ^ 2 + X + 1 : (ZMod 2)[X]).discr = 1 :=
    quadraticChar_eq_one_of_char_two (ZMod.ringChar_zmod_n 2) hdiscr_ne
  rw [hq, hdeg, hirr.moebius_eq]
  norm_num

end Witnesses

end Polynomial

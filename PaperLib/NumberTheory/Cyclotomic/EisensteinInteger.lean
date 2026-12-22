module

public import PaperLib.NumberTheory.Cyclotomic.Eisenstein.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Three
public import TauCeti.NumberTheory.NumberField.Cyclotomic.RootsOfUnity
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Three.Primary
public import TauCeti.NumberTheory.NumberField.PowerResidueSymbol.Ideal

import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.NumberTheory.NumberField.Cyclotomic.Quadratic
import TauCeti.NumberTheory.NumberField.Cyclotomic.Three.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.Three.CubicReciprocity
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm
import TauCeti.RingTheory.Frobenius.PowerResidue

/-!
# Bridges Between `EisensteinInt`, Third Cyclotomic Integers, and Cubic Residue Symbols

This module connects the quadratic-algebra carrier `EisensteinInt = QuadraticAlgebra ℤ (-1) (-1)`
(`PaperLib.NumberTheory.Cyclotomic.Eisenstein.Basic`), the ring of integers `𝓞 K` of any third
cyclotomic extension $K / \mathbb{Q}$ (`IsCyclotomicExtension {3} ℚ K`),
`TauCeti.IsPrimaryEisenstein`, and `TauCeti`'s power residue symbols `Ideal.powerResidueSymbol` /
`Ideal.powerResidueSymbolIdeal`:

1. **Euler criterion for `Ideal.powerResidueSymbol`**: connects `Ideal.powerResidueSymbol` and
   `Ideal.powerResidueSymbolIdeal` at prime ideals of a number field to existence of an $n$-th
   power modulo the prime ideal (`Ideal.powerResidueSymbol_eq_one_iff_exists_pow_sub_mem`,
   `Ideal.powerResidueSymbolIdeal_span_eq_one_iff_exists_pow_sub_mem`).
2. **Canonical equivalence `EisensteinInt ≃ₐ[ℤ] 𝓞 K` and Galois conjugation**: identifies
   `EisensteinInt` with `𝓞 K` (`eisensteinIntEquiv`), transporting norms, units, primality of inert
   rational primes $q \equiv 2 \pmod{3}$, Euclidean division, and Galois conjugation
   `conj K : 𝓞 K ≃+* 𝓞 K` (realized via `IsCyclotomicExtension.Rat.galEquivZMod 3 K`).
3. **Primary congruence and cubic reciprocity bridges**: connects `TauCeti.IsPrimaryEisenstein` to
   the symmetric $\pm 1 \pmod{3}$ primary condition, proves split/inert prime classification for
   primary primes, and extends `TauCeti.IsPrimaryEisenstein.cubic_reciprocity` to symmetric
   primary primes $\pi_1, \pi_2 \equiv \pm 1 \pmod{3}$.

All declarations are proved under standard Lean axioms.

## Main declarations

- `Ideal.powerResidueSymbol_eq_one_iff_exists_pow_sub_mem`,
  `Ideal.powerResidueSymbolIdeal_span_eq_one_iff_exists_pow_sub_mem`:
  Euler $n$-th power residue criterion for `Ideal.powerResidueSymbol` and
  `Ideal.powerResidueSymbolIdeal`.
- `IsCyclotomicExtension.Rat.Three.eisensteinIntEquiv`,
  `IsCyclotomicExtension.Rat.Three.conj`,
  `IsCyclotomicExtension.Rat.Three.eq_eisensteinIntEquiv_symm_coords`,
  `IsCyclotomicExtension.Rat.Three.intCast_dvd_iff_eisensteinIntEquiv`,
  `IsCyclotomicExtension.Rat.Three.norm_eisensteinIntEquiv`,
  `IsCyclotomicExtension.Rat.Three.mul_conj_eq_norm`,
  `IsCyclotomicExtension.Rat.Three.norm_nonneg`,
  `IsCyclotomicExtension.Rat.Three.norm_eq_zero_iff`,
  `IsCyclotomicExtension.Rat.Three.isUnit_iff_norm_eq_one`,
  `IsCyclotomicExtension.Rat.Three.isUnit_iff_mem_six_units`,
  `IsCyclotomicExtension.Rat.Three.prime_of_norm_natAbs_prime`,
  `IsCyclotomicExtension.Rat.Three.prime_natCast_of_mod_three_eq_two`,
  `IsCyclotomicExtension.Rat.Three.exists_norm_lt_div_mod`:
  canonical `EisensteinInt ≃ₐ[ℤ] 𝓞 K` isomorphism, Galois conjugation, norm/unit/primality
  criteria, and Euclidean division.
- `IsCyclotomicExtension.Rat.Three.isPrimaryEisenstein_iff_dvd_add_one`,
  `IsCyclotomicExtension.Rat.Three.isPrimaryEisenstein_neg_iff_dvd_sub_one`,
  `IsCyclotomicExtension.Rat.Three.isPrimaryEisenstein_or_neg_iff`,
  `IsCyclotomicExtension.Rat.Three.isPrimaryEisenstein_mul_or_neg`,
  `IsCyclotomicExtension.Rat.Three.isPrimaryEisenstein_conj_iff`,
  `IsCyclotomicExtension.Rat.Three.eq_of_associated_of_isPrimaryEisenstein`,
  `IsCyclotomicExtension.Rat.Three.absNorm_span_singleton_coprime_three_of_prime`,
  `IsCyclotomicExtension.Rat.Three.split_or_inert_of_prime_isPrimaryEisenstein`,
  `IsCyclotomicExtension.Rat.Three.powerResidueSymbolIdeal_mem_roots`,
  `IsCyclotomicExtension.Rat.Three.cubic_reciprocity_of_isPrimaryEisenstein_or_neg`:
  bridges over `TauCeti.IsPrimaryEisenstein` and `TauCeti.IsPrimaryEisenstein.cubic_reciprocity`.

## References

- K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed., Springer,
  1990, Chapter 9, §§1–3.
- D. A. Cox, *Primes of the Form $x^2 + ny^2$*, 2nd ed., Wiley, 2013, Chapter 1, §4.
* Matias C. Relyea, *The Quadratic and Cubic Characters of 2*, arXiv:2410.21646 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open NumberField

namespace Ideal

section EulerCriterion

variable {K : Type*} [Field K] [NumberField K]

/-- Euler's criterion for `Ideal.powerResidueSymbol`: when `N P` is coprime to `n` and `α ∉ P`,
the `n`-th power residue symbol `(α / P)_n` equals `1` if and only if `α` is an `n`-th power
modulo `P`. -/
theorem powerResidueSymbol_eq_one_iff_exists_pow_sub_mem {P : Ideal (𝓞 K)} [P.IsMaximal]
    [Finite (𝓞 K ⧸ P)] {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity (𝓞 K) n]
    (hP : (absNorm P).Coprime n) {α : 𝓞 K} (hα : α ∉ P) :
    powerResidueSymbol P n (Quotient.mk P α) = 1 ↔ ∃ x : 𝓞 K, x ^ n - α ∈ P := by
  have hdvd : n ∣ Nat.card (𝓞 K ⧸ P) - 1 := by
    rw [← absNorm_eq_natCard]; exact NumberField.dvd_absNorm_sub_one hP
  rw [powerResidueSymbol_eq_iff hP (one_pow n), map_one, absNorm_eq_natCard, eq_comm,
    ← sub_eq_zero, ← map_one (Quotient.mk P), ← map_pow, ← map_sub, Quotient.eq_zero_iff_mem,
    ← exists_pow_eq_mk_iff_pow_sub_one_mem hdvd hα]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective b
    exact ⟨x, by rw [← Quotient.eq_zero_iff_mem, map_sub, map_pow, hb, sub_self]⟩
  · rintro ⟨x, hx⟩
    exact ⟨Quotient.mk P x, by
      rw [← sub_eq_zero, ← map_pow, ← map_sub, Quotient.eq_zero_iff_mem]; exact hx⟩

/-- Principal-ideal form of `Ideal.powerResidueSymbol_eq_one_iff_exists_pow_sub_mem`: for a prime
`π ∈ 𝓞 K` with `(N(π)).Coprime n` and `π ∤ α`, `powerResidueSymbolIdeal (span {π}) n (mk α) = 1`
if and only if `π ∣ x ^ n - α` for some `x : 𝓞 K`. -/
theorem powerResidueSymbolIdeal_span_eq_one_iff_exists_pow_sub_mem {n : ℕ} [NeZero n]
    [HasEnoughRootsOfUnity (𝓞 K) n] {π : 𝓞 K} (hπ : Prime π)
    (hcop : (absNorm (span {π})).Coprime n) {α : 𝓞 K} (hα : ¬(π ∣ α)) :
    powerResidueSymbolIdeal (span {π}) n (Quotient.mk (span {π}) α) = 1 ↔
      ∃ x : 𝓞 K, π ∣ x ^ n - α := by
  have _ : (span {π}).IsPrime := (span_singleton_prime hπ.ne_zero).mpr hπ
  have _ : (span {π}).IsMaximal :=
    Ring.DimensionLEOne.maximalOfPrime (span_singleton_eq_bot.not.mpr hπ.ne_zero) inferInstance
  have hpos : 0 < Nat.card (𝓞 K ⧸ span {π}) := by
    rw [← absNorm_eq_natCard]
    exact Nat.pos_of_ne_zero
      (absNorm_eq_zero_iff.not.mpr (span_singleton_eq_bot.not.mpr hπ.ne_zero))
  have _ : Finite (𝓞 K ⧸ span {π}) := Nat.finite_of_card_ne_zero hpos.ne'
  rw [powerResidueSymbolIdeal_of_isMaximal,
    powerResidueSymbol_eq_one_iff_exists_pow_sub_mem hcop (by rwa [mem_span_singleton])]
  simp only [mem_span_singleton]

end EulerCriterion

end Ideal

namespace IsCyclotomicExtension.Rat.Three

private lemma toInteger_mul_self {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ 3) :
    hζ.toInteger * hζ.toInteger = (-1 : ℤ) • 1 + (-1 : ℤ) • hζ.toInteger := by
  have h := eta_sq hζ; rw [coe_eta] at h
  simp only [zsmul_one, neg_smul, one_zsmul, Int.cast_one]
  linear_combination h

/-- Intrinsic Galois conjugation on `𝓞 K`, induced by `-1 ∈ (ZMod 3)ˣ ≃ Gal(K/ℚ)`. -/
noncomputable def conj (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {3} ℚ K] : 𝓞 K ≃+* 𝓞 K :=
  MulSemiringAction.toRingEquiv Gal(K/ℚ) (𝓞 K)
    ((IsCyclotomicExtension.Rat.galEquivZMod 3 K).symm (-1))

/-- Untagged definition lemma for `conj`. -/
theorem conj_def (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K] :
    conj K = MulSemiringAction.toRingEquiv Gal(K/ℚ) (𝓞 K)
      ((IsCyclotomicExtension.Rat.galEquivZMod 3 K).symm (-1)) := by
  unfold conj; rfl

section EquivAndConj

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

/-- Canonical `ℤ`-algebra isomorphism `EisensteinInt ≃ₐ[ℤ] 𝓞 K` sending
`QuadraticAlgebra.omega` to `hζ.toInteger`. -/
noncomputable def eisensteinIntEquiv {ζ : K} (hζ : IsPrimitiveRoot ζ 3) : EisensteinInt ≃ₐ[ℤ] 𝓞 K :=
  let φ : EisensteinInt →ₐ[ℤ] 𝓞 K := QuadraticAlgebra.lift ⟨hζ.toInteger, toInteger_mul_self hζ⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
    · have hsub : φ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      change ((x - y).re : ℤ) • (1 : 𝓞 K) + ((x - y).im : ℤ) • hζ.toInteger = 0 at hsub
      simp only [zsmul_eq_mul, mul_one] at hsub
      have hdvd (m : ℤ) : (m : 𝓞 K) ∣ (((x - y).re : ℤ) : 𝓞 K) + ((x - y).im : ℤ) * hζ.toInteger :=
        hsub ▸ dvd_zero _
      have h0 : ∀ m : ℤ, m ∣ (x - y).re ∧ m ∣ (x - y).im := fun m ↦
        (hζ.intCast_dvd_intCast_add_intCast_mul_toInteger_iff (by decide)).mp (hdvd m)
      have hx_eq : x - y = 0 := by
        ext
        · exact zero_dvd_iff.mp (h0 0).1
        · exact zero_dvd_iff.mp (h0 0).2
      exact sub_eq_zero.mp hx_eq
    · obtain ⟨a, b, rfl⟩ := hζ.exists_intCast_add_intCast_mul_toInteger_eq (by decide) y
      refine ⟨⟨a, b⟩, ?_⟩
      change (a : ℤ) • (1 : 𝓞 K) + b • hζ.toInteger = (a : 𝓞 K) + b * hζ.toInteger
      simp [zsmul_eq_mul]
  AlgEquiv.ofBijective φ hbij

/-- Pointwise coordinate expansion of `eisensteinIntEquiv`. -/
theorem eisensteinIntEquiv_apply {ζ : K} (hζ : IsPrimitiveRoot ζ 3) (z : EisensteinInt) :
    eisensteinIntEquiv hζ z = (z.re : 𝓞 K) + z.im * hζ.toInteger := by
  change (z.re : ℤ) • (1 : 𝓞 K) + z.im • hζ.toInteger = _
  simp [zsmul_eq_mul]

/-- Unapplied definitional equation for `eisensteinIntEquiv`. -/
theorem eisensteinIntEquiv_def {ζ : K} (hζ : IsPrimitiveRoot ζ 3) :
    ⇑(eisensteinIntEquiv hζ) = fun z : EisensteinInt ↦ (z.re : 𝓞 K) + z.im * hζ.toInteger :=
  funext (eisensteinIntEquiv_apply hζ)

@[simp]
theorem eisensteinIntEquiv_mk {ζ : K} (hζ : IsPrimitiveRoot ζ 3) (a b : ℤ) :
    eisensteinIntEquiv hζ ⟨a, b⟩ = (a : 𝓞 K) + b * hζ.toInteger :=
  eisensteinIntEquiv_apply hζ ⟨a, b⟩

@[simp]
theorem eisensteinIntEquiv_omega {ζ : K} (hζ : IsPrimitiveRoot ζ 3) :
    eisensteinIntEquiv hζ QuadraticAlgebra.omega = hζ.toInteger := by
  rw [show (QuadraticAlgebra.omega : EisensteinInt) = ⟨0, 1⟩ from rfl, eisensteinIntEquiv_mk]
  simp

@[simp]
theorem eisensteinIntEquiv_symm_toInteger {ζ : K} (hζ : IsPrimitiveRoot ζ 3) :
    (eisensteinIntEquiv hζ).symm hζ.toInteger = QuadraticAlgebra.omega :=
  (AlgEquiv.symm_apply_eq _).mpr (eisensteinIntEquiv_omega hζ).symm

/-- Inverse evaluation of `eisensteinIntEquiv` on `(a : 𝓞 K) + b * hζ.toInteger`. -/
theorem eisensteinIntEquiv_symm_add_mul {ζ : K} (hζ : IsPrimitiveRoot ζ 3) (a b : ℤ) :
    (eisensteinIntEquiv hζ).symm ((a : 𝓞 K) + b * hζ.toInteger) = ⟨a, b⟩ := by
  rw [← eisensteinIntEquiv_mk hζ a b, AlgEquiv.symm_apply_apply]

/-- Coordinate recovery `x = a + b ω` via `(eisensteinIntEquiv hζ).symm`. -/
theorem eq_eisensteinIntEquiv_symm_coords {ζ : K} (hζ : IsPrimitiveRoot ζ 3) (x : 𝓞 K) :
    x = (((eisensteinIntEquiv hζ).symm x).re : 𝓞 K) +
      ((eisensteinIntEquiv hζ).symm x).im * hζ.toInteger := by
  conv_lhs => rw [← (eisensteinIntEquiv hζ).apply_symm_apply x]
  exact eisensteinIntEquiv_apply hζ _

/-- A rational integer `m` divides `x ∈ 𝓞 K` if and only if `m` divides both coordinates of
`(eisensteinIntEquiv hζ).symm x`. -/
theorem intCast_dvd_iff_eisensteinIntEquiv {ζ : K} (hζ : IsPrimitiveRoot ζ 3) (m : ℤ)
    (x : 𝓞 K) :
    (m : 𝓞 K) ∣ x ↔
      m ∣ ((eisensteinIntEquiv hζ).symm x).re ∧ m ∣ ((eisensteinIntEquiv hζ).symm x).im := by
  conv_lhs => rw [eq_eisensteinIntEquiv_symm_coords hζ x]
  exact hζ.intCast_dvd_intCast_add_intCast_mul_toInteger_iff (by decide)

/-- The isomorphism `eisensteinIntEquiv hζ` identifies `Algebra.norm ℤ` with
`EisensteinInt.eisensteinNorm`. -/
@[simp]
theorem norm_eisensteinIntEquiv {ζ : K} (hζ : IsPrimitiveRoot ζ 3) (z : EisensteinInt) :
    Algebra.norm ℤ (eisensteinIntEquiv hζ z) = z.eisensteinNorm := by
  rcases z with ⟨a, b⟩
  rw [eisensteinIntEquiv_mk, hζ.norm_intCast_add_intCast_mul_toInteger_of_three,
    EisensteinInt.eisensteinNorm_def]

/-- Norm recovery `((eisensteinIntEquiv hζ).symm x).eisensteinNorm = Algebra.norm ℤ x`. -/
@[simp]
theorem eisensteinNorm_eisensteinIntEquiv_symm {ζ : K} (hζ : IsPrimitiveRoot ζ 3) (x : 𝓞 K) :
    ((eisensteinIntEquiv hζ).symm x).eisensteinNorm = Algebra.norm ℤ x := by
  rw [← norm_eisensteinIntEquiv hζ, AlgEquiv.apply_symm_apply]

/-- `conj K` sends any primitive cube root of unity `ω = hζ.toInteger` to `ω ^ 2 = -1 - ω`. -/
@[simp]
theorem conj_toInteger {ζ : K} (hζ : IsPrimitiveRoot ζ 3) :
    conj K hζ.toInteger = hζ.toInteger ^ 2 := by
  rw [conj_def, MulSemiringAction.toRingEquiv_apply_apply,
    IsCyclotomicExtension.Rat.galEquivZMod_smul_of_pow_eq 3 K _ hζ.toInteger_cube_eq_one,
    MulEquiv.apply_symm_apply]
  rfl

/-- `eisensteinIntEquiv hζ` intertwines `star` on `EisensteinInt` with `conj K` on `𝓞 K`. -/
@[simp]
theorem eisensteinIntEquiv_symm_conj {ζ : K} (hζ : IsPrimitiveRoot ζ 3) (x : 𝓞 K) :
    (eisensteinIntEquiv hζ).symm (conj K x) = star ((eisensteinIntEquiv hζ).symm x) := by
  conv_lhs => rw [eq_eisensteinIntEquiv_symm_coords hζ x]
  rw [map_add, map_mul, map_intCast, map_intCast, conj_toInteger hζ]
  have hsq : hζ.toInteger ^ 2 = (-1 : ℤ) + (-1 : ℤ) * hζ.toInteger := by
    have h := eta_sq hζ; rw [coe_eta] at h; push_cast; linear_combination h
  rw [hsq]
  have hrhs : (((eisensteinIntEquiv hζ).symm x).re : 𝓞 K) +
      ((eisensteinIntEquiv hζ).symm x).im * ((-1 : ℤ) + (-1 : ℤ) * hζ.toInteger) =
      ((((eisensteinIntEquiv hζ).symm x).re - ((eisensteinIntEquiv hζ).symm x).im : ℤ) : 𝓞 K) +
        ((-((eisensteinIntEquiv hζ).symm x).im : ℤ) : 𝓞 K) * hζ.toInteger := by
    push_cast; ring
  rw [hrhs, eisensteinIntEquiv_symm_add_mul]
  exact (EisensteinInt.star_mk_eisenstein _ _).symm

/-- `conj K` is an involution on `𝓞 K`. -/
@[simp]
theorem conj_conj (x : 𝓞 K) : conj K (conj K x) = x := by
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  apply (eisensteinIntEquiv hζ).symm.injective
  simp

/-- `conj K` fixes rational integers in `𝓞 K`. -/
theorem conj_intCast (a : ℤ) : conj K (a : 𝓞 K) = a := map_intCast (conj K) a

/-- `conj K` fixes natural numbers in `𝓞 K`. -/
theorem conj_natCast (n : ℕ) : conj K (n : 𝓞 K) = n := map_natCast (conj K) n

/-- Product with the Galois conjugate yields the algebraic norm:
`x * conj K x = Algebra.norm ℤ x`. -/
theorem mul_conj_eq_norm (x : 𝓞 K) : x * conj K x = (Algebra.norm ℤ x : 𝓞 K) := by
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  apply (eisensteinIntEquiv hζ).symm.injective
  rw [map_mul, eisensteinIntEquiv_symm_conj hζ, map_intCast,
    ← eisensteinNorm_eisensteinIntEquiv_symm hζ x, EisensteinInt.eisensteinNorm_eq_norm,
    ← QuadraticAlgebra.algebraMap_norm_eq_mul_star, Algebra.algebraMap_eq_smul_one, zsmul_one]

/-- Galois conjugation preserves the `ℤ`-norm on `𝓞 K`. -/
@[simp]
theorem norm_conj (x : 𝓞 K) : Algebra.norm ℤ (conj K x) = Algebra.norm ℤ x := by
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  rw [← eisensteinNorm_eisensteinIntEquiv_symm hζ, eisensteinIntEquiv_symm_conj hζ,
    PaperLib.EisensteinInt.eisensteinNorm_star, eisensteinNorm_eisensteinIntEquiv_symm hζ]

/-- Negation preserves the `ℤ`-norm on `𝓞 K`. -/
@[simp]
theorem norm_neg (x : 𝓞 K) : Algebra.norm ℤ (-x) = Algebra.norm ℤ x := by
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  rw [← eisensteinNorm_eisensteinIntEquiv_symm hζ, map_neg,
    PaperLib.EisensteinInt.eisensteinNorm_neg, eisensteinNorm_eisensteinIntEquiv_symm hζ]

/-- Every element of `𝓞 K` has nonnegative `ℤ`-norm. -/
theorem norm_nonneg (x : 𝓞 K) : 0 ≤ Algebra.norm ℤ x := by
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  rw [← eisensteinNorm_eisensteinIntEquiv_symm hζ]
  exact EisensteinInt.eisensteinNorm_nonneg _

/-- The `ℤ`-norm of `x ∈ 𝓞 K` vanishes if and only if `x = 0`. -/
theorem norm_eq_zero_iff (x : 𝓞 K) : Algebra.norm ℤ x = 0 ↔ x = 0 := by
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  rw [← eisensteinNorm_eisensteinIntEquiv_symm hζ, EisensteinInt.eisensteinNorm_eq_zero_iff]
  exact ⟨fun hx ↦ (eisensteinIntEquiv hζ).symm.injective (hx.trans (map_zero _).symm),
    fun hx ↦ by rw [hx, map_zero]⟩

private lemma isUnit_algEquiv_iff {A B R : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) (x : A) : IsUnit (e x) ↔ IsUnit x :=
  ⟨fun hx ↦ by simpa using hx.map e.symm, fun hx ↦ hx.map e⟩

/-- An element of `𝓞 K` is a unit if and only if its `ℤ`-norm equals `1`. -/
theorem isUnit_iff_norm_eq_one (x : 𝓞 K) : IsUnit x ↔ Algebra.norm ℤ x = 1 := by
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  rw [← isUnit_algEquiv_iff (eisensteinIntEquiv hζ).symm x,
    PaperLib.EisensteinInt.isUnit_iff_eisensteinNorm_eq_one, eisensteinNorm_eisensteinIntEquiv_symm]

/-- Explicit classification of the six units `{±1, ±ω, ±ω²}` of `𝓞 K`. -/
theorem isUnit_iff_mem_six_units {ζ : K} (hζ : IsPrimitiveRoot ζ 3) (x : 𝓞 K) :
    IsUnit x ↔
      x ∈ ({1, -1, hζ.toInteger, -hζ.toInteger, hζ.toInteger ^ 2, -hζ.toInteger ^ 2} :
        Set (𝓞 K)) := by
  have heq_neg_sq : 1 + hζ.toInteger = -(hζ.toInteger ^ 2) := by
    have h := eta_sq hζ; rw [coe_eta] at h; linear_combination h
  have heq_sq : -(1 + hζ.toInteger) = hζ.toInteger ^ 2 := by linear_combination -heq_neg_sq
  rw [← isUnit_algEquiv_iff (eisensteinIntEquiv hζ).symm x,
    PaperLib.EisensteinInt.isUnit_iff_mem_six_roots]
  simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | h | h | h | h | h)
    · left; simpa using congrArg (eisensteinIntEquiv hζ) h
    · right; left; simpa using congrArg (eisensteinIntEquiv hζ) h
    · right; right; left; simpa using congrArg (eisensteinIntEquiv hζ) h
    · right; right; right; left; simpa using congrArg (eisensteinIntEquiv hζ) h
    · right; right; right; right; right
      have h' := congrArg (eisensteinIntEquiv hζ) h
      simp only [AlgEquiv.apply_symm_apply, map_add, map_one, eisensteinIntEquiv_omega] at h'
      exact h'.trans heq_neg_sq
    · right; right; right; right; left
      have h' := congrArg (eisensteinIntEquiv hζ) h
      simp only [AlgEquiv.apply_symm_apply, map_neg, map_add, map_one,
        eisensteinIntEquiv_omega] at h'
      exact h'.trans heq_sq
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · left; simp
    · right; left; simp
    · right; right; left; simp
    · right; right; right; left; simp
    · right; right; right; right; right; rw [← heq_sq]; simp
    · right; right; right; right; left; rw [← neg_neg (hζ.toInteger ^ 2), ← heq_neg_sq]; simp

/-- An element of `𝓞 K` whose norm has prime absolute value is prime in `𝓞 K`. -/
theorem prime_of_norm_natAbs_prime {x : 𝓞 K} (hp : (Algebra.norm ℤ x).natAbs.Prime) : Prime x := by
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  have hnorm : ((eisensteinIntEquiv hζ).symm x).eisensteinNorm =
      ((Algebra.norm ℤ x).natAbs : ℤ) := by
    rw [eisensteinNorm_eisensteinIntEquiv_symm, Int.natAbs_of_nonneg (norm_nonneg x)]
  exact (MulEquiv.prime_iff (eisensteinIntEquiv hζ).symm.toMulEquiv).mp
    (PaperLib.EisensteinInt.prime_of_eisensteinNorm_eq_prime hp hnorm)

/-- Every rational prime `q ≡ 2 (mod 3)` remains prime in `𝓞 K`. -/
theorem prime_natCast_of_mod_three_eq_two {q : ℕ} (hq : q.Prime) (hq3 : q % 3 = 2) :
    Prime (q : 𝓞 K) := by
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  have hcast : ((eisensteinIntEquiv hζ).symm (q : 𝓞 K)) = (q : EisensteinInt) :=
    map_natCast (eisensteinIntEquiv hζ).symm q
  exact (MulEquiv.prime_iff (eisensteinIntEquiv hζ).symm.toMulEquiv).mp
    (hcast ▸ PaperLib.EisensteinInt.prime_of_mod_three_eq_two hq hq3)

/-- Norm-Euclidean division in `𝓞 K` transported from `EisensteinInt`. -/
theorem exists_norm_lt_div_mod (x : 𝓞 K) {y : 𝓞 K} (hy : y ≠ 0) :
    ∃ q r : 𝓞 K, x = y * q + r ∧ Algebra.norm ℤ r < Algebra.norm ℤ y := by
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  set eqv := eisensteinIntEquiv hζ
  set q₀ := PaperLib.EisensteinInt.eisensteinDiv (eqv.symm x) (eqv.symm y)
  set r₀ := PaperLib.EisensteinInt.eisensteinMod (eqv.symm x) (eqv.symm y)
  refine ⟨eqv q₀, eqv r₀, ?_, ?_⟩
  · have h := congrArg eqv (PaperLib.EisensteinInt.mul_eisensteinDiv_add_eisensteinMod
      (eqv.symm x) (eqv.symm y))
    simp only [map_add, map_mul, AlgEquiv.apply_symm_apply] at h
    exact h.symm
  · rw [norm_eisensteinIntEquiv, ← eisensteinNorm_eisensteinIntEquiv_symm hζ y]
    exact PaperLib.EisensteinInt.eisensteinNorm_eisensteinMod_lt (eqv.symm x)
      (by simpa [eqv] using hy)

end EquivAndConj

section PrimaryModuloThree

variable {K : Type*} [Field K]

/-- Equivalence between `TauCeti.IsPrimaryEisenstein x` (`3 ∣ x - 2`) and Ireland–Rosen's
congruence `3 ∣ x + 1` (`x ≡ -1 (mod 3)`). -/
theorem isPrimaryEisenstein_iff_dvd_add_one (x : 𝓞 K) :
    TauCeti.IsPrimaryEisenstein x ↔ (3 : 𝓞 K) ∣ x + 1 := by
  rw [TauCeti.isPrimaryEisenstein_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k + 1, by linear_combination hk⟩,
    fun ⟨k, hk⟩ ↦ ⟨k - 1, by linear_combination hk⟩⟩

/-- Negation equivalence: `TauCeti.IsPrimaryEisenstein (-x) ↔ (3 : 𝓞 K) ∣ x - 1`. -/
theorem isPrimaryEisenstein_neg_iff_dvd_sub_one (x : 𝓞 K) :
    TauCeti.IsPrimaryEisenstein (-x) ↔ (3 : 𝓞 K) ∣ x - 1 := by
  rw [TauCeti.isPrimaryEisenstein_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨-(k + 1), by linear_combination -hk⟩,
    fun ⟨k, hk⟩ ↦ ⟨-(k + 1), by linear_combination -hk⟩⟩

/-- Symmetric primary condition `π ≡ ±1 (mod 3)` expressed via `TauCeti.IsPrimaryEisenstein`. -/
theorem isPrimaryEisenstein_or_neg_iff (x : 𝓞 K) :
    (TauCeti.IsPrimaryEisenstein x ∨ TauCeti.IsPrimaryEisenstein (-x)) ↔
      (3 : 𝓞 K) ∣ x - 1 ∨ (3 : 𝓞 K) ∣ x + 1 := by
  rw [isPrimaryEisenstein_iff_dvd_add_one, isPrimaryEisenstein_neg_iff_dvd_sub_one, or_comm]

/-- Symmetric primary elements (`IsPrimaryEisenstein x ∨ IsPrimaryEisenstein (-x)`) are closed
under multiplication. -/
theorem isPrimaryEisenstein_mul_or_neg {x y : 𝓞 K}
    (hx : TauCeti.IsPrimaryEisenstein x ∨ TauCeti.IsPrimaryEisenstein (-x))
    (hy : TauCeti.IsPrimaryEisenstein y ∨ TauCeti.IsPrimaryEisenstein (-y)) :
    TauCeti.IsPrimaryEisenstein (x * y) ∨ TauCeti.IsPrimaryEisenstein (-(x * y)) := by
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact Or.inr (hx.neg_mul hy)
  · exact Or.inl (by simpa using hx.neg_mul hy)
  · exact Or.inl (by simpa using hx.neg_mul hy)
  · exact Or.inr (by simpa using hx.neg_mul hy)

end PrimaryModuloThree

section PrimaryAndReciprocityBridges

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

/-- Galois conjugation preserves `TauCeti.IsPrimaryEisenstein`. -/
theorem isPrimaryEisenstein_conj_iff (x : 𝓞 K) :
    TauCeti.IsPrimaryEisenstein (conj K x) ↔ TauCeti.IsPrimaryEisenstein x := by
  have h_fwd (y : 𝓞 K) (hy : TauCeti.IsPrimaryEisenstein y) :
      TauCeti.IsPrimaryEisenstein (conj K y) := by
    obtain ⟨q, hq⟩ := TauCeti.isPrimaryEisenstein_iff.mp hy
    refine TauCeti.isPrimaryEisenstein_iff.mpr ⟨conj K q, ?_⟩
    have hm := congrArg (conj K) hq
    simpa [map_ofNat] using hm
  exact ⟨fun h ↦ by simpa using h_fwd (conj K x) h, h_fwd x⟩

/-- Associated elements of `𝓞 K` satisfying `TauCeti.IsPrimaryEisenstein` are equal. -/
theorem eq_of_associated_of_isPrimaryEisenstein {x y : 𝓞 K} (hassoc : Associated x y)
    (hx : TauCeti.IsPrimaryEisenstein x) (hy : TauCeti.IsPrimaryEisenstein y) : x = y := by
  obtain ⟨u, rfl⟩ := hassoc
  have hu : u = 1 := TauCeti.isOneModThree_unit_iff.mp <| TauCeti.isOneModThree_iff.mpr <|
    hx.three_dvd_sub_one_of_mul (by simpa [mul_comm] using hy)
  rw [hu, Units.val_one, mul_one]

/-- Every prime `π ∈ 𝓞 K` of `ℤ`-norm distinct from `3` generates an ideal of norm coprime to
`3`. -/
theorem absNorm_span_singleton_coprime_three_of_prime {π : 𝓞 K} (hπ : Prime π)
    (hN : Algebra.norm ℤ π ≠ 3) : (Ideal.absNorm (Ideal.span {π})).Coprime 3 := by
  obtain ⟨ρ, ⟨hassoc, hρ⟩, -⟩ := hπ.existsUnique_associated_isPrimaryEisenstein hN
  rw [Ideal.span_singleton_eq_span_singleton.mpr hassoc]
  exact hρ.absNorm_span_singleton_coprime_three

/-- Every prime `π ∈ 𝓞 K` satisfying `TauCeti.IsPrimaryEisenstein π` is either a split prime of
rational prime norm `p ≡ 1 (mod 3)` or an inert rational prime `π = q` with `q ≡ 2 (mod 3)` and
`|N(π)| = q ^ 2`. -/
theorem split_or_inert_of_prime_isPrimaryEisenstein {π : 𝓞 K} (hπ : Prime π)
    (hprim : TauCeti.IsPrimaryEisenstein π) :
    ((Algebra.norm ℤ π).natAbs.Prime ∧ (Algebra.norm ℤ π).natAbs % 3 = 1) ∨
      ∃ q : ℕ, q.Prime ∧ q % 3 = 2 ∧ π = (q : 𝓞 K) ∧ (Algebra.norm ℤ π).natAbs = q ^ 2 := by
  have := IsCyclotomicExtension.Rat.three_pid K
  let P : Ideal (𝓞 K) := Ideal.span ({π} : Set (𝓞 K))
  have _ : P.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hπ.irreducible
  obtain ⟨q, n, hn0, hqP, hq, hPnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  rw [Ideal.absNorm_span_singleton] at hPnorm; rw [Ideal.mem_span_singleton] at hqP
  have hcop : (Ideal.absNorm P).Coprime 3 := hprim.absNorm_span_singleton_coprime_three
  have hdvd3 : 3 ∣ Ideal.absNorm P - 1 := NumberField.dvd_absNorm_sub_one hcop
  rw [Ideal.absNorm_span_singleton, hPnorm] at hdvd3
  have hq_ne3 : q ≠ 3 := by
    rintro rfl
    have h3 : 3 ∣ Ideal.absNorm P := by
      rw [Ideal.absNorm_span_singleton, hPnorm]
      exact dvd_pow_self 3 hn0.ne'
    have h1 := Nat.dvd_gcd h3 dvd_rfl
    rw [hcop.gcd_eq_one] at h1
    omega
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  have hnorm_q : Algebra.norm ℤ (q : 𝓞 K) = (q : ℤ) ^ 2 := by
    rw [show (q : 𝓞 K) = ((q : ℤ) : 𝓞 K) + (0 : ℤ) * hζ.toInteger by simp,
      hζ.norm_intCast_add_intCast_mul_toInteger_of_three]
    ring
  have hn12 : n = 1 ∨ n = 2 := by
    obtain ⟨c, hc⟩ := hqP
    have hmul : q ^ 2 = (Algebra.norm ℤ π).natAbs * (Algebra.norm ℤ c).natAbs := by
      simpa [Int.natAbs_pow, Int.natAbs_mul] using
        congrArg Int.natAbs (show (q : ℤ) ^ 2 = Algebra.norm ℤ π * Algebra.norm ℤ c by
          rw [← hnorm_q, hc, map_mul])
    rw [hPnorm] at hmul
    have hle : n ≤ 2 := (Nat.pow_le_pow_iff_right hq.one_lt).mp
      (Nat.le_of_dvd (pow_pos hq.pos 2) ⟨_, hmul⟩)
    omega
  rcases hn12 with rfl | rfl
  · left; rw [pow_one] at hPnorm hdvd3; have := hq.two_le; exact ⟨hPnorm ▸ hq, by omega⟩
  · right; obtain ⟨u, hu⟩ := hqP; clear hdvd3
    have hu_unit : IsUnit u := by
      rw [isUnit_iff_norm_eq_one]
      have hnormπ : Algebra.norm ℤ π = (q : ℤ) ^ 2 := by
        rw [← Int.natAbs_of_nonneg (norm_nonneg π), hPnorm, Nat.cast_pow]
      rw [hu, map_mul, hnormπ] at hnorm_q
      have : (0 : ℤ) < (q : ℤ) ^ 2 := pow_pos (Nat.cast_pos.mpr hq.pos) 2; nlinarith
    have hassoc : Associated π (q : 𝓞 K) := ⟨hu_unit.unit, hu.symm⟩
    have hq_mod : q % 3 = 2 := by
      have := hq.two_le; by_contra hnot2
      rcases (by omega : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2) with h0 | hq1 | h2
      · rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero h0) with h31 | h3q
        · omega
        · exact hq_ne3 h3q.symm
      · have : Fact q.Prime := ⟨hq⟩
        have hdvd_card : 3 ∣ Fintype.card (ZMod q)ˣ := by
          rw [ZMod.card_units_eq_totient, Nat.totient_prime hq]; omega
        have : Fact (Nat.Prime 3) := ⟨by decide⟩
        obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card 3 hdvd_card
        have hg_ne1 : (g : ZMod q) ≠ 1 := fun h1 ↦ by
          have hg1 : g = 1 := Units.ext h1; rw [hg1, orderOf_one] at hg; omega
        have hg_cube : (g : ZMod q) ^ 3 = 1 := by
          have h1 := pow_orderOf_eq_one g; rw [hg] at h1; exact congrArg Units.val h1
        have hquad : (g : ZMod q) ^ 2 + (g : ZMod q) + 1 = 0 :=
          (mul_eq_zero.mp (by linear_combination hg_cube :
            ((g : ZMod q) - 1) * ((g : ZMod q) ^ 2 + (g : ZMod q) + 1) = 0)).resolve_left
            (sub_ne_zero.mpr hg_ne1)
        set a : ℕ := (g : ZMod q).val
        obtain ⟨c, hc⟩ : (q : ℤ) ∣ (a : ℤ) ^ 2 + (a : ℤ) + 1 := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
          simpa [a, ZMod.natCast_zmod_val] using hquad
        set x : 𝓞 K := (a : ℤ) + (-1 : ℤ) * hζ.toInteger
        have hnorm_x : x * conj K x = (q : 𝓞 K) * (c : 𝓞 K) := by
          rw [mul_conj_eq_norm, hζ.norm_intCast_add_intCast_mul_toInteger_of_three]
          exact_mod_cast (by linear_combination hc :
            (a : ℤ) ^ 2 - (a : ℤ) * (-1) + (-1) ^ 2 = (q : ℤ) * c)
        rcases (Associated.prime hassoc hπ).dvd_or_dvd ⟨c, hnorm_x⟩ with h1 | h2
        · have him := ((intCast_dvd_iff_eisensteinIntEquiv hζ q x).mp (by simpa using h1)).2
          rw [eisensteinIntEquiv_symm_add_mul] at him
          have := Int.le_of_dvd one_pos (dvd_neg.mp him); omega
        · have him := ((intCast_dvd_iff_eisensteinIntEquiv hζ q (conj K x)).mp
            (by simpa using h2)).2
          rw [eisensteinIntEquiv_symm_conj, eisensteinIntEquiv_symm_add_mul,
            EisensteinInt.star_mk_eisenstein] at him
          have := Int.le_of_dvd one_pos (by simpa using him); omega
      · exact hnot2 h2
    refine ⟨q, hq, hq_mod, eq_of_associated_of_isPrimaryEisenstein hassoc hprim
      (TauCeti.isPrimaryEisenstein_natCast_iff.mpr (by simpa [Nat.ModEq] using hq_mod)), hPnorm⟩

/-- For a prime `π ∈ 𝓞 K` with `π ∤ α`, the cubic residue symbol
`Ideal.powerResidueSymbolIdeal (Ideal.span {π}) 3 (Ideal.Quotient.mk _ α)` lies in
`{1, ω, ω ^ 2}`. -/
theorem powerResidueSymbolIdeal_mem_roots {ζ : K} (hζ : IsPrimitiveRoot ζ 3) {α π : 𝓞 K}
    (hπ : Prime π) (hα : ¬(π ∣ α)) :
    Ideal.powerResidueSymbolIdeal (Ideal.span {π}) 3 (Ideal.Quotient.mk _ α) ∈
      ({1, hζ.toInteger, hζ.toInteger ^ 2} : Set (𝓞 K)) := by
  have hunit : IsUnit (Ideal.Quotient.mk (Ideal.span {π}) α) := by
    have _ : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
    have _ : (Ideal.span {π}).IsMaximal :=
      Ring.DimensionLEOne.maximalOfPrime (Ideal.span_singleton_eq_bot.not.mpr hπ.ne_zero)
        inferInstance
    let _ := Ideal.Quotient.field (Ideal.span {π})
    refine Ne.isUnit ?_
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hcube := Ideal.powerResidueSymbolIdeal_pow_eq_one (n := 3) hunit
  set s := Ideal.powerResidueSymbolIdeal (Ideal.span {π}) 3 (Ideal.Quotient.mk _ α)
  have hfac : (s - 1) * (s - hζ.toInteger) * (s - hζ.toInteger ^ 2) = 0 := by
    calc (s - 1) * (s - hζ.toInteger) * (s - hζ.toInteger ^ 2)
        = s ^ 3 - 1 := by rw [cube_sub_one_eq_mul hζ s]; rfl
      _ = 0 := by rw [hcube, sub_self]
  rcases mul_eq_zero.mp hfac with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
  · exact Or.inr (Or.inr (Set.mem_singleton_iff.mpr (sub_eq_zero.mp h3)))

private lemma powerResidueSymbolIdeal_congr_ideal {𝔞 𝔟 : Ideal (𝓞 K)} (h : 𝔞 = 𝔟) (α : 𝓞 K) :
    Ideal.powerResidueSymbolIdeal 𝔞 3 (Ideal.Quotient.mk 𝔞 α) =
      Ideal.powerResidueSymbolIdeal 𝔟 3 (Ideal.Quotient.mk 𝔟 α) := by
  subst h; rfl

/-- Symmetric form of Eisenstein's Law of Cubic Reciprocity over `TauCeti.IsPrimaryEisenstein`:
for primes `π₁, π₂ ∈ 𝓞 K` satisfying `π₁ ≡ ±1 (mod 3)` and `π₂ ≡ ±1 (mod 3)` with distinct norms,
`(π₂ / π₁)_3 = (π₁ / π₂)_3`. -/
theorem cubic_reciprocity_of_isPrimaryEisenstein_or_neg {π₁ π₂ : 𝓞 K} (hp₁ : Prime π₁)
    (hp₂ : Prime π₂)
    (hπ₁ : TauCeti.IsPrimaryEisenstein π₁ ∨ TauCeti.IsPrimaryEisenstein (-π₁))
    (hπ₂ : TauCeti.IsPrimaryEisenstein π₂ ∨ TauCeti.IsPrimaryEisenstein (-π₂))
    (hN : Algebra.norm ℤ π₁ ≠ Algebra.norm ℤ π₂) :
    Ideal.powerResidueSymbolIdeal (Ideal.span {π₁}) 3 (Ideal.Quotient.mk _ π₂) =
      Ideal.powerResidueSymbolIdeal (Ideal.span {π₂}) 3 (Ideal.Quotient.mk _ π₁) := by
  have hp_neg {π : 𝓞 K} (hp : Prime π) : Prime (-π) := Associated.prime ⟨-1, by simp⟩ hp
  have hspan_neg (π α : 𝓞 K) :
      Ideal.powerResidueSymbolIdeal (Ideal.span {-π}) 3 (Ideal.Quotient.mk _ α) =
        Ideal.powerResidueSymbolIdeal (Ideal.span {π}) 3 (Ideal.Quotient.mk _ α) :=
    powerResidueSymbolIdeal_congr_ideal (Ideal.span_singleton_neg π) α
  have hmk_neg (π α : 𝓞 K) :
      Ideal.powerResidueSymbolIdeal (Ideal.span {π}) 3 (Ideal.Quotient.mk _ (-α)) =
        Ideal.powerResidueSymbolIdeal (Ideal.span {π}) 3 (Ideal.Quotient.mk _ α) := by
    rw [map_neg, Ideal.powerResidueSymbolIdeal_neg (by decide : Odd 3)]
  rcases hπ₁ with hs₁ | hs₁ <;> rcases hπ₂ with hs₂ | hs₂
  · exact hs₁.cubic_reciprocity hs₂ hp₁ hp₂ hN
  · have h := hs₁.cubic_reciprocity hs₂ hp₁ (hp_neg hp₂) (by simpa using hN)
    rwa [hspan_neg, hmk_neg] at h
  · have h := hs₁.cubic_reciprocity hs₂ (hp_neg hp₁) hp₂ (by simpa using hN)
    rwa [hspan_neg, hmk_neg] at h
  · have h := hs₁.cubic_reciprocity hs₂ (hp_neg hp₁) (hp_neg hp₂) (by simpa using hN)
    rwa [hspan_neg, hspan_neg, hmk_neg, hmk_neg] at h

end PrimaryAndReciprocityBridges

/-- Scoped `IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ)` instance bridging
`DivisionRing.toRatAlgebra` and `CyclotomicField.algebra` at instance transparency. -/
scoped instance instIsCyclotomicExtensionThreeRat :
    IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) := by
  convert CyclotomicField.isCyclotomicExtension 3 ℚ
  exact Subsingleton.elim _ _

end IsCyclotomicExtension.Rat.Three

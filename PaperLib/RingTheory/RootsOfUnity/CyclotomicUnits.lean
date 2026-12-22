module

public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import TauCeti.RingTheory.Cyclotomic.Basic
public import TauCeti.RingTheory.RootsOfUnity.CyclotomicUnits

import Mathlib.FieldTheory.KummerExtension
import TauCeti.RingTheory.Cyclotomic.Conjugation
import TauCeti.RingTheory.RootsOfUnity.Orthogonality
import TauCeti.RingTheory.RootsOfUnity.PartialFractions
import TauCeti.RingTheory.RootsOfUnity.Ultrametric
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Cyclotomic Units, Prime-Power Valuations, and Rational Root Sums

Evaluating `Φ_n(X) = ∏ η ∈ primitiveRoots n A, (X - η)` at `X = 1` over an integral domain `A`
with a primitive `n`-th root of unity `ζ` (`n ≥ 1`) separates prime-power conductors
`n = p ^ (k + 1)` (where `(ζ - 1) ^ φ(p ^ (k + 1))` is associated to `p`) from composite conductors
divisible by two or more primes (where `1 - ζ ^ j` and `ζ ^ j - 1` for `j.Coprime n` are units in
`ℤ[ζ] ⊆ A`). We establish this dichotomy with valuation and ultrametric norm corollaries, prove the
coset distribution identity and the concrete contrast between `Cyclotomic 4` and `Cyclotomic 6`, and
derive characteristic-free weighted partial fractions, double-pole identities, and punctured
Eisenstein--cotangent sums over arbitrary fields.

## Main declarations

* `IsPrimitiveRoot.prod_one_sub_primitiveRoots_prime_pow`,
  `IsPrimitiveRoot.associated_sub_one_pow_prime_pow`,
  `IsPrimitiveRoot.valuation_natCast_eq_valuation_sub_one_pow_totient_prime_pow`,
  `IsPrimitiveRoot.valuation_natCast_eq_valuation_sub_one_pow_prime_pow`: prime-power primitive-root
  product, association `(ζ - 1) ^ (p ^ k * (p - 1)) ~ p`, and bounded-valuation identity.
* `IsPrimitiveRoot.prod_one_sub_primitiveRoots_of_not_prime_pow`,
  `IsPrimitiveRoot.isUnit_one_sub_pow_adjoin_of_not_prime_pow`,
  `IsPrimitiveRoot.isUnit_pow_sub_one_adjoin_of_not_prime_pow`,
  `IsPrimitiveRoot.cyclotomicSubOneUnit`,
  `IsPrimitiveRoot.cyclotomicSubOneUnit_def`,
  `IsPrimitiveRoot.coe_cyclotomicSubOneUnit`,
  `IsPrimitiveRoot.isUnit_one_sub_pow_of_not_prime_pow`,
  `IsPrimitiveRoot.isUnit_pow_sub_one_of_not_prime_pow`,
  `IsPrimitiveRoot.isUnit_one_sub_of_not_prime_pow`,
  `IsPrimitiveRoot.isUnit_sub_one_of_not_prime_pow`,
  `IsPrimitiveRoot.valuation_pow_sub_one_eq_one_of_not_prime_pow`,
  `IsPrimitiveRoot.valuation_one_sub_pow_eq_one_of_not_prime_pow`,
  `IsPrimitiveRoot.norm'_pow_sub_one_eq_one_of_not_prime_pow`: composite-conductor cyclotomic unit
  theorem in `ℤ[ζ]` and `A`, plus valuation and ultrametric norm corollaries.
* `IsPrimitiveRoot.prod_sub_pow_eq_pow_sub_one`,
  `IsPrimitiveRoot.prod_one_sub_mul_pow_eq_one_sub_pow`,
  `IsPrimitiveRoot.prod_one_sub_pow_add_mul_eq`: polynomial root product and cyclotomic coset
  distribution identities over integral domains.
* `TauCeti.Cyclotomic.not_isUnit_zeta_four_sub_one`,
  `TauCeti.Cyclotomic.isUnit_zeta_six_sub_one`: sharpness contrast between conductors `4` and `6`.
* `IsPrimitiveRoot.sum_pow_mul_inv_pow_mul_sub_one`,
  `IsPrimitiveRoot.sum_pow_mul_inv_pow_mul_sub_one_of_pos`,
  `IsPrimitiveRoot.sum_pow_mul_div_pow_mul_sub_one_sq`,
  `IsPrimitiveRoot.sum_inv_pow_mul_sub_one_sq`: weighted and double-pole partial-fraction sums.
* `IsPrimitiveRoot.sub_one_mul_sum_mul_pow_eq_natCast`,
  `IsPrimitiveRoot.two_mul_sum_Ico_inv_pow_sub_one`,
  `IsPrimitiveRoot.sum_Ico_inv_pow_sub_one`,
  `IsPrimitiveRoot.twelve_mul_sum_Ico_inv_pow_sub_one_sq`,
  `IsPrimitiveRoot.twelve_mul_sum_Ico_pow_div_pow_sub_one_sq`: difference-inverse formula,
  punctured linear sum, and characteristic-free Eisenstein--cotangent square sums.

## References

* Stephan Pfannerer, *A Refinement of the Murnaghan-Nakayama Rule by Descents for Border Strip
  Tableaux*, arXiv:2105.13750 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Polynomial

namespace IsPrimitiveRoot

/-! ## 1. Prime-power association, composite cyclotomic units, and coset distribution -/

section PrimePower

variable {A : Type*} [CommRing A] [IsDomain A]

/-- Over an integral domain `A` containing a primitive `p ^ (k + 1)`-th root of unity `ζ` for a
prime `p`, the product of `1 - η` over `primitiveRoots (p ^ (k + 1)) A` equals `(p : A)`. -/
theorem prod_one_sub_primitiveRoots_prime_pow {p k : ℕ} [Fact p.Prime] {ζ : A}
    (hζ : IsPrimitiveRoot ζ (p ^ (k + 1))) :
    ∏ η ∈ primitiveRoots (p ^ (k + 1)) A, (1 - η) = (p : A) := by
  have hev := eval_one_cyclotomic_prime_pow (R := A) (p := p) k
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod] at hev
  simpa only [eval_sub, eval_X, eval_C] using hev

/-- Over an integral domain `A`, if `ζ` is a primitive `p ^ (k + 1)`-th root of unity for a prime
`p`, then `(ζ - 1) ^ (p ^ k * (p - 1))` is associated to `(p : A)`. -/
theorem associated_sub_one_pow_prime_pow {p k : ℕ} [hp : Fact p.Prime] {ζ : A}
    (hζ : IsPrimitiveRoot ζ (p ^ (k + 1))) :
    Associated ((ζ - 1) ^ (p ^ k * (p - 1))) (p : A) := by
  rw [← Nat.totient_prime_pow_succ hp.out k]
  exact hζ.associated_sub_one_pow_totient_prime_pow

/-- Over an integral domain `A`, if `ζ` is a primitive `p ^ (k + 1)`-th root of unity for a prime
`p`, then every valuation `v` on `A` bounded by `1` satisfies
`v (p : A) = v (ζ - 1) ^ (p ^ (k + 1)).totient`. -/
theorem valuation_natCast_eq_valuation_sub_one_pow_totient_prime_pow
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {p k : ℕ} [Fact p.Prime] {ζ : A}
    (hζ : IsPrimitiveRoot ζ (p ^ (k + 1))) (v : Valuation A Γ₀) (hv : ∀ a, v a ≤ 1) :
    v (p : A) = v (ζ - 1) ^ (p ^ (k + 1)).totient := by
  obtain ⟨u, hu⟩ := hζ.associated_sub_one_pow_totient_prime_pow
  have hu1 : v (u : A) = 1 := Valuation.Integers.one_of_isUnit' (v := v) (O := A) u.isUnit hv
  rw [← hu, map_mul, hu1, mul_one, map_pow]

/-- Over an integral domain `A`, if `ζ` is a primitive `p ^ (k + 1)`-th root of unity for a prime
`p`, then every valuation `v` on `A` bounded by `1` satisfies
`v (p : A) = v (ζ - 1) ^ (p ^ k * (p - 1))`. -/
theorem valuation_natCast_eq_valuation_sub_one_pow_prime_pow
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {p k : ℕ} [hp : Fact p.Prime] {ζ : A}
    (hζ : IsPrimitiveRoot ζ (p ^ (k + 1))) (v : Valuation A Γ₀) (hv : ∀ a, v a ≤ 1) :
    v (p : A) = v (ζ - 1) ^ (p ^ k * (p - 1)) := by
  rw [← Nat.totient_prime_pow_succ hp.out k]
  exact hζ.valuation_natCast_eq_valuation_sub_one_pow_totient_prime_pow v hv

end PrimePower

section CompositeConductor

variable {A : Type*} [CommRing A] [IsDomain A]

/-- Over an integral domain `A` containing a primitive `n`-th root of unity `ζ` where `n` is not a
prime power, the product of `1 - η` over `primitiveRoots n A` equals `1`. -/
theorem prod_one_sub_primitiveRoots_of_not_prime_pow {n : ℕ} {ζ : A}
    (hζ : IsPrimitiveRoot ζ n) (hnp : ∀ ⦃p : ℕ⦄, p.Prime → ∀ k : ℕ, p ^ k ≠ n) :
    ∏ η ∈ primitiveRoots n A, (1 - η) = 1 := by
  have hn1 : n ≠ 1 := fun h ↦ hnp Nat.prime_two 0 (by simpa using h.symm)
  have hnpp : ¬ IsPrimePow n := fun h ↦ by
    rcases (isPrimePow_nat_iff n).mp h with ⟨p, k, hp, -, rfl⟩
    exact hnp hp k rfl
  have hev := eval_one_cyclotomic_of_not_isPrimePow (R := A) hn1 hnpp
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod] at hev
  simpa only [eval_sub, eval_X, eval_C] using hev

/-- Over an integral domain `A`, if `ζ` is a primitive `n`-th root of unity (`n ≠ 0`), `n` is not a
prime power, and `j.Coprime n`, then `1 - ζ ^ j` is a unit inside the cyclotomic subring
`Algebra.adjoin ℤ ({ζ} : Set A)`. -/
theorem isUnit_one_sub_pow_adjoin_of_not_prime_pow {n : ℕ} [NeZero n] {ζ : A}
    (hζ : IsPrimitiveRoot ζ n) (hnp : ∀ ⦃p : ℕ⦄, p.Prime → ∀ k : ℕ, p ^ k ≠ n)
    {j : ℕ} (hj : j.Coprime n) :
    IsUnit (⟨1 - ζ ^ j, Subalgebra.sub_mem _ (Subalgebra.one_mem _)
      (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton ℤ ζ) j)⟩ :
        Algebra.adjoin ℤ ({ζ} : Set A)) := by
  let ζ₀ : Algebra.adjoin ℤ ({ζ} : Set A) := ⟨ζ, Algebra.self_mem_adjoin_singleton ℤ ζ⟩
  have hζ₀ : IsPrimitiveRoot ζ₀ n := by
    rwa [← IsPrimitiveRoot.coe_submonoidClass_iff]
  have hprod := hζ₀.prod_one_sub_primitiveRoots_of_not_prime_pow hnp
  have hmem : ζ₀ ^ j ∈ primitiveRoots n (Algebra.adjoin ℤ ({ζ} : Set A)) :=
    (mem_primitiveRoots (NeZero.pos n)).mpr (hζ₀.pow_of_coprime j hj)
  have hdvd : 1 - ζ₀ ^ j ∣ ∏ η ∈ primitiveRoots n (Algebra.adjoin ℤ ({ζ} : Set A)), (1 - η) :=
    dvd_prod_of_mem (fun η ↦ 1 - η) hmem
  rw [hprod] at hdvd
  exact isUnit_of_dvd_one hdvd

/-- Over an integral domain `A`, if `ζ` is a primitive `n`-th root of unity (`n ≠ 0`), `n` is not a
prime power, and `j.Coprime n`, then `ζ ^ j - 1` is a unit inside the cyclotomic subring
`Algebra.adjoin ℤ ({ζ} : Set A)`. -/
theorem isUnit_pow_sub_one_adjoin_of_not_prime_pow {n : ℕ} [NeZero n] {ζ : A}
    (hζ : IsPrimitiveRoot ζ n) (hnp : ∀ ⦃p : ℕ⦄, p.Prime → ∀ k : ℕ, p ^ k ≠ n)
    {j : ℕ} (hj : j.Coprime n) :
    IsUnit (⟨ζ ^ j - 1, Subalgebra.sub_mem _
      (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton ℤ ζ) j)
      (Subalgebra.one_mem _)⟩ : Algebra.adjoin ℤ ({ζ} : Set A)) := by
  convert (hζ.isUnit_one_sub_pow_adjoin_of_not_prime_pow hnp hj).neg using 1
  ext
  exact (neg_sub (1 : A) (ζ ^ j)).symm

/-- The bundled cyclotomic difference unit `ζ ^ j - 1` in `(Algebra.adjoin ℤ ({ζ} : Set A))ˣ` for a
primitive `n`-th root of unity `ζ` (`n ≠ 0`) when `n` is not a prime power and `j.Coprime n`. -/
noncomputable def cyclotomicSubOneUnit {n : ℕ} [NeZero n] {ζ : A}
    (hζ : IsPrimitiveRoot ζ n) (hnp : ∀ ⦃p : ℕ⦄, p.Prime → ∀ k : ℕ, p ^ k ≠ n)
    {j : ℕ} (hj : j.Coprime n) : (Algebra.adjoin ℤ ({ζ} : Set A))ˣ :=
  (hζ.isUnit_pow_sub_one_adjoin_of_not_prime_pow hnp hj).unit

/-- Defining equation of `IsPrimitiveRoot.cyclotomicSubOneUnit` as the unit extracted from
`isUnit_pow_sub_one_adjoin_of_not_prime_pow`. -/
theorem cyclotomicSubOneUnit_def {n : ℕ} [NeZero n] {ζ : A}
    (hζ : IsPrimitiveRoot ζ n) (hnp : ∀ ⦃p : ℕ⦄, p.Prime → ∀ k : ℕ, p ^ k ≠ n)
    {j : ℕ} (hj : j.Coprime n) :
    hζ.cyclotomicSubOneUnit hnp hj =
      (hζ.isUnit_pow_sub_one_adjoin_of_not_prime_pow hnp hj).unit :=
  rfl

/-- Coercing `IsPrimitiveRoot.cyclotomicSubOneUnit hζ hnp hj` from `(ℤ[ζ])ˣ` to the ambient ring `A`
evaluates to `ζ ^ j - 1`. -/
@[simp, grind =]
theorem coe_cyclotomicSubOneUnit {n : ℕ} [NeZero n] {ζ : A}
    (hζ : IsPrimitiveRoot ζ n) (hnp : ∀ ⦃p : ℕ⦄, p.Prime → ∀ k : ℕ, p ^ k ≠ n)
    {j : ℕ} (hj : j.Coprime n) :
    ((hζ.cyclotomicSubOneUnit hnp hj : Algebra.adjoin ℤ ({ζ} : Set A)) : A) = ζ ^ j - 1 := by
  rw [cyclotomicSubOneUnit_def, IsUnit.unit_spec]

/-- Over an integral domain `A`, if `ζ` is a primitive `n`-th root of unity (`n ≠ 0`), `n` is not a
prime power, and `j.Coprime n`, then `1 - ζ ^ j` is a unit in `A`. -/
theorem isUnit_one_sub_pow_of_not_prime_pow {n : ℕ} [NeZero n] {ζ : A}
    (hζ : IsPrimitiveRoot ζ n) (hnp : ∀ ⦃p : ℕ⦄, p.Prime → ∀ k : ℕ, p ^ k ≠ n)
    {j : ℕ} (hj : j.Coprime n) :
    IsUnit (1 - ζ ^ j) := by
  simpa using (hζ.isUnit_one_sub_pow_adjoin_of_not_prime_pow hnp hj).map
    (Algebra.adjoin ℤ ({ζ} : Set A)).val

/-- Over an integral domain `A`, if `ζ` is a primitive `n`-th root of unity (`n ≠ 0`), `n` is not a
prime power, and `j.Coprime n`, then `ζ ^ j - 1` is a unit in `A`. -/
theorem isUnit_pow_sub_one_of_not_prime_pow {n : ℕ} [NeZero n] {ζ : A}
    (hζ : IsPrimitiveRoot ζ n) (hnp : ∀ ⦃p : ℕ⦄, p.Prime → ∀ k : ℕ, p ^ k ≠ n)
    {j : ℕ} (hj : j.Coprime n) :
    IsUnit (ζ ^ j - 1) := by
  simpa using (hζ.isUnit_pow_sub_one_adjoin_of_not_prime_pow hnp hj).map
    (Algebra.adjoin ℤ ({ζ} : Set A)).val

/-- Over an integral domain `A`, if `ζ` is a primitive `n`-th root of unity (`n ≠ 0`) and `n` is not
a prime power, then `1 - ζ` is a unit in `A`. -/
theorem isUnit_one_sub_of_not_prime_pow {n : ℕ} [NeZero n] {ζ : A}
    (hζ : IsPrimitiveRoot ζ n) (hnp : ∀ ⦃p : ℕ⦄, p.Prime → ∀ k : ℕ, p ^ k ≠ n) :
    IsUnit (1 - ζ) := by
  simpa only [pow_one] using hζ.isUnit_one_sub_pow_of_not_prime_pow hnp (Nat.coprime_one_left n)

/-- Over an integral domain `A`, if `ζ` is a primitive `n`-th root of unity (`n ≠ 0`) and `n` is not
a prime power, then `ζ - 1` is a unit in `A`. -/
theorem isUnit_sub_one_of_not_prime_pow {n : ℕ} [NeZero n] {ζ : A}
    (hζ : IsPrimitiveRoot ζ n) (hnp : ∀ ⦃p : ℕ⦄, p.Prime → ∀ k : ℕ, p ^ k ≠ n) :
    IsUnit (ζ - 1) := by
  simpa only [pow_one] using hζ.isUnit_pow_sub_one_of_not_prime_pow hnp (Nat.coprime_one_left n)

/-- Over an integral domain `A`, if `ζ` is a primitive `n`-th root of unity (`n ≠ 0`), `n` is not a
prime power, and `j.Coprime n`, then every valuation `v` on `A` bounded by `1` satisfies
`v (ζ ^ j - 1) = 1`. -/
theorem valuation_pow_sub_one_eq_one_of_not_prime_pow
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {n : ℕ} [NeZero n] {ζ : A}
    (hζ : IsPrimitiveRoot ζ n) (hnp : ∀ ⦃p : ℕ⦄, p.Prime → ∀ k : ℕ, p ^ k ≠ n)
    {j : ℕ} (hj : j.Coprime n) (v : Valuation A Γ₀) (hv : ∀ a, v a ≤ 1) :
    v (ζ ^ j - 1) = 1 :=
  Valuation.Integers.one_of_isUnit' (v := v) (O := A)
    (hζ.isUnit_pow_sub_one_of_not_prime_pow hnp hj) hv

/-- Over an integral domain `A`, if `ζ` is a primitive `n`-th root of unity (`n ≠ 0`), `n` is not a
prime power, and `j.Coprime n`, then every valuation `v` on `A` bounded by `1` satisfies
`v (1 - ζ ^ j) = 1`. -/
theorem valuation_one_sub_pow_eq_one_of_not_prime_pow
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {n : ℕ} [NeZero n] {ζ : A}
    (hζ : IsPrimitiveRoot ζ n) (hnp : ∀ ⦃p : ℕ⦄, p.Prime → ∀ k : ℕ, p ^ k ≠ n)
    {j : ℕ} (hj : j.Coprime n) (v : Valuation A Γ₀) (hv : ∀ a, v a ≤ 1) :
    v (1 - ζ ^ j) = 1 :=
  Valuation.Integers.one_of_isUnit' (v := v) (O := A)
    (hζ.isUnit_one_sub_pow_of_not_prime_pow hnp hj) hv

end CompositeConductor

section UltrametricComposite

/-- In an ultrametric normed field `K`, if `ζ` is a primitive `n`-th root of unity (`n ≠ 0`), `n` is
not a prime power, and `j.Coprime n`, then `‖ζ ^ j - 1‖ = 1`. -/
theorem norm'_pow_sub_one_eq_one_of_not_prime_pow {K : Type*} [NormedField K]
    [IsUltrametricDist K] {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (hnp : ∀ ⦃p : ℕ⦄, p.Prime → ∀ k : ℕ, p ^ k ≠ n) {j : ℕ} (hj : j.Coprime n) :
    ‖ζ ^ j - 1‖ = 1 := by
  have hn1 : n ≠ 1 := fun h ↦ hnp Nat.prime_two 0 (by simpa using h.symm)
  have hnpp : ¬ IsPrimePow n := fun h ↦ by
    rcases (isPrimePow_nat_iff n).mp h with ⟨p, k, hp, -, rfl⟩
    exact hnp hp k rfl
  have hpow := (hζ.pow_of_coprime j hj).norm'_sub_one_pow_totient (NeZero.ne n)
  rw [eval_one_cyclotomic_of_not_isPrimePow hn1 hnpp, norm_one] at hpow
  have htot : n.totient ≠ 0 := (Nat.totient_pos.mpr (NeZero.pos n)).ne'
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) htot).mp hpow

end UltrametricComposite

section CosetDistribution

variable {A : Type*} [CommRing A] [IsDomain A]

/-- Over an integral domain `A`, if `η` is a primitive `d`-th root of unity (`d ≠ 0`), then for
every `x : A`, `∏ j ∈ range d, (x - η ^ j) = x ^ d - 1`. -/
theorem prod_sub_pow_eq_pow_sub_one {d : ℕ} [NeZero d] {η : A} (hη : IsPrimitiveRoot η d)
    (x : A) :
    ∏ j ∈ range d, (x - η ^ j) = x ^ d - 1 := by
  have h := congrArg (Polynomial.eval x) (X_pow_sub_C_eq_prod hη (NeZero.pos d) (one_pow d))
  simpa only [mul_one, C_1, eval_sub, eval_pow, eval_X, eval_one, eval_prod, eval_C] using h.symm

/-- Over an integral domain `A`, if `η` is a primitive `d`-th root of unity (`d ≠ 0`), then for
every `x : A`, `∏ j ∈ range d, (1 - x * η ^ j) = 1 - x ^ d`. -/
theorem prod_one_sub_mul_pow_eq_one_sub_pow {d : ℕ} [NeZero d] {η : A}
    (hη : IsPrimitiveRoot η d) (x : A) :
    ∏ j ∈ range d, (1 - x * η ^ j) = 1 - x ^ d := by
  let K := FractionRing A
  let ι := algebraMap A K
  have hinj : Function.Injective ι := FaithfulSMul.algebraMap_injective A K
  apply hinj
  have hηK : IsPrimitiveRoot (ι η) d := hη.map_of_injective hinj
  have hηinv : IsPrimitiveRoot (ι η)⁻¹ d := hηK.inv
  rcases eq_or_ne (ι x) 0 with hx0 | hx0
  · simp [map_sub, map_one, map_pow, map_prod, map_mul, hx0, zero_pow (NeZero.ne d)]
  · have heval := hηinv.prod_sub_pow_eq_pow_sub_one (ι x)⁻¹
    have hmul : (ι x) ^ d * ∏ j ∈ range d, ((ι x)⁻¹ - (ι η)⁻¹ ^ j) = 1 - (ι x) ^ d := by
      rw [heval, inv_pow, mul_sub, mul_inv_cancel₀ (pow_ne_zero d hx0), mul_one]
    have hlhs : (ι x) ^ d * ∏ j ∈ range d, ((ι x)⁻¹ - (ι η)⁻¹ ^ j) =
        ∏ j ∈ range d, (1 - ι x * (ι η)⁻¹ ^ j) := by
      have hpowd : (ι x) ^ d = ∏ _j ∈ range d, ι x := by rw [prod_const, card_range]
      rw [hpowd, ← prod_mul_distrib]
      refine prod_congr rfl fun j _ ↦ ?_
      rw [mul_sub, mul_inv_cancel₀ hx0]
    rw [hlhs] at hmul
    have hperm : (∏ j ∈ range d, (1 - ι x * (ι η)⁻¹ ^ j)) =
        ∏ j ∈ range d, (1 - ι x * (ι η) ^ j) := by
      refine prod_bij (fun j _ ↦ (d - j) % d)
        (fun j _ ↦ mem_range.mpr (Nat.mod_lt _ (NeZero.pos d)))
        (fun i hi j hj hij ↦ ?_)
        (fun k hk ↦ ⟨(d - k) % d, mem_range.mpr (Nat.mod_lt _ (NeZero.pos d)), ?_⟩)
        (fun j hj ↦ ?_)
      · rw [mem_range] at hi hj
        rcases eq_or_ne i 0 with rfl | hi0 <;> rcases eq_or_ne j 0 with rfl | hj0
        · rfl
        · rw [Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hij; omega
        · rw [Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hij; omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hij; omega
      · rw [mem_range] at hk
        rcases eq_or_ne k 0 with rfl | hk0
        · simp
        · have hdk : d - k < d := by omega
          rw [Nat.mod_eq_of_lt hdk, show d - (d - k) = k by omega, Nat.mod_eq_of_lt hk]
      · rw [mem_range] at hj
        congr 2
        rcases eq_or_ne j 0 with rfl | hj0
        · simp
        · have hdj : d - j < d := by omega
          rw [Nat.mod_eq_of_lt hdj, inv_pow]
          apply inv_eq_of_mul_eq_one_right
          rw [← pow_add, show j + (d - j) = d by omega, hηK.pow_eq_one]
    rw [hperm] at hmul
    simpa only [map_sub, map_one, map_pow, map_prod, map_mul] using hmul

/-- **Cyclotomic coset distribution identity**: over an integral domain `A`, if `ζ` is a primitive
`(m * d)`-th root of unity (`m, d ≠ 0`), then for every `a : ℕ`,
`∏ j ∈ range d, (1 - ζ ^ (a + j * m)) = 1 - ζ ^ (a * d)`. -/
theorem prod_one_sub_pow_add_mul_eq {m d : ℕ} [NeZero m] [NeZero d] {ζ : A}
    (hζ : IsPrimitiveRoot ζ (m * d)) (a : ℕ) :
    ∏ j ∈ range d, (1 - ζ ^ (a + j * m)) = 1 - ζ ^ (a * d) := by
  have hη : IsPrimitiveRoot (ζ ^ m) d := by
    have h := hζ.pow_of_dvd (NeZero.ne m) (dvd_mul_right m d)
    rwa [Nat.mul_div_cancel_left d (NeZero.pos m)] at h
  calc
    ∏ j ∈ range d, (1 - ζ ^ (a + j * m))
      = ∏ j ∈ range d, (1 - ζ ^ a * (ζ ^ m) ^ j) := by
          refine prod_congr rfl fun j _ ↦ ?_
          rw [pow_add, mul_comm j m, pow_mul]
    _ = 1 - (ζ ^ a) ^ d := hη.prod_one_sub_mul_pow_eq_one_sub_pow (ζ ^ a)
    _ = 1 - ζ ^ (a * d) := by rw [← pow_mul]

end CosetDistribution

end IsPrimitiveRoot

/-! ## 2. Concrete contrast between conductors `4` and `6` -/

namespace TauCeti.Cyclotomic

/-- In the fourth cyclotomic ring `Cyclotomic 4` (`4 = 2 ^ 2`, a prime power), `zeta 4 - 1` has
conjugate product `2` and is not a unit. -/
theorem not_isUnit_zeta_four_sub_one : ¬ IsUnit (zeta 4 - 1) := by
  rintro ⟨u, hu⟩
  have hmul : (zeta 4 - 1) * star (zeta 4 - 1) = (2 : Cyclotomic 4) := by decide
  have heq : ((u : Cyclotomic 4) * star (zeta 4 - 1) * ↑u⁻¹).coeff 0 =
      ((2 : Cyclotomic 4) * ↑u⁻¹).coeff 0 := by
    rw [hu, hmul]
  have hlhs : (u : Cyclotomic 4) * star (zeta 4 - 1) * ↑u⁻¹ = star (zeta 4 - 1) := by
    calc
      (u : Cyclotomic 4) * star (zeta 4 - 1) * ↑u⁻¹
        = star (zeta 4 - 1) * ((u : Cyclotomic 4) * ↑u⁻¹) := by ring
      _ = star (zeta 4 - 1) := by rw [u.mul_inv, mul_one]
  rw [hlhs] at heq
  have hc1 : (star (zeta 4 - 1)).coeff 0 = -1 := by decide
  have hc2 : ((2 : Cyclotomic 4) * ↑u⁻¹).coeff 0 = 2 * (↑u⁻¹ : Cyclotomic 4).coeff 0 := by
    simp
  omega

/-- In the sixth cyclotomic ring `Cyclotomic 6` (`6 = 2 * 3`, not a prime power), `zeta 6 - 1` is a
unit with inverse `-zeta 6`. -/
theorem isUnit_zeta_six_sub_one : IsUnit (zeta 6 - 1) :=
  IsUnit.of_mul_eq_one (-zeta 6) (by decide)

end TauCeti.Cyclotomic

/-! ## 3. Weighted partial fractions, double-pole sums, and punctured cotangent identities -/

namespace IsPrimitiveRoot

section PartialFractionsAndDoublePoles

variable {K : Type*} [Field K]

/-- Geometric-series expansion of `(ζ ^ i * y - 1)⁻¹` when `ζ ^ n = 1` and `y ^ n ≠ 1`. -/
private lemma inv_pow_mul_sub_one_eq_sum_div {n : ℕ} {ζ y : K}
    (hζ : IsPrimitiveRoot ζ n) (hy : y ^ n ≠ 1) (i : ℕ) :
    (ζ ^ i * y - 1)⁻¹ = (∑ k ∈ range n, (ζ ^ i * y) ^ k) / (y ^ n - 1) := by
  apply (eq_div_iff (sub_ne_zero.mpr hy)).mpr
  have hp : (ζ ^ i * y) ^ n = y ^ n := by
    simp [mul_pow, pow_right_comm ζ i n, hζ.pow_eq_one]
  have hden := TauCeti.mul_sub_one_ne_zero_of_pow_eq_one
    (by simp [pow_right_comm ζ i n, hζ.pow_eq_one] : (ζ ^ i) ^ n = 1) hy
  rw [← hp, ← geom_sum_mul]
  field_simp [hden]

/-- **Weighted partial-fraction decomposition**: for a primitive `n`-th root of unity `ζ` in a field
`K`, `y ^ n ≠ 1`, and `m < n`,
`∑ i ∈ range n, ζ ^ (i * m) * (ζ ^ i * y - 1)⁻¹ = (n : K) * y ^ ((n - m) % n) / (y ^ n - 1)`. -/
theorem sum_pow_mul_inv_pow_mul_sub_one {n : ℕ} {ζ y : K}
    (hζ : IsPrimitiveRoot ζ n) (hy : y ^ n ≠ 1) {m : ℕ} (hm : m < n) :
    ∑ i ∈ range n, ζ ^ (i * m) * (ζ ^ i * y - 1)⁻¹ =
      (n : K) * y ^ ((n - m) % n) / (y ^ n - 1) := by
  classical
  have hn : 0 < n := by omega
  have hterm (i : ℕ) :
      ζ ^ (i * m) * (ζ ^ i * y - 1)⁻¹ =
        (∑ k ∈ range n, ζ ^ ((m + k) * i) * y ^ k) / (y ^ n - 1) := by
    rw [hζ.inv_pow_mul_sub_one_eq_sum_div hy i, ← mul_div_assoc, mul_sum]
    congr 1
    refine sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
    congr 2
    ring
  simp_rw [hterm, ← sum_div]
  congr 1
  rw [sum_comm]
  have hinner (k : ℕ) :
      (∑ i ∈ range n, ζ ^ ((m + k) * i) * y ^ k) =
        (if n ∣ m + k then (n : K) else 0) * y ^ k := by
    simp_rw [pow_mul, ← sum_mul, ← Fin.sum_univ_eq_sum_range, hζ.sum_pow_pow_eq]
  simp_rw [hinner]
  have hdiv (k : ℕ) (hk : k ∈ range n) : n ∣ m + k ↔ k = (n - m) % n := by
    rw [mem_range] at hk
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [Nat.dvd_iff_mod_eq_zero, Nat.mod_eq_of_lt hk]
    · have hnm : n - m < n := by omega
      rw [Nat.mod_eq_of_lt hnm]
      refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h ↦ ⟨1, by omega⟩⟩
      rcases c with _ | _ | c
      · omega
      · omega
      · nlinarith
  calc
    ∑ k ∈ range n, (if n ∣ m + k then (n : K) else 0) * y ^ k =
        ∑ k ∈ range n, (if k = (n - m) % n then (n : K) else 0) * y ^ k :=
      sum_congr rfl fun k hk ↦ by simp only [hdiv k hk]
    _ = (n : K) * y ^ ((n - m) % n) := by
      simp [Nat.mod_lt _ hn]

/-- Specialization of `sum_pow_mul_inv_pow_mul_sub_one` to `0 < m < n`, where `(n - m) % n = n - m`.
-/
theorem sum_pow_mul_inv_pow_mul_sub_one_of_pos {n : ℕ} {ζ y : K}
    (hζ : IsPrimitiveRoot ζ n) (hy : y ^ n ≠ 1) {m : ℕ} (hm0 : 0 < m) (hm : m < n) :
    ∑ i ∈ range n, ζ ^ (i * m) * (ζ ^ i * y - 1)⁻¹ =
      (n : K) * y ^ (n - m) / (y ^ n - 1) := by
  rw [hζ.sum_pow_mul_inv_pow_mul_sub_one hy hm, Nat.mod_eq_of_lt (by omega)]

/-- **Double-pole rational identity (weighted numerator)**: for a primitive `n`-th root of unity `ζ`
in a field `K` and `y ^ n ≠ 1`,
`∑ i ∈ range n, ζ ^ i * y / (ζ ^ i * y - 1) ^ 2 = (n : K) ^ 2 * y ^ n / (y ^ n - 1) ^ 2`. -/
theorem sum_pow_mul_div_pow_mul_sub_one_sq {n : ℕ} {ζ y : K}
    (hζ : IsPrimitiveRoot ζ n) (hy : y ^ n ≠ 1) :
    ∑ i ∈ range n, ζ ^ i * y / (ζ ^ i * y - 1) ^ 2 =
      (n : K) ^ 2 * y ^ n / (y ^ n - 1) ^ 2 := by
  classical
  have hn : 0 < n := by
    by_contra h
    simp [Nat.eq_zero_of_not_pos h] at hy
  have hterm (i : ℕ) :
      ζ ^ i * y / (ζ ^ i * y - 1) ^ 2 =
        (∑ r ∈ range n, ∑ s ∈ range n, ζ ^ ((r + s + 1) * i) * y ^ (r + s + 1)) /
          (y ^ n - 1) ^ 2 := by
    rw [div_eq_mul_inv, ← inv_pow, hζ.inv_pow_mul_sub_one_eq_sum_div hy i, div_pow,
      ← mul_div_assoc, sq (∑ k ∈ range n, _), sum_mul_sum, mul_sum]
    congr 1
    refine sum_congr rfl fun r _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun s _ ↦ ?_
    simp only [mul_pow, ← pow_mul]
    calc
      ζ ^ i * y * (ζ ^ (i * r) * y ^ r * (ζ ^ (i * s) * y ^ s))
        = (ζ ^ i * ζ ^ (i * r) * ζ ^ (i * s)) * (y ^ r * y ^ s * y) := by ring
      _ = ζ ^ (i + i * r + i * s) * y ^ (r + s + 1) := by
          rw [← pow_add, ← pow_add, ← pow_add, ← pow_succ]
      _ = ζ ^ ((r + s + 1) * i) * y ^ (r + s + 1) := by
          congr 2
          ring
  simp_rw [hterm, ← sum_div]
  congr 1
  rw [sum_comm]
  have h1 :
      (∑ r ∈ range n, ∑ i ∈ range n, ∑ s ∈ range n, ζ ^ ((r + s + 1) * i) * y ^ (r + s + 1)) =
        ∑ r ∈ range n, ∑ s ∈ range n, (if n ∣ r + s + 1 then (n : K) else 0) * y ^ (r + s + 1) := by
    refine sum_congr rfl fun r _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun s _ ↦ ?_
    simp_rw [pow_mul, ← sum_mul, ← Fin.sum_univ_eq_sum_range, hζ.sum_pow_pow_eq]
  rw [h1]
  have h2 (r : ℕ) (hr : r ∈ range n) :
      (∑ s ∈ range n, (if n ∣ r + s + 1 then (n : K) else 0) * y ^ (r + s + 1)) =
        (n : K) * y ^ n := by
    rw [mem_range] at hr
    have hdvd (s : ℕ) (hs : s ∈ range n) : n ∣ r + s + 1 ↔ s = n - 1 - r := by
      rw [mem_range] at hs
      refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h ↦ ⟨1, by omega⟩⟩
      rcases c with _ | _ | c
      · omega
      · omega
      · nlinarith
    calc
      ∑ s ∈ range n, (if n ∣ r + s + 1 then (n : K) else 0) * y ^ (r + s + 1) =
          ∑ s ∈ range n, (if s = n - 1 - r then (n : K) * y ^ n else 0) := by
        refine sum_congr rfl fun s hs ↦ ?_
        simp only [hdvd s hs]
        split_ifs with hsr
        · rw [show r + s + 1 = n by omega]
        · rw [zero_mul]
      _ = (n : K) * y ^ n := by
        simp [show n - 1 - r < n by omega]
  calc
    ∑ r ∈ range n, ∑ s ∈ range n, (if n ∣ r + s + 1 then (n : K) else 0) * y ^ (r + s + 1) =
        ∑ r ∈ range n, (n : K) * y ^ n := sum_congr rfl h2
    _ = (n : K) ^ 2 * y ^ n := by
        rw [sum_const, card_range, nsmul_eq_mul]
        ring

/-- **Double-pole rational identity**: for a primitive `n`-th root of unity `ζ` in a field `K` and
`y ^ n ≠ 1`,
`∑ i ∈ range n, ((ζ ^ i * y - 1) ^ 2)⁻¹ = (n : K) * (((n : K) - 1) * y ^ n + 1) / (y ^ n - 1) ^ 2`.
-/
theorem sum_inv_pow_mul_sub_one_sq {n : ℕ} {ζ y : K}
    (hζ : IsPrimitiveRoot ζ n) (hy : y ^ n ≠ 1) :
    ∑ i ∈ range n, ((ζ ^ i * y - 1) ^ 2)⁻¹ =
      (n : K) * (((n : K) - 1) * y ^ n + 1) / (y ^ n - 1) ^ 2 := by
  have hterm (i : ℕ) :
      ((ζ ^ i * y - 1) ^ 2)⁻¹ =
        ζ ^ i * y / (ζ ^ i * y - 1) ^ 2 - (ζ ^ i * y - 1)⁻¹ := by
    have hden := TauCeti.mul_sub_one_ne_zero_of_pow_eq_one
      (by simp [pow_right_comm ζ i n, hζ.pow_eq_one] : (ζ ^ i) ^ n = 1) hy
    field_simp [hden]
    ring
  simp_rw [hterm]
  rw [sum_sub_distrib, hζ.sum_pow_mul_div_pow_mul_sub_one_sq hy,
    hζ.sum_inv_pow_mul_sub_one hy]
  have hyn : y ^ n - 1 ≠ 0 := sub_ne_zero.mpr hy
  field_simp [hyn]
  ring

end PartialFractionsAndDoublePoles

section DifferenceInverse

/-- Over any integral domain `R`, if `x ^ n = 1` and `x ≠ 1`, then
`(x - 1) * ∑ k ∈ range n, (k : R) * x ^ k = (n : R)`. -/
theorem sub_one_mul_sum_mul_pow_eq_natCast {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    {x : R} (hx : x ^ n = 1) (hx1 : x ≠ 1) :
    (x - 1) * ∑ k ∈ range n, (k : R) * x ^ k = (n : R) := by
  have hgs : ∑ k ∈ range n, x ^ k = 0 := by
    have h := geom_sum_mul x n
    rw [hx, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hx1)
  have htel : ∀ m : ℕ,
      (x - 1) * ∑ k ∈ range m, (k : R) * x ^ k =
        ((m : R) - 1) * x ^ m + 1 - ∑ k ∈ range m, x ^ k := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, sum_range_succ, mul_add, ih, pow_succ, Nat.cast_add, Nat.cast_one]
      ring
  rw [htel n, hx, hgs]
  ring

end DifferenceInverse

section PuncturedCotangentSums

variable {K : Type*} [Field K] {n : ℕ} [NeZero n]

/-- In any field `K` (of arbitrary characteristic), if `ζ` is a primitive `n`-th root of unity
(`n ≠ 0`), then `2 * ∑ i ∈ Ico 1 n, (ζ ^ i - 1)⁻¹ = -((n : K) - 1)`. -/
theorem two_mul_sum_Ico_inv_pow_sub_one {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    2 * ∑ i ∈ Ico 1 n, (ζ ^ i - 1)⁻¹ = -((n : K) - 1) := by
  have hrev : ∑ i ∈ Ico 1 n, (ζ ^ i - 1)⁻¹ = ∑ i ∈ Ico 1 n, (ζ ^ (n - i) - 1)⁻¹ := by
    refine (sum_bij (fun i _ ↦ n - i)
      (fun i hi ↦ by rw [mem_Ico] at hi ⊢; omega)
      (fun i hi j hj hij ↦ by rw [mem_Ico] at hi hj; omega)
      (fun k hk ↦ ⟨n - k, by rw [mem_Ico] at hk ⊢; omega, by rw [mem_Ico] at hk; omega⟩)
      (fun _ _ ↦ rfl)).symm
  have hpair : ∀ i ∈ Ico 1 n, (ζ ^ i - 1)⁻¹ + (ζ ^ (n - i) - 1)⁻¹ = -1 := by
    intro i hi
    rw [mem_Ico] at hi
    have hne1 : ζ ^ i - 1 ≠ 0 := sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt (by omega) hi.2)
    have hne2 : ζ ^ (n - i) - 1 ≠ 0 :=
      sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega))
    have hmul : ζ ^ i * ζ ^ (n - i) = 1 := by
      rw [← pow_add, show i + (n - i) = n by omega, hζ.pow_eq_one]
    have hnum : (ζ ^ i - 1) + (ζ ^ (n - i) - 1) = -((ζ ^ i - 1) * (ζ ^ (n - i) - 1)) := by
      linear_combination hmul
    rw [inv_add_inv hne1 hne2, hnum, neg_div, div_self (mul_ne_zero hne1 hne2)]
  calc
    2 * ∑ i ∈ Ico 1 n, (ζ ^ i - 1)⁻¹
      = ∑ i ∈ Ico 1 n, (ζ ^ i - 1)⁻¹ + ∑ i ∈ Ico 1 n, (ζ ^ (n - i) - 1)⁻¹ := by
          rw [two_mul, ← hrev]
    _ = ∑ i ∈ Ico 1 n, ((ζ ^ i - 1)⁻¹ + (ζ ^ (n - i) - 1)⁻¹) := sum_add_distrib.symm
    _ = ∑ _i ∈ Ico 1 n, (-1 : K) := sum_congr rfl hpair
    _ = -((n : K) - 1) := by
          have hn1 : 1 ≤ n := NeZero.one_le
          rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hn1, Nat.cast_one]
          ring

/-- In a field `K` with `(2 : K) ≠ 0`, if `ζ` is a primitive `n`-th root of unity (`n ≠ 0`), then
`∑ i ∈ Ico 1 n, (ζ ^ i - 1)⁻¹ = -((n : K) - 1) / 2`. -/
theorem sum_Ico_inv_pow_sub_one {ζ : K} (hζ : IsPrimitiveRoot ζ n) (h2 : (2 : K) ≠ 0) :
    ∑ i ∈ Ico 1 n, (ζ ^ i - 1)⁻¹ = -((n : K) - 1) / 2 := by
  apply (eq_div_iff h2).mpr
  rw [mul_comm]
  exact hζ.two_mul_sum_Ico_inv_pow_sub_one

/-- **Algebraic Eisenstein--cotangent square sum** (unweighted denominator): in any field `K` (with
no characteristic restriction), if `ζ` is a primitive `n`-th root of unity (`n ≠ 0`), then
`12 * ∑ i ∈ Ico 1 n, ((ζ ^ i - 1) ^ 2)⁻¹ = -(((n : K) - 1) * ((n : K) - 5))`. -/
theorem twelve_mul_sum_Ico_inv_pow_sub_one_sq {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    12 * ∑ i ∈ Ico 1 n, ((ζ ^ i - 1) ^ 2)⁻¹ = -(((n : K) - 1) * ((n : K) - 5)) := by
  have hn0 : (n : K) ≠ 0 := (hζ.neZero' (n := n)).out
  have hpoly1 : (∏ i ∈ range n, (X - C (ζ ^ i))) = (X ^ n - 1 : K[X]) := by
    simpa only [map_pow] using
      prod_sub_pow_eq_pow_sub_one (hζ.map_of_injective C_injective) (X : K[X])
  have hrange : range n = insert 0 (Ico 1 n) := by
    ext j
    simp only [mem_range, mem_insert, mem_Ico]
    have := NeZero.pos n
    omega
  have hprod_split : (∏ i ∈ range n, (X - C (ζ ^ i))) =
      (X - 1) * ∏ i ∈ Ico 1 n, (X - C (ζ ^ i)) := by
    rw [hrange, prod_insert (by simp)]
    simp
  have hgeom_poly : (X ^ n - 1 : K[X]) = (X - 1) * ∑ k ∈ range n, X ^ k :=
    (mul_geom_sum X n).symm
  have hP : (∏ i ∈ Ico 1 n, (X - C (ζ ^ i))) = ∑ k ∈ range n, X ^ k := by
    apply mul_left_cancel₀ (X_sub_C_ne_zero (1 : K))
    simpa only [C_1, ← hprod_split, ← hgeom_poly] using hpoly1
  have hP_comp :
      (∏ i ∈ Ico 1 n, (X + C (1 - ζ ^ i) : K[X])) = ∑ k ∈ range n, (X + 1 : K[X]) ^ k := by
    have hc := congrArg (fun p : K[X] ↦ p.comp (X + 1)) hP
    simp only [Polynomial.prod_comp, Polynomial.sum_comp, sub_comp, X_comp, C_comp, pow_comp] at hc
    refine Eq.trans ?_ hc
    refine prod_congr rfl fun i _ ↦ ?_
    rw [map_sub, C_1]
    ring
  have hbinom_poly : (X : K[X]) * ∑ k ∈ range n, (X + 1 : K[X]) ^ k = (X + 1 : K[X]) ^ n - 1 := by
    have h := mul_geom_sum (X + 1 : K[X]) n
    have hx : (X + 1 : K[X]) - 1 = X := by ring
    rwa [hx] at h
  have hcoeff_rhs (r : ℕ) :
      (∑ k ∈ range n, (X + 1 : K[X]) ^ k).coeff r = (n.choose (r + 1) : K) := by
    have hc := congrArg (fun p : K[X] ↦ p.coeff (r + 1)) hbinom_poly
    rw [mul_comm (X : K[X]) _, coeff_mul_X, coeff_sub, coeff_one,
      ite_eq_right (Nat.succ_ne_zero r), sub_zero, coeff_X_add_one_pow] at hc
    exact hc
  let u : ℕ → K := fun i ↦ (ζ ^ i - 1)⁻¹
  have hfactor (i : ℕ) (hi : i ∈ Ico 1 n) :
      (X + C (1 - ζ ^ i) : K[X]) = C (1 - ζ ^ i) * (1 - C (u i) * X) := by
    rw [mem_Ico] at hi
    have hne : ζ ^ i - 1 ≠ 0 := sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt (by omega) hi.2)
    have hmu : (1 - ζ ^ i) * u i = -1 := by
      dsimp only [u]
      rw [show 1 - ζ ^ i = -(ζ ^ i - 1) by ring, neg_mul, mul_inv_cancel₀ hne]
    calc
      (X + C (1 - ζ ^ i) : K[X])
        = C (1 - ζ ^ i) - C (-1 : K) * X := by rw [map_neg, map_one]; ring
      _ = C (1 - ζ ^ i) - C ((1 - ζ ^ i) * u i) * X := by rw [hmu]
      _ = C (1 - ζ ^ i) * (1 - C (u i) * X) := by rw [map_mul]; ring
  have hprod_const : ∏ i ∈ Ico 1 n, (1 - ζ ^ i) = (n : K) := by
    have hev := congrArg (Polynomial.eval 0) hP_comp
    simp only [eval_prod, eval_add, eval_X, eval_C, zero_add] at hev
    have hrhs0 : (∑ k ∈ range n, (X + 1 : K[X]) ^ k).eval 0 = (n : K) := by
      rw [← coeff_zero_eq_eval_zero, hcoeff_rhs 0, Nat.choose_one_right]
    exact hev.trans hrhs0
  have hunit_poly :
      C (n : K) * ∏ i ∈ Ico 1 n, (1 - C (u i) * X) = ∑ k ∈ range n, (X + 1 : K[X]) ^ k := by
    rw [← hP_comp, ← hprod_const, map_prod, ← prod_mul_distrib]
    exact prod_congr rfl fun i hi ↦ (hfactor i hi).symm
  have hQ_coeff (s : Finset ℕ) :
      (∏ i ∈ s, (1 - C (u i) * X)).coeff 0 = 1 ∧
      (∏ i ∈ s, (1 - C (u i) * X)).coeff 1 = -∑ i ∈ s, u i ∧
      2 * (∏ i ∈ s, (1 - C (u i) * X)).coeff 2 =
        (∑ i ∈ s, u i) ^ 2 - ∑ i ∈ s, u i ^ 2 := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      rw [prod_empty, sum_empty, sum_empty]
      have hc0 : (1 : K[X]).coeff 0 = 1 := by simp
      have hc1 : (1 : K[X]).coeff 1 = 0 := by rw [coeff_one, ite_eq_right one_ne_zero]
      have hc2 : (1 : K[X]).coeff 2 = 0 := by rw [coeff_one, ite_eq_right two_ne_zero]
      rw [hc0, hc1, hc2]
      exact ⟨rfl, by ring, by ring⟩
    | @insert a s has ih =>
      obtain ⟨h0, h1, h2⟩ := ih
      rw [prod_insert has]
      set P := ∏ i ∈ s, (1 - C (u i) * X)
      have hc0 : ((1 - C (u a) * X) * P).coeff 0 = P.coeff 0 := by
        rw [sub_mul, one_mul, mul_assoc, coeff_sub, coeff_C_mul, coeff_X_mul_zero, mul_zero,
          sub_zero]
      have hc1 : ((1 - C (u a) * X) * P).coeff 1 = P.coeff 1 - u a * P.coeff 0 := by
        rw [sub_mul, one_mul, mul_assoc, coeff_sub, coeff_C_mul, coeff_X_mul P 0]
      have hc2 : ((1 - C (u a) * X) * P).coeff 2 = P.coeff 2 - u a * P.coeff 1 := by
        rw [sub_mul, one_mul, mul_assoc, coeff_sub, coeff_C_mul, coeff_X_mul P 1]
      refine ⟨hc0.trans h0, ?_, ?_⟩
      · rw [hc1, h1, h0, sum_insert has]
        ring
      · rw [hc2, sum_insert has, sum_insert has]
        linear_combination h2 - 2 * u a * h1
  obtain ⟨_, hQ1, hQ2⟩ := hQ_coeff (Ico 1 n)
  have hc1_eq : (n : K) * (-∑ i ∈ Ico 1 n, u i) = (n.choose 2 : K) := by
    have hc := congrArg (fun p : K[X] ↦ p.coeff 1) hunit_poly
    rwa [coeff_C_mul, hQ1, hcoeff_rhs 1] at hc
  have hc2_eq : (n : K) * (∏ i ∈ Ico 1 n, (1 - C (u i) * X)).coeff 2 = (n.choose 3 : K) := by
    have hc := congrArg (fun p : K[X] ↦ p.coeff 2) hunit_poly
    rwa [coeff_C_mul, hcoeff_rhs 2] at hc
  have hbinom_int :
      12 * ((n.choose 2 : ℤ) ^ 2) - 24 * (n : ℤ) * (n.choose 3 : ℤ) =
        -(n : ℤ) ^ 2 * ((n : ℤ) - 1) * ((n : ℤ) - 5) := by
    have h2 : 2 * (n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
      rcases n with _ | m
      · simp
      · have hc2 : (m + 1).choose 2 * 2 = (m + 1) * m := by
          have hdesc : (m + 1).descFactorial 2 = (m + 1) * m := by
            simp [Nat.descFactorial_succ]
            ring
          have hfac : Nat.factorial 2 = 2 := rfl
          rw [Nat.choose_eq_descFactorial_div_factorial, hdesc, hfac]
          exact Nat.div_mul_cancel (hdesc ▸ Nat.factorial_dvd_descFactorial (m + 1) 2)
        zify at hc2
        push_cast at hc2 ⊢
        linarith
    have h3 : 6 * (n.choose 3 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
      rcases n with _ | _ | m
      · simp
      · have hc0 : Nat.choose 1 3 = 0 := by decide
        simp [hc0]
      · have hc3 : (m + 2).choose 3 * 6 = (m + 2) * (m + 1) * m := by
          have hdesc : (m + 2).descFactorial 3 = (m + 2) * (m + 1) * m := by
            simp [Nat.descFactorial_succ]
            ring
          have hfac : Nat.factorial 3 = 6 := rfl
          rw [Nat.choose_eq_descFactorial_div_factorial, hdesc, hfac]
          exact Nat.div_mul_cancel (hdesc ▸ Nat.factorial_dvd_descFactorial (m + 2) 3)
        zify at hc3
        push_cast at hc3 ⊢
        linarith
    calc
      12 * ((n.choose 2 : ℤ) ^ 2) - 24 * (n : ℤ) * (n.choose 3 : ℤ)
        = 3 * (2 * (n.choose 2 : ℤ)) ^ 2 - 4 * (n : ℤ) * (6 * (n.choose 3 : ℤ)) := by ring
      _ = 3 * ((n : ℤ) * ((n : ℤ) - 1)) ^ 2 -
            4 * (n : ℤ) * ((n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2)) := by rw [h2, h3]
      _ = -(n : ℤ) ^ 2 * ((n : ℤ) - 1) * ((n : ℤ) - 5) := by ring
  have hbinom_K :
      12 * ((n.choose 2 : K) ^ 2) - 24 * (n : K) * (n.choose 3 : K) =
        -(n : K) ^ 2 * ((n : K) - 1) * ((n : K) - 5) := by
    have h := congrArg (Int.cast (R := K)) hbinom_int
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_natCast,
      Int.cast_ofNat, Int.cast_one] using h
  have hmain :
      (n : K) ^ 2 * (12 * ∑ i ∈ Ico 1 n, u i ^ 2) =
        (n : K) ^ 2 * (-(((n : K) - 1) * ((n : K) - 5))) := by
    calc
      (n : K) ^ 2 * (12 * ∑ i ∈ Ico 1 n, u i ^ 2)
        = 12 * ((n : K) * (-∑ i ∈ Ico 1 n, u i)) ^ 2 -
            12 * (n : K) * ((n : K) * (2 * (∏ i ∈ Ico 1 n, (1 - C (u i) * X)).coeff 2)) := by
          rw [hQ2]
          ring
      _ = 12 * ((n.choose 2 : K) ^ 2) - 24 * (n : K) * (n.choose 3 : K) := by
          rw [hc1_eq]
          linear_combination -24 * (n : K) * hc2_eq
      _ = -(n : K) ^ 2 * ((n : K) - 1) * ((n : K) - 5) := hbinom_K
      _ = (n : K) ^ 2 * (-(((n : K) - 1) * ((n : K) - 5))) := by ring
  have husq : ∑ i ∈ Ico 1 n, u i ^ 2 = ∑ i ∈ Ico 1 n, ((ζ ^ i - 1) ^ 2)⁻¹ :=
    sum_congr rfl fun i _ ↦ by dsimp only [u]; rw [inv_pow]
  rw [← husq]
  exact mul_left_cancel₀ (pow_ne_zero 2 hn0) hmain

/-- **Algebraic Eisenstein--cotangent square sum** (root-weighted numerator): in any field `K` (with
no characteristic restriction), if `ζ` is a primitive `n`-th root of unity (`n ≠ 0`), then
`12 * ∑ i ∈ Ico 1 n, ζ ^ i / (ζ ^ i - 1) ^ 2 = 1 - (n : K) ^ 2`. -/
theorem twelve_mul_sum_Ico_pow_div_pow_sub_one_sq {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    12 * ∑ i ∈ Ico 1 n, ζ ^ i / (ζ ^ i - 1) ^ 2 = 1 - (n : K) ^ 2 := by
  have hterm : ∀ i ∈ Ico 1 n,
      ζ ^ i / (ζ ^ i - 1) ^ 2 = ((ζ ^ i - 1) ^ 2)⁻¹ + (ζ ^ i - 1)⁻¹ := by
    intro i hi
    rw [mem_Ico] at hi
    have hne : ζ ^ i - 1 ≠ 0 := sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt (by omega) hi.2)
    field_simp [hne]
    ring
  rw [sum_congr rfl hterm, sum_add_distrib, mul_add]
  have h12 := hζ.twelve_mul_sum_Ico_inv_pow_sub_one_sq
  have h2 := hζ.two_mul_sum_Ico_inv_pow_sub_one
  linear_combination h12 + 6 * h2

end PuncturedCotangentSums

end IsPrimitiveRoot

module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import Mathlib.NumberTheory.NumberField.Units.Basic
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Ideal.Int

import PaperLib.NumberTheory.Cyclotomic.PrimeAutomorphism
import PaperLib.NumberTheory.RamificationInertia.PrimeSplitting
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import TauCeti.NumberTheory.Cyclotomic.Adjoin

/-!
# Cyclotomic Self-Conjugacy and Prime Ideal Stabilizers

This module develops complex conjugation in cyclotomic fields $\mathbb{Q}(\zeta_k)$,
cyclotomic prime ideal factorization and the Beth--Jungnickel--Lenz stabilizer criterion,
and the arithmetic theory of self-conjugate moduli:

1. **Complex conjugation and unit-modulus cyclotomic integers**: canonical complex conjugation
   `complexConjAut` via $-1 \in (\mathbb{Z}/k\mathbb{Z})^\times$, intertwining complex
   embeddings with `starRingEnd ℂ`, and Kronecker's theorem for unit-modulus elements.
2. **Cyclotomic prime splitting and stabilizer criterion**:
   $g f = \varphi(\mathrm{ordCompl}[p]\, k)$, prime ideal factorization of $(p)$, exact
   ramification criterion $e > 1$, and the Beth--Jungnickel--Lenz criterion characterizing
   $\sigma \in \mathrm{Stab}(P)$.
3. **Self-conjugacy, ideal valuations, and quadratic reciprocity**: prime and composite
   self-conjugacy modulo $k$, even $p$-adic valuations for unramified self-conjugate primes,
   ideal equalities $(y) = (\overline{y})$ and $(y^2) = (n)$ with root-of-unity quotients,
   self-conjugacy of $4 p^2$ for $p \equiv 3 \pmod 8$, and concrete witnesses.

## References

* José Andrés Armario, Ronan Egan, Hadi Kharaghani, Padraig Ó Catháin, *A generalisation of bent
  vectors for Butson Hadamard matrices*, arXiv:2412.16579 (2024) (source licensed under CC BY
  4.0).
-/

public section

open NumberField IsCyclotomicExtension

section ComplexConjugation

namespace IsCyclotomicExtension.Rat

variable (k : ℕ) [NeZero k] (K : Type*) [Field K] [NumberField K]
  [IsCyclotomicExtension {k} ℚ K]

/-- The canonical complex conjugation automorphism in $\mathrm{Gal}(K/\mathbb{Q})$ corresponding to
$-1 \in (\mathbb{Z}/k\mathbb{Z})^\times$ for a $k$-th cyclotomic field $K/\mathbb{Q}$. -/
noncomputable def complexConjAut : Gal(K/ℚ) :=
  (galEquivZMod k K).symm (-1)

/-- Definitional unfolding of `IsCyclotomicExtension.Rat.complexConjAut`. -/
theorem complexConjAut_def : complexConjAut k K = (galEquivZMod k K).symm (-1) := by rfl

/-- Applying `galEquivZMod k K` to `complexConjAut k K` recovers
$-1 \in (\mathbb{Z}/k\mathbb{Z})^\times$. -/
@[simp, grind =]
theorem galEquivZMod_complexConjAut : galEquivZMod k K (complexConjAut k K) = -1 := by
  rw [complexConjAut_def, MulEquiv.apply_symm_apply]

/-- Complex conjugation in $\mathrm{Gal}(K/\mathbb{Q})$ is an involution: $\sigma_*^2 = 1$. -/
@[simp, grind =]
theorem complexConjAut_mul_complexConjAut : complexConjAut k K * complexConjAut k K = 1 := by
  apply (galEquivZMod k K).injective; simp

/-- Complex conjugation in $\mathrm{Gal}(K/\mathbb{Q})$ equals its own inverse. -/
@[simp, grind =]
theorem complexConjAut_inv : (complexConjAut k K)⁻¹ = complexConjAut k K :=
  inv_eq_of_mul_eq_one_left (complexConjAut_mul_complexConjAut k K)

variable {k K}

private lemma coe_smul_ringOfIntegers (σ : Gal(K/ℚ)) (x : 𝓞 K) :
    ((σ • x : 𝓞 K) : K) = σ (x : K) := rfl

/-- On any $k$-th root of unity $x \in K$ ($x^k = 1$), `complexConjAut k K` acts as inversion. -/
theorem complexConjAut_apply_of_pow_eq {x : K} (hx : x ^ k = 1) :
    complexConjAut k K x = x⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [galEquivZMod_apply_of_pow_eq k K (complexConjAut k K) hx, galEquivZMod_complexConjAut,
    ← pow_succ']
  have hzero : ((((-1 : (ZMod k)ˣ) : ZMod k).val + 1 : ℕ) : ZMod k) = 0 := by
    simp [Units.val_neg, Units.val_one]
  obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hzero
  rw [hq, pow_mul, hx, one_pow]

/-- On any $k$-th root of unity $x \in \mathcal{O}_K$ ($x^k = 1$),
$x \cdot (\mathrm{complexConjAut}\,k\,K \bullet x) = 1$. -/
theorem complexConjAut_smul_of_pow_eq {x : 𝓞 K} (hx : x ^ k = 1) :
    x * (complexConjAut k K • x) = 1 := by
  apply FaithfulSMul.algebraMap_injective (𝓞 K) K
  have hxK : (x : K) ^ k = 1 := by
    rw [RingOfIntegers.coe_eq_algebraMap, ← map_pow, hx, map_one]
  have hx_ne : (x : K) ≠ 0 := fun h0 ↦
    zero_ne_one (by rw [h0, zero_pow (NeZero.ne k)] at hxK; exact hxK)
  rw [map_mul, map_one, ← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap,
    coe_smul_ringOfIntegers, complexConjAut_apply_of_pow_eq hxK, mul_inv_cancel₀ hx_ne]

/-- Any complex embedding $\varphi : K \to+* \mathbb{C}$ intertwines `complexConjAut k K` with
complex conjugation `starRingEnd ℂ`. -/
theorem map_complexConjAut (φ : K →+* ℂ) (z : K) :
    φ (complexConjAut k K z) = starRingEnd ℂ (φ z) := by
  let ζ := IsCyclotomicExtension.zeta k ℚ K
  have hζ := IsCyclotomicExtension.zeta_spec k ℚ K
  have heq : (φ.comp (complexConjAut k K).toRingHom).toRatAlgHom =
      ((starRingEnd ℂ).comp φ).toRatAlgHom := by
    apply (hζ.powerBasis ℚ).algHom_ext
    rw [IsPrimitiveRoot.powerBasis_gen]
    change φ (complexConjAut k K ζ) = starRingEnd ℂ (φ ζ)
    rw [complexConjAut_apply_of_pow_eq hζ.pow_eq_one, map_inv₀]
    have hnorm : ‖φ ζ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne k)).mp
      (by rw [← norm_pow, ← map_pow, hζ.pow_eq_one, map_one, norm_one])
    exact (eq_inv_of_mul_eq_one_right (by rw [Complex.mul_conj', hnorm]; norm_num)).symm
  exact AlgHom.congr_fun heq z

/-- Any complex embedding $\varphi : K \to+* \mathbb{C}$ intertwines the action of
`complexConjAut k K` on $\mathcal{O}_K$ with `starRingEnd ℂ`. -/
theorem algebraMap_complexConjAut_smul (φ : K →+* ℂ) (z : 𝓞 K) :
    φ ((complexConjAut k K • z : 𝓞 K) : K) = starRingEnd ℂ (φ (z : K)) := by
  rw [coe_smul_ringOfIntegers, map_complexConjAut]

private lemma algebraMap_mul_complexConjAut_smul (φ : K →+* ℂ) (y : 𝓞 K) :
    φ ((y * (complexConjAut k K • y) : 𝓞 K) : K) = ((‖φ (y : K)‖ ^ 2 : ℝ) : ℂ) := by
  rw [RingOfIntegers.coe_eq_algebraMap, map_mul, map_mul, ← RingOfIntegers.coe_eq_algebraMap,
    ← RingOfIntegers.coe_eq_algebraMap, algebraMap_complexConjAut_smul, Complex.mul_conj',
    Complex.ofReal_pow]

/-- If $u \in \mathcal{O}_K$ satisfies $u \cdot (\sigma_* \bullet u) = 1$, then $u$ is a root of
unity of order dividing $k$ (if $k$ is even) or $2 k$ (if $k$ is odd). -/
theorem pow_eq_one_of_mul_complexConjAut_eq_one {u : 𝓞 K}
    (hu : u * (complexConjAut k K • u) = 1) :
    u ^ (if Even k then k else 2 * k) = 1 := by
  let u₀ : (𝓞 K)ˣ := ⟨u, complexConjAut k K • u, hu, mul_comm u _ ▸ hu⟩
  have hu_tors : u₀ ∈ NumberField.Units.torsion K := by
    rw [NumberField.Units.mem_torsion]
    intro w
    have hsq : (w (u₀ : K)) ^ 2 = 1 := by
      rw [← InfinitePlace.norm_embedding_eq w (u₀ : K)]
      apply Complex.ofReal_injective
      have hLHS := algebraMap_mul_complexConjAut_smul (k := k) (InfinitePlace.embedding w) u
      have huK : ((u * (complexConjAut k K • u) : 𝓞 K) : K) = 1 := by simp [hu]
      rw [huK, map_one] at hLHS
      rw [Complex.ofReal_one]
      change ((‖InfinitePlace.embedding w (u : K)‖ ^ 2 : ℝ) : ℂ) = 1
      exact hLHS.symm
    have hpos : 0 ≤ w (u₀ : K) := apply_nonneg _ _
    nlinarith
  have hpow := NumberField.Units.pow_torsionOrder_eq_one K hu_tors
  rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := k) (K := K)] at hpow
  have hval := congrArg Units.val hpow
  rwa [Units.val_pow_eq_pow_val, Units.val_one] at hval

/-- Kronecker's theorem on $\mathcal{O}_K$ for even $k$: if $u \in \mathcal{O}_K$ satisfies
$u \cdot (\sigma_* \bullet u) = 1$ and $k$ is even, then $u = \zeta^t$ for any primitive $k$-th
root of unity $\zeta \in \mathcal{O}_K$. -/
theorem eq_pow_of_mul_complexConjAut_eq_one_of_even (hk : Even k) {ζ u : 𝓞 K}
    (hζ : IsPrimitiveRoot (ζ : K) k) (hu : u * (complexConjAut k K • u) = 1) :
    ∃ t : ℕ, u = ζ ^ t := by
  have hu_pow : u ^ k = 1 := by simpa [hk] using pow_eq_one_of_mul_complexConjAut_eq_one hu
  have hζ_int : IsPrimitiveRoot ζ k :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap (𝓞 K) K) hζ RingOfIntegers.coe_injective
  obtain ⟨t, -, ht⟩ := hζ_int.eq_pow_of_pow_eq_one hu_pow
  exact ⟨t, ht.symm⟩

/-- Kronecker's theorem on $\mathcal{O}_K$: if $u \in \mathcal{O}_K$ satisfies
$u \cdot (\sigma_* \bullet u) = 1$, then $u = \pm \zeta^t$ for any primitive $k$-th root of unity
$\zeta \in \mathcal{O}_K$. -/
theorem eq_or_neg_eq_pow_of_mul_complexConjAut_eq_one {ζ u : 𝓞 K}
    (hζ : IsPrimitiveRoot (ζ : K) k) (hu : u * (complexConjAut k K • u) = 1) :
    ∃ (s : Bool) (t : ℕ), u = (if s then 1 else -1) * ζ ^ t := by
  by_cases hk : Even k
  · obtain ⟨t, rfl⟩ := eq_pow_of_mul_complexConjAut_eq_one_of_even hk hζ hu
    exact ⟨true, t, by simp⟩
  · have hu_pow : u ^ (2 * k) = 1 := by
      simpa [hk] using pow_eq_one_of_mul_complexConjAut_eq_one hu
    have hsq : (u ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm k 2, hu_pow]
    have hζ_int : IsPrimitiveRoot ζ k :=
      IsPrimitiveRoot.of_map_of_injective (f := algebraMap (𝓞 K) K) hζ
        RingOfIntegers.coe_injective
    rcases sq_eq_one_iff.mp hsq with huk | huk
    · obtain ⟨t, -, ht⟩ := hζ_int.eq_pow_of_pow_eq_one huk
      exact ⟨true, t, by simp [ht]⟩
    · have hk_odd : Odd k := Nat.not_even_iff_odd.mp hk
      have hneg : (-u) ^ k = 1 := by
        rw [neg_pow, hk_odd.neg_one_pow, huk, mul_neg_one, neg_neg]
      obtain ⟨t, -, ht⟩ := hζ_int.eq_pow_of_pow_eq_one hneg
      exact ⟨false, t, by simp [neg_eq_iff_eq_neg.mp ht.symm]⟩

end IsCyclotomicExtension.Rat

namespace Complex

private lemma lift_mem_adjoin_to_ringOfIntegers {k : ℕ} [NeZero k] {ζ z : ℂ}
    (hζ : IsPrimitiveRoot ζ k) (hz : z ∈ Algebra.adjoin ℤ ({ζ} : Set ℂ)) :
    let F := cyclotomicIntermediateField k
    ∃ y : 𝓞 F, ((y : F) : ℂ) = z := by
  intro F
  let ζF : F := ⟨ζ, mem_cyclotomicIntermediateField_of_pow_eq_one hζ.pow_eq_one⟩
  have hζF : IsPrimitiveRoot ζF k :=
    IsPrimitiveRoot.of_map_of_injective (f := F.val) hζ Subtype.coe_injective
  have hle : Algebra.adjoin ℤ ({ζ} : Set ℂ) ≤
      (Algebra.adjoin ℤ ({ζF} : Set F)).map (IsScalarTower.toAlgHom ℤ F ℂ) := by
    rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact ⟨ζF, Algebra.subset_adjoin rfl, rfl⟩
  obtain ⟨y₀, hy₀_mem, hy₀_eq⟩ := hle hz
  have hy₀_int : IsIntegral ℤ y₀ := Algebra.adjoin_induction
    (fun _ hx ↦ hx ▸ hζF.isIntegral (NeZero.pos k)) (fun _ ↦ isIntegral_algebraMap)
    (fun _ _ _ _ hx hy ↦ hx.add hy) (fun _ _ _ _ hx hy ↦ hx.mul hy) hy₀_mem
  exact ⟨⟨y₀, hy₀_int⟩, hy₀_eq⟩

private lemma mul_complexConjAut_eq_natCast_of_norm_sq {k : ℕ} [NeZero k] {z : ℂ}
    {n : ℕ} (hnorm : z * starRingEnd ℂ z = (n : ℂ))
    (u : 𝓞 (cyclotomicIntermediateField k))
    (hu_eq : ((u : cyclotomicIntermediateField k) : ℂ) = z) :
    have : IsCyclotomicExtension {k} ℚ (cyclotomicIntermediateField k) :=
      isCyclotomicExtension_cyclotomicIntermediateField k
    have : NumberField (cyclotomicIntermediateField k) :=
      IsCyclotomicExtension.numberField {k} ℚ _
    u * (IsCyclotomicExtension.Rat.complexConjAut k (cyclotomicIntermediateField k) • u) =
      (n : 𝓞 (cyclotomicIntermediateField k)) := by
  have : IsCyclotomicExtension {k} ℚ (cyclotomicIntermediateField k) :=
    isCyclotomicExtension_cyclotomicIntermediateField k
  have : NumberField (cyclotomicIntermediateField k) :=
    IsCyclotomicExtension.numberField {k} ℚ _
  apply FaithfulSMul.algebraMap_injective (𝓞 (cyclotomicIntermediateField k))
    (cyclotomicIntermediateField k)
  apply Subtype.val_injective
  change (cyclotomicIntermediateField k).val.toRingHom
      ((u * (IsCyclotomicExtension.Rat.complexConjAut k _ • u) : 𝓞 _) : _) =
    (cyclotomicIntermediateField k).val.toRingHom
      (((n : 𝓞 (cyclotomicIntermediateField k)) : cyclotomicIntermediateField k))
  rw [RingOfIntegers.coe_eq_algebraMap, map_mul, map_mul, ← RingOfIntegers.coe_eq_algebraMap,
    ← RingOfIntegers.coe_eq_algebraMap,
    IsCyclotomicExtension.Rat.algebraMap_complexConjAut_smul]
  have hu' : (cyclotomicIntermediateField k).val.toRingHom (u : _) = z := hu_eq
  rw [hu', hnorm]
  simp

private lemma lift_unit_of_norm_eq_one {k : ℕ} [NeZero k] {ζ z : ℂ}
    (hζ : IsPrimitiveRoot ζ k) (hz : z ∈ Algebra.adjoin ℤ ({ζ} : Set ℂ)) (hnorm : ‖z‖ = 1) :
    let F := cyclotomicIntermediateField k
    have : IsCyclotomicExtension {k} ℚ F := isCyclotomicExtension_cyclotomicIntermediateField k
    have : NumberField F := IsCyclotomicExtension.numberField {k} ℚ F
    ∃ u ζint : 𝓞 F, ((u : F) : ℂ) = z ∧ ((ζint : F) : ℂ) = ζ ∧
      IsPrimitiveRoot (ζint : F) k ∧
      u * (IsCyclotomicExtension.Rat.complexConjAut k F • u) = 1 := by
  intro F _ _
  obtain ⟨u, hu_eq⟩ := lift_mem_adjoin_to_ringOfIntegers hζ hz
  let ζF : F := ⟨ζ, mem_cyclotomicIntermediateField_of_pow_eq_one hζ.pow_eq_one⟩
  have hζF : IsPrimitiveRoot ζF k :=
    IsPrimitiveRoot.of_map_of_injective (f := F.val) hζ Subtype.coe_injective
  have hzz : z * starRingEnd ℂ z = ((1 : ℕ) : ℂ) := by
    rw [Complex.mul_conj', hnorm, Complex.ofReal_one, one_pow, Nat.cast_one]
  exact ⟨u, ⟨ζF, hζF.isIntegral (NeZero.pos k)⟩, hu_eq, rfl, hζF,
    by simpa using mul_complexConjAut_eq_natCast_of_norm_sq hzz u hu_eq⟩

/-- Kronecker's theorem in $\mathbb{C}$: any element $z \in \mathbb{Z}[\zeta]$ with $|z| = 1$ for
a primitive $k$-th root of unity $\zeta \in \mathbb{C}$ satisfies $z = \pm \zeta^t$. -/
theorem eq_or_neg_eq_pow_of_mem_adjoin_of_norm_eq_one {k : ℕ} [NeZero k] {ζ z : ℂ}
    (hζ : IsPrimitiveRoot ζ k) (hz : z ∈ Algebra.adjoin ℤ ({ζ} : Set ℂ)) (hnorm : ‖z‖ = 1) :
    ∃ (s : Bool) (t : ℕ), z = (if s then (1 : ℂ) else -1) * ζ ^ t := by
  let F := cyclotomicIntermediateField k
  have : IsCyclotomicExtension {k} ℚ F := isCyclotomicExtension_cyclotomicIntermediateField k
  have : NumberField F := IsCyclotomicExtension.numberField {k} ℚ F
  obtain ⟨u, ζint, hu_eq, hζ_eq, hζF, hu_conj⟩ := lift_unit_of_norm_eq_one hζ hz hnorm
  obtain ⟨s, t, hst⟩ :=
    IsCyclotomicExtension.Rat.eq_or_neg_eq_pow_of_mul_complexConjAut_eq_one
      (ζ := ζint) hζF hu_conj
  let φ : 𝓞 F →+* ℂ := F.val.toRingHom.comp (algebraMap (𝓞 F) F)
  have hval := congrArg φ hst
  have hφu : φ u = z := hu_eq
  have hφζ : φ ζint = ζ := hζ_eq
  rcases s with _ | _
  · exact ⟨false, t, by simpa [hφu, hφζ] using hval⟩
  · exact ⟨true, t, by simpa [hφu, hφζ] using hval⟩

/-- Kronecker's theorem in $\mathbb{C}$ for even $k$: any element $z \in \mathbb{Z}[\zeta]$ with
$|z| = 1$ for a primitive $k$-th root of unity $\zeta \in \mathbb{C}$ satisfies $z = \zeta^t$. -/
theorem eq_pow_of_mem_adjoin_of_norm_eq_one_of_even {k : ℕ} [NeZero k] (hk : Even k) {ζ z : ℂ}
    (hζ : IsPrimitiveRoot ζ k) (hz : z ∈ Algebra.adjoin ℤ ({ζ} : Set ℂ)) (hnorm : ‖z‖ = 1) :
    ∃ t : ℕ, z = ζ ^ t := by
  let F := cyclotomicIntermediateField k
  have : IsCyclotomicExtension {k} ℚ F := isCyclotomicExtension_cyclotomicIntermediateField k
  have : NumberField F := IsCyclotomicExtension.numberField {k} ℚ F
  obtain ⟨u, ζint, hu_eq, hζ_eq, hζF, hu_conj⟩ := lift_unit_of_norm_eq_one hζ hz hnorm
  obtain ⟨t, ht⟩ :=
    IsCyclotomicExtension.Rat.eq_pow_of_mul_complexConjAut_eq_one_of_even hk
      (ζ := ζint) hζF hu_conj
  let φ : 𝓞 F →+* ℂ := F.val.toRingHom.comp (algebraMap (𝓞 F) F)
  have hval := congrArg φ ht
  have hφu : φ u = z := hu_eq
  have hφζ : φ ζint = ζ := hζ_eq
  exact ⟨t, by simpa [hφu, hφζ] using hval⟩

end Complex

end ComplexConjugation

section PrimeSplittingAndBJL

namespace IsCyclotomicExtension.Rat

open Ideal
open scoped Pointwise

private lemma span_prime_isPrime (p : ℕ) [Fact p.Prime] :
    (Ideal.span {(p : ℤ)}).IsPrime :=
  Int.ideal_span_isMaximal_of_prime p |>.isPrime

private lemma not_dvd_of_factorization_eq_zero {p k : ℕ} [hp : Fact p.Prime] (hk : k ≠ 0)
    (hr : k.factorization p = 0) : ¬ p ∣ k := fun hpk ↦ by
  have := (Nat.Prime.dvd_iff_one_le_factorization hp.out hk).mp hpk
  omega

/-- For a prime $p$ and $k \ne 0$, the ramification index of $(p)$ in the ring of integers of a
$k$-th cyclotomic field $K/\mathbb{Q}$ equals $\varphi(\mathrm{ordProj}[p]\, k)$. -/
theorem ramificationIdxIn_eq_totient_ordProj (k : ℕ) [NeZero k] (K : Type*) [Field K]
    [NumberField K] [IsCyclotomicExtension {k} ℚ K] (p : ℕ) [hp : Fact p.Prime] :
    (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 K) = (ordProj[p] k).totient := by
  have hm : ¬ p ∣ ordCompl[p] k := Nat.not_dvd_ordCompl hp.out (NeZero.ne k)
  cases hr : k.factorization p with
  | zero =>
    rw [ramificationIdxIn_eq_of_not_dvd p K
      (not_dvd_of_factorization_eq_zero (NeZero.ne k) hr)]
    simp
  | succ s =>
    have hsplit : k = p ^ (s + 1) * ordCompl[p] k :=
      hr ▸ (Nat.ordProj_mul_ordCompl_eq_self k p).symm
    rw [ramificationIdxIn_eq k K hsplit hm, Nat.totient_prime_pow_succ hp.out]

/-- For a prime $p$ and $k \ne 0$, the inertia degree of $(p)$ in the ring of integers of a $k$-th
cyclotomic field $K/\mathbb{Q}$ equals $\mathrm{ord}_{\mathrm{ordCompl}[p]\, k}(p)$. -/
theorem inertiaDegIn_eq_orderOf_ordCompl (k : ℕ) [NeZero k] (K : Type*) [Field K]
    [NumberField K] [IsCyclotomicExtension {k} ℚ K] (p : ℕ) [hp : Fact p.Prime] :
    (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 K) = orderOf (p : ZMod (ordCompl[p] k)) := by
  have hm : ¬ p ∣ ordCompl[p] k := Nat.not_dvd_ordCompl hp.out (NeZero.ne k)
  cases hr : k.factorization p with
  | zero =>
    rw [pow_zero, Nat.div_one,
      inertiaDegIn_eq_of_not_dvd p K (not_dvd_of_factorization_eq_zero (NeZero.ne k) hr)]
  | succ s =>
    have hm' : ¬ p ∣ k / p ^ (s + 1) := hr ▸ hm
    have hsplit' : k = p ^ (s + 1) * (k / p ^ (s + 1)) := by
      have h := (Nat.ordProj_mul_ordCompl_eq_self k p).symm; rwa [hr] at h
    rw [inertiaDegIn_eq k K hsplit' hm']

/-- In a $k$-th cyclotomic field $K/\mathbb{Q}$ ($k \ne 0$), for any prime $p$, the number of prime
ideals $g$ of $\mathcal{O}_K$ lying over $(p)$ and the inertia degree
$f = \mathrm{ord}_{\mathrm{ordCompl}[p]\, k}(p)$ satisfy $g f = \varphi(\mathrm{ordCompl}[p]\, k)$.
-/
theorem primesOver_ncard_mul_orderOf_eq_totient (k : ℕ) [NeZero k] (K : Type*) [Field K]
    [NumberField K] [IsCyclotomicExtension {k} ℚ K] (p : ℕ) [hp : Fact p.Prime] :
    ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard *
        orderOf (p : ZMod (ordCompl[p] k)) = (ordCompl[p] k).totient := by
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {k} ℚ K
  have : (Ideal.span {(p : ℤ)}).IsPrime := span_prime_isPrime p
  have hfund := Ideal.ramificationIdxIn_mul_inertiaDegIn_mul_ncard_primesOver ℤ ℚ K (𝓞 K)
    (Ideal.span {(p : ℤ)})
  rw [ramificationIdxIn_eq_totient_ordProj k K p, inertiaDegIn_eq_orderOf_ordCompl k K p,
    IsCyclotomicExtension.Rat.finrank k K] at hfund
  have htot : k.totient = (ordProj[p] k).totient * (ordCompl[p] k).totient := by
    have hcop : (ordProj[p] k).Coprime (ordCompl[p] k) :=
      (Nat.coprime_ordCompl hp.out (NeZero.ne k)).pow_left _
    rw [← Nat.totient_mul hcop, Nat.ordProj_mul_ordCompl_eq_self]
  rw [htot, mul_assoc] at hfund
  have hpos : 0 < (ordProj[p] k).totient := Nat.totient_pos.mpr (pow_pos hp.out.pos _)
  exact mul_comm _ _ |>.trans (Nat.eq_of_mul_eq_mul_left hpos hfund)

/-- Prime ideal factorization of $(p)\mathcal{O}_K$ in a $k$-th cyclotomic field $K/\mathbb{Q}$
($k \ne 0$): $(p)\mathcal{O}_K = \bigl(\prod_{P \mid p} P\bigr)^{\varphi(\mathrm{ordProj}[p]\, k)}$.
-/
theorem map_span_prime_eq_prod_primesOver (k : ℕ) [NeZero k] (K : Type*) [Field K]
    [NumberField K] [IsCyclotomicExtension {k} ℚ K] (p : ℕ) [Fact p.Prime] :
    (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 K)) =
      (∏ P ∈ ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).toFinset, P) ^
        (ordProj[p] k).totient := by
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {k} ℚ K
  have : (Ideal.span {(p : ℤ)}).IsPrime := span_prime_isPrime p
  have hmap := Ideal.map_algebraMap_eq_finprod_pow_of_isIntegralClosure ℤ ℚ K (𝓞 K)
    (Ideal.span {(p : ℤ)})
  rw [hmap, finprod_mem_eq_toFinset_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun P hP ↦ ?_
  rw [Set.mem_toFinset] at hP
  have : P.IsPrime := hP.1
  have : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx_of_isGalois ℤ ℚ K (𝓞 K)
    (Ideal.span {(p : ℤ)}) P, ramificationIdxIn_eq_totient_ordProj k K p]

/-- For a prime $p$ and $k \ne 0$, the prime $(p)$ ramifies in $\mathbb{Q}(\zeta_k)$
($e > 1$) if and only if $4 \mid k$ (when $p = 2$) or $p \mid k$ (when $p \ne 2$). -/
theorem one_lt_ramificationIdxIn_iff (k : ℕ) [NeZero k] (K : Type*) [Field K]
    [NumberField K] [IsCyclotomicExtension {k} ℚ K] (p : ℕ) [hp : Fact p.Prime] :
    1 < (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 K) ↔
      if p = 2 then 4 ∣ k else p ∣ k := by
  rw [ramificationIdxIn_eq_totient_ordProj k K p]
  by_cases hp2 : p = 2
  · subst hp2
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, show ((4 : ℕ) ∣ k ↔ 2 ≤ k.factorization 2) by
      simpa using Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (NeZero.ne k) (k := 2)]
    cases hr : k.factorization 2 with
    | zero => simp
    | succ s =>
      rw [Nat.totient_prime_pow_succ Nat.prime_two]
      cases s with
      | zero => simp
      | succ s' => simp [Nat.one_lt_two_pow (by omega : s' + 1 ≠ 0)]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp2, show (p ∣ k ↔ 1 ≤ k.factorization p) by
      simpa using Nat.Prime.pow_dvd_iff_le_factorization hp.out (NeZero.ne k) (k := 1)]
    cases hr : k.factorization p with
    | zero => simp
    | succ s =>
      rw [Nat.totient_prime_pow_succ hp.out]
      have h1 : 1 ≤ p ^ s := Nat.one_le_pow s p hp.out.pos
      have h2 : 2 ≤ p - 1 := by have := hp.out.two_le; omega
      simp [show 1 < p ^ s * (p - 1) by nlinarith]

private lemma restrictNormal_smul_under {K : Type*} [Field K] [NumberField K]
    (F : IntermediateField ℚ K) [IsGalois ℚ F] (σ : Gal(K/ℚ)) (P : Ideal (𝓞 K)) :
    σ.restrictNormal F • P.under (𝓞 F) = (σ • P).under (𝓞 F) := by
  ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_under, Ideal.mem_under,
    Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have hcomm : algebraMap (𝓞 F) (𝓞 K) ((σ.restrictNormal F)⁻¹ • x) =
      σ⁻¹ • algebraMap (𝓞 F) (𝓞 K) x := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    rw [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 K) K,
      IsScalarTower.algebraMap_apply (𝓞 F) F K]
    have h1 : (((σ.restrictNormal F)⁻¹ • x : 𝓞 F) : F) = (σ.restrictNormal F)⁻¹ (x : F) := rfl
    have h2 : ((σ⁻¹ • algebraMap (𝓞 F) (𝓞 K) x : 𝓞 K) : K) =
        σ⁻¹ ((algebraMap (𝓞 F) (𝓞 K) x : 𝓞 K) : K) := rfl
    have hinv : (σ.restrictNormal F)⁻¹ = σ⁻¹.restrictNormal F :=
      (map_inv (AlgEquiv.restrictNormalHom F) σ).symm
    rw [← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap, h1, h2, hinv,
      AlgEquiv.restrictNormal_commutes σ⁻¹ F (x : F), RingOfIntegers.coe_eq_algebraMap,
      ← IsScalarTower.algebraMap_apply (𝓞 F) F K, IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 K) K,
      ← RingOfIntegers.coe_eq_algebraMap]
  rw [hcomm]

/-- Beth--Jungnickel--Lenz (VI.15) stabilizer criterion: for $k \ne 0$, a prime $p$, a maximal
ideal $P \subset \mathcal{O}_K$ above $(p)$, and a primitive $\mathrm{ordCompl}[p]\, k$-th root of
unity $\zeta_m \in K$, an automorphism $\sigma \in \mathrm{Gal}(K/\mathbb{Q})$ stabilizes $P$ if
and only if $\sigma(\zeta_m) = \zeta_m^{p^j}$ for some $j \in \mathbb{N}$. -/
theorem stabilizer_iff_exists_apply_pow_prime_pow (k : ℕ) [NeZero k] (K : Type*) [Field K]
    [NumberField K] [IsCyclotomicExtension {k} ℚ K] (p : ℕ) [hp : Fact p.Prime]
    (P : Ideal (𝓞 K)) [P.IsMaximal] [P.LiesOver (Ideal.span {(p : ℤ)})]
    {ζₘ : K} (hζₘ : IsPrimitiveRoot ζₘ (ordCompl[p] k)) (σ : Gal(K/ℚ)) :
    σ ∈ MulAction.stabilizer Gal(K/ℚ) P ↔ ∃ j : ℕ, σ ζₘ = ζₘ ^ (p ^ j) := by
  let m := ordCompl[p] k
  have hm_ne : m ≠ 0 := (Nat.ordCompl_pos p (NeZero.ne k)).ne'
  have : NeZero m := ⟨hm_ne⟩
  have hm_not : ¬ p ∣ m := Nat.not_dvd_ordCompl hp.out (NeZero.ne k)
  have hm_cop : p.Coprime m := hp.out.coprime_iff_not_dvd.mpr hm_not
  let Fₘ := IntermediateField.adjoin ℚ ({ζₘ} : Set K)
  have : IsCyclotomicExtension {m} ℚ Fₘ := hζₘ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : NumberField Fₘ := IsCyclotomicExtension.numberField {m} ℚ Fₘ
  have : IsGalois ℚ Fₘ := IsCyclotomicExtension.isGalois {m} ℚ Fₘ
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {k} ℚ K
  have : (Ideal.span {(p : ℤ)}).IsPrime := span_prime_isPrime p
  let Pₘ : Ideal (𝓞 Fₘ) := P.under (𝓞 Fₘ)
  have : Pₘ.IsPrime := Ideal.IsPrime.under (𝓞 Fₘ) P
  have : Pₘ.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Pₘ (Ideal.span {(p : ℤ)})
  have hcard : (Pₘ.primesOver (𝓞 K)).ncard = 1 := by
    have hgF := primesOver_ncard_mul_orderOf_eq_totient m Fₘ p
    rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd m hp.out).mpr (Or.inr hm_not)] at hgF
    have hgK := primesOver_ncard_mul_orderOf_eq_totient k K p
    have htot_ne : m.totient ≠ 0 := (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm_ne)).ne'
    have hgK_ne : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard ≠ 0 := fun h0 ↦
      htot_ne (by rw [h0, zero_mul] at hgK; exact hgK.symm)
    have hord_pos : 0 < orderOf (p : ZMod m) := Nat.pos_of_ne_zero fun h0 ↦
      htot_ne (by rw [h0, mul_zero] at hgK; exact hgK.symm)
    have hmul := Ideal.ncard_primesOver_mul_ncard_primesOver (A := ℤ) (p := Ideal.span {(p : ℤ)})
      Pₘ Gal(Fₘ/ℚ) (𝓞 K) Gal(K/ℚ)
    rw [Nat.eq_of_mul_eq_mul_right hord_pos (hgF.trans hgK.symm)] at hmul
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hgK_ne) (hmul.trans (mul_one _).symm)
  have hstab : σ ∈ MulAction.stabilizer Gal(K/ℚ) P ↔
      σ.restrictNormal Fₘ ∈ MulAction.stabilizer Gal(Fₘ/ℚ) Pₘ := by
    rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff]
    refine ⟨fun hσ ↦ by rw [restrictNormal_smul_under Fₘ σ P, hσ], fun hσ ↦ ?_⟩
    have hunder : (σ • P).under (𝓞 Fₘ) = Pₘ := by rw [← restrictNormal_smul_under Fₘ σ P, hσ]
    have hprime : (σ • P).IsPrime := (Ideal.IsPrime.smul_iff σ).mpr inferInstance
    obtain ⟨Q, hQ⟩ := Set.ncard_eq_one.mp hcard
    have h1 : σ • P ∈ Pₘ.primesOver (𝓞 K) := ⟨hprime, ⟨hunder.symm⟩⟩
    have h2 : P ∈ Pₘ.primesOver (𝓞 K) := ⟨inferInstance, inferInstance⟩
    rw [hQ, Set.mem_singleton_iff] at h1 h2
    exact h1.trans h2.symm
  rw [hstab]
  have hzpow : σ.restrictNormal Fₘ ∈ MulAction.stabilizer Gal(Fₘ/ℚ) Pₘ ↔
      ∃ j : ℕ, galEquivZMod m Fₘ (σ.restrictNormal Fₘ) = (ZMod.unitOfCoprime p hm_cop) ^ j := by
    have hmem : σ.restrictNormal Fₘ ∈ MulAction.stabilizer Gal(Fₘ/ℚ) Pₘ ↔
        galEquivZMod m Fₘ (σ.restrictNormal Fₘ) ∈
          (galEquivZMod m Fₘ).mapSubgroup (MulAction.stabilizer Gal(Fₘ/ℚ) Pₘ) := by
      simp [MulEquiv.mapSubgroup_apply]
    rw [hmem, galEquivZMod_stabilizer m Fₘ p Pₘ hm_cop, ← mem_powers_iff_mem_zpowers,
      Submonoid.mem_powers_iff]
    simp only [eq_comm]
  rw [hzpow]
  let ζₘF : Fₘ := ⟨ζₘ, IntermediateField.mem_adjoin_simple_self ℚ ζₘ⟩
  have hζₘF : IsPrimitiveRoot ζₘF m :=
    IsPrimitiveRoot.of_map_of_injective (f := Fₘ.val) hζₘ Subtype.coe_injective
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_⟩
    have hact := galEquivZMod_apply_of_pow_eq m Fₘ (σ.restrictNormal Fₘ) hζₘF.pow_eq_one
    have hmod : (galEquivZMod m Fₘ (σ.restrictNormal Fₘ) : ZMod m).val ≡ p ^ j [MOD m] := by
      rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, hj, Units.val_pow_eq_pow_val,
        ZMod.coe_unitOfCoprime, Nat.cast_pow]
    rw [pow_eq_pow_of_modEq hmod hζₘF.pow_eq_one] at hact
    have hK := congrArg (algebraMap Fₘ K) hact
    rwa [AlgEquiv.restrictNormal_commutes, map_pow] at hK
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_⟩
    have hF : (σ.restrictNormal Fₘ) ζₘF = ζₘF ^ (p ^ j) := by
      apply Subtype.val_injective
      change algebraMap Fₘ K ((σ.restrictNormal Fₘ) ζₘF) = algebraMap Fₘ K (ζₘF ^ (p ^ j))
      rw [AlgEquiv.restrictNormal_commutes, map_pow]; exact hj
    rw [galEquivZMod_apply_of_pow_eq m Fₘ (σ.restrictNormal Fₘ) hζₘF.pow_eq_one] at hF
    have hmod := (hζₘF.isOfFinOrder hm_ne).pow_inj_mod.mp hF
    rw [← hζₘF.eq_orderOf, ← ZMod.natCast_eq_natCast_iff'] at hmod
    exact Units.ext (by simpa [ZMod.coe_unitOfCoprime] using hmod)

/-- Specialization of BJL VI.15 to `complexConjAut k K`: complex conjugation stabilizes $P$ above
$(p)$ if and only if $\sigma_*(\zeta_m) = \zeta_m^{p^j}$ for some $j \in \mathbb{N}$. -/
theorem complexConjAut_mem_stabilizer_iff_exists_apply_pow (k : ℕ) [NeZero k] (K : Type*)
    [Field K] [NumberField K] [IsCyclotomicExtension {k} ℚ K] (p : ℕ) [Fact p.Prime]
    (P : Ideal (𝓞 K)) [P.IsMaximal] [P.LiesOver (Ideal.span {(p : ℤ)})]
    {ζₘ : K} (hζₘ : IsPrimitiveRoot ζₘ (ordCompl[p] k)) :
    complexConjAut k K ∈ MulAction.stabilizer Gal(K/ℚ) P ↔
      ∃ j : ℕ, complexConjAut k K ζₘ = ζₘ ^ (p ^ j) :=
  stabilizer_iff_exists_apply_pow_prime_pow k K p P hζₘ (complexConjAut k K)

/-- Arithmetic specialization of BJL VI.15: `complexConjAut k K` stabilizes $P$ above $(p)$ if and
only if $p^j \equiv -1 \pmod{\mathrm{ordCompl}[p]\, k}$ for some $j \in \mathbb{N}$. -/
theorem complexConjAut_mem_stabilizer_iff_exists_pow_eq_neg_one (k : ℕ) [NeZero k] (K : Type*)
    [Field K] [NumberField K] [IsCyclotomicExtension {k} ℚ K] (p : ℕ) [Fact p.Prime]
    (P : Ideal (𝓞 K)) [P.IsMaximal] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    complexConjAut k K ∈ MulAction.stabilizer Gal(K/ℚ) P ↔
      ∃ j : ℕ, (p : ZMod (ordCompl[p] k)) ^ j = -1 := by
  let ζ := IsCyclotomicExtension.zeta k ℚ K
  have hζ := IsCyclotomicExtension.zeta_spec k ℚ K
  let ζₘ := ζ ^ (ordProj[p] k)
  have hζₘ : IsPrimitiveRoot ζₘ (ordCompl[p] k) :=
    hζ.pow (NeZero.pos k) (Nat.ordProj_mul_ordCompl_eq_self k p).symm
  rw [complexConjAut_mem_stabilizer_iff_exists_apply_pow k K p P hζₘ]
  have hζₘ_pow : ζₘ ^ k = 1 := by
    obtain ⟨q, hq⟩ := Nat.ordCompl_dvd k p; nth_rw 1 [hq]; rw [pow_mul, hζₘ.pow_eq_one, one_pow]
  have hζₘ_ne : ζₘ ≠ 0 := hζₘ.ne_zero (Nat.ordCompl_pos p (NeZero.ne k)).ne'
  refine exists_congr fun j ↦ ?_
  have heq : ζₘ⁻¹ = ζₘ ^ (p ^ j) ↔ ζₘ ^ (p ^ j + 1) = 1 :=
    ⟨fun h ↦ by rw [pow_succ, ← h, inv_mul_cancel₀ hζₘ_ne],
     fun h ↦ by rw [pow_succ] at h; exact (eq_inv_of_mul_eq_one_left h).symm⟩
  rw [complexConjAut_apply_of_pow_eq hζₘ_pow, heq, hζₘ.pow_eq_one_iff_dvd,
    ← ZMod.natCast_eq_zero_iff]
  push_cast
  exact add_eq_zero_iff_eq_neg

end IsCyclotomicExtension.Rat

end PrimeSplittingAndBJL

section SelfConjugacy

namespace Nat

/-- A prime $p$ is *self-conjugate modulo $k$* if there exists $j \in \mathbb{N}$ such that
$p^j \equiv -1 \pmod{\mathrm{ordCompl}[p]\, k}$. -/
def PrimeSelfConjugateMod (p k : ℕ) : Prop :=
  ∃ j : ℕ, (p : ZMod (ordCompl[p] k)) ^ j = -1

/-- Definitional unfolding of `Nat.PrimeSelfConjugateMod`. -/
theorem primeSelfConjugateMod_def (p k : ℕ) :
    PrimeSelfConjugateMod p k = (∃ j : ℕ, (p : ZMod (ordCompl[p] k)) ^ j = -1) := by rfl

/-- Characterization of `Nat.PrimeSelfConjugateMod` via modular exponentiation. -/
@[simp, grind =]
theorem primeSelfConjugateMod_iff (p k : ℕ) :
    PrimeSelfConjugateMod p k ↔ ∃ j : ℕ, (p : ZMod (ordCompl[p] k)) ^ j = -1 := Iff.rfl

/-- A natural number $n$ is *self-conjugate modulo $k$* if every prime $p \mid n$ is self-conjugate
modulo $k$. -/
def SelfConjugateMod (n k : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → PrimeSelfConjugateMod p k

/-- Definitional unfolding of `Nat.SelfConjugateMod`. -/
theorem selfConjugateMod_def (n k : ℕ) :
    SelfConjugateMod n k = (∀ p : ℕ, p.Prime → p ∣ n → PrimeSelfConjugateMod p k) := by rfl

/-- Characterization of `Nat.SelfConjugateMod` by prime divisors. -/
@[simp, grind =]
theorem selfConjugateMod_iff (n k : ℕ) :
    SelfConjugateMod n k ↔ ∀ p : ℕ, p.Prime → p ∣ n → PrimeSelfConjugateMod p k := Iff.rfl

/-- Projection of `Nat.SelfConjugateMod`: if $n$ is self-conjugate modulo $k$ and a prime $p$
divides $n$, then $p$ is self-conjugate modulo $k$. -/
theorem SelfConjugateMod.primeSelfConjugateMod {n k p : ℕ} (h : SelfConjugateMod n k)
    (hp : p.Prime) (hpn : p ∣ n) : PrimeSelfConjugateMod p k :=
  h p hp hpn

/-- If $p$ is self-conjugate modulo $k$ and $d \mid k$, then $p$ is self-conjugate modulo $d$. -/
theorem PrimeSelfConjugateMod.of_dvd {p d k : ℕ} (h : PrimeSelfConjugateMod p k) (hdk : d ∣ k) :
    PrimeSelfConjugateMod p d := by
  obtain ⟨j, hj⟩ := h
  refine ⟨j, ?_⟩
  have hf := congrArg (ZMod.castHom (Nat.ordCompl_dvd_ordCompl_of_dvd hdk p)
    (ZMod (ordCompl[p] d))) hj
  rwa [map_pow, map_natCast, map_neg, map_one] at hf

end Nat

namespace IsCyclotomicExtension.Rat

open Ideal
open scoped Pointwise

/-- A prime $p$ is self-conjugate modulo $k \ne 0$ if and only if `complexConjAut k K` fixes every
maximal ideal $P \subset \mathcal{O}_K$ lying over $(p)$. -/
theorem primeSelfConjugateMod_iff_forall_stabilizer (k : ℕ) [NeZero k] (K : Type*) [Field K]
    [NumberField K] [IsCyclotomicExtension {k} ℚ K] (p : ℕ) [Fact p.Prime] :
    Nat.PrimeSelfConjugateMod p k ↔
      ∀ P : Ideal (𝓞 K), P.IsMaximal → P.LiesOver (Ideal.span {(p : ℤ)}) →
        complexConjAut k K ∈ MulAction.stabilizer Gal(K/ℚ) P := by
  refine ⟨fun hsc P _ _ ↦ (complexConjAut_mem_stabilizer_iff_exists_pow_eq_neg_one k K p P).mpr hsc,
    fun hforall ↦ ?_⟩
  have : (Ideal.span {(p : ℤ)}).IsPrime := span_prime_isPrime p
  obtain ⟨P, hP_max, hP_over⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (Ideal.span {(p : ℤ)}) (S := 𝓞 K)
  exact (complexConjAut_mem_stabilizer_iff_exists_pow_eq_neg_one k K p P).mp
    (hforall P hP_max hP_over)

private noncomputable def idealMapComplexConjAut {k : ℕ} [NeZero k] (K : Type*) [Field K]
    [NumberField K] [IsCyclotomicExtension {k} ℚ K] : Ideal (𝓞 K) ≃* Ideal (𝓞 K) :=
  let e := NumberField.RingOfIntegers.mapRingEquiv (complexConjAut k K).toRingEquiv
  { toFun := Ideal.map (e : 𝓞 K →+* 𝓞 K)
    invFun := Ideal.map (e.symm : 𝓞 K →+* 𝓞 K)
    left_inv := fun I ↦ by
      rw [Ideal.map_map]; convert Ideal.map_id I; ext x; simp
    right_inv := fun I ↦ by
      rw [Ideal.map_map]; convert Ideal.map_id I; ext x; simp
    map_mul' := fun I J ↦ Ideal.map_mul (e : 𝓞 K →+* 𝓞 K) I J }

private lemma idealMapComplexConjAut_eq_self {k : ℕ} [NeZero k] {K : Type*} [Field K]
    [NumberField K] [IsCyclotomicExtension {k} ℚ K] {P : Ideal (𝓞 K)}
    (hstab : complexConjAut k K ∈ MulAction.stabilizer Gal(K/ℚ) P) :
    idealMapComplexConjAut (k := k) K P = P := by
  let e := NumberField.RingOfIntegers.mapRingEquiv (complexConjAut k K).toRingEquiv
  have he_inv : ∀ x : 𝓞 K, complexConjAut k K • (complexConjAut k K • x) = x := fun x ↦ by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    rw [← RingOfIntegers.coe_eq_algebraMap, coe_smul_ringOfIntegers,
      ← RingOfIntegers.coe_eq_algebraMap, coe_smul_ringOfIntegers]
    exact congrArg (fun τ : Gal(K/ℚ) ↦ τ (x : K)) (complexConjAut_mul_complexConjAut k K)
  have hP_smul : complexConjAut k K • P = P := MulAction.mem_stabilizer_iff.mp hstab
  ext x
  change x ∈ P.map (e : 𝓞 K →+* 𝓞 K) ↔ x ∈ P
  rw [Ideal.mem_map_iff_of_surjective (e : 𝓞 K →+* 𝓞 K) e.surjective]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hmem : (e : 𝓞 K →+* 𝓞 K) z ∈ complexConjAut k K • P := by
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, complexConjAut_inv]
      change complexConjAut k K • (complexConjAut k K • z) ∈ P
      rwa [he_inv]
    exact hP_smul ▸ hmem
  · intro hx
    refine ⟨complexConjAut k K • x, ?_, he_inv x⟩
    have hx' : x ∈ complexConjAut k K • P := hP_smul.symm ▸ hx
    rwa [Ideal.mem_pointwise_smul_iff_inv_smul_mem, complexConjAut_inv] at hx'

private lemma idealMapComplexConjAut_span {k : ℕ} [NeZero k] (K : Type*) [Field K]
    [NumberField K] [IsCyclotomicExtension {k} ℚ K] (y : 𝓞 K) :
    idealMapComplexConjAut (k := k) K (Ideal.span ({y} : Set (𝓞 K))) =
      Ideal.span ({complexConjAut k K • y} : Set (𝓞 K)) := by
  change Ideal.map _ (Ideal.span ({y} : Set (𝓞 K))) = _
  rw [Ideal.map_span, Set.image_singleton]
  rfl

private lemma emultiplicity_span_complexConjAut_smul {k : ℕ} [NeZero k] {K : Type*} [Field K]
    [NumberField K] [IsCyclotomicExtension {k} ℚ K] {P : Ideal (𝓞 K)}
    (hstab : complexConjAut k K ∈ MulAction.stabilizer Gal(K/ℚ) P) (y : 𝓞 K) :
    emultiplicity P (Ideal.span ({complexConjAut k K • y} : Set (𝓞 K))) =
      emultiplicity P (Ideal.span ({y} : Set (𝓞 K))) := by
  conv_lhs => rw [← idealMapComplexConjAut_span K y, ← idealMapComplexConjAut_eq_self hstab]
  exact emultiplicity_map_eq (idealMapComplexConjAut (k := k) K)

private lemma multiplicity_span_complexConjAut_smul {k : ℕ} [NeZero k] {K : Type*} [Field K]
    [NumberField K] [IsCyclotomicExtension {k} ℚ K] {P : Ideal (𝓞 K)}
    (hstab : complexConjAut k K ∈ MulAction.stabilizer Gal(K/ℚ) P) (y : 𝓞 K) :
    multiplicity P (Ideal.span ({complexConjAut k K • y} : Set (𝓞 K))) =
      multiplicity P (Ideal.span ({y} : Set (𝓞 K))) := by
  conv_lhs => rw [← idealMapComplexConjAut_span K y, ← idealMapComplexConjAut_eq_self hstab]
  exact multiplicity_map_eq (idealMapComplexConjAut (k := k) K)

/-- **Unramified self-conjugate even valuation**: if $p$ is unramified in $\mathbb{Q}(\zeta_k)$
($p \nmid k$) and self-conjugate modulo $k$, and $n \ne 0$ satisfies $n = y \cdot \overline{y}$
for some $y \in \mathcal{O}_K$, then $v_p(n)$ is even. -/
theorem even_factorization_of_primeSelfConjugateMod_of_not_dvd {k : ℕ} [NeZero k] {K : Type*}
    [Field K] [NumberField K] [IsCyclotomicExtension {k} ℚ K] {p : ℕ} [hp : Fact p.Prime]
    {n : ℕ} (hn : n ≠ 0) (hpk : ¬ p ∣ k) (hsc : Nat.PrimeSelfConjugateMod p k)
    (hy : ∃ y : 𝓞 K, y * (complexConjAut k K • y) = (n : 𝓞 K)) :
    Even (n.factorization p) := by
  obtain ⟨y, hy⟩ := hy
  have : (Ideal.span {(p : ℤ)}).IsPrime := span_prime_isPrime p
  obtain ⟨P, hP_max, hP_over⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (Ideal.span {(p : ℤ)}) (S := 𝓞 K)
  have hP_prime : Prime P :=
    Ideal.prime_of_isPrime (Ideal.IsMaximal.ne_bot_of_isIntegral_int P) hP_max.isPrime
  have hstab := (primeSelfConjugateMod_iff_forall_stabilizer k K p).mp hsc P hP_max hP_over
  have hLHS : emultiplicity P (Ideal.span ({(n : 𝓞 K)} : Set (𝓞 K))) =
      2 * emultiplicity P (Ideal.span ({y} : Set (𝓞 K))) := by
    rw [← hy, ← Ideal.span_singleton_mul_span_singleton, emultiplicity_mul hP_prime,
      emultiplicity_span_complexConjAut_smul hstab y, two_mul]
  let q := ordCompl[p] n
  have hspan_split : Ideal.span ({(n : 𝓞 K)} : Set (𝓞 K)) =
      (Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K))) ^ (n.factorization p) *
        Ideal.span ({(q : 𝓞 K)} : Set (𝓞 K)) := by
    have hn_cast : (n : 𝓞 K) = (p : 𝓞 K) ^ (n.factorization p) * (q : 𝓞 K) := by
      exact_mod_cast (Nat.ordProj_mul_ordCompl_eq_self n p).symm
    rw [hn_cast, ← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow]
  have hq_emult : emultiplicity P (Ideal.span ({(q : 𝓞 K)} : Set (𝓞 K))) = 0 := by
    rw [emultiplicity_eq_zero]
    intro hdvd
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] at hdvd
    have hp_mem : (p : 𝓞 K) ∈ P := by
      have hp_int : (p : ℤ) ∈ P.under ℤ :=
        (Ideal.liesOver_iff P (Ideal.span {(p : ℤ)})).mp hP_over ▸ Ideal.subset_span rfl
      simpa using hp_int
    obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr
      (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp.out hn))
    have h1 : (1 : 𝓞 K) ∈ P := by
      have hcast : (1 : 𝓞 K) = (a : 𝓞 K) * (p : 𝓞 K) + (b : 𝓞 K) * (q : 𝓞 K) := by
        exact_mod_cast hab.symm
      rw [hcast]; exact P.add_mem (P.mul_mem_left _ hp_mem) (P.mul_mem_left _ hdvd)
    exact hP_max.ne_top ((Ideal.eq_top_iff_one P).mpr h1)
  have hp_map : Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K)) =
      (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 K)) := by
    rw [Ideal.map_span, Set.image_singleton, algebraMap_int_eq, eq_intCast, Int.cast_natCast]
  have hp_ne_bot : Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K)) ≠ ⊥ := by simpa using hp.out.ne_zero
  have hp_emult : emultiplicity P (Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K))) = 1 := by
    rw [(Ideal.finiteMultiplicity hP_max.ne_top hp_ne_bot).emultiplicity_eq_multiplicity, hp_map,
      ← IsDedekindDomain.ramificationIdx_eq_multiplicity (Ideal.span {(p : ℤ)}) P
      (hp_map ▸ hp_ne_bot), ramificationIdx_eq_of_not_dvd p K P hpk, Nat.cast_one]
  have hEq : 2 * emultiplicity P (Ideal.span ({y} : Set (𝓞 K))) = (n.factorization p : ℕ∞) := by
    rw [← hLHS, hspan_split, emultiplicity_mul hP_prime, hq_emult, add_zero,
      emultiplicity_pow hP_prime, hp_emult, mul_one]
  cases hm : emultiplicity P (Ideal.span ({y} : Set (𝓞 K))) with
  | top => simp [hm] at hEq
  | coe m => rw [hm] at hEq; norm_cast at hEq; exact ⟨m, by omega⟩

/-- **Unramified self-conjugate square $p$-part**: under the hypotheses of
`even_factorization_of_primeSelfConjugateMod_of_not_dvd`, $\mathrm{ordProj}[p]\, n$ is a square
in $\mathbb{N}$. -/
theorem isSquare_ordProj_of_primeSelfConjugateMod_of_not_dvd {k : ℕ} [NeZero k] {K : Type*}
    [Field K] [NumberField K] [IsCyclotomicExtension {k} ℚ K] {p : ℕ} [Fact p.Prime]
    {n : ℕ} (hn : n ≠ 0) (hpk : ¬ p ∣ k) (hsc : Nat.PrimeSelfConjugateMod p k)
    (hy : ∃ y : 𝓞 K, y * (complexConjAut k K • y) = (n : 𝓞 K)) :
    IsSquare (ordProj[p] n) := by
  obtain ⟨m, hm⟩ := even_factorization_of_primeSelfConjugateMod_of_not_dvd hn hpk hsc hy
  exact ⟨p ^ m, by rw [hm, ← two_mul, pow_mul', sq]⟩

/-- If $n \ne 0$ is self-conjugate modulo $k$ and $y \in \mathcal{O}_K$ satisfies
$y \cdot (\sigma_* \bullet y) = n$, then $(y) = (\sigma_* \bullet y)$ as ideals of
$\mathcal{O}_K$. -/
theorem span_eq_span_complexConjAut_of_selfConjugateMod {k : ℕ} [NeZero k] {K : Type*}
    [Field K] [NumberField K] [IsCyclotomicExtension {k} ℚ K] {n : ℕ} (hn : n ≠ 0)
    (hsc : Nat.SelfConjugateMod n k) {y : 𝓞 K}
    (hy : y * (complexConjAut k K • y) = (n : 𝓞 K)) :
    Ideal.span ({y} : Set (𝓞 K)) = Ideal.span ({complexConjAut k K • y} : Set (𝓞 K)) := by
  let I := Ideal.span ({y} : Set (𝓞 K))
  let J := Ideal.span ({complexConjAut k K • y} : Set (𝓞 K))
  have hy_ne : y ≠ 0 := fun h0 ↦
    Nat.cast_ne_zero.mpr hn (by rw [h0, zero_mul] at hy; exact hy.symm)
  have hcy_ne : complexConjAut k K • y ≠ 0 := fun h0 ↦
    Nat.cast_ne_zero.mpr hn (by rw [h0, mul_zero] at hy; exact hy.symm)
  have hI_ne : I ≠ ⊥ := by simpa [I] using hy_ne
  have hJ_ne : J ≠ ⊥ := by simpa [J] using hcy_ne
  change I = J
  rw [← Ideal.finprod_heightOneSpectrum_pow_multiplicity hI_ne,
    ← Ideal.finprod_heightOneSpectrum_pow_multiplicity hJ_ne]
  refine finprod_congr fun v ↦ congrArg _ ?_
  by_cases hv : (n : 𝓞 K) ∈ v.asIdeal
  · have : NeZero v.asIdeal := ⟨v.ne_bot⟩
    have hq_prime : (v.asIdeal.under ℤ).absNorm.Prime := Nat.absNorm_under_prime v.asIdeal
    have : Fact (v.asIdeal.under ℤ).absNorm.Prime := ⟨hq_prime⟩
    have hq_span : Ideal.span {((v.asIdeal.under ℤ).absNorm : ℤ)} = v.asIdeal.under ℤ :=
      Ideal.span_singleton_absNorm hq_prime
    have hlies : v.asIdeal.LiesOver (Ideal.span {((v.asIdeal.under ℤ).absNorm : ℤ)}) := by
      rw [hq_span]; infer_instance
    have hqn : (v.asIdeal.under ℤ).absNorm ∣ n := by
      have hn_mem : (n : ℤ) ∈ v.asIdeal.under ℤ := by simpa [Ideal.mem_under] using hv
      rw [← hq_span, Ideal.mem_span_singleton] at hn_mem
      exact Int.natCast_dvd_natCast.mp hn_mem
    have hstab := (primeSelfConjugateMod_iff_forall_stabilizer k K _).mp
      (hsc.primeSelfConjugateMod hq_prime hqn) v.asIdeal v.isMaximal hlies
    exact (multiplicity_span_complexConjAut_smul hstab y).symm
  · have hIJ : I * J = Ideal.span ({(n : 𝓞 K)} : Set (𝓞 K)) := by
      rw [Ideal.span_singleton_mul_span_singleton, hy]
    have h0 : ∀ K' : Ideal (𝓞 K), K' ≠ ⊥ → ¬ v.asIdeal ∣ K' →
        multiplicity v.asIdeal K' = 0 := fun K' hK_ne hnot ↦
      (emultiplicity_eq_zero_iff_multiplicity_eq_zero
        (Ideal.finiteMultiplicity v.isMaximal.ne_top hK_ne)).mp
        (emultiplicity_eq_zero.mpr hnot)
    have hI_not : ¬ v.asIdeal ∣ I := fun h ↦ hv (by
      have hd := h.trans (Dvd.intro J hIJ)
      rwa [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] at hd)
    have hJ_not : ¬ v.asIdeal ∣ J := fun h ↦ hv (by
      have hd := h.trans (Dvd.intro_left I hIJ)
      rwa [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] at hd)
    exact (h0 I hI_ne hI_not).trans (h0 J hJ_ne hJ_not).symm

/-- If $n \ne 0$ is self-conjugate modulo $k$ and $y \in \mathcal{O}_K$ satisfies
$y \cdot (\sigma_* \bullet y) = n$, then $(y^2) = (n)$ as ideals of $\mathcal{O}_K$. -/
theorem span_sq_eq_span_natCast_of_selfConjugateMod {k : ℕ} [NeZero k] {K : Type*} [Field K]
    [NumberField K] [IsCyclotomicExtension {k} ℚ K] {n : ℕ} (hn : n ≠ 0)
    (hsc : Nat.SelfConjugateMod n k) {y : 𝓞 K}
    (hy : y * (complexConjAut k K • y) = (n : 𝓞 K)) :
    Ideal.span ({y ^ 2} : Set (𝓞 K)) = Ideal.span ({(n : 𝓞 K)} : Set (𝓞 K)) := by
  rw [sq, ← Ideal.span_singleton_mul_span_singleton]
  conv_rhs => rw [← hy, ← Ideal.span_singleton_mul_span_singleton,
    ← span_eq_span_complexConjAut_of_selfConjugateMod hn hsc hy]

/-- If $n \ne 0$ is self-conjugate modulo $k$ and $y \in \mathcal{O}_K$ satisfies
$y \cdot (\sigma_* \bullet y) = n$, then $y^2 = n \cdot u$ for some torsion unit
$u \in \mathrm{torsion}(K)$. -/
theorem exists_torsion_mul_eq_sq_of_selfConjugateMod {k : ℕ} [NeZero k] {K : Type*} [Field K]
    [NumberField K] [IsCyclotomicExtension {k} ℚ K] {n : ℕ} (hn : n ≠ 0)
    (hsc : Nat.SelfConjugateMod n k) {y : 𝓞 K}
    (hy : y * (complexConjAut k K • y) = (n : 𝓞 K)) :
    ∃ u : (𝓞 K)ˣ, u ∈ NumberField.Units.torsion K ∧ y ^ 2 = (n : 𝓞 K) * (u : 𝓞 K) := by
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp
    (span_sq_eq_span_natCast_of_selfConjugateMod hn hsc hy).symm
  refine ⟨u, ?_, hu.symm⟩
  rw [NumberField.Units.mem_torsion]
  intro w
  let φ := InfinitePlace.embedding w
  have hnorm_y : ‖φ (y : K)‖ ^ 2 = (n : ℝ) := by
    apply Complex.ofReal_injective
    have h1 := algebraMap_mul_complexConjAut_smul (k := k) φ y
    rw [hy, RingOfIntegers.coe_eq_algebraMap, map_natCast, map_natCast] at h1
    rw [← h1, Complex.ofReal_natCast]
  have hsq : ‖φ (y : K)‖ ^ 2 = (n : ℝ) * w (u : K) := by
    have hu_eq : (y : K) ^ 2 = (n : K) * (u : K) := by
      simpa [RingOfIntegers.coe_eq_algebraMap] using congrArg (algebraMap (𝓞 K) K) hu.symm
    have hphi := congrArg (fun x : K ↦ ‖φ x‖) hu_eq
    rwa [map_pow, map_mul, map_natCast, norm_pow, norm_mul, Complex.norm_natCast,
      InfinitePlace.norm_embedding_eq w (u : K)] at hphi
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  nlinarith

/-- If $n \ne 0$ is self-conjugate modulo $k$ and $y \in \mathcal{O}_K$ satisfies
$y \cdot (\sigma_* \bullet y) = n$, then for every complex embedding $\varphi : K \to+* \mathbb{C}$,
$(\varphi(y) / \sqrt{n})^{2k} = 1$ (if $k$ is even) or $(\varphi(y) / \sqrt{n})^{4k} = 1$
(if $k$ is odd). -/
theorem div_sqrt_pow_eq_one_of_selfConjugateMod {k : ℕ} [NeZero k] {K : Type*} [Field K]
    [NumberField K] [IsCyclotomicExtension {k} ℚ K] {n : ℕ} (hn : n ≠ 0)
    (hsc : Nat.SelfConjugateMod n k) {y : 𝓞 K}
    (hy : y * (complexConjAut k K • y) = (n : 𝓞 K)) (φ : K →+* ℂ) :
    (φ (y : K) / (Real.sqrt n : ℂ)) ^ (if Even k then 2 * k else 4 * k) = 1 := by
  obtain ⟨u, hu_tors, hu_eq⟩ := exists_torsion_mul_eq_sq_of_selfConjugateMod hn hsc hy
  have hpow : (u : 𝓞 K) ^ (if Even k then k else 2 * k) = 1 := by
    have h1 := NumberField.Units.pow_torsionOrder_eq_one K hu_tors
    rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := k) (K := K)] at h1
    have h2 := congrArg Units.val h1
    rwa [Units.val_pow_eq_pow_val, Units.val_one] at h2
  have hsq : (φ (y : K) / (Real.sqrt n : ℂ)) ^ 2 = φ (u : K) := by
    have hsqrt_sq : (Real.sqrt n : ℂ) ^ 2 = (n : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]
    have hphi : (φ (y : K)) ^ 2 = (n : ℂ) * φ (u : K) := by
      simpa [RingOfIntegers.coe_eq_algebraMap] using
        congrArg φ (congrArg (algebraMap (𝓞 K) K) hu_eq)
    rw [div_pow, hsqrt_sq, hphi, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn)]
  have hexp : (if Even k then 2 * k else 4 * k) = 2 * (if Even k then k else 2 * k) := by
    split_ifs <;> ring
  rw [hexp, pow_mul, hsq, ← map_pow, ← RingOfIntegers.coe_eq_algebraMap, ← map_pow, hpow,
    map_one, map_one]

end IsCyclotomicExtension.Rat

namespace Complex

/-- Complex adjoin version: if $n \ne 0$ is self-conjugate modulo $k$ and
$z \in \mathbb{Z}[\zeta]$ ($\zeta$ a primitive $k$-th root of unity in $\mathbb{C}$) satisfies
$\|z\| = \sqrt{n}$, then $(z / \sqrt{n})^{2k} = 1$ (if $k$ is even) or $(z / \sqrt{n})^{4k} = 1$
(if $k$ is odd). -/
theorem div_sqrt_pow_eq_one_of_mem_adjoin_of_norm_eq_sqrt {k : ℕ} [NeZero k] {ζ z : ℂ}
    (hζ : IsPrimitiveRoot ζ k) (hz : z ∈ Algebra.adjoin ℤ ({ζ} : Set ℂ)) {n : ℕ} (hn : n ≠ 0)
    (hsc : Nat.SelfConjugateMod n k) (hnorm : ‖z‖ = Real.sqrt n) :
    (z / (Real.sqrt n : ℂ)) ^ (if Even k then 2 * k else 4 * k) = 1 := by
  let F := cyclotomicIntermediateField k
  have : IsCyclotomicExtension {k} ℚ F := isCyclotomicExtension_cyclotomicIntermediateField k
  have : NumberField F := IsCyclotomicExtension.numberField {k} ℚ F
  obtain ⟨y, hy_eq⟩ := lift_mem_adjoin_to_ringOfIntegers hζ hz
  have hzz : z * starRingEnd ℂ z = (n : ℂ) := by
    rw [Complex.mul_conj', hnorm, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg n),
      Complex.ofReal_natCast]
  simpa [F, hy_eq] using IsCyclotomicExtension.Rat.div_sqrt_pow_eq_one_of_selfConjugateMod hn hsc
    (mul_complexConjAut_eq_natCast_of_norm_sq hzz y hy_eq) F.val.toRingHom

/-- Complex adjoin version with $z \overline{z} = n$: if $n \ne 0$ is self-conjugate modulo $k$ and
$z \in \mathbb{Z}[\zeta]$ satisfies $z \overline{z} = n$, then $z / \sqrt{n}$ is a $(2k)$-th or
$(4k)$-th root of unity. -/
theorem div_sqrt_pow_eq_one_of_mem_adjoin_of_mul_star_eq {k : ℕ} [NeZero k] {ζ z : ℂ}
    (hζ : IsPrimitiveRoot ζ k) (hz : z ∈ Algebra.adjoin ℤ ({ζ} : Set ℂ)) {n : ℕ} (hn : n ≠ 0)
    (hsc : Nat.SelfConjugateMod n k) (hzz : z * star z = (n : ℂ)) :
    (z / (Real.sqrt n : ℂ)) ^ (if Even k then 2 * k else 4 * k) = 1 := by
  have hnorm : ‖z‖ = Real.sqrt n := by
    have hzz' : z * starRingEnd ℂ z = (n : ℂ) := by simpa [Complex.star_def] using hzz
    have h2 : ‖z‖ ^ 2 = (n : ℝ) := Complex.ofReal_injective
      (by rw [Complex.ofReal_pow, ← Complex.mul_conj', hzz', Complex.ofReal_natCast])
    rw [← Real.sqrt_sq (norm_nonneg z), h2]
  exact div_sqrt_pow_eq_one_of_mem_adjoin_of_norm_eq_sqrt hζ hz hn hsc hnorm

end Complex

namespace Nat

private lemma int_pow_prime_mod_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (a : ℤ) :
    (((p : ℤ) * a - 1 : ℤ) : ZMod (p ^ 2)) ^ p = -1 := by
  have hcast : (((p : ℤ) * a - 1 : ℤ) : ZMod (p ^ 2)) =
      (p : ZMod (p ^ 2)) * (a : ZMod (p ^ 2)) + (-1) := by push_cast; ring
  rw [hcast, add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    (hp.odd_of_ne_two hp2).neg_one_pow]
  have hzero : ∑ k ∈ Finset.range p,
      ((p : ZMod (p ^ 2)) * (a : ZMod (p ^ 2))) ^ (k + 1) * (-1) ^ (p - (k + 1)) *
        (p.choose (k + 1) : ZMod (p ^ 2)) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    cases k with
    | zero =>
      have hmul : (p : ZMod (p ^ 2)) * (a : ZMod (p ^ 2)) * (-1) ^ (p - 1) *
          (p : ZMod (p ^ 2)) = ((p ^ 2 : ℕ) : ZMod (p ^ 2)) *
            ((a : ZMod (p ^ 2)) * (-1) ^ (p - 1)) := by push_cast; ring
      simp only [zero_add, pow_one, Nat.choose_one_right]
      rw [hmul, ZMod.natCast_self, zero_mul]
    | succ k' =>
      have hpow : ((p : ZMod (p ^ 2)) * (a : ZMod (p ^ 2))) ^ (k' + 2) =
          ((p ^ 2 : ℕ) : ZMod (p ^ 2)) *
            ((p : ZMod (p ^ 2)) ^ k' * (a : ZMod (p ^ 2)) ^ (k' + 2)) := by push_cast; ring
      rw [show k' + 1 + 1 = k' + 2 by omega, hpow, ZMod.natCast_self, zero_mul, zero_mul,
        zero_mul]
  rw [hzero, zero_add]

/-- Quadratic reciprocity lemma: if $p$ is a prime with $p \equiv 3 \pmod 8$, then $4 p^2$ is
self-conjugate modulo $4 p^2$. -/
theorem selfConjugateMod_four_mul_sq_of_mod_eight_eq_three {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 3) : Nat.SelfConjugateMod (4 * p ^ 2) (4 * p ^ 2) := by
  have hp2 : p ≠ 2 := fun h ↦ by omega
  have : Fact p.Prime := ⟨hp⟩
  intro q hq hqdvd
  have hq_cases : q = 2 ∨ q = p := by
    rcases hq.dvd_mul.mp hqdvd with hq4 | hqp
    · rw [show (4 : ℕ) = 2 ^ 2 by norm_num] at hq4
      exact Or.inl ((Nat.Prime.dvd_iff_eq Nat.prime_two hq.ne_one).mp (hq.dvd_of_dvd_pow hq4)).symm
    · exact Or.inr ((Nat.Prime.dvd_iff_eq hp hq.ne_one).mp (hq.dvd_of_dvd_pow hqp)).symm
  rcases hq_cases with rfl | hqp
  · have hnot2 : ¬ 2 ∣ p ^ 2 := fun h ↦ hp2
      ((Nat.Prime.dvd_iff_eq hp Nat.prime_two.ne_one).mp (Nat.prime_two.dvd_of_dvd_pow h))
    rw [primeSelfConjugateMod_iff, show (4 : ℕ) = 2 ^ 2 by norm_num,
      Nat.ordCompl_pow_mul_of_not_dvd 2 Nat.prime_two hnot2]
    have hnsq : ¬ IsSquare (2 : ZMod p) := by rw [ZMod.exists_sq_eq_two_iff hp2]; omega
    have h2ne : (2 : ZMod p) ≠ 0 := fun h0 ↦ hp2 (Nat.le_antisymm
      (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)) hp.two_le)
    have hpow_neg : (2 : ZMod p) ^ (p / 2) = -1 := (sq_eq_one_iff.mp (by
      rw [← pow_mul, show p / 2 * 2 = p - 1 by omega]; exact ZMod.pow_card_sub_one_eq_one h2ne)
      ).resolve_left ((ZMod.euler_criterion p h2ne).not.mp hnsq)
    obtain ⟨a, ha⟩ := (ZMod.natCast_eq_zero_iff _ _).mp
      (by push_cast; rw [hpow_neg, neg_add_cancel] : ((2 ^ (p / 2) + 1 : ℕ) : ZMod p) = 0)
    have hlift : (2 : ℤ) ^ (p / 2) = (p : ℤ) * a - 1 := by
      have haZ : (2 : ℤ) ^ (p / 2) + 1 = (p : ℤ) * a := by exact_mod_cast ha
      linarith
    refine ⟨(p / 2) * p, ?_⟩
    change ((2 : ZMod (p ^ 2)) ^ ((p / 2) * p)) = -1
    have hcast : (2 : ZMod (p ^ 2)) ^ (p / 2) = (((p : ℤ) * a - 1 : ℤ) : ZMod (p ^ 2)) := by
      simpa only [Int.cast_pow, Int.cast_ofNat] using
        congrArg (Int.cast : ℤ → ZMod (p ^ 2)) hlift
    rw [pow_mul, hcast]
    exact int_pow_prime_mod_sq hp hp2 a
  · subst hqp
    have hnotp : ¬ q ∣ 4 := fun h ↦ by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num] at h
      exact hp2 ((Nat.Prime.dvd_iff_eq Nat.prime_two hq.ne_one).mp (hq.dvd_of_dvd_pow h)).symm
    rw [primeSelfConjugateMod_iff, mul_comm, Nat.ordCompl_pow_mul_of_not_dvd 2 hq hnotp]
    refine ⟨1, ?_⟩
    rw [pow_one, ← ZMod.natCast_mod q 4, show q % 4 = 3 by omega]
    decide

private lemma ordCompl_of_not_dvd {p k : ℕ} (hp : p.Prime) (hnot : ¬ p ∣ k) :
    ordCompl[p] k = k :=
  (Nat.ordCompl_eq_self_iff_zero_or_not_dvd k hp).mpr (Or.inr hnot)

/-- Concrete positive witness: $5$ is self-conjugate modulo $13$ ($5^2 \equiv -1 \pmod{13}$). -/
theorem primeSelfConjugateMod_five_thirteen : PrimeSelfConjugateMod 5 13 := by
  rw [primeSelfConjugateMod_iff, ordCompl_of_not_dvd (by decide) (by decide)]
  exact ⟨2, by decide⟩

/-- Concrete positive witness: $3$ is self-conjugate modulo $7$ ($3^3 \equiv -1 \pmod{7}$). -/
theorem primeSelfConjugateMod_three_seven : PrimeSelfConjugateMod 3 7 := by
  rw [primeSelfConjugateMod_iff, ordCompl_of_not_dvd Nat.prime_three (by decide)]
  exact ⟨3, by decide⟩

/-- Concrete negative witness: $2$ is not self-conjugate modulo $7$ (since $2^3 \equiv 1 \pmod 7$).
-/
theorem not_primeSelfConjugateMod_two_seven : ¬ PrimeSelfConjugateMod 2 7 := by
  rw [primeSelfConjugateMod_iff, ordCompl_of_not_dvd Nat.prime_two (by decide)]
  rintro ⟨j, hj⟩
  have hmod : (2 : ZMod 7) ^ j = (2 : ZMod 7) ^ (j % 3) := by
    nth_rw 1 [← Nat.div_add_mod j 3]
    rw [pow_add, pow_mul, show (2 : ZMod 7) ^ 3 = 1 by decide, one_pow, one_mul]
  change (2 : ZMod 7) ^ j = -1 at hj
  rw [hmod] at hj
  have hlt : j % 3 < 3 := Nat.mod_lt j (by decide)
  interval_cases j % 3 <;> revert hj <;> decide

/-- Concrete positive witness: $4 \cdot 3^2$ is self-conjugate modulo $4 \cdot 3^2$. -/
theorem selfConjugateMod_four_mul_three_sq : SelfConjugateMod (4 * 3 ^ 2) (4 * 3 ^ 2) :=
  selfConjugateMod_four_mul_sq_of_mod_eight_eq_three Nat.prime_three (by decide)

end Nat

namespace IsCyclotomicExtension.Rat

/-- Concrete negative norm witness: in $\mathbb{Q}(\zeta_{13})$, no algebraic integer $y$ satisfies
$y \cdot \overline{y} = 5^{2t+1}$. -/
theorem not_exists_norm_five_pow_odd_cyclotomic_thirteen (t : ℕ) (K : Type*) [Field K]
    [NumberField K] [IsCyclotomicExtension {13} ℚ K] :
    ¬ ∃ y : 𝓞 K, y * (complexConjAut 13 K • y) = ((5 ^ (2 * t + 1) : ℕ) : 𝓞 K) := by
  intro hy
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have heven := even_factorization_of_primeSelfConjugateMod_of_not_dvd (k := 13) (K := K) (p := 5)
    (n := 5 ^ (2 * t + 1)) (pow_ne_zero _ (by decide)) (by decide)
    Nat.primeSelfConjugateMod_five_thirteen hy
  simp only [Nat.Prime.factorization_pow (by decide : Nat.Prime 5), Finsupp.single_eq_same]
    at heven
  obtain ⟨m, hm⟩ := heven
  omega

end IsCyclotomicExtension.Rat

end SelfConjugacy

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RamificationInertia.Basic

/-!
# Prime-Power Cyclotomic Norm Characterizations and Finite-Group Fourier Inversion

Reusable cyclotomic norm characterizations and finite-group Fourier inversion results proved
under standard Lean axioms: norm-$p^2$ rigidity in $\mathbb{Z}[\zeta_{p^a}]$ ($p$ prime,
$a \ge 1$) and in $\mathbb{Z}[\zeta_p, i]$ ($p \equiv 3 \pmod{4}$ prime); the consequent
value difference $|f(x_0) - f(y)| = p$ on $\mathbb{Z}/p^a\mathbb{Z}$; exact Fourier inversion
on $\mathbb{Z}/p\mathbb{Z}$; the vanishing criterion $\sum_x c(x)\zeta^x = 0 \iff c$ constant
with general coefficient-divisibility and signed-root rigidity theorems in $\mathbb{Z}[\zeta_p]$;
and two-dimensional Fourier inversion on $(\mathbb{Z}/p\mathbb{Z})^2$ via
`PaperLib.Cyclotomic.projDir`.

## Main definitions

- `PaperLib.Cyclotomic.projDir`: projection of `(ZMod p) × (ZMod p)` along the `p + 1`
  projective directions `Option (ZMod p)`.

## Main results

- `PaperLib.Cyclotomic.exists_sign_mul_prime_mul_pow_of_normSq_eq_prime_sq`: norm-$p^2$
  rigidity on `ZMod (p ^ a)` for any prime `p` and `0 < a`.
- `PaperLib.Cyclotomic.exists_unit_mul_prime_mul_pow_of_normSq_eq_prime_sq_mod_four_eq_three`:
  norm-$p^2$ rigidity in `ℤ[ζ_p, i]` for primes `p ≡ 3 [MOD 4]`.
- `PaperLib.Cyclotomic.exists_abs_sub_eq_prime_of_normSq_zmod_prime_sq`: value difference
  `|f x₀ - f y| = p` on `ZMod (p ^ a)` (`0 < a`).
- `PaperLib.Cyclotomic.zmod_prime_eval_of_charSum_eq`,
  `PaperLib.Cyclotomic.zmod_prime_eval_of_charSum_zero`: exact Fourier inversion on `ZMod p`.
- `PaperLib.Cyclotomic.zmod_prime_sum_eq_zero_iff_const`,
  `PaperLib.Cyclotomic.zmod_prime_dvd_coeff_of_mul_sum_eq`,
  `PaperLib.Cyclotomic.zmod_prime_dvd_coeff_of_mul_sum_eq_of_isCoprime`,
  `PaperLib.Cyclotomic.zmod_prime_two_roots_eq_of_dvd`,
  `PaperLib.Cyclotomic.zmod_prime_signed_roots_dvd`,
  `PaperLib.Cyclotomic.zmod_prime_signed_roots_dvd_of_isCoprime`,
  `PaperLib.Cyclotomic.zmod_prime_two_signed_roots_dvd_two`,
  `PaperLib.Cyclotomic.zmod_prime_four_signed_roots_dvd_four`: vanishing criterion,
  coefficient divisibility, and sparse signed-root rigidity in `ℤ[ζ_p]`.
- `PaperLib.Cyclotomic.zmod_prime_prod_fourier_inversion`: two-dimensional Fourier inversion on
  `(ZMod p) × (ZMod p)` along projective directions `projDir`.

## References

- L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Graduate Texts in Mathematics
  **83**, Springer, 1997, `doi:10.1007/978-1-4612-1934-7`.
- S. Lang, *Cyclotomic Fields*, Graduate Texts in Mathematics **59**, Springer, 1978,
  `doi:10.1007/978-1-4612-9945-5`.
- J. Neukirch, *Algebraic Number Theory*, Grundlehren der mathematischen Wissenschaften
  **322**, Springer, 1999, `doi:10.1007/978-3-662-03983-0`.
-/

public section

namespace PaperLib.Cyclotomic

open scoped NumberField
open Polynomial

/-! ### Private Helpers -/

private lemma isPrimitiveRoot_mul_of_coprime {M : Type*} [CommMonoid M] {ξ η : M} {m n : ℕ}
    (hξ : IsPrimitiveRoot ξ m) (hη : IsPrimitiveRoot η n) (hmn : m.Coprime n) :
    IsPrimitiveRoot (ξ * η) (m * n) := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by rw [mul_pow, pow_mul, hξ.pow_eq_one, one_pow, one_mul,
      mul_comm m n, pow_mul, hη.pow_eq_one, one_pow], fun l hl ↦ ?_⟩
  have h1 : ξ ^ (l * n) = 1 := by
    have hpow := congrArg (· ^ n) hl
    rwa [one_pow, mul_pow, mul_pow, show (η ^ l) ^ n = 1 by
      rw [← pow_mul, mul_comm, pow_mul, hη.pow_eq_one, one_pow], mul_one, ← pow_mul] at hpow
  have h2 : η ^ (l * m) = 1 := by
    have hpow := congrArg (· ^ m) hl
    rwa [one_pow, mul_pow, mul_pow, show (ξ ^ l) ^ m = 1 by
      rw [← pow_mul, mul_comm, pow_mul, hξ.pow_eq_one, one_pow], one_mul, ← pow_mul] at hpow
  exact hmn.mul_dvd_of_dvd_of_dvd (hmn.dvd_of_dvd_mul_right (hξ.dvd_of_pow_eq_one _ h1))
    (hmn.symm.dvd_of_dvd_mul_right (hη.dvd_of_pow_eq_one _ h2))

private lemma pow_mod_eq {M : Type*} [Monoid M] {ζ : M} {n : ℕ} (hζ : ζ ^ n = 1) (k : ℕ) :
    ζ ^ k = ζ ^ (k % n) := by
  conv_lhs => rw [← Nat.div_add_mod k n]
  rw [pow_add, pow_mul, hζ, one_pow, one_mul]

private lemma zmod_pow_add {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : ζ ^ n = 1) (a b : ZMod n) :
    ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by rw [ZMod.val_add, ← pow_mod_eq hζ, pow_add]

private lemma zmod_pow_mul {n : ℕ} {ζ : ℂ} (hζ : ζ ^ n = 1) (a b : ZMod n) :
    ζ ^ (a * b).val = (ζ ^ a.val) ^ b.val := by rw [ZMod.val_mul, ← pow_mod_eq hζ, pow_mul]

private lemma zmod_pow_neg {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : ζ ^ n = 1) (a : ZMod n) :
    ζ ^ a.val * ζ ^ (-a).val = 1 := by
  rw [← zmod_pow_add hζ, add_neg_cancel, ZMod.val_zero, pow_zero]

private lemma zmod_sum_pow_mul {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    (d : ZMod n) : ∑ t : ZMod n, ζ ^ (t * d).val = if d = 0 then (n : ℂ) else 0 := by
  by_cases hd : d = 0
  · subst hd; simp [ZMod.card]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd]
    have hmul : ζ ^ d.val * ∑ t : ZMod n, ζ ^ (t * d).val =
        ∑ t : ZMod n, ζ ^ (t * d).val := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod n)) _ _ fun t ↦ ?_
      change ζ ^ d.val * ζ ^ (t * d).val = ζ ^ ((t + 1) * d).val
      rw [add_mul, one_mul, zmod_pow_add hζ.pow_eq_one, mul_comm]
    have hne : ζ ^ d.val ≠ 1 := fun h1 ↦ hd ((ZMod.val_eq_zero d).mp
      (Nat.eq_zero_of_dvd_of_lt (hζ.dvd_of_pow_eq_one d.val h1) (ZMod.val_lt d)))
    exact (mul_eq_zero.mp (show (ζ ^ d.val - 1) * ∑ t : ZMod n, ζ ^ (t * d).val = 0 by
      rw [sub_mul, one_mul, hmul, sub_self])).resolve_left (sub_ne_zero.mpr hne)

private lemma zmod_fourier_eval {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    (f : ZMod n → ℤ) (x : ZMod n) :
    ∑ t : ZMod n, (∑ y : ZMod n, (f y : ℂ) * ζ ^ (t * y).val) * ζ ^ (-(t * x)).val =
      (n : ℂ) * (f x : ℂ) := by
  calc _ = ∑ t : ZMod n, ∑ y : ZMod n, (f y : ℂ) * ζ ^ (t * (y - x)).val :=
        Finset.sum_congr rfl fun t _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun y _ ↦ by
            rw [mul_assoc, ← zmod_pow_add hζ.pow_eq_one, show t * y + -(t * x) =
              t * (y - x) by ring]
    _ = ∑ y : ZMod n, (f y : ℂ) * ∑ t : ZMod n, ζ ^ (t * (y - x)).val := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum _ _ _).symm
    _ = (n : ℂ) * (f x : ℂ) := by simp_rw [zmod_sum_pow_mul hζ, sub_eq_zero]; simp [mul_comm]

private lemma exists_algHom_cyclotomicField {n : ℕ} [NeZero n]
    [IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ)] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    ∃ φ : CyclotomicField n ℚ →ₐ[ℚ] ℂ,
      φ (IsCyclotomicExtension.zeta n ℚ (CyclotomicField n ℚ)) = ζ := by
  let K := CyclotomicField n ℚ
  have hζ₀ := IsCyclotomicExtension.zeta_spec n ℚ K
  let pb := hζ₀.powerBasis ℚ
  have hgen : pb.gen = IsCyclotomicExtension.zeta n ℚ K := hζ₀.powerBasis_gen ℚ
  have haeval : Polynomial.aeval ζ (minpoly ℚ pb.gen) = 0 := by
    rw [hgen, (hζ₀.minpoly_eq_cyclotomic_of_irreducible
      (cyclotomic.irreducible_rat (NeZero.pos n))).symm,
      Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact hζ.isRoot_cyclotomic (NeZero.pos n)
  exact ⟨pb.lift ζ haeval, hgen ▸ pb.lift_gen ζ haeval⟩

private lemma star_eq_pow_pred_of_pow_eq_one {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hζ : ζ ^ n = 1) :
    star ζ = ζ ^ (n - 1) := by
  have hnorm : ‖ζ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) hn.ne').mp
    (by rw [← norm_pow, hζ, norm_one])
  have hmul : ζ * star ζ = 1 := by
    rw [mul_comm, Complex.star_def, Complex.conj_mul', hnorm]; norm_num
  have hmul2 : ζ * ζ ^ (n - 1) = 1 := by rw [← pow_succ', Nat.sub_add_cancel hn, hζ]
  exact mul_left_cancel₀ (fun h0 ↦ zero_ne_one (by rwa [h0, zero_mul] at hmul))
    (hmul.trans hmul2.symm)

private lemma ideal_eq_pow_of_unique_prime_over {K : Type*} [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime)
    {P : Ideal (𝓞 K)} (hP : Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K) = {P})
    {I : Ideal (𝓞 K)} (hI0 : I ≠ ⊥) (hdvd : I ∣ Ideal.span {(p : 𝓞 K)} ^ 2) :
    ∃ m : ℕ, I = P ^ m := by
  let pI : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hp_max : pI.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  have hmem : ∀ Q ∈ UniqueFactorizationMonoid.normalizedFactors I, Q = P := fun Q hQ ↦ by
    have hQp : Prime Q := UniqueFactorizationMonoid.prime_of_normalized_factor Q hQ
    have hQi : Q.IsPrime := Ideal.isPrime_of_prime hQp
    have hQdvd : Q ∣ Ideal.span {(p : 𝓞 K)} := hQp.dvd_of_dvd_pow
      (dvd_trans (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hQ) hdvd)
    have hle : pI ≤ Q.comap (algebraMap ℤ (𝓞 K)) := by
      rw [Ideal.span_singleton_le_iff_mem]
      simpa using Ideal.le_of_dvd hQdvd (Ideal.subset_span rfl)
    have hne : Q.comap (algebraMap ℤ (𝓞 K)) ≠ ⊤ := fun htop ↦ by
      have h1 : (1 : ℤ) ∈ Q.comap (algebraMap ℤ (𝓞 K)) := htop ▸ Submodule.mem_top
      exact hQi.ne_top (Ideal.eq_top_of_isUnit_mem Q (by simpa using h1) isUnit_one)
    have hQin : Q ∈ Ideal.primesOver pI (𝓞 K) := ⟨hQi, ⟨hp_max.eq_of_le hne hle⟩⟩
    rwa [hP, Set.mem_singleton_iff] at hQin
  have hprod := Ideal.prod_normalizedFactors_eq_self hI0
  rw [Multiset.eq_replicate.mpr ⟨rfl, hmem⟩, Multiset.prod_replicate] at hprod
  exact ⟨(UniqueFactorizationMonoid.normalizedFactors I).card, hprod.symm⟩

private lemma exists_root_of_unity_mul_prime {n p : ℕ} [NeZero n] (hp : p.Prime)
    (huniq : (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 (CyclotomicField n ℚ))).ncard = 1)
    {α α' : 𝓞 (CyclotomicField n ℚ)}
    (hφ_α' : ∀ φ : CyclotomicField n ℚ →+* ℂ,
      φ (α' : CyclotomicField n ℚ) = star (φ (α : CyclotomicField n ℚ)))
    (hnorm : ∀ φ : CyclotomicField n ℚ →+* ℂ,
      ‖φ (α : CyclotomicField n ℚ)‖ ^ 2 = (p : ℝ) ^ 2) :
    ∃ u : 𝓞 (CyclotomicField n ℚ),
      α = (p : 𝓞 (CyclotomicField n ℚ)) * u ∧
        (u : CyclotomicField n ℚ) ^ (if Even n then n else 2 * n) = 1 := by
  have : NeZero (n : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne n)⟩
  let K := CyclotomicField n ℚ
  have : IsCyclotomicExtension {n} ℚ K := CyclotomicField.isCyclotomicExtension n ℚ
  have hprod : α * α' = (p : 𝓞 K) ^ 2 := by
    obtain ⟨φ, _⟩ := exists_algHom_cyclotomicField (Complex.isPrimitiveRoot_exp n (NeZero.ne n))
    apply Subtype.ext; apply φ.injective
    have hmul : φ.toRingHom ((α * α' : 𝓞 K) : K) =
        φ.toRingHom (α : K) * star (φ.toRingHom (α : K)) := by
      change φ.toRingHom ((algebraMap (𝓞 K) K) (α * α')) = _
      rw [map_mul, map_mul]; exact congrArg (φ.toRingHom (α : K) * ·) (hφ_α' φ.toRingHom)
    change φ.toRingHom ((α * α' : 𝓞 K) : K) = φ.toRingHom (((p : 𝓞 K) ^ 2 : 𝓞 K) : K)
    rw [hmul, mul_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      hnorm φ.toRingHom]; simp
  obtain ⟨P, hP⟩ := Set.ncard_eq_one.mp huniq
  have hPmem : P ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K) := hP ▸ Set.mem_singleton P
  have hp0 : (p : 𝓞 K) ≠ 0 := fun h ↦ hp.ne_zero (Nat.cast_eq_zero.mp
    (show ((p : ℕ) : K) = 0 by simpa using congrArg (algebraMap (𝓞 K) K) h))
  have hα0 : α ≠ 0 := fun h ↦ pow_ne_zero 2 hp0 (by rw [h, zero_mul] at hprod; exact hprod.symm)
  obtain ⟨a, ha⟩ := ideal_eq_pow_of_unique_prime_over hp hP
    (Ideal.span_singleton_eq_bot.not.mpr hα0)
    ⟨Ideal.span {α'}, by rw [Ideal.span_singleton_mul_span_singleton, hprod,
      Ideal.span_singleton_pow]⟩
  obtain ⟨e, he⟩ := ideal_eq_pow_of_unique_prime_over hp hP
    (Ideal.span_singleton_eq_bot.not.mpr hp0) ⟨Ideal.span {(p : 𝓞 K)}, sq _⟩
  have hnorm_abs : ∀ φ : K →+* ℂ, ‖φ (α : K)‖ = (p : ℝ) := fun φ ↦ by
    nlinarith [hnorm φ, norm_nonneg (φ (α : K)), Nat.cast_nonneg (α := ℝ) p]
  have habs_eq : Ideal.absNorm (Ideal.span {α}) = Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) := by
    rw [Ideal.absNorm_span_singleton, Ideal.absNorm_span_singleton]
    have hcast : ∀ x : 𝓞 K, ((Algebra.norm ℤ x).natAbs : ℝ) =
        ∏ σ : K →ₐ[ℚ] ℂ, ‖σ (x : K)‖ :=
      fun x ↦ by
        have hemb : ((Algebra.norm ℚ (x : K) : ℚ) : ℂ) = ∏ σ : K →ₐ[ℚ] ℂ, σ (x : K) := by
          simpa using Algebra.norm_eq_prod_embeddings (K := ℚ) (L := K) (E := ℂ) (x : K)
        rw [← norm_prod, ← hemb, ← Algebra.coe_norm_int, Rat.cast_intCast, Complex.norm_intCast,
          ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast (show ((Algebra.norm ℤ α).natAbs : ℝ) =
        ((Algebra.norm ℤ (p : 𝓞 K)).natAbs : ℝ) by
      rw [hcast α, hcast (p : 𝓞 K)]; refine Finset.prod_congr rfl fun σ _ ↦ ?_
      change ‖σ.toRingHom (α : K)‖ = ‖σ ((p : 𝓞 K) : K)‖; rw [hnorm_abs σ.toRingHom]; simp)
  rw [ha, he, map_pow, map_pow] at habs_eq
  have hP_ne_bot : P ≠ ⊥ := fun hbot ↦ hp0 (by
    have hmem_p : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.subset_span rfl
    rw [hPmem.2.over] at hmem_p; simpa [hbot] using hmem_p)
  have hP_gt : 1 < Ideal.absNorm P := by
    have h0 : Ideal.absNorm P ≠ 0 := by rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact hP_ne_bot
    have h1 : Ideal.absNorm P ≠ 1 := by rw [ne_eq, Ideal.absNorm_eq_one_iff]; exact hPmem.1.ne_top
    omega
  obtain ⟨u, hu⟩ : (p : 𝓞 K) ∣ α := by
    rw [← Ideal.mem_span_singleton, he, ← Nat.pow_right_injective hP_gt habs_eq, ← ha]
    exact Ideal.subset_span rfl
  have hu_norm : ∀ φ : K →+* ℂ, ‖φ (u : K)‖ = 1 := fun φ ↦ by
    have hK : (α : K) = (p : K) * (u : K) := by
      change (algebraMap (𝓞 K) K) α = _; rw [hu, map_mul, map_natCast]
    have hmul : ‖φ (α : K)‖ = (p : ℝ) * ‖φ (u : K)‖ := by
      rw [hK, map_mul, norm_mul, map_natCast, Complex.norm_natCast]
    nlinarith [hnorm_abs φ, Nat.cast_pos (α := ℝ).mpr hp.pos]
  obtain ⟨m, hm_pos, hm_pow⟩ := NumberField.Embeddings.pow_eq_one_of_norm_eq_one K ℂ
    (NumberField.RingOfIntegers.isIntegral_coe u) hu_norm
  have hu_pow_O : u ^ m = 1 := Subtype.ext (by
    change (algebraMap (𝓞 K) K) (u ^ m) = 1; rw [map_pow]; exact hm_pow)
  obtain ⟨u', hu'⟩ := isUnit_iff_exists_inv.mpr
    ⟨u ^ (m - 1), by rw [← pow_succ', Nat.sub_add_cancel hm_pos, hu_pow_O]⟩
  have hu'_tor : u' ∈ NumberField.Units.torsion K := by
    rw [NumberField.Units.mem_torsion]; intro w
    rw [← NumberField.InfinitePlace.norm_embedding_eq,
      show (u' : K) = (u : K) by rw [← NumberField.Units.coe_coe, hu']]; exact hu_norm w.embedding
  have hpow := NumberField.Units.pow_torsionOrder_eq_one K hu'_tor
  rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := n) (K := K)] at hpow
  refine ⟨u, hu, ?_⟩
  have hK : ((u' : (𝓞 K)ˣ) : K) ^ (if Even n then n else 2 * n) = 1 := by
    rw [← NumberField.Units.coe_pow, hpow, NumberField.Units.coe_one]
  simpa [← NumberField.Units.coe_coe, hu'] using hK

/-! ### 1. Prime-Power Cyclotomic Norm-$p^2$ Characterization -/

/-- If `p` is a prime, `0 < a`, and `f : ZMod (p ^ a) → ℤ` has squared modulus `p ^ 2`
at every primitive `p ^ a`-th root of unity, then its Fourier transform at every primitive
`p ^ a`-th root of unity equals `ε * p * ζ ^ j` for a single sign `ε ∈ {1, -1}` and shift `j`. -/
theorem exists_sign_mul_prime_mul_pow_of_normSq_eq_prime_sq
    {p a : ℕ} [hp : Fact p.Prime] (ha : 0 < a) (f : ZMod (p ^ a) → ℤ)
    (hf : ∀ ζ : ℂ, IsPrimitiveRoot ζ (p ^ a) →
      ‖∑ x : ZMod (p ^ a), (f x : ℂ) * ζ ^ x.val‖ ^ 2 = (p : ℝ) ^ 2) :
    ∃ (ε : ℤ) (j : ZMod (p ^ a)), (ε = 1 ∨ ε = -1) ∧
      ∀ ζ : ℂ, IsPrimitiveRoot ζ (p ^ a) →
        ∑ x : ZMod (p ^ a), (f x : ℂ) * ζ ^ x.val = (ε * p : ℂ) * ζ ^ j.val := by
  have hp_prime : p.Prime := hp.out
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp_prime.ne_zero⟩
  have : NeZero ((p ^ a : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne (p ^ a))⟩
  let K := CyclotomicField (p ^ a) ℚ
  have : IsCyclotomicExtension {p ^ a} ℚ K := CyclotomicField.isCyclotomicExtension (p ^ a) ℚ
  let ζ₀ : K := IsCyclotomicExtension.zeta (p ^ a) ℚ K
  have hζ₀ : IsPrimitiveRoot ζ₀ (p ^ a) := IsCyclotomicExtension.zeta_spec (p ^ a) ℚ K
  have hζ₀_coe : (algebraMap (𝓞 K) K) hζ₀.toInteger = ζ₀ := hζ₀.coe_toInteger
  let α : 𝓞 K := ∑ x : ZMod (p ^ a), (f x : 𝓞 K) * hζ₀.toInteger ^ x.val
  let α' : 𝓞 K := ∑ x : ZMod (p ^ a), (f x : 𝓞 K) * (hζ₀.toInteger ^ (p ^ a - 1)) ^ x.val
  have hφ_α : ∀ φ : K →+* ℂ, φ (α : K) = ∑ x : ZMod (p ^ a), (f x : ℂ) * (φ ζ₀) ^ x.val :=
    fun φ ↦ by simp [α, map_sum, map_mul, map_pow, map_intCast, hζ₀_coe]
  have hφ_α' : ∀ φ : K →+* ℂ, φ (α' : K) = star (φ (α : K)) := fun φ ↦ by
    have hstar := star_eq_pow_pred_of_pow_eq_one (NeZero.pos (p ^ a))
      (hζ₀.map_of_injective φ.injective).pow_eq_one
    rw [hφ_α]
    simp only [α', map_sum, map_mul, map_pow, map_intCast, hζ₀_coe, star_sum, star_mul',
      star_pow, Complex.star_def]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [← Complex.star_def, hstar, mul_comm]
  have hnorm : ∀ φ : K →+* ℂ, ‖φ (α : K)‖ ^ 2 = (p : ℝ) ^ 2 := fun φ ↦ by
    rw [hφ_α]; exact hf (φ ζ₀) (hζ₀.map_of_injective φ.injective)
  have huniq : (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K)).ncard = 1 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    have hKa : IsCyclotomicExtension {p ^ (k + 1)} ℚ (CyclotomicField (p ^ (k + 1)) ℚ) :=
      CyclotomicField.isCyclotomicExtension (p ^ (k + 1)) ℚ
    have hcard := IsCyclotomicExtension.Rat.ncard_primesOver_of_prime_pow
      (p := p) (k := k) (K := CyclotomicField (p ^ (k + 1)) ℚ)
    subst hk; simpa [K] using hcard
  obtain ⟨u, hu, hu_pow⟩ := exists_root_of_unity_mul_prime hp_prime huniq hφ_α' hnorm
  rcases hp_prime.eq_two_or_odd' with rfl | hp_odd
  · have heven : Even (2 ^ a) := even_iff_two_dvd.mpr (dvd_pow_self 2 ha.ne')
    rw [ite_eq_left_iff.mpr fun h ↦ absurd heven h] at hu_pow
    obtain ⟨k, _, hk⟩ := hζ₀.eq_pow_of_pow_eq_one hu_pow
    refine ⟨1, (k : ZMod (2 ^ a)), Or.inl rfl, fun ζ hζ ↦ ?_⟩
    obtain ⟨φ, hφ⟩ := exists_algHom_cyclotomicField hζ
    have hαK : (α : K) = (2 : K) * ζ₀ ^ k := by
      change (algebraMap (𝓞 K) K) α = _
      rw [hu, map_mul, map_natCast, Nat.cast_ofNat]; exact congrArg ((2 : K) * ·) hk.symm
    have hLHS : φ (α : K) = ∑ x : ZMod (2 ^ a), (f x : ℂ) * ζ ^ x.val := by
      have h0 := hφ_α φ.toRingHom
      change φ (α : K) = ∑ x : ZMod (2 ^ a), (f x : ℂ) * (φ ζ₀) ^ x.val at h0; rwa [hφ] at h0
    have hmap := hLHS ▸ congrArg φ hαK
    rw [hmap, map_mul, map_ofNat, map_pow, hφ, ZMod.val_natCast, ← pow_mod_eq hζ.pow_eq_one]
    push_cast; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hp_odd.pow)] at hu_pow
    have hneg_prim : IsPrimitiveRoot (-ζ₀) (2 * p ^ a) := by
      simpa [neg_one_mul] using isPrimitiveRoot_mul_of_coprime
        (IsPrimitiveRoot.neg_one (R := K) 0 (by norm_num)) hζ₀
        (Nat.coprime_two_left.mpr hp_odd.pow)
    have : NeZero (2 * p ^ a) := ⟨mul_ne_zero two_ne_zero (NeZero.ne (p ^ a))⟩
    obtain ⟨k, _, hk⟩ := hneg_prim.eq_pow_of_pow_eq_one hu_pow
    refine ⟨(-1 : ℤ) ^ k, (k : ZMod (p ^ a)), ?_, fun ζ hζ ↦ ?_⟩
    · rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · left; simp [← two_mul, pow_mul]
      · right; simp [pow_succ, pow_mul]
    · obtain ⟨φ, hφ⟩ := exists_algHom_cyclotomicField hζ
      have huK : (u : K) = (-1 : K) ^ k * ζ₀ ^ k := by rw [← hk, neg_eq_neg_one_mul, mul_pow]
      have hαK : (α : K) = (p : K) * ((-1 : K) ^ k * ζ₀ ^ k) := by
        change (algebraMap (𝓞 K) K) α = _
        rw [hu, map_mul, map_natCast]; exact congrArg _ huK
      have hLHS : φ (α : K) = ∑ x : ZMod (p ^ a), (f x : ℂ) * ζ ^ x.val := by
        have h0 := hφ_α φ.toRingHom
        change φ (α : K) = ∑ x : ZMod (p ^ a), (f x : ℂ) * (φ ζ₀) ^ x.val at h0
        rwa [hφ] at h0
      have hmap := hLHS ▸ congrArg φ hαK
      rw [hmap, map_mul, map_mul, map_natCast, map_pow, map_pow, map_neg, map_one, hφ,
        ZMod.val_natCast, ← pow_mod_eq hζ.pow_eq_one]
      push_cast; ring

/-! ### 2. Norm-$p^2$ Characterization in $\mathbb{Z}[\zeta_p, i]$ for $p \equiv 3 \pmod{4}$ -/

/-- If `p` is a prime with `p % 4 = 3` and `f : ZMod p × ZMod 4 → ℤ` satisfies
`‖∑ x, ∑ k, f (x, k) * ζ ^ x * I ^ k‖ ^ 2 = p ^ 2` for every primitive `p`-th root `ζ`,
then there exist `r : ZMod 4` and `j : ZMod p` such that the character sum equals
`p * I ^ r * ζ ^ j` for every primitive `p`-th root `ζ`. -/
theorem exists_unit_mul_prime_mul_pow_of_normSq_eq_prime_sq_mod_four_eq_three
    {p : ℕ} [hp : Fact p.Prime] (hp3 : p % 4 = 3) (f : ZMod p × ZMod 4 → ℤ)
    (hf : ∀ ζ : ℂ, IsPrimitiveRoot ζ p →
      ‖∑ x : ZMod p, ∑ k : ZMod 4,
        (f (x, k) : ℂ) * ζ ^ x.val * Complex.I ^ k.val‖ ^ 2 = (p : ℝ) ^ 2) :
    ∃ (r : ZMod 4) (j : ZMod p),
      ∀ ζ : ℂ, IsPrimitiveRoot ζ p →
        ∑ x : ZMod p, ∑ k : ZMod 4,
          (f (x, k) : ℂ) * ζ ^ x.val * Complex.I ^ k.val =
            (p : ℂ) * Complex.I ^ r.val * ζ ^ j.val := by
  have hp_prime : p.Prime := hp.out
  have : NeZero (4 * p) := ⟨mul_ne_zero (by norm_num) hp_prime.ne_zero⟩
  have : NeZero ((4 * p : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne (4 * p))⟩
  have hp_ndvd4 : ¬ p ∣ 4 := fun h ↦ by
    have hle := Nat.le_of_dvd (by norm_num) h; have : p = 3 := by omega
    subst this; norm_num at h
  have hcop4p : Nat.Coprime 4 p := (hp_prime.coprime_iff_not_dvd.mpr hp_ndvd4).symm
  let K := CyclotomicField (4 * p) ℚ
  have : IsCyclotomicExtension {4 * p} ℚ K := CyclotomicField.isCyclotomicExtension (4 * p) ℚ
  let η : K := IsCyclotomicExtension.zeta (4 * p) ℚ K
  have hη : IsPrimitiveRoot η (4 * p) := IsCyclotomicExtension.zeta_spec (4 * p) ℚ K
  have hη_coe : (algebraMap (𝓞 K) K) hη.toInteger = η := hη.coe_toInteger
  let α : 𝓞 K := ∑ x : ZMod p, ∑ k : ZMod 4,
    (f (x, k) : 𝓞 K) * (hη.toInteger ^ 4) ^ x.val * (hη.toInteger ^ p) ^ k.val
  let α' : 𝓞 K := ∑ x : ZMod p, ∑ k : ZMod 4,
    (f (x, k) : 𝓞 K) * (hη.toInteger ^ (4 * p - 1)) ^ (4 * x.val + p * k.val)
  have hφ_α : ∀ φ : K →+* ℂ, φ (α : K) = ∑ x : ZMod p, ∑ k : ZMod 4,
      (f (x, k) : ℂ) * ((φ η) ^ 4) ^ x.val * ((φ η) ^ p) ^ k.val := fun φ ↦ by
    simp [α, map_sum, map_mul, map_pow, map_intCast, hη_coe]
  have hφ_α' : ∀ φ : K →+* ℂ, φ (α' : K) = star (φ (α : K)) := fun φ ↦ by
    have hstar := star_eq_pow_pred_of_pow_eq_one (NeZero.pos (4 * p))
      (hη.map_of_injective φ.injective).pow_eq_one
    rw [hφ_α]
    simp only [α', map_sum, map_mul, map_pow, map_intCast, hη_coe, star_sum, star_mul',
      star_pow, Complex.star_def]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      rw [← Complex.star_def, hstar, pow_add, pow_mul, pow_mul]; ring
  have hnorm : ∀ φ : K →+* ℂ, ‖φ (α : K)‖ ^ 2 = (p : ℝ) ^ 2 := fun φ ↦ by
    have hprim : IsPrimitiveRoot (φ η) (4 * p) := hη.map_of_injective φ.injective
    have hprim_p : IsPrimitiveRoot ((φ η) ^ 4) p := by
      simpa [Nat.mul_div_cancel_left p (by norm_num : 0 < 4)] using
        hprim.pow_of_dvd (by norm_num) (dvd_mul_right 4 p)
    have hprim_4 : IsPrimitiveRoot ((φ η) ^ p) 4 := by
      simpa [Nat.mul_div_cancel 4 hp_prime.pos] using
        hprim.pow_of_dvd hp_prime.ne_zero (dvd_mul_left p 4)
    have hI_or : (φ η) ^ p = Complex.I ∨ (φ η) ^ p = -Complex.I := by
      have h2 : ((φ η) ^ p) ^ 2 ≠ 1 := fun h ↦ by have := hprim_4.dvd_of_pow_eq_one 2 h; omega
      have hsq : ((φ η) ^ p) ^ 2 = -1 :=
        (mul_eq_zero.mp (by linear_combination hprim_4.pow_eq_one :
            (((φ η) ^ p) ^ 2 - 1) * (((φ η) ^ p) ^ 2 + 1) = 0)).elim
          (fun h ↦ absurd (sub_eq_zero.mp h) h2) eq_neg_of_add_eq_zero_left
      exact (mul_eq_zero.mp (by linear_combination hsq - Complex.I_sq :
          ((φ η) ^ p - Complex.I) * ((φ η) ^ p + Complex.I) = 0)).imp
        sub_eq_zero.mp eq_neg_of_add_eq_zero_left
    rw [hφ_α]
    rcases hI_or with hI | hnegI
    · rw [hI]; exact hf ((φ η) ^ 4) hprim_p
    · rw [hnegI, ← Complex.norm_conj]
      have hconj : (starRingEnd ℂ) (∑ x : ZMod p, ∑ k : ZMod 4,
          (f (x, k) : ℂ) * ((φ η) ^ 4) ^ x.val * (-Complex.I) ^ k.val) =
          ∑ x : ZMod p, ∑ k : ZMod 4,
            (f (x, k) : ℂ) * (star ((φ η) ^ 4)) ^ x.val * Complex.I ^ k.val := by
        simp only [map_sum, map_mul, map_pow, map_intCast, map_neg, Complex.conj_I, neg_neg]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          rw [Complex.star_def, map_pow]
      rw [hconj]
      exact hf (star ((φ η) ^ 4)) (by
        rw [star_eq_pow_pred_of_pow_eq_one hp_prime.pos hprim_p.pow_eq_one]
        exact hprim_p.pow_of_coprime (p - 1)
          ((Nat.coprime_self_sub_left hp_prime.pos).mpr (Nat.coprime_one_left p)))
  have huniq : (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K)).ncard = 1 := by
    let pI : Ideal ℤ := Ideal.span {(p : ℤ)}
    let _ : Fintype (Ideal.primesOver pI (𝓞 K)) :=
      (IsDedekindDomain.primesOver_finite pI (𝓞 K)).fintype
    have : pI.IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible
        (Nat.prime_iff_prime_int.mp hp_prime).irreducible
    have hord : orderOf (p : ZMod 4) = 2 := by
      rw [show (p : ZMod 4) = (3 : ZMod 4) by rw [← ZMod.natCast_mod p 4, hp3]; norm_cast,
        orderOf_eq_iff (by norm_num)]
      exact ⟨by decide, fun m hm _ ↦ by interval_cases m; decide⟩
    have hterm : ∀ Q : Ideal.primesOver pI (𝓞 K),
        Q.val.ramificationIdx ℤ * Q.val.inertiaDeg ℤ = 2 * (p - 1) := fun Q ↦ by
      have : Q.val.IsPrime := Q.property.1; have : Q.val.LiesOver pI := Q.property.2
      rw [IsCyclotomicExtension.Rat.ramificationIdx_eq (n := 4 * p) (p := p) (k := 0) (m := 4)
          (K := K) (P := Q.val) (by ring) hp_ndvd4,
        IsCyclotomicExtension.Rat.inertiaDeg_eq (n := 4 * p) (p := p) (k := 0) (m := 4)
          (K := K) (P := Q.val) (by ring) hp_ndvd4, hord]; simp [mul_comm]
    have hcard_eq : Fintype.card (Ideal.primesOver pI (𝓞 K)) * (2 * (p - 1)) = 2 * (p - 1) := by
      rw [← show ∑ Q : Ideal.primesOver pI (𝓞 K), Q.val.ramificationIdx ℤ * Q.val.inertiaDeg ℤ =
          Fintype.card (Ideal.primesOver pI (𝓞 K)) * (2 * (p - 1)) by simp [hterm],
        Ideal.sum_ramification_inertia_eq_finrank (R := ℤ) (S := 𝓞 K) (p := pI),
        NumberField.RingOfIntegers.rank K, IsCyclotomicExtension.Rat.finrank (k := 4 * p) (K := K),
        Nat.totient_mul hcop4p, Nat.totient_prime hp_prime, show Nat.totient 4 = 2 by decide]
    rw [Set.ncard_eq_toFinset_card' (Ideal.primesOver pI (𝓞 K)), Set.toFinset_card]
    exact Nat.eq_of_mul_eq_mul_right (show 0 < 2 * (p - 1) by have := hp_prime.two_le; omega)
      (by simpa using hcard_eq)
  obtain ⟨u, hu, hu_pow⟩ := exists_root_of_unity_mul_prime hp_prime huniq hφ_α' hnorm
  rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨2 * p, by ring⟩ h] at hu_pow
  obtain ⟨t, _, ht⟩ := hη.eq_pow_of_pow_eq_one hu_pow
  let r : ZMod 4 := -(t : ZMod 4)
  let c : ℕ := (p + 1) / 4
  have hc4 : 4 * c = p + 1 := by omega
  let j : ZMod p := ((c : ZMod p) * (t : ZMod p))
  have hmod4p : (p * r.val + 4 * j.val) ≡ t [MOD 4 * p] := by
    have hmod {m : ℕ} [NeZero m] (hZ : ((p * r.val + 4 * j.val : ℕ) : ZMod m) = (t : ZMod m)) :
        (p * r.val + 4 * j.val) % m = t % m := by
      have := congrArg ZMod.val hZ; rwa [ZMod.val_natCast, ZMod.val_natCast] at this
    refine (Nat.modEq_and_modEq_iff_modEq_mul hcop4p).mp ⟨hmod ?_, hmod ?_⟩
    · push_cast
      simp [r, show (p : ZMod 4) = -1 by rw [← ZMod.natCast_mod p 4, hp3]; decide,
        show (4 : ZMod 4) = 0 by decide]
    · push_cast
      have h4c : (4 : ZMod p) * (c : ZMod p) = 1 := by
        have : ((4 * c : ℕ) : ZMod p) = ((p + 1 : ℕ) : ZMod p) := by rw [hc4]
        push_cast at this; simpa using this
      simp only [j, ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, zero_add]
      rw [← mul_assoc, h4c, one_mul]
  have hηt : η ^ t = (η ^ p) ^ r.val * (η ^ 4) ^ j.val := by
    rw [pow_mod_eq hη.pow_eq_one t, ← hmod4p, ← pow_mod_eq hη.pow_eq_one, pow_add, pow_mul,
      pow_mul]
  refine ⟨r, j, fun ζ hζ ↦ ?_⟩
  have hcop_cp : Nat.Coprime c p := Nat.coprime_of_dvd fun q hq hqc hqp ↦
    hq.not_dvd_one ((Nat.dvd_add_right hqp).mp (hc4 ▸ dvd_mul_of_dvd_right hqc 4))
  have hnegI4 : (-Complex.I) ^ 4 = 1 := by ring_nf; simp
  have hprim_negI : IsPrimitiveRoot (-Complex.I) 4 := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨hnegI4, fun l hl ↦ Nat.dvd_of_mod_eq_zero ?_⟩
    have hl' : (-Complex.I) ^ (l % 4) = 1 := (pow_mod_eq hnegI4 l).symm.trans hl
    have hlt : l % 4 < 4 := Nat.mod_lt l (by norm_num)
    interval_cases l % 4
    · rfl
    · exact absurd (congrArg Complex.im hl') (by norm_num)
    · exact absurd (congrArg Complex.re hl') (by norm_num [sq])
    · exact absurd (congrArg Complex.im hl') (by norm_num [pow_succ])
  obtain ⟨φ, hφ⟩ := exists_algHom_cyclotomicField
    (isPrimitiveRoot_mul_of_coprime hprim_negI (hζ.pow_of_coprime c hcop_cp) hcop4p)
  have hφ4 : (φ η) ^ 4 = ζ := by
    rw [hφ, mul_pow, hnegI4, one_mul, ← pow_mul, mul_comm c 4, hc4, pow_succ, hζ.pow_eq_one,
      one_mul]
  have hφp : (φ η) ^ p = Complex.I := by
    rw [hφ, mul_pow, ← pow_mul, mul_comm c p, pow_mul, hζ.pow_eq_one, one_pow, mul_one,
      pow_mod_eq hnegI4, hp3]; ring_nf; simp
  have hαK : (α : K) = (p : K) * ((η ^ p) ^ r.val * (η ^ 4) ^ j.val) := by
    change (algebraMap (𝓞 K) K) α = _; rw [hu, map_mul, map_natCast]
    exact congrArg ((p : K) * ·) (ht.symm.trans hηt)
  have hLHS : φ (α : K) = ∑ x : ZMod p, ∑ k : ZMod 4,
      (f (x, k) : ℂ) * ζ ^ x.val * Complex.I ^ k.val := by
    have h0 := hφ_α φ.toRingHom
    change φ (α : K) = ∑ x : ZMod p, ∑ k : ZMod 4,
      (f (x, k) : ℂ) * ((φ η) ^ 4) ^ x.val * ((φ η) ^ p) ^ k.val at h0; rwa [hφ4, hφp] at h0
  have hmap := hLHS ▸ congrArg φ hαK
  rw [hmap, map_mul, map_mul, map_natCast, map_pow, map_pow, map_pow, map_pow, hφ4, hφp]; ring

/-! ### 3. Difference of Value $p$ on $\mathbb{Z}/p^a\mathbb{Z}$ -/

/-- If `p` is a prime, `0 < a`, and `f : ZMod (p ^ a) → ℤ` has character-sum squared modulus
`p ^ 2` at every primitive `p ^ a`-th root of unity, then there exist `x₀, y : ZMod (p ^ a)`
with `|f x₀ - f y| = p`. -/
theorem exists_abs_sub_eq_prime_of_normSq_zmod_prime_sq
    {p a : ℕ} [hp : Fact p.Prime] (ha : 0 < a) (f : ZMod (p ^ a) → ℤ)
    (hf : ∀ ζ : ℂ, IsPrimitiveRoot ζ (p ^ a) →
      ‖∑ x : ZMod (p ^ a), (f x : ℂ) * ζ ^ x.val‖ ^ 2 = (p : ℝ) ^ 2) :
    ∃ x₀ y : ZMod (p ^ a), |f x₀ - f y| = (p : ℤ) := by
  have hp_prime : p.Prime := hp.out
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp_prime.ne_zero⟩
  obtain ⟨ε, j, hε, hj⟩ :=
    exists_sign_mul_prime_mul_pow_of_normSq_eq_prime_sq ha f hf
  let step : ZMod (p ^ a) := ((p ^ (a - 1) : ℕ) : ZMod (p ^ a))
  let y : ZMod (p ^ a) := j + step
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p ^ a : ℕ))
  have hζ : IsPrimitiveRoot ζ (p ^ a) := Complex.isPrimitiveRoot_exp (p ^ a) (NeZero.ne (p ^ a))
  have hζ1 : ζ ^ (p ^ a) = 1 := hζ.pow_eq_one
  have hterm : ∀ t : ZMod (p ^ a), (∑ x : ZMod (p ^ a), (f x : ℂ) * ζ ^ (t * x).val) *
        (ζ ^ (-(t * j)).val - ζ ^ (-(t * y)).val) =
      (ε * p : ℂ) * (1 - ζ ^ (-(t * step)).val) := fun t ↦ by
    by_cases hdvd : p ∣ t.val
    · obtain ⟨m, hm⟩ := hdvd
      have hpa : p * p ^ (a - 1) = p ^ a := by
        conv_rhs => rw [← Nat.sub_add_cancel ha, pow_succ']
      have htp : t * step = 0 := by
        rw [← ZMod.natCast_zmod_val t, hm]
        dsimp only [step]
        have hmul : ((p * m : ℕ) : ZMod (p ^ a)) * ((p ^ (a - 1) : ℕ) : ZMod (p ^ a)) =
            ((p ^ a : ℕ) : ZMod (p ^ a)) * (m : ZMod (p ^ a)) := by
          rw [← Nat.cast_mul, ← Nat.cast_mul, mul_right_comm, hpa]
        rw [hmul, ZMod.natCast_self, zero_mul]
      simp [show t * y = t * j by simp [y, mul_add, htp], htp]
    · have hsum : ∑ x : ZMod (p ^ a), (f x : ℂ) * ζ ^ (t * x).val =
          (ε * p : ℂ) * ζ ^ (t * j).val := by
        simpa [zmod_pow_mul hζ1] using hj (ζ ^ t.val) (hζ.pow_of_coprime t.val
          ((hp_prime.coprime_iff_not_dvd.mpr hdvd).symm.pow_right a))
      rw [hsum, mul_assoc, mul_sub, zmod_pow_neg hζ1 (t * j), ← zmod_pow_add hζ1,
        show t * j + -(t * y) = -(t * step) by simp [y, mul_add]]
  have hLHS : ∑ t : ZMod (p ^ a), (∑ x : ZMod (p ^ a), (f x : ℂ) * ζ ^ (t * x).val) *
        (ζ ^ (-(t * j)).val - ζ ^ (-(t * y)).val) =
      ((p ^ a : ℕ) : ℂ) * ((f j : ℂ) - (f y : ℂ)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, zmod_fourier_eval hζ f]
  have hRHS : ∑ t : ZMod (p ^ a), (ε * p : ℂ) * (1 - ζ ^ (-(t * step)).val) =
      (ε * p : ℂ) * ((p ^ a : ℕ) : ℂ) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    have hlt : p ^ (a - 1) < p ^ a :=
      Nat.pow_lt_pow_right hp_prime.one_lt (Nat.sub_lt ha zero_lt_one)
    have hpos : 0 < p ^ (a - 1) := pow_pos hp_prime.pos (a - 1)
    have hne : -step ≠ 0 := fun h ↦ by
      have hd := (ZMod.natCast_eq_zero_iff (p ^ (a - 1)) (p ^ a)).mp (neg_eq_zero.mp h)
      exact absurd (Nat.le_of_dvd hpos hd) (not_le_of_gt hlt)
    have hzero : ∑ t : ZMod (p ^ a), ζ ^ (-(t * step)).val = 0 := by
      simp_rw [show ∀ t : ZMod (p ^ a), -(t * step) = t * (-step) from fun t ↦ by ring,
        zmod_sum_pow_mul hζ]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
    rw [hzero, sub_zero]; simp [ZMod.card]
  have hsub : f j - f y = ε * (p : ℤ) := Int.cast_injective (α := ℂ) (by
    push_cast
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne (p ^ a)))
      (by rw [← hLHS, Finset.sum_congr rfl (fun t _ ↦ hterm t), hRHS, mul_comm]))
  exact ⟨j, y, by rw [hsub]; rcases hε with rfl | rfl <;> simp⟩

/-! ### 4. Fourier Inversion on $\mathbb{Z}/p\mathbb{Z}$ -/

/-- Exact Fourier inversion on `ZMod p` when every primitive character sum equals
`(c : ℂ) * ζ ^ j.val`. -/
theorem zmod_prime_eval_of_charSum_eq
    {p : ℕ} [hp : Fact p.Prime] (f : ZMod p → ℤ) (S c : ℤ) (j : ZMod p)
    (hS : ∑ x : ZMod p, f x = S)
    (hf : ∀ ζ : ℂ, IsPrimitiveRoot ζ p →
      ∑ x : ZMod p, (f x : ℂ) * ζ ^ x.val = (c : ℂ) * ζ ^ j.val) :
    ∀ x : ZMod p,
      (p : ℤ) * f x = S + c * (if x = j then (p : ℤ) - 1 else -1) := fun x ↦ by
  have hp_prime : p.Prime := hp.out
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p : ℕ))
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp_prime.ne_zero
  have hζ1 : ζ ^ p = 1 := hζ.pow_eq_one
  have hRHS : ∑ t : ZMod p, (∑ y : ZMod p, (f y : ℂ) * ζ ^ (t * y).val) * ζ ^ (-(t * x)).val =
      (S : ℂ) + (c : ℂ) * (if x = j then (p : ℂ) - 1 else -1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    have hterm : ∀ t ∈ Finset.univ.erase (0 : ZMod p),
        (∑ y : ZMod p, (f y : ℂ) * ζ ^ (t * y).val) * ζ ^ (-(t * x)).val =
        (c : ℂ) * ζ ^ (t * (j - x)).val := fun t ht ↦ by
      have hpos : 0 < t.val := Nat.pos_of_ne_zero fun h ↦
        Finset.ne_of_mem_erase ht ((ZMod.val_eq_zero t).mp h)
      have hcop : Nat.Coprime t.val p :=
        (hp_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hpos (ZMod.val_lt t))).symm
      have hsum : ∑ y : ZMod p, (f y : ℂ) * ζ ^ (t * y).val = (c : ℂ) * ζ ^ (t * j).val := by
        simpa [zmod_pow_mul hζ1] using hf (ζ ^ t.val) (hζ.pow_of_coprime t.val hcop)
      rw [hsum, mul_assoc, ← zmod_pow_add hζ1, show t * j + -(t * x) = t * (j - x) by ring]
    rw [show (∑ y : ZMod p, (f y : ℂ) * ζ ^ ((0 : ZMod p) * y).val) *
        ζ ^ (-((0 : ZMod p) * x)).val = (S : ℂ) by simp [← hS],
      Finset.sum_congr rfl hterm, ← Finset.mul_sum]; congr 2
    have hfull := zmod_sum_pow_mul hζ (j - x)
    rw [← Finset.add_sum_erase Finset.univ (fun t : ZMod p ↦ ζ ^ (t * (j - x)).val)
      (Finset.mem_univ 0)] at hfull
    simp only [zero_mul, ZMod.val_zero, pow_zero] at hfull
    rw [show ∑ t ∈ Finset.univ.erase (0 : ZMod p), ζ ^ (t * (j - x)).val =
        (if j - x = 0 then (p : ℂ) else 0) - 1 by linear_combination hfull]
    by_cases hxj : x = j
    · subst hxj; simp
    · simp [hxj, sub_ne_zero.mpr (Ne.symm hxj)]
  exact Int.cast_injective (α := ℂ) (by
    have heq := (zmod_fourier_eval hζ f x).symm.trans hRHS
    split_ifs at heq ⊢ <;> push_cast <;> exact heq)

/-- Exact Fourier inversion on `ZMod p` when every primitive character sum vanishes. -/
theorem zmod_prime_eval_of_charSum_zero
    {p : ℕ} [hp : Fact p.Prime] (f : ZMod p → ℤ) (S : ℤ) (hS : ∑ x : ZMod p, f x = S)
    (hf : ∀ ζ : ℂ, IsPrimitiveRoot ζ p → ∑ x : ZMod p, (f x : ℂ) * ζ ^ x.val = 0) :
    ∀ x : ZMod p, (p : ℤ) * f x = S := fun x ↦ by
  simpa using zmod_prime_eval_of_charSum_eq f S 0 0 hS (fun ζ hζ ↦ by simpa using hf ζ hζ) x

/-! ### 5. Vanishing Criterion and Divisibility in $\mathbb{Z}[\zeta_p]$ -/

/-- For a prime `p` and a primitive `p`-th root of unity `ζ : ℂ`, an integer linear combination
`∑ x : ZMod p, c x * ζ ^ x.val` vanishes if and only if `c` is constant. -/
theorem zmod_prime_sum_eq_zero_iff_const
    {p : ℕ} [hp : Fact p.Prime] (c : ZMod p → ℤ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ p) :
    ∑ x : ZMod p, (c x : ℂ) * ζ ^ x.val = 0 ↔ ∀ x y : ZMod p, c x = c y := by
  have hp_prime : p.Prime := hp.out
  constructor
  · intro hsum
    let P : ℚ[X] := ∑ k ∈ Finset.range p, Polynomial.C (c (k : ZMod p) : ℚ) * X ^ k
    have haeval : Polynomial.aeval ζ P = 0 := by
      have h1 : Polynomial.aeval ζ P =
          ∑ k ∈ Finset.range p, (c (k : ZMod p) : ℂ) * ζ ^ k := by
        simp [P, map_sum, map_mul, map_pow]
      have h2 : ∑ x : ZMod p, (c x : ℂ) * ζ ^ x.val =
          ∑ k ∈ Finset.range p, (c (k : ZMod p) : ℂ) * ζ ^ k :=
        Finset.sum_bij (fun x _ ↦ x.val) (fun x _ ↦ Finset.mem_range.mpr (ZMod.val_lt x))
          (fun x _ y _ hxy ↦ ZMod.val_injective p hxy)
          (fun k hk ↦ ⟨(k : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt
            (Finset.mem_range.mp hk)⟩) (fun x _ ↦ by rw [ZMod.natCast_zmod_val])
      exact h1.trans (h2.symm.trans hsum)
    obtain ⟨Q, hQ⟩ : cyclotomic p ℚ ∣ P := by
      rw [hζ.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hp_prime.pos)]
      exact minpoly.dvd ℚ ζ haeval
    have hP_deg : P.natDegree ≤ p - 1 := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      exact ⟨Nat.zero_le _, fun k hk ↦ (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
        (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk))⟩
    have hQ_deg : Q.natDegree = 0 := by
      by_cases hQ0 : Q = 0
      · simp [hQ0]
      · have hadd := Polynomial.natDegree_mul (Polynomial.cyclotomic_ne_zero p ℚ) hQ0
        rw [← hQ, Polynomial.natDegree_cyclotomic, Nat.totient_prime hp_prime] at hadd; omega
    obtain ⟨q, hq⟩ := Polynomial.natDegree_eq_zero.mp hQ_deg
    have hcoeff : ∀ (g : ℕ → ℚ) (k : ℕ), k < p →
        (∑ m ∈ Finset.range p, Polynomial.C (g m) * X ^ m).coeff k = g k := fun g k hk ↦ by
      have hl : (∑ m ∈ Finset.range p, Polynomial.C (g m) * X ^ m).coeff k =
          ∑ m ∈ Finset.range p, (Polynomial.C (g m) * X ^ m).coeff k := by simp
      rw [hl]; simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single k (fun _ _ h ↦ by simp [h.symm])
        (fun h ↦ absurd (Finset.mem_range.mpr hk) h)]; simp
    have hconst : ∀ x : ZMod p, (c x : ℚ) = q := fun x ↦ by
      have hx : x.val < p := ZMod.val_lt x
      have hP_c : P.coeff x.val = (c x : ℚ) := by
        simpa [P] using hcoeff (fun m ↦ (c (m : ZMod p) : ℚ)) x.val hx
      have hcyc_c : (cyclotomic p ℚ).coeff x.val = 1 := by
        rw [Polynomial.cyclotomic_prime ℚ p]; simpa using hcoeff (fun _ ↦ (1 : ℚ)) x.val hx
      rw [← hP_c, hQ, ← hq, mul_comm, Polynomial.coeff_C_mul, hcyc_c, mul_one]
    exact fun x y ↦ Int.cast_injective (α := ℚ) ((hconst x).trans (hconst y).symm)
  · intro hconst
    simp_rw [show ∀ x : ZMod p, (c x : ℂ) * ζ ^ x.val = (c 0 : ℂ) * ζ ^ x.val from
      fun x ↦ by rw [hconst x 0], ← Finset.mul_sum]
    have hzero : ∑ x : ZMod p, ζ ^ x.val = 0 := by
      simpa [mul_one, (one_ne_zero : (1 : ZMod p) ≠ 0)] using zmod_sum_pow_mul hζ (1 : ZMod p)
    rw [hzero, mul_zero]

/-- General divisibility criterion in `ℤ[ζ_p]`: if `m` divides `∑ x, b x * ζ ^ x.val` in `ℤ[ζ_p]`
and `b` vanishes at some coordinate `x₀ : ZMod p`, then `m ∣ b x` for every `x : ZMod p`. -/
theorem zmod_prime_dvd_coeff_of_mul_sum_eq {p : ℕ} [Fact p.Prime]
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) (m : ℤ) (f b : ZMod p → ℤ)
    (hb0 : ∃ x₀ : ZMod p, b x₀ = 0)
    (h : (m : ℂ) * ∑ x : ZMod p, (f x : ℂ) * ζ ^ x.val =
      ∑ x : ZMod p, (b x : ℂ) * ζ ^ x.val) :
    ∀ x : ZMod p, m ∣ b x := by
  let c : ZMod p → ℤ := fun x ↦ b x - m * f x
  have hc_sum : ∑ x : ZMod p, (c x : ℂ) * ζ ^ x.val = 0 := by
    have hrew : ∑ x : ZMod p, (c x : ℂ) * ζ ^ x.val =
        (∑ x : ZMod p, (b x : ℂ) * ζ ^ x.val) -
          (m : ℂ) * (∑ x : ZMod p, (f x : ℂ) * ζ ^ x.val) := by
      simp only [c, Int.cast_sub, Int.cast_mul, sub_mul,
        Finset.sum_sub_distrib, mul_assoc, Finset.mul_sum]
    rw [hrew, h, sub_self]
  have hc_const := (zmod_prime_sum_eq_zero_iff_const c ζ hζ).mp hc_sum
  obtain ⟨x₀, hx₀⟩ := hb0
  intro x
  have hmx : m ∣ c x := by rw [hc_const x x₀]; exact ⟨-f x₀, by simp [c, hx₀]⟩
  dsimp only [c] at hmx
  simpa using dvd_add hmx (dvd_mul_right m (f x))

/-- Coprime-multiplier divisibility criterion in `ℤ[ζ_p]`: if `m` is coprime to `k`,
`(m : ℂ) * ∑ x, f x * ζ ^ x.val = (k : ℂ) * ∑ x, b x * ζ ^ x.val`, and `∃ x₀, b x₀ = 0`, then
`∀ x, m ∣ b x`. -/
theorem zmod_prime_dvd_coeff_of_mul_sum_eq_of_isCoprime {p : ℕ} [Fact p.Prime]
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) {m k : ℤ} (hcop : IsCoprime m k)
    (f b : ZMod p → ℤ) (hb0 : ∃ x₀ : ZMod p, b x₀ = 0)
    (h : (m : ℂ) * ∑ x : ZMod p, (f x : ℂ) * ζ ^ x.val =
      (k : ℂ) * ∑ x : ZMod p, (b x : ℂ) * ζ ^ x.val) :
    ∀ x : ZMod p, m ∣ b x := by
  obtain ⟨x₀, hx₀⟩ := hb0
  have hdvd := zmod_prime_dvd_coeff_of_mul_sum_eq hζ m f (fun x ↦ k * b x)
    ⟨x₀, by simp [hx₀]⟩ (by
      simpa only [Int.cast_mul, mul_assoc, ← Finset.mul_sum] using h)
  exact fun x ↦ hcop.dvd_of_dvd_mul_left (hdvd x)

/-- General two-root exponent equality in `ℤ[ζ_p]`: if `p ≥ 3` is prime and `m` divides
`e₁ * ζ ^ j₁ + e₂ * ζ ^ j₂` in `ℤ[ζ_p]` with `¬ m ∣ e₁`, then `j₁ = j₂`. -/
theorem zmod_prime_two_roots_eq_of_dvd
    {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)
    (m : ℤ) (f : ZMod p → ℤ) {e₁ e₂ : ℤ} (hm : ¬ m ∣ e₁) {j₁ j₂ : ZMod p}
    (h : (m : ℂ) * ∑ x : ZMod p, (f x : ℂ) * ζ ^ x.val =
      (e₁ : ℂ) * ζ ^ j₁.val + (e₂ : ℂ) * ζ ^ j₂.val) :
    j₁ = j₂ := by
  let b : ZMod p → ℤ := fun x ↦ (if x = j₁ then e₁ else 0) + (if x = j₂ then e₂ else 0)
  have hb_sum : ∑ x : ZMod p, (b x : ℂ) * ζ ^ x.val =
      (e₁ : ℂ) * ζ ^ j₁.val + (e₂ : ℂ) * ζ ^ j₂.val := by
    simp only [b, Int.cast_add, add_mul, Finset.sum_add_distrib]; congr 1 <;> simp [apply_ite]
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({j₁, j₂} : Finset (ZMod p)).card < (Finset.univ : Finset (ZMod p)).card by
      rw [Finset.card_univ, ZMod.card]; exact lt_of_le_of_lt Finset.card_le_two (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx₀
  have hdvd_b := zmod_prime_dvd_coeff_of_mul_sum_eq hζ m f b
    ⟨x₀, by simp [b, hx₀.1, hx₀.2]⟩ (by simpa [hb_sum] using h) j₁
  by_contra hne
  rw [show b j₁ = e₁ by simp [b, hne]] at hdvd_b
  exact hm hdvd_b

/-- If `p ≥ 3` is prime and `2` divides `p * (e₁ * ζ ^ j₁ + e₂ * ζ ^ j₂)` in `ℤ[ζ_p]`
with `e₁ ∈ {1, -1}` and `e₂ : ℤ`, then `j₁ = j₂`. -/
theorem zmod_prime_two_signed_roots_dvd_two
    {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)
    (f : ZMod p → ℤ) {e₁ e₂ : ℤ} (he₁ : e₁ = 1 ∨ e₁ = -1)
    {j₁ j₂ : ZMod p}
    (h : 2 * ∑ x : ZMod p, (f x : ℂ) * ζ ^ x.val =
      (p : ℂ) * ((e₁ : ℂ) * ζ ^ j₁.val + (e₂ : ℂ) * ζ ^ j₂.val)) :
    j₁ = j₂ := by
  have hcop : IsCoprime (2 : ℤ) (p : ℤ) := Int.isCoprime_iff_nat_coprime.mpr
    (by simpa using Nat.coprime_two_left.mpr (hp.out.odd_of_ne_two (by omega)))
  have hndvd : ¬ (2 : ℤ) ∣ (p : ℤ) * e₁ := fun hdvd ↦ by
    have hd := hcop.dvd_of_dvd_mul_left hdvd
    rcases he₁ with rfl | rfl <;> omega
  exact zmod_prime_two_roots_eq_of_dvd hp3 hζ 2 f hndvd (e₁ := (p : ℤ) * e₁) (e₂ := (p : ℤ) * e₂)
    (by push_cast; linear_combination h)

/-- General divisibility rigidity for `k` signed `p`-th roots of unity: if `k < p` and
`m : ℤ` with `k ≤ m.natAbs` divides `∑ i : Fin k, e i * ζ ^ (j i).val` in `ℤ[ζ_p]` for signs
`e i ∈ {1, -1}`, then either the sum vanishes or all `k` terms coincide with a common sign and
exponent. -/
theorem zmod_prime_signed_roots_dvd
    {p k : ℕ} [Fact p.Prime] (hkp : k < p) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)
    (m : ℤ) (hm : k ≤ m.natAbs) (f : ZMod p → ℤ) (e : Fin k → ℤ)
    (he : ∀ i, e i = 1 ∨ e i = -1) (j : Fin k → ZMod p)
    (h : (m : ℂ) * ∑ x : ZMod p, (f x : ℂ) * ζ ^ x.val =
      ∑ i : Fin k, (e i : ℂ) * ζ ^ (j i).val) :
    (∑ i : Fin k, (e i : ℂ) * ζ ^ (j i).val = 0) ∨
      ∃ (ε : ℤ) (j₀ : ZMod p), (ε = 1 ∨ ε = -1) ∧ ∀ i : Fin k, e i = ε ∧ j i = j₀ := by
  let b : ZMod p → ℤ := fun x ↦ ∑ i : Fin k, if j i = x then e i else 0
  have hb_sum : ∑ x : ZMod p, (b x : ℂ) * ζ ^ x.val =
      ∑ i : Fin k, (e i : ℂ) * ζ ^ (j i).val := by
    simp only [b, Int.cast_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_eq_single (j i) (fun _ _ hx ↦ by simp [Ne.symm hx])
        (fun hi ↦ absurd (Finset.mem_univ _) hi)]; simp
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (Finset.univ.image j).card < (Finset.univ : Finset (ZMod p)).card by
      rw [Finset.card_univ, ZMod.card]
      exact lt_of_le_of_lt Finset.card_image_le (by simp [hkp]))
  have hbx₀ : b x₀ = 0 := Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun hi ↦
    False.elim (hx₀ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩))
  have hdvd_b := zmod_prime_dvd_coeff_of_mul_sum_eq hζ m f b ⟨x₀, hbx₀⟩
    (by simpa [hb_sum] using h)
  by_cases hall : ∀ x : ZMod p, b x = 0
  · exact Or.inl (hb_sum ▸ Finset.sum_eq_zero fun x _ ↦ by simp [hall x])
  · right; push Not at hall; obtain ⟨j₀, hj₀⟩ := hall
    have hge_k : k ≤ (b j₀).natAbs :=
      le_trans hm (Nat.le_of_dvd (Int.natAbs_pos.mpr hj₀) (Int.natAbs_dvd_natAbs.mpr (hdvd_b j₀)))
    have hle_cnt : (b j₀).natAbs ≤ ∑ i : Fin k, if j i = j₀ then (1 : ℕ) else 0 := by
      have htri : |b j₀| ≤ ∑ i : Fin k, if j i = j₀ then (1 : ℤ) else 0 :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
          split_ifs
          · rcases he i with h1 | h1 <;> simp [h1]
          · simp)
      exact_mod_cast (by simpa [Int.natCast_natAbs, apply_ite] using htri :
        ((b j₀).natAbs : ℤ) ≤ ((∑ i : Fin k, if j i = j₀ then (1 : ℕ) else 0 : ℕ) : ℤ))
    have hcnt_eq : (∑ i : Fin k, if j i = j₀ then (1 : ℕ) else 0) = k := by
      have hle_k : (∑ i : Fin k, if j i = j₀ then (1 : ℕ) else 0) ≤ k :=
        le_trans (Finset.sum_le_sum fun _ _ ↦ show (if _ then 1 else 0) ≤ 1 by
          split_ifs <;> omega) (by simp)
      omega
    have hj_all : ∀ i : Fin k, j i = j₀ := fun i ↦ by
      by_contra hne
      have hlt : (∑ l : Fin k, if j l = j₀ then (1 : ℕ) else 0) < ∑ _l : Fin k, (1 : ℕ) :=
        Finset.sum_lt_sum (fun _ _ ↦ by split_ifs <;> omega)
          ⟨i, Finset.mem_univ i, by simp [hne]⟩
      have hsum_k : ∑ _l : Fin k, (1 : ℕ) = k := by simp
      omega
    have hle_k_abs : (b j₀).natAbs ≤ k := by simpa [hcnt_eq] using hle_cnt
    have hsum_eq : ∑ i : Fin k, e i = (k : ℤ) ∨ ∑ i : Fin k, e i = -(k : ℤ) := by
      have hb_eq : b j₀ = ∑ i : Fin k, e i :=
        Finset.sum_congr rfl fun i _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hj_all i) h
      have habs_k : |∑ i : Fin k, e i| = (k : ℤ) := by
        rw [← hb_eq, ← Int.natCast_natAbs]; exact_mod_cast le_antisymm hle_k_abs hge_k
      exact eq_or_eq_neg_of_abs_eq habs_k
    rcases hsum_eq with hpos | hneg
    · refine ⟨1, j₀, Or.inl rfl, fun i ↦ ⟨?_, hj_all i⟩⟩
      by_contra hne
      have hlt : ∑ l : Fin k, e l < ∑ _l : Fin k, (1 : ℤ) :=
        Finset.sum_lt_sum (fun l _ ↦ by rcases he l with h1 | h1 <;> omega)
          ⟨i, Finset.mem_univ i, by rcases he i with h1 | h1 <;> [exact absurd h1 hne; omega]⟩
      have hsum1 : ∑ _l : Fin k, (1 : ℤ) = k := by simp
      omega
    · refine ⟨-1, j₀, Or.inr rfl, fun i ↦ ⟨?_, hj_all i⟩⟩
      by_contra hne
      have hlt : ∑ _l : Fin k, (-1 : ℤ) < ∑ l : Fin k, e l :=
        Finset.sum_lt_sum (fun l _ ↦ by rcases he l with h1 | h1 <;> omega)
          ⟨i, Finset.mem_univ i, by rcases he i with h1 | h1 <;> [omega; exact absurd h1 hne]⟩
      have hsum_neg1 : ∑ _l : Fin k, (-1 : ℤ) = -(k : ℤ) := by simp
      omega

/-- Coprime-multiplier divisibility rigidity for `k` signed `p`-th roots of unity. -/
theorem zmod_prime_signed_roots_dvd_of_isCoprime
    {p k : ℕ} [Fact p.Prime] (hkp : k < p) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)
    {m a : ℤ} (hcop : IsCoprime m a) (hm : k ≤ m.natAbs)
    (f : ZMod p → ℤ) (e : Fin k → ℤ) (he : ∀ i, e i = 1 ∨ e i = -1) (j : Fin k → ZMod p)
    (h : (m : ℂ) * ∑ x : ZMod p, (f x : ℂ) * ζ ^ x.val =
      (a : ℂ) * ∑ i : Fin k, (e i : ℂ) * ζ ^ (j i).val) :
    (∑ i : Fin k, (e i : ℂ) * ζ ^ (j i).val = 0) ∨
      ∃ (ε : ℤ) (j₀ : ZMod p), (ε = 1 ∨ ε = -1) ∧ ∀ i : Fin k, e i = ε ∧ j i = j₀ := by
  obtain ⟨u, v, huv⟩ := hcop
  let b : ZMod p → ℤ := fun x ↦ ∑ i : Fin k, if j i = x then e i else 0
  have hb_sum : ∑ x : ZMod p, (b x : ℂ) * ζ ^ x.val =
      ∑ i : Fin k, (e i : ℂ) * ζ ^ (j i).val := by
    simp only [b, Int.cast_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_eq_single (j i) (fun _ _ hx ↦ by simp [Ne.symm hx])
        (fun hi ↦ absurd (Finset.mem_univ _) hi)]; simp
  let g : ZMod p → ℤ := fun x ↦ u * b x + v * f x
  have hg : (m : ℂ) * ∑ x : ZMod p, (g x : ℂ) * ζ ^ x.val =
      ∑ i : Fin k, (e i : ℂ) * ζ ^ (j i).val := by
    have hsplit : ∑ x : ZMod p, (g x : ℂ) * ζ ^ x.val =
        (u : ℂ) * (∑ x : ZMod p, (b x : ℂ) * ζ ^ x.val) +
          (v : ℂ) * (∑ x : ZMod p, (f x : ℂ) * ζ ^ x.val) := by
      simp only [g, Int.cast_add, Int.cast_mul, add_mul, Finset.sum_add_distrib,
        mul_assoc, Finset.mul_sum]
    rw [hsplit, mul_add, show (m : ℂ) * ((v : ℂ) * ∑ x : ZMod p, (f x : ℂ) * ζ ^ x.val) =
        (v : ℂ) * ((m : ℂ) * ∑ x : ZMod p, (f x : ℂ) * ζ ^ x.val) by ring,
      h, hb_sum]
    have huvC : (u : ℂ) * (m : ℂ) + (v : ℂ) * (a : ℂ) = 1 := by exact_mod_cast huv
    linear_combination (∑ i : Fin k, (e i : ℂ) * ζ ^ (j i).val) * huvC
  exact zmod_prime_signed_roots_dvd hkp hζ m hm g e he j hg

/-- If `p ≥ 5` is prime and `4` divides `p * ∑ i : Fin 4, e i * ζ ^ (j i)` in `ℤ[ζ_p]`
for signs `e i ∈ {1, -1}`, then either the sum vanishes or all four terms coincide with a
common sign and exponent. -/
theorem zmod_prime_four_signed_roots_dvd_four
    {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)
    (f : ZMod p → ℤ) (e : Fin 4 → ℤ) (he : ∀ i, e i = 1 ∨ e i = -1) (j : Fin 4 → ZMod p)
    (h : 4 * ∑ x : ZMod p, (f x : ℂ) * ζ ^ x.val =
      (p : ℂ) * ∑ i : Fin 4, (e i : ℂ) * ζ ^ (j i).val) :
    (∑ i : Fin 4, (e i : ℂ) * ζ ^ (j i).val = 0) ∨
      ∃ (ε : ℤ) (j₀ : ZMod p), (ε = 1 ∨ ε = -1) ∧ ∀ i : Fin 4, e i = ε ∧ j i = j₀ := by
  have hcop : IsCoprime (4 : ℤ) (p : ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by
    simpa using (Nat.coprime_two_left.mpr (hp.out.odd_of_ne_two (by omega))).pow_left 2)
  exact zmod_prime_signed_roots_dvd_of_isCoprime (by omega) hζ hcop (by decide)
    f e he j (by simpa only [Int.cast_ofNat, Int.cast_natCast] using h)

/-! ### 6. Two-Dimensional Fourier Inversion on $(\mathbb{Z}/p\mathbb{Z})^2$ -/

/-- Projection of `v ∈ (ZMod p) × (ZMod p)` along one of the `p + 1` projective directions
`d : Option (ZMod p)`: `none` projects onto `v.1`, while `some m` projects onto `v.2 - m * v.1`. -/
@[expose] def projDir {p : ℕ} (d : Option (ZMod p)) (v : ZMod p × ZMod p) : ZMod p :=
  match d with | none => v.1 | some m => v.2 - m * v.1

/-- Definitional unfolding of `PaperLib.Cyclotomic.projDir`. -/
theorem projDir_def {p : ℕ} (d : Option (ZMod p)) (v : ZMod p × ZMod p) :
    projDir d v = match d with | none => v.1 | some m => v.2 - m * v.1 := rfl

/-- Projecting onto `none` extracts the first coordinate. -/
@[simp] theorem projDir_none {p : ℕ} (v : ZMod p × ZMod p) : projDir none v = v.1 := rfl

/-- Projecting onto `some m` computes `v.2 - m * v.1`. -/
@[simp] theorem projDir_some {p : ℕ} (m : ZMod p) (v : ZMod p × ZMod p) :
    projDir (some m) v = v.2 - m * v.1 := rfl

/-- Two-dimensional Fourier inversion on `ZMod p × ZMod p` via the `p + 1` projective directions
`projDir`. -/
theorem zmod_prime_prod_fourier_inversion
    {p : ℕ} [Fact p.Prime] (f : ZMod p × ZMod p → ℤ) (S : ℤ)
    (w : Option (ZMod p) → ℤ) (c : Option (ZMod p) → ZMod p)
    (hS : ∑ v : ZMod p × ZMod p, f v = S)
    (hf : ∀ (d : Option (ZMod p)) (ζ : ℂ), IsPrimitiveRoot ζ p →
      ∑ v : ZMod p × ZMod p, (f v : ℂ) * ζ ^ (projDir d v).val =
        (w d : ℂ) * ζ ^ (c d).val) :
    ∀ v : ZMod p × ZMod p,
      (p : ℤ) ^ 2 * f v = S + ∑ d : Option (ZMod p),
        w d * (if projDir d v = c d then (p : ℤ) - 1 else -1) := fun v ↦ by
  let g : Option (ZMod p) → ZMod p → ℤ :=
    fun d a ↦ ∑ u : ZMod p × ZMod p, if projDir d u = a then f u else 0
  have hg_sum : ∀ d, ∑ a : ZMod p, g d a = S := fun d ↦ by
    rw [← hS]; simp only [g]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
  have hg_char : ∀ (d : Option (ZMod p)) (ζ : ℂ), IsPrimitiveRoot ζ p →
      ∑ a : ZMod p, (g d a : ℂ) * ζ ^ a.val = (w d : ℂ) * ζ ^ (c d).val := fun d ζ hζ ↦ by
    rw [← hf d ζ hζ]; simp only [g, Int.cast_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ ↦ by
      rw [Finset.sum_eq_single (projDir d u) (fun _ _ ha ↦ by simp [Ne.symm ha])
        (fun hu ↦ absurd (Finset.mem_univ _) hu)]; simp
  have hg_eval := fun d ↦
    zmod_prime_eval_of_charSum_eq (g d) S (w d) (c d) (hg_sum d) (hg_char d) (projDir d v)
  have hcount : ∀ u : ZMod p × ZMod p,
      (∑ d : Option (ZMod p), if projDir d u = projDir d v then (1 : ℤ) else 0) =
        if u = v then (p : ℤ) + 1 else 1 := fun u ↦ by
    rw [Fintype.sum_option]; dsimp only [projDir]
    by_cases h1 : u.1 = v.1
    · by_cases h2 : u.2 = v.2
      · simp [Prod.ext h1 h2, ZMod.card, add_comm]
      · simp [show u ≠ v from fun h ↦ h2 (congrArg Prod.snd h), h1, h2]
    · have huv : u ≠ v := fun h ↦ h1 (congrArg Prod.fst h)
      have hne_sub : u.1 - v.1 ≠ 0 := sub_ne_zero.mpr h1
      let m₀ : ZMod p := (u.2 - v.2) * (u.1 - v.1)⁻¹
      have huniq_m : ∀ m : ZMod p, (u.2 - m * u.1 = v.2 - m * v.1) ↔ m = m₀ := fun m ↦
        ⟨fun hm ↦ by
          have hmul : m * (u.1 - v.1) = u.2 - v.2 := by linear_combination -hm
          dsimp only [m₀]; rw [← hmul, mul_assoc, mul_inv_cancel₀ hne_sub, mul_one],
        fun hm ↦ by
          subst hm
          have hmul : m₀ * (u.1 - v.1) = u.2 - v.2 := by
            simp only [m₀, mul_assoc, inv_mul_cancel₀ hne_sub, mul_one]
          linear_combination -hmul⟩
      simp [h1, huv, huniq_m]
  have hsum_g : ∑ d : Option (ZMod p), g d (projDir d v) = (p : ℤ) * f v + S := by
    calc _ = ∑ u : ZMod p × ZMod p,
            (∑ d : Option (ZMod p), if projDir d u = projDir d v then (1 : ℤ) else 0) * f u := by
          simp only [g]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun u _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun d _ ↦ by split_ifs <;> simp
      _ = ∑ u : ZMod p × ZMod p, ((if u = v then (p : ℤ) * f u else 0) + f u) :=
          Finset.sum_congr rfl fun u _ ↦ by rw [hcount u]; split_ifs <;> ring
      _ = (p : ℤ) * f v + S := by rw [Finset.sum_add_distrib, hS]; simp
  have hmul_sum : (p : ℤ) * ((p : ℤ) * f v + S) = ((p : ℤ) + 1) * S +
      ∑ d : Option (ZMod p), w d * (if projDir d v = c d then (p : ℤ) - 1 else -1) := by
    rw [← hsum_g, Finset.mul_sum, Finset.sum_congr rfl (fun d _ ↦ hg_eval d),
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      show (Fintype.card (Option (ZMod p)) : ℤ) = (p : ℤ) + 1 by simp [ZMod.card]]
  linear_combination hmul_sum

end PaperLib.Cyclotomic

end

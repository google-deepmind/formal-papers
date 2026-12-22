module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.RingTheory.RamificationInertia.Basic
public import TauCeti.LinearAlgebra.Charpoly.Projective
public import TauCeti.RingTheory.Norm.Projective

import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import TauCeti.LinearAlgebra.Pi

/-!
# Norm-Valuation Decomposition and Block Reverse Characteristic Polynomials

This module develops two reusable pillars of algebraic number theory and linear algebra:

1. **Primes over a rational prime and norm-valuation factorization** (`namespace NumberField`):
   For a number field $F$ and a rational prime $\ell$, we define the finite fiber
   `NumberField.primesOverNat F ℓ` of height-one prime ideals of $\mathcal{O}_F$ lying over
   $(\ell) \subset \mathbb{Z}$, their ramification indices `NumberField.ramificationIdxNat`,
   inertia degrees `NumberField.inertiaDegNat`, and ideal valuations `NumberField.idealVal v x`.
   We prove the fundamental identity $\sum_{v \mid \ell} e_v f_v = [F : \mathbb{Q}]$, residue-power
   quotient cardinality $|\mathcal{O}_F / \mathfrak{p}_v^k| = (\ell^{f_v})^k$, the exact
   norm-valuation factorization
   \[
     v_\ell\bigl(|\mathrm{N}_{\mathcal{O}_F/\mathbb{Z}}(x)|\bigr)
       = \sum_{v \mid \ell} v(x) \cdot f_v
   \]
   for nonzero $x \in \mathcal{O}_F$, divisibility corollaries, unique-prime and totally-split
   specializations, and explicit `[Nontrivial]` witnesses on $\mathbb{Q}$ and on the ramified
   prime $2$ in $\mathbb{Q}(\zeta_4)$ confirming that $e_v$ does not enter the norm valuation.
2. **Block-diagonal and restriction-of-scalars reverse characteristic polynomials**
   (`namespace Matrix`, `namespace LinearMap`):
   Extending `TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse` and
   `TauCeti.LinearAlgebra.Charpoly.Projective`, we prove multiplicativity of `Matrix.charpolyRev`
   on `Matrix.blockDiagonal`, multiplicativity of `LinearMap.projectiveCharpolyRev` on finite
   products of finite projective modules, and norm-compatibility of `LinearMap.projectiveDet` and
   `(projectiveCharpolyRev ·).eval 1` under restriction of scalars along finite free extensions.

## Main declarations

- `NumberField.primesOverNat`, `NumberField.mem_primesOverNat_iff`,
  `NumberField.ramificationIdxNat`, `NumberField.inertiaDegNat`, `NumberField.idealVal`,
  `NumberField.idealVal_mul`, `NumberField.idealVal_pow`,
  `NumberField.span_le_pow_iff_le_idealVal`, `NumberField.mem_pow_iff_le_idealVal`,
  `NumberField.pow_dvd_span_iff_le_idealVal`, `NumberField.idealVal_natCast_eq_ramificationIdxNat`
- `NumberField.sum_ramificationIdxNat_mul_inertiaDegNat`, `NumberField.ramificationIdxNat_pos`,
  `NumberField.inertiaDegNat_pos`, `NumberField.nonempty_primesOverNat`,
  `NumberField.natCard_quotient_pow_eq_pow_inertiaDegNat`
- `NumberField.padicValNat_absNorm_eq_sum_inertiaDegNat`,
  `NumberField.padicValNat_natAbs_norm_eq_sum_inertiaDegNat`,
  `NumberField.mul_inertiaDegNat_le_padicValNat_natAbs_norm`,
  `NumberField.pow_mul_inertiaDegNat_dvd_natAbs_norm`,
  `NumberField.pow_mul_inertiaDegNat_dvd_natAbs_norm_of_le_idealVal`,
  `NumberField.pow_dvd_natAbs_norm_of_le_idealVal`,
  `NumberField.padicValNat_natAbs_norm_eq_of_unique_prime`,
  `NumberField.padicValNat_natAbs_norm_eq_sum_of_totally_split`
- `Matrix.charpolyRev_blockDiagonal`, `Matrix.det_one_sub_blockDiagonal`,
  `LinearMap.projectiveCharpolyRev_pi`, `LinearMap.projectiveDet_restrictScalars`,
  `LinearMap.eval_one_projectiveCharpolyRev_restrictScalars`
- `NumberField.exists_primesOverNat_rat_witness`,
  `NumberField.exists_ramified_sharpness_cyclotomicField_four`

## References

* Jessica Alessandrì, Nirvana Coppola, *Torsion points on $\rm{GL}_2$-type abelian varieties*,
  arXiv:2602.21047 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped NumberField

namespace NumberField

section PrimesOverNat

variable (F : Type*) [Field F] [NumberField F]

private lemma span_natCast_int_ne_bot {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    (Ideal.span ({(ℓ : ℤ)} : Set ℤ)) ≠ ⊥ := by
  simpa [Ideal.span_singleton_eq_bot] using hℓ

private lemma span_natCast_int_isPrime {ℓ : ℕ} [hℓ : Fact ℓ.Prime] :
    (Ideal.span ({(ℓ : ℤ)} : Set ℤ)).IsPrime := by
  rw [Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hℓ.out.ne_zero)]
  exact Nat.prime_iff_prime_int.mp hℓ.out

private lemma span_natCast_int_isMaximal {ℓ : ℕ} [hℓ : Fact ℓ.Prime] :
    (Ideal.span ({(ℓ : ℤ)} : Set ℤ)).IsMaximal :=
  (span_natCast_int_isPrime (ℓ := ℓ)).isMaximal (span_natCast_int_ne_bot hℓ.out.ne_zero)

omit [NumberField F] in
private lemma under_int_ne_bot (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    v.asIdeal.under ℤ ≠ ⊥ := by
  obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  exact Ideal.under_ne_bot_of_algebraic_mem ha_ne ha_mem
    (Algebra.IsIntegral.isIntegral a).isAlgebraic

omit [NumberField F] in
private lemma prime_of_liesOver_span_nat {ℓ : ℕ} {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
    (hv : v.asIdeal.LiesOver (Ideal.span ({(ℓ : ℤ)} : Set ℤ))) : ℓ.Prime := by
  have hcomap : Ideal.span ({(ℓ : ℤ)} : Set ℤ) = v.asIdeal.under ℤ := hv.over
  have hne : Ideal.span ({(ℓ : ℤ)} : Set ℤ) ≠ ⊥ := hcomap ▸ under_int_ne_bot F v
  have hℓ0 : (ℓ : ℤ) ≠ 0 := by simpa [Ideal.span_singleton_eq_bot] using hne
  exact Nat.prime_iff_prime_int.mpr
    ((Ideal.span_singleton_prime hℓ0).mp (hcomap ▸ v.isPrime.comap _))

/-- The set of height-one prime ideals of `𝓞 F` lying over `(ℓ) ⊂ ℤ` is finite for every
`ℓ : ℕ`. -/
theorem finite_setOf_liesOver_nat (ℓ : ℕ) :
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) |
      v.asIdeal.LiesOver (Ideal.span ({(ℓ : ℤ)} : Set ℤ))}.Finite := by
  by_cases hℓ : ℓ.Prime
  · have : Fact ℓ.Prime := ⟨hℓ⟩
    have : (Ideal.span ({(ℓ : ℤ)} : Set ℤ)).IsMaximal := span_natCast_int_isMaximal
    have hne : (Ideal.span ({(ℓ : ℤ)} : Set ℤ)) ≠ ⊥ := span_natCast_int_ne_bot hℓ.ne_zero
    have hfin : ((Ideal.span ({(ℓ : ℤ)} : Set ℤ)).primesOver (𝓞 F)).Finite := by
      rw [← IsDedekindDomain.coe_primesOverFinset hne]
      exact (IsDedekindDomain.primesOverFinset (Ideal.span ({(ℓ : ℤ)} : Set ℤ)) (𝓞 F)).finite_toSet
    exact (hfin.preimage IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.injOn).subset
      fun v hv ↦ ⟨v.isPrime, hv⟩
  · have hempty : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) |
        v.asIdeal.LiesOver (Ideal.span ({(ℓ : ℤ)} : Set ℤ))} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hv ↦ hℓ (prime_of_liesOver_span_nat F hv)
    exact hempty ▸ Set.finite_empty

/-- The finite set of height-one prime ideals of `𝓞 F` lying over `(ℓ) ⊂ ℤ`.
When `ℓ` is not prime, this set is empty. -/
noncomputable def primesOverNat (ℓ : ℕ) : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :=
  (finite_setOf_liesOver_nat F ℓ).toFinset

/-- Unfolding lemma for `NumberField.primesOverNat`. -/
theorem primesOverNat_def (ℓ : ℕ) :
    primesOverNat F ℓ = (finite_setOf_liesOver_nat F ℓ).toFinset := by rfl

/-- The ramification index $e(\mathfrak{p}_v \mid \ell)$ of a height-one prime `v` of `𝓞 F` over
`(ℓ) ⊂ ℤ`, equal to `Ideal.ramificationIdx v.asIdeal ℤ` when `v ∈ primesOverNat F ℓ` and `0`
otherwise. -/
noncomputable def ramificationIdxNat (ℓ : ℕ)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) : ℕ := by
  classical
  exact if v ∈ primesOverNat F ℓ then Ideal.ramificationIdx v.asIdeal ℤ else 0

/-- Unfolding lemma for `NumberField.ramificationIdxNat`. -/
theorem ramificationIdxNat_def (ℓ : ℕ) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    [Decidable (v ∈ primesOverNat F ℓ)] :
    ramificationIdxNat F ℓ v =
      if v ∈ primesOverNat F ℓ then Ideal.ramificationIdx v.asIdeal ℤ else 0 := by
  classical
  unfold ramificationIdxNat
  split_ifs <;> rfl

/-- The inertia degree $f(\mathfrak{p}_v \mid \ell)$ of a height-one prime `v` of `𝓞 F` over
`(ℓ) ⊂ ℤ`, equal to `Ideal.inertiaDeg v.asIdeal ℤ` when `v ∈ primesOverNat F ℓ` and `0`
otherwise. -/
noncomputable def inertiaDegNat (ℓ : ℕ)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) : ℕ := by
  classical
  exact if v ∈ primesOverNat F ℓ then Ideal.inertiaDeg v.asIdeal ℤ else 0

/-- Unfolding lemma for `NumberField.inertiaDegNat`. -/
theorem inertiaDegNat_def (ℓ : ℕ) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    [Decidable (v ∈ primesOverNat F ℓ)] :
    inertiaDegNat F ℓ v =
      if v ∈ primesOverNat F ℓ then Ideal.inertiaDeg v.asIdeal ℤ else 0 := by
  classical
  unfold inertiaDegNat
  split_ifs <;> rfl

variable {F}

@[simp, grind =]
theorem mem_primesOverNat_iff {ℓ : ℕ} {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)} :
    v ∈ primesOverNat F ℓ ↔ v.asIdeal.LiesOver (Ideal.span ({(ℓ : ℤ)} : Set ℤ)) :=
  Set.Finite.mem_toFinset _

/-- When `ℓ` is not prime, no height-one prime of `𝓞 F` lies over `(ℓ)`. -/
theorem primesOverNat_eq_empty_of_not_prime {ℓ : ℕ} (hℓ : ¬ ℓ.Prime) :
    primesOverNat F ℓ = ∅ := by
  ext v
  simp only [mem_primesOverNat_iff, Finset.notMem_empty, iff_false]
  exact fun hv ↦ hℓ (prime_of_liesOver_span_nat F hv)

/-- For `v ∈ primesOverNat F ℓ`, `ramificationIdxNat F ℓ v` equals
`Ideal.ramificationIdx v.asIdeal ℤ`. -/
theorem ramificationIdxNat_of_mem {ℓ : ℕ} {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
    (hv : v ∈ primesOverNat F ℓ) :
    ramificationIdxNat F ℓ v = Ideal.ramificationIdx v.asIdeal ℤ := by
  classical simp [ramificationIdxNat_def, hv]

/-- For `v ∉ primesOverNat F ℓ`, `ramificationIdxNat F ℓ v = 0`. -/
theorem ramificationIdxNat_of_notMem {ℓ : ℕ} {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
    (hv : v ∉ primesOverNat F ℓ) : ramificationIdxNat F ℓ v = 0 := by
  classical simp [ramificationIdxNat_def, hv]

/-- For `v ∈ primesOverNat F ℓ`, `inertiaDegNat F ℓ v` equals `Ideal.inertiaDeg v.asIdeal ℤ`. -/
theorem inertiaDegNat_of_mem {ℓ : ℕ} {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
    (hv : v ∈ primesOverNat F ℓ) :
    inertiaDegNat F ℓ v = Ideal.inertiaDeg v.asIdeal ℤ := by
  classical simp [inertiaDegNat_def, hv]

/-- For `v ∉ primesOverNat F ℓ`, `inertiaDegNat F ℓ v = 0`. -/
theorem inertiaDegNat_of_notMem {ℓ : ℕ} {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
    (hv : v ∉ primesOverNat F ℓ) : inertiaDegNat F ℓ v = 0 := by
  classical simp [inertiaDegNat_def, hv]

/-- The additive valuation `v(x)` of an algebraic integer `x : 𝓞 F` at a height-one prime `v`,
defined as the multiplicity of `v.asIdeal` in the prime factorization of `(x)`. Defaults to `0` at
`x = 0`. -/
noncomputable def idealVal (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) : ℕ :=
  (UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({x} : Set (𝓞 F)))).count v.asIdeal

/-- Unfolding lemma for `NumberField.idealVal`. -/
theorem idealVal_def (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) :
    idealVal v x =
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({x} : Set (𝓞 F)))).count
        v.asIdeal := by rfl

@[simp]
theorem idealVal_zero (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) : idealVal v 0 = 0 := by
  rw [idealVal_def, Ideal.span_singleton_zero, ← Ideal.zero_eq_bot,
    UniqueFactorizationMonoid.normalizedFactors_zero, Multiset.count_zero]

@[simp]
theorem idealVal_one (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) : idealVal v 1 = 0 := by
  simp [idealVal_def, Ideal.span_singleton_one]

/-- `idealVal` is additive on nonzero products in `𝓞 F`. -/
theorem idealVal_mul (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) {x y : 𝓞 F}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    idealVal v (x * y) = idealVal v x + idealVal v y := by
  have hxI : Ideal.span ({x} : Set (𝓞 F)) ≠ 0 := by
    simpa [Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using hx
  have hyI : Ideal.span ({y} : Set (𝓞 F)) ≠ 0 := by
    simpa [Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using hy
  rw [idealVal_def, ← Ideal.span_singleton_mul_span_singleton,
    UniqueFactorizationMonoid.normalizedFactors_mul hxI hyI, Multiset.count_add,
    idealVal_def, idealVal_def]

/-- `idealVal` scales linearly under natural-number powers in `𝓞 F`. -/
theorem idealVal_pow (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) (n : ℕ) :
    idealVal v (x ^ n) = n * idealVal v x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [zero_pow hn]
  · induction n with
    | zero => simp
    | succ k ih => rw [pow_succ, idealVal_mul v (pow_ne_zero k hx) hx, ih, Nat.succ_mul]

/-- Divisibility of a nonzero principal ideal `(x)` by `v.asIdeal ^ k` is equivalent to
`k ≤ idealVal v x`. -/
theorem pow_dvd_span_iff_le_idealVal (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    {x : 𝓞 F} (hx : x ≠ 0) (k : ℕ) :
    v.asIdeal ^ k ∣ Ideal.span ({x} : Set (𝓞 F)) ↔ k ≤ idealVal v x := by
  have hxI : Ideal.span ({x} : Set (𝓞 F)) ≠ 0 := by
    simpa [Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using hx
  have hvirr : Irreducible v.asIdeal := (Ideal.prime_of_isPrime v.ne_bot v.isPrime).irreducible
  rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      (pow_ne_zero k v.ne_bot) hxI,
    UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hvirr, normalize_eq,
    Multiset.nsmul_singleton, ← Multiset.le_count_iff_replicate_le, idealVal_def]

/-- Containment of a nonzero principal ideal `(x)` in `v.asIdeal ^ k` is equivalent to
`k ≤ idealVal v x`. -/
theorem span_le_pow_iff_le_idealVal (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    {x : 𝓞 F} (hx : x ≠ 0) (k : ℕ) :
    Ideal.span ({x} : Set (𝓞 F)) ≤ v.asIdeal ^ k ↔ k ≤ idealVal v x := by
  rw [← Ideal.dvd_iff_le, pow_dvd_span_iff_le_idealVal v hx k]

/-- Membership of a nonzero algebraic integer `x` in `v.asIdeal ^ k` is equivalent to
`k ≤ idealVal v x`. -/
theorem mem_pow_iff_le_idealVal (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    {x : 𝓞 F} (hx : x ≠ 0) (k : ℕ) :
    x ∈ v.asIdeal ^ k ↔ k ≤ idealVal v x := by
  rw [← Ideal.span_singleton_le_iff_mem, span_le_pow_iff_le_idealVal v hx k]

/-- The valuation of a rational prime `ℓ` at a height-one prime `v` equals its ramification index
`ramificationIdxNat F ℓ v`. -/
theorem idealVal_natCast_eq_ramificationIdxNat (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime] :
    idealVal v (ℓ : 𝓞 F) = ramificationIdxNat F ℓ v := by
  have hmap : (Ideal.span ({(ℓ : ℤ)} : Set ℤ)).map (algebraMap ℤ (𝓞 F)) =
      Ideal.span ({(ℓ : 𝓞 F)} : Set (𝓞 F)) := by simp [Ideal.map_span]
  have hmap_ne : (Ideal.span ({(ℓ : ℤ)} : Set ℤ)).map (algebraMap ℤ (𝓞 F)) ≠ ⊥ := by
    rw [hmap, Ne, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hℓ.out.ne_zero
  by_cases hv : v ∈ primesOverNat F ℓ
  · have : v.asIdeal.LiesOver (Ideal.span ({(ℓ : ℤ)} : Set ℤ)) := mem_primesOverNat_iff.mp hv
    rw [ramificationIdxNat_of_mem hv,
      Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count
        (Ideal.span ({(ℓ : ℤ)} : Set ℤ)) v.asIdeal hmap_ne,
      hmap, idealVal_def]
  · rw [ramificationIdxNat_of_notMem hv, idealVal_def, Multiset.count_eq_zero]
    intro hmem
    have : (Ideal.span ({(ℓ : ℤ)} : Set ℤ)).IsMaximal := span_natCast_int_isMaximal
    exact hv (mem_primesOverNat_iff.mpr ((Ideal.liesOver_iff_dvd_map v.isPrime.ne_top).mpr
      (hmap ▸ UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem)))

/-- Positivity of the ramification index at every height-one prime lying over `(ℓ)`. -/
theorem ramificationIdxNat_pos {ℓ : ℕ} {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
    (hv : v ∈ primesOverNat F ℓ) : 0 < ramificationIdxNat F ℓ v := by
  rw [ramificationIdxNat_of_mem hv]
  exact Ideal.ramificationIdx_pos ℤ v.asIdeal

/-- Positivity of the inertia degree at every height-one prime lying over `(ℓ)`. -/
theorem inertiaDegNat_pos {ℓ : ℕ} {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
    (hv : v ∈ primesOverNat F ℓ) : 0 < inertiaDegNat F ℓ v := by
  rw [inertiaDegNat_of_mem hv]
  exact Ideal.inertiaDeg_pos v.asIdeal ℤ

variable (F) in
/-- **Fundamental identity over a rational prime**: for any number field `F` and rational prime
`ℓ`, $\sum_{v \mid \ell} e_v f_v = [F : \mathbb{Q}]$. -/
theorem sum_ramificationIdxNat_mul_inertiaDegNat (ℓ : ℕ) [hℓ : Fact ℓ.Prime] :
    ∑ v ∈ primesOverNat F ℓ, ramificationIdxNat F ℓ v * inertiaDegNat F ℓ v =
      Module.finrank ℚ F := by
  classical
  have : (Ideal.span ({(ℓ : ℤ)} : Set ℤ)).IsPrime := span_natCast_int_isPrime
  have : (Ideal.span ({(ℓ : ℤ)} : Set ℤ)).IsMaximal := span_natCast_int_isMaximal
  have hne : (Ideal.span ({(ℓ : ℤ)} : Set ℤ)) ≠ ⊥ := span_natCast_int_ne_bot hℓ.out.ne_zero
  have hfin : ((Ideal.span ({(ℓ : ℤ)} : Set ℤ)).primesOver (𝓞 F)).Finite := by
    rw [← IsDedekindDomain.coe_primesOverFinset hne]
    exact (IsDedekindDomain.primesOverFinset (Ideal.span ({(ℓ : ℤ)} : Set ℤ)) (𝓞 F)).finite_toSet
  let : Fintype ((Ideal.span ({(ℓ : ℤ)} : Set ℤ)).primesOver (𝓞 F)) := hfin.fintype
  have hsum := Ideal.sum_ramification_inertia_eq_finrank (Ideal.span ({(ℓ : ℤ)} : Set ℤ)) (𝓞 F)
  rw [NumberField.RingOfIntegers.rank F] at hsum
  rw [← hsum]
  refine Finset.sum_bij (fun v hv ↦ ⟨v.asIdeal, v.isPrime, mem_primesOverNat_iff.mp hv⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ IsDedekindDomain.HeightOneSpectrum.ext (congrArg Subtype.val h))
    (fun q _ ↦ ⟨⟨q.val, q.property.1, Ideal.ne_bot_of_mem_primesOver hne q.property⟩,
      mem_primesOverNat_iff.mpr q.property.2, rfl⟩)
    (fun v hv ↦ by rw [ramificationIdxNat_of_mem hv, inertiaDegNat_of_mem hv])

variable (F) in
/-- Every rational prime `ℓ` has at least one height-one prime ideal of `𝓞 F` lying over it. -/
theorem nonempty_primesOverNat (ℓ : ℕ) [Fact ℓ.Prime] : (primesOverNat F ℓ).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hsum := sum_ramificationIdxNat_mul_inertiaDegNat F ℓ
  rw [h, Finset.sum_empty] at hsum
  exact (Module.finrank_pos (R := ℚ) (M := F)).ne hsum

/-- The absolute ideal norm of a height-one prime `v ∈ primesOverNat F ℓ` is `ℓ ^ f_v`. -/
theorem absNorm_eq_pow_inertiaDegNat {ℓ : ℕ}
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)} (hv : v ∈ primesOverNat F ℓ) :
    Ideal.absNorm v.asIdeal = ℓ ^ inertiaDegNat F ℓ v := by
  have : v.asIdeal.LiesOver (Ideal.span ({(ℓ : ℤ)} : Set ℤ)) := mem_primesOverNat_iff.mp hv
  rw [inertiaDegNat_of_mem hv, Ideal.pow_inertiaDeg]

/-- **Residue-power quotient cardinality**: for `v ∈ primesOverNat F ℓ` and any `k : ℕ`,
`Nat.card (𝓞 F ⧸ v.asIdeal ^ k) = (ℓ ^ inertiaDegNat F ℓ v) ^ k`. -/
theorem natCard_quotient_pow_eq_pow_inertiaDegNat {ℓ : ℕ}
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)} (hv : v ∈ primesOverNat F ℓ) (k : ℕ) :
    Nat.card (𝓞 F ⧸ v.asIdeal ^ k) = (ℓ ^ inertiaDegNat F ℓ v) ^ k := by
  rw [← Ideal.absNorm_eq_natCard, map_pow, absNorm_eq_pow_inertiaDegNat hv]

omit [NumberField F] in
private lemma exists_prime_liesOver_of_heightOne (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    ∃ q : ℕ, q.Prime ∧ v.asIdeal.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) := by
  let p : Ideal ℤ := v.asIdeal.under ℤ
  obtain ⟨z, hz⟩ := IsPrincipalIdealRing.principal p
  change p = Ideal.span ({z} : Set ℤ) at hz
  have hz_ne : z ≠ 0 := fun h0 ↦ (show p ≠ ⊥ from under_int_ne_bot F v)
    (by rw [hz, h0, Ideal.span_singleton_zero])
  have hz_prime : Prime z :=
    (Ideal.span_singleton_prime hz_ne).mp (hz ▸ v.isPrime.comap (algebraMap ℤ (𝓞 F)))
  refine ⟨z.natAbs, Int.prime_iff_natAbs_prime.mp hz_prime, ⟨?_⟩⟩
  change Ideal.span ({(z.natAbs : ℤ)} : Set ℤ) = p
  rw [hz, Ideal.span_singleton_eq_span_singleton]
  exact (Int.associated_natAbs z).symm

private lemma multiplicity_absNorm_heightOne (ℓ : ℕ) [Fact ℓ.Prime]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    multiplicity ℓ (Ideal.absNorm v.asIdeal) = inertiaDegNat F ℓ v := by
  by_cases hv : v ∈ primesOverNat F ℓ
  · rw [absNorm_eq_pow_inertiaDegNat hv, Nat.multiplicity_prime_pow]
  · obtain ⟨q, hq, hqlies⟩ := exists_prime_liesOver_of_heightOne v
    have : Fact q.Prime := ⟨hq⟩
    have hvq : v ∈ primesOverNat F q := mem_primesOverNat_iff.mpr hqlies
    have hne : ℓ ≠ q := fun h ↦ hv (h ▸ hvq)
    rw [absNorm_eq_pow_inertiaDegNat hvq, multiplicity_prime_prime_pow _ hne,
      inertiaDegNat_of_notMem hv]

private lemma multiplicity_multiset_prod {ℓ : ℕ} [Fact ℓ.Prime] (s : Multiset ℕ)
    (hs : ∀ a ∈ s, a ≠ 0) :
    multiplicity ℓ s.prod = (s.map (multiplicity ℓ)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ht : ∀ b ∈ t, b ≠ 0 := fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      Nat.multiplicity_mul (hs a (Multiset.mem_cons_self a t))
        (Multiset.prod_ne_zero fun h0 ↦ ht 0 h0 rfl), ih ht]

private lemma multiset_map_sum_eq_sum_toFinset {α : Type*} [DecidableEq α]
    (s : Multiset α) (g : α → ℕ) :
    (s.map g).sum = ∑ a ∈ s.toFinset, s.count a * g a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.toFinset_cons]
    by_cases ha : a ∈ t.toFinset
    · rw [Finset.insert_eq_of_mem ha, ← Finset.add_sum_erase _ _ ha,
        ← Finset.add_sum_erase _ _ ha]
      have hrest : ∑ x ∈ t.toFinset.erase a, Multiset.count x (a ::ₘ t) * g x =
          ∑ x ∈ t.toFinset.erase a, Multiset.count x t * g x :=
        Finset.sum_congr rfl fun x hx ↦ by
          rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx)]
      rw [hrest, Multiset.count_cons_self, Nat.succ_mul]
      omega
    · rw [Finset.sum_insert ha, Multiset.count_cons_self,
        Multiset.count_eq_zero.mpr (by simpa using ha), zero_add, one_mul]
      exact congrArg (g a + ·) (Finset.sum_congr rfl fun x hx ↦ by
        have hne : x ≠ a := fun h ↦ ha (h ▸ hx)
        rw [Multiset.count_cons_of_ne hne])

/-- **Ideal norm-valuation factorization**: for any nonzero integral ideal `I` of `𝓞 F` and
rational prime `ℓ`, the `ℓ`-adic valuation of `Ideal.absNorm I` equals the inertia-weighted sum of
multiplicities of `v.asIdeal` in `I` over all `v ∈ primesOverNat F ℓ`. -/
theorem padicValNat_absNorm_eq_sum_inertiaDegNat (ℓ : ℕ) [Fact ℓ.Prime]
    {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    padicValNat ℓ (Ideal.absNorm I) =
      ∑ v ∈ primesOverNat F ℓ,
        (UniqueFactorizationMonoid.normalizedFactors I).count v.asIdeal * inertiaDegNat F ℓ v := by
  classical
  let s := UniqueFactorizationMonoid.normalizedFactors I
  have hs_ne : ∀ a ∈ s.map Ideal.absNorm, a ≠ 0 := by
    intro a ha
    obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp ha
    exact Ideal.absNorm_eq_zero_iff.not.mpr (by
      simpa [Ideal.zero_eq_bot] using
        (UniqueFactorizationMonoid.prime_of_normalized_factor P hP).ne_zero)
  rw [Nat.padicValNat_def,
    show Ideal.absNorm I = (s.map Ideal.absNorm).prod by
      rw [← Ideal.prod_normalizedFactors_eq_self hI, map_multiset_prod],
    multiplicity_multiset_prod _ hs_ne, Multiset.map_map, multiset_map_sum_eq_sum_toFinset]
  let f : Ideal (𝓞 F) → ℕ := fun P ↦ s.count P * multiplicity ℓ (Ideal.absNorm P)
  let T : Finset (Ideal (𝓞 F)) :=
    (primesOverNat F ℓ).image IsDedekindDomain.HeightOneSpectrum.asIdeal
  have hsub : ∑ P ∈ s.toFinset, f P = ∑ P ∈ s.toFinset ∪ T, f P :=
    Finset.sum_subset Finset.subset_union_left fun P _ hPn ↦ by
      simp [f, Multiset.count_eq_zero.mpr (by simpa using hPn)]
  have hsup : ∑ P ∈ T, f P = ∑ P ∈ s.toFinset ∪ T, f P := by
    refine Finset.sum_subset Finset.subset_union_right fun P hPu hPn ↦ ?_
    have hPs : P ∈ s :=
      (Finset.mem_union.mp hPu).elim Multiset.mem_toFinset.mp (fun h ↦ absurd h hPn)
    have hp := UniqueFactorizationMonoid.prime_of_normalized_factor P hPs
    let v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) :=
      ⟨P, Ideal.isPrime_of_prime hp, by simpa [Ideal.zero_eq_bot] using hp.ne_zero⟩
    have hvnot : v ∉ primesOverNat F ℓ := fun hv ↦ hPn (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
    simp [f, show multiplicity ℓ (Ideal.absNorm P) = 0 from by
      change multiplicity ℓ (Ideal.absNorm v.asIdeal) = 0
      rw [multiplicity_absNorm_heightOne ℓ v, inertiaDegNat_of_notMem hvnot]]
  change ∑ P ∈ s.toFinset, f P = _
  rw [hsub, ← hsup, Finset.sum_image (fun _ _ _ _ h ↦ IsDedekindDomain.HeightOneSpectrum.ext h)]
  exact Finset.sum_congr rfl fun v _ ↦ by
    rw [show f v.asIdeal = s.count v.asIdeal * multiplicity ℓ (Ideal.absNorm v.asIdeal) from rfl,
      multiplicity_absNorm_heightOne ℓ v]

/-- **Main Norm-Valuation Factorization Theorem**: for any nonzero algebraic integer `x : 𝓞 F` and
rational prime `ℓ`,
$$v_\ell\bigl(|\mathrm{N}_{\mathcal{O}_F/\mathbb{Z}}(x)|\bigr)
  = \sum_{v \mid \ell} v(x) \cdot f_v.$$ -/
theorem padicValNat_natAbs_norm_eq_sum_inertiaDegNat (ℓ : ℕ) [Fact ℓ.Prime]
    {x : 𝓞 F} (hx : x ≠ 0) :
    padicValNat ℓ (Algebra.norm ℤ x).natAbs =
      ∑ v ∈ primesOverNat F ℓ, idealVal v x * inertiaDegNat F ℓ v := by
  have hxI : Ideal.span ({x} : Set (𝓞 F)) ≠ ⊥ := by simpa [Ideal.span_singleton_eq_bot] using hx
  rw [← Ideal.absNorm_span_singleton, padicValNat_absNorm_eq_sum_inertiaDegNat ℓ hxI]
  rfl

/-- Each prime `v ∈ primesOverNat F ℓ` contributes at most `padicValNat ℓ (Algebra.norm ℤ x).natAbs`
to the `ℓ`-adic valuation of the norm. -/
theorem mul_inertiaDegNat_le_padicValNat_natAbs_norm {ℓ : ℕ} [Fact ℓ.Prime]
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)} (hv : v ∈ primesOverNat F ℓ)
    {x : 𝓞 F} (hx : x ≠ 0) :
    idealVal v x * inertiaDegNat F ℓ v ≤ padicValNat ℓ (Algebra.norm ℤ x).natAbs := by
  rw [padicValNat_natAbs_norm_eq_sum_inertiaDegNat ℓ hx]
  exact Finset.single_le_sum (f := fun w ↦ idealVal w x * inertiaDegNat F ℓ w)
    (fun _ _ ↦ Nat.zero_le _) hv

/-- For every `v ∈ primesOverNat F ℓ` and `x : 𝓞 F`, `ℓ ^ (idealVal v x * inertiaDegNat F ℓ v)`
divides `(Algebra.norm ℤ x).natAbs`. -/
theorem pow_mul_inertiaDegNat_dvd_natAbs_norm {ℓ : ℕ} [Fact ℓ.Prime]
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)} (hv : v ∈ primesOverNat F ℓ) (x : 𝓞 F) :
    ℓ ^ (idealVal v x * inertiaDegNat F ℓ v) ∣ (Algebra.norm ℤ x).natAbs := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hnorm_ne : (Algebra.norm ℤ x).natAbs ≠ 0 := by
      rw [← Ideal.absNorm_span_singleton]
      exact Ideal.absNorm_eq_zero_iff.not.mpr (by simpa [Ideal.span_singleton_eq_bot] using hx)
    rw [multiplicity_dvd_iff_le hnorm_ne, ← Nat.padicValNat_def]
    exact mul_inertiaDegNat_le_padicValNat_natAbs_norm hv hx

/-- If `k ≤ idealVal v x` for `v ∈ primesOverNat F ℓ`, then `ℓ ^ (k * inertiaDegNat F ℓ v)` divides
`(Algebra.norm ℤ x).natAbs`. -/
theorem pow_mul_inertiaDegNat_dvd_natAbs_norm_of_le_idealVal {ℓ : ℕ} [Fact ℓ.Prime]
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)} (hv : v ∈ primesOverNat F ℓ)
    {x : 𝓞 F} {k : ℕ} (hk : k ≤ idealVal v x) :
    ℓ ^ (k * inertiaDegNat F ℓ v) ∣ (Algebra.norm ℤ x).natAbs :=
  (Nat.pow_dvd_pow ℓ (Nat.mul_le_mul_right _ hk)).trans
    (pow_mul_inertiaDegNat_dvd_natAbs_norm hv x)

/-- If `k ≤ idealVal v x` for `v ∈ primesOverNat F ℓ`, then `ℓ ^ k` divides
`(Algebra.norm ℤ x).natAbs`. -/
theorem pow_dvd_natAbs_norm_of_le_idealVal {ℓ : ℕ} [Fact ℓ.Prime]
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)} (hv : v ∈ primesOverNat F ℓ)
    {x : 𝓞 F} {k : ℕ} (hk : k ≤ idealVal v x) :
    ℓ ^ k ∣ (Algebra.norm ℤ x).natAbs :=
  (Nat.pow_dvd_pow ℓ (Nat.le_mul_of_pos_right k (inertiaDegNat_pos hv))).trans
    (pow_mul_inertiaDegNat_dvd_natAbs_norm_of_le_idealVal hv hk)

/-- When a unique prime `v₀` of `𝓞 F` lies over `ℓ`, the `ℓ`-adic valuation of the norm of a
nonzero `x : 𝓞 F` equals `idealVal v₀ x * inertiaDegNat F ℓ v₀`. -/
theorem padicValNat_natAbs_norm_eq_of_unique_prime {ℓ : ℕ} [Fact ℓ.Prime]
    {v₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 F)} (huniq : primesOverNat F ℓ = {v₀})
    {x : 𝓞 F} (hx : x ≠ 0) :
    padicValNat ℓ (Algebra.norm ℤ x).natAbs = idealVal v₀ x * inertiaDegNat F ℓ v₀ := by
  rw [padicValNat_natAbs_norm_eq_sum_inertiaDegNat ℓ hx, huniq, Finset.sum_singleton]

/-- If `ℓ` splits completely in `F` (meaning `(primesOverNat F ℓ).card = [F : ℚ]`), then every
prime `v ∈ primesOverNat F ℓ` satisfies `e_v = 1` and `f_v = 1`. -/
theorem ramificationIdxNat_eq_one_and_inertiaDegNat_eq_one_of_totally_split {ℓ : ℕ} [Fact ℓ.Prime]
    (hsplit : (primesOverNat F ℓ).card = Module.finrank ℚ F)
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)} (hv : v ∈ primesOverNat F ℓ) :
    ramificationIdxNat F ℓ v = 1 ∧ inertiaDegNat F ℓ v = 1 := by
  have hle : ∀ w ∈ primesOverNat F ℓ, 1 ≤ ramificationIdxNat F ℓ w * inertiaDegNat F ℓ w :=
    fun w hw ↦ Nat.mul_pos (ramificationIdxNat_pos hw) (inertiaDegNat_pos hw)
  have heq : ∑ _w ∈ primesOverNat F ℓ, 1 =
      ∑ w ∈ primesOverNat F ℓ, ramificationIdxNat F ℓ w * inertiaDegNat F ℓ w := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, hsplit, sum_ramificationIdxNat_mul_inertiaDegNat]
  exact mul_eq_one.mp (((Finset.sum_eq_sum_iff_of_le hle).mp heq v hv).symm)

/-- When `ℓ` splits completely in `F`, the `ℓ`-adic valuation of the norm of a nonzero `x : 𝓞 F`
is the unweighted sum $\sum_{v \mid \ell} v(x)$. -/
theorem padicValNat_natAbs_norm_eq_sum_of_totally_split {ℓ : ℕ} [Fact ℓ.Prime]
    (hsplit : (primesOverNat F ℓ).card = Module.finrank ℚ F) {x : 𝓞 F} (hx : x ≠ 0) :
    padicValNat ℓ (Algebra.norm ℤ x).natAbs =
      ∑ v ∈ primesOverNat F ℓ, idealVal v x := by
  rw [padicValNat_natAbs_norm_eq_sum_inertiaDegNat ℓ hx]
  exact Finset.sum_congr rfl fun v hv ↦ by
    rw [(ramificationIdxNat_eq_one_and_inertiaDegNat_eq_one_of_totally_split hsplit hv).2, mul_one]

end PrimesOverNat

end NumberField

/-! ### Block-diagonal and restriction-of-scalars reverse characteristic polynomials -/

namespace Matrix

/-- `det (1 - X A)` of a uniform block-diagonal matrix `Matrix.blockDiagonal M` is the product of
the reversed characteristic polynomials of its blocks. -/
@[simp]
theorem charpolyRev_blockDiagonal {ι n R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] [CommRing R] (M : ι → Matrix n n R) :
    (Matrix.blockDiagonal M).charpolyRev = ∏ i : ι, (M i).charpolyRev := by
  have hmat : (1 : Matrix (n × ι) (n × ι) (Polynomial R)) -
      (Polynomial.X : Polynomial R) • (Matrix.blockDiagonal M).map Polynomial.C =
      Matrix.blockDiagonal fun i ↦
        (1 : Matrix n n (Polynomial R)) -
          (Polynomial.X : Polynomial R) • (M i).map Polynomial.C := by
    ext ⟨r, i⟩ ⟨c, j⟩
    by_cases hij : i = j
    · subst hij
      simp [Matrix.blockDiagonal_apply, Matrix.one_apply]
    · simp [Matrix.blockDiagonal_apply, hij]
  rw [Matrix.charpolyRev, hmat, Matrix.det_blockDiagonal]
  rfl

/-- Evaluating `Matrix.charpolyRev_blockDiagonal` at `X = 1` gives
`det (1 - blockDiagonal M) = ∏ i, det (1 - M i)`. -/
theorem det_one_sub_blockDiagonal {ι n R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] [CommRing R] (M : ι → Matrix n n R) :
    (1 - Matrix.blockDiagonal M).det = ∏ i : ι, (1 - M i).det := by
  rw [← Matrix.eval_one_charpolyRev, charpolyRev_blockDiagonal, Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun i _ ↦ Matrix.eval_one_charpolyRev (M i)

end Matrix

namespace LinearMap

/-- **Block-diagonal multiplicativity on finite products of finite projective modules**: the
reversed characteristic polynomial of `LinearMap.pi fun i ↦ (f i).comp (LinearMap.proj i)` equals
the product of the reversed characteristic polynomials of the factors `f i`. -/
theorem projectiveCharpolyRev_pi {R ι : Type*} [CommRing R] [Fintype ι]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module.Finite R (M i)] [∀ i, Module.Projective R (M i)]
    [Module.Projective R (∀ i, M i)]
    (f : ∀ i, Module.End R (M i)) :
    (LinearMap.pi fun i ↦ (f i).comp (LinearMap.proj i)).projectiveCharpolyRev =
      ∏ i : ι, (f i).projectiveCharpolyRev := by
  classical
  have hsplit : ∀ i, ∃ n : ℕ, ∃ π : (Fin n → R) →ₗ[R] M i, ∃ σ : M i →ₗ[R] (Fin n → R),
      π ∘ₗ σ = id := fun i ↦ by
    obtain ⟨n, π, σ, -, -, h⟩ := Module.Finite.exists_comp_eq_id_of_projective R (M i)
    exact ⟨n, π, σ, h⟩
  choose n π σ hπσ using hsplit
  let b : ∀ i, Module.Basis (Fin (n i)) R (Fin (n i) → R) := fun i ↦ Pi.basisFun R (Fin (n i))
  let πPi : (∀ i, Fin (n i) → R) →ₗ[R] (∀ i, M i) := LinearMap.piMap π
  let σPi : (∀ i, M i) →ₗ[R] (∀ i, Fin (n i) → R) := LinearMap.piMap σ
  have hπσPi : πPi ∘ₗ σPi = id := LinearMap.ext fun x ↦ funext fun i ↦ congr($(hπσ i) (x i))
  have hcomp : σPi ∘ₗ (LinearMap.pi fun i ↦ (f i).comp (LinearMap.proj i)) ∘ₗ πPi =
      LinearMap.piMap (fun i ↦ σ i ∘ₗ f i ∘ₗ π i) :=
    LinearMap.ext fun _ ↦ funext fun _ ↦ rfl
  rw [projectiveCharpolyRev_eq_charpolyRev_toMatrix (Pi.basis b) πPi σPi hπσPi, hcomp,
    LinearMap.toMatrix_piMap b b, Matrix.charpolyRev_blockDiagonal']
  exact Finset.prod_congr rfl fun i _ ↦
    (projectiveCharpolyRev_eq_charpolyRev_toMatrix (b i) (π i) (σ i) (hπσ i) (f i)).symm

/-- **Restriction-of-scalars identity for `eval 1` of the reversed characteristic polynomial**:
for a finite free ring extension `L / K` and an `L`-endomorphism `f` of a finite projective
`L`-module `M`, `((f.restrictScalars K).projectiveCharpolyRev).eval 1 =
Algebra.norm K ((f.projectiveCharpolyRev).eval 1)`. -/
theorem eval_one_projectiveCharpolyRev_restrictScalars (K : Type*) {L M : Type*}
    [CommRing K] [CommRing L] [Algebra K L] [Module.Finite K L] [Module.Free K L]
    [AddCommGroup M] [Module K M] [Module L M] [IsScalarTower K L M]
    [Module.Finite K M] [Module.Projective K M]
    [Module.Finite L M] [Module.Projective L M]
    (f : Module.End L M) :
    ((f.restrictScalars K).projectiveCharpolyRev).eval 1 =
      Algebra.norm K ((f.projectiveCharpolyRev).eval 1) := by
  rw [eval_one_projectiveCharpolyRev, eval_one_projectiveCharpolyRev]
  have hsub : (1 : Module.End K M) - f.restrictScalars K = (1 - f).restrictScalars K :=
    LinearMap.ext fun _ ↦ rfl
  rw [hsub, projectiveDet_restrictScalars (R := K) (1 - f)]

end LinearMap

/-! ### Concrete `[Nontrivial]` witnesses and ramified sharpness counterexample -/

namespace NumberField

/-- **Concrete witness on `ℚ`**: for every rational prime `ℓ`, there is a unique height-one prime
`v ∈ primesOverNat ℚ ℓ`, with `e_v = 1`, `f_v = 1`, `idealVal v (ℓ : 𝓞 ℚ) = 1`, and
`padicValNat ℓ (Algebra.norm ℤ (ℓ : 𝓞 ℚ)).natAbs = 1`. -/
theorem exists_primesOverNat_rat_witness (ℓ : ℕ) [hℓ : Fact ℓ.Prime] :
    ∃ v ∈ primesOverNat ℚ ℓ,
      primesOverNat ℚ ℓ = {v} ∧
      ramificationIdxNat ℚ ℓ v = 1 ∧
      inertiaDegNat ℚ ℓ v = 1 ∧
      idealVal v (ℓ : 𝓞 ℚ) = 1 ∧
      padicValNat ℓ (Algebra.norm ℤ (ℓ : 𝓞 ℚ)).natAbs = 1 := by
  obtain ⟨v, hv⟩ := nonempty_primesOverNat ℚ ℓ
  have hsum := sum_ramificationIdxNat_mul_inertiaDegNat ℚ ℓ
  rw [Module.finrank_self] at hsum
  have hcard_le : (primesOverNat ℚ ℓ).card ≤ 1 := by
    calc (primesOverNat ℚ ℓ).card = ∑ _w ∈ primesOverNat ℚ ℓ, 1 := by simp
      _ ≤ ∑ w ∈ primesOverNat ℚ ℓ, ramificationIdxNat ℚ ℓ w * inertiaDegNat ℚ ℓ w :=
          Finset.sum_le_sum fun w hw ↦
            Nat.mul_pos (ramificationIdxNat_pos hw) (inertiaDegNat_pos hw)
      _ = 1 := hsum
  have huniq : primesOverNat ℚ ℓ = {v} := by
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (le_antisymm hcard_le (Finset.card_pos.mpr ⟨v, hv⟩))
    have : v = w := Finset.mem_singleton.mp (hw ▸ hv)
    simpa [this] using hw
  have hef : ramificationIdxNat ℚ ℓ v = 1 ∧ inertiaDegNat ℚ ℓ v = 1 :=
    mul_eq_one.mp (by rwa [huniq, Finset.sum_singleton] at hsum)
  have hval : idealVal v (ℓ : 𝓞 ℚ) = 1 := by rw [idealVal_natCast_eq_ramificationIdxNat, hef.1]
  have hnorm : padicValNat ℓ (Algebra.norm ℤ (ℓ : 𝓞 ℚ)).natAbs = 1 := by
    rw [padicValNat_natAbs_norm_eq_of_unique_prime huniq (Nat.cast_ne_zero.mpr hℓ.out.ne_zero),
      hval, hef.2, one_mul]
  exact ⟨v, hv, huniq, hef.1, hef.2, hval, hnorm⟩

/-- **Ramified sharpness witness on `CyclotomicField 4 ℚ` at `ℓ = 2`**: the rational prime `2`
ramifies totally in `ℚ(ζ₄)` with `e = 2`, `f = 1`, and `x = 1 - ζ₄ ∈ 𝓞 (ℚ(ζ₄))` satisfies
`idealVal v x = 1` and `padicValNat 2 (Algebra.norm ℤ x).natAbs = 1`, strictly separating the
true norm-valuation formula `∑ w, v_w(x) * f_w = 1` from the naive ramification-weighted sum
`∑ w, v_w(x) * e_w * f_w = 2`. -/
theorem exists_ramified_sharpness_cyclotomicField_four :
    ∃ v ∈ primesOverNat (CyclotomicField 4 ℚ) 2,
      ramificationIdxNat (CyclotomicField 4 ℚ) 2 v = 2 ∧
      inertiaDegNat (CyclotomicField 4 ℚ) 2 v = 1 ∧
      ∃ x : 𝓞 (CyclotomicField 4 ℚ), x ≠ 0 ∧ idealVal v x = 1 ∧
        padicValNat 2 (Algebra.norm ℤ x).natAbs = 1 ∧
        padicValNat 2 (Algebra.norm ℤ x).natAbs ≠
          ∑ w ∈ primesOverNat (CyclotomicField 4 ℚ) 2,
            idealVal w x * ramificationIdxNat (CyclotomicField 4 ℚ) 2 w *
              inertiaDegNat (CyclotomicField 4 ℚ) 2 w := by
  classical
  let F := CyclotomicField 4 ℚ
  have hcyc22 : IsCyclotomicExtension ({2 ^ 2} : Set ℕ) ℚ F :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  let ζ : F := IsCyclotomicExtension.zeta 4 ℚ F
  have hζ : IsPrimitiveRoot ζ 4 := IsCyclotomicExtension.zeta_spec 4 ℚ F
  let ζO : 𝓞 F := hζ.toInteger
  let x : 𝓞 F := 1 - ζO
  have hfinrank : Module.finrank ℚ F = 2 := by
    rw [IsCyclotomicExtension.finrank F
      (Polynomial.cyclotomic.irreducible_rat (n := 4) (by decide))]
    decide
  have hnorm_natAbs : (Algebra.norm ℤ x).natAbs = 2 := by
    have hnorm_rat : Algebra.norm ℚ (1 - ζ) = 2 := by
      have hsub : Algebra.norm ℚ (ζ - 1) = 2 := by
        simpa [ζ] using IsCyclotomicExtension.norm_zeta_pow_sub_one_two (K := ℚ) (L := F) (k := 2)
          (le_refl 2) (Polynomial.cyclotomic.irreducible_rat (n := 2 ^ 2) (by decide))
      rw [show (1 : F) - ζ = algebraMap ℚ F (-1) * (ζ - 1) by simp, map_mul,
        Algebra.norm_algebraMap, hfinrank, hsub]
      norm_num
    have hnorm_int : Algebra.norm ℤ x = 2 := RingHom.injective_int (algebraMap ℤ ℚ) (by
      rw [← Algebra.norm_localization (Sₘ := F) ℤ (nonZeroDivisors ℤ),
        show algebraMap (𝓞 F) F x = 1 - ζ from rfl, hnorm_rat]
      norm_num)
    rw [hnorm_int]; rfl
  have hx_ne : x ≠ 0 := fun h0 ↦ by
    rw [h0, Algebra.norm_zero, Int.natAbs_zero] at hnorm_natAbs; norm_num at hnorm_natAbs
  have hx_absNorm : Ideal.absNorm (Ideal.span ({x} : Set (𝓞 F))) = 2 := by
    rw [Ideal.absNorm_span_singleton, hnorm_natAbs]
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) :=
    ⟨Ideal.span ({x} : Set (𝓞 F)),
      Ideal.isPrime_of_irreducible_absNorm (hx_absNorm ▸ Nat.prime_two),
      by simpa [Ideal.span_singleton_eq_bot] using hx_ne⟩
  have hv_mem : v ∈ primesOverNat F 2 := by
    rw [mem_primesOverNat_iff]
    refine ⟨?_⟩
    change Ideal.span ({(2 : ℤ)} : Set ℤ) = v.asIdeal.comap (algebraMap ℤ (𝓞 F))
    simpa [v, hx_absNorm] using
      Ideal.span_singleton_absNorm (I := v.asIdeal) (by simpa [v, hx_absNorm] using Nat.prime_two)
  have hf_eq : inertiaDegNat F 2 v = 1 :=
    Nat.pow_right_injective (by decide : 1 < 2) (by
      simpa [v, hx_absNorm] using (absNorm_eq_pow_inertiaDegNat (F := F) (ℓ := 2) hv_mem).symm)
  have hζsq : ζ ^ 2 = -1 := by
    rcases mul_eq_zero.mp (show (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = 0 by linear_combination hζ.pow_eq_one)
      with h | h
    · exact absurd (sub_eq_zero.mp h) (hζ.pow_ne_one_of_pos_of_lt (by decide) (by decide))
    · exact eq_neg_of_add_eq_zero_left h
  have htwo_eq : (2 : 𝓞 F) = ζO * x ^ 2 := NumberField.RingOfIntegers.coe_injective (by
    simp only [map_ofNat, map_mul, map_pow, show (ζO : F) = ζ from rfl,
      show (x : F) = 1 - ζ from rfl]
    linear_combination (2 - ζ) * hζsq)
  have hζO_unit : IsUnit ζO := by
    have hpow : ζO ^ 4 = 1 := NumberField.RingOfIntegers.coe_injective (by
      simpa [map_pow, show (ζO : F) = ζ from rfl] using hζ.pow_eq_one)
    exact isUnit_iff_exists_inv.mpr ⟨ζO ^ 3, by simpa [pow_succ'] using hpow⟩
  have hval_x : idealVal v x = 1 := by
    rw [idealVal_def, show Ideal.span ({x} : Set (𝓞 F)) = v.asIdeal from rfl,
      UniqueFactorizationMonoid.normalizedFactors_irreducible
        (Ideal.prime_of_isPrime v.ne_bot v.isPrime).irreducible,
      normalize_eq, Multiset.count_singleton_self]
  have hval_ζO : idealVal v ζO = 0 := by
    rw [idealVal_def, Ideal.span_singleton_eq_top.mpr hζO_unit, ← Ideal.one_eq_top,
      UniqueFactorizationMonoid.normalizedFactors_one, Multiset.count_zero]
  have he_eq : ramificationIdxNat F 2 v = 2 := by
    rw [← idealVal_natCast_eq_ramificationIdxNat, show ((2 : ℕ) : 𝓞 F) = (2 : 𝓞 F) from rfl,
      htwo_eq, idealVal_mul v hζO_unit.ne_zero (pow_ne_zero 2 hx_ne), hval_ζO, zero_add,
      idealVal_pow, hval_x, mul_one]
  have huniq : primesOverNat F 2 = {v} := by
    have hsum := sum_ramificationIdxNat_mul_inertiaDegNat F 2
    rw [hfinrank, ← Finset.add_sum_erase _ _ hv_mem, he_eq, hf_eq, mul_one] at hsum
    ext w
    simp only [Finset.mem_singleton]
    refine ⟨fun hw ↦ ?_, fun h ↦ h ▸ hv_mem⟩
    by_contra hne
    have hpos := Nat.mul_pos (ramificationIdxNat_pos hw) (inertiaDegNat_pos hw)
    have hle := Finset.single_le_sum (f := fun u ↦
      ramificationIdxNat F 2 u * inertiaDegNat F 2 u) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_erase.mpr ⟨hne, hw⟩)
    omega
  have hpadic : padicValNat 2 (Algebra.norm ℤ x).natAbs = 1 := by
    rw [padicValNat_natAbs_norm_eq_of_unique_prime huniq hx_ne, hval_x, hf_eq, mul_one]
  refine ⟨v, hv_mem, he_eq, hf_eq, x, hx_ne, hval_x, hpadic, ?_⟩
  rw [huniq, Finset.sum_singleton, hval_x, he_eq, hf_eq, hpadic]
  decide

end NumberField

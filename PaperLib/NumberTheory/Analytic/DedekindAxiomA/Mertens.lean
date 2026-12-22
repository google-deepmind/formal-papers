module

public import PaperLib.NumberTheory.Analytic.DedekindAxiomA.Defs

import PaperLib.NumberTheory.Analytic.ArithmeticSemigroup.PrimeCounting
import PaperLib.NumberTheory.Analytic.DedekindAxiomA.PrimeCounting
import TauCeti.NumberTheory.ArithmeticDirichletSeries.AbelSummation

/-!
# Mertens' Theorems for Dedekind Domains under Knopfmacher's Axiom A

Under standard Lean axioms, this module proves Chebyshev's logarithmic identity and Mertens' first
and second theorems for any Dedekind domain `D` with finite quotients
(`Ring.HasFiniteQuotients D`) satisfying Knopfmacher's Axiom A with exponent `ρ > 0`, together with
the critical (`ρ = 1`) and subcritical (`0 < ρ < 1`) prime-reciprocal consequences, by transferring
from `PaperLib.IsDedekindDomain.idealArithmeticSemigroup`:

1. **Chebyshev's identity (unconditional):** expresses `∑_{N(I) ≤ x} log N(I)` as
   `∑_{N(A) ≤ x} log N(base A) · idealCount D (x / N(A))` via
   `NumberTheory.ArithmeticSemigroup.sum_log_norm_eq_sum_vonMangoldt_mul_elemCount`
   (`PaperLib.IsDedekindDomain.idealSummatory_log_absNorm_eq`).
2. **Mertens' first theorem under Axiom A:** transfers
   `∑_{N(A) ≤ x} log N(base A) / N(A) ^ ρ = log x + O(1)` and
   `∑_{N(P) ≤ x} log N(P) / N(P) ^ ρ = log x + O(1)` together with the uniform bound on `[2, ∞)`
   from `NumberTheory.ArithmeticSemigroup.SatisfiesAxiomA`.
3. **Mertens' second theorem under Axiom A:** defines
   `PaperLib.IsDedekindDomain.mertensConstantRho D ρ` and transfers
   `∑_{N(P) ≤ x} N(P) ^ (-ρ) = log (log x) + mertensConstantRho D ρ + O(1 / log x)` from
   `NumberTheory.ArithmeticSemigroup.SatisfiesAxiomA.primeSum_rpow_neg_sub_log_log_isBigO`.
4. **Critical and subcritical corollaries:** deduces the Mertens upper bound
   `∑_{N(P) ≤ x} N(P)⁻¹ ≤ log (log x) + C` when `ρ = 1`, and proves summability of `N(P)⁻¹`
   with tail `O(X ^ (ρ - 1) / log X)` when `0 < ρ < 1`.
5. **Witnesses (under standard Lean axioms):** specializes the critical Mertens estimates to `ℤ` and
   `𝓞 K` for any number field `K`.

## Main declarations

- `PaperLib.IsDedekindDomain.idealSummatory_log_absNorm_eq`: unconditional Chebyshev identity for
  `D`.
- `PaperLib.IsDedekindDomain.IsAxiomA.isBigO_primePowerSummatory_div_rpow_sub_log`,
  `PaperLib.IsDedekindDomain.IsAxiomA.isBigO_primeSummatory_log_div_rpow_sub_log`,
  `PaperLib.IsDedekindDomain.IsAxiomA.exists_abs_primeSummatory_log_div_rpow_sub_log_le`: Mertens'
  first theorem under Axiom A with exponent `ρ > 0`.
- `PaperLib.IsDedekindDomain.mertensConstantRho`,
  `PaperLib.IsDedekindDomain.mertensConstantRho_def`,
  `PaperLib.IsDedekindDomain.IsAxiomA.isBigO_primeSummatory_inv_rpow_sub_log_log`,
  `PaperLib.IsDedekindDomain.IsAxiomA.tendsto_primeSummatory_inv_rpow_sub_log_log`: generalized
  Mertens constant and Mertens' second theorem under Axiom A.
- `PaperLib.IsDedekindDomain.IsAxiomA.exists_primeSummatory_inv_le_log_log_add_of_one`,
  `PaperLib.IsDedekindDomain.IsAxiomA.summable_inv_absNorm_of_lt_one`,
  `PaperLib.IsDedekindDomain.IsAxiomA.tsum_tail_inv_absNorm_isBigO_of_lt_one`: critical (`ρ = 1`)
  and subcritical (`0 < ρ < 1`) prime-reciprocal estimates.
- `PaperLib.IsDedekindDomain.exists_primeSummatory_inv_le_log_log_add_int`,
  `PaperLib.IsDedekindDomain.exists_primeSummatory_inv_le_log_log_add_ringOfIntegers`,
  `PaperLib.IsDedekindDomain.isBigO_primeSummatory_inv_sub_log_log_int`,
  `PaperLib.IsDedekindDomain.isBigO_primeSummatory_inv_sub_log_log_ringOfIntegers`: concrete
  Mertens witnesses for `ℤ` and `𝓞 K`.

## References

- J. Knopfmacher, *Abstract Analytic Number Theory*, North-Holland, 1975, Chapters 4 and 6.
* Jihui Chen, *Weighted density bounds for covering systems over Dedekind domains*,
  arXiv:2610.35139 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.IsDedekindDomain

open _root_.IsDedekindDomain
open Asymptotics Filter MeasureTheory
open scoped nonZeroDivisors NumberField Topology

/-! ### Chebyshev's identity -/

section ChebyshevsIdentity

private theorem idealSummatory_eq_primePowerSummatory_of_eq_zero {D : Type*} [CommRing D]
    [IsDedekindDomain D] [Ring.HasFiniteQuotients D] (v : (Ideal D)⁰ → ℝ)
    (hv : ∀ I : (Ideal D)⁰, ¬ IsPrimePow (I : Ideal D) → v I = 0) (x : ℝ) :
    idealSummatory D v x =
      primePowerSummatory D (fun A : PrimeIdealPow D ↦ v (A : (Ideal D)⁰)) x := by
  classical
  have hmem {I : (Ideal D)⁰} :
      I ∈ (primePowersLE D x).image (fun A : PrimeIdealPow D ↦ (A : (Ideal D)⁰)) ↔
        IsPrimePow (I : Ideal D) ∧ (Ideal.absNorm (I : Ideal D) : ℝ) ≤ x := by
    simp only [Finset.mem_image, mem_primePowersLE]
    exact ⟨fun ⟨A, hA, hAI⟩ ↦ ⟨hAI ▸ A.property, hAI ▸ hA⟩, fun ⟨h, hI⟩ ↦ ⟨⟨I, h⟩, hI, rfl⟩⟩
  rw [idealSummatory_apply, primePowerSummatory_apply]
  calc ∑ I ∈ idealsLE D x, v I
      = ∑ I ∈ (primePowersLE D x).image (fun A : PrimeIdealPow D ↦ (A : (Ideal D)⁰)), v I := by
        refine (Finset.sum_subset (fun I hI ↦ mem_idealsLE.mpr (hmem.mp hI).2)
          fun I hI hI' ↦ hv I fun h ↦ hI' (hmem.mpr ⟨h, mem_idealsLE.mp hI⟩)).symm
    _ = ∑ A ∈ primePowersLE D x, v (A : (Ideal D)⁰) :=
        Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext h

/-- **Chebyshev's identity for a Dedekind domain.** Summing `log N(I) = ∑_{B * C = I} Λ_D(B)`
over the nonzero ideals of absolute norm at most `x` and exchanging the order of summation yields
`∑_{N(I) ≤ x} log N(I) = ∑_{N(A) ≤ x} log N(base A) · idealCount D (x / N(A))`, transferred from
`NumberTheory.ArithmeticSemigroup.sum_log_norm_eq_sum_vonMangoldt_mul_elemCount`. -/
theorem idealSummatory_log_absNorm_eq (D : Type*) [CommRing D] [IsDedekindDomain D]
    [Ring.HasFiniteQuotients D] (x : ℝ) :
    idealSummatory D (fun I ↦ Real.log (Ideal.absNorm (I : Ideal D))) x =
      primePowerSummatory D (fun A ↦ Real.log (Ideal.absNorm (primePowerBase A).asIdeal) *
        (idealCount D (x / Ideal.absNorm (A : Ideal D)) : ℝ)) x := by
  have hcheb := (idealArithmeticSemigroup D).sum_log_norm_eq_sum_vonMangoldt_mul_elemCount x
  simp only [idealArithmeticSemigroup_elemFinset, idealArithmeticSemigroup_vonMangoldt,
    idealArithmeticSemigroup_elemCount, idealArithmeticSemigroup_norm] at hcheb
  rw [idealSummatory_apply, hcheb, ← idealSummatory_apply,
    idealSummatory_eq_primePowerSummatory_of_eq_zero _ fun I hI ↦ by
      rw [idealVonMangoldt_eq_zero_of_not_isPrimePow hI, zero_mul],
    primePowerSummatory_apply, primePowerSummatory_apply]
  exact Finset.sum_congr rfl fun A _ ↦ by
    rw [idealVonMangoldt_of_eq_prime_pow (prime_primePowerBase A) (primePowerExponent_pos A)
      (primePowerBase_pow_primePowerExponent A)]

end ChebyshevsIdentity

/-! ### Mertens' first theorem under Axiom A -/

section MertensFirst

variable {D : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

/-- **Mertens' first theorem under Axiom A, prime-power form.** For any Dedekind domain `D`
satisfying Axiom A with exponent `ρ > 0`,
`∑_{N(A) ≤ x} log N(base A) / N(A) ^ ρ = log x + O(1)` as `x → ∞`, transferred from
`NumberTheory.ArithmeticSemigroup.SatisfiesAxiomA.exists_abs_sum_vonMangoldt_div_rpow_sub_log_le`.
-/
theorem IsAxiomA.isBigO_primePowerSummatory_div_rpow_sub_log {ρ : ℝ} (hA : IsAxiomA D ρ) :
    (fun x ↦ primePowerSummatory D (fun A ↦ Real.log (Ideal.absNorm (primePowerBase A).asIdeal) /
      (Ideal.absNorm (A : Ideal D) : ℝ) ^ ρ) x - Real.log x) =O[atTop] fun _ ↦ (1 : ℝ) := by
  obtain ⟨η, -, hS⟩ := hA.satisfiesAxiomA
  obtain ⟨C₀, _, hC₀⟩ := hS.exists_abs_sum_vonMangoldt_div_rpow_sub_log_le
  have hpp_eq (x : ℝ) :
      primePowerSummatory D (fun A ↦ Real.log (Ideal.absNorm (primePowerBase A).asIdeal) /
          (Ideal.absNorm (A : Ideal D) : ℝ) ^ ρ) x =
        ∑ I ∈ (idealArithmeticSemigroup D).elemFinset x,
          (idealArithmeticSemigroup D).vonMangoldt I *
            ((idealArithmeticSemigroup D).norm I) ^ (-ρ) := by
    calc primePowerSummatory D (fun A ↦ Real.log (Ideal.absNorm (primePowerBase A).asIdeal) /
            (Ideal.absNorm (A : Ideal D) : ℝ) ^ ρ) x
        = primePowerSummatory D (fun A : PrimeIdealPow D ↦
            idealVonMangoldt D (A : (Ideal D)⁰) / (Ideal.absNorm (A : Ideal D) : ℝ) ^ ρ) x := by
          rw [primePowerSummatory_apply, primePowerSummatory_apply]
          refine Finset.sum_congr rfl fun A _ ↦ ?_
          rw [idealVonMangoldt_of_eq_prime_pow (prime_primePowerBase A) (primePowerExponent_pos A)
            (primePowerBase_pow_primePowerExponent A)]
      _ = idealSummatory D (fun I ↦ idealVonMangoldt D I /
            (Ideal.absNorm (I : Ideal D) : ℝ) ^ ρ) x :=
          (idealSummatory_eq_primePowerSummatory_of_eq_zero
            (fun I : (Ideal D)⁰ ↦ idealVonMangoldt D I / (Ideal.absNorm (I : Ideal D) : ℝ) ^ ρ)
            (fun I hI ↦ by rw [idealVonMangoldt_eq_zero_of_not_isPrimePow hI, zero_div]) x).symm
      _ = ∑ I ∈ (idealArithmeticSemigroup D).elemFinset x,
            (idealArithmeticSemigroup D).vonMangoldt I *
              ((idealArithmeticSemigroup D).norm I) ^ (-ρ) := by
          rw [idealSummatory_apply, idealArithmeticSemigroup_elemFinset]
          refine Finset.sum_congr rfl fun I _ ↦ ?_
          rw [idealArithmeticSemigroup_vonMangoldt, idealArithmeticSemigroup_norm, div_eq_mul_inv,
            Real.rpow_neg (Nat.cast_nonneg _)]
  refine IsBigO.of_bound C₀ ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  rw [norm_one, mul_one, Real.norm_eq_abs, hpp_eq x]
  exact hC₀ x hx

end MertensFirst

section MertensFirstPrimes

variable {D : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

/-- Uniform form of Mertens' first theorem on `[2, ∞)` under Axiom A with exponent `ρ > 0`,
transferred from
`NumberTheory.ArithmeticSemigroup.SatisfiesAxiomA.exists_abs_primeSum_log_div_rpow_sub_log_le`.
-/
theorem IsAxiomA.exists_abs_primeSummatory_log_div_rpow_sub_log_le {ρ : ℝ} (hA : IsAxiomA D ρ) :
    ∃ C, ∀ t ≥ 2, |primeSummatory D (fun P ↦ Real.log (Ideal.absNorm P.asIdeal) /
      (Ideal.absNorm P.asIdeal : ℝ) ^ ρ) t - Real.log t| ≤ C := by
  obtain ⟨η, -, hS⟩ := hA.satisfiesAxiomA
  obtain ⟨C, _, hC⟩ := hS.exists_abs_primeSum_log_div_rpow_sub_log_le
  refine ⟨C, fun t ht ↦ ?_⟩
  have hsum_eq :
      primeSummatory D (fun P ↦ Real.log (Ideal.absNorm P.asIdeal) /
          (Ideal.absNorm P.asIdeal : ℝ) ^ ρ) t =
        ∑ p ∈ (idealArithmeticSemigroup D).primeFinset t,
          Real.log ((idealArithmeticSemigroup D).norm p) /
            ((idealArithmeticSemigroup D).norm p) ^ ρ := by
    rw [primeSummatory_apply, sum_idealArithmeticSemigroup_primeFinset_eq]
    simp only [idealArithmeticSemigroup_norm]
  rw [hsum_eq]
  exact hC t ht

/-- **Mertens' first theorem under Axiom A.** For any Dedekind domain `D` satisfying Axiom A with
exponent `ρ > 0`, `∑_{N(P) ≤ x} log N(P) / N(P) ^ ρ = log x + O(1)` as `x → ∞`. -/
theorem IsAxiomA.isBigO_primeSummatory_log_div_rpow_sub_log {ρ : ℝ} (hA : IsAxiomA D ρ) :
    (fun x ↦ primeSummatory D (fun P ↦ Real.log (Ideal.absNorm P.asIdeal) /
      (Ideal.absNorm P.asIdeal : ℝ) ^ ρ) x - Real.log x) =O[atTop] fun _ ↦ (1 : ℝ) := by
  obtain ⟨C, hC⟩ := hA.exists_abs_primeSummatory_log_div_rpow_sub_log_le
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  rw [norm_one, mul_one, Real.norm_eq_abs]
  exact hC x hx

end MertensFirstPrimes

/-! ### Mertens' second theorem under Axiom A -/

section MertensSecond

section ConstantDef

variable (D : Type*) [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

/-- **Generalized Mertens constant** $C_{D,\rho}$ of a Dedekind domain `D` at exponent `ρ > 0`:
the limit of `∑_{N(P) ≤ x} N(P) ^ (-ρ) - log (log x)` as `x → ∞`. -/
noncomputable def mertensConstantRho (ρ : ℝ) : ℝ :=
  Filter.limUnder Filter.atTop fun x ↦
    primeSummatory D (fun P ↦ ((Ideal.absNorm P.asIdeal : ℝ) ^ ρ)⁻¹) x - Real.log (Real.log x)

/-- Definitional equality for `PaperLib.IsDedekindDomain.mertensConstantRho`. -/
theorem mertensConstantRho_def (ρ : ℝ) :
    mertensConstantRho D ρ = Filter.limUnder Filter.atTop fun x ↦
      primeSummatory D (fun P ↦ ((Ideal.absNorm P.asIdeal : ℝ) ^ ρ)⁻¹) x -
        Real.log (Real.log x) := by rfl

end ConstantDef

variable {D : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

private theorem primeSummatory_inv_rpow_eq_arithmeticSemigroup (D : Type*) [CommRing D]
    [IsDedekindDomain D] [Ring.HasFiniteQuotients D] (ρ x : ℝ) :
    primeSummatory D (fun P ↦ ((Ideal.absNorm P.asIdeal : ℝ) ^ ρ)⁻¹) x =
      ∑ p ∈ (idealArithmeticSemigroup D).primeFinset x,
        ((idealArithmeticSemigroup D).norm p) ^ (-ρ) := by
  rw [primeSummatory_apply, sum_idealArithmeticSemigroup_primeFinset_eq]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [idealArithmeticSemigroup_norm, Real.rpow_neg (Nat.cast_nonneg _)]

/-- **Mertens' second theorem under Axiom A, limit form.** As `x → ∞`,
`∑_{N(P) ≤ x} N(P) ^ (-ρ) - log (log x)` tends to `mertensConstantRho D ρ`, transferred from
`NumberTheory.ArithmeticSemigroup.SatisfiesAxiomA.tendsto_primeSum_rpow_neg_sub_log_log`. -/
theorem IsAxiomA.tendsto_primeSummatory_inv_rpow_sub_log_log {ρ : ℝ} (hA : IsAxiomA D ρ) :
    Tendsto (fun x ↦ primeSummatory D (fun P ↦ ((Ideal.absNorm P.asIdeal : ℝ) ^ ρ)⁻¹) x -
      Real.log (Real.log x)) atTop (𝓝 (mertensConstantRho D ρ)) := by
  obtain ⟨η, -, hS⟩ := hA.satisfiesAxiomA
  have htend :
      Tendsto (fun x ↦ primeSummatory D (fun P ↦ ((Ideal.absNorm P.asIdeal : ℝ) ^ ρ)⁻¹) x -
        Real.log (Real.log x)) atTop (𝓝 ((idealArithmeticSemigroup D).mertensConstant ρ)) := by
    simpa only [primeSummatory_inv_rpow_eq_arithmeticSemigroup] using
      hS.tendsto_primeSum_rpow_neg_sub_log_log
  rwa [mertensConstantRho_def, htend.limUnder_eq]

/-- **Mertens' second theorem under Axiom A.** For any Dedekind domain `D` satisfying Axiom A with
exponent `ρ > 0`, `∑_{N(P) ≤ x} N(P) ^ (-ρ) = log (log x) + mertensConstantRho D ρ + O(1 / log x)`
as `x → ∞`, transferred from
`NumberTheory.ArithmeticSemigroup.SatisfiesAxiomA.primeSum_rpow_neg_sub_log_log_isBigO`. -/
theorem IsAxiomA.isBigO_primeSummatory_inv_rpow_sub_log_log {ρ : ℝ} (hA : IsAxiomA D ρ) :
    (fun x ↦ primeSummatory D (fun P ↦ ((Ideal.absNorm P.asIdeal : ℝ) ^ ρ)⁻¹) x -
      Real.log (Real.log x) - mertensConstantRho D ρ) =O[atTop] fun x ↦ (Real.log x)⁻¹ := by
  obtain ⟨η, -, hS⟩ := hA.satisfiesAxiomA
  have hconst :
      mertensConstantRho D ρ = (idealArithmeticSemigroup D).mertensConstant ρ := by
    have htend :
        Tendsto (fun x ↦ primeSummatory D (fun P ↦ ((Ideal.absNorm P.asIdeal : ℝ) ^ ρ)⁻¹) x -
          Real.log (Real.log x)) atTop (𝓝 ((idealArithmeticSemigroup D).mertensConstant ρ)) := by
      simpa only [primeSummatory_inv_rpow_eq_arithmeticSemigroup] using
        hS.tendsto_primeSum_rpow_neg_sub_log_log
    rw [mertensConstantRho_def, htend.limUnder_eq]
  rw [hconst]
  simpa only [primeSummatory_inv_rpow_eq_arithmeticSemigroup, ← sub_add_eq_sub_sub, one_div] using
    hS.primeSum_rpow_neg_sub_log_log_isBigO

end MertensSecond

/-! ### Critical (`ρ = 1`) and subcritical (`0 < ρ < 1`) consequences -/

section CriticalAndSubcritical

variable {D : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

/-- Under Axiom A with exponent `1`, there exists `C : ℝ` such that eventually
`∑_{N(P) ≤ x} N(P)⁻¹ ≤ log (log x) + C`. -/
theorem IsAxiomA.exists_primeSummatory_inv_le_log_log_add_of_one (hA : IsAxiomA D 1) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
      ∑ P ∈ primesLE D x, (Ideal.absNorm P.asIdeal : ℝ)⁻¹ ≤ Real.log (Real.log x) + C := by
  obtain ⟨K, hK⟩ := hA.isBigO_primeSummatory_inv_rpow_sub_log_log.bound
  refine ⟨mertensConstantRho D 1 + K, ?_⟩
  filter_upwards [hK, eventually_ge_atTop (Real.exp 1)] with x hx hxe
  have hlog1 : 1 ≤ Real.log x :=
    (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) hxe)).mpr hxe
  have hinv_le1 : ‖(Real.log x)⁻¹‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hlog1))]
    exact inv_le_one_of_one_le₀ hlog1
  have hK0 : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hx)
    (norm_pos_iff.mpr (inv_ne_zero (by linarith)))
  have hdiff : ∑ P ∈ primesLE D x, (Ideal.absNorm P.asIdeal : ℝ)⁻¹ - Real.log (Real.log x) -
      mertensConstantRho D 1 ≤ K := by
    calc ∑ P ∈ primesLE D x, (Ideal.absNorm P.asIdeal : ℝ)⁻¹ - Real.log (Real.log x) -
          mertensConstantRho D 1
        ≤ ‖primeSummatory D (fun P ↦ ((Ideal.absNorm P.asIdeal : ℝ) ^ (1 : ℝ))⁻¹) x -
            Real.log (Real.log x) - mertensConstantRho D 1‖ := by
          simp only [Real.rpow_one, primeSummatory_apply]; exact le_abs_self _
      _ ≤ K * ‖(Real.log x)⁻¹‖ := hx
      _ ≤ K * 1 := mul_le_mul_of_nonneg_left hinv_le1 hK0
      _ = K := mul_one K
  linarith

/-- Under Axiom A with subcritical exponent `ρ < 1`, the prime-reciprocal series
`∑_P N(P)⁻¹` is summable. -/
theorem IsAxiomA.summable_inv_absNorm_of_lt_one {ρ : ℝ} (hA : IsAxiomA D ρ) (hρ1 : ρ < 1) :
    Summable fun P : HeightOneSpectrum D ↦ (Ideal.absNorm P.asIdeal : ℝ)⁻¹ := by
  obtain ⟨η, -, hS⟩ := hA.satisfiesAxiomA
  have hsum := hS.summable_norm_cpow_neg (s := (1 : ℂ)) (by simpa using hρ1)
  have hinj : Function.Injective (fun P : HeightOneSpectrum D ↦
      (⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩ : (Ideal D)⁰)) :=
    fun P Q h ↦ HeightOneSpectrum.ext (congrArg Subtype.val h)
  have hP := hsum.comp_injective hinj
  refine (Complex.reCLM.summable hP).congr fun P ↦ ?_
  dsimp only [Function.comp_apply, Complex.reCLM_apply]
  rw [idealArithmeticSemigroup_norm, Complex.cpow_neg_one, Complex.ofReal_natCast,
    ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]

private theorem primeSummatory_inv_sub_le {ρ c X Y : ℝ} (hρ1 : ρ < 1) (hc0 : 0 ≤ c)
    (hX2 : 2 ≤ X) (hXY : X ≤ Y)
    (hpi : ∀ t, X ≤ t → (primeCount D t : ℝ) ≤ c * (t ^ ρ / Real.log t)) :
    primeSummatory D (fun P ↦ (Ideal.absNorm P.asIdeal : ℝ)⁻¹) Y -
        primeSummatory D (fun P ↦ (Ideal.absNorm P.asIdeal : ℝ)⁻¹) X ≤
      (primeCount D Y : ℝ) / Y + (c / (1 - ρ)) * (X ^ (ρ - 1) / Real.log X) := by
  let N : HeightOneSpectrum D → ℕ := fun P ↦ Ideal.absNorm P.asIdeal
  let w : HeightOneSpectrum D → ℝ := fun _ ↦ 1
  let g : ℝ → ℝ := fun t ↦ t⁻¹
  have hX0 : 0 < X := by linarith
  have hY0 : 0 < Y := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hsum_w (t : ℝ) : TauCeti.summatory N w t = (primeCount D t : ℝ) := by
    simp [w, N, TauCeti.summatory_apply, ← primesLE_def, primeCount_def]
  have hsum_f (t : ℝ) :
      TauCeti.summatory N (fun P ↦ w P * g (N P)) t =
        primeSummatory D (fun P ↦ (Ideal.absNorm P.asIdeal : ℝ)⁻¹) t := by
    rw [primeSummatory_def]; simp [w, g, N]
  have hg_diff : ∀ t ∈ Set.Icc X Y, DifferentiableAt ℝ g t :=
    fun t ht ↦ differentiableAt_inv (by linarith [ht.1] : t ≠ 0)
  have hg_cont : ContinuousOn (fun t : ℝ ↦ -(t ^ 2)⁻¹) (Set.Icc X Y) :=
    ((continuous_id.pow 2).continuousOn.inv₀
      fun t ht ↦ pow_ne_zero 2 (by linarith [ht.1] : (t : ℝ) ≠ 0)).neg
  have hg_int : IntegrableOn (deriv g) (Set.Icc X Y) := by
    simpa only [g, deriv_inv'] using hg_cont.integrableOn_Icc
  have habel := TauCeti.summatory_mul_eq_sub_sub_integral_mul N w hXY hg_diff hg_int
  rw [hsum_f Y, hsum_f X, hsum_w Y, hsum_w X] at habel
  have hI : ∫ t in Set.Ioc X Y, deriv g t * TauCeti.summatory N w t =
      -∫ t in Set.Ioc X Y, (t ^ 2)⁻¹ * (primeCount D t : ℝ) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    rw [hsum_w t]; simp only [g, deriv_inv', neg_mul]
  rw [hI, sub_neg_eq_add] at habel
  have hint : IntervalIntegrable (fun t : ℝ ↦ (t ^ 2)⁻¹ * (primeCount D t : ℝ)) volume X Y := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hXY]
    have hpos_cont : ContinuousOn (fun t : ℝ ↦ (t ^ 2)⁻¹) (Set.Icc X Y) :=
      (continuous_id.pow 2).continuousOn.inv₀
        fun t ht ↦ pow_ne_zero 2 (by linarith [ht.1] : (t : ℝ) ≠ 0)
    exact (TauCeti.integrableOn_mul_summatory N w hpos_cont.integrableOn_Icc).congr_fun
      (fun t _ ↦ by dsimp only; rw [hsum_w t]) measurableSet_Icc
  have hmaj : IntervalIntegrable (fun t : ℝ ↦ (c / Real.log X) * t ^ (ρ - 2)) volume X Y :=
    (intervalIntegral.intervalIntegrable_rpow
      (Or.inr (Set.notMem_uIcc_of_lt hX0 hY0))).const_mul _
  have hmono : ∫ t in Set.Ioc X Y, (t ^ 2)⁻¹ * (primeCount D t : ℝ) ≤
      (c / (1 - ρ)) * (X ^ (ρ - 1) / Real.log X) := by
    rw [← intervalIntegral.integral_of_le hXY]
    calc ∫ t in X..Y, (t ^ 2)⁻¹ * (primeCount D t : ℝ)
        ≤ ∫ t in X..Y, (c / Real.log X) * t ^ (ρ - 2) := by
          refine intervalIntegral.integral_mono_on hXY hint hmaj fun t ht ↦ ?_
          have ht0 : 0 < t := by linarith [ht.1]
          have hlog_le : Real.log X ≤ Real.log t := Real.log_le_log hX0 ht.1
          calc (t ^ 2)⁻¹ * (primeCount D t : ℝ)
              ≤ (t ^ 2)⁻¹ * (c * (t ^ ρ / Real.log t)) :=
                mul_le_mul_of_nonneg_left (hpi t ht.1) (by positivity)
            _ ≤ (t ^ 2)⁻¹ * (c * (t ^ ρ / Real.log X)) := by gcongr
            _ = (c / Real.log X) * (t ^ ρ / t ^ 2) := by ring
            _ = (c / Real.log X) * t ^ (ρ - 2) := by
                rw [← Real.rpow_two t, ← Real.rpow_sub ht0]
      _ = (c / Real.log X) * ((Y ^ (ρ - 1) - X ^ (ρ - 1)) / (ρ - 1)) := by
          rw [intervalIntegral.integral_const_mul, integral_rpow
            (Or.inr ⟨by linarith, Set.notMem_uIcc_of_lt hX0 hY0⟩)]
          norm_num [show ρ - 2 + 1 = ρ - 1 by ring]
      _ = (c / (1 - ρ)) * ((X ^ (ρ - 1) - Y ^ (ρ - 1)) / Real.log X) := by
          field_simp [hlogX.ne', show 1 - ρ ≠ 0 by linarith, show ρ - 1 ≠ 0 by linarith]; ring
      _ ≤ (c / (1 - ρ)) * (X ^ (ρ - 1) / Real.log X) := by
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hlogX.le)
            (div_nonneg hc0 (by linarith))
          linarith [Real.rpow_nonneg hY0.le (ρ - 1)]
  have hXneg : 0 ≤ X⁻¹ * (primeCount D X : ℝ) :=
    mul_nonneg (inv_nonneg.mpr hX0.le) (Nat.cast_nonneg _)
  rw [habel, inv_mul_eq_div]; linarith

/-- Under Axiom A with subcritical exponent `ρ < 1`, the tail `∑_{N(P) > X} N(P)⁻¹` satisfies
`O(X ^ (ρ - 1) / log X)` as `X → ∞`. -/
theorem IsAxiomA.tsum_tail_inv_absNorm_isBigO_of_lt_one {ρ : ℝ}
    (hA : IsAxiomA D ρ) (hρ1 : ρ < 1) :
    (fun X : ℝ ↦ ∑' P : {P : HeightOneSpectrum D // X < (Ideal.absNorm P.asIdeal : ℝ)},
      (Ideal.absNorm (P : HeightOneSpectrum D).asIdeal : ℝ)⁻¹) =O[atTop]
        fun X ↦ X ^ (ρ - 1) / Real.log X := by
  let f : HeightOneSpectrum D → ℝ := fun P ↦ (Ideal.absNorm P.asIdeal : ℝ)⁻¹
  have hf_sum : Summable f := hA.summable_inv_absNorm_of_lt_one hρ1
  obtain ⟨c, hc⟩ := hA.primeCount_isBigO_rpow_div_log.bound
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hc
  set X₁ : ℝ := max X₀ 2
  have hc0 : 0 ≤ c := by
    have hX := hX₀ X₁ (le_max_left X₀ 2)
    have hpos : 0 < ‖X₁ ^ ρ / Real.log X₁‖ := by
      have hX2 : 2 ≤ X₁ := le_max_right X₀ 2
      rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (by linarith) ρ)
        (Real.log_nonneg (by linarith)))]
      exact div_pos (Real.rpow_pos_of_pos (by linarith) ρ) (Real.log_pos (by linarith))
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hX) hpos
  have hpi_bd (t : ℝ) (ht : X₁ ≤ t) : (primeCount D t : ℝ) ≤ c * (t ^ ρ / Real.log t) := by
    have ht2 : 2 ≤ t := (le_max_right X₀ 2).trans ht
    have h := hX₀ t ((le_max_left X₀ 2).trans ht)
    rwa [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg
      (div_nonneg (Real.rpow_nonneg (by linarith) ρ) (Real.log_nonneg (by linarith)))] at h
  have htail_eq (X : ℝ) :
      ∑' P : {P : HeightOneSpectrum D // X < (Ideal.absNorm P.asIdeal : ℝ)},
          f (P : HeightOneSpectrum D) =
        (∑' P : HeightOneSpectrum D, f P) - primeSummatory D f X := by
    let e : {P : HeightOneSpectrum D // X < (Ideal.absNorm P.asIdeal : ℝ)} ≃
        ↑(primesLE D X : Set (HeightOneSpectrum D))ᶜ :=
      { toFun := fun P ↦ ⟨P.val, by simp [mem_primesLE, not_le.mpr P.property]⟩
        invFun := fun P ↦ ⟨P.val, by
          have hmem : P.val ∉ primesLE D X := P.property; rwa [mem_primesLE, not_le] at hmem⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have he :
        ∑' P : {P : HeightOneSpectrum D // X < (Ideal.absNorm P.asIdeal : ℝ)},
            f (P : HeightOneSpectrum D) =
          ∑' P : ↑(primesLE D X : Set (HeightOneSpectrum D))ᶜ, f (P : HeightOneSpectrum D) :=
      e.tsum_eq (fun P : ↑(primesLE D X : Set (HeightOneSpectrum D))ᶜ ↦
        f (P : HeightOneSpectrum D))
    rw [he, primeSummatory_apply]
    exact eq_sub_of_add_eq' (hf_sum.sum_add_tsum_compl (s := primesLE D X))
  have hlim_sum : Tendsto (primeSummatory D f) atTop (𝓝 (∑' P : HeightOneSpectrum D, f P)) := by
    have ht := hf_sum.hasSum.comp
      (TauCeti.tendsto_normLE_atTop (fun P : HeightOneSpectrum D ↦ Ideal.absNorm P.asIdeal))
    exact ht.congr fun x ↦ by rw [primeSummatory_apply, primesLE_def]; rfl
  have hlim_piY : Tendsto (fun Y : ℝ ↦ (primeCount D Y : ℝ) / Y) atTop (𝓝 0) := by
    have hneg : Tendsto (fun Y : ℝ ↦ (c / Real.log 2) * Y ^ (ρ - 1)) atTop (𝓝 0) := by
      simpa only [mul_zero, neg_sub] using
        (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - ρ)).const_mul (c / Real.log 2)
    refine squeeze_zero' ?_ ?_ hneg
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
      exact div_nonneg (Nat.cast_nonneg _) hY.le
    · filter_upwards [eventually_ge_atTop X₁] with Y hY
      have hY2 : 2 ≤ Y := (le_max_right X₀ 2).trans hY
      have hY0 : 0 < Y := by linarith
      have hlogY : Real.log 2 ≤ Real.log Y := Real.log_le_log (by norm_num) hY2
      calc (primeCount D Y : ℝ) / Y
          ≤ (c * (Y ^ ρ / Real.log Y)) / Y :=
            div_le_div_of_nonneg_right (hpi_bd Y hY) hY0.le
        _ ≤ (c * (Y ^ ρ / Real.log 2)) / Y := by gcongr
        _ = (c / Real.log 2) * (Y ^ ρ / Y) := by ring
        _ = (c / Real.log 2) * Y ^ (ρ - 1) := by rw [Real.rpow_sub_one hY0.ne']
  refine IsBigO.of_bound (c / (1 - ρ)) ?_
  filter_upwards [eventually_ge_atTop X₁] with X hX
  have hX2 : 2 ≤ X := (le_max_right X₀ 2).trans hX
  have hX0 : 0 < X := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have htail_nn : 0 ≤ ∑' P : {P : HeightOneSpectrum D // X < (Ideal.absNorm P.asIdeal : ℝ)},
      f (P : HeightOneSpectrum D) := tsum_nonneg fun P ↦ inv_nonneg.mpr (Nat.cast_nonneg _)
  have htail_bd :
      ∑' P : {P : HeightOneSpectrum D // X < (Ideal.absNorm P.asIdeal : ℝ)},
          f (P : HeightOneSpectrum D) ≤ (c / (1 - ρ)) * (X ^ (ρ - 1) / Real.log X) := by
    rw [htail_eq X]
    have hlimL := hlim_sum.sub_const (primeSummatory D f X)
    have hlimR : Tendsto (fun Y : ℝ ↦ (primeCount D Y : ℝ) / Y +
        (c / (1 - ρ)) * (X ^ (ρ - 1) / Real.log X)) atTop
        (𝓝 ((c / (1 - ρ)) * (X ^ (ρ - 1) / Real.log X))) := by
      simpa using hlim_piY.add_const ((c / (1 - ρ)) * (X ^ (ρ - 1) / Real.log X))
    refine le_of_tendsto_of_tendsto hlimL hlimR ?_
    filter_upwards [eventually_ge_atTop X] with Y hXY
    exact primeSummatory_inv_sub_le hρ1 hc0 hX2 hXY fun t ht ↦ hpi_bd t (hX.trans ht)
  rw [Real.norm_of_nonneg htail_nn,
    Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hX0.le _) hlogX.le)]
  exact htail_bd

end CriticalAndSubcritical

/-! ### Witnesses (under standard Lean axioms) -/

section Witnesses

/-- Under standard Lean axioms Mertens upper bound for `ℤ`:
`∑_{N(P) ≤ x} N(P)⁻¹ ≤ log (log x) + C` eventually. -/
theorem exists_primeSummatory_inv_le_log_log_add_int :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
      ∑ P ∈ primesLE ℤ x, (Ideal.absNorm P.asIdeal : ℝ)⁻¹ ≤ Real.log (Real.log x) + C :=
  isAxiomA_int.exists_primeSummatory_inv_le_log_log_add_of_one

/-- Under standard Lean axioms Mertens upper bound for the ring of integers `𝓞 K` of any number
  field `K`:
`∑_{N(P) ≤ x} N(P)⁻¹ ≤ log (log x) + C` eventually. -/
theorem exists_primeSummatory_inv_le_log_log_add_ringOfIntegers (K : Type*) [Field K]
    [NumberField K] :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
      ∑ P ∈ primesLE (𝓞 K) x, (Ideal.absNorm P.asIdeal : ℝ)⁻¹ ≤ Real.log (Real.log x) + C :=
  (isAxiomA_ringOfIntegers K).exists_primeSummatory_inv_le_log_log_add_of_one

/-- Under standard Lean axioms Mertens second theorem for `ℤ`:
`∑_{N(P) ≤ x} N(P)⁻¹ = log (log x) + mertensConstantRho ℤ 1 + O(1 / log x)`. -/
theorem isBigO_primeSummatory_inv_sub_log_log_int :
    (fun x ↦ primeSummatory ℤ (fun P ↦ (Ideal.absNorm P.asIdeal : ℝ)⁻¹) x -
      Real.log (Real.log x) - mertensConstantRho ℤ 1) =O[atTop] fun x ↦ (Real.log x)⁻¹ := by
  simpa only [Real.rpow_one] using isAxiomA_int.isBigO_primeSummatory_inv_rpow_sub_log_log

/-- Under standard Lean axioms Mertens second theorem for the ring of integers `𝓞 K` of any number
  field `K`:
`∑_{N(P) ≤ x} N(P)⁻¹ = log (log x) + mertensConstantRho (𝓞 K) 1 + O(1 / log x)`. -/
theorem isBigO_primeSummatory_inv_sub_log_log_ringOfIntegers (K : Type*) [Field K]
    [NumberField K] :
    (fun x ↦ primeSummatory (𝓞 K) (fun P ↦ (Ideal.absNorm P.asIdeal : ℝ)⁻¹) x -
      Real.log (Real.log x) - mertensConstantRho (𝓞 K) 1) =O[atTop]
      fun x ↦ (Real.log x)⁻¹ := by
  simpa only [Real.rpow_one] using
    (isAxiomA_ringOfIntegers K).isBigO_primeSummatory_inv_rpow_sub_log_log

end Witnesses

end PaperLib.IsDedekindDomain

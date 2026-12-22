module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Order.Filter.Tendsto
public import Mathlib.Topology.Instances.Real.Lemmas
public import PaperLib.NumberTheory.Sieve.SemiprimeSieve.Defs
public import PaperLib.NumberTheory.Sieve.SemiprimeSieve.Functionals
import Mathlib.Topology.Algebra.Monoid
import PaperLib.NumberTheory.Sieve.SemiprimeSieve.SonoSieveDecomp
import PaperLib.NumberTheory.Sieve.SemiprimeSieve.SonoSieveError
import PaperLib.NumberTheory.Sieve.SemiprimeSieve.CoupledError
import PaperLib.NumberTheory.Sieve.SemiprimeSieve.SonoSieveMain
import PaperLib.NumberTheory.Sieve.SemiprimeSieve.CoupledMain

/-!
# Sono's Semiprime Sieve: Assembly of the Main Asymptotic Evaluation

This module assembles the unconditional proof of Sono's multidimensional sieve asymptotic
evaluation for $E_2$-numbers (Sono 2020, Section 6, eq. (6.3), combining Propositions 3.1, 3.7,
and 5.4) from the exact $S_2 = S_{2,A} + 2 S_{2,AB} + S_{2,B}$ decomposition
(`SonoSieveDecomp`), the Bombieri--Vinogradov error-term bounds (`SonoSieveError`,
`CoupledError`), and the Selberg diagonalization and Stieltjes-integration main-term
evaluations (`SonoSieveMain`, `CoupledMain`).

## Main results

- `PaperLib.SemiprimeSieve.sono_sieve_asymptotic_proved`: the full asymptotic convergence of
  `sonoSieveSum h θ η δ (ν₀ N) ρ N F / sonoNormFactor k θ δ N` to
  `sonoFunctionalE k (θ - 2 * δ) η F - ((ρ : ℝ) * (θ - 2 * δ) / 2) * sonoIntegralI k F`
  under standard Lean axioms.

## References

- K. Sono, *Small gaps between the set of products of at most two primes*, J. Math. Soc. Japan
  **72** (2020), no. 1, 81--118, Propositions 3.1, 3.7, 5.4, and Section 6, eq. (6.3).
  DOI: 10.2969/jmsj/74937493.
* Genheng Zhao, *A note on large clusters of $E_2$-numbers*, arXiv:2609.35548 (2026) (source
  licensed under CC BY 4.0).
-/

open Filter Finset SemiprimeSieve
open scoped Topology

namespace PaperLib.SemiprimeSieve

public section

private theorem sono_sieve_asymptotic_succ
    {d : ℕ} (hd : 1 ≤ d) {h : Fin (d + 1) → ℤ} (hh : IsAdmissibleTuple h)
    {θ : ℝ} (_hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hbvP : BombieriVinogradovPrimes θ) (hbvE : BombieriVinogradovSemiprime θ)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < θ / 2)
    {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < min (1 / 4) (θ / 2 - δ))
    (ρ : ℕ) {F : (Fin (d + 1) → ℝ) → ℝ} (hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F)
    (hF_supp : ∀ u, u ∉ simplexRk (d + 1) → F u = 0)
    {ν₀ : ℕ → ℤ} (hν₀ : ∀ N m, IsCoprime (ν₀ N + h m) (wTrickModulus N : ℤ)) :
    Tendsto
      (fun N : ℕ ↦ sonoSieveSum h θ η δ (ν₀ N) ρ N F / sonoNormFactor (d + 1) θ δ N)
      atTop
      (𝓝 (sonoFunctionalE (d + 1) (θ - 2 * δ) η F -
        ((ρ : ℝ) * (θ - 2 * δ) / 2) * sonoIntegralI (d + 1) F)) := by
  have hh_inj : Function.Injective h := ((isAdmissibleTuple_iff h).mp hh).1
  have hη_quarter : η < 1 / 4 := lt_of_lt_of_le hη₁ (min_le_left _ _)
  -- Step 1: S1 asymptotic
  have hS1 : Tendsto
      (fun N : ℕ ↦ sonoS1Sum h θ δ (ν₀ N) N F / sonoNormFactor (d + 1) θ δ N)
      atTop (𝓝 (((θ - 2 * δ) / 2) * sonoIntegralI (d + 1) F)) := by
    have herr := tendsto_sonoS1_err_zero (by omega : 1 ≤ d + 1) hh_inj hθ₁ hδ₀ hδ₁
      hF_smooth hF_supp ν₀
    have hmain := tendsto_sonoS1Main_div (by omega : 1 ≤ d + 1) hδ₁ hF_smooth hF_supp
    have hsum := herr.add hmain
    rw [zero_add] at hsum
    exact hsum.congr fun N ↦ by ring
  -- Step 2: S2^(m) asymptotic for each coordinate m : Fin (d + 1)
  have hS2 : ∀ m : Fin (d + 1), Tendsto
      (fun N : ℕ ↦ sonoS2Sum h θ η δ (ν₀ N) N F m / sonoNormFactor (d + 1) θ δ N)
      atTop
      (𝓝 (((θ - 2 * δ) ^ 2 / 4) * Real.log ((1 - η) / η) * sonoIntegralJ m F +
        (-(θ - 2 * δ) * sonoIntegralL m (θ - 2 * δ) η F) +
        sonoIntegralM m (θ - 2 * δ) η F)) := by
    intro m
    have hS2A : Tendsto
        (fun N : ℕ ↦ sonoS2ASum h θ η δ (ν₀ N) N F m / sonoNormFactor (d + 1) θ δ N)
        atTop (𝓝 (((θ - 2 * δ) ^ 2 / 4) * Real.log ((1 - η) / η) * sonoIntegralJ m F)) := by
      have herr := tendsto_sonoS2A_err_zero hd hh_inj hθ₁ hbvE hδ₀ hδ₁ hη₀ hη_quarter
        hF_smooth hF_supp hν₀ m
      have hmain := tendsto_sonoS2AMain_div hd hδ₁ hη₀ hη_quarter hF_smooth hF_supp m
      have hsum := herr.add hmain
      rw [zero_add] at hsum
      exact hsum.congr fun N ↦ by ring
    have hS2AB : Tendsto
        (fun N : ℕ ↦ 2 * sonoS2ABSum h θ η δ (ν₀ N) N F m / sonoNormFactor (d + 1) θ δ N)
        atTop (𝓝 (-(θ - 2 * δ) * sonoIntegralL m (θ - 2 * δ) η F)) := by
      have herr := (tendsto_sonoS2AB_err_zero hh_inj hθ₁ hbvP hδ₀ hδ₁ hη₀
        hF_smooth hF_supp hν₀ m).const_mul 2
      have hmain := tendsto_sonoS2ABMain_div hd hθ₁ hδ₀ hδ₁ hη₀ hη₁ hF_smooth hF_supp m
      have hsum := herr.add hmain
      rw [mul_zero, zero_add] at hsum
      exact hsum.congr fun N ↦ by ring
    have hS2B : Tendsto
        (fun N : ℕ ↦ sonoS2BSum h θ η δ (ν₀ N) N F m / sonoNormFactor (d + 1) θ δ N)
        atTop (𝓝 (sonoIntegralM m (θ - 2 * δ) η F)) := by
      have herr := tendsto_sonoS2B_err_zero hh_inj hθ₁ hbvP hδ₀ hδ₁ hη₀
        hF_smooth hF_supp hν₀ m
      have hmain := tendsto_sonoS2BMain_div hd hθ₁ hδ₀ hδ₁ hη₀ hη₁ hF_smooth hF_supp m
      have hsum := herr.add hmain
      rw [zero_add] at hsum
      exact hsum.congr fun N ↦ by ring
    have hcomb := (hS2A.add hS2AB).add hS2B
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN2
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hR_le : (N : ℝ) ^ (θ / 2 - δ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    rw [sonoS2Sum_eq_A_add_two_AB_add_B h (ν₀ N) hR_le F m]
    ring
  -- Step 3: Sum S2^(m) over m : Fin (d + 1) and subtract ρ * S1
  have hS2_sum : Tendsto
      (fun N : ℕ ↦
        ∑ m : Fin (d + 1), sonoS2Sum h θ η δ (ν₀ N) N F m / sonoNormFactor (d + 1) θ δ N)
      atTop (𝓝 (sonoFunctionalE (d + 1) (θ - 2 * δ) η F)) := by
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin (d + 1))) fun m _ ↦ hS2 m
    have hlim_eq :
        (∑ m : Fin (d + 1),
          (((θ - 2 * δ) ^ 2 / 4) * Real.log ((1 - η) / η) * sonoIntegralJ m F +
            (-(θ - 2 * δ) * sonoIntegralL m (θ - 2 * δ) η F) +
            sonoIntegralM m (θ - 2 * δ) η F)) =
        sonoFunctionalE (d + 1) (θ - 2 * δ) η F := by
      rw [sonoFunctionalE_def]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rwa [hlim_eq] at hsum
  have hfinal := hS2_sum.sub (hS1.const_mul (ρ : ℝ))
  have hlim_final :
      sonoFunctionalE (d + 1) (θ - 2 * δ) η F -
        (ρ : ℝ) * (((θ - 2 * δ) / 2) * sonoIntegralI (d + 1) F) =
      sonoFunctionalE (d + 1) (θ - 2 * δ) η F -
        ((ρ : ℝ) * (θ - 2 * δ) / 2) * sonoIntegralI (d + 1) F := by
    ring
  rw [hlim_final] at hfinal
  refine hfinal.congr fun N ↦ ?_
  rw [sonoSieveSum_eq_sum_s2_sub_s1, sub_div, Finset.sum_div]
  ring

/-- **Sono's multidimensional sieve asymptotic evaluation for $E_2$-numbers**
(K. Sono 2020, *J. Math. Soc. Japan* 72, 81--118, Section 6, eq. (6.3), combining Propositions 3.1,
3.7, and 5.4), proved unconditionally under standard Lean axioms. -/
theorem sono_sieve_asymptotic_proved
    {k : ℕ} (hk : 2 ≤ k) {h : Fin k → ℤ} (hh : IsAdmissibleTuple h)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hbvP : BombieriVinogradovPrimes θ) (hbvE : BombieriVinogradovSemiprime θ)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < θ / 2)
    {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < min (1 / 4) (θ / 2 - δ))
    (ρ : ℕ) {F : (Fin k → ℝ) → ℝ} (hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F)
    (hF_supp : ∀ u, u ∉ simplexRk k → F u = 0)
    {ν₀ : ℕ → ℤ} (hν₀ : ∀ N m, IsCoprime (ν₀ N + h m) (wTrickModulus N : ℤ)) :
    Tendsto
      (fun N : ℕ ↦ sonoSieveSum h θ η δ (ν₀ N) ρ N F / sonoNormFactor k θ δ N)
      atTop
      (𝓝 (sonoFunctionalE k (θ - 2 * δ) η F -
        ((ρ : ℝ) * (θ - 2 * δ) / 2) * sonoIntegralI k F)) := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = d + 1 := ⟨k - 1, by omega⟩
  exact sono_sieve_asymptotic_succ (by omega) hh hθ₀ hθ₁ hbvP hbvE hδ₀ hδ₁ hη₀ hη₁ ρ
    hF_smooth hF_supp hν₀

end

end PaperLib.SemiprimeSieve

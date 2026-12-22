module

public import PaperLib.NumberTheory.Sieve.SemiprimeSieve.SonoSieveError

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import PaperLib.NumberTheory.Sieve.SemiprimeSieve.SieveDiagonalization
import PaperLib.NumberTheory.Sieve.SemiprimeSieve.SieveIntegration
import PaperLib.NumberTheory.Sieve.SemiprimeSieve.UniformTotientSum

/-!
# Reusable Main-Term Helpers for Sono's Multidimensional Sieve

This module provides the uniform $W$-trick reciprocal-totient error bound, prime-collision bounds
for squarefree tuple products, the shifted-fiber integral identity, and the unified quantitative
$S_2$ bilinear-form-to-integral approximation `abs_selbergS2BilinForm_sub_integral_le` shared by
`SonoSieveMain` ($S_1$, $S_{2,A}$) and `CoupledMain` ($S_{2,AB}$, $S_{2,B}$).

## Main declarations

- `exists_sqfreeTotientSum_wTrick_err_div_cW`
- `sum_piFinset_not_squarefree_prod_le`
- `sum_sqfreeCoprimeFinset_ceil_eq_floor`, `sum_piFinset_ceil_eq_floor`
- `integral_shift_eq_mul_fiberB`
- `abs_selbergS2BilinForm_sub_integral_le`

## References

* Genheng Zhao, *A note on large clusters of $E_2$-numbers*, arXiv:2609.35548 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory SemiprimeSieve
open scoped Topology

namespace PaperLib.SemiprimeSieve

/-! ### 1. Arithmetic, prime-collision, and Stieltjes-ratio helpers -/

/-- Uniform $W$-trick error bound for `Nat.sqfreeTotientSum (wTrickModulus N) y` whose ratio to
`((wTrickModulus N).totient / wTrickModulus N) * log N` tends to $0$. -/
theorem exists_sqfreeTotientSum_wTrick_err_div_cW :
    ∃ E : ℕ → ℝ,
      (∀ N, 0 ≤ E N) ∧
      (∀ N, 16 ≤ N → ∀ y : ℝ, 1 ≤ y →
        |Nat.sqfreeTotientSum (wTrickModulus N) y -
          ((wTrickModulus N).totient : ℝ) / (wTrickModulus N : ℝ) * Real.log y| ≤ E N) ∧
      Tendsto (fun N : ℕ ↦ E N /
        (((wTrickModulus N).totient : ℝ) / (wTrickModulus N : ℝ) * Real.log (N : ℝ)))
        atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_sqfreeTotientSum_sub_log_le_uniform
  let E : ℕ → ℝ := fun N ↦
    C * (((wTrickModulus N : ℝ) * (1 + Real.log (wTrickModulus N : ℝ))) + 1)
  refine ⟨E, fun N ↦ ?_, fun N _ y hy ↦ ?_, ?_⟩
  · have hW1 : (1 : ℝ) ≤ (wTrickModulus N : ℝ) := Nat.one_le_cast.mpr (wTrickModulus_pos N)
    have hlog : 0 ≤ Real.log (wTrickModulus N : ℝ) := Real.log_nonneg hW1
    dsimp [E]; positivity
  · have hW1 : 1 ≤ wTrickModulus N := wTrickModulus_pos N
    have hdiv_le : ((wTrickModulus N).divisors.card : ℝ) ≤ (wTrickModulus N : ℝ) := by
      exact_mod_cast Nat.card_divisors_le_self (wTrickModulus N)
    have hlog_nn : 0 ≤ Real.log (wTrickModulus N : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr hW1)
    refine (hbound hW1 y hy).trans ?_
    dsimp [E]
    gcongr
  · have hW_cb :
        Tendsto (fun N : ℕ ↦ (wTrickModulus N : ℝ) ^ 3 / Real.log (N : ℝ)) atTop (𝓝 0) := by
      have h := (tendsto_wTrickModulus_div_log_rpow_zero (α := 1 / 3) (by norm_num)).pow 3
      simp only [zero_pow (by norm_num : 3 ≠ 0)] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 3] with N hN
      have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      rw [div_pow, ← Real.rpow_natCast ((Real.log (N : ℝ)) ^ (1 / 3 : ℝ)) 3,
        ← Real.rpow_mul hlog.le]
      norm_num
    have hmaj : Tendsto (fun N : ℕ ↦
        C * (3 * ((wTrickModulus N : ℝ) ^ 3 / Real.log (N : ℝ)))) atTop (𝓝 0) := by
      simpa using (hW_cb.const_mul 3).const_mul C
    refine squeeze_zero' ?_ ?_ hmaj
    · filter_upwards [eventually_ge_atTop 16] with N hN
      have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      have hW1 : (1 : ℝ) ≤ (wTrickModulus N : ℝ) := Nat.one_le_cast.mpr (wTrickModulus_pos N)
      have hφ : (0 : ℝ) < ((wTrickModulus N).totient : ℝ) :=
        Nat.cast_pos.mpr (totient_wTrickModulus_pos N)
      have hlogW : 0 ≤ Real.log (wTrickModulus N : ℝ) := Real.log_nonneg hW1
      dsimp [E]; positivity
    · filter_upwards [eventually_ge_atTop 16] with N hN
      have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      have hW1 : (1 : ℝ) ≤ (wTrickModulus N : ℝ) := Nat.one_le_cast.mpr (wTrickModulus_pos N)
      have hφ1 : (1 : ℝ) ≤ ((wTrickModulus N).totient : ℝ) :=
        Nat.one_le_cast.mpr (totient_wTrickModulus_pos N)
      have hlog_le : Real.log (wTrickModulus N : ℝ) ≤ (wTrickModulus N : ℝ) :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have hW2 : (wTrickModulus N : ℝ) ≤ (wTrickModulus N : ℝ) ^ 2 :=
        le_self_pow₀ hW1 (by omega)
      have hW3 : (wTrickModulus N : ℝ) ^ 2 ≤ (wTrickModulus N : ℝ) ^ 3 := by nlinarith
      have hnum : (wTrickModulus N : ℝ) * (1 + Real.log (wTrickModulus N : ℝ)) + 1 ≤
          3 * (wTrickModulus N : ℝ) ^ 2 := by nlinarith
      have hcW_ge : (wTrickModulus N : ℝ)⁻¹ ≤
          ((wTrickModulus N).totient : ℝ) / (wTrickModulus N : ℝ) := by
        rw [inv_eq_one_div]
        exact div_le_div_of_nonneg_right hφ1 (by linarith)
      dsimp [E]
      calc C * ((wTrickModulus N : ℝ) * (1 + Real.log (wTrickModulus N : ℝ)) + 1) /
              (((wTrickModulus N).totient : ℝ) / (wTrickModulus N : ℝ) * Real.log (N : ℝ))
          ≤ C * ((wTrickModulus N : ℝ) * (1 + Real.log (wTrickModulus N : ℝ)) + 1) /
              ((wTrickModulus N : ℝ)⁻¹ * Real.log (N : ℝ)) := by
            refine div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_right hcW_ge hlog.le)
        _ = C * (((wTrickModulus N : ℝ) * (1 + Real.log (wTrickModulus N : ℝ)) + 1) *
              (wTrickModulus N : ℝ)) / Real.log (N : ℝ) := by
            field_simp [show (wTrickModulus N : ℝ) ≠ 0 by linarith]
        _ ≤ C * (3 * (wTrickModulus N : ℝ) ^ 2 * (wTrickModulus N : ℝ)) / Real.log (N : ℝ) := by
            gcongr
        _ = C * (3 * ((wTrickModulus N : ℝ) ^ 3 / Real.log (N : ℝ))) := by ring

/-- Telescoping tail bound for $\sum_{B_0 < p \le R} (p - 1)^{-2} \le (B_0 - 1)^{-1}$. -/
private lemma sum_prime_gt_sq_sub_one_inv_le {B₀ R : ℕ} (hB₀ : 9 ≤ B₀) :
    (∑ p ∈ (Finset.Icc 1 R).filter (fun p ↦ p.Prime ∧ B₀ < p),
      ((p - 1 : ℕ) : ℝ)⁻¹ ^ 2) ≤ 1 / ((B₀ : ℝ) - 1) := by
  have hsub : (Finset.Icc 1 R).filter (fun p ↦ p.Prime ∧ B₀ < p) ⊆
      Finset.Icc (B₀ + 1) (max R (B₀ + 1)) := fun p hp ↦ by
    rcases Finset.mem_filter.mp hp with ⟨hI, _, hgt⟩
    rw [Finset.mem_Icc] at hI ⊢
    omega
  calc (∑ p ∈ (Finset.Icc 1 R).filter (fun p ↦ p.Prime ∧ B₀ < p),
          ((p - 1 : ℕ) : ℝ)⁻¹ ^ 2)
      ≤ ∑ n ∈ Finset.Icc (B₀ + 1) (max R (B₀ + 1)), ((n - 1 : ℕ) : ℝ)⁻¹ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
    _ ≤ ∑ n ∈ Finset.Icc (B₀ + 1) (max R (B₀ + 1)),
          ((((n - 2 : ℕ) : ℝ))⁻¹ - (((n - 1 : ℕ) : ℝ))⁻¹) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hn1 : B₀ + 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have h1 : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have h2 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hsub1 : ((n - 1 : ℕ) : ℝ) - ((n - 2 : ℕ) : ℝ) = 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        have hdiff : (((n - 2 : ℕ) : ℝ))⁻¹ - (((n - 1 : ℕ) : ℝ))⁻¹ =
            (((n - 2 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ))⁻¹ := by
          field_simp [h1.ne', h2.ne']
          linarith
        rw [hdiff, sq, ← mul_inv]
        exact inv_anti₀ (mul_pos h1 h2) (mul_le_mul_of_nonneg_right (by linarith) h2.le)
    _ ≤ 1 / ((B₀ : ℝ) - 1) := by
        set M := max R (B₀ + 1)
        have hM : B₀ + 1 ≤ M := le_max_right _ _
        have hshift :
            (∑ n ∈ Finset.Icc (B₀ + 1) M,
              ((((n - 2 : ℕ) : ℝ))⁻¹ - (((n - 1 : ℕ) : ℝ))⁻¹)) =
            ∑ k ∈ Finset.range (M - B₀),
              ((((B₀ - 1 + k : ℕ) : ℝ))⁻¹ - (((B₀ - 1 + (k + 1) : ℕ) : ℝ))⁻¹) := by
          refine Finset.sum_bij (fun n _ ↦ n - (B₀ + 1)) ?_ ?_ ?_ ?_
          · intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
          · intro a ha b hb hab
            rw [Finset.mem_Icc] at ha hb; omega
          · intro k hk
            rw [Finset.mem_range] at hk
            refine ⟨k + (B₀ + 1), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro n hn
            rw [Finset.mem_Icc] at hn
            have h1 : n - 2 = B₀ - 1 + (n - (B₀ + 1)) := by omega
            have h2 : n - 1 = B₀ - 1 + (n - (B₀ + 1) + 1) := by omega
            rw [h1, h2]
        rw [hshift, Finset.sum_range_sub' (fun k ↦ (((B₀ - 1 + k : ℕ) : ℝ))⁻¹) (M - B₀)]
        simp only [add_zero]
        have hcast : ((B₀ - 1 : ℕ) : ℝ) = (B₀ : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hcast, inv_eq_one_div]
        have hnn : (0 : ℝ) ≤ (((B₀ - 1 + (M - B₀) : ℕ) : ℝ))⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
        linarith

/-- Sum of `φ(u)⁻¹` over elements of `Nat.sqfreeCoprimeFinset W R` divisible by a prime `p`. -/
private lemma sum_sqfreeCoprimeFinset_filter_dvd_prime_le {W R p : ℕ} (hp : p.Prime) :
    (∑ u ∈ (Nat.sqfreeCoprimeFinset W R).filter (fun u ↦ p ∣ u), (u.totient : ℝ)⁻¹) ≤
      ((p - 1 : ℕ) : ℝ)⁻¹ * Nat.sqfreeTotientSum W (R : ℝ) := by
  have hS : Nat.sqfreeCoprimeFinset W ⌊(R : ℝ)⌋₊ = Nat.sqfreeCoprimeFinset W R := by
    rw [Nat.floor_natCast]
  have hsub : Nat.sqfreeCoprimeFinset (W * p) R ⊆ Nat.sqfreeCoprimeFinset W R := fun u hu ↦ by
    rcases Nat.mem_sqfreeCoprimeFinset_iff.mp hu with ⟨h1, h2, h3, h4⟩
    exact Nat.mem_sqfreeCoprimeFinset_iff.mpr ⟨h1, h2, h3, h4.coprime_dvd_right (dvd_mul_right W p)⟩
  have hsdiff : Nat.sqfreeCoprimeFinset W R \ Nat.sqfreeCoprimeFinset (W * p) R =
      (Nat.sqfreeCoprimeFinset W R).filter (fun u ↦ p ∣ u) := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_filter, Nat.mem_sqfreeCoprimeFinset_iff]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4⟩, hnot⟩
      refine ⟨⟨h1, h2, h3, h4⟩, ?_⟩
      by_contra hndvd
      exact hnot ⟨h1, h2, h3, h4.mul_right (hp.coprime_iff_not_dvd.mpr hndvd).symm⟩
    · rintro ⟨⟨h1, h2, h3, h4⟩, hdvd⟩
      refine ⟨⟨h1, h2, h3, h4⟩, fun ⟨_, _, _, hcop⟩ ↦ ?_⟩
      have hcopP : u.Coprime p := hcop.coprime_dvd_right (dvd_mul_left p W)
      exact hp.not_isUnit (Nat.isUnit_iff.mpr
        (Nat.eq_one_of_dvd_one (hcopP ▸ Nat.dvd_gcd hdvd dvd_rfl)))
  have hsum_eq :
      (∑ u ∈ (Nat.sqfreeCoprimeFinset W R).filter (fun u ↦ p ∣ u), (u.totient : ℝ)⁻¹) =
      Nat.sqfreeTotientSum W (R : ℝ) - Nat.sqfreeTotientSum (W * p) (R : ℝ) := by
    rw [Nat.sqfreeTotientSum_def, Nat.sqfreeTotientSum_def, Nat.floor_natCast,
      ← hsdiff, ← Finset.sum_sdiff hsub, add_sub_cancel_right]
  rw [hsum_eq]
  exact sqfreeTotientSum_sub_mul_prime_le hp (R : ℝ)

/-- Union bound for a nonnegative sum over a `Finset.biUnion`. -/
private lemma sum_biUnion_le_sum {α β : Type*} [DecidableEq β] {s : Finset α}
    {t : α → Finset β} {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    (∑ b ∈ s.biUnion t, f b) ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : (∑ b ∈ t a ∪ s.biUnion t, f b) ≤
        (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      have h1 := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have h2 : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ ↦ hf b
      linarith
    exact hunion.trans (by linarith)

/-- A finite product of pairwise coprime squarefree natural numbers is squarefree. -/
private lemma squarefree_prod_of_pairwise_coprime {ι : Type*}
    (s : Finset ι) (u : ι → ℕ)
    (hpair : Set.Pairwise (s : Set ι) fun i j ↦ (u i).Coprime (u j))
    (hsq : ∀ i ∈ s, Squarefree (u i)) :
    Squarefree (∏ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop : (u a).Coprime (∏ i ∈ s, u i) :=
      Nat.Coprime.prod_right fun i hi ↦
        hpair (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
    exact (Nat.squarefree_mul hcop).mpr ⟨hsq a (Finset.mem_insert_self a s),
      ih (hpair.mono fun x hx ↦ Finset.mem_insert_of_mem hx)
        (fun i hi ↦ hsq i (Finset.mem_insert_of_mem hi))⟩

/-- Bound on the product of inverse totients over tuples in `U_W(R)^k` whose product is not
squarefree (prime-collision bound). -/
theorem sum_piFinset_not_squarefree_prod_le {k B₀ W R : ℕ} (hB₀ : 9 ≤ B₀)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W) :
    (∑ u ∈ (Fintype.piFinset (fun _ : Fin k ↦ Nat.sqfreeCoprimeFinset W R)).filter
        (fun u ↦ ¬ Squarefree (∏ i, u i)),
      (∏ i : Fin k, ((u i).totient : ℝ))⁻¹) ≤
      ((k : ℝ) ^ 2 / ((B₀ : ℝ) - 1)) * (Nat.sqfreeTotientSum W (R : ℝ)) ^ k := by
  set U := Nat.sqfreeCoprimeFinset W R
  set S := Nat.sqfreeTotientSum W (R : ℝ)
  have hS_eq : (∑ u ∈ U, (u.totient : ℝ)⁻¹) = S := by
    dsimp [S, U]; rw [Nat.sqfreeTotientSum_def, Nat.floor_natCast]
  have hS_nn : 0 ≤ S := Nat.sqfreeTotientSum_nonneg W (R : ℝ)
  set P := (Finset.Icc 1 R).filter (fun p ↦ p.Prime ∧ B₀ < p)
  -- Every non-squarefree product of squarefree coprime-to-W numbers has two distinct coordinates
  -- sharing a prime p ∈ P.
  have hcov :
      (Fintype.piFinset (fun _ : Fin k ↦ U)).filter (fun u ↦ ¬ Squarefree (∏ i, u i)) ⊆
        (Finset.univ.offDiag).biUnion fun ij ↦
          P.biUnion fun p ↦
            (Fintype.piFinset (fun _ : Fin k ↦ U)).filter (fun u ↦ p ∣ u ij.1 ∧ p ∣ u ij.2) := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu_pi, hnsq⟩
    have hnot_pair : ¬ Pairwise (fun i j : Fin k ↦ (u i).Coprime (u j)) := by
      intro hpair
      apply hnsq
      exact squarefree_prod_of_pairwise_coprime Finset.univ u
        (fun i _ j _ hij ↦ hpair hij)
        (fun i _ ↦ (Nat.mem_sqfreeCoprimeFinset_iff.mp (Fintype.mem_piFinset.mp hu_pi i)).2.2.1)
    unfold Pairwise at hnot_pair
    push Not at hnot_pair
    rcases hnot_pair with ⟨i, j, hij, hncop⟩
    have hgcd_gt : 1 < Nat.gcd (u i) (u j) := by
      have hi1 := (Nat.mem_sqfreeCoprimeFinset_iff.mp (Fintype.mem_piFinset.mp hu_pi i)).1
      have hg_pos : 0 < Nat.gcd (u i) (u j) := Nat.gcd_pos_of_pos_left _ hi1
      omega
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hgcd_gt.ne'
    have hpi : p ∣ u i := hpdvd.trans (Nat.gcd_dvd_left _ _)
    have hpj : p ∣ u j := hpdvd.trans (Nat.gcd_dvd_right _ _)
    have hui := Nat.mem_sqfreeCoprimeFinset_iff.mp (Fintype.mem_piFinset.mp hu_pi i)
    have hp_le : p ≤ R := (Nat.le_of_dvd hui.1 hpi).trans hui.2.1
    have hp_gt : B₀ < p := by
      by_contra hle
      push Not at hle
      have hpW : p ∣ W := hW_primes p hp hle
      exact hp.not_isUnit (Nat.isUnit_iff.mpr
        (Nat.eq_one_of_dvd_one (hui.2.2.2 ▸ Nat.dvd_gcd hpi hpW)))
    refine Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_offDiag.mpr
      ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hp_le⟩, hp, hp_gt⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨hu_pi, hpi, hpj⟩
  -- Bound the sum for a fixed pair (i, j) with i ≠ j and prime p ∈ P
  have hpair_bd : ∀ ij ∈ (Finset.univ : Finset (Fin k)).offDiag, ∀ p ∈ P,
      (∑ u ∈ (Fintype.piFinset (fun _ : Fin k ↦ U)).filter (fun u ↦ p ∣ u ij.1 ∧ p ∣ u ij.2),
        (∏ l : Fin k, ((u l).totient : ℝ))⁻¹) ≤
        ((p - 1 : ℕ) : ℝ)⁻¹ ^ 2 * S ^ k := by
    intro ⟨i, j⟩ hij p hp
    have hne : i ≠ j := (Finset.mem_offDiag.mp hij).2.2
    have hprime : p.Prime := (Finset.mem_filter.mp hp).2.1
    let box : Fin k → Finset ℕ := fun l ↦
      if l = i ∨ l = j then U.filter (fun x ↦ p ∣ x) else U
    have hfilt_eq :
        (Fintype.piFinset (fun _ : Fin k ↦ U)).filter (fun u ↦ p ∣ u i ∧ p ∣ u j) =
        Fintype.piFinset box := by
      ext u
      simp only [Finset.mem_filter, Fintype.mem_piFinset, box]
      constructor
      · rintro ⟨hu, hpi, hpj⟩ l
        split_ifs with hl
        · rcases hl with hli | hlj
          · rw [hli]; exact Finset.mem_filter.mpr ⟨hu i, hpi⟩
          · rw [hlj]; exact Finset.mem_filter.mpr ⟨hu j, hpj⟩
        · exact hu l
      · intro hu
        have hi' := hu i
        have hj' := hu j
        simp only [true_or, or_true, ↓reduceIte, Finset.mem_filter] at hi' hj'
        refine ⟨fun l ↦ ?_, hi'.2, hj'.2⟩
        have hl := hu l
        split_ifs at hl
        · exact (Finset.mem_filter.mp hl).1
        · exact hl
    rw [hfilt_eq]
    have hprod_sum :
        (∑ u ∈ Fintype.piFinset box, (∏ l : Fin k, ((u l).totient : ℝ))⁻¹) =
        ∏ l : Fin k, ∑ x ∈ box l, (x.totient : ℝ)⁻¹ := by
      simp_rw [← Finset.prod_inv_distrib]
      exact (Finset.prod_univ_sum (t := box) (f := fun _ x ↦ (x.totient : ℝ)⁻¹)).symm
    rw [hprod_sum]
    have hfac : ∀ l : Fin k,
        (∑ x ∈ box l, (x.totient : ℝ)⁻¹) ≤
          (if l = i ∨ l = j then ((p - 1 : ℕ) : ℝ)⁻¹ else 1) * S := by
      intro l
      dsimp only [box]
      split_ifs
      · exact sum_sqfreeCoprimeFinset_filter_dvd_prime_le hprime
      · rw [one_mul, hS_eq]
    calc (∏ l : Fin k, ∑ x ∈ box l, (x.totient : ℝ)⁻¹)
        ≤ ∏ l : Fin k, ((if l = i ∨ l = j then ((p - 1 : ℕ) : ℝ)⁻¹ else 1) * S) := by
          gcongr with l _
          exact hfac l
      _ = (∏ l : Fin k, (if l = i ∨ l = j then ((p - 1 : ℕ) : ℝ)⁻¹ else 1)) * S ^ k := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = ((p - 1 : ℕ) : ℝ)⁻¹ ^ 2 * S ^ k := by
          congr 1
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
          have hcard : (Finset.univ.filter (fun l : Fin k ↦ l = i ∨ l = j)).card = 2 := by
            have heq : Finset.univ.filter (fun l : Fin k ↦ l = i ∨ l = j) = {i, j} := by
              ext l; simp
            rw [heq, Finset.card_pair hne]
          rw [hcard]
  -- Combine via union bound
  calc (∑ u ∈ (Fintype.piFinset (fun _ : Fin k ↦ U)).filter (fun u ↦ ¬ Squarefree (∏ i, u i)),
          (∏ l : Fin k, ((u l).totient : ℝ))⁻¹)
      ≤ ∑ u ∈ (Finset.univ.offDiag).biUnion (fun ij ↦ P.biUnion fun p ↦
            (Fintype.piFinset (fun _ : Fin k ↦ U)).filter (fun u ↦ p ∣ u ij.1 ∧ p ∣ u ij.2)),
          (∏ l : Fin k, ((u l).totient : ℝ))⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ by positivity
    _ ≤ ∑ ij ∈ (Finset.univ : Finset (Fin k)).offDiag,
          ∑ p ∈ P,
            ∑ u ∈ (Fintype.piFinset (fun _ : Fin k ↦ U)).filter (fun u ↦ p ∣ u ij.1 ∧ p ∣ u ij.2),
              (∏ l : Fin k, ((u l).totient : ℝ))⁻¹ :=
        (sum_biUnion_le_sum fun _ ↦ by positivity).trans
          (Finset.sum_le_sum fun _ _ ↦ sum_biUnion_le_sum fun _ ↦ by positivity)
    _ ≤ ∑ ij ∈ (Finset.univ : Finset (Fin k)).offDiag,
          ∑ p ∈ P, ((p - 1 : ℕ) : ℝ)⁻¹ ^ 2 * S ^ k :=
        Finset.sum_le_sum fun ij hij ↦ Finset.sum_le_sum fun p hp ↦ hpair_bd ij hij p hp
    _ = ((Finset.univ : Finset (Fin k)).offDiag.card : ℝ) *
          (∑ p ∈ P, ((p - 1 : ℕ) : ℝ)⁻¹ ^ 2) * S ^ k := by
        simp_rw [← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((k : ℝ) ^ 2) * (1 / ((B₀ : ℝ) - 1)) * S ^ k := by
        have hcard_le : ((Finset.univ : Finset (Fin k)).offDiag.card : ℝ) ≤ (k : ℝ) ^ 2 := by
          have h1 : (Finset.univ : Finset (Fin k)).offDiag.card ≤ k * k := by
            rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
            exact Nat.sub_le _ _
          exact_mod_cast (by rw [sq]; exact h1 :
            (Finset.univ : Finset (Fin k)).offDiag.card ≤ k ^ 2)
        have htail : (∑ p ∈ P, ((p - 1 : ℕ) : ℝ)⁻¹ ^ 2) ≤ 1 / ((B₀ : ℝ) - 1) :=
          sum_prime_gt_sq_sub_one_inv_le hB₀
        have hsum_nn : 0 ≤ ∑ p ∈ P, ((p - 1 : ℕ) : ℝ)⁻¹ ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hcard_le htail hsum_nn (sq_nonneg _)) (pow_nonneg hS_nn k)
    _ = ((k : ℝ) ^ 2 / ((B₀ : ℝ) - 1)) * S ^ k := by ring

/-- Outer-sum prime-collision bound for the inner `r₀`-sum:
`∑_{u' ∈ U_W(R)^d} (∏ φ(u' i))⁻¹ ∑_{p ∣ ∏ u' i} (p - 1)⁻¹ ≤ (d / (B₀ - 1)) * S_W(R)^d`. -/
private lemma sum_piFinset_inner_prime_collision_le {d B₀ W R : ℕ} (hB₀ : 9 ≤ B₀)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W) :
    (∑ u' ∈ Fintype.piFinset (fun _ : Fin d ↦ Nat.sqfreeCoprimeFinset W R),
      (∏ i : Fin d, ((u' i).totient : ℝ))⁻¹ *
        (∑ p ∈ (∏ i : Fin d, u' i).primeFactors, ((p - 1 : ℕ) : ℝ)⁻¹)) ≤
      ((d : ℝ) / ((B₀ : ℝ) - 1)) * (Nat.sqfreeTotientSum W (R : ℝ)) ^ d := by
  set U := Nat.sqfreeCoprimeFinset W R
  set S := Nat.sqfreeTotientSum W (R : ℝ)
  have hS_eq : (∑ u ∈ U, (u.totient : ℝ)⁻¹) = S := by
    dsimp [S, U]; rw [Nat.sqfreeTotientSum_def, Nat.floor_natCast]
  have hS_nn : 0 ≤ S := Nat.sqfreeTotientSum_nonneg W (R : ℝ)
  set P := (Finset.Icc 1 R).filter (fun p ↦ p.Prime ∧ B₀ < p)
  have hinner : ∀ u' ∈ Fintype.piFinset (fun _ : Fin d ↦ U),
      (∑ p ∈ (∏ i : Fin d, u' i).primeFactors, ((p - 1 : ℕ) : ℝ)⁻¹) ≤
        ∑ j : Fin d, ∑ p ∈ P, if p ∣ u' j then ((p - 1 : ℕ) : ℝ)⁻¹ else 0 := by
    intro u' hu'
    have hpf_sub : (∏ i : Fin d, u' i).primeFactors ⊆ P := fun p hp ↦ by
      rcases Nat.mem_primeFactors.mp hp with ⟨hprime, hpdvd, _⟩
      obtain ⟨j, _, hpdvd_j⟩ := hprime.prime.exists_mem_finset_dvd hpdvd
      have huj := Nat.mem_sqfreeCoprimeFinset_iff.mp (Fintype.mem_piFinset.mp hu' j)
      have hp_le : p ≤ R := (Nat.le_of_dvd huj.1 hpdvd_j).trans huj.2.1
      have hp_gt : B₀ < p := by
        by_contra hle
        push Not at hle
        have hpW : p ∣ W := hW_primes p hprime hle
        exact hprime.not_isUnit (Nat.isUnit_iff.mpr
          (Nat.eq_one_of_dvd_one (huj.2.2.2 ▸ Nat.dvd_gcd hpdvd_j hpW)))
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprime.one_le, hp_le⟩, hprime, hp_gt⟩
    calc (∑ p ∈ (∏ i : Fin d, u' i).primeFactors, ((p - 1 : ℕ) : ℝ)⁻¹)
        = ∑ p ∈ P, if p ∈ (∏ i : Fin d, u' i).primeFactors then ((p - 1 : ℕ) : ℝ)⁻¹ else 0 := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hpf_sub]
      _ ≤ ∑ p ∈ P, ∑ j : Fin d, if p ∣ u' j then ((p - 1 : ℕ) : ℝ)⁻¹ else 0 := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          split_ifs with hmem
          · rcases Nat.mem_primeFactors.mp hmem with ⟨hprime, hpdvd, _⟩
            obtain ⟨j, _, hpdvd_j⟩ := hprime.prime.exists_mem_finset_dvd hpdvd
            calc ((p - 1 : ℕ) : ℝ)⁻¹
                = (if p ∣ u' j then ((p - 1 : ℕ) : ℝ)⁻¹ else 0) := by
                  simp only [hpdvd_j, ↓reduceIte]
              _ ≤ ∑ l : Fin d, if p ∣ u' l then ((p - 1 : ℕ) : ℝ)⁻¹ else 0 :=
                  Finset.single_le_sum
                    (f := fun l : Fin d ↦ if p ∣ u' l then ((p - 1 : ℕ) : ℝ)⁻¹ else 0)
                    (fun l _ ↦ by split_ifs <;> positivity) (Finset.mem_univ j)
          · exact Finset.sum_nonneg fun l _ ↦ by split_ifs <;> positivity
      _ = ∑ j : Fin d, ∑ p ∈ P, if p ∣ u' j then ((p - 1 : ℕ) : ℝ)⁻¹ else 0 :=
          Finset.sum_comm
  have hterm_bd : ∀ j : Fin d, ∀ p ∈ P,
      (∑ u' ∈ (Fintype.piFinset (fun _ : Fin d ↦ U)).filter (fun u' ↦ p ∣ u' j),
        (∏ i : Fin d, ((u' i).totient : ℝ))⁻¹) ≤
        ((p - 1 : ℕ) : ℝ)⁻¹ * S ^ d := by
    intro j p hp
    have hprime : p.Prime := (Finset.mem_filter.mp hp).2.1
    let box : Fin d → Finset ℕ := fun l ↦ if l = j then U.filter (fun x ↦ p ∣ x) else U
    have hfilt_eq :
        (Fintype.piFinset (fun _ : Fin d ↦ U)).filter (fun u' ↦ p ∣ u' j) =
        Fintype.piFinset box := by
      ext u'
      simp only [Finset.mem_filter, Fintype.mem_piFinset, box]
      constructor
      · rintro ⟨hu', hpj⟩ l
        split_ifs with hl
        · subst hl; exact Finset.mem_filter.mpr ⟨hu' l, hpj⟩
        · exact hu' l
      · intro hu'
        have hj' := hu' j
        simp only [↓reduceIte, Finset.mem_filter] at hj'
        refine ⟨fun l ↦ ?_, hj'.2⟩
        have hl := hu' l
        split_ifs at hl
        · exact (Finset.mem_filter.mp hl).1
        · exact hl
    rw [hfilt_eq]
    have hprod_sum :
        (∑ u' ∈ Fintype.piFinset box, (∏ i : Fin d, ((u' i).totient : ℝ))⁻¹) =
        ∏ l : Fin d, ∑ x ∈ box l, (x.totient : ℝ)⁻¹ := by
      simp_rw [← Finset.prod_inv_distrib]
      exact (Finset.prod_univ_sum (t := box) (f := fun _ x ↦ (x.totient : ℝ)⁻¹)).symm
    rw [hprod_sum]
    have hfac : ∀ l : Fin d,
        (∑ x ∈ box l, (x.totient : ℝ)⁻¹) ≤
          (if l = j then ((p - 1 : ℕ) : ℝ)⁻¹ else 1) * S := by
      intro l
      dsimp only [box]
      split_ifs
      · exact sum_sqfreeCoprimeFinset_filter_dvd_prime_le hprime
      · rw [one_mul, hS_eq]
    calc (∏ l : Fin d, ∑ x ∈ box l, (x.totient : ℝ)⁻¹)
        ≤ ∏ l : Fin d, ((if l = j then ((p - 1 : ℕ) : ℝ)⁻¹ else 1) * S) := by
          gcongr with l _
          exact hfac l
      _ = (∏ l : Fin d, (if l = j then ((p - 1 : ℕ) : ℝ)⁻¹ else 1)) * S ^ d := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = ((p - 1 : ℕ) : ℝ)⁻¹ * S ^ d := by
          simp only [Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
  calc (∑ u' ∈ Fintype.piFinset (fun _ : Fin d ↦ U),
          (∏ i : Fin d, ((u' i).totient : ℝ))⁻¹ *
            (∑ p ∈ (∏ i : Fin d, u' i).primeFactors, ((p - 1 : ℕ) : ℝ)⁻¹))
      ≤ ∑ u' ∈ Fintype.piFinset (fun _ : Fin d ↦ U),
          (∏ i : Fin d, ((u' i).totient : ℝ))⁻¹ *
            (∑ j : Fin d, ∑ p ∈ P, if p ∣ u' j then ((p - 1 : ℕ) : ℝ)⁻¹ else 0) :=
        Finset.sum_le_sum fun u' hu' ↦
          mul_le_mul_of_nonneg_left (hinner u' hu') (by positivity)
    _ = ∑ j : Fin d, ∑ p ∈ P, ((p - 1 : ℕ) : ℝ)⁻¹ *
          (∑ u' ∈ (Fintype.piFinset (fun _ : Fin d ↦ U)).filter (fun u' ↦ p ∣ u' j),
            (∏ i : Fin d, ((u' i).totient : ℝ))⁻¹) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun u' _ ↦ ?_
        split_ifs <;> ring
    _ ≤ ∑ j : Fin d, ∑ p ∈ P, ((p - 1 : ℕ) : ℝ)⁻¹ * (((p - 1 : ℕ) : ℝ)⁻¹ * S ^ d) :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun p hp ↦
          mul_le_mul_of_nonneg_left (hterm_bd j p hp) (by positivity)
    _ = (d : ℝ) * (∑ p ∈ P, ((p - 1 : ℕ) : ℝ)⁻¹ ^ 2) * S ^ d := by
        simp_rw [← mul_assoc, ← sq, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (d : ℝ) * (1 / ((B₀ : ℝ) - 1)) * S ^ d := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (sum_prime_gt_sq_sub_one_inv_le hB₀) (Nat.cast_nonneg d))
          (pow_nonneg hS_nn d)
    _ = ((d : ℝ) / ((B₀ : ℝ) - 1)) * S ^ d := by ring

/-- Change-of-variables identity identifying the shifted fiber integral
$\int_0^1 F(u_1, \dots, 2\xi/\theta' + t, \dots, u_k)\,dt$ with
$\frac{\theta' - 2\xi}{\theta'} B_{m,\xi}(u_{\widehat m})$ for $0 \le \xi \le \theta'/2$. -/
theorem integral_shift_eq_mul_fiberB {d : ℕ} (m : Fin (d + 1)) {θ' ξ : ℝ}
    (hθ' : 0 < θ') (hξ₀ : 0 ≤ ξ) (hξ₁ : ξ ≤ θ' / 2)
    {F : (Fin (d + 1) → ℝ) → ℝ} (hF_cont : Continuous F)
    (hF_supp : ∀ u, u ∉ simplexRk (d + 1) → F u = 0) (v : Fin d → ℝ) :
    (∫ t in (0 : ℝ)..1, F (m.insertNth (2 * ξ / θ' + t) v)) =
      ((θ' - 2 * ξ) / θ') * fiberB m θ' ξ F (fun j ↦ v ((equivFinPred m).symm j)) := by
  have hvanish : ∀ t : ℝ, 1 < 2 * ξ / θ' + t → F (m.insertNth (2 * ξ / θ' + t) v) = 0 := by
    intro t ht
    apply hF_supp
    intro hmem
    have hmem' := (mem_simplexRk_iff).mp hmem
    have hle : (m.insertNth (α := fun _ ↦ ℝ) (2 * ξ / θ' + t) v) m ≤
        ∑ i, m.insertNth (α := fun _ ↦ ℝ) (2 * ξ / θ' + t) v i :=
      Finset.single_le_sum (fun i _ ↦ hmem'.1 i) (Finset.mem_univ m)
    rw [Fin.insertNth_apply_same] at hle
    linarith [hmem'.2]
  set c : ℝ := (θ' - 2 * ξ) / θ'
  have hc_nn : 0 ≤ c := div_nonneg (by linarith) hθ'.le
  have hc_le : c ≤ 1 := (div_le_one hθ').mpr (by linarith)
  have hcont : Continuous (fun t : ℝ ↦ F (m.insertNth (2 * ξ / θ' + t) v)) :=
    hF_cont.comp (continuous_pi fun i ↦ by
      by_cases hi : i = m
      · subst hi; simp only [Fin.insertNth_apply_same]; exact continuous_const.add continuous_id
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        simp only [Fin.insertNth_apply_succAbove]; exact continuous_const)
  have hzero_tail : (∫ t in c..1, F (m.insertNth (2 * ξ / θ' + t) v)) = 0 := by
    rw [intervalIntegral.integral_of_le hc_le]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    apply hvanish
    have hc_add : 2 * ξ / θ' + c = 1 := by dsimp [c]; field_simp [hθ'.ne']; ring
    linarith [ht.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 c) (hcont.intervalIntegrable c 1), hzero_tail, add_zero]
  rw [fiberB_comp_equivFinPred m θ' ξ hF_supp]
  by_cases hc0 : c = 0
  · simp [hc0]
  · have hmul := intervalIntegral.mul_integral_comp_mul_left (a := (0 : ℝ)) (b := (1 : ℝ))
      (f := fun t : ℝ ↦ F (m.insertNth (2 * ξ / θ' + t) v)) c
    simpa [mul_zero, mul_one, c] using hmul.symm

/-! ### 2. Unified quantitative $S_2$ bilinear-form-to-integral approximation -/

/-- Exact restriction of a sum over `U_W(⌈R_real⌉₊)` to `U_W(⌊R_real⌋₊)` when the summand vanishes
outside `r < ⌈R_real⌉₊`. -/
theorem sum_sqfreeCoprimeFinset_ceil_eq_floor {W : ℕ} {R_real : ℝ} (_hR : 1 < R_real)
    {f : ℕ → ℝ} (hf : ∀ u, ⌈R_real⌉₊ ≤ u → f u = 0) :
    (∑ u ∈ Nat.sqfreeCoprimeFinset W ⌈R_real⌉₊, f u) =
      ∑ u ∈ Nat.sqfreeCoprimeFinset W ⌊R_real⌋₊, f u := by
  have hsub : Nat.sqfreeCoprimeFinset W ⌊R_real⌋₊ ⊆ Nat.sqfreeCoprimeFinset W ⌈R_real⌉₊ := by
    intro u hu
    rcases Nat.mem_sqfreeCoprimeFinset_iff.mp hu with ⟨h1, h2, h3, h4⟩
    exact Nat.mem_sqfreeCoprimeFinset_iff.mpr
      ⟨h1, h2.trans (Nat.floor_le_ceil R_real), h3, h4⟩
  refine (Finset.sum_subset hsub fun u hu hnot ↦ ?_).symm
  apply hf
  rcases Nat.mem_sqfreeCoprimeFinset_iff.mp hu with ⟨h1, h2, h3, h4⟩
  have hgt : ⌊R_real⌋₊ < u := by
    by_contra hle
    exact hnot (Nat.mem_sqfreeCoprimeFinset_iff.mpr ⟨h1, by omega, h3, h4⟩)
  have hlt : R_real < (u : ℝ) := (Nat.lt_floor_add_one R_real).trans_le (by exact_mod_cast hgt)
  have hceil : ⌈R_real⌉₊ ≤ u := Nat.ceil_le.mpr hlt.le
  exact hceil

/-- Exact restriction of a product-box sum over `U_W(⌈R_real⌉₊)^d` to `U_W(⌊R_real⌋₊)^d` when the
summand vanishes whenever some coordinate is `≥ ⌈R_real⌉₊`. -/
theorem sum_piFinset_ceil_eq_floor {d W : ℕ} {R_real : ℝ} (_hR : 1 < R_real)
    {f : (Fin d → ℕ) → ℝ} (hf : ∀ u, (∃ i, ⌈R_real⌉₊ ≤ u i) → f u = 0) :
    (∑ u ∈ Fintype.piFinset (fun _ : Fin d ↦ Nat.sqfreeCoprimeFinset W ⌈R_real⌉₊), f u) =
      ∑ u ∈ Fintype.piFinset (fun _ : Fin d ↦ Nat.sqfreeCoprimeFinset W ⌊R_real⌋₊), f u := by
  have hsub :
      Fintype.piFinset (fun _ : Fin d ↦ Nat.sqfreeCoprimeFinset W ⌊R_real⌋₊) ⊆
      Fintype.piFinset (fun _ : Fin d ↦ Nat.sqfreeCoprimeFinset W ⌈R_real⌉₊) := by
    intro u hu
    refine Fintype.mem_piFinset.mpr fun i ↦ ?_
    rcases Nat.mem_sqfreeCoprimeFinset_iff.mp (Fintype.mem_piFinset.mp hu i) with ⟨h1, h2, h3, h4⟩
    exact Nat.mem_sqfreeCoprimeFinset_iff.mpr
      ⟨h1, h2.trans (Nat.floor_le_ceil R_real), h3, h4⟩
  refine (Finset.sum_subset hsub fun u hu hnot ↦ ?_).symm
  apply hf
  by_contra hall
  push Not at hall
  apply hnot
  refine Fintype.mem_piFinset.mpr fun i ↦ ?_
  rcases Nat.mem_sqfreeCoprimeFinset_iff.mp (Fintype.mem_piFinset.mp hu i) with ⟨h1, _, h3, h4⟩
  have hlt : (u i : ℝ) < R_real := by
    have hlt_c : u i < ⌈R_real⌉₊ := hall i
    by_contra hge
    push Not at hge
    exact (Nat.ceil_le.mpr hge).not_gt hlt_c
  exact Nat.mem_sqfreeCoprimeFinset_iff.mpr ⟨h1, Nat.le_floor hlt.le, h3, h4⟩

/-- Unified quantitative approximation of the $S_2$ cross-coprime bilinear form by the
$d$-dimensional integral of the product of 1D fiber integrals. Applies uniformly to $S_{2,A}$,
$S_{2,AB}$, and $S_{2,B}$. -/
theorem abs_selbergS2BilinForm_sub_integral_le {d : ℕ} (hd : 1 ≤ d) :
    ∃ C_diag : ℝ, 0 < C_diag ∧
      ∀ {B₀ W m₁ : ℕ}, 9 ≤ B₀ → 2 ≤ W → 1 ≤ m₁ →
        (∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W) →
        ∀ {R_real c E M_y M_g L_g L_G η_pert : ℝ},
          1 < R_real → 0 ≤ c → 0 ≤ E → 0 ≤ M_y → 0 ≤ M_g → 0 ≤ L_g → 0 ≤ L_G → 0 ≤ η_pert →
          M_g ≤ M_y →
          (∀ y : ℝ, 1 ≤ y → y ≤ R_real → |Nat.sqfreeTotientSum W y - c * Real.log y| ≤ E) →
          ∀ {y₁ y₂ : (Fin (d + 1) → ℕ) → ℝ}
            {g₁ g₂ : (Fin d → ℝ) → ℝ → ℝ}
            (m : Fin (d + 1)),
            (∀ r, y₁ r ≠ 0 → (∏ i, r i) < ⌈R_real⌉₊ ∧ Squarefree (∏ i, r i) ∧
              (∏ i, r i).Coprime W) →
            (∀ r, y₂ r ≠ 0 → (∏ i, r i) < ⌈R_real⌉₊ ∧ Squarefree (∏ i, r i) ∧
              (∏ i, r i).Coprime W) →
            (∀ r, |y₁ r| ≤ M_y) → (∀ r, |y₂ r| ≤ M_y) →
            (∀ v ∈ unitCube d, ∀ t ∈ Set.Icc (0 : ℝ) 1, |g₁ v t| ≤ M_g) →
            (∀ v ∈ unitCube d, ∀ t ∈ Set.Icc (0 : ℝ) 1, |g₂ v t| ≤ M_g) →
            (∀ v ∈ unitCube d, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
              |g₁ v s - g₁ v t| ≤ L_g * |s - t|) →
            (∀ v ∈ unitCube d, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
              |g₂ v s - g₂ v t| ≤ L_g * |s - t|) →
            (∀ v ∈ unitCube d, |∫ t in (0 : ℝ)..1, g₁ v t| ≤ M_g) →
            (∀ v ∈ unitCube d, |∫ t in (0 : ℝ)..1, g₂ v t| ≤ M_g) →
            (∀ v₁ ∈ unitCube d, ∀ v₂ ∈ unitCube d,
              |(∫ t in (0 : ℝ)..1, g₁ v₁ t) - (∫ t in (0 : ℝ)..1, g₁ v₂ t)| ≤ L_G * ‖v₁ - v₂‖) →
            (∀ v₁ ∈ unitCube d, ∀ v₂ ∈ unitCube d,
              |(∫ t in (0 : ℝ)..1, g₂ v₁ t) - (∫ t in (0 : ℝ)..1, g₂ v₂ t)| ≤ L_G * ‖v₁ - v₂‖) →
            (∀ u' ∈ Fintype.piFinset (fun _ : Fin d ↦ Nat.sqfreeCoprimeFinset W ⌊R_real⌋₊),
              Squarefree (∏ j : Fin d, u' j) →
              ∀ r₀ ∈ Nat.sqfreeCoprimeFinset W ⌊R_real⌋₊, r₀.Coprime (∏ j : Fin d, u' j) →
              |y₁ (m.insertNth r₀ u') -
                g₁ (fun j ↦ Real.log (u' j : ℝ) / Real.log R_real)
                  (Real.log (r₀ : ℝ) / Real.log R_real)| ≤ η_pert ∧
              |y₂ (m.insertNth r₀ u') -
                g₂ (fun j ↦ Real.log (u' j : ℝ) / Real.log R_real)
                  (Real.log (r₀ : ℝ) / Real.log R_real)| ≤ η_pert) →
            |(∑ v₁' ∈ Nat.selbergSupportFinset d W ⌈R_real⌉₊,
                ∑ v₂' ∈ Nat.selbergSupportFinset d W ⌈R_real⌉₊,
                  if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
                    Nat.selbergTupleLambda W ⌈R_real⌉₊ y₁ (m.insertNth 1 v₁') *
                      Nat.selbergTupleLambda W ⌈R_real⌉₊ y₂ (m.insertNth 1 v₂') /
                      ∏ i : Fin d, ((Nat.lcm (v₁' i) (v₂' i)).totient : ℝ)
                  else 0) -
              (c * Real.log R_real) ^ (d + 2) *
                (∫ v in unitCube d,
                  (∫ t in (0 : ℝ)..1, g₁ v t) * (∫ t in (0 : ℝ)..1, g₂ v t))| ≤
              C_diag * M_y ^ 2 / ((B₀ : ℝ) - 1) *
                (Nat.sqfreeTotientSum W (⌈R_real⌉₊ : ℝ)) ^ (d + 2) +
              (2 * (d : ℝ) ^ 2 + 4 * (d : ℝ)) * M_y ^ 2 / ((B₀ : ℝ) - 1) *
                (Nat.sqfreeTotientSum W R_real) ^ (d + 2) +
              2 * M_y * η_pert * (Nat.sqfreeTotientSum W R_real) ^ (d + 2) +
              2 * M_g * (Nat.sqfreeTotientSum W R_real) ^ d *
                (Nat.sqfreeTotientSum W R_real + c * Real.log R_real) *
                ((L_g / (m₁ : ℝ)) * (Nat.sqfreeTotientSum W R_real + c * Real.log R_real) +
                  2 * (m₁ : ℝ) * M_g * E) +
              (c * Real.log R_real) ^ 2 * (d : ℝ) *
                (max (Nat.sqfreeTotientSum W R_real) (c * Real.log R_real)) ^ (d - 1) *
                ((2 * M_g * L_G / (m₁ : ℝ)) *
                    (Nat.sqfreeTotientSum W R_real + c * Real.log R_real) +
                  2 * (m₁ : ℝ) * M_g ^ 2 * E) := by
  obtain ⟨C₂, hC₂, hdiag⟩ := abs_selbergS2BilinForm_sub_diag_le hd
  refine ⟨C₂, hC₂, fun {B₀ W m₁} hB₀ hW2 hm₁ hW_primes {R_real c E M_y M_g L_g L_G η_pert}
      hR1 hc hE hMy hMg hLg hLG hη hMgMy hS {y₁ y₂ g₁ g₂} m
      hy₁_supp hy₂_supp hy₁_bd hy₂_bd hg₁_bd hg₂_bd hg₁_lip hg₂_lip
      hG₁_bd hG₂_bd hG₁_lip hG₂_lip hpert ↦ ?_⟩
  set R : ℕ := ⌈R_real⌉₊
  have hR_pos : 1 ≤ R := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hlogR : 0 < Real.log R_real := Real.log_pos hR1
  set U := Nat.sqfreeCoprimeFinset W ⌊R_real⌋₊
  set SW := Nat.sqfreeTotientSum W R_real
  have hSW_nn : 0 ≤ SW := Nat.sqfreeTotientSum_nonneg W R_real
  have hSW_eq : (∑ u ∈ U, (u.totient : ℝ)⁻¹) = SW := by
    dsimp [SW, U]; rw [Nat.sqfreeTotientSum_def]
  have hSW_floor : Nat.sqfreeTotientSum W (⌊R_real⌋₊ : ℝ) = SW := by
    dsimp [SW]; rw [Nat.sqfreeTotientSum_def, Nat.sqfreeTotientSum_def, Nat.floor_natCast]
  have hprod_SW :
      (∑ u' ∈ Fintype.piFinset (fun _ : Fin d ↦ U),
        (1 / ∏ i : Fin d, ((u' i).totient : ℝ))) = SW ^ d := by
    simp_rw [one_div, ← Finset.prod_inv_distrib]
    rw [← Finset.prod_univ_sum (t := fun _ : Fin d ↦ U) (f := fun _ x ↦ (x.totient : ℝ)⁻¹),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, hSW_eq]
  -- Step 1: Diagonalization
  have hstep1 := hdiag hB₀ hW2 hR_pos hW_primes hMy hMy hy₁_supp hy₂_supp hy₁_bd hy₂_bd m
  -- Step 2: Restrict diagonal sum from ⌈R_real⌉₊ to ⌊R_real⌋₊ (exact equality)
  have hY_eq_floor :
      (∑ u' ∈ Fintype.piFinset (fun _ : Fin d ↦ Nat.sqfreeCoprimeFinset W R),
        (1 / ∏ i : Fin d, ((u' i).totient : ℝ)) *
          (∑ r₀ ∈ Nat.sqfreeCoprimeFinset W R, y₁ (m.insertNth r₀ u') / (r₀.totient : ℝ)) *
          (∑ r₀ ∈ Nat.sqfreeCoprimeFinset W R, y₂ (m.insertNth r₀ u') / (r₀.totient : ℝ))) =
      ∑ u' ∈ Fintype.piFinset (fun _ : Fin d ↦ U),
        (1 / ∏ i : Fin d, ((u' i).totient : ℝ)) *
          (∑ r₀ ∈ U, y₁ (m.insertNth r₀ u') / (r₀.totient : ℝ)) *
          (∑ r₀ ∈ U, y₂ (m.insertNth r₀ u') / (r₀.totient : ℝ)) := by
    rw [sum_piFinset_ceil_eq_floor hR1]
    · refine Finset.sum_congr rfl fun u' hu' ↦ ?_
      have hu'_pos : ∀ j : Fin d, 1 ≤ u' j := fun j ↦
        (Nat.mem_sqfreeCoprimeFinset_iff.mp (Fintype.mem_piFinset.mp hu' j)).1
      have hr₁ : (∑ r₀ ∈ Nat.sqfreeCoprimeFinset W R, y₁ (m.insertNth r₀ u') / (r₀.totient : ℝ)) =
          ∑ r₀ ∈ U, y₁ (m.insertNth r₀ u') / (r₀.totient : ℝ) := by
        refine sum_sqfreeCoprimeFinset_ceil_eq_floor hR1 fun r₀ hr₀ ↦ ?_
        have hy0 : y₁ (m.insertNth r₀ u') = 0 := by
          by_contra hne
          have hlt := (hy₁_supp _ hne).1
          rw [prod_insertNth] at hlt
          have h1 : 1 ≤ ∏ j : Fin d, u' j := Finset.one_le_prod fun j _ ↦ hu'_pos j
          have hge : R ≤ r₀ * ∏ j : Fin d, u' j := hr₀.trans (Nat.le_mul_of_pos_right r₀ h1)
          omega
        simp [hy0]
      have hr₂ : (∑ r₀ ∈ Nat.sqfreeCoprimeFinset W R, y₂ (m.insertNth r₀ u') / (r₀.totient : ℝ)) =
          ∑ r₀ ∈ U, y₂ (m.insertNth r₀ u') / (r₀.totient : ℝ) := by
        refine sum_sqfreeCoprimeFinset_ceil_eq_floor hR1 fun r₀ hr₀ ↦ ?_
        have hy0 : y₂ (m.insertNth r₀ u') = 0 := by
          by_contra hne
          have hlt := (hy₂_supp _ hne).1
          rw [prod_insertNth] at hlt
          have h1 : 1 ≤ ∏ j : Fin d, u' j := Finset.one_le_prod fun j _ ↦ hu'_pos j
          have hge : R ≤ r₀ * ∏ j : Fin d, u' j := hr₀.trans (Nat.le_mul_of_pos_right r₀ h1)
          omega
        simp [hy0]
      rw [hr₁, hr₂]
    · intro u' ⟨j, hj⟩
      have hsum1 : (∑ r₀ ∈ Nat.sqfreeCoprimeFinset W R,
          y₁ (m.insertNth r₀ u') / (r₀.totient : ℝ)) = 0 := by
        refine Finset.sum_eq_zero fun r₀ hr₀ ↦ ?_
        have hy0 : y₁ (m.insertNth r₀ u') = 0 := by
          by_contra hne
          have hlt := (hy₁_supp _ hne).1
          have hsq := (hy₁_supp _ hne).2.1
          let r : Fin (d + 1) → ℕ := m.insertNth r₀ u'
          have hpos : ∀ l : Fin (d + 1), 1 ≤ r l := fun l ↦
            Nat.one_le_iff_ne_zero.mpr (fun h0 ↦ hsq.ne_zero
              (Finset.prod_eq_zero (Finset.mem_univ l) h0))
          have hle : u' j ≤ ∏ i : Fin (d + 1), m.insertNth r₀ u' i := by
            have := Finset.single_le_prod (f := r) (fun l _ ↦ hpos l)
              (Finset.mem_univ (m.succAbove j))
            simpa [r] using this
          omega
        simp [hy0]
      rw [hsum1, mul_zero, zero_mul]
  -- Helpers for coordinates in [0, 1]
  have hlog_mem : ∀ u ∈ U, Real.log (u : ℝ) / Real.log R_real ∈ Set.Icc (0 : ℝ) 1 := fun u hu ↦ by
    rcases Nat.mem_sqfreeCoprimeFinset_iff.mp hu with ⟨h1, h2, _, _⟩
    have hu1 : (1 : ℝ) ≤ (u : ℝ) := Nat.one_le_cast.mpr h1
    have huR : (u : ℝ) ≤ R_real := (Nat.cast_le.mpr h2).trans (Nat.floor_le (by linarith))
    exact ⟨div_nonneg (Real.log_nonneg hu1) hlogR.le,
      (div_le_one hlogR).mpr (Real.log_le_log (by linarith) huR)⟩
  have hvec_mem : ∀ u' ∈ Fintype.piFinset (fun _ : Fin d ↦ U),
      (fun j : Fin d ↦ Real.log (u' j : ℝ) / Real.log R_real) ∈ unitCube d := fun u' hu' ↦ by
    rw [unitCube_def]
    intro j _
    exact hlog_mem (u' j) (Fintype.mem_piFinset.mp hu' j)
  -- Define inner sums
  let Y₁ : (Fin d → ℕ) → ℝ := fun u' ↦ ∑ r₀ ∈ U, y₁ (m.insertNth r₀ u') / (r₀.totient : ℝ)
  let Y₂ : (Fin d → ℕ) → ℝ := fun u' ↦ ∑ r₀ ∈ U, y₂ (m.insertNth r₀ u') / (r₀.totient : ℝ)
  let A₁ : (Fin d → ℕ) → ℝ := fun u' ↦
    ∑ r₀ ∈ U, g₁ (fun j ↦ Real.log (u' j : ℝ) / Real.log R_real)
      (Real.log (r₀ : ℝ) / Real.log R_real) / (r₀.totient : ℝ)
  let A₂ : (Fin d → ℕ) → ℝ := fun u' ↦
    ∑ r₀ ∈ U, g₂ (fun j ↦ Real.log (u' j : ℝ) / Real.log R_real)
      (Real.log (r₀ : ℝ) / Real.log R_real) / (r₀.totient : ℝ)
  let G₁ : (Fin d → ℝ) → ℝ := fun v ↦ ∫ t in (0 : ℝ)..1, g₁ v t
  let G₂ : (Fin d → ℝ) → ℝ := fun v ↦ ∫ t in (0 : ℝ)..1, g₂ v t
  have hY₁_bd : ∀ u', |Y₁ u'| ≤ M_y * SW := fun u' ↦ by
    calc |Y₁ u'| ≤ ∑ r₀ ∈ U, |y₁ (m.insertNth r₀ u') / (r₀.totient : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r₀ ∈ U, M_y * (r₀.totient : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun r₀ _ ↦ ?_
          rw [abs_div, abs_of_nonneg (a := (r₀.totient : ℝ)) (Nat.cast_nonneg _), div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (hy₁_bd _) (by positivity)
      _ = M_y * SW := by rw [← Finset.mul_sum, hSW_eq]
  have hY₂_bd : ∀ u', |Y₂ u'| ≤ M_y * SW := fun u' ↦ by
    calc |Y₂ u'| ≤ ∑ r₀ ∈ U, |y₂ (m.insertNth r₀ u') / (r₀.totient : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r₀ ∈ U, M_y * (r₀.totient : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun r₀ _ ↦ ?_
          rw [abs_div, abs_of_nonneg (a := (r₀.totient : ℝ)) (Nat.cast_nonneg _), div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (hy₂_bd _) (by positivity)
      _ = M_y * SW := by rw [← Finset.mul_sum, hSW_eq]
  have hA₁_bd : ∀ u' ∈ Fintype.piFinset (fun _ : Fin d ↦ U), |A₁ u'| ≤ M_g * SW := fun u' hu' ↦ by
    calc |A₁ u'| ≤ ∑ r₀ ∈ U, |g₁ (fun j ↦ Real.log (u' j : ℝ) / Real.log R_real)
            (Real.log (r₀ : ℝ) / Real.log R_real) / (r₀.totient : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r₀ ∈ U, M_g * (r₀.totient : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun r₀ hr₀ ↦ ?_
          rw [abs_div, abs_of_nonneg (a := (r₀.totient : ℝ)) (Nat.cast_nonneg _), div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right
            (hg₁_bd _ (hvec_mem u' hu') _ (hlog_mem r₀ hr₀)) (by positivity)
      _ = M_g * SW := by rw [← Finset.mul_sum, hSW_eq]
  have hA₂_bd : ∀ u' ∈ Fintype.piFinset (fun _ : Fin d ↦ U), |A₂ u'| ≤ M_g * SW := fun u' hu' ↦ by
    calc |A₂ u'| ≤ ∑ r₀ ∈ U, |g₂ (fun j ↦ Real.log (u' j : ℝ) / Real.log R_real)
            (Real.log (r₀ : ℝ) / Real.log R_real) / (r₀.totient : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r₀ ∈ U, M_g * (r₀.totient : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun r₀ hr₀ ↦ ?_
          rw [abs_div, abs_of_nonneg (a := (r₀.totient : ℝ)) (Nat.cast_nonneg _), div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right
            (hg₂_bd _ (hvec_mem u' hu') _ (hlog_mem r₀ hr₀)) (by positivity)
      _ = M_g * SW := by rw [← Finset.mul_sum, hSW_eq]
  -- Step 3: Replace Y₁ * Y₂ by A₁ * A₂ (prime-collision + perturbation bound)
  have hinner_diff : ∀ u' ∈ Fintype.piFinset (fun _ : Fin d ↦ U),
      Squarefree (∏ j : Fin d, u' j) →
      |Y₁ u' - A₁ u'| ≤ (2 * M_y * (∑ p ∈ (∏ j : Fin d, u' j).primeFactors,
          ((p - 1 : ℕ) : ℝ)⁻¹) + η_pert) * SW ∧
      |Y₂ u' - A₂ u'| ≤ (2 * M_y * (∑ p ∈ (∏ j : Fin d, u' j).primeFactors,
          ((p - 1 : ℕ) : ℝ)⁻¹) + η_pert) * SW := by
    intro u' hu' hsq_u'
    have h1 : ∀ (y : (Fin (d + 1) → ℕ) → ℝ) (g : (Fin d → ℝ) → ℝ → ℝ),
        (∀ r, |y r| ≤ M_y) →
        (∀ v ∈ unitCube d, ∀ t ∈ Set.Icc (0 : ℝ) 1, |g v t| ≤ M_g) →
        (∀ r₀ ∈ U, r₀.Coprime (∏ j : Fin d, u' j) →
          |y (m.insertNth r₀ u') -
            g (fun j ↦ Real.log (u' j : ℝ) / Real.log R_real)
              (Real.log (r₀ : ℝ) / Real.log R_real)| ≤ η_pert) →
        |(∑ r₀ ∈ U, y (m.insertNth r₀ u') / (r₀.totient : ℝ)) -
          (∑ r₀ ∈ U, g (fun j ↦ Real.log (u' j : ℝ) / Real.log R_real)
            (Real.log (r₀ : ℝ) / Real.log R_real) / (r₀.totient : ℝ))| ≤
          (2 * M_y * (∑ p ∈ (∏ j : Fin d, u' j).primeFactors, ((p - 1 : ℕ) : ℝ)⁻¹) +
            η_pert) * SW := by
      intro y g hy_b hg_b hp_b
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ r₀ ∈ U,
          |y (m.insertNth r₀ u') / (r₀.totient : ℝ) -
            g (fun j ↦ Real.log (u' j : ℝ) / Real.log R_real)
              (Real.log (r₀ : ℝ) / Real.log R_real) / (r₀.totient : ℝ)| ≤
          η_pert * (r₀.totient : ℝ)⁻¹ +
            if r₀.Coprime (∏ j : Fin d, u' j) then 0 else (2 * M_y) * (r₀.totient : ℝ)⁻¹ := by
        intro r₀ hr₀
        rw [← sub_div, abs_div, abs_of_nonneg (a := (r₀.totient : ℝ)) (Nat.cast_nonneg _),
          div_eq_mul_inv]
        split_ifs with hcop
        · rw [add_zero]
          exact mul_le_mul_of_nonneg_right (hp_b r₀ hr₀ hcop) (by positivity)
        · have habs : |y (m.insertNth r₀ u') -
              g (fun j ↦ Real.log (u' j : ℝ) / Real.log R_real)
                (Real.log (r₀ : ℝ) / Real.log R_real)| ≤ 2 * M_y :=
            (abs_sub _ _).trans (by
              linarith [hy_b (m.insertNth r₀ u'),
                hg_b _ (hvec_mem u' hu') _ (hlog_mem r₀ hr₀)])
          have hnn : 0 ≤ η_pert * (r₀.totient : ℝ)⁻¹ := by positivity
          linarith [mul_le_mul_of_nonneg_right habs (inv_nonneg.mpr (Nat.cast_nonneg r₀.totient))]
      have hncop_sub :
          U.filter (fun r₀ ↦ ¬ r₀.Coprime (∏ j : Fin d, u' j)) ⊆
            (∏ j : Fin d, u' j).primeFactors.biUnion fun p ↦ U.filter (fun r₀ ↦ p ∣ r₀) := by
        intro r₀ hr₀
        rcases Finset.mem_filter.mp hr₀ with ⟨hr₀U, hncop⟩
        have hr₀_pos : 1 ≤ r₀ := (Nat.mem_sqfreeCoprimeFinset_iff.mp hr₀U).1
        have hgcd_gt : 1 < Nat.gcd r₀ (∏ j : Fin d, u' j) := by
          have hg_pos : 0 < Nat.gcd r₀ (∏ j : Fin d, u' j) := Nat.gcd_pos_of_pos_left _ hr₀_pos
          unfold Nat.Coprime at hncop; omega
        obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hgcd_gt.ne'
        have hprod_ne : (∏ j : Fin d, u' j) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
            have := (Nat.mem_sqfreeCoprimeFinset_iff.mp (Fintype.mem_piFinset.mp hu' j)).1
            omega
        refine Finset.mem_biUnion.mpr ⟨p,
          Nat.mem_primeFactors.mpr ⟨hp, hpdvd.trans (Nat.gcd_dvd_right _ _), hprod_ne⟩,
          Finset.mem_filter.mpr ⟨hr₀U, hpdvd.trans (Nat.gcd_dvd_left _ _)⟩⟩
      have hncop_bd :
          (∑ r₀ ∈ U.filter (fun r₀ ↦ ¬ r₀.Coprime (∏ j : Fin d, u' j)), (r₀.totient : ℝ)⁻¹) ≤
            (∑ p ∈ (∏ j : Fin d, u' j).primeFactors, ((p - 1 : ℕ) : ℝ)⁻¹) * SW := by
        calc _ ≤ ∑ r₀ ∈ (∏ j : Fin d, u' j).primeFactors.biUnion
                (fun p ↦ U.filter (fun r₀ ↦ p ∣ r₀)), (r₀.totient : ℝ)⁻¹ :=
              Finset.sum_le_sum_of_subset_of_nonneg hncop_sub fun _ _ _ ↦ by positivity
          _ ≤ ∑ p ∈ (∏ j : Fin d, u' j).primeFactors,
                ∑ r₀ ∈ U.filter (fun r₀ ↦ p ∣ r₀), (r₀.totient : ℝ)⁻¹ :=
              sum_biUnion_le_sum fun _ ↦ by positivity
          _ ≤ ∑ p ∈ (∏ j : Fin d, u' j).primeFactors, ((p - 1 : ℕ) : ℝ)⁻¹ * SW := by
              refine Finset.sum_le_sum fun p hp ↦ ?_
              rw [← hSW_floor]
              exact sum_sqfreeCoprimeFinset_filter_dvd_prime_le (Nat.prime_of_mem_primeFactors hp)
          _ = _ := (Finset.sum_mul _ _ _).symm
      calc _ ≤ ∑ r₀ ∈ U, |y (m.insertNth r₀ u') / (r₀.totient : ℝ) -
              g (fun j ↦ Real.log (u' j : ℝ) / Real.log R_real)
                (Real.log (r₀ : ℝ) / Real.log R_real) / (r₀.totient : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r₀ ∈ U, (η_pert * (r₀.totient : ℝ)⁻¹ +
              if r₀.Coprime (∏ j : Fin d, u' j) then 0 else (2 * M_y) * (r₀.totient : ℝ)⁻¹) :=
            Finset.sum_le_sum hterm
        _ = η_pert * SW + (2 * M_y) *
              ∑ r₀ ∈ U.filter (fun r₀ ↦ ¬ r₀.Coprime (∏ j : Fin d, u' j)), (r₀.totient : ℝ)⁻¹ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, hSW_eq]
            congr 1
            rw [Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r₀ _ ↦ by split_ifs <;> ring
        _ ≤ η_pert * SW + (2 * M_y) *
              ((∑ p ∈ (∏ j : Fin d, u' j).primeFactors, ((p - 1 : ℕ) : ℝ)⁻¹) * SW) := by
            gcongr
        _ = _ := by ring
    exact ⟨h1 y₁ g₁ hy₁_bd hg₁_bd fun r₀ hr₀ hcop ↦ (hpert u' hu' hsq_u' r₀ hr₀ hcop).1,
      h1 y₂ g₂ hy₂_bd hg₂_bd fun r₀ hr₀ hcop ↦ (hpert u' hu' hsq_u' r₀ hr₀ hcop).2⟩
  have hstep3 :
      |(∑ u' ∈ Fintype.piFinset (fun _ : Fin d ↦ U),
          (1 / ∏ i : Fin d, ((u' i).totient : ℝ)) * Y₁ u' * Y₂ u') -
        (∑ u' ∈ Fintype.piFinset (fun _ : Fin d ↦ U),
          (1 / ∏ i : Fin d, ((u' i).totient : ℝ)) * A₁ u' * A₂ u')| ≤
        (2 * (d : ℝ) ^ 2 + 4 * (d : ℝ)) * M_y ^ 2 / ((B₀ : ℝ) - 1) * SW ^ (d + 2) +
        2 * M_y * η_pert * SW ^ (d + 2) := by
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ u' ∈ Fintype.piFinset (fun _ : Fin d ↦ U),
        |(1 / ∏ i : Fin d, ((u' i).totient : ℝ)) * Y₁ u' * Y₂ u' -
          (1 / ∏ i : Fin d, ((u' i).totient : ℝ)) * A₁ u' * A₂ u'| ≤
        (if ¬ Squarefree (∏ j : Fin d, u' j) then
          2 * M_y ^ 2 * SW ^ 2 * (∏ i : Fin d, ((u' i).totient : ℝ))⁻¹
        else 0) +
        (4 * M_y ^ 2 * SW ^ 2) * ((∏ i : Fin d, ((u' i).totient : ℝ))⁻¹ *
          ∑ p ∈ (∏ j : Fin d, u' j).primeFactors, ((p - 1 : ℕ) : ℝ)⁻¹) +
        (2 * M_y * η_pert * SW ^ 2) * (∏ i : Fin d, ((u' i).totient : ℝ))⁻¹ := by
      intro u' hu'
      have hfac :
          (1 / ∏ i : Fin d, ((u' i).totient : ℝ)) * Y₁ u' * Y₂ u' -
          (1 / ∏ i : Fin d, ((u' i).totient : ℝ)) * A₁ u' * A₂ u' =
          (∏ i : Fin d, ((u' i).totient : ℝ))⁻¹ * (Y₁ u' * Y₂ u' - A₁ u' * A₂ u') := by ring
      rw [hfac, abs_mul, abs_of_nonneg (by positivity)]
      by_cases hsq : Squarefree (∏ j : Fin d, u' j)
      · simp only [hsq, not_true_eq_false, ↓reduceIte, zero_add]
        have hdiff_id : Y₁ u' * Y₂ u' - A₁ u' * A₂ u' =
            (Y₁ u' - A₁ u') * Y₂ u' + A₁ u' * (Y₂ u' - A₂ u') := by ring
        rcases hinner_diff u' hu' hsq with ⟨hd1, hd2⟩
        have hA1_y : |A₁ u'| ≤ M_y * SW := (hA₁_bd u' hu').trans (by gcongr)
        have hprod_d : |Y₁ u' * Y₂ u' - A₁ u' * A₂ u'| ≤
            2 * ((2 * M_y * (∑ p ∈ (∏ j : Fin d, u' j).primeFactors, ((p - 1 : ℕ) : ℝ)⁻¹) +
              η_pert) * SW) * (M_y * SW) := by
          rw [hdiff_id]
          calc |(Y₁ u' - A₁ u') * Y₂ u' + A₁ u' * (Y₂ u' - A₂ u')|
              ≤ |Y₁ u' - A₁ u'| * |Y₂ u'| + |A₁ u'| * |Y₂ u' - A₂ u'| := by
                simpa [abs_mul] using abs_add_le ((Y₁ u' - A₁ u') * Y₂ u') (A₁ u' * (Y₂ u' - A₂ u'))
            _ ≤ ((2 * M_y * (∑ p ∈ (∏ j : Fin d, u' j).primeFactors, ((p - 1 : ℕ) : ℝ)⁻¹) +
                  η_pert) * SW) * (M_y * SW) +
                (M_y * SW) * ((2 * M_y * (∑ p ∈ (∏ j : Fin d, u' j).primeFactors,
                  ((p - 1 : ℕ) : ℝ)⁻¹) + η_pert) * SW) :=
                add_le_add
                  (mul_le_mul hd1 (hY₂_bd u') (abs_nonneg _) (by positivity))
                  (mul_le_mul hA1_y hd2 (abs_nonneg _) (by positivity))
            _ = _ := by ring
        calc _ ≤ (∏ i : Fin d, ((u' i).totient : ℝ))⁻¹ *
                (2 * ((2 * M_y * (∑ p ∈ (∏ j : Fin d, u' j).primeFactors, ((p - 1 : ℕ) : ℝ)⁻¹) +
                  η_pert) * SW) * (M_y * SW)) :=
              mul_le_mul_of_nonneg_left hprod_d (by positivity)
          _ = _ := by ring
      · simp only [hsq, not_false_eq_true, ↓reduceIte]
        have hA1_y : |A₁ u'| ≤ M_y * SW := (hA₁_bd u' hu').trans (by gcongr)
        have hA2_y : |A₂ u'| ≤ M_y * SW := (hA₂_bd u' hu').trans (by gcongr)
        have hbd : |Y₁ u' * Y₂ u' - A₁ u' * A₂ u'| ≤ 2 * M_y ^ 2 * SW ^ 2 := by
          calc |Y₁ u' * Y₂ u' - A₁ u' * A₂ u'|
              ≤ |Y₁ u'| * |Y₂ u'| + |A₁ u'| * |A₂ u'| := by
                simpa [abs_mul] using abs_sub (Y₁ u' * Y₂ u') (A₁ u' * A₂ u')
            _ ≤ (M_y * SW) * (M_y * SW) + (M_y * SW) * (M_y * SW) :=
                add_le_add (mul_le_mul (hY₁_bd u') (hY₂_bd u') (abs_nonneg _) (by positivity))
                  (mul_le_mul hA1_y hA2_y (abs_nonneg _) (by positivity))
            _ = 2 * M_y ^ 2 * SW ^ 2 := by ring
        have hnn1 : 0 ≤ (4 * M_y ^ 2 * SW ^ 2) * ((∏ i : Fin d, ((u' i).totient : ℝ))⁻¹ *
            ∑ p ∈ (∏ j : Fin d, u' j).primeFactors, ((p - 1 : ℕ) : ℝ)⁻¹) := by
          have : 0 ≤ ∑ p ∈ (∏ j : Fin d, u' j).primeFactors, ((p - 1 : ℕ) : ℝ)⁻¹ :=
            Finset.sum_nonneg fun _ _ ↦ by positivity
          positivity
        have hnn2 : 0 ≤ (2 * M_y * η_pert * SW ^ 2) *
            (∏ i : Fin d, ((u' i).totient : ℝ))⁻¹ := by positivity
        have hm := mul_le_mul_of_nonneg_left hbd
          (inv_nonneg.mpr (Finset.prod_nonneg (s := (Finset.univ : Finset (Fin d)))
            fun i _ ↦ (Nat.cast_nonneg (u' i).totient : (0 : ℝ) ≤ _)))
        linarith
    have hnsq_sum := sum_piFinset_not_squarefree_prod_le (k := d) (R := ⌊R_real⌋₊) hB₀ hW_primes
    have hcoll_sum := sum_piFinset_inner_prime_collision_le (d := d) (R := ⌊R_real⌋₊) hB₀ hW_primes
    rw [hSW_floor] at hnsq_sum hcoll_sum
    calc _ ≤ ∑ u' ∈ Fintype.piFinset (fun _ : Fin d ↦ U), |_| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u' ∈ Fintype.piFinset (fun _ : Fin d ↦ U),
            ((if ¬ Squarefree (∏ j : Fin d, u' j) then
                2 * M_y ^ 2 * SW ^ 2 * (∏ i : Fin d, ((u' i).totient : ℝ))⁻¹ else 0) +
              (4 * M_y ^ 2 * SW ^ 2) * ((∏ i : Fin d, ((u' i).totient : ℝ))⁻¹ *
                ∑ p ∈ (∏ j : Fin d, u' j).primeFactors, ((p - 1 : ℕ) : ℝ)⁻¹) +
              (2 * M_y * η_pert * SW ^ 2) * (∏ i : Fin d, ((u' i).totient : ℝ))⁻¹) :=
          Finset.sum_le_sum hpt
      _ = (2 * M_y ^ 2 * SW ^ 2) *
            (∑ u' ∈ (Fintype.piFinset (fun _ : Fin d ↦ U)).filter
              (fun u' ↦ ¬ Squarefree (∏ j : Fin d, u' j)),
              (∏ i : Fin d, ((u' i).totient : ℝ))⁻¹) +
          (4 * M_y ^ 2 * SW ^ 2) *
            (∑ u' ∈ Fintype.piFinset (fun _ : Fin d ↦ U),
              (∏ i : Fin d, ((u' i).totient : ℝ))⁻¹ *
                ∑ p ∈ (∏ j : Fin d, u' j).primeFactors, ((p - 1 : ℕ) : ℝ)⁻¹) +
          (2 * M_y * η_pert * SW ^ 2) * SW ^ d := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          · congr 1
            rw [Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u' _ ↦ by split_ifs <;> ring
          · congr 1
            simpa only [one_div] using hprod_SW
      _ ≤ (2 * M_y ^ 2 * SW ^ 2) * (((d : ℝ) ^ 2 / ((B₀ : ℝ) - 1)) * SW ^ d) +
          (4 * M_y ^ 2 * SW ^ 2) * (((d : ℝ) / ((B₀ : ℝ) - 1)) * SW ^ d) +
          (2 * M_y * η_pert * SW ^ 2) * SW ^ d := by
          gcongr
      _ = _ := by rw [pow_add SW d 2]; ring
  -- Step 4: Replace A₁ * A₂ by (c log R_real)^2 * G₁ * G₂ (1D Stieltjes integration)
  set Err1D : ℝ := (L_g / (m₁ : ℝ)) * (SW + c * Real.log R_real) + 2 * (m₁ : ℝ) * M_g * E
  have hErr1D_nn : 0 ≤ Err1D := by dsimp [Err1D]; positivity
  have hstep4 :
      |(∑ u' ∈ Fintype.piFinset (fun _ : Fin d ↦ U),
          (1 / ∏ i : Fin d, ((u' i).totient : ℝ)) * A₁ u' * A₂ u') -
        (c * Real.log R_real) ^ 2 *
          (∑ u' ∈ Fintype.piFinset (fun _ : Fin d ↦ U),
            (G₁ (fun j ↦ Real.log (u' j : ℝ) / Real.log R_real) *
              G₂ (fun j ↦ Real.log (u' j : ℝ) / Real.log R_real)) /
              ∏ i : Fin d, ((u' i).totient : ℝ))| ≤
        2 * M_g * SW ^ d * (SW + c * Real.log R_real) * Err1D := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ u' ∈ Fintype.piFinset (fun _ : Fin d ↦ U),
            |(1 / ∏ i : Fin d, ((u' i).totient : ℝ)) * A₁ u' * A₂ u' -
              (c * Real.log R_real) ^ 2 *
                ((G₁ (fun j ↦ Real.log (u' j : ℝ) / Real.log R_real) *
                  G₂ (fun j ↦ Real.log (u' j : ℝ) / Real.log R_real)) /
                  ∏ i : Fin d, ((u' i).totient : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u' ∈ Fintype.piFinset (fun _ : Fin d ↦ U),
            (1 / ∏ i : Fin d, ((u' i).totient : ℝ)) *
              (2 * M_g * (SW + c * Real.log R_real) * Err1D) := by
          refine Finset.sum_le_sum fun u' hu' ↦ ?_
          set v' : Fin d → ℝ := fun j ↦ Real.log (u' j : ℝ) / Real.log R_real
          have hv' : v' ∈ unitCube d := hvec_mem u' hu'
          have h1d₁ : |A₁ u' - c * Real.log R_real * G₁ v'| ≤ Err1D :=
            abs_sum_sqfreeCoprimeFinset_sub_integral_le hm₁ hR1 hc hE hMg hLg hS
              (hg₁_bd v' hv') (hg₁_lip v' hv')
          have h1d₂ : |A₂ u' - c * Real.log R_real * G₂ v'| ≤ Err1D :=
            abs_sum_sqfreeCoprimeFinset_sub_integral_le hm₁ hR1 hc hE hMg hLg hS
              (hg₂_bd v' hv') (hg₂_lip v' hv')
          have hfac :
              (1 / ∏ i : Fin d, ((u' i).totient : ℝ)) * A₁ u' * A₂ u' -
              (c * Real.log R_real) ^ 2 * ((G₁ v' * G₂ v') / ∏ i : Fin d, ((u' i).totient : ℝ)) =
              (1 / ∏ i : Fin d, ((u' i).totient : ℝ)) *
                ((A₁ u' - c * Real.log R_real * G₁ v') * A₂ u' +
                  (c * Real.log R_real * G₁ v') * (A₂ u' - c * Real.log R_real * G₂ v')) := by
            ring
          rw [hfac, abs_mul, abs_of_nonneg (by positivity)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hG1_c : |c * Real.log R_real * G₁ v'| ≤ c * Real.log R_real * M_g := by
            rw [abs_mul, abs_of_nonneg (mul_nonneg hc hlogR.le)]
            exact mul_le_mul_of_nonneg_left (hG₁_bd v' hv') (mul_nonneg hc hlogR.le)
          calc _ ≤ |A₁ u' - c * Real.log R_real * G₁ v'| * |A₂ u'| +
                  |c * Real.log R_real * G₁ v'| * |A₂ u' - c * Real.log R_real * G₂ v'| := by
                simpa [abs_mul] using abs_add_le ((A₁ u' - c * Real.log R_real * G₁ v') * A₂ u')
                  ((c * Real.log R_real * G₁ v') * (A₂ u' - c * Real.log R_real * G₂ v'))
            _ ≤ Err1D * (M_g * SW) + (c * Real.log R_real * M_g) * Err1D :=
                add_le_add (mul_le_mul h1d₁ (hA₂_bd u' hu') (abs_nonneg _) hErr1D_nn)
                  (mul_le_mul hG1_c h1d₂ (abs_nonneg _) (by positivity))
            _ ≤ 2 * M_g * (SW + c * Real.log R_real) * Err1D := by
                have hnn : 0 ≤ M_g * (SW + c * Real.log R_real) * Err1D := by positivity
                linarith
      _ = 2 * M_g * SW ^ d * (SW + c * Real.log R_real) * Err1D := by
          rw [← Finset.sum_mul, hprod_SW]; ring
  -- Step 5: d-dimensional Stieltjes integration of G₁ * G₂
  have hGprod_bd : ∀ v ∈ unitCube d, |G₁ v * G₂ v| ≤ M_g ^ 2 := fun v hv ↦ by
    rw [abs_mul, sq]
    exact mul_le_mul (hG₁_bd v hv) (hG₂_bd v hv) (abs_nonneg _) hMg
  have hGprod_lip : ∀ v₁ ∈ unitCube d, ∀ v₂ ∈ unitCube d,
      |G₁ v₁ * G₂ v₁ - G₁ v₂ * G₂ v₂| ≤ (2 * M_g * L_G) * ‖v₁ - v₂‖ := fun v₁ hv₁ v₂ hv₂ ↦ by
    have hsplit : G₁ v₁ * G₂ v₁ - G₁ v₂ * G₂ v₂ =
        (G₁ v₁ - G₁ v₂) * G₂ v₁ + G₁ v₂ * (G₂ v₁ - G₂ v₂) := by ring
    rw [hsplit]
    calc _ ≤ |G₁ v₁ - G₁ v₂| * |G₂ v₁| + |G₁ v₂| * |G₂ v₁ - G₂ v₂| := by
          simpa [abs_mul] using abs_add_le ((G₁ v₁ - G₁ v₂) * G₂ v₁) (G₁ v₂ * (G₂ v₁ - G₂ v₂))
      _ ≤ (L_G * ‖v₁ - v₂‖) * M_g + M_g * (L_G * ‖v₁ - v₂‖) :=
          add_le_add (mul_le_mul (hG₁_lip v₁ hv₁ v₂ hv₂) (hG₂_bd v₁ hv₁)
            (abs_nonneg _) (by positivity))
            (mul_le_mul (hG₁_bd v₂ hv₂) (hG₂_lip v₁ hv₁ v₂ hv₂) (abs_nonneg _) hMg)
      _ = (2 * M_g * L_G) * ‖v₁ - v₂‖ := by ring
  have hstep5_raw := abs_sum_piFinset_sub_integral_le (d := d) (W := W) hm₁ hR1 hc hE
    (sq_nonneg M_g) (by positivity : 0 ≤ 2 * M_g * L_G) hS hGprod_bd hGprod_lip
  have hstep5 :
      |(c * Real.log R_real) ^ 2 *
          (∑ u' ∈ Fintype.piFinset (fun _ : Fin d ↦ U),
            (G₁ (fun j ↦ Real.log (u' j : ℝ) / Real.log R_real) *
              G₂ (fun j ↦ Real.log (u' j : ℝ) / Real.log R_real)) /
              ∏ i : Fin d, ((u' i).totient : ℝ)) -
        (c * Real.log R_real) ^ (d + 2) * (∫ v in unitCube d, G₁ v * G₂ v)| ≤
        (c * Real.log R_real) ^ 2 * (d : ℝ) *
          (max SW (c * Real.log R_real)) ^ (d - 1) *
          ((2 * M_g * L_G / (m₁ : ℝ)) * (SW + c * Real.log R_real) +
            2 * (m₁ : ℝ) * M_g ^ 2 * E) := by
    have hfac :
        (c * Real.log R_real) ^ 2 *
            (∑ u' ∈ Fintype.piFinset (fun _ : Fin d ↦ U),
              (G₁ (fun j ↦ Real.log (u' j : ℝ) / Real.log R_real) *
                G₂ (fun j ↦ Real.log (u' j : ℝ) / Real.log R_real)) /
                ∏ i : Fin d, ((u' i).totient : ℝ)) -
          (c * Real.log R_real) ^ (d + 2) * (∫ v in unitCube d, G₁ v * G₂ v) =
        (c * Real.log R_real) ^ 2 *
          ((∑ u' ∈ Fintype.piFinset (fun _ : Fin d ↦ U),
              (G₁ (fun j ↦ Real.log (u' j : ℝ) / Real.log R_real) *
                G₂ (fun j ↦ Real.log (u' j : ℝ) / Real.log R_real)) /
                ∏ i : Fin d, ((u' i).totient : ℝ)) -
            (c * Real.log R_real) ^ d * (∫ v in unitCube d, G₁ v * G₂ v)) := by
      rw [pow_add]; ring
    rw [hfac, abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc _ ≤ (c * Real.log R_real) ^ 2 * _ :=
          mul_le_mul_of_nonneg_left hstep5_raw (sq_nonneg _)
      _ = _ := by ring
  -- Combine Steps 1, 2, 3, 4, 5 via triangle inequality
  rw [hY_eq_floor] at hstep1
  have h13 := (abs_sub_le _ (∑ u' ∈ Fintype.piFinset (fun _ : Fin d ↦ U),
    (1 / ∏ i : Fin d, ((u' i).totient : ℝ)) * Y₁ u' * Y₂ u') _).trans (add_le_add hstep1 hstep3)
  have h14 := (abs_sub_le _ (∑ u' ∈ Fintype.piFinset (fun _ : Fin d ↦ U),
    (1 / ∏ i : Fin d, ((u' i).totient : ℝ)) * A₁ u' * A₂ u') _).trans (add_le_add h13 hstep4)
  have h15 := (abs_sub_le _ ((c * Real.log R_real) ^ 2 *
    (∑ u' ∈ Fintype.piFinset (fun _ : Fin d ↦ U),
      (G₁ (fun j ↦ Real.log (u' j : ℝ) / Real.log R_real) *
        G₂ (fun j ↦ Real.log (u' j : ℝ) / Real.log R_real)) /
        ∏ i : Fin d, ((u' i).totient : ℝ))) _).trans (add_le_add h14 hstep5)
  have hMy_sq : C₂ * M_y * M_y = C₂ * M_y ^ 2 := by ring
  rw [hMy_sq] at h15
  linarith


end PaperLib.SemiprimeSieve

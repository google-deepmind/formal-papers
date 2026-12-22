/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.WeissZfr

import PaperLib.NumberTheory.ClassFieldHecke.ArtinCharacter
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.MellinShift
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.PrimePolyDetector
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.RayClassAnalytic
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.SelbergLargeSieve
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.ZeroDetector
import PaperLib.NumberTheory.NumberField.RootDiscriminant
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Log-Free Zero Density Estimate for Hecke L-Functions

This module proves the `n`-uniform log-free zero density theorem for ray class Hecke `L`-functions
(`weiss_zero_density_unconditional`), assembling:

1. `hecke_mellin_bounds` (`MellinShift`),
2. `selberg_large_sieve_prime_mean` (`SelbergLargeSieve`),
3. `weiss_zero_free_region_and_band_counts` (`WeissZfr`),
4. `zeroCount_disk_and_sum_inv_sq_le` (`ZeroDetector`), and
5. `exists_prime_poly_large_of_zero` (`PrimePolyDetector`).

## Main declarations

* `TauCeti.LFunctions.weiss_zero_density_unconditional`: log-free zero density bound for
  `∑ᶠ χ : RayClassCharacter 𝔪, N(σ, T; χ)` uniform across all number fields `K`, moduli `𝔪`,
  heights `T ≥ 1`, and `1 - δ₁ ≤ σ < 1`.
-/

public noncomputable section

open Complex Filter IsDedekindDomain Metric Set Topology
open scoped BigOperators NumberField Real

namespace TauCeti.LFunctions

open PaperLib.LSeries

private abbrev modCond (K : Type) [Field K] [NumberField K]
    (𝔪 : GlobalNumberFields.Modulus K) (T : ℝ) : ℝ :=
  (((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
    (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) * T ^ Module.finrank ℚ K

private abbrev primePolyCoeff {K : Type} [Field K] [NumberField K]
    (η : ℝ) (k : ℕ) (P : HeightOneSpectrum (𝓞 K)) : ℂ :=
  (((2 * η : ℝ) : ℂ) ^ (k + 1) *
    ((Real.log (Ideal.absNorm P.asIdeal) : ℝ) : ℂ) ^ (k + 1) / (k.factorial : ℂ)) /
    (Ideal.absNorm P.asIdeal : ℂ) ^ ((1 + η : ℝ) : ℂ)

/-! ### 1. Character Finiteness and Zero-Count Combinatorics -/

private lemma finite_rayClassCharacter {K : Type} [Field K] [NumberField K]
    (𝔪 : GlobalNumberFields.Modulus K) :
    Finite (GlobalNumberFields.RayClassCharacter 𝔪) := by
  let N : ℕ+ := ⟨Nat.card (GlobalNumberFields.RayClassGroup 𝔪), Nat.card_pos⟩
  have hmem (χ : GlobalNumberFields.RayClassCharacter 𝔪)
      (g : GlobalNumberFields.RayClassGroup 𝔪) : χ g ∈ rootsOfUnity N ℂ := by
    have hN : (N : ℕ) = Nat.card (GlobalNumberFields.RayClassGroup 𝔪) := rfl
    rw [_root_.mem_rootsOfUnity, ← map_pow, hN, pow_card_eq_one', map_one]
  refine Finite.of_injective
    (fun (χ : GlobalNumberFields.RayClassCharacter 𝔪)
      (g : GlobalNumberFields.RayClassGroup 𝔪) ↦ (⟨χ g, hmem χ g⟩ : rootsOfUnity N ℂ)) ?_
  intro χ₁ χ₂ h
  refine MonoidHom.ext fun g ↦ ?_
  exact congrArg Subtype.val (congrFun h g)

private lemma subsingleton_rayClassCharacter_of_cond_eq_one {K : Type} [Field K] [NumberField K]
    (𝔪 : GlobalNumberFields.Modulus K)
    (hQ1 : (NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
      (Module.finrank ℚ K) ^ (Module.finrank ℚ K) = 1) :
    Subsingleton (GlobalNumberFields.RayClassCharacter 𝔪) := by
  have hn_pos : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hdm1 : (NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart = 1 :=
    Nat.eq_one_of_mul_eq_one_right hQ1
  have hd1 : (NumberField.discr K).natAbs = 1 := Nat.eq_one_of_mul_eq_one_right hdm1
  have hm1 : Ideal.absNorm 𝔪.finitePart = 1 := Nat.eq_one_of_mul_eq_one_left hdm1
  have hn1 : Module.finrank ℚ K = 1 := by
    by_contra hne
    have hpow2 : 2 ≤ (Module.finrank ℚ K) ^ (Module.finrank ℚ K) :=
      le_trans (by omega : 2 ≤ Module.finrank ℚ K) (Nat.le_self_pow hn_pos.ne' _)
    have hpow1 : (Module.finrank ℚ K) ^ (Module.finrank ℚ K) = 1 :=
      Nat.eq_one_of_mul_eq_one_left hQ1
    omega
  have hm_top : 𝔪.finitePart = ⊤ := Ideal.absNorm_eq_one_iff.mp hm1
  set L := ClassFieldTheory.rayClassField 𝔪
  have hrel : TauCeti.relDiscr (𝓞 K) (𝓞 L) = ⊤ := by
    rw [ClassFieldTheory.relDiscr_rayClassField_eq_finprod_finitePart_conductor 𝔪]
    have hall : ∀ η : GlobalNumberFields.RayClassCharacter 𝔪, η.conductor.finitePart = ⊤ := by
      intro η
      have hdvd : η.conductor.finitePart ∣ 𝔪.finitePart :=
        (GlobalNumberFields.Modulus.dvd_iff.mp η.conductor_dvd).1
      rw [hm_top, ← Ideal.one_eq_top] at hdvd
      exact Ideal.isUnit_iff.mp (isUnit_of_dvd_one hdvd)
    simp [hall, ← Ideal.one_eq_top]
  have hdiscrL : (NumberField.discr L).natAbs = 1 := by
    rw [NumberField.natAbs_discr_eq_pow_mul_absNorm_relDiscr K L, hd1, one_pow, one_mul, hrel,
      ← Ideal.one_eq_top, map_one]
  have hfinL : Module.finrank ℚ L = 1 := by
    by_contra hne
    have hposL : 0 < Module.finrank ℚ L := Module.finrank_pos
    have h3 := ClassFieldTheory.three_le_natAbs_discr_of_one_lt_finrank (K := L) (by omega)
    omega
  have hfinKL : Module.finrank K L = 1 := by
    have hmul := Module.finrank_mul_finrank ℚ K L
    rw [hn1, one_mul, hfinL] at hmul
    exact hmul
  have hsubG : Subsingleton (GlobalNumberFields.RayClassGroup 𝔪) :=
    (Nat.card_eq_one_iff_unique.mp (by rw [← ClassFieldTheory.finrank_rayClassField 𝔪, hfinKL])).1
  refine ⟨fun χ₁ χ₂ ↦ MonoidHom.ext fun g ↦ ?_⟩
  rw [Subsingleton.elim g 1, map_one, map_one]

private lemma zeroCount_union_le {f : ℂ → ℂ} {A B : Set ℂ}
    (hA : (A ∩ Function.support fun z ↦ (MeromorphicOn.divisor f Set.univ z).toNat).Finite)
    (hB : (B ∩ Function.support fun z ↦ (MeromorphicOn.divisor f Set.univ z).toNat).Finite) :
    TauCeti.zeroCount f Set.univ (A ∪ B) ≤
      TauCeti.zeroCount f Set.univ A + TauCeti.zeroCount f Set.univ B := by
  have hBA : ((B \ A) ∩ Function.support fun z ↦
      (MeromorphicOn.divisor f Set.univ z).toNat).Finite :=
    hB.subset (Set.inter_subset_inter_left _ Set.sdiff_subset)
  rw [← Set.union_sdiff_self, TauCeti.zeroCount_union disjoint_sdiff_self_right hA hBA]
  exact Nat.add_le_add_left (TauCeti.zeroCount_mono Set.sdiff_subset hB) _

private lemma zeroCount_biUnion_le {α : Type*} {f : ℂ → ℂ} (s : Finset α) (g : α → Set ℂ)
    (hfin : ∀ a ∈ s, (g a ∩ Function.support fun z ↦
      (MeromorphicOn.divisor f Set.univ z).toNat).Finite) :
    TauCeti.zeroCount f Set.univ (⋃ a ∈ s, g a) ≤
      ∑ a ∈ s, TauCeti.zeroCount f Set.univ (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : (g a ∩ Function.support fun z ↦
        (MeromorphicOn.divisor f Set.univ z).toNat).Finite :=
      hfin a (Finset.mem_insert_self a s)
    have hfs : ∀ b ∈ s, (g b ∩ Function.support fun z ↦
        (MeromorphicOn.divisor f Set.univ z).toNat).Finite :=
      fun b hb ↦ hfin b (Finset.mem_insert_of_mem hb)
    have hfU : ((⋃ b ∈ s, g b) ∩ Function.support fun z ↦
        (MeromorphicOn.divisor f Set.univ z).toNat).Finite := by
      rw [Set.iUnion₂_inter]
      exact s.finite_toSet.biUnion fun b hb ↦ hfs b hb
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (zeroCount_union_le hfa hfU).trans (Nat.add_le_add_left (ih hfs) _)

/-! ### 2. Divisor and Analytic Helpers for Hecke `L`-Functions -/

private lemma divisor_toNat_lFunction_one_eq_zero {K : Type} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData}
    (hspec : HeckeTateDataSpec K ψ d) :
    (MeromorphicOn.divisor (lFunction d) Set.univ 1).toNat = 0 := by
  have hE1 : d.entireCompletion 1 ≠ 0 :=
    entireCompletion_ne_zero_of_one_le_re_zd hspec (by norm_num)
  have hM := hspec.2.2.2.2.2.2.2.2.1
  rw [MeromorphicOn.divisor_apply (meromorphicOn_lFunction d) (mem_univ 1),
    HasMeromorphicContinuation.meromorphicOrderAt_lFunction hM 1]
  have hinv1_ne : d.invGammaFactor 1 ≠ 0 := by
    rw [Ne, d.invGammaFactor_eq_zero_iff]
    exact gammaFactor_ne_zero_of_re_pos hspec.2.2.2.1 hspec.2.2.2.2.1 (by norm_num)
  have hinv1_ord : meromorphicOrderAt d.invGammaFactor 1 = 0 := by
    rw [(d.analyticAt_invGammaFactor 1).meromorphicOrderAt_eq,
      (d.analyticAt_invGammaFactor 1).analyticOrderAt_eq_zero.mpr hinv1_ne]; rfl
  have hord_c : meromorphicOrderAt d.completed 1 ≤ 0 := by
    have hE_ord : meromorphicOrderAt d.entireCompletion 1 = 0 := by
      rw [(hM.differentiable_entireCompletion.analyticAt 1).meromorphicOrderAt_eq,
        (hM.differentiable_entireCompletion.analyticAt 1).analyticOrderAt_eq_zero.mpr hE1]; rfl
    have hpoly_an : AnalyticAt ℂ (fun z : ℂ ↦ d.polarPolynomial.eval z) 1 :=
      AnalyticOnNhd.eval_polynomial d.polarPolynomial 1 trivial
    have hev_ec : d.entireCompletion =ᶠ[𝓝[≠] (1 : ℂ)]
        fun z ↦ d.polarPolynomial.eval z * d.completed z := by
      have hopen : IsOpen (((d.polarOrder.support : Set ℂ) \ {1})ᶜ) :=
        (d.polarOrder.support.finite_toSet.subset Set.sdiff_subset).isClosed.isOpen_compl
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (by simp)),
        self_mem_nhdsWithin] with z hz hz1
      exact hM.entireCompletion_eq
        (by by_contra hne; exact hz ⟨Finsupp.mem_support_iff.mpr hne, hz1⟩)
    have hmul_ord := meromorphicOrderAt_congr hev_ec
    rw [hE_ord, show (fun z ↦ d.polarPolynomial.eval z * d.completed z) =
        (fun z ↦ d.polarPolynomial.eval z) * d.completed from rfl,
      meromorphicOrderAt_mul hpoly_an.meromorphicAt (hM.meromorphic 1)] at hmul_ord
    have hpoly_nn : 0 ≤ meromorphicOrderAt (fun z : ℂ ↦ d.polarPolynomial.eval z) 1 := by
      rw [hpoly_an.meromorphicOrderAt_eq]
      cases analyticOrderAt (fun z : ℂ ↦ d.polarPolynomial.eval z) 1 with
      | top => exact le_top
      | coe m => exact WithTop.coe_le_coe.mpr (Int.natCast_nonneg m)
    cases hc : meromorphicOrderAt d.completed 1 with
    | top => rw [hc, add_top] at hmul_ord; exact absurd hmul_ord.symm WithTop.top_ne_zero
    | coe c =>
      cases hp : meromorphicOrderAt (fun z : ℂ ↦ d.polarPolynomial.eval z) 1 with
      | top => rw [hp, top_add] at hmul_ord; exact absurd hmul_ord.symm WithTop.top_ne_zero
      | coe p =>
        rw [hp] at hpoly_nn
        rw [hp, hc, ← WithTop.coe_add, eq_comm, WithTop.coe_eq_zero] at hmul_ord
        have hp0 : 0 ≤ p := WithTop.coe_le_coe.mp hpoly_nn
        exact WithTop.coe_le_coe.mpr (by omega)
  rw [hinv1_ord, zero_add]
  cases hc : meromorphicOrderAt d.completed 1 with
  | top => simp
  | coe c =>
    rw [hc] at hord_c
    have hc0 : c ≤ 0 := WithTop.coe_le_coe.mp hord_c
    simp [Int.toNat_of_nonpos hc0]

private lemma finite_support_zeroCount_of_bounded {K : Type} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData}
    (hspec : HeckeTateDataSpec K ψ d) {S : Set ℂ} (hS : Bornology.IsBounded S) :
    (S ∩ Function.support fun z ↦
      (MeromorphicOn.divisor (heckeLFunctionC ψ.character) Set.univ z).toNat).Finite := by
  rw [← heckeLFunctionC_eq_lFunction_zd hspec]
  exact TauCeti.zeroCount_support_finite
    (MeromorphicOn.divisor_finite_inter_support hS (subset_univ _))

private lemma mem_criticalStrip_and_eq_zero_of_divisor_pos {K : Type} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData}
    (hspec : HeckeTateDataSpec K ψ d) {σ T : ℝ} (hσ : 0 < σ) {z : ℂ}
    (hz : z ∈ zeroBox σ T)
    (hpos : (MeromorphicOn.divisor (heckeLFunctionC ψ.character) Set.univ z).toNat ≠ 0) :
    z ∈ criticalStrip ∧ heckeLFunctionC ψ.character z = 0 := by
  rw [mem_zeroBox_iff] at hz
  rw [← heckeLFunctionC_eq_lFunction_zd hspec] at hpos ⊢
  have hz0 : z ≠ 0 := fun h ↦ by subst h; simp at hz; linarith
  have hz1 : z ≠ 1 := fun h ↦ hpos (h ▸ divisor_toNat_lFunction_one_eq_zero hspec)
  have hzp : d.polarOrder z = 0 := polarOrder_eq_zero_of_ne_zero_one hspec hz0 hz1
  have h0_ne : d.entireCompletion 0 ≠ 0 := fun h0 ↦ by
    have hre := (entireCompletion_zero_in_strip_zd hspec h0).1
    simp at hre
  have hord := analyticOrderNatAt_entireCompletion_eq_lFunction_zd
    hspec.2.2.2.1 hspec.2.2.2.2.1 hspec.2.2.2.2.2.2.2.2.1 h0_ne (by linarith [hz.1]) hzp
  have hE_ord_ne : analyticOrderNatAt d.entireCompletion z ≠ 0 := by
    rw [← hord.2.2]; exact hpos
  have hE_zero : d.entireCompletion z = 0 := by
    by_contra hne
    have hE_an : AnalyticAt ℂ d.entireCompletion z :=
      hspec.2.2.2.2.2.2.2.2.1.differentiable_entireCompletion.analyticAt z
    have h0 : analyticOrderAt d.entireCompletion z = 0 :=
      hE_an.analyticOrderAt_eq_zero.mpr hne
    exact hE_ord_ne (by simp [analyticOrderNatAt, h0])
  rw [mem_criticalStrip_iff]
  exact ⟨entireCompletion_zero_in_strip_zd hspec hE_zero, hord.1.mp hE_zero⟩

private lemma divisor_toNat_eq_one_of_simple_zero {K : Type} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData}
    (hspec : HeckeTateDataSpec K ψ d) {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (hzero : heckeLFunctionC ψ.character z = 0)
    (hderiv : deriv (heckeLFunctionC ψ.character) z ≠ 0) :
    (MeromorphicOn.divisor (heckeLFunctionC ψ.character) Set.univ z).toNat = 1 := by
  rw [← heckeLFunctionC_eq_lFunction_zd hspec] at hzero hderiv ⊢
  have hAn : AnalyticAt ℂ (lFunction d) z :=
    HasMeromorphicContinuation.analyticAt_lFunction_of_polarOrder_eq_zero
      hspec.2.2.2.2.2.2.2.2.1 (polarOrder_eq_zero_of_ne_zero_one hspec hz0 hz1)
  have hord : analyticOrderAt (lFunction d) z = (1 : ℕ) := by
    rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hAn]
    refine ⟨fun k hk ↦ ?_, by simpa [iteratedDeriv_one] using hderiv⟩
    have hk0 : k = 0 := by omega
    subst hk0
    simpa [iteratedDeriv_zero] using hzero
  rw [MeromorphicOn.divisor_apply (meromorphicOn_lFunction d) (mem_univ z),
    hAn.meromorphicOrderAt_eq, hord]
  simp

/-! ### 3. Elementary Numeric, Prime-Shell, and Algebraic Helpers -/

private lemma five_pow_le_cube_of_ge_two_zd {n : ℕ} (hn : 1 ≤ n) {M : ℝ} (hM2 : 2 ≤ M)
    (hnn : ((n ^ n : ℕ) : ℝ) ≤ M) : (5 : ℝ) ^ n ≤ M ^ 3 := by
  by_cases h5 : 5 ≤ n
  · have h1 : (5 : ℝ) ^ n ≤ ((n ^ n : ℕ) : ℝ) := by
      rw [Nat.cast_pow]
      exact pow_le_pow_left₀ (by norm_num) (Nat.cast_le.mpr h5) n
    calc (5 : ℝ) ^ n ≤ M := h1.trans hnn
      _ ≤ M ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  · interval_cases n
    · calc (5 : ℝ) ^ 1 ≤ 2 ^ 3 := by norm_num
        _ ≤ M ^ 3 := pow_le_pow_left₀ (by norm_num) hM2 3
    · have h4 : (4 : ℝ) ≤ M := by simpa using hnn
      calc (5 : ℝ) ^ 2 ≤ 4 ^ 3 := by norm_num
        _ ≤ M ^ 3 := pow_le_pow_left₀ (by norm_num) h4 3
    · have h27 : (27 : ℝ) ≤ M := by simpa using hnn
      calc (5 : ℝ) ^ 3 ≤ 27 ^ 3 := by norm_num
        _ ≤ M ^ 3 := pow_le_pow_left₀ (by norm_num) h27 3
    · have h256 : (256 : ℝ) ≤ M := by simpa using hnn
      calc (5 : ℝ) ^ 4 ≤ 256 ^ 3 := by norm_num
        _ ≤ M ^ 3 := pow_le_pow_left₀ (by norm_num) h256 3

private lemma log_Q_mul_add_three_le_four_log_M {K : Type} [Field K] [NumberField K]
    (𝔪 : GlobalNumberFields.Modulus K) {T t : ℝ} (hT : 1 ≤ T) (ht : |t| ≤ T)
    (hM2 : 2 ≤ modCond K 𝔪 T) :
    Real.log ((((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
      (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) *
      (|t| + 3) ^ Module.finrank ℚ K) ≤ 4 * Real.log (modCond K 𝔪 T) := by
  set n : ℕ := Module.finrank ℚ K
  set Q : ℕ := (NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart * n ^ n
  set M : ℝ := (Q : ℝ) * T ^ n
  have hn1 : 1 ≤ n := Module.finrank_pos
  have hd1 : 1 ≤ (NumberField.discr K).natAbs :=
    Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
  have hm1 : 1 ≤ Ideal.absNorm 𝔪.finitePart :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp 𝔪.finitePart_ne_zero)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos hd1 hm1) (Nat.pow_pos hn1))
  have hM_ge_nn : ((n ^ n : ℕ) : ℝ) ≤ M := by
    have hQ_ge_nn : ((n ^ n : ℕ) : ℝ) ≤ (Q : ℝ) := by
      exact_mod_cast (show n ^ n ≤ Q by
        calc n ^ n = 1 * n ^ n := (one_mul _).symm
          _ ≤ ((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart) * n ^ n :=
            Nat.mul_le_mul_right _ (Nat.mul_pos hd1 hm1))
    exact hQ_ge_nn.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hT))
  have h5 : (5 : ℝ) ^ n ≤ M ^ 3 := five_pow_le_cube_of_ge_two_zd hn1 hM2 hM_ge_nn
  have hle : (Q : ℝ) * (|t| + 3) ^ n ≤ M ^ 4 := by
    calc (Q : ℝ) * (|t| + 3) ^ n
        ≤ (Q : ℝ) * (5 * T) ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) n) hQ_pos.le
      _ = (5 : ℝ) ^ n * M := by dsimp only [M]; rw [mul_pow]; ring
      _ ≤ M ^ 3 * M := mul_le_mul_of_nonneg_right h5 (by linarith)
      _ = M ^ 4 := by ring
  rw [show (4 : ℝ) * Real.log M = Real.log (M ^ 4) by rw [Real.log_pow]; norm_num]
  exact Real.log_le_log (by positivity) hle

private lemma exists_prime_shell_finset (K : Type) [Field K] [NumberField K] (lo hi : ℝ) :
    ∃ S_P : Finset (HeightOneSpectrum (𝓞 K)),
      ∀ P : HeightOneSpectrum (𝓞 K),
        P ∈ S_P ↔ lo < (Ideal.absNorm P.asIdeal : ℝ) ∧ (Ideal.absNorm P.asIdeal : ℝ) ≤ hi := by
  have hfin : {P : HeightOneSpectrum (𝓞 K) |
      lo < (Ideal.absNorm P.asIdeal : ℝ) ∧ (Ideal.absNorm P.asIdeal : ℝ) ≤ hi}.Finite := by
    refine ((idealNormLeFinset K hi).finite_toSet.preimage
      (fun _ _ _ _ h ↦ HeightOneSpectrum.ext h)).subset fun P hP ↦ ?_
    simp only [Set.mem_preimage, Finset.mem_coe, mem_idealNormLeFinset]
    exact ⟨P.ne_bot, hP.2⟩
  refine ⟨hfin.toFinset, fun P ↦ ?_⟩
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

private lemma isBounded_criticalHorizontalBand (t T : ℝ) :
    Bornology.IsBounded (criticalHorizontalBand t T) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1 + |t| + max T 0, fun z hz ↦ ?_⟩
  rw [mem_criticalHorizontalBand_iff] at hz
  rw [Metric.mem_closedBall, dist_zero_right]
  have hre : |z.re| ≤ 1 := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2.1]⟩
  have him : |z.im| ≤ |t| + max T 0 := by
    have htri : |z.im| ≤ |z.im - t| + |t| := by
      simpa [sub_add_cancel] using abs_add_le (z.im - t) t
    linarith [hz.2.2, le_max_left T 0]
  linarith [Complex.norm_le_abs_re_add_abs_im z]

private lemma real_card_le_of_quad_sieve
    {x M η B_diag C_err C_det C_L2 D_err : ℝ}
    (hx : 0 ≤ x) (hM2 : 2 ≤ M) (hBdiag : 0 < B_diag) (hC_err : 0 < C_err)
    (hD_err2 : 2 ≤ D_err) (hD_err_bd : 10 * C_err * (2 : ℝ) ^ (1 - D_err) ≤ 1 / 2)
    (hη_exp : (2 * C_det + C_L2) * η ≤ 1)
    (hquad0 : x ^ 2 * Real.exp (-2 * C_det * (η * Real.log M)) ≤
      10 * Real.exp (C_L2 * (η * Real.log M)) *
        (B_diag * x + C_err * x ^ 2 * M ^ (-D_err))) :
    x ≤ 20 * B_diag * Real.exp ((2 * C_det + C_L2) * (η * Real.log M)) := by
  set L : ℝ := Real.log M
  set lam : ℝ := η * L
  have hM_pos : 0 < M := by linarith
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hquad0 (Real.exp_pos (2 * C_det * lam)).le
  have hlhs_simp : Real.exp (2 * C_det * lam) * (x ^ 2 * Real.exp (-2 * C_det * lam)) = x ^ 2 := by
    rw [mul_comm (x ^ 2), ← mul_assoc, ← Real.exp_add]
    have h0 : 2 * C_det * lam + -2 * C_det * lam = 0 := by ring
    rw [h0, Real.exp_zero, one_mul]
  have hexp_merge : Real.exp (2 * C_det * lam) * Real.exp (C_L2 * lam) =
      Real.exp ((2 * C_det + C_L2) * lam) := by
    rw [← Real.exp_add]; congr 1; ring
  have hoff_le : 10 * C_err * Real.exp ((2 * C_det + C_L2) * lam) * M ^ (-D_err) ≤ 1 / 2 := by
    have hexp_M : Real.exp ((2 * C_det + C_L2) * lam) ≤ M := by
      have hle_L : (2 * C_det + C_L2) * lam ≤ L := by
        dsimp only [lam]
        calc (2 * C_det + C_L2) * (η * L) = ((2 * C_det + C_L2) * η) * L := by ring
          _ ≤ 1 * L := mul_le_mul_of_nonneg_right hη_exp hL_pos.le
          _ = L := one_mul L
      exact (Real.exp_le_exp.mpr hle_L).trans (Real.exp_log hM_pos).le
    have hM_prod : M * M ^ (-D_err) = M ^ (1 - D_err) := by
      rw [sub_eq_add_neg, Real.rpow_add hM_pos, Real.rpow_one]
    have hM_le2 : M ^ (1 - D_err) ≤ (2 : ℝ) ^ (1 - D_err) :=
      Real.rpow_le_rpow_of_nonpos zero_lt_two hM2 (by linarith)
    calc 10 * C_err * Real.exp ((2 * C_det + C_L2) * lam) * M ^ (-D_err)
        ≤ 10 * C_err * M * M ^ (-D_err) := by gcongr
      _ = 10 * C_err * (M * M ^ (-D_err)) := by ring
      _ = 10 * C_err * M ^ (1 - D_err) := by rw [hM_prod]
      _ ≤ 10 * C_err * (2 : ℝ) ^ (1 - D_err) := by gcongr
      _ ≤ 1 / 2 := hD_err_bd
  have hquad : x ^ 2 ≤
      10 * B_diag * Real.exp ((2 * C_det + C_L2) * lam) * x + (1 / 2) * x ^ 2 := by
    rw [hlhs_simp] at hmul
    calc x ^ 2
        ≤ Real.exp (2 * C_det * lam) *
            (10 * Real.exp (C_L2 * lam) * (B_diag * x + C_err * x ^ 2 * M ^ (-D_err))) := hmul
      _ = 10 * B_diag * (Real.exp (2 * C_det * lam) * Real.exp (C_L2 * lam)) * x +
            (10 * C_err * (Real.exp (2 * C_det * lam) * Real.exp (C_L2 * lam)) * M ^ (-D_err)) *
              x ^ 2 := by ring
      _ = 10 * B_diag * Real.exp ((2 * C_det + C_L2) * lam) * x +
            (10 * C_err * Real.exp ((2 * C_det + C_L2) * lam) * M ^ (-D_err)) * x ^ 2 := by
          rw [hexp_merge]
      _ ≤ 10 * B_diag * Real.exp ((2 * C_det + C_L2) * lam) * x + (1 / 2) * x ^ 2 := by
          have := mul_le_mul_of_nonneg_right hoff_le (sq_nonneg x)
          linarith
  rcases hx.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · nlinarith

private lemma bucket_card_le_of_large_sieve
    {K : Type} [Field K] [NumberField K] {𝔪 : GlobalNumberFields.Modulus K}
    {A₀ : ℕ} {C_err A₁ A₂ C_det C_L2 lam₀ D_err T η : ℝ}
    (hC_err : 0 < C_err) (hlam₀ : 0 < lam₀) (hD_err2 : 2 ≤ D_err)
    (hD_err_bd : 10 * C_err * (2 : ℝ) ^ (1 - D_err) ≤ 1 / 2)
    (hA₁_eq : 2 * (A₀ : ℝ) + 18 - A₁ / 4 = -D_err)
    (hA₁_pos : 0 < A₁) (hA₂_pos : 0 < A₂)
    (hM2 : 2 ≤ modCond K 𝔪 T) (hη_exp : (2 * C_det + C_L2) * η ≤ 1)
    (hlam_ge : lam₀ ≤ η * Real.log (modCond K 𝔪 T))
    (S_P : Finset (HeightOneSpectrum (𝓞 K))) (k : ℕ)
    (hL2 : ∑ P ∈ S_P, (Ideal.absNorm P.asIdeal : ℝ) * ‖primePolyCoeff η k P‖ ^ 2 ≤
      Real.exp (C_L2 * (η * Real.log (modCond K 𝔪 T))))
    (R : Finset (GlobalNumberFields.RayClassCharacter 𝔪 × ℤ))
    (γFn : GlobalNumberFields.RayClassCharacter 𝔪 × ℤ → ℝ)
    (hdet : ∀ r ∈ R, Real.exp (-C_det * (η * Real.log (modCond K 𝔪 T))) ≤
      ‖∑ P ∈ S_P, primePolyCoeff η k P * r.1.toMultiplicativeIdealWeight P.asIdeal *
        (Ideal.absNorm P.asIdeal : ℂ) ^ (-(γFn r : ℂ) * Complex.I)‖)
    (hsieve : (∑ r ∈ R,
        ‖∑ P ∈ S_P, primePolyCoeff η k P * r.1.toMultiplicativeIdealWeight P.asIdeal *
          (Ideal.absNorm P.asIdeal : ℂ) ^ (-(γFn r : ℂ) * Complex.I)‖) ^ 2 ≤
      10 * (∑ P ∈ S_P, (Ideal.absNorm P.asIdeal : ℝ) * ‖primePolyCoeff η k P‖ ^ 2) *
        (((A₂ + 1) + 8 / (A₁ * (η * Real.log (modCond K 𝔪 T)) ^ 2)) * (R.card : ℝ) +
          C_err * (R.card : ℝ) ^ 2 * (modCond K 𝔪 T) ^ (2 * (A₀ : ℝ) + 18 - A₁ / 4))) :
    (R.card : ℝ) ≤ 20 * ((A₂ + 1) + 8 / (A₁ * lam₀ ^ 2)) *
      Real.exp ((2 * C_det + C_L2) * (η * Real.log (modCond K 𝔪 T))) := by
  set M : ℝ := modCond K 𝔪 T
  set lam : ℝ := η * Real.log M
  set B_diag : ℝ := (A₂ + 1) + 8 / (A₁ * lam₀ ^ 2)
  have hBdiag_pos : 0 < B_diag := by positivity
  have hM_pos : 0 < M := by linarith
  have hlhs_nn : 0 ≤ (R.card : ℝ) * Real.exp (-C_det * lam) :=
    mul_nonneg (Nat.cast_nonneg R.card) (Real.exp_pos _).le
  have hlhs : ((R.card : ℝ) * Real.exp (-C_det * lam)) ^ 2 ≤
      (∑ r ∈ R, ‖∑ P ∈ S_P, primePolyCoeff η k P * r.1.toMultiplicativeIdealWeight P.asIdeal *
        (Ideal.absNorm P.asIdeal : ℂ) ^ (-(γFn r : ℂ) * Complex.I)‖) ^ 2 := by
    refine pow_le_pow_left₀ hlhs_nn ?_ 2
    calc (R.card : ℝ) * Real.exp (-C_det * lam)
        = ∑ _ ∈ R, Real.exp (-C_det * lam) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ r ∈ R, ‖∑ P ∈ S_P, primePolyCoeff η k P * r.1.toMultiplicativeIdealWeight P.asIdeal *
            (Ideal.absNorm P.asIdeal : ℂ) ^ (-(γFn r : ℂ) * Complex.I)‖ :=
          Finset.sum_le_sum hdet
  have hdiag_le : (A₂ + 1) + 8 / (A₁ * lam ^ 2) ≤ B_diag := by
    dsimp only [B_diag]
    have hlam_sq : lam₀ ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ hlam₀.le hlam_ge 2
    have hdiv : 8 / (A₁ * lam ^ 2) ≤ 8 / (A₁ * lam₀ ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left hlam_sq hA₁_pos.le)
    linarith
  have hquad0 : (R.card : ℝ) ^ 2 * Real.exp (-2 * C_det * lam) ≤
      10 * Real.exp (C_L2 * lam) *
        (B_diag * (R.card : ℝ) + C_err * (R.card : ℝ) ^ 2 * M ^ (-D_err)) := by
    have hsq_exp : ((R.card : ℝ) * Real.exp (-C_det * lam)) ^ 2 =
        (R.card : ℝ) ^ 2 * Real.exp (-2 * C_det * lam) := by
      rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
    rw [← hsq_exp]
    refine hlhs.trans (hsieve.trans ?_)
    have hbr_le : ((A₂ + 1) + 8 / (A₁ * lam ^ 2)) * (R.card : ℝ) +
          C_err * (R.card : ℝ) ^ 2 * M ^ (2 * (A₀ : ℝ) + 18 - A₁ / 4) ≤
        B_diag * (R.card : ℝ) + C_err * (R.card : ℝ) ^ 2 * M ^ (-D_err) := by
      rw [hA₁_eq]
      have h1 := mul_le_mul_of_nonneg_right hdiag_le (Nat.cast_nonneg R.card)
      linarith
    have hbr_nn : 0 ≤ ((A₂ + 1) + 8 / (A₁ * lam ^ 2)) * (R.card : ℝ) +
        C_err * (R.card : ℝ) ^ 2 * M ^ (2 * (A₀ : ℝ) + 18 - A₁ / 4) := by
      rw [hA₁_eq]; positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left hL2 (by norm_num)) hbr_le hbr_nn (by positivity)
  exact real_card_le_of_quad_sieve (Nat.cast_nonneg R.card) hM2 hBdiag_pos hC_err hD_err2
    hD_err_bd hη_exp hquad0

private lemma poly_lam_absorb {C_loc K_hi B_diag C_det C_L2 lam : ℝ}
    (hC_loc : 1 ≤ C_loc) (hKhi : 1 ≤ K_hi) (hBdiag : 0 < B_diag)
    (hCdet : 1 ≤ C_det) (hCL2 : 1 ≤ C_L2) (hlam : 0 < lam) :
    (15 + 340 * C_loc * lam) +
      (60 * K_hi * B_diag * lam * Real.exp ((2 * C_det + C_L2) * lam)) *
        (15 + 20 * C_loc * lam) ≤
      (15 + 340 * C_loc + 60 * K_hi * B_diag * (15 + 20 * C_loc)) *
        Real.exp ((2 * C_det + C_L2 + 2) * lam) := by
  have h1_add_lam : 1 + lam ≤ Real.exp lam := by linarith [Real.add_one_le_exp lam]
  have hlam_le_exp : lam ≤ Real.exp lam := by linarith
  have hexp_le_big : Real.exp lam ≤ Real.exp ((2 * C_det + C_L2 + 2) * lam) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hpole_exp : 15 + 340 * C_loc * lam ≤
      (15 + 340 * C_loc) * Real.exp ((2 * C_det + C_L2 + 2) * lam) := by
    have h1 : 15 + 340 * C_loc * lam ≤ (15 + 340 * C_loc) * (1 + lam) := by nlinarith
    calc 15 + 340 * C_loc * lam
        ≤ (15 + 340 * C_loc) * (1 + lam) := h1
      _ ≤ (15 + 340 * C_loc) * Real.exp lam := by gcongr
      _ ≤ (15 + 340 * C_loc) * Real.exp ((2 * C_det + C_L2 + 2) * lam) := by gcongr
  have hact_exp : (60 * K_hi * B_diag * lam * Real.exp ((2 * C_det + C_L2) * lam)) *
        (15 + 20 * C_loc * lam) ≤
      (60 * K_hi * B_diag * (15 + 20 * C_loc)) * Real.exp ((2 * C_det + C_L2 + 2) * lam) := by
    have hloc_exp : 15 + 20 * C_loc * lam ≤ (15 + 20 * C_loc) * Real.exp lam := by
      have h1 : 15 + 20 * C_loc * lam ≤ (15 + 20 * C_loc) * (1 + lam) := by nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_left h1_add_lam (by positivity))
    have hcard_exp : 60 * K_hi * B_diag * lam * Real.exp ((2 * C_det + C_L2) * lam) ≤
        60 * K_hi * B_diag * Real.exp lam * Real.exp ((2 * C_det + C_L2) * lam) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlam_le_exp (by positivity)) (Real.exp_pos _).le
    have hexp_eq : Real.exp lam * Real.exp ((2 * C_det + C_L2) * lam) * Real.exp lam =
        Real.exp ((2 * C_det + C_L2 + 2) * lam) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc (60 * K_hi * B_diag * lam * Real.exp ((2 * C_det + C_L2) * lam)) *
            (15 + 20 * C_loc * lam)
        ≤ (60 * K_hi * B_diag * Real.exp lam * Real.exp ((2 * C_det + C_L2) * lam)) *
            ((15 + 20 * C_loc) * Real.exp lam) :=
          mul_le_mul hcard_exp hloc_exp (by positivity) (by positivity)
      _ = (60 * K_hi * B_diag * (15 + 20 * C_loc)) *
            (Real.exp lam * Real.exp ((2 * C_det + C_L2) * lam) * Real.exp lam) := by ring
      _ = (60 * K_hi * B_diag * (15 + 20 * C_loc)) *
            Real.exp ((2 * C_det + C_L2 + 2) * lam) := by rw [hexp_eq]
  linarith

/-! ### 4. The Three Zero-Density Regimes -/

private lemma zero_density_case_small_M
    {K : Type} [Field K] [NumberField K] (𝔪 : GlobalNumberFields.Modulus K)
    {C_LO : ℝ}
    (hBand : ∀ (χ : GlobalNumberFields.RayClassCharacter 𝔪) (t : ℝ),
      (TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
        Set.univ (criticalHorizontalBand t 1) : ℝ) ≤ C_LO *
        (Real.log ((NumberField.discr K).natAbs *
          Ideal.absNorm (PrimitiveRayClassCharacter.of χ).conductor.finitePart : ℝ) +
         (Module.finrank ℚ K : ℝ) * Real.log (|t| + 3)))
    {σ T : ℝ} (hσ0 : 0 < σ) (hT : 1 ≤ T) (hMlt : modCond K 𝔪 T < 2) :
    (∑ᶠ χ : GlobalNumberFields.RayClassCharacter 𝔪,
      TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
        Set.univ (zeroBox σ T) : ℝ) ≤ 2 * C_LO * Real.log 4 := by
  set n : ℕ := Module.finrank ℚ K
  set Q : ℕ := (NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart * n ^ n
  have hd_pos : 0 < (NumberField.discr K).natAbs :=
    Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
  have hm_pos : 0 < Ideal.absNorm 𝔪.finitePart :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp 𝔪.finitePart_ne_zero)
  have hn_pos : 0 < n := Module.finrank_pos
  have hQ_pos : 0 < Q := Nat.mul_pos (Nat.mul_pos hd_pos hm_pos) (Nat.pow_pos hn_pos)
  have hQ_le_M : (Q : ℝ) ≤ (Q : ℝ) * T ^ n :=
    le_mul_of_one_le_right (Nat.cast_nonneg Q) (one_le_pow₀ hT)
  have hQ_lt2 : Q < 2 := by exact_mod_cast lt_of_le_of_lt hQ_le_M hMlt
  have hQ1 : Q = 1 := by omega
  have hdm1 : (NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart = 1 :=
    Nat.eq_one_of_mul_eq_one_right hQ1
  have hd1 : (NumberField.discr K).natAbs = 1 := Nat.eq_one_of_mul_eq_one_right hdm1
  have hn1 : n = 1 := by
    by_contra hne
    have hpow2 : 2 ≤ n ^ n := le_trans (by omega : 2 ≤ n) (Nat.le_self_pow hn_pos.ne' _)
    have hpow1 : n ^ n = 1 := Nat.eq_one_of_mul_eq_one_left hQ1
    omega
  have hT2 : T < 2 := by
    have h1 : (Q : ℝ) * T ^ n = T := by rw [hQ1, hn1]; simp
    linarith
  have hsub : Subsingleton (GlobalNumberFields.RayClassCharacter 𝔪) :=
    subsingleton_rayClassCharacter_of_cond_eq_one 𝔪 hQ1
  rw [finsum_eq_single (fun χ : GlobalNumberFields.RayClassCharacter 𝔪 ↦
      (TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
        Set.univ (zeroBox σ T) : ℝ)) 1 fun χ hne ↦ absurd (Subsingleton.elim χ 1) hne]
  let d := rayClassLFunctionData
    (PrimitiveRayClassCharacter.of (1 : GlobalNumberFields.RayClassCharacter 𝔪))
  have hspec := heckeTateDataSpec_rayClassLFunctionData
    (PrimitiveRayClassCharacter.of (1 : GlobalNumberFields.RayClassCharacter 𝔪))
  set f : ℂ → ℂ := heckeLFunctionC (PrimitiveRayClassCharacter.of
    (1 : GlobalNumberFields.RayClassCharacter 𝔪)).character
  have hfin_neg : (criticalHorizontalBand (-1) 1 ∩ Function.support fun z ↦
      (MeromorphicOn.divisor f Set.univ z).toNat).Finite :=
    finite_support_zeroCount_of_bounded hspec (isBounded_criticalHorizontalBand (-1) 1)
  have hfin_pos : (criticalHorizontalBand 1 1 ∩ Function.support fun z ↦
      (MeromorphicOn.divisor f Set.univ z).toNat).Finite :=
    finite_support_zeroCount_of_bounded hspec (isBounded_criticalHorizontalBand 1 1)
  have hsub_supp : (zeroBox σ T ∩ Function.support fun z ↦
      (MeromorphicOn.divisor f Set.univ z).toNat) ⊆
      criticalHorizontalBand (-1) 1 ∪ criticalHorizontalBand 1 1 := by
    intro z ⟨hz, hpos⟩
    have hcs := (mem_criticalStrip_and_eq_zero_of_divisor_pos hspec hσ0 hz hpos).1
    rw [mem_criticalStrip_iff] at hcs
    rw [mem_zeroBox_iff] at hz
    have him : |z.im| ≤ 2 := hz.2.2.trans hT2.le
    rcases le_total z.im 0 with hle | hge
    · left
      rw [mem_criticalHorizontalBand_iff]
      refine ⟨hcs.1, hcs.2, abs_le.mpr ⟨by linarith [(abs_le.mp him).1], by linarith⟩⟩
    · right
      rw [mem_criticalHorizontalBand_iff]
      refine ⟨hcs.1, hcs.2, abs_le.mpr ⟨by linarith, by linarith [(abs_le.mp him).2]⟩⟩
  have hcount_le : TauCeti.zeroCount f Set.univ (zeroBox σ T) ≤
      TauCeti.zeroCount f Set.univ (criticalHorizontalBand (-1) 1) +
        TauCeti.zeroCount f Set.univ (criticalHorizontalBand 1 1) := by
    have hfin_U : ((criticalHorizontalBand (-1) 1 ∪ criticalHorizontalBand 1 1) ∩
        Function.support fun z ↦ (MeromorphicOn.divisor f Set.univ z).toNat).Finite := by
      rw [Set.union_inter_distrib_right]; exact hfin_neg.union hfin_pos
    have heq_inter : TauCeti.zeroCount f Set.univ (zeroBox σ T) =
        TauCeti.zeroCount f Set.univ (zeroBox σ T ∩ Function.support fun z ↦
          (MeromorphicOn.divisor f Set.univ z).toNat) := by
      rw [TauCeti.zeroCount_def, TauCeti.zeroCount_def, ← finsum_mem_inter_support,
        ← finsum_mem_inter_support, Set.inter_assoc, Set.inter_self]
    rw [heq_inter]
    exact (TauCeti.zeroCount_mono hsub_supp hfin_U).trans (zeroCount_union_le hfin_neg hfin_pos)
  have hcond1 : Ideal.absNorm (PrimitiveRayClassCharacter.of
      (1 : GlobalNumberFields.RayClassCharacter 𝔪)).conductor.finitePart = 1 := by
    rw [PrimitiveRayClassCharacter.of_one, PrimitiveRayClassCharacter.conductor_one,
      GlobalNumberFields.Modulus.one_finitePart, Ideal.absNorm_top]
  have hb_neg := hBand 1 (-1)
  have hb_pos := hBand 1 1
  rw [hd1, hcond1, hn1] at hb_neg hb_pos
  simp only [Nat.cast_one, mul_one, Real.log_one, zero_add, one_mul, abs_neg, abs_one] at hb_neg
  simp only [Nat.cast_one, mul_one, Real.log_one, zero_add, one_mul, abs_one] at hb_pos
  norm_num at hb_neg hb_pos
  have hcast : (TauCeti.zeroCount f Set.univ (zeroBox σ T) : ℝ) ≤
      (TauCeti.zeroCount f Set.univ (criticalHorizontalBand (-1) 1) : ℝ) +
        (TauCeti.zeroCount f Set.univ (criticalHorizontalBand 1 1) : ℝ) := by
    exact_mod_cast hcount_le
  linarith

private lemma zero_density_case_small_lam
    {K : Type} [Field K] [NumberField K] (𝔪 : GlobalNumberFields.Modulus K)
    {c_ZFR : ℝ}
    (hexc : ∃ exc : Option (GlobalNumberFields.RayClassCharacter 𝔪 × ℝ),
      (∀ χ₁ β₁, exc = some (χ₁, β₁) →
        ClassFieldTheory.IsRealGaloisChar χ₁ ∧
        1 - c_ZFR / Real.log ((((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
          (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) *
          (3 : ℝ) ^ Module.finrank ℚ K) < β₁ ∧
        β₁ < 1 ∧
        heckeLFunctionC (PrimitiveRayClassCharacter.of χ₁).character (β₁ : ℂ) = 0 ∧
        deriv (heckeLFunctionC (PrimitiveRayClassCharacter.of χ₁).character) (β₁ : ℂ) ≠ 0) ∧
      (∀ (χ : GlobalNumberFields.RayClassCharacter 𝔪) (ρ : ℂ),
        ρ ∈ criticalStrip →
        heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character ρ = 0 →
        (exc ≠ some (χ, ρ.re) ∨ ρ.im ≠ 0) →
        c_ZFR / Real.log ((((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
          (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) *
          (|ρ.im| + 3) ^ Module.finrank ℚ K) ≤ 1 - ρ.re))
    {σ T : ℝ} (hσ0 : 0 < σ) (hT : 1 ≤ T) (hM2 : 2 ≤ modCond K 𝔪 T)
    (hlam : (1 - σ) * Real.log (modCond K 𝔪 T) < c_ZFR / 4) :
    (∑ᶠ χ : GlobalNumberFields.RayClassCharacter 𝔪,
      TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
        Set.univ (zeroBox σ T) : ℝ) ≤ 1 := by
  classical
  set n : ℕ := Module.finrank ℚ K
  set Q : ℕ := (NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart * n ^ n
  obtain ⟨exc, hexc_prop, hexc_zfr⟩ := hexc
  have hQ1 : 1 ≤ Q := Nat.mul_le_mul (Nat.mul_le_mul
    (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))
    (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp 𝔪.finitePart_ne_zero)))
    (Nat.one_le_pow _ _ Module.finrank_pos)
  have honly (χ : GlobalNumberFields.RayClassCharacter 𝔪) (ρ : ℂ)
      (hρ : ρ ∈ zeroBox σ T)
      (hpos : (MeromorphicOn.divisor
        (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character) Set.univ ρ).toNat ≠ 0) :
      exc = some (χ, ρ.re) ∧ ρ.im = 0 := by
    let d := rayClassLFunctionData (PrimitiveRayClassCharacter.of χ)
    have hspec := heckeTateDataSpec_rayClassLFunctionData (PrimitiveRayClassCharacter.of χ)
    obtain ⟨hcs, hzero⟩ := mem_criticalStrip_and_eq_zero_of_divisor_pos hspec hσ0 hρ hpos
    have hρ' := (mem_zeroBox_iff σ T ρ).mp hρ
    have hcs' := (mem_criticalStrip_iff ρ).mp hcs
    have hlog_pos : 0 < Real.log ((Q : ℝ) * (|ρ.im| + 3) ^ n) := by
      refine Real.log_pos ?_
      have h1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
      have h3 : (3 : ℝ) ≤ (|ρ.im| + 3) ^ n := by
        calc (3 : ℝ) = 3 ^ 1 := by norm_num
          _ ≤ (|ρ.im| + 3) ^ 1 := by linarith [abs_nonneg ρ.im]
          _ ≤ (|ρ.im| + 3) ^ n :=
            pow_le_pow_right₀ (by linarith [abs_nonneg ρ.im]) Module.finrank_pos
      nlinarith
    have hlog_le := log_Q_mul_add_three_le_four_log_M 𝔪 hT hρ'.2.2 hM2
    have hlt_zfr : 1 - ρ.re < c_ZFR / Real.log ((Q : ℝ) * (|ρ.im| + 3) ^ n) := by
      rw [lt_div_iff₀ hlog_pos]
      have h1 : 1 - ρ.re ≤ 1 - σ := by linarith [hρ'.1]
      have h2 : (1 - σ) * Real.log ((Q : ℝ) * (|ρ.im| + 3) ^ n) ≤
          (1 - σ) * (4 * Real.log (modCond K 𝔪 T)) :=
        mul_le_mul_of_nonneg_left hlog_le (by linarith [hρ'.1, hcs'.2])
      have h3 : (1 - ρ.re) * Real.log ((Q : ℝ) * (|ρ.im| + 3) ^ n) ≤
          (1 - σ) * Real.log ((Q : ℝ) * (|ρ.im| + 3) ^ n) :=
        mul_le_mul_of_nonneg_right h1 hlog_pos.le
      linarith
    by_contra hnot
    rw [not_and_or] at hnot
    have hge := hexc_zfr χ ρ hcs hzero hnot
    linarith
  cases he : exc with
  | none =>
    have hall0 (χ : GlobalNumberFields.RayClassCharacter 𝔪) :
        (TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
          Set.univ (zeroBox σ T) : ℝ) = 0 := by
      have hnat : TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
          Set.univ (zeroBox σ T) = 0 := by
        let d := rayClassLFunctionData (PrimitiveRayClassCharacter.of χ)
        have hspec := heckeTateDataSpec_rayClassLFunctionData (PrimitiveRayClassCharacter.of χ)
        rw [TauCeti.zeroCount_eq_zero_iff
          (finite_support_zeroCount_of_bounded hspec (isBounded_zeroBox σ T))]
        intro ρ hρ
        by_contra hpos
        have h1 := (honly χ ρ hρ hpos).1
        rw [he] at h1
        cases h1
      exact_mod_cast hnat
    simp [hall0]
  | some p =>
    rcases p with ⟨χ₁, β₁⟩
    have hne0 (χ : GlobalNumberFields.RayClassCharacter 𝔪) (hne : χ ≠ χ₁) :
        (TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
          Set.univ (zeroBox σ T) : ℝ) = 0 := by
      have hnat : TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
          Set.univ (zeroBox σ T) = 0 := by
        let d := rayClassLFunctionData (PrimitiveRayClassCharacter.of χ)
        have hspec := heckeTateDataSpec_rayClassLFunctionData (PrimitiveRayClassCharacter.of χ)
        rw [TauCeti.zeroCount_eq_zero_iff
          (finite_support_zeroCount_of_bounded hspec (isBounded_zeroBox σ T))]
        intro ρ hρ
        by_contra hpos
        have h1 := (honly χ ρ hρ hpos).1
        rw [he] at h1
        exact hne (congrArg Prod.fst (Option.some.inj h1.symm))
      exact_mod_cast hnat
    rw [finsum_eq_single (fun χ : GlobalNumberFields.RayClassCharacter 𝔪 ↦
      (TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
        Set.univ (zeroBox σ T) : ℝ)) χ₁ hne0]
    let d := rayClassLFunctionData (PrimitiveRayClassCharacter.of χ₁)
    have hspec := heckeTateDataSpec_rayClassLFunctionData (PrimitiveRayClassCharacter.of χ₁)
    obtain ⟨_, _, hβlt1, hβzero, hβderiv⟩ := hexc_prop χ₁ β₁ he
    have hfin := finite_support_zeroCount_of_bounded hspec (isBounded_zeroBox σ T)
    rw [TauCeti.zeroCount_def, ← finsum_mem_inter_support,
      finsum_mem_eq_finite_toFinset_sum _ hfin]
    have hsub_sing : hfin.toFinset ⊆ {(β₁ : ℂ)} := by
      intro ρ hρ
      rw [Finset.mem_singleton]
      obtain ⟨hρ_box, hpos⟩ := hfin.mem_toFinset.mp hρ
      obtain ⟨hpair, him⟩ := honly χ₁ ρ hρ_box hpos
      rw [he] at hpair
      have hre : ρ.re = β₁ := congrArg Prod.snd (Option.some.inj hpair.symm)
      exact Complex.ext (by simp [hre]) (by simp [him])
    by_cases hmem : (β₁ : ℂ) ∈ hfin.toFinset
    · have hβ_box : σ ≤ (β₁ : ℂ).re ∧ (β₁ : ℂ).re ≤ 1 ∧ |(β₁ : ℂ).im| ≤ T :=
        (mem_zeroBox_iff σ T (β₁ : ℂ)).mp (hfin.mem_toFinset.mp hmem).1
      have hβ_ne0 : (β₁ : ℂ) ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        simp only [Complex.ofReal_re, Complex.zero_re] at hre
        have hge : σ ≤ β₁ := by simpa using hβ_box.1
        linarith
      have hβ_ne1 : (β₁ : ℂ) ≠ 1 := by
        intro h1
        have hre := congrArg Complex.re h1
        simp only [Complex.ofReal_re, Complex.one_re] at hre
        linarith
      have hmult : (MeromorphicOn.divisor
          (heckeLFunctionC (PrimitiveRayClassCharacter.of χ₁).character)
          Set.univ (β₁ : ℂ)).toNat = 1 :=
        divisor_toNat_eq_one_of_simple_zero hspec hβ_ne0 hβ_ne1 hβzero hβderiv
      have hle_nat : (∑ z ∈ hfin.toFinset, (MeromorphicOn.divisor
          (heckeLFunctionC (PrimitiveRayClassCharacter.of χ₁).character)
          Set.univ z).toNat) ≤ 1 := by
        calc (∑ z ∈ hfin.toFinset, (MeromorphicOn.divisor
              (heckeLFunctionC (PrimitiveRayClassCharacter.of χ₁).character)
              Set.univ z).toNat)
            ≤ ∑ z ∈ ({(β₁ : ℂ)} : Finset ℂ), (MeromorphicOn.divisor
                (heckeLFunctionC (PrimitiveRayClassCharacter.of χ₁).character)
                Set.univ z).toNat :=
              Finset.sum_le_sum_of_subset hsub_sing
          _ = 1 := by simp [hmult]
      exact_mod_cast hle_nat
    · have hempty : hfin.toFinset = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        exact hmem ((Finset.mem_singleton.mp (hsub_sing hz)) ▸ hz)
      rw [hempty]; simp

private lemma zero_density_case_large_lam
    {A₀ : ℕ} {C_err C_loc A₁ A₂ K_hi C_det C_L2 lam₀ D_err : ℝ}
    (hC_err : 0 < C_err) (hC_loc1 : 1 ≤ C_loc) (hlam₀ : 0 < lam₀)
    (hD_err2 : 2 ≤ D_err) (hD_err_bd : 10 * C_err * (2 : ℝ) ^ (1 - D_err) ≤ 1 / 2)
    (hA₁_eq : 2 * (A₀ : ℝ) + 18 - A₁ / 4 = -D_err)
    (hA₁_pos : 0 < A₁) (hA₂_ge : A₁ + 1 ≤ A₂)
    (hKhi1 : 1 ≤ K_hi) (hCdet1 : 1 ≤ C_det) (hCL2_1 : 1 ≤ C_L2)
    {K : Type} [Field K] [NumberField K] (𝔪 : GlobalNumberFields.Modulus K)
    {σ T : ℝ} (hT : 1 ≤ T) (hM2 : 2 ≤ modCond K 𝔪 T)
    (hη_pos : 0 < 1 - σ) (hη_small : 1 - σ ≤ 1 / 200)
    (hη_exp : (2 * C_det + C_L2) * (1 - σ) ≤ 1)
    (hlam_ge : lam₀ ≤ (1 - σ) * Real.log (modCond K 𝔪 T))
    (hLoc : ∀ (χ : GlobalNumberFields.RayClassCharacter 𝔪) {σ' r t : ℝ},
      1 / 2 ≤ σ' → σ' < 1 → 0 < r → r ≤ 1 / 4 → 1 - σ' ≤ r → |t| ≤ T →
      (TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
        Set.univ {z : ℂ | σ' ≤ z.re ∧ z.re ≤ 1 ∧ |z.im - t| ≤ r} : ℝ) ≤
        15 + 10 * C_loc * r * Real.log (modCond K 𝔪 T))
    (hSieve : ∀ (R : Finset (GlobalNumberFields.RayClassCharacter 𝔪 × ℤ))
      (χ : (GlobalNumberFields.RayClassCharacter 𝔪 × ℤ) → GlobalNumberFields.RayClassCharacter 𝔪)
      (γ : (GlobalNumberFields.RayClassCharacter 𝔪 × ℤ) → ℝ),
      (∀ r ∈ R, |γ r| ≤ T) →
      (∀ r ∈ R, ∀ s ∈ R, r ≠ s → χ r = χ s → 2 * (1 - σ) ≤ |γ r - γ s|) →
      ∀ (S_P : Finset (HeightOneSpectrum (𝓞 K))),
      (∀ P ∈ S_P, (modCond K 𝔪 T) ^ A₁ < (Ideal.absNorm P.asIdeal : ℝ) ∧
        (Ideal.absNorm P.asIdeal : ℝ) ≤ (modCond K 𝔪 T) ^ A₂) →
      ∀ (a : HeightOneSpectrum (𝓞 K) → ℂ),
      (∑ r ∈ R, ‖∑ P ∈ S_P, a P * (χ r).toMultiplicativeIdealWeight P.asIdeal *
          (Ideal.absNorm P.asIdeal : ℂ) ^ (-(γ r : ℂ) * Complex.I)‖) ^ 2 ≤
        10 * (∑ P ∈ S_P, (Ideal.absNorm P.asIdeal : ℝ) * ‖a P‖ ^ 2) *
          (((A₂ + 1) + 8 / (A₁ * ((1 - σ) * Real.log (modCond K 𝔪 T)) ^ 2)) * (R.card : ℝ) +
            C_err * (R.card : ℝ) ^ 2 * (modCond K 𝔪 T) ^ (2 * (A₀ : ℝ) + 18 - A₁ / 4)))
    (hDet : ∀ (S_P : Finset (HeightOneSpectrum (𝓞 K))),
      (∀ P : HeightOneSpectrum (𝓞 K),
        P ∈ S_P ↔ (modCond K 𝔪 T) ^ A₁ < (Ideal.absNorm P.asIdeal : ℝ) ∧
          (Ideal.absNorm P.asIdeal : ℝ) ≤ (modCond K 𝔪 T) ^ A₂) →
      (∀ (k : ℕ), 1 ≤ k → (k : ℝ) ≤ K_hi * ((1 - σ) * Real.log (modCond K 𝔪 T)) →
        ∑ P ∈ S_P, (Ideal.absNorm P.asIdeal : ℝ) * ‖primePolyCoeff (1 - σ) k P‖ ^ 2 ≤
          Real.exp (C_L2 * ((1 - σ) * Real.log (modCond K 𝔪 T)))) ∧
      (∀ (χ : GlobalNumberFields.RayClassCharacter 𝔪) {ρ₀ : ℂ},
        σ ≤ ρ₀.re → ρ₀.re < 1 → |ρ₀.im| ≤ T →
        heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character ρ₀ = 0 →
        ¬ (χ = 1 ∧ |ρ₀.im| ≤ 32 * (1 - σ)) →
        ∃ k ∈ Finset.Icc 1 ⌊K_hi * ((1 - σ) * Real.log (modCond K 𝔪 T))⌋₊,
          Real.exp (-C_det * ((1 - σ) * Real.log (modCond K 𝔪 T))) ≤
            ‖∑ P ∈ S_P, primePolyCoeff (1 - σ) k P * χ.toMultiplicativeIdealWeight P.asIdeal *
              (Ideal.absNorm P.asIdeal : ℂ) ^ (-(ρ₀.im : ℂ) * Complex.I)‖)) :
    (∑ᶠ χ : GlobalNumberFields.RayClassCharacter 𝔪,
      TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
        Set.univ (zeroBox σ T) : ℝ) ≤
      (15 + 340 * C_loc + 60 * K_hi * ((A₂ + 1) + 8 / (A₁ * lam₀ ^ 2)) * (15 + 20 * C_loc)) *
        (modCond K 𝔪 T) ^ ((2 * C_det + C_L2 + 2) * (1 - σ)) := by
  classical
  set M : ℝ := modCond K 𝔪 T
  set L : ℝ := Real.log M
  set η : ℝ := 1 - σ
  set lam : ℝ := η * L
  set B_diag : ℝ := (A₂ + 1) + 8 / (A₁ * lam₀ ^ 2)
  have hM_pos : 0 < M := by linarith
  have hlam_pos : 0 < lam := lt_of_lt_of_le hlam₀ hlam_ge
  have hσ_half : 1 / 2 ≤ σ := by linarith
  have hσ_lt1 : σ < 1 := by linarith
  have hA₂_pos : 0 < A₂ := by linarith
  have hBdiag_pos : 0 < B_diag := by positivity
  obtain ⟨S_P, hSP_iff⟩ := exists_prime_shell_finset K (M ^ A₁) (M ^ A₂)
  obtain ⟨hL2, hZeroDet⟩ := hDet S_P hSP_iff
  have hfin_char : (Set.univ : Set (GlobalNumberFields.RayClassCharacter 𝔪)).Finite := by
    have hF := finite_rayClassCharacter 𝔪
    exact Set.finite_univ
  set CharSet : Finset (GlobalNumberFields.RayClassCharacter 𝔪) := hfin_char.toFinset
  set N_J : ℤ := (⌈T / (2 * η)⌉₊ : ℤ) + 1
  set J : Finset ℤ := Finset.Icc (-N_J) N_J
  set S_pole : Set ℂ := {z : ℂ | z ∈ zeroBox σ T ∧ |z.im| ≤ 34 * η}
  let cellSet : GlobalNumberFields.RayClassCharacter 𝔪 → ℤ → Set ℂ := fun χ j ↦
    if χ = 1 then
      {z : ℂ | z ∈ zeroBox σ T ∧ 34 * η < |z.im| ∧
        2 * (j : ℝ) * η ≤ z.im ∧ z.im < 2 * ((j + 1 : ℤ) : ℝ) * η}
    else
      {z : ℂ | z ∈ zeroBox σ T ∧
        2 * (j : ℝ) * η ≤ z.im ∧ z.im < 2 * ((j + 1 : ℤ) : ℝ) * η}
  have hcell_sub_box (χ : GlobalNumberFields.RayClassCharacter 𝔪) (j : ℤ) :
      cellSet χ j ⊆ zeroBox σ T := by
    intro z hz; dsimp only [cellSet] at hz; split_ifs at hz <;> exact hz.1
  have hcell_im (χ : GlobalNumberFields.RayClassCharacter 𝔪) (j : ℤ) {z : ℂ}
      (hz : z ∈ cellSet χ j) :
      2 * (j : ℝ) * η ≤ z.im ∧ z.im < 2 * ((j + 1 : ℤ) : ℝ) * η := by
    dsimp only [cellSet] at hz; split_ifs at hz with h1
    · exact hz.2.2
    · exact hz.2
  have hcell_not_pole (χ : GlobalNumberFields.RayClassCharacter 𝔪) (j : ℤ) {z : ℂ}
      (hz : z ∈ cellSet χ j) : ¬ (χ = 1 ∧ |z.im| ≤ 32 * η) := by
    rintro ⟨rfl, hle⟩
    dsimp only [cellSet] at hz; simp only [ite_true] at hz; linarith [hz.2.1]
  have hfloor_mem_J {y : ℝ} (hy : |y| ≤ T) : ⌊y / (2 * η)⌋ ∈ J := by
    rw [Finset.mem_Icc]
    have h2η : 0 < 2 * η := by linarith
    have hceil : T / (2 * η) ≤ (⌈T / (2 * η)⌉₊ : ℝ) := Nat.le_ceil _
    have hy1 : -(T / (2 * η)) ≤ y / (2 * η) := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right (abs_le.mp hy).1 h2η.le
    have hy2 : y / (2 * η) ≤ T / (2 * η) :=
      div_le_div_of_nonneg_right (abs_le.mp hy).2 h2η.le
    have hfl_le : (⌊y / (2 * η)⌋ : ℝ) ≤ y / (2 * η) := Int.floor_le _
    have hfl_gt : y / (2 * η) - 1 < (⌊y / (2 * η)⌋ : ℝ) := Int.sub_one_lt_floor _
    have hlo_r : (-N_J : ℝ) < (⌊y / (2 * η)⌋ : ℝ) := by dsimp only [N_J]; push_cast; linarith
    have hhi_r : (⌊y / (2 * η)⌋ : ℝ) < (N_J : ℝ) := by dsimp only [N_J]; push_cast; linarith
    exact ⟨by exact_mod_cast hlo_r.le, by exact_mod_cast hhi_r.le⟩
  have hbox_cover (χ : GlobalNumberFields.RayClassCharacter 𝔪) :
      (TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
        Set.univ (zeroBox σ T) : ℝ) ≤
      (if χ = 1 then
        (TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
          Set.univ S_pole : ℝ)
      else 0) +
      ∑ j ∈ J, (TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
        Set.univ (cellSet χ j) : ℝ) := by
    let d := rayClassLFunctionData (PrimitiveRayClassCharacter.of χ)
    have hspec := heckeTateDataSpec_rayClassLFunctionData (PrimitiveRayClassCharacter.of χ)
    set f : ℂ → ℂ := heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character
    have hfin_cell (j : ℤ) : (cellSet χ j ∩ Function.support fun z ↦
        (MeromorphicOn.divisor f Set.univ z).toNat).Finite :=
      finite_support_zeroCount_of_bounded hspec ((isBounded_zeroBox σ T).subset (hcell_sub_box χ j))
    have hfin_U : ((⋃ j ∈ J, cellSet χ j) ∩ Function.support fun z ↦
        (MeromorphicOn.divisor f Set.univ z).toNat).Finite := by
      rw [Set.iUnion₂_inter]; exact J.finite_toSet.biUnion fun j _ ↦ hfin_cell j
    have hbiU := zeroCount_biUnion_le J (cellSet χ) (fun j _ ↦ hfin_cell j)
    by_cases hχ1 : χ = 1
    · subst hχ1; simp only [ite_true]
      have hfin_pole : (S_pole ∩ Function.support fun z ↦
          (MeromorphicOn.divisor f Set.univ z).toNat).Finite :=
        finite_support_zeroCount_of_bounded hspec ((isBounded_zeroBox σ T).subset fun _ hz ↦ hz.1)
      have hfin_all : ((S_pole ∪ ⋃ j ∈ J, cellSet 1 j) ∩ Function.support fun z ↦
          (MeromorphicOn.divisor f Set.univ z).toNat).Finite := by
        rw [Set.union_inter_distrib_right]; exact hfin_pole.union hfin_U
      have hsub : zeroBox σ T ⊆ S_pole ∪ ⋃ j ∈ J, cellSet 1 j := by
        intro z hz
        have hzim : |z.im| ≤ T := ((mem_zeroBox_iff σ T z).mp hz).2.2
        by_cases hp : |z.im| ≤ 34 * η
        · exact Or.inl ⟨hz, hp⟩
        · push Not at hp
          right
          refine Set.mem_iUnion₂.mpr ⟨⌊z.im / (2 * η)⌋, hfloor_mem_J hzim, ?_⟩
          dsimp only [cellSet]; simp only [ite_true]
          have h2η : 0 < 2 * η := by linarith
          refine ⟨hz, hp, ?_, ?_⟩
          · have h1 := (le_div_iff₀ h2η).mp (Int.floor_le (z.im / (2 * η)))
            linarith
          · have h2 := (div_lt_iff₀ h2η).mp (Int.lt_floor_add_one (z.im / (2 * η)))
            push_cast; linarith
      have hnat : TauCeti.zeroCount f Set.univ (zeroBox σ T) ≤
          TauCeti.zeroCount f Set.univ S_pole +
            ∑ j ∈ J, TauCeti.zeroCount f Set.univ (cellSet 1 j) :=
        (TauCeti.zeroCount_mono hsub hfin_all).trans
          ((zeroCount_union_le hfin_pole hfin_U).trans (Nat.add_le_add_left hbiU _))
      exact_mod_cast hnat
    · simp only [hχ1, ite_false, zero_add]
      have hsub : zeroBox σ T ⊆ ⋃ j ∈ J, cellSet χ j := by
        intro z hz
        have hzim : |z.im| ≤ T := ((mem_zeroBox_iff σ T z).mp hz).2.2
        refine Set.mem_iUnion₂.mpr ⟨⌊z.im / (2 * η)⌋, hfloor_mem_J hzim, ?_⟩
        dsimp only [cellSet]; simp only [hχ1, ite_false]
        have h2η : 0 < 2 * η := by linarith
        refine ⟨hz, ?_, ?_⟩
        · have h1 := (le_div_iff₀ h2η).mp (Int.floor_le (z.im / (2 * η)))
          linarith
        · have h2 := (div_lt_iff₀ h2η).mp (Int.lt_floor_add_one (z.im / (2 * η)))
          push_cast; linarith
      have hnat : TauCeti.zeroCount f Set.univ (zeroBox σ T) ≤
          ∑ j ∈ J, TauCeti.zeroCount f Set.univ (cellSet χ j) :=
        (TauCeti.zeroCount_mono hsub hfin_U).trans hbiU
      exact_mod_cast hnat
  set Active : Finset (GlobalNumberFields.RayClassCharacter 𝔪 × ℤ) :=
    (CharSet ×ˢ J).filter (fun p ↦
      TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of p.1).character)
        Set.univ (cellSet p.1 p.2) ≠ 0)
  have htotal_split : (∑ᶠ χ : GlobalNumberFields.RayClassCharacter 𝔪,
        TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
          Set.univ (zeroBox σ T) : ℝ) ≤
      (TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of
        (1 : GlobalNumberFields.RayClassCharacter 𝔪)).character) Set.univ S_pole : ℝ) +
      ∑ p ∈ Active,
        (TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of p.1).character)
          Set.univ (cellSet p.1 p.2) : ℝ) := by
    have hfinsum_eq : (∑ᶠ χ : GlobalNumberFields.RayClassCharacter 𝔪,
          (TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
            Set.univ (zeroBox σ T) : ℝ)) =
        ∑ χ ∈ CharSet, (TauCeti.zeroCount
          (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
          Set.univ (zeroBox σ T) : ℝ) :=
      finsum_eq_sum_of_support_subset _ fun χ _ ↦ hfin_char.mem_toFinset.mpr trivial
    rw [hfinsum_eq]
    have h1_mem : (1 : GlobalNumberFields.RayClassCharacter 𝔪) ∈ CharSet :=
      hfin_char.mem_toFinset.mpr trivial
    calc (∑ χ ∈ CharSet, (TauCeti.zeroCount
            (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
            Set.univ (zeroBox σ T) : ℝ))
        ≤ ∑ χ ∈ CharSet, ((if χ = 1 then (TauCeti.zeroCount
              (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
              Set.univ S_pole : ℝ) else 0) +
            ∑ j ∈ J, (TauCeti.zeroCount
              (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
              Set.univ (cellSet χ j) : ℝ)) :=
          Finset.sum_le_sum fun χ _ ↦ hbox_cover χ
      _ = (TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of
            (1 : GlobalNumberFields.RayClassCharacter 𝔪)).character) Set.univ S_pole : ℝ) +
          ∑ p ∈ CharSet ×ˢ J, (TauCeti.zeroCount
            (heckeLFunctionC (PrimitiveRayClassCharacter.of p.1).character)
            Set.univ (cellSet p.1 p.2) : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' CharSet 1, ite_eq_left h1_mem,
            Finset.sum_product]
      _ = (TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of
            (1 : GlobalNumberFields.RayClassCharacter 𝔪)).character) Set.univ S_pole : ℝ) +
          ∑ p ∈ Active, (TauCeti.zeroCount
            (heckeLFunctionC (PrimitiveRayClassCharacter.of p.1).character)
            Set.univ (cellSet p.1 p.2) : ℝ) := by
          congr 1; symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
          have h0 : TauCeti.zeroCount
              (heckeLFunctionC (PrimitiveRayClassCharacter.of p.1).character)
              Set.univ (cellSet p.1 p.2) = 0 := by
            by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hp, hne⟩)
          simp [h0]
  have hpole_bd : (TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of
        (1 : GlobalNumberFields.RayClassCharacter 𝔪)).character) Set.univ S_pole : ℝ) ≤
      15 + 340 * C_loc * lam := by
    let d1 := rayClassLFunctionData
      (PrimitiveRayClassCharacter.of (1 : GlobalNumberFields.RayClassCharacter 𝔪))
    have hspec1 := heckeTateDataSpec_rayClassLFunctionData
      (PrimitiveRayClassCharacter.of (1 : GlobalNumberFields.RayClassCharacter 𝔪))
    set W0 : Set ℂ := {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ |z.im - 0| ≤ 34 * η}
    have hW0_bdd : Bornology.IsBounded W0 := by
      refine (isBounded_zeroBox σ (34 * η)).subset fun z hz ↦ ?_
      rw [mem_zeroBox_iff]
      exact ⟨hz.1, hz.2.1, by simpa using hz.2.2⟩
    have hsub : S_pole ⊆ W0 := fun z hz ↦ by
      have hzb := (mem_zeroBox_iff σ T z).mp hz.1
      exact ⟨hzb.1, hzb.2.1, by simpa using hz.2⟩
    have hmono : (TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of
          (1 : GlobalNumberFields.RayClassCharacter 𝔪)).character) Set.univ S_pole : ℝ) ≤
        (TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of
          (1 : GlobalNumberFields.RayClassCharacter 𝔪)).character) Set.univ W0 : ℝ) := by
      exact_mod_cast TauCeti.zeroCount_mono hsub
        (finite_support_zeroCount_of_bounded hspec1 hW0_bdd)
    have hloc := hLoc 1 (σ' := σ) (r := 34 * η) (t := 0)
      hσ_half hσ_lt1 (by linarith) (by linarith) (by linarith) (by simp; linarith)
    calc (TauCeti.zeroCount _ Set.univ S_pole : ℝ)
        ≤ (TauCeti.zeroCount _ Set.univ W0 : ℝ) := hmono
      _ ≤ 15 + 10 * C_loc * (34 * η) * L := hloc
      _ = 15 + 340 * C_loc * lam := by dsimp only [lam]; ring
  have hactive_ex (p : GlobalNumberFields.RayClassCharacter 𝔪 × ℤ) (hp : p ∈ Active) :
      ∃ (γ : ℝ) (k : ℕ),
        |γ| ≤ T ∧
        2 * (p.2 : ℝ) * η ≤ γ ∧ γ < 2 * ((p.2 + 1 : ℤ) : ℝ) * η ∧
        k ∈ Finset.Icc 1 ⌊K_hi * lam⌋₊ ∧
        Real.exp (-C_det * lam) ≤
          ‖∑ P ∈ S_P, primePolyCoeff η k P * p.1.toMultiplicativeIdealWeight P.asIdeal *
            (Ideal.absNorm P.asIdeal : ℂ) ^ (-(γ : ℂ) * Complex.I)‖ ∧
        (TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of p.1).character)
          Set.univ (cellSet p.1 p.2) : ℝ) ≤ 15 + 20 * C_loc * lam := by
    let d := rayClassLFunctionData (PrimitiveRayClassCharacter.of p.1)
    have hspec := heckeTateDataSpec_rayClassLFunctionData (PrimitiveRayClassCharacter.of p.1)
    have hne0 : TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of p.1).character)
        Set.univ (cellSet p.1 p.2) ≠ 0 := (Finset.mem_filter.mp hp).2
    have hfin_cell := finite_support_zeroCount_of_bounded hspec
      ((isBounded_zeroBox σ T).subset (hcell_sub_box p.1 p.2))
    rw [ne_eq, TauCeti.zeroCount_eq_zero_iff hfin_cell, not_forall] at hne0
    obtain ⟨ρ₀, hρ₀_imp⟩ := hne0
    push Not at hρ₀_imp
    obtain ⟨hρ₀_cell, hρ₀_pos⟩ := hρ₀_imp
    have hρ₀_box : ρ₀ ∈ zeroBox σ T := hcell_sub_box p.1 p.2 hρ₀_cell
    have hρ₀_b := (mem_zeroBox_iff σ T ρ₀).mp hρ₀_box
    obtain ⟨hcs, hzero⟩ := mem_criticalStrip_and_eq_zero_of_divisor_pos hspec
      (by linarith : 0 < σ) hρ₀_box hρ₀_pos
    have hcs' := (mem_criticalStrip_iff ρ₀).mp hcs
    have hρ₀_im := hcell_im p.1 p.2 hρ₀_cell
    have hnot_pole := hcell_not_pole p.1 p.2 hρ₀_cell
    obtain ⟨k, hk_mem, hk_det⟩ := hZeroDet p.1 hρ₀_b.1 hcs'.2 hρ₀_b.2.2 hzero hnot_pole
    have hcell_loc : (TauCeti.zeroCount
        (heckeLFunctionC (PrimitiveRayClassCharacter.of p.1).character)
        Set.univ (cellSet p.1 p.2) : ℝ) ≤ 15 + 20 * C_loc * lam := by
      set Wp : Set ℂ := {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ |z.im - ρ₀.im| ≤ 2 * η}
      have hWp_bdd : Bornology.IsBounded Wp := by
        refine (isBounded_zeroBox σ (|ρ₀.im| + 2 * η)).subset fun z hz ↦ ?_
        rw [mem_zeroBox_iff]
        have htri : |z.im| ≤ |z.im - ρ₀.im| + |ρ₀.im| := by
          simpa [sub_add_cancel] using abs_add_le (z.im - ρ₀.im) ρ₀.im
        exact ⟨hz.1, hz.2.1, by linarith [hz.2.2]⟩
      have hsub_Wp : cellSet p.1 p.2 ⊆ Wp := by
        intro z hz
        have hzb := (mem_zeroBox_iff σ T z).mp (hcell_sub_box p.1 p.2 hz)
        have hzim := hcell_im p.1 p.2 hz
        refine ⟨hzb.1, hzb.2.1, abs_le.mpr ⟨?_, ?_⟩⟩
        · push_cast at hρ₀_im; linarith [hzim.1, hρ₀_im.2]
        · push_cast at hzim; linarith [hzim.2, hρ₀_im.1]
      have hmono : (TauCeti.zeroCount
            (heckeLFunctionC (PrimitiveRayClassCharacter.of p.1).character)
            Set.univ (cellSet p.1 p.2) : ℝ) ≤
          (TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of p.1).character)
            Set.univ Wp : ℝ) := by
        exact_mod_cast TauCeti.zeroCount_mono hsub_Wp
          (finite_support_zeroCount_of_bounded hspec hWp_bdd)
      have hloc := hLoc p.1 (σ' := σ) (r := 2 * η) (t := ρ₀.im)
        hσ_half hσ_lt1 (by linarith) (by linarith) (by linarith) hρ₀_b.2.2
      calc (TauCeti.zeroCount _ Set.univ (cellSet p.1 p.2) : ℝ)
          ≤ (TauCeti.zeroCount _ Set.univ Wp : ℝ) := hmono
        _ ≤ 15 + 10 * C_loc * (2 * η) * L := hloc
        _ = 15 + 20 * C_loc * lam := by dsimp only [lam]; ring
    exact ⟨ρ₀.im, k, hρ₀_b.2.2, hρ₀_im.1, hρ₀_im.2, hk_mem, hk_det, hcell_loc⟩
  let γFn : GlobalNumberFields.RayClassCharacter 𝔪 × ℤ → ℝ := fun p ↦
    if hp : p ∈ Active then (hactive_ex p hp).choose else 0
  let kFn : GlobalNumberFields.RayClassCharacter 𝔪 × ℤ → ℕ := fun p ↦
    if hp : p ∈ Active then (hactive_ex p hp).choose_spec.choose else 0
  have hactive_spec (p : GlobalNumberFields.RayClassCharacter 𝔪 × ℤ) (hp : p ∈ Active) :
      |γFn p| ≤ T ∧
      2 * (p.2 : ℝ) * η ≤ γFn p ∧ γFn p < 2 * ((p.2 + 1 : ℤ) : ℝ) * η ∧
      kFn p ∈ Finset.Icc 1 ⌊K_hi * lam⌋₊ ∧
      Real.exp (-C_det * lam) ≤
        ‖∑ P ∈ S_P, primePolyCoeff η (kFn p) P * p.1.toMultiplicativeIdealWeight P.asIdeal *
          (Ideal.absNorm P.asIdeal : ℂ) ^ (-(γFn p : ℂ) * Complex.I)‖ ∧
      (TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of p.1).character)
        Set.univ (cellSet p.1 p.2) : ℝ) ≤ 15 + 20 * C_loc * lam := by
    simp only [γFn, kFn, hp, ↓reduceDIte]
    exact (hactive_ex p hp).choose_spec.choose_spec
  set Res_set : Finset ℤ := Finset.Icc 0 2
  set K_set : Finset ℕ := Finset.Icc 1 ⌊K_hi * lam⌋₊
  let R_bkt : ℤ → ℕ → Finset (GlobalNumberFields.RayClassCharacter 𝔪 × ℤ) := fun res k ↦
    Active.filter (fun p ↦ p.2 % 3 = res ∧ kFn p = k)
  have hbkt_card_le (res : ℤ) (k : ℕ) (hk : k ∈ K_set) :
      ((R_bkt res k).card : ℝ) ≤ 20 * B_diag * Real.exp ((2 * C_det + C_L2) * lam) := by
    have hR_sub : R_bkt res k ⊆ Active := Finset.filter_subset _ _
    have hR_γ : ∀ r ∈ R_bkt res k, |γFn r| ≤ T := fun r hr ↦ (hactive_spec r (hR_sub hr)).1
    have hR_sp : ∀ r ∈ R_bkt res k, ∀ s ∈ R_bkt res k, r ≠ s → r.1 = s.1 →
        2 * η ≤ |γFn r - γFn s| := by
      intro r hr s hs hne hχeq
      have hr_mod : r.2 % 3 = res := (Finset.mem_filter.mp hr).2.1
      have hs_mod : s.2 % 3 = res := (Finset.mem_filter.mp hs).2.1
      have hne2 : r.2 ≠ s.2 := fun h2 ↦ hne (Prod.ext hχeq h2)
      have hr_im := (hactive_spec r (hR_sub hr)).2
      have hs_im := (hactive_spec s (hR_sub hs)).2
      have hgap : r.2 + 3 ≤ s.2 ∨ s.2 + 3 ≤ r.2 := by omega
      rcases hgap with hlt | hgt
      · have hcast : ((r.2 + 1 : ℤ) : ℝ) + 2 ≤ (s.2 : ℝ) := by
          exact_mod_cast (show r.2 + 1 + 2 ≤ s.2 by omega)
        have hdiff : 2 * η ≤ γFn s - γFn r := by nlinarith [hr_im.2.1, hs_im.1]
        exact hdiff.trans (by rw [← abs_neg, neg_sub]; exact le_abs_self _)
      · have hcast : ((s.2 + 1 : ℤ) : ℝ) + 2 ≤ (r.2 : ℝ) := by
          exact_mod_cast (show s.2 + 1 + 2 ≤ r.2 by omega)
        have hdiff : 2 * η ≤ γFn r - γFn s := by nlinarith [hs_im.2.1, hr_im.1]
        exact hdiff.trans (le_abs_self _)
    have hk_bounds : 1 ≤ k ∧ (k : ℝ) ≤ K_hi * lam := by
      rw [Finset.mem_Icc] at hk
      exact ⟨hk.1, (Nat.le_floor_iff (by positivity)).mp hk.2⟩
    have hdet_r : ∀ r ∈ R_bkt res k, Real.exp (-C_det * lam) ≤
        ‖∑ P ∈ S_P, primePolyCoeff η k P * r.1.toMultiplicativeIdealWeight P.asIdeal *
          (Ideal.absNorm P.asIdeal : ℂ) ^ (-(γFn r : ℂ) * Complex.I)‖ := by
      intro r hr
      have hk_eq : kFn r = k := (Finset.mem_filter.mp hr).2.2
      have h := (hactive_spec r (hR_sub hr)).2.2.2.2.1
      rwa [hk_eq] at h
    exact bucket_card_le_of_large_sieve hC_err hlam₀ hD_err2 hD_err_bd hA₁_eq hA₁_pos hA₂_pos
      hM2 hη_exp hlam_ge S_P k (hL2 k hk_bounds.1 hk_bounds.2) (R_bkt res k) γFn hdet_r
      (hSieve (R_bkt res k) Prod.fst γFn hR_γ hR_sp S_P
        (fun P hP ↦ (hSP_iff P).mp hP) (primePolyCoeff η k))
  have hActive_sub : Active ⊆ (Res_set ×ˢ K_set).biUnion (fun rk ↦ R_bkt rk.1 rk.2) := by
    intro p hp
    refine Finset.mem_biUnion.mpr ⟨(p.2 % 3, kFn p), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [Finset.mem_Icc]
      exact ⟨Int.emod_nonneg p.2 (by norm_num),
        by have := Int.emod_lt_of_pos p.2 (by norm_num : (0 : ℤ) < 3); omega⟩
    · exact (hactive_spec p hp).2.2.2.1
    · exact Finset.mem_filter.mpr ⟨hp, rfl, rfl⟩
  have hActive_card : (Active.card : ℝ) ≤
      60 * K_hi * B_diag * lam * Real.exp ((2 * C_det + C_L2) * lam) := by
    have h1 : Active.card ≤ ∑ rk ∈ Res_set ×ˢ K_set, (R_bkt rk.1 rk.2).card :=
      (Finset.card_le_card hActive_sub).trans Finset.card_biUnion_le
    have h2 : (Active.card : ℝ) ≤ ∑ rk ∈ Res_set ×ˢ K_set, ((R_bkt rk.1 rk.2).card : ℝ) := by
      exact_mod_cast h1
    have h3 : ∑ rk ∈ Res_set ×ˢ K_set, ((R_bkt rk.1 rk.2).card : ℝ) ≤
        ((Res_set ×ˢ K_set).card : ℝ) * (20 * B_diag * Real.exp ((2 * C_det + C_L2) * lam)) := by
      calc ∑ rk ∈ Res_set ×ˢ K_set, ((R_bkt rk.1 rk.2).card : ℝ)
          ≤ ∑ _ ∈ Res_set ×ˢ K_set, (20 * B_diag * Real.exp ((2 * C_det + C_L2) * lam)) :=
            Finset.sum_le_sum fun rk hrk ↦ hbkt_card_le rk.1 rk.2 (Finset.mem_product.mp hrk).2
        _ = ((Res_set ×ˢ K_set).card : ℝ) *
              (20 * B_diag * Real.exp ((2 * C_det + C_L2) * lam)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hRes_card : Res_set.card = 3 := by decide
    have hK_card : K_set.card = ⌊K_hi * lam⌋₊ := by
      dsimp only [K_set]; rw [Nat.card_Icc]; omega
    have hprod_card : ((Res_set ×ˢ K_set).card : ℝ) ≤ 3 * (K_hi * lam) := by
      rw [Finset.card_product, hRes_card, hK_card, Nat.cast_mul, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)
    calc (Active.card : ℝ)
        ≤ ((Res_set ×ˢ K_set).card : ℝ) *
            (20 * B_diag * Real.exp ((2 * C_det + C_L2) * lam)) := h2.trans h3
      _ ≤ (3 * (K_hi * lam)) * (20 * B_diag * Real.exp ((2 * C_det + C_L2) * lam)) :=
          mul_le_mul_of_nonneg_right hprod_card (by positivity)
      _ = 60 * K_hi * B_diag * lam * Real.exp ((2 * C_det + C_L2) * lam) := by ring
  have hsum_active : ∑ p ∈ Active,
        (TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of p.1).character)
          Set.univ (cellSet p.1 p.2) : ℝ) ≤
      (Active.card : ℝ) * (15 + 20 * C_loc * lam) := by
    calc ∑ p ∈ Active, (TauCeti.zeroCount
            (heckeLFunctionC (PrimitiveRayClassCharacter.of p.1).character)
            Set.univ (cellSet p.1 p.2) : ℝ)
        ≤ ∑ _ ∈ Active, (15 + 20 * C_loc * lam) :=
          Finset.sum_le_sum fun p hp ↦ (hactive_spec p hp).2.2.2.2.2
      _ = (Active.card : ℝ) * (15 + 20 * C_loc * lam) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hexp_rpow : Real.exp ((2 * C_det + C_L2 + 2) * lam) = M ^ ((2 * C_det + C_L2 + 2) * η) := by
    rw [Real.rpow_def_of_pos hM_pos]; dsimp only [lam, L]; congr 1; ring
  have hpoly := poly_lam_absorb hC_loc1 hKhi1 hBdiag_pos hCdet1 hCL2_1 hlam_pos
  have hstep : (15 + 340 * C_loc * lam) + (Active.card : ℝ) * (15 + 20 * C_loc * lam) ≤
      (15 + 340 * C_loc * lam) +
        (60 * K_hi * B_diag * lam * Real.exp ((2 * C_det + C_L2) * lam)) *
          (15 + 20 * C_loc * lam) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right hActive_card
      (show 0 ≤ 15 + 20 * C_loc * lam by positivity))
  rw [← hexp_rpow]
  exact htotal_split.trans ((add_le_add hpole_bd hsum_active).trans (hstep.trans hpoly))

/-! ### 5. Unconditional Log-Free Zero Density Theorem -/

/-- **Part 4(i): Unconditional Log-Free Zero Density Theorem for Hecke `L`-Functions**.
Unconditionally, there exist absolute constants `0 < δ₁ < 1 / 2`, `C₁ > 0`, and `c₁ ≥ 1` such
that for every number field `K`, every modulus `𝔪`, and all `1 - δ₁ ≤ σ < 1`, `1 ≤ T`,
```
∑ᶠ χ : RayClassCharacter 𝔪, N(σ, T; χ) ≤ C₁ * (|d_K| * N(𝔪_f) * n^n * T^n)^{c₁ (1 - σ)}.
``` -/
theorem weiss_zero_density_unconditional :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ < 1 / 2 ∧
      ∃ C₁ > (0 : ℝ), ∃ c₁ : ℝ, 1 ≤ c₁ ∧
        ∀ (K : Type) [Field K] [NumberField K] (𝔪 : GlobalNumberFields.Modulus K) (σ T : ℝ),
          1 - δ₁ ≤ σ → σ < 1 → 1 ≤ T →
            (∑ᶠ χ : GlobalNumberFields.RayClassCharacter 𝔪,
              TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
                Set.univ (zeroBox σ T) : ℝ) ≤
              C₁ * ((((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
                (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) *
                T ^ Module.finrank ℚ K) ^ (c₁ * (1 - σ)) := by
  let hHT : ∀ (K : Type) [Field K] [NumberField K] (χ : PrimitiveRayClassCharacter K),
      ∃ d : AnalyticLFunctionData, HeckeTateDataSpec K χ d :=
    fun _ _ _ χ ↦ ⟨rayClassLFunctionData χ, heckeTateDataSpec_rayClassLFunctionData χ⟩
  obtain ⟨C_mel, hC_mel, hMelAll⟩ := hecke_mellin_bounds hHT
  have hMellin : MellinPart1Hyp C_mel := fun K _ _ 𝔪 ↦ (hMelAll K 𝔪).1
  obtain ⟨A₀, C_err, hA₀1, hC_err, hSieveAll⟩ := selberg_large_sieve_prime_mean hC_mel hMellin
  obtain ⟨C_LO, c_ZFR, hC_LO, hc_ZFR, hZfrAll⟩ := weiss_zero_free_region_and_band_counts hHT
  obtain ⟨C_loc, hC_loc1, hLocAll⟩ := zeroCount_disk_and_sum_inv_sq_le
  set lam₀ : ℝ := c_ZFR / 4
  have hlam₀ : 0 < lam₀ := by positivity
  set D_err : ℝ := max 2 (2 + Real.log (20 * C_err) / Real.log 2)
  have hD_err2 : 2 ≤ D_err := le_max_left _ _
  have hD_err_bd : 10 * C_err * (2 : ℝ) ^ (1 - D_err) ≤ 1 / 2 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hD_ge : 2 + Real.log (20 * C_err) / Real.log 2 ≤ D_err := le_max_right _ _
    have hlog_le : Real.log (20 * C_err) ≤ (D_err - 1) * Real.log 2 := by
      have h1 : Real.log (20 * C_err) / Real.log 2 ≤ D_err - 2 := by linarith
      have h2 := (div_le_iff₀ hlog2).mp h1
      linarith
    have hpow_ge : 20 * C_err ≤ (2 : ℝ) ^ (D_err - 1) := by
      rw [Real.rpow_def_of_pos zero_lt_two]
      calc 20 * C_err = Real.exp (Real.log (20 * C_err)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp ((D_err - 1) * Real.log 2) := Real.exp_le_exp.mpr hlog_le
        _ = Real.exp (Real.log 2 * (D_err - 1)) := by ring_nf
    have hinv : (2 : ℝ) ^ (1 - D_err) * (2 : ℝ) ^ (D_err - 1) = 1 := by
      rw [← Real.rpow_add zero_lt_two, show (1 - D_err) + (D_err - 1) = 0 by ring, Real.rpow_zero]
    have hmul : 20 * C_err * (2 : ℝ) ^ (1 - D_err) ≤ 1 := by
      calc 20 * C_err * (2 : ℝ) ^ (1 - D_err)
          ≤ (2 : ℝ) ^ (D_err - 1) * (2 : ℝ) ^ (1 - D_err) :=
            mul_le_mul_of_nonneg_right hpow_ge (Real.rpow_nonneg zero_lt_two.le _)
        _ = 1 := by rw [mul_comm, hinv]
    linarith
  set A₁ : ℝ := 4 * (2 * (A₀ : ℝ) + 18 + D_err)
  have hA₀_ge1 : (1 : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast hA₀1
  have hA₁_ge1 : 1 ≤ A₁ := by dsimp only [A₁]; linarith
  have hA₁_ge2A₀ : 2 * (A₀ : ℝ) ≤ A₁ := by dsimp only [A₁]; linarith
  have hA₁_eq : 2 * (A₀ : ℝ) + 18 - A₁ / 4 = -D_err := by dsimp only [A₁]; ring
  obtain ⟨A₂, K_hi, C_det, C_L2, hA₂_ge, hKhi1, hCdet1, hCL2_1, hDetAll⟩ :=
    exists_prime_poly_large_of_zero hA₁_ge1 hlam₀
  set δ₁ : ℝ := min (1 / 200) (1 / (2 * C_det + C_L2))
  have hδ₁_pos : 0 < δ₁ := lt_min (by norm_num) (by positivity)
  have hδ₁_lt : δ₁ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  set c₁ : ℝ := 2 * C_det + C_L2 + 2
  have hc₁_ge1 : 1 ≤ c₁ := by dsimp only [c₁]; linarith
  set B_diag : ℝ := (A₂ + 1) + 8 / (A₁ * lam₀ ^ 2)
  set C_large : ℝ := 15 + 340 * C_loc + 60 * K_hi * B_diag * (15 + 20 * C_loc)
  set C₁ : ℝ := max (max 1 (2 * C_LO * Real.log 4 + 1)) C_large
  have hC₁_ge1 : 1 ≤ C₁ := le_trans (le_max_left _ _) (le_max_left _ _)
  refine ⟨δ₁, hδ₁_pos, hδ₁_lt, C₁, by linarith, c₁, hc₁_ge1, ?_⟩
  intro K _ _ 𝔪 σ T hσ_lo hσ_hi hT
  set n : ℕ := Module.finrank ℚ K
  set Q : ℕ := (NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart * n ^ n
  set M : ℝ := modCond K 𝔪 T
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by
    exact_mod_cast (Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))
      (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp 𝔪.finitePart_ne_zero)))
      (Nat.pow_pos Module.finrank_pos) : 0 < Q)
  have hM1 : 1 ≤ M := by
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ (Q : ℝ) * T ^ n := mul_le_mul hQ1 (one_le_pow₀ hT) zero_le_one (by linarith)
  have hrpow_ge1 : 1 ≤ M ^ (c₁ * (1 - σ)) :=
    Real.one_le_rpow hM1 (mul_nonneg (by linarith) (by linarith))
  have hσ_pos : 0 < σ := by linarith [min_le_left (1 / 200) (1 / (2 * C_det + C_L2))]
  obtain ⟨hBand, _, _, _, hexc⟩ := hZfrAll K 𝔪
  by_cases hM2 : 2 ≤ M
  · by_cases hlam : lam₀ ≤ (1 - σ) * Real.log M
    · have hη_small : 1 - σ ≤ 1 / 200 := by
        have := min_le_left (1 / 200 : ℝ) (1 / (2 * C_det + C_L2))
        linarith
      have hη_exp : (2 * C_det + C_L2) * (1 - σ) ≤ 1 := by
        have hle : 1 - σ ≤ 1 / (2 * C_det + C_L2) := by
          have := min_le_right (1 / 200 : ℝ) (1 / (2 * C_det + C_L2))
          linarith
        have hpos : 0 < 2 * C_det + C_L2 := by linarith
        exact (le_div_iff₀' hpos).mp hle
      have hLoc_inst : ∀ (χ : GlobalNumberFields.RayClassCharacter 𝔪) {σ' r t : ℝ},
          1 / 2 ≤ σ' → σ' < 1 → 0 < r → r ≤ 1 / 4 → 1 - σ' ≤ r → |t| ≤ T →
          (TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
            Set.univ {z : ℂ | σ' ≤ z.re ∧ z.re ≤ 1 ∧ |z.im - t| ≤ r} : ℝ) ≤
            15 + 10 * C_loc * r * Real.log M := by
        intro χ σ' r t h1 h2 h3 h4 h5 h6
        exact (hLocAll K 𝔪 χ T hT hM2 (rayClassLFunctionData (PrimitiveRayClassCharacter.of χ))
          (heckeTateDataSpec_rayClassLFunctionData _)).2.2.2.1 h1 h2 h3 h4 h5 h6
      have hDet_inst := hDetAll K 𝔪 T σ hT hM2 (by linarith) hσ_hi hlam
      have hbd := zero_density_case_large_lam hC_err hC_loc1 hlam₀ hD_err2 hD_err_bd
        hA₁_eq (by linarith) hA₂_ge hKhi1 hCdet1 hCL2_1 𝔪 hT hM2
        (by linarith) hη_small hη_exp hlam hLoc_inst
        (fun R χ γ h1 h2 S_P h3 a ↦
          hSieveAll K 𝔪 T A₁ A₂ (1 - σ) hT hM2 hA₁_ge2A₀ hA₂_ge (by linarith)
            R χ γ h1 h2 S_P h3 a) hDet_inst
      have hCl_le : C_large ≤ C₁ := le_max_right _ _
      exact hbd.trans (mul_le_mul_of_nonneg_right hCl_le (Real.rpow_nonneg (by linarith) _))
    · push Not at hlam
      have hbd := zero_density_case_small_lam 𝔪 hexc hσ_pos hT hM2 hlam
      calc (∑ᶠ χ : GlobalNumberFields.RayClassCharacter 𝔪,
              TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
                Set.univ (zeroBox σ T) : ℝ)
          ≤ 1 := hbd
        _ ≤ C₁ * M ^ (c₁ * (1 - σ)) := by nlinarith
  · push Not at hM2
    have hbd := zero_density_case_small_M 𝔪 hBand hσ_pos hT hM2
    have hle_C₁ : 2 * C_LO * Real.log 4 ≤ C₁ := by
      have h1 : 2 * C_LO * Real.log 4 + 1 ≤ max 1 (2 * C_LO * Real.log 4 + 1) := le_max_right _ _
      have h2 : max 1 (2 * C_LO * Real.log 4 + 1) ≤ C₁ := le_max_left _ _
      linarith
    have hC₁_nn : 0 ≤ C₁ := by linarith
    calc (∑ᶠ χ : GlobalNumberFields.RayClassCharacter 𝔪,
            TauCeti.zeroCount (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
              Set.univ (zeroBox σ T) : ℝ)
        ≤ 2 * C_LO * Real.log 4 := hbd
      _ ≤ C₁ := hle_C₁
      _ ≤ C₁ * M ^ (c₁ * (1 - σ)) := le_mul_of_one_le_right hC₁_nn hrpow_ge1

end TauCeti.LFunctions

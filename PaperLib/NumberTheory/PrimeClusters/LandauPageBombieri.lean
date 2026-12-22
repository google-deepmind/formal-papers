/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.PrimeClusters.CompositeVaughan

import PaperLib.NumberTheory.PrimeClusters.LandauPageExceptional
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient

/-!
# Landau–Page Exceptional-Modulus Bombieri–Vinogradov Equidistribution

This module combines the Landau–Page exceptional-modulus theorem
(`PaperLib.DirichletCharacter.exists_landauPage_exceptional_modulus`) with the composite-modulus
Vaughan mean-value estimate (`Chebyshev.exists_sum_composite_primitive_psiTwist_le`) to establish
unconditional Landau–Page Bombieri–Vinogradov equidistribution theorems under standard Lean axioms
for `Chebyshev.maxPsiModError` (for $y \ge \sqrt{x}$) and `Nat.maxPrimeCountingModError` (for
$z \ge x$) over moduli $1 \le q \le Q$ coprime to the exceptional prime $B$ (either $B = 1$ or
prime $B > \log\log x$), together with the elementary totient-ratio bound
$|\varphi(B)/B - 1| \le 1/B$ and the general exponential-saving window bound for
$0 \le \theta < 1/2$, $1 \le C_z$, $\beta_1, \beta_2 \ge 0$,
$Q \le x^\theta (\log x)^{\beta_1}$, and $x \le z \le C_z x (\log x)^{\beta_2}$.

## Main results

- `PaperLib.Chebyshev.maxPsiModError_le_sum_primitive`: general composite-modulus
  character-orthogonality and conductor-reduction bound for `Chebyshev.maxPsiModError`.
- `PaperLib.Chebyshev.exists_landauPage_coprime_sum_maxPsiModError_le`: Landau–Page
  Bombieri–Vinogradov mean-value bound for `Chebyshev.maxPsiModError` over $1 \le q \le Q$ with
  $(q, B) = 1$ and $y \ge \sqrt{x}$.
- `PaperLib.Nat.abs_totient_div_self_sub_one_le_inv`: elementary bound $|\varphi(B)/B - 1| \le 1/B$
  whenever $B = 1$ or $B$ is prime.
- `PaperLib.Nat.exists_landauPage_coprime_sum_maxPrimeCountingModError_le`: Landau–Page
  Bombieri–Vinogradov mean-value bound for `Nat.maxPrimeCountingModError` over $1 \le q \le Q$ with
  $(q, B) = 1$ and $z \ge x$.
- `PaperLib.Nat.exists_landauPage_coprime_rpow_window_le`: exponential-saving bound
  $O(x \exp(-c\sqrt{\log x}))$ for `Nat.maxPrimeCountingModError` over
  $1 \le q \le x^\theta (\log x)^{\beta_1}$ with $(q, B) = 1$ and
  $x \le z \le C_z x (\log x)^{\beta_2}$.

## References

- Harold Davenport (1980), *Multiplicative Number Theory*, Springer,
  doi:10.1007/978-1-4757-5927-3.
- John Friedlander and Henryk Iwaniec (2010), *Opera de Cribro*, AMS,
  doi:10.1090/coll/057.
- Hugh L. Montgomery and Robert C. Vaughan (1973), *The large sieve*, Mathematika,
  doi:10.1112/s0025579300004708.
- Hugh L. Montgomery and Robert C. Vaughan (2006), *Multiplicative Number Theory I*,
  Cambridge University Press, doi:10.1017/cbo9780511618314.
- James Maynard (2016), *Dense clusters of primes in subsets*, Compositio Mathematica,
  doi:10.1112/s0010437x16007296.
* Yong-Gao Chen, Yuchen Ding, *Quantitative results of the Romanov type representation
  functions*, arXiv:2204.12287 (2022) (source licensed under CC BY 4.0).

## Tags

Bombieri–Vinogradov theorem, Landau–Page theorem, arithmetic progressions, prime clusters
-/

public section

open ArithmeticFunction Complex Finset Filter MeasureTheory Real
open DirichletCharacter (IsPrimitive)
open scoped DirichletCharacter

/-! ### Composite-modulus character reduction and totient-reciprocal moment -/

private lemma sum_Icc_inv_totient_le {X : ℝ} (hX : 1 ≤ X) :
    ∑ r ∈ Icc 1 ⌊X⌋₊, (r.totient : ℝ)⁻¹ ≤
      Nat.divisorTotientSecondMomentConst * (Real.log (X + 2)) ^ 4 := by
  refine (Finset.sum_le_sum fun r hr ↦ ?_).trans
    (Nat.sum_Icc_floor_card_divisors_sq_mul_div_totient_sq_le hX)
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  have htot_pos : (0 : ℝ) < r.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hr1)
  have htot_le : (r.totient : ℝ) ≤ r := Nat.cast_le.mpr (Nat.totient_le r)
  have hdiv_ge : (1 : ℝ) ≤ r.divisors.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  rw [inv_eq_one_div, div_le_div_iff₀ htot_pos (by positivity)]
  have h1 : (r.totient : ℝ) ≤ (r.divisors.card : ℝ) ^ 2 * r := by
    calc (r.totient : ℝ) ≤ r := htot_le
      _ = 1 ^ 2 * r := by ring
      _ ≤ (r.divisors.card : ℝ) ^ 2 * r :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one hdiv_ge 2) (Nat.cast_nonneg r)
  nlinarith [htot_pos]

private lemma changeLevel_cast_primitiveCharacter {q d : ℕ} (hd : d ∣ q)
    {χ : DirichletCharacter ℂ q} (hc : χ.conductor = d) :
    DirichletCharacter.changeLevel hd (hc ▸ χ.primitiveCharacter) = χ := by
  subst hc; exact χ.changeLevel_primitiveCharacter

private lemma isPrimitive_cast {a b : ℕ} (h : a = b) (χ : DirichletCharacter ℂ a) :
    (h ▸ χ).IsPrimitive ↔ χ.IsPrimitive := by subst h; rfl

private lemma norm_psiTwist_cast {a b : ℕ} (h : a = b) (χ : DirichletCharacter ℂ a) (y : ℝ) :
    ‖Chebyshev.psiTwist (h ▸ χ) y‖ = ‖Chebyshev.psiTwist χ y‖ := by subst h; rfl

private lemma sum_filter_conductor_eq_le_sum_primitive {q d : ℕ}
    (hd : d ∣ q) (y : ℝ) :
    (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ ↦ χ.conductor = d),
      ‖Chebyshev.psiTwist χ.primitiveCharacter y‖) ≤
      ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive,
        ‖Chebyshev.psiTwist ψ y‖ := by
  classical
  let s := (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ ↦ χ.conductor = d)
  let f (χ : DirichletCharacter ℂ q) : DirichletCharacter ℂ d :=
    if h : χ.conductor = d then h ▸ χ.primitiveCharacter else 1
  have hinj : Set.InjOn f s := fun χ₁ h₁ χ₂ h₂ heq ↦ by
    have hc₁ : χ₁.conductor = d := (Finset.mem_filter.mp h₁).2
    have hc₂ : χ₂.conductor = d := (Finset.mem_filter.mp h₂).2
    have h12 : hc₁ ▸ χ₁.primitiveCharacter = hc₂ ▸ χ₂.primitiveCharacter := by
      simpa only [f, dite_eq_left, hc₁, hc₂] using heq
    have hc := congrArg (DirichletCharacter.changeLevel hd) h12
    rwa [changeLevel_cast_primitiveCharacter hd hc₁,
      changeLevel_cast_primitiveCharacter hd hc₂] at hc
  have hsub : s.image f ⊆ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive := by
    intro ψ hψ
    rcases Finset.mem_image.mp hψ with ⟨χ, hχ, rfl⟩
    have hc : χ.conductor = d := (Finset.mem_filter.mp hχ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simpa only [f, dite_eq_left, hc, isPrimitive_cast] using χ.primitiveCharacter_isPrimitive
  calc ∑ χ ∈ s, ‖Chebyshev.psiTwist χ.primitiveCharacter y‖
      = ∑ χ ∈ s, ‖Chebyshev.psiTwist (f χ) y‖ :=
        Finset.sum_congr rfl fun χ hχ ↦ by
          have hc : χ.conductor = d := (Finset.mem_filter.mp hχ).2
          have hf_eq : f χ = hc ▸ χ.primitiveCharacter := by simp [f, hc]
          rw [hf_eq, norm_psiTwist_cast]
    _ = ∑ ψ ∈ s.image f, ‖Chebyshev.psiTwist ψ y‖ :=
        (Finset.sum_image (f := fun ψ ↦ ‖Chebyshev.psiTwist ψ y‖)
          fun _ h₁ _ h₂ heq ↦ hinj h₁ h₂ heq).symm
    _ ≤ ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive,
          ‖Chebyshev.psiTwist ψ y‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _

private lemma conductor_three_le_of_ne_one {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) : 3 ≤ χ.conductor := by
  have hc0 : χ.conductor ≠ 0 := χ.conductor_ne_zero
  have hc1 : χ.conductor ≠ 1 := by
    intro hc1
    have htriv : ∀ {d : ℕ} (hd : d ∣ q) (ψ : DirichletCharacter ℂ d), d = 1 →
        DirichletCharacter.changeLevel hd ψ = 1 := fun hd ψ hd1 ↦ by
      subst hd1; rw [Subsingleton.elim ψ 1, map_one]
    exact hχ (χ.changeLevel_primitiveCharacter.symm.trans
      (htriv χ.conductor_dvd_level χ.primitiveCharacter hc1))
  have hc2 : χ.conductor ≠ 2 := by
    intro hc2
    have hnp : ∀ {d : ℕ} (ψ : DirichletCharacter ℂ d), d = 2 → ψ.IsPrimitive → False :=
      fun ψ hd2 hp ↦ by
        subst hd2
        have hψ1 : ψ = 1 := MulChar.ext fun u ↦ by
          have hu : ∀ x : (ZMod 2)ˣ, x = 1 := by decide
          rw [hu u, Units.val_one, map_one, MulChar.one_apply isUnit_one]
        have hcond := (DirichletCharacter.isPrimitive_def ψ).mp hp
        rw [hψ1, DirichletCharacter.conductor_one] at hcond
        omega
    exact hnp χ.primitiveCharacter hc2 χ.primitiveCharacter_isPrimitive
  omega

namespace PaperLib.Chebyshev

open _root_.Chebyshev

/-- General composite-modulus character-orthogonality and primitive-conductor reduction bound for
`Chebyshev.maxPsiModError` at any modulus $q \ge 1$ and threshold $y \ge 2$. -/
theorem maxPsiModError_le_sum_primitive {q : ℕ} (hq : 1 ≤ q) {y : ℝ} (hy : 2 ≤ y) :
    maxPsiModError y q ≤
      2 * Real.log q * Real.log y +
        (q.totient : ℝ)⁻¹ *
          ∑ d ∈ q.divisors.filter (3 ≤ ·),
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive,
              ‖psiTwist χ y‖ := by
  classical
  have : NeZero q := ⟨by omega⟩
  have hlogq_nn : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  have hlogy_nn : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hB_nn : 0 ≤ 2 * Real.log q * Real.log y + (q.totient : ℝ)⁻¹ *
      ∑ d ∈ q.divisors.filter (3 ≤ ·),
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive,
          ‖psiTwist χ y‖ :=
    add_nonneg (by positivity)
      (mul_nonneg (inv_nonneg.mpr htot_pos.le)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  refine maxPsiModError_le hB_nn fun a ha ↦ ?_
  have ha_unit : IsUnit (a : ZMod q) :=
    (ZMod.isUnit_iff_coprime a q).mpr (Finset.mem_filter.mp ha).2
  have horth : (psiIntMod y q a : ℂ) = (q.totient : ℂ)⁻¹ *
      ∑ χ : DirichletCharacter ℂ q, star (χ (a : ZMod q)) * psiTwist χ y := by
    rw [psiIntMod_eq_psiMod, Int.cast_natCast, psiMod_eq_inv_totient_mul_sum_psiTwist ha_unit y]
  have hmain : (Chebyshev.psi y / q.totient : ℂ) = (q.totient : ℂ)⁻¹ *
      ∑ χ : DirichletCharacter ℂ q,
        star (χ (a : ZMod q)) * (if χ = 1 then (Chebyshev.psi y : ℂ) else 0) := by
    have hsum1 : (∑ χ : DirichletCharacter ℂ q,
        star (χ (a : ZMod q)) * (if χ = 1 then (Chebyshev.psi y : ℂ) else 0)) =
        (Chebyshev.psi y : ℂ) := by
      rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ q)]
      · simp [MulChar.one_apply ha_unit]
      · intro χ _ hχ; simp [hχ]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum1, div_eq_inv_mul]
  have hdiff_c : ((psiIntMod y q a - Chebyshev.psi y / q.totient : ℝ) : ℂ) =
      (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
        star (χ (a : ZMod q)) * (psiTwist χ y - if χ = 1 then (Chebyshev.psi y : ℂ) else 0) := by
    rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast, horth, hmain, ← mul_sub,
      ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun χ _ ↦ by ring
  have hnorm_eq := congr_arg norm hdiff_c
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_inv, Complex.norm_natCast] at hnorm_eq
  rw [hnorm_eq]
  have hpt : ∀ χ : DirichletCharacter ℂ q,
      ‖star (χ (a : ZMod q)) * (psiTwist χ y - if χ = 1 then (Chebyshev.psi y : ℂ) else 0)‖ ≤
        2 * Real.log q * Real.log y +
          (if χ = 1 then 0 else ‖psiTwist χ.primitiveCharacter y‖) := fun χ ↦ by
    have hstar_le : ‖star (χ (a : ZMod q))‖ ≤ 1 := by
      rw [norm_star]; exact DirichletCharacter.norm_le_one χ _
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hstar_le).trans ?_)
    by_cases h1 : χ = 1
    · subst h1
      simp only [↓reduceIte, add_zero]
      have hc1 : (1 : DirichletCharacter ℂ q).conductor = 1 := DirichletCharacter.conductor_one
      have hψ_eq : psiTwist ((1 : DirichletCharacter ℂ q).primitiveCharacter) y =
          (Chebyshev.psi y : ℂ) := by
        have htriv : ∀ {d : ℕ} (χ₀ : DirichletCharacter ℂ d), d = 1 →
            psiTwist χ₀ y = (Chebyshev.psi y : ℂ) := fun χ₀ hd1 ↦ by
          subst hd1; rw [Subsingleton.elim χ₀ 1, psiTwist_modOne]
        exact htriv _ hc1
      rw [← hψ_eq]
      exact norm_psiTwist_sub_primitiveCharacter_le (1 : DirichletCharacter ℂ q) hy
    · simp only [h1, ↓reduceIte, sub_zero]
      have hbd := norm_psiTwist_sub_primitiveCharacter_le χ hy
      have htri : ‖psiTwist χ y‖ ≤
          ‖psiTwist χ y - psiTwist χ.primitiveCharacter y‖ +
            ‖psiTwist χ.primitiveCharacter y‖ := by
        calc ‖psiTwist χ y‖
            = ‖(psiTwist χ y - psiTwist χ.primitiveCharacter y) +
                psiTwist χ.primitiveCharacter y‖ := by ring_nf
          _ ≤ ‖psiTwist χ y - psiTwist χ.primitiveCharacter y‖ +
                ‖psiTwist χ.primitiveCharacter y‖ := norm_add_le _ _
      linarith
  have hsum_le : (∑ χ : DirichletCharacter ℂ q,
      ‖star (χ (a : ZMod q)) * (psiTwist χ y - if χ = 1 then (Chebyshev.psi y : ℂ) else 0)‖) ≤
      (q.totient : ℝ) * (2 * Real.log q * Real.log y) +
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ‖psiTwist χ.primitiveCharacter y‖ := by
    calc _ ≤ ∑ χ : DirichletCharacter ℂ q,
            (2 * Real.log q * Real.log y +
              (if χ = 1 then 0 else ‖psiTwist χ.primitiveCharacter y‖)) :=
          Finset.sum_le_sum fun χ _ ↦ hpt χ
      _ = (∑ _χ : DirichletCharacter ℂ q, (2 * Real.log q * Real.log y)) +
            ∑ χ : DirichletCharacter ℂ q,
              (if χ ≠ 1 then ‖psiTwist χ.primitiveCharacter y‖ else 0) := by
          rw [Finset.sum_add_distrib]
          congr 1; exact Finset.sum_congr rfl fun χ _ ↦ by by_cases h : χ = 1 <;> simp [h]
      _ = (q.totient : ℝ) * (2 * Real.log q * Real.log y) +
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
              ‖psiTwist χ.primitiveCharacter y‖ := by
          rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
            DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity, nsmul_eq_mul,
            Finset.sum_filter]
  have hfib : (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
      ‖psiTwist χ.primitiveCharacter y‖) ≤
      ∑ d ∈ q.divisors.filter (3 ≤ ·),
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive,
          ‖psiTwist χ y‖ := by
    have hmaps : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        χ.conductor ∈ q.divisors.filter (3 ≤ ·) := fun χ hχ ↦
      Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, (NeZero.ne q)⟩,
          conductor_three_le_of_ne_one (Finset.mem_filter.mp hχ).2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hd_dvd : d ∣ q := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
    have hd_pos : 0 < d := by have := (Finset.mem_filter.mp hd).2; omega
    have : NeZero d := ⟨hd_pos.ne'⟩
    have hflt_sub :
        ((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1)).filter
            (fun χ ↦ χ.conductor = d) ⊆
          (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ ↦ χ.conductor = d) :=
      fun χ hχ ↦ by
        rw [Finset.mem_filter] at hχ ⊢
        exact ⟨Finset.mem_univ _, hχ.2⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hflt_sub fun _ _ _ ↦ norm_nonneg _).trans
      (sum_filter_conductor_eq_le_sum_primitive hd_dvd y)
  have htot_step : (q.totient : ℝ)⁻¹ *
      ‖∑ χ : DirichletCharacter ℂ q, star (χ (a : ZMod q)) *
        (psiTwist χ y - if χ = 1 then (Chebyshev.psi y : ℂ) else 0)‖ ≤
      2 * Real.log q * Real.log y + (q.totient : ℝ)⁻¹ *
        ∑ d ∈ q.divisors.filter (3 ≤ ·),
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive,
            ‖psiTwist χ y‖ := by
    calc _ ≤ (q.totient : ℝ)⁻¹ *
            ∑ χ : DirichletCharacter ℂ q,
              ‖star (χ (a : ZMod q)) *
                (psiTwist χ y - if χ = 1 then (Chebyshev.psi y : ℂ) else 0)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (q.totient : ℝ)⁻¹ * ((q.totient : ℝ) * (2 * Real.log q * Real.log y) +
            ∑ d ∈ q.divisors.filter (3 ≤ ·),
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive,
                ‖psiTwist χ y‖) :=
          mul_le_mul_of_nonneg_left (hsum_le.trans (_root_.add_le_add le_rfl hfib)) (by positivity)
      _ = 2 * Real.log q * Real.log y + (q.totient : ℝ)⁻¹ *
            ∑ d ∈ q.divisors.filter (3 ≤ ·),
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive,
                ‖psiTwist χ y‖ := by
          rw [mul_add, inv_mul_cancel_left₀ htot_pos.ne']
  exact htot_step

private lemma sum_coprime_maxPsiModError_le_factor {Q B : ℕ} (hQ : 1 ≤ Q)
    {y : ℝ} (hy : 2 ≤ y) :
    (∑ q ∈ (Finset.Icc 1 Q).filter (·.Coprime B), maxPsiModError y q) ≤
      2 * (Q : ℝ) * Real.log Q * Real.log y +
        Nat.divisorTotientSecondMomentConst * (Real.log ((Q : ℝ) + 2)) ^ 4 *
          ∑ d ∈ (Finset.Icc 3 Q).filter (·.Coprime B), ((d.totient : ℝ)⁻¹) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive,
              ‖psiTwist χ y‖ := by
  let F (d : ℕ) : ℝ :=
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive, ‖psiTwist χ y‖
  have hF_nn : ∀ d, 0 ≤ F d := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hlogQ_nn : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
  have hlogy_nn : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have hsplit := Finset.sum_le_sum fun q (hq : q ∈ (Finset.Icc 1 Q).filter (·.Coprime B)) ↦
    maxPsiModError_le_sum_primitive (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1 hy
  rw [Finset.sum_add_distrib] at hsplit
  have hterm1 : (∑ q ∈ (Finset.Icc 1 Q).filter (·.Coprime B), 2 * Real.log q * Real.log y) ≤
      2 * (Q : ℝ) * Real.log Q * Real.log y := by
    calc _ ≤ ∑ _q ∈ Finset.Icc 1 Q, (2 * Real.log Q * Real.log y) :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ by positivity).trans
            (Finset.sum_le_sum fun q hq ↦ by
              have hq1 := (Finset.mem_Icc.mp hq).1
              have hqQ := (Finset.mem_Icc.mp hq).2
              gcongr)
      _ = 2 * (Q : ℝ) * Real.log Q * Real.log y := by
          simp [Nat.card_Icc]; ring
  have hterm2 : (∑ q ∈ (Finset.Icc 1 Q).filter (·.Coprime B),
        ((q.totient : ℝ)⁻¹) * ∑ d ∈ q.divisors.filter (3 ≤ ·), F d) ≤
      (∑ r ∈ Finset.Icc 1 Q, (r.totient : ℝ)⁻¹) *
        ∑ d ∈ (Finset.Icc 3 Q).filter (·.Coprime B), (d.totient : ℝ)⁻¹ * F d := by
    let S := ((Finset.Icc 3 Q).filter (·.Coprime B)).sigma fun d ↦ Finset.Icc 1 (Q / d)
    have hrew : (∑ q ∈ (Finset.Icc 1 Q).filter (·.Coprime B),
          ((q.totient : ℝ)⁻¹) * ∑ d ∈ q.divisors.filter (3 ≤ ·), F d) ≤
        ∑ p ∈ S, ((p.1.totient : ℝ)⁻¹ * (p.2.totient : ℝ)⁻¹) * F p.1 := by
      let T := ((Finset.Icc 1 Q).filter (·.Coprime B)).sigma fun q ↦ q.divisors.filter (3 ≤ ·)
      let f (p : (q : ℕ) × ℕ) : (d : ℕ) × ℕ := ⟨p.2, p.1 / p.2⟩
      have hT_eq : (∑ q ∈ (Finset.Icc 1 Q).filter (·.Coprime B),
            ((q.totient : ℝ)⁻¹) * ∑ d ∈ q.divisors.filter (3 ≤ ·), F d) =
          ∑ p ∈ T, (p.1.totient : ℝ)⁻¹ * F p.2 := by
        dsimp [T]; rw [Finset.sum_sigma]
        exact Finset.sum_congr rfl fun q _ ↦ Finset.mul_sum _ _ _
      rw [hT_eq]
      have hinj : Set.InjOn f T := fun p₁ hp₁ p₂ hp₂ heq ↦ by
        rcases Finset.mem_sigma.mp hp₁ with ⟨_, hd₁⟩
        rcases Finset.mem_sigma.mp hp₂ with ⟨_, hd₂⟩
        have hdvd₁ : p₁.2 ∣ p₁.1 := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd₁).1).1
        have hdvd₂ : p₂.2 ∣ p₂.1 := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd₂).1).1
        have hf1 : p₁.2 = p₂.2 := congrArg Sigma.fst heq
        have hf2 : p₁.1 / p₁.2 = p₂.1 / p₂.2 := congrArg Sigma.snd heq
        have hq_eq : p₁.1 = p₂.1 := by
          calc p₁.1 = p₁.2 * (p₁.1 / p₁.2) := (Nat.mul_div_cancel' hdvd₁).symm
            _ = p₁.2 * (p₂.1 / p₂.2) := by rw [hf2]
            _ = p₂.2 * (p₂.1 / p₂.2) := by rw [hf1]
            _ = p₂.1 := Nat.mul_div_cancel' hdvd₂
        exact Sigma.ext hq_eq (heq_of_eq hf1)
      have hsub : T.image f ⊆ S := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨⟨q, d⟩, hqd, rfl⟩
        rcases Finset.mem_sigma.mp hqd with ⟨hq, hd⟩
        rcases Finset.mem_filter.mp hq with ⟨hqI, hqB⟩
        rcases Finset.mem_Icc.mp hqI with ⟨hq1, hqQ⟩
        rcases Finset.mem_filter.mp hd with ⟨hd_div, hd3⟩
        have hd_dvd : d ∣ q := (Nat.mem_divisors.mp hd_div).1
        have hd_le_q : d ≤ q := Nat.le_of_dvd hq1 hd_dvd
        have hd_cop : d.Coprime B := hqB.coprime_dvd_left hd_dvd
        have hd_pos : 0 < d := Nat.lt_of_lt_of_le (by decide) hd3
        have hr1 : 1 ≤ q / d := Nat.div_pos hd_le_q hd_pos
        have hrQ : q / d ≤ Q / d := Nat.div_le_div_right hqQ
        exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hd3, hd_le_q.trans hqQ⟩, hd_cop⟩,
          Finset.mem_Icc.mpr ⟨hr1, hrQ⟩⟩
      calc ∑ p ∈ T, (p.1.totient : ℝ)⁻¹ * F p.2
          ≤ ∑ p ∈ T, ((p.2.totient : ℝ)⁻¹ * ((p.1 / p.2).totient : ℝ)⁻¹) * F p.2 := by
            refine Finset.sum_le_sum fun ⟨q, d⟩ hqd ↦ ?_
            rcases Finset.mem_sigma.mp hqd with ⟨hq, hd⟩
            have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
            have hd_dvd : d ∣ q := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
            have hd3 : 3 ≤ d := (Finset.mem_filter.mp hd).2
            have hqr1 : 1 ≤ q / d := Nat.div_pos (Nat.le_of_dvd hq1 hd_dvd) (by omega)
            have hq_eq : q = d * (q / d) := (Nat.mul_div_cancel' hd_dvd).symm
            have hsup : d.totient * (q / d).totient ≤ q.totient := by
              conv_rhs => rw [hq_eq]
              exact Nat.totient_super_multiplicative d (q / d)
            have hdt_pos : 0 < d.totient := Nat.totient_pos.mpr (by omega)
            have hrt_pos : 0 < (q / d).totient := Nat.totient_pos.mpr hqr1
            have hqt_pos : 0 < q.totient := Nat.totient_pos.mpr hq1
            have hinv : (q.totient : ℝ)⁻¹ ≤ (d.totient : ℝ)⁻¹ * ((q / d).totient : ℝ)⁻¹ := by
              rw [← mul_inv, inv_le_inv₀ (by positivity) (by positivity)]
              exact_mod_cast hsup
            exact mul_le_mul_of_nonneg_right hinv (hF_nn d)
        _ = ∑ u ∈ T.image f, ((u.1.totient : ℝ)⁻¹ * (u.2.totient : ℝ)⁻¹) * F u.1 :=
            (Finset.sum_image (f := fun u : (d : ℕ) × ℕ ↦
              ((u.1.totient : ℝ)⁻¹ * (u.2.totient : ℝ)⁻¹) * F u.1)
              fun _ h₁ _ h₂ heq ↦ hinj h₁ h₂ heq).symm
        _ ≤ ∑ u ∈ S, ((u.1.totient : ℝ)⁻¹ * (u.2.totient : ℝ)⁻¹) * F u.1 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
              mul_nonneg (mul_nonneg (by positivity) (by positivity)) (hF_nn _)
    refine hrew.trans ?_
    dsimp [S]; rw [Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ ↦ ?_
    calc ∑ r ∈ Finset.Icc 1 (Q / d), ((d.totient : ℝ)⁻¹ * (r.totient : ℝ)⁻¹) * F d
        = ((d.totient : ℝ)⁻¹ * F d) * ∑ r ∈ Finset.Icc 1 (Q / d), (r.totient : ℝ)⁻¹ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ((d.totient : ℝ)⁻¹ * F d) * ∑ r ∈ Finset.Icc 1 Q, (r.totient : ℝ)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) (hF_nn d))
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Icc_subset_Icc_right (Nat.div_le_self Q d)) fun _ _ _ ↦ by positivity
      _ = (∑ r ∈ Finset.Icc 1 Q, (r.totient : ℝ)⁻¹) * ((d.totient : ℝ)⁻¹ * F d) := mul_comm _ _
  have htot_sum : (∑ r ∈ Finset.Icc 1 Q, (r.totient : ℝ)⁻¹) ≤
      Nat.divisorTotientSecondMomentConst * (Real.log ((Q : ℝ) + 2)) ^ 4 := by
    have h1Q : (1 : ℝ) ≤ Q := Nat.one_le_cast.mpr hQ
    simpa [Nat.floor_natCast] using sum_Icc_inv_totient_le h1Q
  have hmul_tot : (∑ r ∈ Finset.Icc 1 Q, (r.totient : ℝ)⁻¹) *
        ∑ d ∈ (Finset.Icc 3 Q).filter (·.Coprime B), (d.totient : ℝ)⁻¹ * F d ≤
      Nat.divisorTotientSecondMomentConst * (Real.log ((Q : ℝ) + 2)) ^ 4 *
        ∑ d ∈ (Finset.Icc 3 Q).filter (·.Coprime B), (d.totient : ℝ)⁻¹ * F d :=
    mul_le_mul_of_nonneg_right htot_sum (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity)
      (hF_nn _))
  exact hsplit.trans (add_le_add hterm1 (hterm2.trans hmul_tot))

private lemma exists_landauPage_coprime_sum_maxPsiModError_le_aux :
    ∃ (c₁ c_LP C_LP x₀ : ℝ), 0 < c₁ ∧ 0 < c_LP ∧ 0 < C_LP ∧ 16 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x →
        ∃ B : ℕ, 1 ≤ B ∧ (B : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log x)) ∧
          (B = 1 ∨ (B.Prime ∧ Real.log (Real.log x) < (B : ℝ))) ∧
          ∀ {Q : ℕ}, 1 ≤ Q → ∀ {y : ℝ}, Real.sqrt x ≤ y →
            (∑ q ∈ (Finset.Icc 1 Q).filter (·.Coprime B), maxPsiModError y q) ≤
              C_LP * (Real.log (y + Q + 2)) ^ 10 *
                (y * Real.exp (-c_LP * Real.sqrt (Real.log x)) +
                  y ^ (5 / 6 : ℝ) + (Q : ℝ) * Real.sqrt y) := by
  obtain ⟨c₁, c_LP0, C_LP0, x₀, hc₁, hc_LP0, hC_LP0, hx₀, hLP⟩ :=
    PaperLib.DirichletCharacter.exists_landauPage_exceptional_modulus
  obtain ⟨C_BV, hC_BV, hBV⟩ := exists_sum_composite_primitive_psiTwist_le
  let c : ℝ := min c₁ (c_LP0 / 4)
  have hc_pos : 0 < c := lt_min hc₁ (by positivity)
  have hc_le1 : c ≤ c₁ := min_le_left _ _
  have hc_le2 : 4 * c ≤ c_LP0 := by have := min_le_right c₁ (c_LP0 / 4); linarith
  let C_tot : ℝ := Nat.divisorTotientSecondMomentConst
  have hC_tot_pos : 0 < C_tot := Nat.divisorTotientSecondMomentConst_pos
  let C_fin : ℝ := 2 + C_tot * (C_LP0 + 2 * C_BV)
  refine ⟨c₁, c, C_fin, x₀, hc₁, hc_pos, by positivity, hx₀, fun x hx ↦ ?_⟩
  obtain ⟨B, hB1, hB_le, hB_pr, hB_psi⟩ := hLP x hx
  refine ⟨B, hB1, hB_le, hB_pr, fun {Q} hQ {y} hy ↦ ?_⟩
  have hx16 : 16 ≤ x := hx₀.trans hx
  have hy4 : 4 ≤ y := by
    have : 4 ≤ Real.sqrt x := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    linarith
  have hy3 : 3 ≤ y := by linarith
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlogxy : Real.log x / 2 ≤ Real.log y := by
    have h := Real.log_le_log (Real.sqrt_pos.mpr (by linarith)) hy
    rwa [Real.log_sqrt (by linarith)] at h
  have hsqrt_xy : Real.sqrt (Real.log x) / 2 ≤ Real.sqrt (Real.log y) := by
    have h2 : Real.sqrt (Real.log x / 4) ≤ Real.sqrt (Real.log y) :=
      Real.sqrt_le_sqrt (by linarith)
    rwa [Real.sqrt_div hlogx_nn, show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]] at h2
  let Q₁ : ℕ := ⌊Real.exp (c * Real.sqrt (Real.log x))⌋₊
  have hQ₁_pos : 1 ≤ Q₁ := Nat.le_floor (by push_cast; exact Real.one_le_exp (by positivity))
  have hQ₁_le_exp : (Q₁ : ℝ) ≤ Real.exp (c * Real.sqrt (Real.log x)) := Nat.floor_le (by positivity)
  have hQ₁_le_c1 : (Q₁ : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log x)) :=
    hQ₁_le_exp.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc_le1 (Real.sqrt_nonneg _)))
  have hQ₁1_ge : Real.exp (c * Real.sqrt (Real.log x)) ≤ (Q₁ + 1 : ℕ) := by
    push_cast; exact (Nat.lt_floor_add_one _).le
  let g (d : ℕ) : ℝ := ((d.totient : ℝ)⁻¹) *
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive, ‖psiTwist χ y‖
  have hg_nn : ∀ d, 0 ≤ g d := fun d ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hcov : (Finset.Icc 3 Q).filter (·.Coprime B) ⊆
      (Finset.Icc 3 (min Q Q₁)).filter (·.Coprime B) ∪ Finset.Icc (Q₁ + 1) Q := fun d hd ↦ by
    rcases Finset.mem_filter.mp hd with ⟨hdI, hdB⟩
    rcases Finset.mem_Icc.mp hdI with ⟨hd3, hdQ⟩
    by_cases hdQ₁ : d ≤ Q₁
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hd3, le_min hdQ hdQ₁⟩, hdB⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_Icc.mpr ⟨by omega, hdQ⟩))
  have hU := Finset.sum_union_inter (s₁ := (Finset.Icc 3 (min Q Q₁)).filter (·.Coprime B))
    (s₂ := Finset.Icc (Q₁ + 1) Q) (f := g)
  have hsplit_g : (∑ d ∈ (Finset.Icc 3 Q).filter (·.Coprime B), g d) ≤
      (∑ d ∈ (Finset.Icc 3 (min Q Q₁)).filter (·.Coprime B), g d) +
      (∑ d ∈ Finset.Icc (Q₁ + 1) Q, g d) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hcov fun d _ _ ↦ hg_nn d
    have hnn : 0 ≤ ∑ d ∈ (Finset.Icc 3 (min Q Q₁)).filter (·.Coprime B) ∩ Finset.Icc (Q₁ + 1) Q,
        g d := Finset.sum_nonneg fun d _ ↦ hg_nn d
    linarith
  have hsmall : (∑ d ∈ (Finset.Icc 3 (min Q Q₁)).filter (·.Coprime B), g d) ≤
      C_LP0 * y * Real.exp (-c * Real.sqrt (Real.log x)) := by
    have hpt : ∀ d ∈ (Finset.Icc 3 (min Q Q₁)).filter (·.Coprime B),
        g d ≤ C_LP0 * y * Real.exp (-c_LP0 * Real.sqrt (Real.log y)) := fun d hd ↦ by
      rcases Finset.mem_filter.mp hd with ⟨hdI, hdB⟩
      rcases Finset.mem_Icc.mp hdI with ⟨hd3, hd_min⟩
      have hd_le_exp : (d : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log x)) :=
        ((Nat.cast_le.mpr (hd_min.trans (min_le_right _ _))).trans hQ₁_le_c1)
      have : NeZero d := ⟨by omega⟩
      have htot_pos : (0 : ℝ) < d.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
      have hcard_prim :
          (((Finset.univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive).card : ℝ) ≤
            d.totient := by
        have h1 := Finset.card_filter_le (Finset.univ : Finset (DirichletCharacter ℂ d)) IsPrimitive
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] at h1
        exact_mod_cast h1
      have hchi : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter IsPrimitive,
          ‖psiTwist χ y‖ ≤ C_LP0 * y * Real.exp (-c_LP0 * Real.sqrt (Real.log y)) :=
        fun χ hχ ↦ hB_psi d hd3 hd_le_exp hdB χ (Finset.mem_filter.mp hχ).2 y hy
      have hns := Finset.sum_le_card_nsmul _ _ _ hchi
      rw [nsmul_eq_mul] at hns
      exact (mul_le_mul_of_nonneg_left (hns.trans (mul_le_mul_of_nonneg_right hcard_prim
        (by positivity))) (by positivity)).trans_eq (inv_mul_cancel_left₀ htot_pos.ne' _)
    have hcard_le : (((Finset.Icc 3 (min Q Q₁)).filter (·.Coprime B)).card : ℝ) ≤
        Real.exp (c * Real.sqrt (Real.log x)) := by
      have h1 : ((Finset.Icc 3 (min Q Q₁)).filter (·.Coprime B)).card ≤ Q₁ :=
        (Finset.card_filter_le _ _).trans (by
          rw [Nat.card_Icc]
          have hle_min : min Q Q₁ + 1 - 3 ≤ Q₁ := by omega
          exact hle_min)
      exact (Nat.cast_le.mpr h1).trans hQ₁_le_exp
    have hexp_le : Real.exp (c * Real.sqrt (Real.log x)) *
        Real.exp (-c_LP0 * Real.sqrt (Real.log y)) ≤
        Real.exp (-c * Real.sqrt (Real.log x)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have h1 : 2 * c * Real.sqrt (Real.log x) ≤ (c_LP0 / 2) * Real.sqrt (Real.log x) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      have h2 : (c_LP0 / 2) * Real.sqrt (Real.log x) ≤ c_LP0 * Real.sqrt (Real.log y) := by
        nlinarith [hsqrt_xy]
      linarith
    calc (∑ d ∈ (Finset.Icc 3 (min Q Q₁)).filter (·.Coprime B), g d)
        ≤ (((Finset.Icc 3 (min Q Q₁)).filter (·.Coprime B)).card : ℝ) *
            (C_LP0 * y * Real.exp (-c_LP0 * Real.sqrt (Real.log y))) := by
          simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul _ _ _ hpt
      _ ≤ Real.exp (c * Real.sqrt (Real.log x)) *
            (C_LP0 * y * Real.exp (-c_LP0 * Real.sqrt (Real.log y))) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = C_LP0 * y * (Real.exp (c * Real.sqrt (Real.log x)) *
            Real.exp (-c_LP0 * Real.sqrt (Real.log y))) := by ring
      _ ≤ C_LP0 * y * Real.exp (-c * Real.sqrt (Real.log x)) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
  have hlarge : (∑ d ∈ Finset.Icc (Q₁ + 1) Q, g d) ≤
      2 * C_BV * (Real.log y) ^ 6 *
        (y * Real.exp (-c * Real.sqrt (Real.log x)) + y ^ (5 / 6 : ℝ) + (Q : ℝ) * Real.sqrt y) := by
    by_cases hemp : Q < Q₁ + 1
    · rw [Finset.Icc_eq_empty_of_lt hemp, Finset.sum_empty]
      have hpow_nn : 0 ≤ y ^ (5 / 6 : ℝ) := Real.rpow_nonneg (by linarith) _
      positivity
    have h1 : (∑ d ∈ Finset.Icc (Q₁ + 1) Q, g d) ≤ C_BV * (Real.log y) ^ 6 *
        (y / ((Q₁ + 1 : ℕ) : ℝ) + y ^ (5 / 6 : ℝ) + (Q : ℝ) * Real.sqrt y) :=
      hBV (Nat.le_add_left 1 Q₁) (not_lt.mp hemp) hy3
    have hdiv_le : y / ((Q₁ + 1 : ℕ) : ℝ) ≤ y * Real.exp (-c * Real.sqrt (Real.log x)) := by
      rw [show -c * Real.sqrt (Real.log x) = -(c * Real.sqrt (Real.log x)) by ring,
        Real.exp_neg, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (Real.exp_pos _) hQ₁1_ge) (by linarith)
    refine h1.trans ?_
    have hcore_nn : 0 ≤ y * Real.exp (-c * Real.sqrt (Real.log x)) +
        y ^ (5 / 6 : ℝ) + (Q : ℝ) * Real.sqrt y := by
      have : 0 ≤ y ^ (5 / 6 : ℝ) := Real.rpow_nonneg (by linarith) _
      positivity
    have hL6_nn : 0 ≤ (Real.log y) ^ 6 := pow_nonneg (Real.log_nonneg (by linarith)) 6
    calc C_BV * (Real.log y) ^ 6 *
          (y / ((Q₁ + 1 : ℕ) : ℝ) + y ^ (5 / 6 : ℝ) + (Q : ℝ) * Real.sqrt y)
        ≤ C_BV * (Real.log y) ^ 6 *
            (y * Real.exp (-c * Real.sqrt (Real.log x)) +
              y ^ (5 / 6 : ℝ) + (Q : ℝ) * Real.sqrt y) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ 2 * C_BV * (Real.log y) ^ 6 *
            (y * Real.exp (-c * Real.sqrt (Real.log x)) +
              y ^ (5 / 6 : ℝ) + (Q : ℝ) * Real.sqrt y) := by
          have hnn : 0 ≤ C_BV * (Real.log y) ^ 6 *
              (y * Real.exp (-c * Real.sqrt (Real.log x)) + y ^ (5 / 6 : ℝ) +
                (Q : ℝ) * Real.sqrt y) := by positivity
          linarith
  let Core : ℝ := y * Real.exp (-c * Real.sqrt (Real.log x)) +
    y ^ (5 / 6 : ℝ) + (Q : ℝ) * Real.sqrt y
  have hCore_nn : 0 ≤ Core := by
    have : 0 ≤ y ^ (5 / 6 : ℝ) := Real.rpow_nonneg (by linarith) _
    dsimp [Core]; positivity
  let M_lg : ℝ := Real.log (y + Q + 2)
  have hM_lg1 : 1 ≤ M_lg := by
    have h6 : Real.exp 1 ≤ y + Q + 2 := by
      have h1 : (1 : ℝ) ≤ Q := Nat.one_le_cast.mpr hQ
      linarith [Real.exp_one_lt_d9]
    simpa [M_lg, Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h6
  have hlogQ_M : Real.log Q ≤ M_lg :=
    Real.log_le_log (Nat.cast_pos.mpr hQ) (by linarith)
  have hlogQ2_M : Real.log ((Q : ℝ) + 2) ≤ M_lg :=
    Real.log_le_log (by positivity) (by linarith)
  have hlogy_M : Real.log y ≤ M_lg :=
    Real.log_le_log (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) Q])
  have hQ_le_Core : (Q : ℝ) ≤ Core := by
    have hsqrt1 : 1 ≤ Real.sqrt y := by rw [Real.le_sqrt zero_le_one (by linarith)]; linarith
    have h1 : (Q : ℝ) ≤ (Q : ℝ) * Real.sqrt y := le_mul_of_one_le_right (Nat.cast_nonneg Q) hsqrt1
    have h56 : 0 ≤ y ^ (5 / 6 : ℝ) := Real.rpow_nonneg (by linarith) _
    dsimp [Core]; linarith [show 0 ≤ y * Real.exp (-c * Real.sqrt (Real.log x)) by positivity]
  have hp_short : 2 * (Q : ℝ) * Real.log Q * Real.log y ≤ 2 * M_lg ^ 10 * Core := by
    have h1 : Real.log Q * Real.log y ≤ M_lg ^ 10 := by
      calc Real.log Q * Real.log y ≤ M_lg * M_lg :=
            mul_le_mul hlogQ_M hlogy_M (Real.log_nonneg (by linarith)) (by linarith)
        _ = M_lg ^ 2 := (sq M_lg).symm
        _ ≤ M_lg ^ 10 := pow_le_pow_right₀ hM_lg1 (by decide)
    calc 2 * (Q : ℝ) * Real.log Q * Real.log y
        = 2 * (Real.log Q * Real.log y) * (Q : ℝ) := by ring
      _ ≤ 2 * M_lg ^ 10 * Core :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 zero_le_two) hQ_le_Core
            (Nat.cast_nonneg Q) (by positivity)
  have h1L6 : 1 ≤ (Real.log y) ^ 6 := by
    have hlog3 : 1 ≤ Real.log y :=
      (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans hy3)
    exact one_le_pow₀ hlog3
  have hL4_L6 : M_lg ^ 4 * (Real.log y) ^ 6 ≤ M_lg ^ 10 := by
    have h6 : (Real.log y) ^ 6 ≤ M_lg ^ 6 :=
      pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlogy_M 6
    calc M_lg ^ 4 * (Real.log y) ^ 6 ≤ M_lg ^ 4 * M_lg ^ 6 :=
          mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = M_lg ^ 10 := by ring
  have hsmall_exp : C_LP0 * y * Real.exp (-c * Real.sqrt (Real.log x)) ≤
      C_LP0 * (Real.log y) ^ 6 * Core := by
    have h1 : y * Real.exp (-c * Real.sqrt (Real.log x)) ≤ Core := by
      have h56 : 0 ≤ y ^ (5 / 6 : ℝ) := Real.rpow_nonneg (by linarith) _
      dsimp [Core]; linarith [show 0 ≤ (Q : ℝ) * Real.sqrt y by positivity]
    calc C_LP0 * y * Real.exp (-c * Real.sqrt (Real.log x))
        = C_LP0 * (y * Real.exp (-c * Real.sqrt (Real.log x))) := by ring
      _ ≤ C_LP0 * Core := mul_le_mul_of_nonneg_left h1 hC_LP0.le
      _ = C_LP0 * 1 * Core := by ring
      _ ≤ C_LP0 * (Real.log y) ^ 6 * Core :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1L6 hC_LP0.le) hCore_nn
  have hlogQ2_pow4 : (Real.log ((Q : ℝ) + 2)) ^ 4 ≤ M_lg ^ 4 :=
    pow_le_pow_left₀ (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) Q])) hlogQ2_M 4
  have hsum_comb : C_tot * (Real.log ((Q : ℝ) + 2)) ^ 4 *
      ∑ d ∈ (Finset.Icc 3 Q).filter (·.Coprime B), g d ≤
      C_tot * (C_LP0 + 2 * C_BV) * M_lg ^ 10 * Core := by
    have hg_sum : ∑ d ∈ (Finset.Icc 3 Q).filter (·.Coprime B), g d ≤
        (C_LP0 + 2 * C_BV) * (Real.log y) ^ 6 * Core := by
      have := hsplit_g.trans (add_le_add hsmall hlarge)
      linarith only [this, hsmall_exp]
    calc C_tot * (Real.log ((Q : ℝ) + 2)) ^ 4 *
          ∑ d ∈ (Finset.Icc 3 Q).filter (·.Coprime B), g d
        ≤ C_tot * M_lg ^ 4 * ((C_LP0 + 2 * C_BV) * (Real.log y) ^ 6 * Core) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlogQ2_pow4 hC_tot_pos.le) hg_sum
            (Finset.sum_nonneg fun _ _ ↦ hg_nn _) (by positivity)
      _ = C_tot * (C_LP0 + 2 * C_BV) * (M_lg ^ 4 * (Real.log y) ^ 6) * Core := by ring
      _ ≤ C_tot * (C_LP0 + 2 * C_BV) * M_lg ^ 10 * Core :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hL4_L6 (by positivity)) hCore_nn
  have hbase := sum_coprime_maxPsiModError_le_factor (B := B) hQ (by linarith : 2 ≤ y)
  calc (∑ q ∈ (Finset.Icc 1 Q).filter (·.Coprime B), maxPsiModError y q)
      ≤ 2 * M_lg ^ 10 * Core + C_tot * (C_LP0 + 2 * C_BV) * M_lg ^ 10 * Core :=
        hbase.trans (add_le_add hp_short hsum_comb)
    _ = C_fin * M_lg ^ 10 * Core := by dsimp [C_fin]; ring

/-- **Landau–Page Bombieri–Vinogradov theorem for `Chebyshev.maxPsiModError`.**
There exist constants $c_1, c_{\mathrm{LP}}, C_{\mathrm{LP}} > 0$ and $x_0 \ge 16$ such that for
every $x \ge x_0$, there is an exceptional modulus $B \in [1, \exp(c_1 \sqrt{\log x})]$ —
either $B = 1$ or a prime $B > \log\log x$ — such that for all integers $Q \ge 1$ and reals
$y \ge \sqrt{x}$,
$\sum_{1 \le q \le Q,\, (q, B) = 1} E_\psi(y; q) \le
  C_{\mathrm{LP}} (\log(y + Q + 2))^{10}
    (y \exp(-c_{\mathrm{LP}} \sqrt{\log x}) + y^{5/6} + Q \sqrt{y})$. -/
theorem exists_landauPage_coprime_sum_maxPsiModError_le :
    ∃ (c₁ c_LP C_LP x₀ : ℝ), 0 < c₁ ∧ 0 < c_LP ∧ 0 < C_LP ∧ 16 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x →
        ∃ B : ℕ, 1 ≤ B ∧ (B : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log x)) ∧
          (B = 1 ∨ (B.Prime ∧ Real.log (Real.log x) < (B : ℝ))) ∧
          ∀ {Q : ℕ}, 1 ≤ Q → ∀ {y : ℝ}, Real.sqrt x ≤ y →
            (∑ q ∈ (Finset.Icc 1 Q).filter (·.Coprime B), maxPsiModError y q) ≤
              C_LP * (Real.log (y + Q + 2)) ^ 10 *
                (y * Real.exp (-c_LP * Real.sqrt (Real.log x)) +
                  y ^ (5 / 6 : ℝ) + (Q : ℝ) * Real.sqrt y) :=
  exists_landauPage_coprime_sum_maxPsiModError_le_aux

end PaperLib.Chebyshev

/-! ### Landau–Page Bombieri–Vinogradov for prime counts and general rpow windows -/

namespace PaperLib.Nat

/-- Elementary Euler totient ratio bound: for any $B \in \mathbb{N}$ that is either $1$ or prime,
$|\varphi(B) / B - 1| \le 1 / B$. -/
theorem abs_totient_div_self_sub_one_le_inv {B : ℕ} (hB : B = 1 ∨ B.Prime) :
    |(B.totient : ℝ) / (B : ℝ) - 1| ≤ 1 / (B : ℝ) := by
  rcases hB with rfl | hpr
  · simp
  · have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hpr.pos
    have hdiff : (B.totient : ℝ) / (B : ℝ) - 1 = -(1 / (B : ℝ)) := by
      rw [Nat.totient_prime hpr, Nat.cast_sub hpr.one_lt.le, Nat.cast_one]
      field_simp
      ring
    rw [hdiff, abs_neg, abs_of_pos (by positivity)]

private lemma maxThetaModError_le_two_mul_self {k : ℕ} (hk : 2 ≤ k) {q : ℕ} (hq : 1 ≤ q) :
    Chebyshev.maxThetaModError (k : ℝ) q ≤ 2 * (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
  have hθ_le : Chebyshev.theta (k : ℝ) ≤ 2 * (k : ℝ) :=
    (Chebyshev.theta_le_log4_mul_x hk_pos.le).trans
      (mul_le_mul_of_nonneg_right hlog4 hk_pos.le)
  have htot1 : (1 : ℝ) ≤ q.totient := Nat.one_le_cast.mpr (Nat.totient_pos.mpr hq)
  refine Chebyshev.maxThetaModError_le (by positivity) fun a _ ↦ ?_
  have h1_nn : 0 ≤ Chebyshev.thetaIntMod (k : ℝ) q a := by
    rw [Chebyshev.thetaIntMod_def]; exact Finset.sum_nonneg fun p _ ↦ Real.log_natCast_nonneg p
  have h1_le : Chebyshev.thetaIntMod (k : ℝ) q a ≤ Chebyshev.theta (k : ℝ) := by
    rw [Chebyshev.thetaIntMod_def, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast]
    have hsub : (Finset.Ioc 0 k).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ (a : ℤ) [ZMOD q]) ⊆
        (Finset.Icc 0 k).filter Nat.Prime := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hI, hpr, _⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le p, (Finset.mem_Ioc.mp hI).2⟩, hpr⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Real.log_natCast_nonneg _
  have h2_nn : 0 ≤ Chebyshev.theta (k : ℝ) / q.totient :=
    div_nonneg (Chebyshev.theta_nonneg _) (Nat.cast_nonneg _)
  have h2_le : Chebyshev.theta (k : ℝ) / q.totient ≤ 2 * (k : ℝ) :=
    (_root_.div_le_self (Chebyshev.theta_nonneg (k : ℝ)) htot1).trans hθ_le
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- **Landau–Page Bombieri–Vinogradov theorem for `Nat.maxPrimeCountingModError`.**
There exist constants $c_1, c_{\mathrm{LP}}, C_{\mathrm{LP}} > 0$ and $x_0 \ge 16$ such that for
every $x \ge x_0$, there is an exceptional modulus $B \in [1, \exp(c_1 \sqrt{\log x})]$ —
either $B = 1$ or a prime $B > \log\log x$ — such that for all integers $Q \ge 1$ and reals
$z \ge x$,
$\sum_{1 \le q \le Q,\, (q, B) = 1} E_\pi(z; q) \le
  C_{\mathrm{LP}} (\log(z + Q + 2))^{10} (\log x)^{-1}
    (z \exp(-c_{\mathrm{LP}} \sqrt{\log x}) + z^{5/6} + Q \sqrt{z})$. -/
theorem exists_landauPage_coprime_sum_maxPrimeCountingModError_le :
    ∃ (c₁ c_LP C_LP x₀ : ℝ), 0 < c₁ ∧ 0 < c_LP ∧ 0 < C_LP ∧ 16 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x →
        ∃ B : ℕ, 1 ≤ B ∧ (B : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log x)) ∧
          (B = 1 ∨ (B.Prime ∧ Real.log (Real.log x) < (B : ℝ))) ∧
          ∀ {Q : ℕ}, 1 ≤ Q → ∀ {z : ℝ}, x ≤ z →
            (∑ q ∈ (Finset.Icc 1 Q).filter (·.Coprime B),
                Nat.maxPrimeCountingModError z q) ≤
              C_LP * (Real.log (z + Q + 2)) ^ 10 / Real.log x *
                (z * Real.exp (-c_LP * Real.sqrt (Real.log x)) +
                  z ^ (5 / 6 : ℝ) + (Q : ℝ) * Real.sqrt z) := by
  obtain ⟨c₁, c_LP, C_psi, x₀, hc₁, hc_LP, hC_psi, hx₀, hLP⟩ :=
    PaperLib.Chebyshev.exists_landauPage_coprime_sum_maxPsiModError_le
  refine ⟨c₁, c_LP, 2 * C_psi + 12, x₀, hc₁, hc_LP, by positivity, hx₀, fun x hx ↦ ?_⟩
  obtain ⟨B, hB1, hB_le, hB_pr, hB_psi⟩ := hLP x hx
  refine ⟨B, hB1, hB_le, hB_pr, fun {Q} hQ {z} hxz ↦ ?_⟩
  have hx16 : 16 ≤ x := hx₀.trans hx
  have hz16 : 16 ≤ z := hx16.trans hxz
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  let N : ℕ := ⌊z⌋₊
  let M : ℕ := ⌊Real.sqrt x⌋₊
  have hM4 : 4 ≤ M := Nat.le_floor (by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith)
  have hM_sqrt : (M : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg x)
  have hM1_gt : Real.sqrt x < (M + 1 : ℕ) := by push_cast; exact Nat.lt_floor_add_one _
  have hM1_le_x : ((M + 1 : ℕ) : ℝ) ≤ x := by
    have hsqrt_le : Real.sqrt x + 1 ≤ x := by
      have hsq : Real.sqrt x ≤ x / 2 := by
        rw [Real.sqrt_le_left (by linarith)]; nlinarith
      linarith
    have : ((M + 1 : ℕ) : ℝ) ≤ Real.sqrt x + 1 := by push_cast; linarith
    linarith
  have hM1_le_N : M + 1 ≤ N := Nat.le_floor (hM1_le_x.trans hxz)
  have hNz : (N : ℝ) ≤ z := Nat.floor_le (by linarith)
  let S_q := (Finset.Icc 1 Q).filter (·.Coprime B)
  have habel_sum : (∑ q ∈ S_q, Nat.maxPrimeCountingModError z q) ≤
      (∑ q ∈ S_q, Chebyshev.maxThetaModError (N : ℝ) q) * (Real.log N)⁻¹ +
      ∑ k ∈ Finset.Ico 2 N, (∑ q ∈ S_q, Chebyshev.maxThetaModError (k : ℝ) q) *
        ((Real.log k)⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) := by
    calc (∑ q ∈ S_q, Nat.maxPrimeCountingModError z q)
        ≤ ∑ q ∈ S_q, (Chebyshev.maxThetaModError (N : ℝ) q * (Real.log N)⁻¹ +
            ∑ k ∈ Finset.Ico 2 N, Chebyshev.maxThetaModError (k : ℝ) q *
              ((Real.log k)⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹)) :=
          Finset.sum_le_sum fun q _ ↦ Nat.maxPrimeCountingModError_le_thetaModError_abel
            (by linarith) q
      _ = (∑ q ∈ S_q, Chebyshev.maxThetaModError (N : ℝ) q) * (Real.log N)⁻¹ +
            ∑ k ∈ Finset.Ico 2 N, (∑ q ∈ S_q, Chebyshev.maxThetaModError (k : ℝ) q) *
              ((Real.log k)⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_comm]
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
  have hIco_split : ∀ (f : ℕ → ℝ), (∑ k ∈ Finset.Ico 2 N, f k) =
      (∑ k ∈ Finset.Ico 2 (M + 1), f k) + ∑ k ∈ Finset.Ico (M + 1) N, f k := fun f ↦
    (Finset.sum_Ico_consecutive f (by omega : 2 ≤ M + 1) hM1_le_N).symm
  rw [hIco_split] at habel_sum
  have hcard_Sq : (S_q.card : ℝ) ≤ Q := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
  let Core : ℝ := z * Real.exp (-c_LP * Real.sqrt (Real.log x)) +
    z ^ (5 / 6 : ℝ) + (Q : ℝ) * Real.sqrt z
  have hCore_nn : 0 ≤ Core := by
    have : 0 ≤ z ^ (5 / 6 : ℝ) := Real.rpow_nonneg (by linarith) _
    dsimp [Core]; positivity
  let M_lg : ℝ := Real.log (z + Q + 2)
  have hM_lg1 : 1 ≤ M_lg := by
    have h6 : Real.exp 1 ≤ z + Q + 2 := by
      have h1 : (1 : ℝ) ≤ Q := Nat.one_le_cast.mpr hQ
      linarith [Real.exp_one_lt_d9]
    simpa [M_lg, Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h6
  have hlogx_M : Real.log x ≤ M_lg :=
    Real.log_le_log (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) Q])
  have hlogz_M : Real.log z ≤ M_lg :=
    Real.log_le_log (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) Q])
  have hQ_sqrt_Core : (Q : ℝ) * Real.sqrt z ≤ Core := by
    have : 0 ≤ z ^ (5 / 6 : ℝ) := Real.rpow_nonneg (by linarith) _
    dsimp [Core]; linarith [show 0 ≤ z * Real.exp (-c_LP * Real.sqrt (Real.log x)) by positivity]
  have hwt_nn : ∀ k : ℕ, 2 ≤ k →
      0 ≤ (Real.log k)⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹ := fun k hk ↦ by
    have hlk : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    exact sub_nonneg.mpr (inv_anti₀ hlk (Real.log_le_log (by exact_mod_cast (by omega : 0 < k))
      (by exact_mod_cast Nat.le_succ k)))
  -- Low `k ∈ Ico 2 (M + 1)`:
  have hlow_k : (∑ k ∈ Finset.Ico 2 (M + 1),
      (∑ q ∈ S_q, Chebyshev.maxThetaModError (k : ℝ) q) *
        ((Real.log k)⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹)) ≤ 4 * (Q : ℝ) * Real.sqrt z := by
    have hterm : ∀ k ∈ Finset.Ico 2 (M + 1),
        (∑ q ∈ S_q, Chebyshev.maxThetaModError (k : ℝ) q) *
          ((Real.log k)⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) ≤
        (2 * (Q : ℝ) * Real.sqrt z) * ((Real.log k)⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) := by
      intro k hk
      rcases Finset.mem_Ico.mp hk with ⟨hk2, hkM1⟩
      have hkz : (k : ℝ) ≤ Real.sqrt z :=
        (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hkM1)).trans (hM_sqrt.trans (Real.sqrt_le_sqrt hxz))
      have hsum_q : (∑ q ∈ S_q, Chebyshev.maxThetaModError (k : ℝ) q) ≤
          2 * (Q : ℝ) * Real.sqrt z := by
        calc _ ≤ ∑ _q ∈ S_q, (2 * (k : ℝ)) := Finset.sum_le_sum fun q hq ↦
                maxThetaModError_le_two_mul_self hk2
                  (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
          _ = (S_q.card : ℝ) * (2 * (k : ℝ)) := by simp
          _ ≤ (Q : ℝ) * (2 * Real.sqrt z) := mul_le_mul hcard_Sq (by linarith) (by positivity)
              (Nat.cast_nonneg _)
          _ = 2 * (Q : ℝ) * Real.sqrt z := by ring
      exact mul_le_mul_of_nonneg_right hsum_q (hwt_nn k hk2)
    have htele : (∑ k ∈ Finset.Ico 2 (M + 1),
        ((Real.log k)⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹)) ≤ 2 := by
      have ht : ∀ K : ℕ, 2 ≤ K →
          (∑ k ∈ Finset.Ico 2 K, ((Real.log k)⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹)) =
            (Real.log 2)⁻¹ - (Real.log K)⁻¹ := by
        intro K hK
        induction K, hK using Nat.le_induction with
        | base => simp
        | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ih]; ring
      rw [ht (M + 1) (by omega)]
      have hlog2_inv : (Real.log 2)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (lt_of_lt_of_le (by norm_num) Real.half_le_log_two) (by norm_num)]
        linarith [Real.half_le_log_two]
      have hM1_nn : 0 ≤ (Real.log ((M + 1 : ℕ) : ℝ))⁻¹ :=
        inv_nonneg.mpr (Real.log_natCast_nonneg _)
      linarith
    calc _ ≤ ∑ k ∈ Finset.Ico 2 (M + 1),
            (2 * (Q : ℝ) * Real.sqrt z) * ((Real.log k)⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) :=
          Finset.sum_le_sum hterm
      _ = (2 * (Q : ℝ) * Real.sqrt z) *
            ∑ k ∈ Finset.Ico 2 (M + 1), ((Real.log k)⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * (Q : ℝ) * Real.sqrt z) * 2 := mul_le_mul_of_nonneg_left htele (by positivity)
      _ = 4 * (Q : ℝ) * Real.sqrt z := by ring
  -- High `k ∈ Icc (M + 1) N` (including `k = N`):
  have hhigh_k : ∀ k : ℕ, M + 1 ≤ k → k ≤ N →
      (∑ q ∈ S_q, Chebyshev.maxThetaModError (k : ℝ) q) ≤
        (C_psi * M_lg ^ 10 + 4 * M_lg) * Core := fun k hk_lo hk_hi ↦ by
    have hkx : Real.sqrt x ≤ (k : ℝ) := hM1_gt.le.trans (Nat.cast_le.mpr hk_lo)
    have hkz : (k : ℝ) ≤ z := (Nat.cast_le.mpr hk_hi).trans hNz
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have htheta_psi : (∑ q ∈ S_q, Chebyshev.maxThetaModError (k : ℝ) q) ≤
        (∑ q ∈ S_q, Chebyshev.maxPsiModError (k : ℝ) q) +
          4 * (Q : ℝ) * Real.sqrt z * Real.log z := by
      calc _ ≤ ∑ q ∈ S_q, (Chebyshev.maxPsiModError (k : ℝ) q +
              4 * Real.sqrt k * Real.log k) :=
            Finset.sum_le_sum fun q hq ↦ Chebyshev.maxThetaModError_le_maxPsiModError_add hk1
              (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
        _ = (∑ q ∈ S_q, Chebyshev.maxPsiModError (k : ℝ) q) +
              (S_q.card : ℝ) * (4 * Real.sqrt k * Real.log k) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by
            have h1 : (S_q.card : ℝ) * (4 * Real.sqrt k * Real.log k) ≤
                4 * (Q : ℝ) * Real.sqrt z * Real.log z := by
              have hprod : Real.sqrt k * Real.log k ≤ Real.sqrt z * Real.log z :=
                mul_le_mul (Real.sqrt_le_sqrt hkz)
                  (Real.log_le_log (by positivity) hkz)
                  (Real.log_natCast_nonneg k) (Real.sqrt_nonneg z)
              calc (S_q.card : ℝ) * (4 * Real.sqrt k * Real.log k)
                  ≤ (Q : ℝ) * (4 * (Real.sqrt z * Real.log z)) :=
                    mul_le_mul hcard_Sq (by linarith) (by positivity) (Nat.cast_nonneg _)
                _ = 4 * (Q : ℝ) * Real.sqrt z * Real.log z := by ring
            linarith
    have hpsi_bd : (∑ q ∈ S_q, Chebyshev.maxPsiModError (k : ℝ) q) ≤ C_psi * M_lg ^ 10 * Core := by
      refine (hB_psi hQ hkx).trans ?_
      have hlogk_M : Real.log ((k : ℝ) + Q + 2) ≤ M_lg :=
        Real.log_le_log (by positivity) (by linarith)
      have hk56 : (k : ℝ) ^ (5 / 6 : ℝ) ≤ z ^ (5 / 6 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg k) hkz (by norm_num)
      have hsqrt_kz : Real.sqrt k ≤ Real.sqrt z := Real.sqrt_le_sqrt hkz
      have hk_core : (k : ℝ) * Real.exp (-c_LP * Real.sqrt (Real.log x)) +
          (k : ℝ) ^ (5 / 6 : ℝ) + (Q : ℝ) * Real.sqrt k ≤ Core := by
        dsimp [Core]
        gcongr
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlogk_M 10) hC_psi.le)
        hk_core (by positivity) (by positivity)
    have htail_bd : 4 * (Q : ℝ) * Real.sqrt z * Real.log z ≤ 4 * M_lg * Core := by
      calc 4 * (Q : ℝ) * Real.sqrt z * Real.log z
          = 4 * Real.log z * ((Q : ℝ) * Real.sqrt z) := by ring
        _ ≤ 4 * M_lg * Core := mul_le_mul (mul_le_mul_of_nonneg_left hlogz_M zero_le_four)
            hQ_sqrt_Core (by positivity) (by positivity)
    linarith
  have htele_hi : (Real.log N)⁻¹ +
      ∑ k ∈ Finset.Ico (M + 1) N, ((Real.log k)⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) ≤
      2 / Real.log x := by
    have ht : ∀ K : ℕ, M + 1 ≤ K →
        (Real.log K)⁻¹ +
          (∑ k ∈ Finset.Ico (M + 1) K, ((Real.log k)⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹)) =
          (Real.log ((M + 1 : ℕ) : ℝ))⁻¹ := by
      intro K hK
      induction K, hK using Nat.le_induction with
      | base => simp
      | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ← ih]; ring
    rw [ht N hM1_le_N]
    have hlog_sqrt : Real.log x / 2 ≤ Real.log ((M + 1 : ℕ) : ℝ) := by
      have h1 := Real.log_le_log (Real.sqrt_pos.mpr (by linarith)) hM1_gt.le
      rwa [Real.log_sqrt (by linarith)] at h1
    rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) hlogx_pos]
    linarith
  have hhigh_all : (∑ q ∈ S_q, Chebyshev.maxThetaModError (N : ℝ) q) * (Real.log N)⁻¹ +
      ∑ k ∈ Finset.Ico (M + 1) N, (∑ q ∈ S_q, Chebyshev.maxThetaModError (k : ℝ) q) *
        ((Real.log k)⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) ≤
      (2 * C_psi + 8) * M_lg ^ 10 / Real.log x * Core := by
    have hNN : (∑ q ∈ S_q, Chebyshev.maxThetaModError (N : ℝ) q) ≤
        (C_psi * M_lg ^ 10 + 4 * M_lg) * Core := hhigh_k N hM1_le_N le_rfl
    have hsum_ico : (∑ k ∈ Finset.Ico (M + 1) N,
        (∑ q ∈ S_q, Chebyshev.maxThetaModError (k : ℝ) q) *
          ((Real.log k)⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹)) ≤
        ((C_psi * M_lg ^ 10 + 4 * M_lg) * Core) *
          ∑ k ∈ Finset.Ico (M + 1) N, ((Real.log k)⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rcases Finset.mem_Ico.mp hk with ⟨hk_lo, hk_hi⟩
      have hk2 : 2 ≤ k := by omega
      exact mul_le_mul_of_nonneg_right (hhigh_k k hk_lo hk_hi.le) (hwt_nn k hk2)
    have hlogN_inv_nn : 0 ≤ (Real.log (N : ℝ))⁻¹ := inv_nonneg.mpr (Real.log_natCast_nonneg N)
    have hcomb : (∑ q ∈ S_q, Chebyshev.maxThetaModError (N : ℝ) q) * (Real.log N)⁻¹ +
        ∑ k ∈ Finset.Ico (M + 1) N, (∑ q ∈ S_q, Chebyshev.maxThetaModError (k : ℝ) q) *
          ((Real.log k)⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) ≤
        ((C_psi * M_lg ^ 10 + 4 * M_lg) * Core) * (2 / Real.log x) := by
      calc _ ≤ ((C_psi * M_lg ^ 10 + 4 * M_lg) * Core) * (Real.log N)⁻¹ +
              ((C_psi * M_lg ^ 10 + 4 * M_lg) * Core) *
                ∑ k ∈ Finset.Ico (M + 1) N, ((Real.log k)⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) :=
            _root_.add_le_add (mul_le_mul_of_nonneg_right hNN hlogN_inv_nn) hsum_ico
        _ = ((C_psi * M_lg ^ 10 + 4 * M_lg) * Core) * ((Real.log N)⁻¹ +
              ∑ k ∈ Finset.Ico (M + 1) N, ((Real.log k)⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹)) := by
            ring
        _ ≤ ((C_psi * M_lg ^ 10 + 4 * M_lg) * Core) * (2 / Real.log x) :=
            mul_le_mul_of_nonneg_left htele_hi (by positivity)
    have hM1_10 : M_lg ≤ M_lg ^ 10 := le_self_pow₀ hM_lg1 (by decide)
    have h1 : C_psi * M_lg ^ 10 + 4 * M_lg ≤ (C_psi + 4) * M_lg ^ 10 := by
      have h4 : 4 * M_lg ≤ 4 * M_lg ^ 10 := mul_le_mul_of_nonneg_left hM1_10 zero_le_four
      linarith
    have h2 : ((C_psi * M_lg ^ 10 + 4 * M_lg) * Core) * (2 / Real.log x) ≤
        ((C_psi + 4) * M_lg ^ 10 * Core) * (2 / Real.log x) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hCore_nn) (by positivity)
    exact (hcomb.trans h2).trans_eq (by ring)
  have hlow_as_M : 4 * (Q : ℝ) * Real.sqrt z ≤ 4 * M_lg ^ 10 / Real.log x * Core := by
    have h1M10 : Real.log x ≤ M_lg ^ 10 := hlogx_M.trans (le_self_pow₀ hM_lg1 (by decide))
    calc 4 * (Q : ℝ) * Real.sqrt z
        = 4 * Real.log x / Real.log x * ((Q : ℝ) * Real.sqrt z) := by
          field_simp [hlogx_pos.ne']
      _ ≤ 4 * M_lg ^ 10 / Real.log x * Core :=
          mul_le_mul (div_le_div_of_nonneg_right (by linarith) hlogx_pos.le)
            hQ_sqrt_Core (by positivity) (by positivity)
  linarith [habel_sum, hlow_k, hhigh_all, hlow_as_M,
    show (2 * C_psi + 8) * M_lg ^ 10 / Real.log x * Core + 4 * M_lg ^ 10 / Real.log x * Core =
      (2 * C_psi + 12) * M_lg ^ 10 / Real.log x * Core by ring]

private lemma pow_le_exp_mul_sqrt_aux {a : ℝ} (ha : 0 < a) (m : ℕ) {u : ℝ}
    (hu : max 1 (((2 * m + 1).factorial / a ^ (2 * m + 1)) ^ 2) ≤ u) :
    u ^ m ≤ Real.exp (a * Real.sqrt u) := by
  let t : ℝ := Real.sqrt u
  have ht1 : 1 ≤ t := Real.one_le_sqrt.mpr ((le_max_left _ _).trans hu)
  have ht_pos : 0 < t := by linarith
  have h_fac : ((2 * m + 1).factorial : ℝ) / a ^ (2 * m + 1) ≤ t := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ ((2 * m + 1).factorial : ℝ) / a ^ (2 * m + 1))]
    exact Real.sqrt_le_sqrt ((le_max_right _ _).trans hu)
  have hexp := Real.pow_div_factorial_le_exp (a * t) (by positivity) (2 * m + 1)
  have hfac_pos : (0 : ℝ) < (2 * m + 1).factorial :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpow_le : t ^ (2 * m + 1) ≤ t * Real.exp (a * t) := by
    have h1 : (a * t) ^ (2 * m + 1) ≤ (2 * m + 1).factorial * Real.exp (a * t) :=
      ((div_le_iff₀ hfac_pos).mp hexp).trans_eq (mul_comm _ _)
    rw [mul_pow] at h1
    have h2 : t ^ (2 * m + 1) ≤
        ((2 * m + 1).factorial / a ^ (2 * m + 1)) * Real.exp (a * t) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    exact h2.trans (mul_le_mul_of_nonneg_right h_fac (Real.exp_pos _).le)
  have ht2m : t ^ (2 * m) = u ^ m := by
    rw [pow_mul, Real.sq_sqrt (by linarith [(le_max_left _ _).trans hu])]
  rw [← ht2m]
  have hmul : t * t ^ (2 * m) ≤ t * Real.exp (a * t) := by
    rw [mul_comm t, ← pow_succ]; exact hpow_le
  exact le_of_mul_le_mul_left hmul ht_pos

/-- **Landau–Page exponential-saving window bound for `Nat.maxPrimeCountingModError`.**
There exist absolute constants $c_1, c > 0$ such that for all $0 \le \theta < 1/2$, $1 \le C_z$, and
$\beta_1, \beta_2 \ge 0$, there exist $C > 0$ and $x_0 \ge 16$ such that for all $x \ge x_0$, there
exists an exceptional modulus $B \in [1, \exp(c_1 \sqrt{\log x})]$ — either $B = 1$ or a prime
$B > \log\log x$ — such that for all $1 \le Q \le x^\theta (\log x)^{\beta_1}$ and
$x \le z \le C_z x (\log x)^{\beta_2}$,
$\sum_{1 \le q \le Q,\, (q, B) = 1} E_\pi(z; q) \le C x \exp(-c \sqrt{\log x})$. -/
theorem exists_landauPage_coprime_rpow_window_le :
    ∃ c₁ c : ℝ, 0 < c₁ ∧ 0 < c ∧
      ∀ (θ C_z β₁ β₂ : ℝ), 0 ≤ θ → θ < 1 / 2 → 1 ≤ C_z → 0 ≤ β₁ → 0 ≤ β₂ →
        ∃ (C x₀ : ℝ), 0 < C ∧ 16 ≤ x₀ ∧
          ∀ x : ℝ, x₀ ≤ x →
            ∃ B : ℕ, 1 ≤ B ∧ (B : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log x)) ∧
              (B = 1 ∨ (B.Prime ∧ Real.log (Real.log x) < (B : ℝ))) ∧
              ∀ {Q : ℕ}, 1 ≤ Q → (Q : ℝ) ≤ x ^ θ * (Real.log x) ^ β₁ →
                ∀ {z : ℝ}, x ≤ z → z ≤ C_z * x * (Real.log x) ^ β₂ →
                  (∑ q ∈ (Finset.Icc 1 Q).filter (·.Coprime B),
                      Nat.maxPrimeCountingModError z q) ≤
                    C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨c₁, c_LP, C_LP, x₀, hc₁, hc_LP, hC_LP, hx₀, hLP⟩ :=
    exists_landauPage_coprime_sum_maxPrimeCountingModError_le
  let c : ℝ := min (c_LP / 2) (1 / 12)
  have hc_pos : 0 < c := lt_min (by positivity) (by norm_num)
  have hc_le_LP : c ≤ c_LP / 2 := min_le_left _ _
  have hc_le_12 : c ≤ 1 / 12 := min_le_right _ _
  refine ⟨c₁, c, hc₁, hc_pos, fun θ C_z β₁ β₂ hθ0 hθ12 hCz hβ₁ hβ₂ ↦ ?_⟩
  let δ : ℝ := 1 / 2 - θ
  have hδ_pos : 0 < δ := sub_pos.mpr hθ12
  let m₀ : ℕ := ⌈max β₁ β₂⌉₊
  let m₁ : ℕ := ⌈10 + β₂⌉₊
  let m₂ : ℕ := ⌈10 + 5 * β₂ / 6⌉₊
  let m₃ : ℕ := ⌈10 + β₁ + β₂ / 2⌉₊
  let K₀ : ℝ := ((2 * m₀ + 1).factorial : ℝ) ^ 2
  let K₁ : ℝ := (((2 * m₁ + 1).factorial : ℝ) / (c_LP / 2) ^ (2 * m₁ + 1)) ^ 2
  let K₂ : ℝ := (((2 * m₂ + 1).factorial : ℝ) / (1 / 12 : ℝ) ^ (2 * m₂ + 1)) ^ 2
  let K₃ : ℝ := (((2 * m₃ + 1).factorial : ℝ) / (δ / 2) ^ (2 * m₃ + 1)) ^ 2
  let U_min : ℝ := max (Real.log x₀) (max 1 (max ((2 * c / δ) ^ 2)
    (max K₀ (max K₁ (max K₂ K₃)))))
  let x₁ : ℝ := max x₀ (max (C_z + 3) (Real.exp U_min))
  let C_fin : ℝ := C_LP * (3 : ℝ) ^ 10 * (C_z + C_z ^ (5 / 6 : ℝ) + Real.sqrt C_z)
  have hCz_pos : 0 < C_z := by linarith
  refine ⟨C_fin, x₁, by positivity, hx₀.trans (le_max_left _ _), fun x hx ↦ ?_⟩
  have hx_x₀ : x₀ ≤ x := (le_max_left _ _).trans hx
  have hx_Cz : C_z + 3 ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hx16 : 16 ≤ x := hx₀.trans hx_x₀
  have hlogx_ge : U_min ≤ Real.log x := by
    have : Real.exp U_min ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) this
  have hU_tail : max 1 (max ((2 * c / δ) ^ 2) (max K₀ (max K₁ (max K₂ K₃)))) ≤ Real.log x :=
    (le_max_right _ _).trans hlogx_ge
  have hlogx1 : 1 ≤ Real.log x := (le_max_left _ _).trans hU_tail
  have hlogx_pos : 0 < Real.log x := by linarith
  have hsqrt_le_log : Real.sqrt (Real.log x) ≤ Real.log x := by
    rw [Real.sqrt_le_left (by linarith)]
    exact le_self_pow₀ hlogx1 (by decide)
  have hpow0 : (Real.log x) ^ max β₁ β₂ ≤ x := by
    have h1 : (Real.log x) ^ max β₁ β₂ ≤ (Real.log x) ^ m₀ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hlogx1 (Nat.le_ceil _)
    have hK0 : max 1 (((2 * m₀ + 1).factorial / (1 : ℝ) ^ (2 * m₀ + 1)) ^ 2) ≤ Real.log x := by
      have hK0' : K₀ ≤ Real.log x :=
        (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hU_tail))
      simpa [K₀] using max_le hlogx1 hK0'
    have hexp := h1.trans (pow_le_exp_mul_sqrt_aux (by norm_num) m₀ hK0)
    have hexp_x : Real.exp (1 * Real.sqrt (Real.log x)) ≤ x := by
      calc Real.exp (1 * Real.sqrt (Real.log x))
          ≤ Real.exp (Real.log x) := Real.exp_le_exp.mpr (by linarith)
        _ = x := Real.exp_log (by linarith)
    exact hexp.trans hexp_x
  have hpow1 : (Real.log x) ^ (10 + β₂) ≤ Real.exp ((c_LP / 2) * Real.sqrt (Real.log x)) := by
    have h1 : (Real.log x) ^ (10 + β₂) ≤ (Real.log x) ^ m₁ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hlogx1 (Nat.le_ceil _)
    refine h1.trans (pow_le_exp_mul_sqrt_aux (by positivity) m₁ ?_)
    exact max_le hlogx1 ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hU_tail))))
  have hpow2 : (Real.log x) ^ (10 + 5 * β₂ / 6) ≤
      Real.exp ((1 / 12 : ℝ) * Real.sqrt (Real.log x)) := by
    have h1 : (Real.log x) ^ (10 + 5 * β₂ / 6) ≤ (Real.log x) ^ m₂ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hlogx1 (Nat.le_ceil _)
    refine h1.trans (pow_le_exp_mul_sqrt_aux (by norm_num) m₂ ?_)
    exact max_le hlogx1 ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans hU_tail)))))
  have hpow3 : (Real.log x) ^ (10 + β₁ + β₂ / 2) ≤ x ^ (δ / 2) := by
    have h1 : (Real.log x) ^ (10 + β₁ + β₂ / 2) ≤ (Real.log x) ^ m₃ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hlogx1 (Nat.le_ceil _)
    have hexp := h1.trans (pow_le_exp_mul_sqrt_aux (by positivity) m₃
      (max_le hlogx1 ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans hU_tail)))))))
    have hexp_x : Real.exp ((δ / 2) * Real.sqrt (Real.log x)) ≤ x ^ (δ / 2) := by
      rw [Real.rpow_def_of_pos (by linarith), Real.exp_le_exp]
      exact (mul_le_mul_of_nonneg_left hsqrt_le_log (by positivity : 0 ≤ δ / 2)).trans_eq
        (mul_comm _ _)
    exact hexp.trans hexp_x
  have hx_pos : 0 < x := by linarith
  have hCz_nn : 0 ≤ C_z := by linarith
  have hexp_12 : Real.exp ((1 / 12 : ℝ) * Real.sqrt (Real.log x)) ≤ x ^ (1 / 12 : ℝ) := by
    rw [Real.rpow_def_of_pos hx_pos, Real.exp_le_exp]
    nlinarith [hsqrt_le_log]
  have hx_neg12 : x ^ (-(1 / 12 : ℝ)) ≤ Real.exp (-c * Real.sqrt (Real.log x)) := by
    rw [Real.rpow_def_of_pos hx_pos, Real.exp_le_exp]
    have h1 : c * Real.sqrt (Real.log x) ≤ (1 / 12 : ℝ) * Real.sqrt (Real.log x) :=
      mul_le_mul_of_nonneg_right hc_le_12 (Real.sqrt_nonneg _)
    nlinarith [hsqrt_le_log]
  have hx_neg_delta : x ^ (-(δ / 2)) ≤ Real.exp (-c * Real.sqrt (Real.log x)) := by
    have hsq_le : (2 * c / δ) ^ 2 ≤ Real.log x :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hU_tail)
    have h2c : 2 * c / δ ≤ Real.sqrt (Real.log x) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * c / δ)]
      exact Real.sqrt_le_sqrt hsq_le
    have hc_le_d : c ≤ (δ / 2) * Real.sqrt (Real.log x) := by
      have h1 := (div_le_iff₀ hδ_pos).mp h2c
      linarith
    have hmul : c * Real.sqrt (Real.log x) ≤ (δ / 2) * Real.log x := by
      calc c * Real.sqrt (Real.log x)
          ≤ ((δ / 2) * Real.sqrt (Real.log x)) * Real.sqrt (Real.log x) :=
            mul_le_mul_of_nonneg_right hc_le_d (Real.sqrt_nonneg _)
        _ = (δ / 2) * (Real.sqrt (Real.log x) * Real.sqrt (Real.log x)) := by ring
        _ = (δ / 2) * Real.log x := by rw [Real.mul_self_sqrt hlogx_pos.le]
    rw [Real.rpow_def_of_pos hx_pos, Real.exp_le_exp]
    linarith
  obtain ⟨B, hB1, hB_le, hB_pr, hB_pi⟩ := hLP x hx_x₀
  refine ⟨B, hB1, hB_le, hB_pr, fun {Q} hQ hQ_le {z} hxz hz_le ↦ ?_⟩
  have hz_pos : 0 < z := by linarith
  have hQ_nn : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hlogx_b1_ge1 : 1 ≤ (Real.log x) ^ β₁ := Real.one_le_rpow hlogx1 hβ₁
  have hlogx_b2_ge1 : 1 ≤ (Real.log x) ^ β₂ := Real.one_le_rpow hlogx1 hβ₂
  have hlogx_max1 : (Real.log x) ^ β₁ ≤ (Real.log x) ^ max β₁ β₂ :=
    Real.rpow_le_rpow_of_exponent_le hlogx1 (le_max_left _ _)
  have hlogx_max2 : (Real.log x) ^ β₂ ≤ (Real.log x) ^ max β₁ β₂ :=
    Real.rpow_le_rpow_of_exponent_le hlogx1 (le_max_right _ _)
  have hz_Q_2 : z + Q + 2 ≤ (C_z + 3) * x * (Real.log x) ^ max β₁ β₂ := by
    have hQ_x : (Q : ℝ) ≤ x * (Real.log x) ^ max β₁ β₂ := by
      have hx_th : x ^ θ ≤ x :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : θ ≤ 1)).trans_eq
          (Real.rpow_one x)
      exact hQ_le.trans (mul_le_mul hx_th hlogx_max1 (by linarith) hx_pos.le)
    have hz_m : z ≤ C_z * x * (Real.log x) ^ max β₁ β₂ :=
      hz_le.trans (mul_le_mul_of_nonneg_left hlogx_max2 (mul_nonneg hCz_nn hx_pos.le))
    have h2 : (2 : ℝ) ≤ 2 * x * (Real.log x) ^ max β₁ β₂ := by
      have h1 : 1 ≤ (Real.log x) ^ max β₁ β₂ := hlogx_b1_ge1.trans hlogx_max1
      nlinarith
    linarith
  have hlog_zq2 : Real.log (z + Q + 2) ≤ 3 * Real.log x := by
    have h1 : z + Q + 2 ≤ x ^ (3 : ℕ) := by
      have h3_x : (C_z + 3) * x * (Real.log x) ^ max β₁ β₂ ≤ x * x * x :=
        mul_le_mul (mul_le_mul_of_nonneg_right hx_Cz hx_pos.le) hpow0
          (by linarith [hlogx_b1_ge1.trans hlogx_max1]) (mul_nonneg hx_pos.le hx_pos.le)
      exact hz_Q_2.trans (h3_x.trans_eq (by ring))
    have hpos_zq2 : 0 < z + Q + 2 := by linarith
    have hlp := Real.log_le_log hpos_zq2 h1
    rw [Real.log_pow] at hlp
    simpa using hlp
  have hM10 : (Real.log (z + Q + 2)) ^ 10 ≤ (3 : ℝ) ^ 10 * (Real.log x) ^ 10 := by
    have h1 : 0 ≤ Real.log (z + Q + 2) := Real.log_nonneg (by linarith)
    exact (pow_le_pow_left₀ h1 hlog_zq2 10).trans_eq (by ring)
  have hterm1 : (Real.log x) ^ (10 : ℕ) * z * Real.exp (-c_LP * Real.sqrt (Real.log x)) ≤
      C_z * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
    have hpow_split : (Real.log x) ^ (10 : ℕ) * (Real.log x) ^ β₂ =
        (Real.log x) ^ (10 + β₂) := by
      rw [← Real.rpow_natCast (Real.log x) 10, ← Real.rpow_add hlogx_pos]; norm_cast
    have h2exp : Real.exp ((c_LP / 2) * Real.sqrt (Real.log x)) *
        Real.exp (-c_LP * Real.sqrt (Real.log x)) ≤ Real.exp (-c * Real.sqrt (Real.log x)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith only [hc_le_LP, Real.sqrt_nonneg (Real.log x)]
    have hexp_nn : 0 ≤ Real.exp (-c_LP * Real.sqrt (Real.log x)) := (Real.exp_pos _).le
    have hlog10_nn : 0 ≤ (Real.log x) ^ (10 : ℕ) := pow_nonneg hlogx_pos.le 10
    calc (Real.log x) ^ (10 : ℕ) * z * Real.exp (-c_LP * Real.sqrt (Real.log x))
        ≤ (Real.log x) ^ (10 : ℕ) * (C_z * x * (Real.log x) ^ β₂) *
            Real.exp (-c_LP * Real.sqrt (Real.log x)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz_le hlog10_nn) hexp_nn
      _ = C_z * x * ((Real.log x) ^ (10 : ℕ) * (Real.log x) ^ β₂) *
            Real.exp (-c_LP * Real.sqrt (Real.log x)) := by ring
      _ ≤ C_z * x * Real.exp ((c_LP / 2) * Real.sqrt (Real.log x)) *
            Real.exp (-c_LP * Real.sqrt (Real.log x)) := by
          rw [hpow_split]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow1 (mul_nonneg hCz_nn hx_pos.le)) hexp_nn
      _ = C_z * x * (Real.exp ((c_LP / 2) * Real.sqrt (Real.log x)) *
            Real.exp (-c_LP * Real.sqrt (Real.log x))) := by ring
      _ ≤ C_z * x * Real.exp (-c * Real.sqrt (Real.log x)) :=
          mul_le_mul_of_nonneg_left h2exp (mul_nonneg hCz_nn hx_pos.le)
  have hterm2 : (Real.log x) ^ (10 : ℕ) * z ^ (5 / 6 : ℝ) ≤
      C_z ^ (5 / 6 : ℝ) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
    have hz56 : z ^ (5 / 6 : ℝ) ≤ C_z ^ (5 / 6 : ℝ) * x ^ (5 / 6 : ℝ) *
        (Real.log x) ^ (5 * β₂ / 6) := by
      calc z ^ (5 / 6 : ℝ) ≤ (C_z * x * (Real.log x) ^ β₂) ^ (5 / 6 : ℝ) :=
            Real.rpow_le_rpow hz_pos.le hz_le (by norm_num)
        _ = C_z ^ (5 / 6 : ℝ) * x ^ (5 / 6 : ℝ) * ((Real.log x) ^ β₂) ^ (5 / 6 : ℝ) := by
            rw [Real.mul_rpow (mul_nonneg hCz_nn hx_pos.le) (by linarith),
              Real.mul_rpow hCz_nn hx_pos.le]
        _ = C_z ^ (5 / 6 : ℝ) * x ^ (5 / 6 : ℝ) * (Real.log x) ^ (5 * β₂ / 6) := by
            rw [← Real.rpow_mul (by linarith)]; congr 2; ring
    have hlog_pow_le : (Real.log x) ^ (10 : ℕ) * (Real.log x) ^ (5 * β₂ / 6) ≤
        x ^ (1 / 12 : ℝ) := by
      rw [← Real.rpow_natCast (Real.log x) 10, ← Real.rpow_add hlogx_pos,
        show ((10 : ℕ) : ℝ) + 5 * β₂ / 6 = 10 + 5 * β₂ / 6 by norm_num]
      exact hpow2.trans hexp_12
    have hx_comb : x ^ (5 / 6 : ℝ) * x ^ (1 / 12 : ℝ) = x * x ^ (-(1 / 12 : ℝ)) := by
      rw [← Real.rpow_add hx_pos, show (5 / 6 : ℝ) + 1 / 12 = 1 + -(1 / 12 : ℝ) by norm_num,
        Real.rpow_add hx_pos, Real.rpow_one]
    have hCz56_nn : 0 ≤ C_z ^ (5 / 6 : ℝ) := Real.rpow_nonneg hCz_nn _
    have hx56_nn : 0 ≤ x ^ (5 / 6 : ℝ) := Real.rpow_nonneg hx_pos.le _
    calc (Real.log x) ^ (10 : ℕ) * z ^ (5 / 6 : ℝ)
        ≤ (Real.log x) ^ (10 : ℕ) *
            (C_z ^ (5 / 6 : ℝ) * x ^ (5 / 6 : ℝ) * (Real.log x) ^ (5 * β₂ / 6)) :=
          mul_le_mul_of_nonneg_left hz56 (pow_nonneg hlogx_pos.le 10)
      _ = C_z ^ (5 / 6 : ℝ) * x ^ (5 / 6 : ℝ) *
            ((Real.log x) ^ (10 : ℕ) * (Real.log x) ^ (5 * β₂ / 6)) := by ring
      _ ≤ C_z ^ (5 / 6 : ℝ) * x ^ (5 / 6 : ℝ) * x ^ (1 / 12 : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_pow_le (mul_nonneg hCz56_nn hx56_nn)
      _ = C_z ^ (5 / 6 : ℝ) * (x ^ (5 / 6 : ℝ) * x ^ (1 / 12 : ℝ)) := by ring
      _ = C_z ^ (5 / 6 : ℝ) * x * x ^ (-(1 / 12 : ℝ)) := by rw [hx_comb]; ring
      _ ≤ C_z ^ (5 / 6 : ℝ) * x * Real.exp (-c * Real.sqrt (Real.log x)) :=
          mul_le_mul_of_nonneg_left hx_neg12 (mul_nonneg hCz56_nn hx_pos.le)
  have hterm3 : (Real.log x) ^ (10 : ℕ) * ((Q : ℝ) * Real.sqrt z) ≤
      Real.sqrt C_z * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
    have hsqrt_b : Real.sqrt ((Real.log x) ^ β₂) = (Real.log x) ^ (β₂ / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hlogx_pos.le]; congr 1; ring
    have hsqrt_z : Real.sqrt z ≤ Real.sqrt C_z * Real.sqrt x * (Real.log x) ^ (β₂ / 2) := by
      calc Real.sqrt z ≤ Real.sqrt (C_z * x * (Real.log x) ^ β₂) := Real.sqrt_le_sqrt hz_le
        _ = Real.sqrt C_z * Real.sqrt x * Real.sqrt ((Real.log x) ^ β₂) := by
            rw [Real.sqrt_mul (mul_nonneg hCz_nn hx_pos.le), Real.sqrt_mul hCz_nn]
        _ = Real.sqrt C_z * Real.sqrt x * (Real.log x) ^ (β₂ / 2) := by rw [hsqrt_b]
    have hQsqrt : (Q : ℝ) * Real.sqrt z ≤
        Real.sqrt C_z * x ^ (θ + 1 / 2) * (Real.log x) ^ (β₁ + β₂ / 2) := by
      have hx_th : x ^ θ * Real.sqrt x = x ^ (θ + 1 / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]
      have hlogb : (Real.log x) ^ β₁ * (Real.log x) ^ (β₂ / 2) =
          (Real.log x) ^ (β₁ + β₂ / 2) := by
        rw [← Real.rpow_add hlogx_pos]
      calc (Q : ℝ) * Real.sqrt z
          ≤ (x ^ θ * (Real.log x) ^ β₁) *
              (Real.sqrt C_z * Real.sqrt x * (Real.log x) ^ (β₂ / 2)) :=
            mul_le_mul hQ_le hsqrt_z (Real.sqrt_nonneg z)
              (mul_nonneg (Real.rpow_nonneg hx_pos.le _) (by linarith))
        _ = Real.sqrt C_z * (x ^ θ * Real.sqrt x) *
              ((Real.log x) ^ β₁ * (Real.log x) ^ (β₂ / 2)) := by ring
        _ = Real.sqrt C_z * x ^ (θ + 1 / 2) * (Real.log x) ^ (β₁ + β₂ / 2) := by
            rw [hx_th, hlogb]
    have hlog_pow_le : (Real.log x) ^ (10 : ℕ) * (Real.log x) ^ (β₁ + β₂ / 2) ≤ x ^ (δ / 2) := by
      rw [← Real.rpow_natCast (Real.log x) 10, ← Real.rpow_add hlogx_pos,
        show ((10 : ℕ) : ℝ) + (β₁ + β₂ / 2) = 10 + β₁ + β₂ / 2 by push_cast; ring]
      exact hpow3
    have hx_comb : x ^ (θ + 1 / 2) * x ^ (δ / 2) = x * x ^ (-(δ / 2)) := by
      rw [← Real.rpow_add hx_pos, show θ + 1 / 2 + δ / 2 = 1 + -(δ / 2) by dsimp [δ]; ring,
        Real.rpow_add hx_pos, Real.rpow_one]
    have hsqrtCz_nn : 0 ≤ Real.sqrt C_z := Real.sqrt_nonneg _
    have hxth_nn : 0 ≤ x ^ (θ + 1 / 2) := Real.rpow_nonneg hx_pos.le _
    calc (Real.log x) ^ (10 : ℕ) * ((Q : ℝ) * Real.sqrt z)
        ≤ (Real.log x) ^ (10 : ℕ) *
            (Real.sqrt C_z * x ^ (θ + 1 / 2) * (Real.log x) ^ (β₁ + β₂ / 2)) :=
          mul_le_mul_of_nonneg_left hQsqrt (pow_nonneg hlogx_pos.le 10)
      _ = Real.sqrt C_z * x ^ (θ + 1 / 2) *
            ((Real.log x) ^ (10 : ℕ) * (Real.log x) ^ (β₁ + β₂ / 2)) := by ring
      _ ≤ Real.sqrt C_z * x ^ (θ + 1 / 2) * x ^ (δ / 2) :=
          mul_le_mul_of_nonneg_left hlog_pow_le (mul_nonneg hsqrtCz_nn hxth_nn)
      _ = Real.sqrt C_z * (x ^ (θ + 1 / 2) * x ^ (δ / 2)) := by ring
      _ = Real.sqrt C_z * x * x ^ (-(δ / 2)) := by rw [hx_comb]; ring
      _ ≤ Real.sqrt C_z * x * Real.exp (-c * Real.sqrt (Real.log x)) :=
          mul_le_mul_of_nonneg_left hx_neg_delta (mul_nonneg hsqrtCz_nn hx_pos.le)
  have hmain_pi := hB_pi hQ hxz
  have hdrop_log : C_LP * (Real.log (z + Q + 2)) ^ 10 / Real.log x *
      (z * Real.exp (-c_LP * Real.sqrt (Real.log x)) + z ^ (5 / 6 : ℝ) + (Q : ℝ) * Real.sqrt z) ≤
      C_LP * (3 : ℝ) ^ 10 * ((Real.log x) ^ 10 * (z * Real.exp (-c_LP * Real.sqrt (Real.log x)) +
        z ^ (5 / 6 : ℝ) + (Q : ℝ) * Real.sqrt z)) := by
    have hdiv : (Real.log (z + Q + 2)) ^ 10 / Real.log x ≤ (3 : ℝ) ^ 10 * (Real.log x) ^ 10 :=
      (_root_.div_le_self (pow_nonneg (Real.log_nonneg (by linarith)) 10) hlogx1).trans hM10
    have hcore_nn : 0 ≤ z * Real.exp (-c_LP * Real.sqrt (Real.log x)) + z ^ (5 / 6 : ℝ) +
        (Q : ℝ) * Real.sqrt z := by
      have : 0 ≤ z ^ (5 / 6 : ℝ) := Real.rpow_nonneg (by linarith) _
      positivity
    calc C_LP * (Real.log (z + Q + 2)) ^ 10 / Real.log x *
          (z * Real.exp (-c_LP * Real.sqrt (Real.log x)) + z ^ (5 / 6 : ℝ) + (Q : ℝ) * Real.sqrt z)
        = C_LP * ((Real.log (z + Q + 2)) ^ 10 / Real.log x) *
            (z * Real.exp (-c_LP * Real.sqrt (Real.log x)) +
              z ^ (5 / 6 : ℝ) + (Q : ℝ) * Real.sqrt z) := by ring
      _ ≤ C_LP * ((3 : ℝ) ^ 10 * (Real.log x) ^ 10) *
            (z * Real.exp (-c_LP * Real.sqrt (Real.log x)) +
              z ^ (5 / 6 : ℝ) + (Q : ℝ) * Real.sqrt z) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv hC_LP.le) hcore_nn
      _ = C_LP * (3 : ℝ) ^ 10 * ((Real.log x) ^ 10 *
            (z * Real.exp (-c_LP * Real.sqrt (Real.log x)) +
              z ^ (5 / 6 : ℝ) + (Q : ℝ) * Real.sqrt z)) := by ring
  have hsum3 : (Real.log x) ^ (10 : ℕ) * (z * Real.exp (-c_LP * Real.sqrt (Real.log x)) +
      z ^ (5 / 6 : ℝ) + (Q : ℝ) * Real.sqrt z) ≤
      (C_z + C_z ^ (5 / 6 : ℝ) + Real.sqrt C_z) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
    calc (Real.log x) ^ (10 : ℕ) * (z * Real.exp (-c_LP * Real.sqrt (Real.log x)) +
          z ^ (5 / 6 : ℝ) + (Q : ℝ) * Real.sqrt z)
        = (Real.log x) ^ (10 : ℕ) * z * Real.exp (-c_LP * Real.sqrt (Real.log x)) +
            (Real.log x) ^ (10 : ℕ) * z ^ (5 / 6 : ℝ) +
            (Real.log x) ^ (10 : ℕ) * ((Q : ℝ) * Real.sqrt z) := by ring
      _ ≤ C_z * x * Real.exp (-c * Real.sqrt (Real.log x)) +
            C_z ^ (5 / 6 : ℝ) * x * Real.exp (-c * Real.sqrt (Real.log x)) +
            Real.sqrt C_z * x * Real.exp (-c * Real.sqrt (Real.log x)) :=
          _root_.add_le_add (_root_.add_le_add hterm1 hterm2) hterm3
      _ = (C_z + C_z ^ (5 / 6 : ℝ) + Real.sqrt C_z) * x *
            Real.exp (-c * Real.sqrt (Real.log x)) := by ring
  exact (hmain_pi.trans hdrop_log).trans ((mul_le_mul_of_nonneg_left hsum3 (by positivity)).trans_eq
    (by dsimp [C_fin]; ring))

end PaperLib.Nat


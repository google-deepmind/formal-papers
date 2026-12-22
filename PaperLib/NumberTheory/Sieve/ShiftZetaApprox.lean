module

public import PaperLib.NumberTheory.Sieve.ShiftDirichlet

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# Uniform Zeta-Ratio Approximation for One-Variable Shifted Sieve Series

This module bounds the Euler-product ratio between the one-variable shifted Goldston–Yıldırım
Dirichlet series and the product of local Riemann zeta ratios across the open right half-plane
$\mathrm{Re}(z_i), \mathrm{Re}(z'_i) > 0$, isolating the prime-collision contribution
`Dynamics.shiftSingularSum w h`.

## Main declarations

* `Dynamics.norm_sieveDirichletSum_shift_sub_zetaProd_le`.

## References

* Péter P. Varjú, Max Wenqiang Xu, *A random polynomial with multiplicative coefficients is
  almost surely irreducible*, arXiv:2511.04240 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

open Filter Set Real Complex
open scoped BigOperators Topology

private lemma oneCoordForm_nz {t : ℕ} (i : Fin t) : ∃ a : Fin 1, oneCoordForm t i a ≠ 0 :=
  ⟨0, by simp [oneCoordForm_def]⟩

private lemma oneCoordForm_le {t : ℕ} (i : Fin t) (a : Fin 1) : |oneCoordForm t i a| ≤ (1 : ℤ) := by
  simp [oneCoordForm_def]

private lemma norm_prod_sub_one_le_exp {ι : Type*} (s : Finset ι)
    (u : ι → ℂ) (δ : ι → ℝ) (hδ : ∀ x ∈ s, 0 ≤ δ x ∧ ‖u x - 1‖ ≤ δ x) :
    ‖(∏ x ∈ s, u x) - 1‖ ≤ Real.exp (∑ x ∈ s, δ x) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    have hx := hδ x (Finset.mem_insert_self x s)
    have hs := ih fun y hy ↦ hδ y (Finset.mem_insert_of_mem hy)
    rw [Finset.prod_insert hxs, Finset.sum_insert hxs, Real.exp_add]
    set P := ∏ y ∈ s, u y
    have hsplit : u x * P - 1 = (u x - 1) * (P - 1) + (u x - 1) + (P - 1) := by ring
    rw [hsplit]
    have h1 : 1 + δ x ≤ Real.exp (δ x) := by linarith [Real.add_one_le_exp (δ x)]
    have h2 : 1 + ‖P - 1‖ ≤ Real.exp (∑ y ∈ s, δ y) := by linarith
    have hmul := mul_le_mul (by linarith [hx.2] : 1 + ‖u x - 1‖ ≤ Real.exp (δ x)) h2
      (by positivity) (by positivity)
    calc ‖(u x - 1) * (P - 1) + (u x - 1) + (P - 1)‖
        ≤ ‖(u x - 1) * (P - 1) + (u x - 1)‖ + ‖P - 1‖ := norm_add_le _ _
      _ ≤ ‖(u x - 1) * (P - 1)‖ + ‖u x - 1‖ + ‖P - 1‖ := by
          linarith [norm_add_le ((u x - 1) * (P - 1)) (u x - 1)]
      _ = (1 + ‖u x - 1‖) * (1 + ‖P - 1‖) - 1 := by rw [norm_mul]; ring
      _ ≤ Real.exp (δ x) * Real.exp (∑ y ∈ s, δ y) - 1 := by linarith

private lemma norm_prod_sub_prod_le_shift {ι : Type*} (s : Finset ι) (f g : ι → ℂ)
    (M : ℝ) (hM : 1 ≤ M) (hf : ∀ i ∈ s, ‖f i‖ ≤ M) (hg : ∀ i ∈ s, ‖g i‖ ≤ M) :
    ‖(∏ i ∈ s, f i) - (∏ i ∈ s, g i)‖ ≤ M ^ s.card * ∑ i ∈ s, ‖f i - g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has, Finset.sum_insert has,
      Finset.card_insert_of_notMem has, pow_add, pow_one]
    have ha_f := hf a (Finset.mem_insert_self a s)
    have hs_f : ∀ i ∈ s, ‖f i‖ ≤ M := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hs_g : ∀ i ∈ s, ‖g i‖ ≤ M := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hprod_g : ‖∏ i ∈ s, g i‖ ≤ M ^ s.card := by
      rw [norm_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hs_g).trans_eq (by simp)
    have hih := ih hs_f hs_g
    have hsplit : f a * (∏ i ∈ s, f i) - g a * (∏ i ∈ s, g i) =
        (f a - g a) * (∏ i ∈ s, g i) + f a * ((∏ i ∈ s, f i) - (∏ i ∈ s, g i)) := by ring
    rw [hsplit]
    calc ‖(f a - g a) * (∏ i ∈ s, g i) + f a * ((∏ i ∈ s, f i) - (∏ i ∈ s, g i))‖
        ≤ ‖f a - g a‖ * ‖∏ i ∈ s, g i‖ + ‖f a‖ * ‖(∏ i ∈ s, f i) - (∏ i ∈ s, g i)‖ := by
          rw [← norm_mul, ← norm_mul]; exact norm_add_le _ _
      _ ≤ ‖f a - g a‖ * M ^ s.card + M * (M ^ s.card * ∑ i ∈ s, ‖f i - g i‖) := by gcongr
      _ ≤ M ^ s.card * M * (‖f a - g a‖ + ∑ i ∈ s, ‖f i - g i‖) := by
          have h1 : 1 * M ^ s.card ≤ M ^ s.card * M :=
            (one_mul _).trans_le (le_mul_of_one_le_right (by positivity) hM)
          nlinarith [norm_nonneg (f a - g a)]

private lemma sum_inv_sq_primesBelow_gt_le {w : ℕ} (hw : 1 ≤ w) (K : ℕ) :
    ∑ p ∈ (Nat.primesBelow K).filter (w < ·), ((p : ℝ) ^ 2)⁻¹ ≤ (w : ℝ)⁻¹ := by
  set M := max K (w + 1)
  have hsub : (Nat.primesBelow K).filter (w < ·) ⊆ Finset.Ico (w + 1) M := by
    intro p hp
    simp only [Finset.mem_filter, Nat.mem_primesBelow, Finset.mem_Ico] at hp ⊢
    exact ⟨by omega, lt_of_lt_of_le hp.1.1 (le_max_left K (w + 1))⟩
  have hstep1 : ∑ p ∈ (Nat.primesBelow K).filter (w < ·), ((p : ℝ) ^ 2)⁻¹ ≤
      ∑ n ∈ Finset.Ico (w + 1) M, ((n : ℝ) ^ 2)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hstep2 : ∑ n ∈ Finset.Ico (w + 1) M, ((n : ℝ) ^ 2)⁻¹ ≤
      ∑ n ∈ Finset.Ico (w + 1) M, (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹) := by
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn2 : 2 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hdiff : ((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹ = (((n - 1 : ℕ) : ℝ) * (n : ℝ))⁻¹ := by
      have hsub1 : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
        have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (by omega : n - 1 + 1 = n)
        linarith
      rw [inv_sub_inv hn1_pos.ne' hn_pos.ne', hsub1, one_div]
    rw [hdiff]
    refine inv_anti₀ (mul_pos hn1_pos hn_pos) ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.sub_le n 1)) hn_pos.le
  have htelesc : ∑ n ∈ Finset.Ico (w + 1) M, (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹) =
      (w : ℝ)⁻¹ - ((M - 1 : ℕ) : ℝ)⁻¹ := by
    have hle : w ≤ M - 1 := by omega
    have hbij : ∑ n ∈ Finset.Ico (w + 1) M, (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹) =
        ∑ k ∈ Finset.Ico w (M - 1), ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) := by
      refine Finset.sum_bij (fun n _ ↦ n - 1) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
      · intro n₁ hn₁ n₂ hn₂ heq; simp only [Finset.mem_Ico] at hn₁ hn₂; omega
      · intro k hk; simp only [Finset.mem_Ico] at hk
        exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel k 1⟩
      · intro n hn; have hn1 : 1 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
        rw [Nat.sub_add_cancel hn1]
    rw [hbij]
    simpa [sub_eq_add_neg, add_comm] using Finset.sum_Ico_sub (fun k : ℕ ↦ -((k : ℝ)⁻¹)) hle
  have hnonneg : (0 : ℝ) ≤ ((M - 1 : ℕ) : ℝ)⁻¹ := by positivity
  linarith

private noncomputable def shiftZetaLocalFactor (p : ℕ) (z₁ z₂ : ℂ) : ℂ :=
  ((1 - (p : ℂ) ^ (-(1 + z₁))) * (1 - (p : ℂ) ^ (-(1 + z₂)))) /
    (1 - (p : ℂ) ^ (-(1 + z₁ + z₂)))

private lemma norm_natCast_cpow_neg_one_add_le' {p : ℕ} (hp : 2 ≤ p) {w : ℂ} (hw : 0 < w.re) :
    ‖(p : ℂ) ^ (-(1 + w))‖ ≤ (p : ℝ)⁻¹ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, Complex.neg_re,
    Complex.add_re, Complex.one_re, Real.rpow_neg hp_pos.le]
  refine inv_anti₀ (by positivity) ?_
  calc (p : ℝ) = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (p : ℝ) ^ (1 + w.re) := Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith)

private lemma norm_one_sub_natCast_cpow_ge_half' {p : ℕ} (hp : 2 ≤ p) {w : ℂ} (hw : 0 < w.re) :
    (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - (p : ℂ) ^ (-(1 + w))‖ := by
  have h1 := norm_natCast_cpow_neg_one_add_le' hp hw
  have h2 : (p : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hp)
  have htri := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-(1 + w)))
  rw [norm_one] at htri
  linarith

private lemma norm_one_sub_natCast_cpow_neg_le' {p : ℕ} (hp : 1 ≤ p) {w : ℂ} (hw : 0 ≤ w.re) :
    ‖(1 : ℂ) - (p : ℂ) ^ (-w)‖ ≤ 2 * ‖w‖ * Real.log (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp)
  have hcpow : (p : ℂ) ^ (-w) = Complex.exp (-(w * (Real.log (p : ℝ) : ℂ))) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hp_pos.ne'),
      ← Complex.ofReal_natCast, ← Complex.ofReal_log hp_pos.le]
    congr 1; ring
  rw [hcpow, norm_sub_rev]
  set u : ℂ := -(w * (Real.log (p : ℝ) : ℂ))
  have hunorm : ‖u‖ = ‖w‖ * Real.log (p : ℝ) := by
    simp only [u, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nn]
  by_cases hle : ‖u‖ ≤ 1
  · calc ‖Complex.exp u - 1‖ ≤ 2 * ‖u‖ := Complex.norm_exp_sub_one_le hle
      _ = 2 * ‖w‖ * Real.log (p : ℝ) := by rw [hunorm]; ring
  · have hre : u.re ≤ 0 := by
      simp only [u, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      nlinarith
    have hexp : ‖Complex.exp u‖ ≤ 1 := by rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr hre
    calc ‖Complex.exp u - 1‖ ≤ ‖Complex.exp u‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith
      _ ≤ 2 * ‖u‖ := by linarith [le_of_not_ge hle]
      _ = 2 * ‖w‖ * Real.log (p : ℝ) := by rw [hunorm]; ring

private lemma norm_one_sub_inv_div_shiftZeta_sub_one_le {p : ℕ} (hp : 2 ≤ p)
    {z₁ z₂ : ℂ} (h1 : 0 < z₁.re) (h2 : 0 < z₂.re) :
    ‖(1 - (p : ℂ)⁻¹) / shiftZetaLocalFactor p z₁ z₂ - 1‖ ≤ 64 * ‖z₁‖ * ‖z₂‖ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp_pos.ne'
  set u : ℂ := (p : ℂ) ^ (-z₁)
  set v : ℂ := (p : ℂ) ^ (-z₂)
  set x : ℂ := (p : ℂ)⁻¹
  have h12 : 0 < (z₁ + z₂).re := by simp; linarith
  have ha_eq : (p : ℂ) ^ (-(1 + z₁)) = x * u := by
    rw [show -(1 + z₁) = -(1 : ℂ) + (-z₁) by ring, Complex.cpow_add _ _ hp_ne, Complex.cpow_neg_one]
  have hb_eq : (p : ℂ) ^ (-(1 + z₂)) = x * v := by
    rw [show -(1 + z₂) = -(1 : ℂ) + (-z₂) by ring, Complex.cpow_add _ _ hp_ne, Complex.cpow_neg_one]
  have hc_eq : (p : ℂ) ^ (-(1 + z₁ + z₂)) = x * (u * v) := by
    rw [show -(1 + z₁ + z₂) = -(1 : ℂ) + (-z₁ + -z₂) by ring, Complex.cpow_add _ _ hp_ne,
      Complex.cpow_add _ _ hp_ne, Complex.cpow_neg_one]
  have hd1 : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - x * u‖ := ha_eq ▸ norm_one_sub_natCast_cpow_ge_half' hp h1
  have hd2 : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - x * v‖ := hb_eq ▸ norm_one_sub_natCast_cpow_ge_half' hp h2
  have hd3 : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - x * (u * v)‖ := by
    rw [← hc_eq]; simpa [add_assoc] using norm_one_sub_natCast_cpow_ge_half' hp h12
  have hd1_ne : (1 : ℂ) - x * u ≠ 0 := fun h ↦ by rw [h, norm_zero] at hd1; linarith
  have hd2_ne : (1 : ℂ) - x * v ≠ 0 := fun h ↦ by rw [h, norm_zero] at hd2; linarith
  have hd3_ne : (1 : ℂ) - x * (u * v) ≠ 0 := fun h ↦ by rw [h, norm_zero] at hd3; linarith
  have hid : (1 - x) / shiftZetaLocalFactor p z₁ z₂ - 1 =
      -(x * (1 - u) * (1 - v)) / ((1 - x * u) * (1 - x * v)) := by
    unfold shiftZetaLocalFactor; rw [ha_eq, hb_eq, hc_eq]; field_simp [hd1_ne, hd2_ne, hd3_ne]; ring
  rw [hid, norm_div, norm_neg, norm_mul, norm_mul, norm_mul]
  have hx : ‖x‖ = (p : ℝ)⁻¹ := by simp [x]
  have hu := norm_one_sub_natCast_cpow_neg_le' (p := p) (by omega) h1.le
  have hv := norm_one_sub_natCast_cpow_neg_le' (p := p) (by omega) h2.le
  have hlog4 : (Real.log (p : ℝ)) ^ 2 / (p : ℝ) ≤ 4 := by
    have hsq_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
    have hlog : Real.log (p : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos hsq_pos
      rw [Real.log_sqrt hp_pos.le] at h1; linarith
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    have hsq : (Real.log (p : ℝ)) ^ 2 ≤ 4 * (p : ℝ) := by
      calc (Real.log (p : ℝ)) ^ 2 ≤ (2 * Real.sqrt (p : ℝ)) ^ 2 := by nlinarith
        _ = 4 * (p : ℝ) := by rw [mul_pow, Real.sq_sqrt hp_pos.le]; ring
    exact (div_le_iff₀ hp_pos).mpr hsq
  have hnum : ‖x‖ * ‖(1 : ℂ) - u‖ * ‖(1 : ℂ) - v‖ ≤ 16 * ‖z₁‖ * ‖z₂‖ := by
    rw [hx]
    have hprod := mul_le_mul hu hv (norm_nonneg _) (by positivity)
    calc (p : ℝ)⁻¹ * ‖(1 : ℂ) - u‖ * ‖(1 : ℂ) - v‖
        = (p : ℝ)⁻¹ * (‖(1 : ℂ) - u‖ * ‖(1 : ℂ) - v‖) := by ring
      _ ≤ (p : ℝ)⁻¹ * ((2 * ‖z₁‖ * Real.log (p : ℝ)) * (2 * ‖z₂‖ * Real.log (p : ℝ))) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = 4 * ((Real.log (p : ℝ)) ^ 2 / (p : ℝ)) * (‖z₁‖ * ‖z₂‖) := by ring
      _ ≤ 4 * 4 * (‖z₁‖ * ‖z₂‖) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog4 (by norm_num)) (by positivity)
      _ = 16 * ‖z₁‖ * ‖z₂‖ := by ring
  calc ‖x‖ * ‖(1 : ℂ) - u‖ * ‖(1 : ℂ) - v‖ / (‖(1 : ℂ) - x * u‖ * ‖(1 : ℂ) - x * v‖)
      ≤ (16 * ‖z₁‖ * ‖z₂‖) / (1 / 4) :=
        div_le_div₀ (by positivity) hnum (by norm_num) (by nlinarith)
    _ = 64 * ‖z₁‖ * ‖z₂‖ := by ring

private lemma shiftZeta_sub_one_add_alpha_le {p : ℕ} (hp : 2 ≤ p)
    {z₁ z₂ : ℂ} (h1 : 0 < z₁.re) (h2 : 0 < z₂.re) :
    ‖shiftZetaLocalFactor p z₁ z₂ -
        (1 - (p : ℂ) ^ (-(1 + z₁)) - (p : ℂ) ^ (-(1 + z₂)) +
          (p : ℂ) ^ (-(1 + z₁ + z₂)))‖ ≤ 8 * ((p : ℝ) ^ 2)⁻¹ := by
  set a : ℂ := (p : ℂ) ^ (-(1 + z₁))
  set b : ℂ := (p : ℂ) ^ (-(1 + z₂))
  set c : ℂ := (p : ℂ) ^ (-(1 + z₁ + z₂))
  have h12 : 0 < (z₁ + z₂).re := by simp; linarith
  have ha := norm_natCast_cpow_neg_one_add_le' hp h1
  have hb := norm_natCast_cpow_neg_one_add_le' hp h2
  have hc : ‖c‖ ≤ (p : ℝ)⁻¹ := by
    simpa [c, add_assoc] using norm_natCast_cpow_neg_one_add_le' hp h12
  have hden : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - c‖ := by
    simpa [c, add_assoc] using norm_one_sub_natCast_cpow_ge_half' hp h12
  have hden_ne : (1 : ℂ) - c ≠ 0 := fun h ↦ by rw [h, norm_zero] at hden; linarith
  have hid : shiftZetaLocalFactor p z₁ z₂ - (1 - a - b + c) =
      (a * b - a * c - b * c + c * c) / (1 - c) := by
    change ((1 - a) * (1 - b)) / (1 - c) - (1 - a - b + c) = _
    field_simp [hden_ne]; ring
  rw [hid, norm_div]
  have hp2 : (p : ℝ)⁻¹ * (p : ℝ)⁻¹ = ((p : ℝ) ^ 2)⁻¹ := by rw [sq, mul_inv]
  have hnum : ‖a * b - a * c - b * c + c * c‖ ≤ 4 * ((p : ℝ) ^ 2)⁻¹ := by
    have hab : ‖a * b‖ ≤ ((p : ℝ) ^ 2)⁻¹ := by
      rw [norm_mul, ← hp2]; exact mul_le_mul ha hb (norm_nonneg _) (by positivity)
    have hac : ‖a * c‖ ≤ ((p : ℝ) ^ 2)⁻¹ := by
      rw [norm_mul, ← hp2]; exact mul_le_mul ha hc (norm_nonneg _) (by positivity)
    have hbc : ‖b * c‖ ≤ ((p : ℝ) ^ 2)⁻¹ := by
      rw [norm_mul, ← hp2]; exact mul_le_mul hb hc (norm_nonneg _) (by positivity)
    have hcc : ‖c * c‖ ≤ ((p : ℝ) ^ 2)⁻¹ := by
      rw [norm_mul, ← hp2]; exact mul_le_mul hc hc (norm_nonneg _) (by positivity)
    calc ‖a * b - a * c - b * c + c * c‖
        ≤ ‖a * b - a * c - b * c‖ + ‖c * c‖ := norm_add_le _ _
      _ ≤ ‖a * b - a * c‖ + ‖b * c‖ + ‖c * c‖ := by linarith [norm_sub_le (a * b - a * c) (b * c)]
      _ ≤ ‖a * b‖ + ‖a * c‖ + ‖b * c‖ + ‖c * c‖ := by linarith [norm_sub_le (a * b) (a * c)]
      _ ≤ 4 * ((p : ℝ) ^ 2)⁻¹ := by linarith
  calc ‖a * b - a * c - b * c + c * c‖ / ‖1 - c‖
      ≤ (4 * ((p : ℝ) ^ 2)⁻¹) / (1 / 2) := div_le_div₀ (by positivity) hnum (by norm_num) hden
    _ = 8 * ((p : ℝ) ^ 2)⁻¹ := by ring

private def shiftPairSupport {t : ℕ} (ee : (Fin t → Fin 2) × (Fin t → Fin 2)) : Finset (Fin t) :=
  Finset.univ.filter fun i : Fin t ↦ ee.1 i = 1 ∨ ee.2 i = 1

private lemma fin2_eq_zero_of_ne_one' {x : Fin 2} (hx : x ≠ 1) : x = 0 :=
  Fin.ext (by have := x.isLt; have : x.val ≠ 1 := fun h ↦ hx (Fin.ext h); omega)

private lemma fin2_eq_one_of_ne_zero' {x : Fin 2} (hx : x ≠ 0) : x = 1 :=
  Fin.ext (by have := x.isLt; have : x.val ≠ 0 := fun h ↦ hx (Fin.ext h); omega)

private lemma card_fin2_pairs' (t : ℕ) :
    (Finset.univ : Finset ((Fin t → Fin 2) × (Fin t → Fin 2))).card = 4 ^ t := by
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    ← mul_pow]
  norm_num

private lemma sum_fin2_pairs_split' {t : ℕ} {α : Type*} [AddCommMonoid α]
    (term : (Fin t → Fin 2) × (Fin t → Fin 2) → α) :
    (∑ e : Fin t → Fin 2, ∑ e' : Fin t → Fin 2, term (e, e')) =
      (∑ ee ∈ Finset.univ.filter (fun ee ↦ (shiftPairSupport ee).card = 0), term ee) +
      (∑ ee ∈ Finset.univ.filter (fun ee ↦ (shiftPairSupport ee).card = 1), term ee) +
      (∑ ee ∈ Finset.univ.filter (fun ee ↦ 2 ≤ (shiftPairSupport ee).card), term ee) := by
  rw [← Fintype.sum_prod_type]
  have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun ee ↦ (shiftPairSupport ee).card = 0) term).symm
  have h2 := (Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun ee ↦ ¬ (shiftPairSupport ee).card = 0))
    (fun ee ↦ (shiftPairSupport ee).card = 1) term).symm
  rw [h1, h2, ← add_assoc]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr ?_ fun _ _ ↦ rfl)
  · refine congrArg₂ (· + ·) rfl (Finset.sum_congr ?_ fun _ _ ↦ rfl)
    ext ee; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · ext ee; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega

private lemma filter_shiftPairSupport_card_zero (t : ℕ) :
    Finset.univ.filter
      (fun ee : (Fin t → Fin 2) × (Fin t → Fin 2) ↦ (shiftPairSupport ee).card = 0) =
      {(fun _ : Fin t ↦ (0 : Fin 2), fun _ : Fin t ↦ (0 : Fin 2))} := by
  ext ⟨e, e'⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff, shiftPairSupport, Prod.mk.injEq, funext_iff]
  constructor
  · intro h
    exact ⟨fun i ↦ fin2_eq_zero_of_ne_one' fun hi ↦ (@h i trivial) (Or.inl hi),
      fun i ↦ fin2_eq_zero_of_ne_one' fun hi ↦ (@h i trivial) (Or.inr hi)⟩
  · rintro ⟨h1, h2⟩ i _; simp [h1 i, h2 i]

private lemma filter_shiftPairSupport_eq_singleton {t : ℕ} (i : Fin t) :
    Finset.univ.filter (fun ee : (Fin t → Fin 2) × (Fin t → Fin 2) ↦ shiftPairSupport ee = {i}) =
      {(fun j ↦ if j = i then (1 : Fin 2) else 0, fun _ ↦ (0 : Fin 2)),
       (fun _ ↦ (0 : Fin 2), fun j ↦ if j = i then (1 : Fin 2) else 0),
       (fun j ↦ if j = i then (1 : Fin 2) else 0,
        fun j ↦ if j = i then (1 : Fin 2) else 0)} := by
  ext ⟨e, e'⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq, funext_iff]
  constructor
  · intro hSe
    have hzero : ∀ j, j ≠ i → e j = 0 ∧ e' j = 0 := by
      intro j hji
      have hj : j ∉ shiftPairSupport (e, e') := by rw [hSe]; simp [hji]
      simp only [shiftPairSupport, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hj
      exact ⟨fin2_eq_zero_of_ne_one' hj.1, fin2_eq_zero_of_ne_one' hj.2⟩
    have hi : e i = 1 ∨ e' i = 1 := by
      have : i ∈ shiftPairSupport (e, e') := by rw [hSe]; exact Finset.mem_singleton_self i
      exact (Finset.mem_filter.mp this).2
    have h2c : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
    rcases h2c (e i) with h1 | h1 <;> rcases h2c (e' i) with h2 | h2
    · simp_all
    · right; left; constructor <;> intro j <;> by_cases hj : j = i
      · subst hj; simp [h1]
      · simp [(hzero j hj).1]
      · subst hj; simp [h2]
      · simp [hj, (hzero j hj).2]
    · left; constructor <;> intro j <;> by_cases hj : j = i
      · subst hj; simp [h1]
      · simp [hj, (hzero j hj).1]
      · subst hj; simp [h2]
      · simp [(hzero j hj).2]
    · right; right; constructor <;> intro j <;> by_cases hj : j = i
      · subst hj; simp [h1]
      · simp [hj, (hzero j hj).1]
      · subst hj; simp [h2]
      · simp [hj, (hzero j hj).2]
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
    · ext j; simp only [shiftPairSupport, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      rw [h1 j, h2 j]; by_cases hj : j = i <;> simp [hj]

private lemma sum_filter_shiftPairSupport_card_one {t : ℕ} {α : Type*} [AddCommMonoid α]
    (term : (Fin t → Fin 2) × (Fin t → Fin 2) → α) :
    (∑ ee ∈ Finset.univ.filter (fun ee ↦ (shiftPairSupport ee).card = 1), term ee) =
      ∑ i : Fin t, ∑ ee ∈ Finset.univ.filter (fun ee ↦ shiftPairSupport ee = {i}), term ee := by
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext ee
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.card_eq_one]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ee hi hj
    exact hij (Finset.singleton_injective
      ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2))

private lemma localEulerFactor_shift_sub_linear_eq_zero {t w W b₀ : ℕ} {h : Fin t → ℤ}
    (hh : Function.Injective h) (hW_dvd : ∀ r, r.Prime → r ≤ w → r ∣ W)
    {p : ℕ} (hp : p.Prime) (hpW : ¬ p ∣ W) (hp_not : p ∉ shiftDiffPrimeSet w h)
    (z z' : Fin t → ℂ) :
    localEulerFactor (oneCoordForm t) W b₀ 1 (-h) p z z' =
      1 + ∑ i : Fin t, (-(p : ℂ) ^ (-(1 + z i)) - (p : ℂ) ^ (-(1 + z' i)) +
        (p : ℂ) ^ (-(1 + z i + z' i))) := by
  have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  let term : (Fin t → Fin 2) × (Fin t → Fin 2) → ℂ := fun ee ↦
    (localBetaPrime (oneCoordForm t) W b₀ 1 (-h) p (shiftPairSupport ee) : ℂ) *
      ∏ i : Fin t, (if ee.1 i = 1 then -((p : ℂ) ^ (-z i)) else 1) *
        (if ee.2 i = 1 then -((p : ℂ) ^ (-z' i)) else 1)
  have hsplit : localEulerFactor (oneCoordForm t) W b₀ 1 (-h) p z z' =
      (∑ ee ∈ Finset.univ.filter (fun ee ↦ (shiftPairSupport ee).card = 0), term ee) +
      (∑ ee ∈ Finset.univ.filter (fun ee ↦ (shiftPairSupport ee).card = 1), term ee) +
      (∑ ee ∈ Finset.univ.filter (fun ee ↦ 2 ≤ (shiftPairSupport ee).card), term ee) := by
    rw [localEulerFactor_def]; exact sum_fin2_pairs_split' term
  have h0 : ∑ ee ∈ Finset.univ.filter (fun ee ↦ (shiftPairSupport ee).card = 0), term ee = 1 := by
    rw [filter_shiftPairSupport_card_zero, Finset.sum_singleton]
    have hS0 : shiftPairSupport (fun _ : Fin t ↦ (0 : Fin 2), fun _ : Fin t ↦ (0 : Fin 2)) = ∅ := by
      simp [shiftPairSupport]
    simp [term, hS0, localBetaPrime_empty (oneCoordForm t) W b₀ 1 (-h) hp.ne_zero]
  have h1 : ∑ ee ∈ Finset.univ.filter (fun ee ↦ (shiftPairSupport ee).card = 1), term ee =
      ∑ i : Fin t, (-(p : ℂ) ^ (-(1 + z i)) - (p : ℂ) ^ (-(1 + z' i)) +
        (p : ℂ) ^ (-(1 + z i + z' i))) := by
    rw [sum_filter_shiftPairSupport_card_one]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hbeta : localBetaPrime (oneCoordForm t) W b₀ 1 (-h) p {i} = (p : ℝ)⁻¹ :=
      localBetaPrime_singleton (L := 1) (oneCoordForm t) b₀ 1 (-h) hp hpW i
        (oneCoordForm_nz i) (oneCoordForm_le i) hp.one_lt
    let ind : Fin 2 → Fin t → Fin 2 := fun v j ↦ if j = i then v else 0
    have hfilt_i : Finset.univ.filter (fun ee ↦ shiftPairSupport ee = {i}) =
        {(ind 1, ind 0), (ind 0, ind 1), (ind 1, ind 1)} := by
      simpa [ind] using filter_shiftPairSupport_eq_singleton i
    have hne12 : (ind 1, ind 0) ≠ (ind 0, ind 1) := fun heq ↦ by
      have := congrFun (congrArg Prod.fst heq) i; simp [ind] at this
    have hne13 : (ind 1, ind 0) ≠ (ind 1, ind 1) := fun heq ↦ by
      have := congrFun (congrArg Prod.snd heq) i; simp [ind] at this
    have hne23 : (ind 0, ind 1) ≠ (ind 1, ind 1) := fun heq ↦ by
      have := congrFun (congrArg Prod.fst heq) i; simp [ind] at this
    rw [hfilt_i, Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_insert (by simp [hne23]),
      Finset.sum_singleton]
    have heval : ∀ u v : Fin 2, (u = 1 ∨ v = 1) →
        term (ind u, ind v) = ((p : ℂ)⁻¹) *
          ((if u = 1 then -((p : ℂ) ^ (-z i)) else 1) *
            (if v = 1 then -((p : ℂ) ^ (-z' i)) else 1)) := by
      intro u v huv
      have hS : shiftPairSupport (ind u, ind v) = {i} := by
        ext j; simp only [shiftPairSupport, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, ind]
        by_cases hj : j = i <;> simp [hj, huv]
      simp only [term, hS, hbeta, Complex.ofReal_inv, Complex.ofReal_natCast]
      congr 1
      rw [Finset.prod_eq_single i]
      · simp [ind]
      · intro j _ hji; simp [ind, hji]
      · intro hm; exact (hm (Finset.mem_univ i)).elim
    rw [heval 1 0 (Or.inl rfl), heval 0 1 (Or.inr rfl), heval 1 1 (Or.inl rfl)]
    simp only [↓reduceIte, zero_ne_one, mul_one, one_mul, neg_mul_neg]
    have hpa : (p : ℂ)⁻¹ * (p : ℂ) ^ (-z i) = (p : ℂ) ^ (-(1 + z i)) := by
      rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hp_ne]; congr 1; ring
    have hpb : (p : ℂ)⁻¹ * (p : ℂ) ^ (-z' i) = (p : ℂ) ^ (-(1 + z' i)) := by
      rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hp_ne]; congr 1; ring
    have hpc : (p : ℂ)⁻¹ * ((p : ℂ) ^ (-z i) * (p : ℂ) ^ (-z' i)) =
        (p : ℂ) ^ (-(1 + z i + z' i)) := by
      rw [← Complex.cpow_add _ _ hp_ne, ← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hp_ne]
      congr 1; ring
    rw [mul_neg, mul_neg, hpa, hpb, hpc]; ring
  have h2 : ∑ ee ∈ Finset.univ.filter (fun ee ↦ 2 ≤ (shiftPairSupport ee).card), term ee = 0 :=
    Finset.sum_eq_zero fun ee hee ↦ by
      simp [term, localBetaPrime_shift_eq_zero hh hW_dvd hp hpW hp_not (Finset.mem_filter.mp hee).2]
  rw [hsplit, h0, h1, h2, add_zero]

private lemma norm_localEulerFactor_div_zetaProd_shift_le {t w W b₀ : ℕ} {h : Fin t → ℤ}
    (hh : Function.Injective h) (hW_dvd : ∀ r, r.Prime → r ≤ w → r ∣ W)
    {p : ℕ} (hp : p.Prime) (hpW : ¬ p ∣ W)
    {z z' : Fin t → ℂ} (hz : ∀ i, 0 < (z i).re) (hz' : ∀ i, 0 < (z' i).re) :
    ‖localEulerFactor (oneCoordForm t) W b₀ 1 (-h) p z z' /
        (∏ i : Fin t, shiftZetaLocalFactor p (z i) (z' i)) - 1‖ ≤
      10 * ((t : ℝ) + 1) * (30 : ℝ) ^ t *
        (if p ∈ shiftDiffPrimeSet w h then (p : ℝ)⁻¹ else ((p : ℝ) ^ 2)⁻¹) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  let α : Fin t → ℂ := fun i ↦
    -(p : ℂ) ^ (-(1 + z i)) - (p : ℂ) ^ (-(1 + z' i)) + (p : ℂ) ^ (-(1 + z i + z' i))
  have hα_le : ∀ i, ‖α i‖ ≤ 3 * (p : ℝ)⁻¹ := fun i ↦ by
    have h1 := norm_natCast_cpow_neg_one_add_le' hp2 (hz i)
    have h2 := norm_natCast_cpow_neg_one_add_le' hp2 (hz' i)
    have h12 : 0 < (z i + z' i).re := by simp; linarith [hz i, hz' i]
    have h3 : ‖(p : ℂ) ^ (-(1 + z i + z' i))‖ ≤ (p : ℝ)⁻¹ := by
      simpa [add_assoc] using norm_natCast_cpow_neg_one_add_le' hp2 h12
    calc ‖α i‖ ≤ ‖-(p : ℂ) ^ (-(1 + z i)) - (p : ℂ) ^ (-(1 + z' i))‖ +
            ‖(p : ℂ) ^ (-(1 + z i + z' i))‖ := norm_add_le _ _
      _ ≤ ‖-(p : ℂ) ^ (-(1 + z i))‖ + ‖(p : ℂ) ^ (-(1 + z' i))‖ +
            ‖(p : ℂ) ^ (-(1 + z i + z' i))‖ := by
          linarith [norm_sub_le (-(p : ℂ) ^ (-(1 + z i))) ((p : ℂ) ^ (-(1 + z' i)))]
      _ ≤ 3 * (p : ℝ)⁻¹ := by rw [norm_neg]; linarith
  have hzeta_le5 : ∀ i, ‖shiftZetaLocalFactor p (z i) (z' i)‖ ≤ 5 := fun i ↦ by
    have h12 : 0 < (z i + z' i).re := by simp; linarith [hz i, hz' i]
    have hden : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - (p : ℂ) ^ (-(1 + z i + z' i))‖ := by
      simpa [add_assoc] using norm_one_sub_natCast_cpow_ge_half' hp2 h12
    have hinv_p : (p : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hp2)
    have hnum1 : ‖(1 : ℂ) - (p : ℂ) ^ (-(1 + z i))‖ ≤ 3 / 2 := by
      have := norm_sub_le (1 : ℂ) ((p : ℂ) ^ (-(1 + z i)))
      simp only [norm_one] at this; linarith [norm_natCast_cpow_neg_one_add_le' hp2 (hz i)]
    have hnum2 : ‖(1 : ℂ) - (p : ℂ) ^ (-(1 + z' i))‖ ≤ 3 / 2 := by
      have := norm_sub_le (1 : ℂ) ((p : ℂ) ^ (-(1 + z' i)))
      simp only [norm_one] at this; linarith [norm_natCast_cpow_neg_one_add_le' hp2 (hz' i)]
    unfold shiftZetaLocalFactor; rw [norm_div, norm_mul]
    exact (div_le_div₀ (by positivity)
      (mul_le_mul hnum1 hnum2 (norm_nonneg _) (by positivity)) (by norm_num) hden).trans
      (by norm_num)
  have hZ_ge : ((6 : ℝ) ^ t)⁻¹ ≤ ‖∏ i : Fin t, shiftZetaLocalFactor p (z i) (z' i)‖ := by
    rw [norm_prod]
    have h16 : ∀ i : Fin t, (1 / 6 : ℝ) ≤ ‖shiftZetaLocalFactor p (z i) (z' i)‖ := fun i ↦ by
      have hd1 := norm_one_sub_natCast_cpow_ge_half' hp2 (hz i)
      have hd2 := norm_one_sub_natCast_cpow_ge_half' hp2 (hz' i)
      have h12 : 0 < (z i + z' i).re := by simp; linarith [hz i, hz' i]
      have hinv_p : (p : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hp2)
      have hden_le : ‖(1 : ℂ) - (p : ℂ) ^ (-(1 + z i + z' i))‖ ≤ 3 / 2 := by
        have := norm_sub_le (1 : ℂ) ((p : ℂ) ^ (-(1 + z i + z' i)))
        have hc : ‖(p : ℂ) ^ (-(1 + z i + z' i))‖ ≤ (p : ℝ)⁻¹ := by
          simpa [add_assoc] using norm_natCast_cpow_neg_one_add_le' hp2 h12
        simp only [norm_one] at this; linarith
      have hden_pos : 0 < ‖(1 : ℂ) - (p : ℂ) ^ (-(1 + z i + z' i))‖ := by
        have h := norm_one_sub_natCast_cpow_ge_half' hp2 h12
        simpa [add_assoc] using lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) h
      unfold shiftZetaLocalFactor; rw [norm_div, norm_mul]
      exact (by norm_num : (1 / 6 : ℝ) = ((1 / 2) * (1 / 2)) / (3 / 2)).trans_le
        (div_le_div₀ (by positivity) (mul_le_mul hd1 hd2 (by norm_num) (norm_nonneg _))
          hden_pos hden_le)
    calc ((6 : ℝ) ^ t)⁻¹ = ∏ _i : Fin t, (1 / 6 : ℝ) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div, inv_pow]
      _ ≤ ∏ i : Fin t, ‖shiftZetaLocalFactor p (z i) (z' i)‖ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun i _ ↦ h16 i
  have hZ_ne : (∏ i : Fin t, shiftZetaLocalFactor p (z i) (z' i)) ≠ 0 := fun hz0 ↦ by
    rw [hz0, norm_zero] at hZ_ge; linarith [show (0 : ℝ) < ((6 : ℝ) ^ t)⁻¹ by positivity]
  have hdiv_eq : localEulerFactor (oneCoordForm t) W b₀ 1 (-h) p z z' /
      (∏ i : Fin t, shiftZetaLocalFactor p (z i) (z' i)) - 1 =
      (localEulerFactor (oneCoordForm t) W b₀ 1 (-h) p z z' -
        ∏ i : Fin t, shiftZetaLocalFactor p (z i) (z' i)) /
        (∏ i : Fin t, shiftZetaLocalFactor p (z i) (z' i)) := by field_simp [hZ_ne]
  rw [hdiv_eq, norm_div]
  split_ifs with hp_bad
  · -- Bad prime `p ∈ shiftDiffPrimeSet w h`: bound numerator by `10*(t+1)*5^t * p⁻¹`.
    have hE_sub1 : ‖localEulerFactor (oneCoordForm t) W b₀ 1 (-h) p z z' - 1‖ ≤
        (4 : ℝ) ^ t * (p : ℝ)⁻¹ := by
      let term : (Fin t → Fin 2) × (Fin t → Fin 2) → ℂ := fun ee ↦
        (localBetaPrime (oneCoordForm t) W b₀ 1 (-h) p (shiftPairSupport ee) : ℂ) *
          ∏ i : Fin t, (if ee.1 i = 1 then -((p : ℂ) ^ (-z i)) else 1) *
            (if ee.2 i = 1 then -((p : ℂ) ^ (-z' i)) else 1)
      have hsp : localEulerFactor (oneCoordForm t) W b₀ 1 (-h) p z z' =
          1 + ∑ ee ∈ Finset.univ.filter (fun ee ↦ ¬ (shiftPairSupport ee).card = 0), term ee := by
        rw [localEulerFactor_def]
        change (∑ e : Fin t → Fin 2, ∑ e' : Fin t → Fin 2, term (e, e')) = _
        rw [← Fintype.sum_prod_type,
          ← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun ee ↦ (shiftPairSupport ee).card = 0) term,
          filter_shiftPairSupport_card_zero, Finset.sum_singleton]
        have hS0 :
            shiftPairSupport (fun _ : Fin t ↦ (0 : Fin 2), fun _ : Fin t ↦ (0 : Fin 2)) = ∅ := by
          simp [shiftPairSupport]
        simp [term, hS0, localBetaPrime_empty (oneCoordForm t) W b₀ 1 (-h) hp.ne_zero]
      rw [hsp, add_sub_cancel_left]
      have hterm_le : ∀ ee ∈ Finset.univ.filter (fun ee ↦ ¬ (shiftPairSupport ee).card = 0),
          ‖term ee‖ ≤ (p : ℝ)⁻¹ := by
        intro ee hee
        have hne : (shiftPairSupport ee).Nonempty :=
          Finset.card_pos.mp (Nat.pos_of_ne_zero (Finset.mem_filter.mp hee).2)
        have hbeta := localBetaPrime_shift_le_inv (b₀ := b₀) h hp hpW hne
        simp only [term, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (localBetaPrime_nonneg _ _ _ _ _ _ _), norm_prod]
        have hpr1 : ∏ i : Fin t,
            ‖if ee.1 i = 1 then -((p : ℂ) ^ (-z i)) else 1‖ *
              ‖if ee.2 i = 1 then -((p : ℂ) ^ (-z' i)) else 1‖ ≤ 1 := by
          refine Finset.prod_le_one₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
          have hle1 : ∀ (u : Fin 2) (w : ℂ), 0 < w.re →
              ‖(if u = 1 then -((p : ℂ) ^ (-w)) else 1)‖ ≤ 1 := fun u w hw ↦ by
            split_ifs
            · rw [norm_neg, ← Complex.ofReal_natCast,
                Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, Complex.neg_re]
              exact (Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith)).trans_eq
                (Real.rpow_zero _)
            · simp
          nlinarith [hle1 (ee.1 i) (z i) (hz i), hle1 (ee.2 i) (z' i) (hz' i),
            norm_nonneg (if ee.1 i = 1 then -((p : ℂ) ^ (-z i)) else 1),
            norm_nonneg (if ee.2 i = 1 then -((p : ℂ) ^ (-z' i)) else 1)]
        exact (mul_le_mul_of_nonneg_left hpr1 (localBetaPrime_nonneg _ _ _ _ _ _ _)).trans
          ((mul_one _).trans_le hbeta)
      calc ‖∑ ee ∈ Finset.univ.filter (fun ee ↦ ¬ (shiftPairSupport ee).card = 0), term ee‖
          ≤ ∑ ee ∈ Finset.univ.filter (fun ee ↦ ¬ (shiftPairSupport ee).card = 0), ‖term ee‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _ee ∈ Finset.univ.filter (fun ee ↦ ¬ (shiftPairSupport ee).card = 0), (p : ℝ)⁻¹ :=
            Finset.sum_le_sum hterm_le
        _ ≤ (4 : ℝ) ^ t * (p : ℝ)⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hle : (Finset.univ.filter (fun ee : (Fin t → Fin 2) × (Fin t → Fin 2) ↦
                ¬ (shiftPairSupport ee).card = 0)).card ≤ 4 ^ t := by
              rw [← card_fin2_pairs' t]; exact Finset.card_filter_le _ _
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by positivity)
    have hZ_sub1 : ‖(∏ i : Fin t, shiftZetaLocalFactor p (z i) (z' i)) - 1‖ ≤
        7 * (t : ℝ) * (5 : ℝ) ^ t * (p : ℝ)⁻¹ := by
      have h1 := norm_prod_sub_prod_le_shift Finset.univ
        (fun i ↦ shiftZetaLocalFactor p (z i) (z' i)) (fun _ ↦ 1) 5 (by norm_num)
        (fun i _ ↦ hzeta_le5 i) (fun _ _ ↦ by norm_num)
      simp only [Finset.prod_const_one, Finset.card_univ, Fintype.card_fin] at h1
      have hpt : ∀ i : Fin t, ‖shiftZetaLocalFactor p (z i) (z' i) - 1‖ ≤ 7 * (p : ℝ)⁻¹ := by
        intro i
        have hdiff := shiftZeta_sub_one_add_alpha_le hp2 (hz i) (hz' i)
        have hrew : 1 - (p : ℂ) ^ (-(1 + z i)) - (p : ℂ) ^ (-(1 + z' i)) +
            (p : ℂ) ^ (-(1 + z i + z' i)) = 1 + α i := by simp only [α]; ring
        rw [hrew] at hdiff
        have htri := norm_add_le (shiftZetaLocalFactor p (z i) (z' i) - (1 + α i)) (α i)
        have hadd : shiftZetaLocalFactor p (z i) (z' i) - (1 + α i) + α i =
            shiftZetaLocalFactor p (z i) (z' i) - 1 := by ring
        rw [hadd] at htri
        have hp2_le : ((p : ℝ) ^ 2)⁻¹ ≤ (1 / 2) * (p : ℝ)⁻¹ := by
          have hp_inv : (p : ℝ)⁻¹ ≤ 1 / 2 := by
            rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hp2)
          rw [sq, mul_inv]; exact mul_le_mul_of_nonneg_right hp_inv (by positivity)
        linarith [hα_le i]
      calc ‖(∏ i : Fin t, shiftZetaLocalFactor p (z i) (z' i)) - 1‖
          ≤ (5 : ℝ) ^ t * ∑ i : Fin t, ‖shiftZetaLocalFactor p (z i) (z' i) - 1‖ := h1
        _ ≤ (5 : ℝ) ^ t * ∑ _i : Fin t, (7 * (p : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt i) (by positivity)
        _ = 7 * (t : ℝ) * (5 : ℝ) ^ t * (p : ℝ)⁻¹ := by simp; ring
    have hEZ : ‖localEulerFactor (oneCoordForm t) W b₀ 1 (-h) p z z' -
        ∏ i : Fin t, shiftZetaLocalFactor p (z i) (z' i)‖ ≤
        10 * ((t : ℝ) + 1) * (5 : ℝ) ^ t * (p : ℝ)⁻¹ := by
      have h45 : (4 : ℝ) ^ t ≤ (5 : ℝ) ^ t := pow_le_pow_left₀ (by norm_num) (by norm_num) t
      have htri := norm_sub_le (localEulerFactor (oneCoordForm t) W b₀ 1 (-h) p z z' - 1)
        ((∏ i : Fin t, shiftZetaLocalFactor p (z i) (z' i)) - 1)
      have hsub : (localEulerFactor (oneCoordForm t) W b₀ 1 (-h) p z z' - 1) -
          ((∏ i : Fin t, shiftZetaLocalFactor p (z i) (z' i)) - 1) =
          localEulerFactor (oneCoordForm t) W b₀ 1 (-h) p z z' -
            ∏ i : Fin t, shiftZetaLocalFactor p (z i) (z' i) := by ring
      rw [hsub] at htri
      have hnn : 0 ≤ (5 : ℝ) ^ t * (p : ℝ)⁻¹ := by positivity
      have h45' : (4 : ℝ) ^ t * (p : ℝ)⁻¹ ≤ (5 : ℝ) ^ t * (p : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right h45 (by positivity)
      nlinarith
    calc _ ≤ (10 * ((t : ℝ) + 1) * (5 : ℝ) ^ t * (p : ℝ)⁻¹) / ((6 : ℝ) ^ t)⁻¹ :=
          div_le_div₀ (by positivity) hEZ (by positivity) hZ_ge
      _ = 10 * ((t : ℝ) + 1) * (30 : ℝ) ^ t * (p : ℝ)⁻¹ := by
          rw [div_inv_eq_mul, show (30 : ℝ) ^ t = (6 : ℝ) ^ t * (5 : ℝ) ^ t by
            rw [← mul_pow]; norm_num]; ring
  · -- Good prime `p ∉ shiftDiffPrimeSet w h`: exact `p⁻²` cancellation.
    have hE_eq := localEulerFactor_shift_sub_linear_eq_zero (b₀ := b₀) hh hW_dvd hp hpW hp_bad z z'
    have hprod_lin : ‖(∏ i : Fin t, (1 + α i)) - (1 + ∑ i : Fin t, α i)‖ ≤
        (4 : ℝ) ^ t * ((p : ℝ) ^ 2)⁻¹ := by
      have hexp : ∏ i : Fin t, (1 + α i) =
          ∑ s ∈ (Finset.univ : Finset (Fin t)).powerset, ∏ i ∈ s, α i := by
        simpa [add_comm] using Finset.prod_add α (fun _ : Fin t ↦ (1 : ℂ)) Finset.univ
      have hsplit : (∑ s ∈ (Finset.univ : Finset (Fin t)).powerset, ∏ i ∈ s, α i) =
          1 + (∑ i : Fin t, α i) +
          ∑ s ∈ (Finset.univ : Finset (Fin t)).powerset.filter (fun s ↦ 2 ≤ s.card),
            ∏ i ∈ s, α i := by
        have hA := (Finset.sum_filter_add_sum_filter_not
          (Finset.univ : Finset (Fin t)).powerset (fun s ↦ s.card = 0)
          (fun s ↦ ∏ i ∈ s, α i)).symm
        have hB := (Finset.sum_filter_add_sum_filter_not
          ((Finset.univ : Finset (Fin t)).powerset.filter (fun s ↦ ¬ s.card = 0))
          (fun s ↦ s.card = 1) (fun s ↦ ∏ i ∈ s, α i)).symm
        rw [hA, hB, ← add_assoc]
        have hS0 : ((Finset.univ : Finset (Fin t)).powerset.filter (fun s ↦ s.card = 0)) = {∅} := by
          ext s; simp [Finset.card_eq_zero]
        have hS1 : (((Finset.univ : Finset (Fin t)).powerset.filter (fun s ↦ ¬ s.card = 0)).filter
            (fun s ↦ s.card = 1)) = (Finset.univ : Finset (Fin t)).image (fun i ↦ {i}) := by
          ext s; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
            Finset.mem_image, Finset.card_eq_one]
          exact ⟨fun ⟨_, i, hsi⟩ ↦ ⟨i, Finset.mem_univ i, hsi.symm⟩,
            fun ⟨i, _, his⟩ ↦ ⟨by simp [← his], i, his.symm⟩⟩
        have hS2 : (((Finset.univ : Finset (Fin t)).powerset.filter (fun s ↦ ¬ s.card = 0)).filter
            (fun s ↦ ¬ s.card = 1)) =
            (Finset.univ : Finset (Fin t)).powerset.filter (fun s ↦ 2 ≤ s.card) := by
          ext s; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
          omega
        rw [hS0, Finset.sum_singleton, Finset.prod_empty, hS1,
          Finset.sum_image (fun _ _ _ _ h ↦ Finset.singleton_injective h), hS2]; simp
      rw [hexp, hsplit, add_sub_cancel_left]
      calc ‖∑ s ∈ (Finset.univ : Finset (Fin t)).powerset.filter (fun s ↦ 2 ≤ s.card),
              ∏ i ∈ s, α i‖
          ≤ ∑ s ∈ (Finset.univ : Finset (Fin t)).powerset.filter (fun s ↦ 2 ≤ s.card),
              (3 : ℝ) ^ s.card * ((p : ℝ) ^ 2)⁻¹ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs ↦ ?_)
            rw [norm_prod]
            calc ∏ i ∈ s, ‖α i‖ ≤ ∏ _i ∈ s, (3 * (p : ℝ)⁻¹) :=
                  Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hα_le i
              _ = (3 : ℝ) ^ s.card * ((p : ℝ) ^ s.card)⁻¹ := by
                  rw [Finset.prod_const, mul_pow, inv_pow]
              _ ≤ (3 : ℝ) ^ s.card * ((p : ℝ) ^ 2)⁻¹ :=
                  mul_le_mul_of_nonneg_left
                    (inv_anti₀ (by positivity)
                      (pow_le_pow_right₀ hp_ge1 (Finset.mem_filter.mp hs).2))
                    (by positivity)
        _ ≤ ∑ s ∈ (Finset.univ : Finset (Fin t)).powerset, (3 : ℝ) ^ s.card * ((p : ℝ) ^ 2)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ by positivity
        _ = (4 : ℝ) ^ t * ((p : ℝ) ^ 2)⁻¹ := by
            rw [← Finset.sum_mul]
            congr 1
            simpa [show (3 : ℝ) + 1 = 4 by norm_num] using
              (Finset.prod_add (fun _ : Fin t ↦ (3 : ℝ)) (fun _ : Fin t ↦ (1 : ℝ))
                Finset.univ).symm
    have hone_α_le5 : ∀ i, ‖1 + α i‖ ≤ 5 := fun i ↦ by
      have hinv_p : (p : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hp2)
      have := norm_add_le (1 : ℂ) (α i); simp only [norm_one] at this; linarith [hα_le i]
    have hzeta_prod_diff :
        ‖(∏ i : Fin t, shiftZetaLocalFactor p (z i) (z' i)) - (∏ i : Fin t, (1 + α i))‖ ≤
          8 * (t : ℝ) * (5 : ℝ) ^ t * ((p : ℝ) ^ 2)⁻¹ := by
      have h1 := norm_prod_sub_prod_le_shift Finset.univ
        (fun i ↦ shiftZetaLocalFactor p (z i) (z' i)) (fun i ↦ 1 + α i) 5 (by norm_num)
        (fun i _ ↦ hzeta_le5 i) (fun i _ ↦ hone_α_le5 i)
      rw [Finset.card_univ, Fintype.card_fin] at h1
      have hsum : ∑ i : Fin t, ‖shiftZetaLocalFactor p (z i) (z' i) - (1 + α i)‖ ≤
          (t : ℝ) * (8 * ((p : ℝ) ^ 2)⁻¹) := by
        calc ∑ i : Fin t, ‖shiftZetaLocalFactor p (z i) (z' i) - (1 + α i)‖
            ≤ ∑ _i : Fin t, 8 * ((p : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum fun i _ ↦ by
              convert shiftZeta_sub_one_add_alpha_le hp2 (hz i) (hz' i) using 2
              simp only [α]; ring
          _ = (t : ℝ) * (8 * ((p : ℝ) ^ 2)⁻¹) := by simp
      exact (h1.trans (mul_le_mul_of_nonneg_left hsum (by positivity))).trans_eq (by ring)
    have hEZ : ‖localEulerFactor (oneCoordForm t) W b₀ 1 (-h) p z z' -
        ∏ i : Fin t, shiftZetaLocalFactor p (z i) (z' i)‖ ≤
        10 * ((t : ℝ) + 1) * (5 : ℝ) ^ t * ((p : ℝ) ^ 2)⁻¹ := by
      rw [hE_eq]
      change ‖(1 + ∑ i : Fin t, α i) - ∏ i : Fin t, shiftZetaLocalFactor p (z i) (z' i)‖ ≤ _
      rw [norm_sub_rev]
      have h45 : (4 : ℝ) ^ t ≤ (5 : ℝ) ^ t := pow_le_pow_left₀ (by norm_num) (by norm_num) t
      have htri := norm_sub_le ((∏ i : Fin t, shiftZetaLocalFactor p (z i) (z' i)) -
        (∏ i : Fin t, (1 + α i))) ((1 + ∑ i : Fin t, α i) - (∏ i : Fin t, (1 + α i)))
      have hsub : ((∏ i : Fin t, shiftZetaLocalFactor p (z i) (z' i)) - (∏ i : Fin t, (1 + α i))) -
          ((1 + ∑ i : Fin t, α i) - (∏ i : Fin t, (1 + α i))) =
          (∏ i : Fin t, shiftZetaLocalFactor p (z i) (z' i)) - (1 + ∑ i : Fin t, α i) := by ring
      rw [hsub, norm_sub_rev (1 + ∑ i : Fin t, α i)] at htri
      have hnn : 0 ≤ (5 : ℝ) ^ t * ((p : ℝ) ^ 2)⁻¹ := by positivity
      have h45' : (4 : ℝ) ^ t * ((p : ℝ) ^ 2)⁻¹ ≤ (5 : ℝ) ^ t * ((p : ℝ) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right h45 (by positivity)
      nlinarith
    calc _ ≤ (10 * ((t : ℝ) + 1) * (5 : ℝ) ^ t * ((p : ℝ) ^ 2)⁻¹) / ((6 : ℝ) ^ t)⁻¹ :=
          div_le_div₀ (by positivity) hEZ (by positivity) hZ_ge
      _ = 10 * ((t : ℝ) + 1) * (30 : ℝ) ^ t * ((p : ℝ) ^ 2)⁻¹ := by
          rw [div_inv_eq_mul, show (30 : ℝ) ^ t = (6 : ℝ) ^ t * (5 : ℝ) ^ t by
            rw [← mul_pow]; norm_num]; ring

private lemma totient_div_eq_prod_complex' {W : ℕ} (hW : W ≠ 0) :
    (((W.totient : ℝ) / (W : ℝ) : ℝ) : ℂ) = ∏ p ∈ W.primeFactors, (1 - (p : ℂ)⁻¹) := by
  have hC := congrArg (Rat.castHom ℂ) (Nat.totient_eq_mul_prod_factors W)
  simp only [map_mul, map_natCast, map_prod, map_sub, map_one, map_inv₀] at hC
  have hW_ne : (W : ℂ) ≠ 0 := by exact_mod_cast hW
  push_cast; rw [div_eq_iff hW_ne, mul_comm, hC]

/-- Uniform approximation of $(\varphi(W)/W)^t \, G_h(z, z')$ by the multivariate Riemann
zeta-ratio product for pairwise distinct one-variable shifts $h$. -/
theorem norm_sieveDirichletSum_shift_sub_zetaProd_le {t w W b₀ : ℕ} {h : Fin t → ℤ}
    (hh : Function.Injective h) (hw1 : 1 ≤ w) (hW1 : 1 ≤ W)
    (hW_dvd : ∀ r, r.Prime → r ≤ w → r ∣ W) (hbW : Nat.Coprime b₀ W)
    {z z' : Fin t → ℂ} (hz : ∀ i, 0 < (z i).re) (hz' : ∀ i, 0 < (z' i).re) :
    ‖((((W.totient : ℝ) / (W : ℝ)) ^ t : ℝ) : ℂ) *
        sieveDirichletSum (oneCoordForm t) W b₀ 1 (-h) z z' -
      ∏ i : Fin t, riemannZeta (1 + z i + z' i) /
        (riemannZeta (1 + z i) * riemannZeta (1 + z' i))‖ ≤
      ‖∏ i : Fin t, riemannZeta (1 + z i + z' i) /
          (riemannZeta (1 + z i) * riemannZeta (1 + z' i))‖ *
        (Real.exp (64 * (W : ℝ) * (∑ i : Fin t, ‖z i‖ * ‖z' i‖) +
          10 * ((t : ℝ) + 1) * (30 : ℝ) ^ t / (w : ℝ) +
          10 * ((t : ℝ) + 1) * (30 : ℝ) ^ t * shiftSingularSum w h) - 1) := by
  have hσ_ex : ∃ σ : ℝ, 0 < σ ∧ (∀ i, σ ≤ (z i).re) ∧ (∀ i, σ ≤ (z' i).re) := by
    by_cases ht : t = 0
    · subst ht; exact ⟨1, zero_lt_one, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    · have hne : (Finset.univ : Finset (Fin t)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero ht⟩, Finset.mem_univ _⟩
      refine ⟨Finset.univ.inf' hne (fun i ↦ min (z i).re (z' i).re),
        (Finset.lt_inf'_iff _).mpr fun i _ ↦ lt_min (hz i) (hz' i),
        fun i ↦ (Finset.inf'_le _ (Finset.mem_univ i)).trans (min_le_left _ _),
        fun i ↦ (Finset.inf'_le _ (Finset.mem_univ i)).trans (min_le_right _ _)⟩
  obtain ⟨σ, hσ, hzσ, hz'σ⟩ := hσ_ex
  have htend_E := tendsto_prod_localEulerFactor_shift hh hW_dvd hbW hσ hzσ hz'σ
  have htend_Z : Tendsto (fun K ↦ ∏ p ∈ Nat.primesBelow K,
        ∏ i : Fin t, shiftZetaLocalFactor p (z i) (z' i))
      atTop (𝓝 (∏ i : Fin t, riemannZeta (1 + z i + z' i) /
        (riemannZeta (1 + z i) * riemannZeta (1 + z' i)))) := by
    have hswap : ∀ K, (∏ p ∈ Nat.primesBelow K, ∏ i : Fin t, shiftZetaLocalFactor p (z i) (z' i)) =
        ∏ i : Fin t, (∏ p ∈ Nat.primesBelow K, (1 - (p : ℂ) ^ (-(1 + z i + z' i)))⁻¹) /
          ((∏ p ∈ Nat.primesBelow K, (1 - (p : ℂ) ^ (-(1 + z i)))⁻¹) *
            (∏ p ∈ Nat.primesBelow K, (1 - (p : ℂ) ^ (-(1 + z' i)))⁻¹)) := fun K ↦ by
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [shiftZetaLocalFactor, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
        div_eq_mul_inv, mul_inv, inv_inv]; ring
    simp_rw [hswap]
    have heach : ∀ i : Fin t,
        Tendsto (fun K ↦ (∏ p ∈ Nat.primesBelow K, (1 - (p : ℂ) ^ (-(1 + z i + z' i)))⁻¹) /
          ((∏ p ∈ Nat.primesBelow K, (1 - (p : ℂ) ^ (-(1 + z i)))⁻¹) *
            (∏ p ∈ Nat.primesBelow K, (1 - (p : ℂ) ^ (-(1 + z' i)))⁻¹))) atTop
          (𝓝 (riemannZeta (1 + z i + z' i) /
            (riemannZeta (1 + z i) * riemannZeta (1 + z' i)))) := fun i ↦ by
      have hre1 : 1 < (1 + z i).re := by simp [hz i]
      have hre2 : 1 < (1 + z' i).re := by simp [hz' i]
      have hre12 : 1 < (1 + z i + z' i).re := by simp; linarith [hz i, hz' i]
      exact (riemannZeta_eulerProduct hre12).div
        ((riemannZeta_eulerProduct hre1).mul (riemannZeta_eulerProduct hre2))
        (mul_ne_zero (riemannZeta_ne_zero_of_one_lt_re hre1)
          (riemannZeta_ne_zero_of_one_lt_re hre2))
    suffices hfin : ∀ s : Finset (Fin t),
        Tendsto (fun K ↦ ∏ i ∈ s,
          (∏ p ∈ Nat.primesBelow K, (1 - (p : ℂ) ^ (-(1 + z i + z' i)))⁻¹) /
            ((∏ p ∈ Nat.primesBelow K, (1 - (p : ℂ) ^ (-(1 + z i)))⁻¹) *
              (∏ p ∈ Nat.primesBelow K, (1 - (p : ℂ) ^ (-(1 + z' i)))⁻¹))) atTop
          (𝓝 (∏ i ∈ s, riemannZeta (1 + z i + z' i) /
            (riemannZeta (1 + z i) * riemannZeta (1 + z' i)))) from hfin Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s his ih =>
      simp_rw [Finset.prod_insert his]
      exact (heach i).mul ih
  set C_exp : ℝ := Real.exp (64 * (W : ℝ) * (∑ i : Fin t, ‖z i‖ * ‖z' i‖) +
    10 * ((t : ℝ) + 1) * (30 : ℝ) ^ t / (w : ℝ) +
    10 * ((t : ℝ) + 1) * (30 : ℝ) ^ t * shiftSingularSum w h) - 1
  refine le_of_tendsto_of_tendsto
    (((htend_E.const_mul ((((W.totient : ℝ) / (W : ℝ)) ^ t : ℝ) : ℂ)).sub htend_Z).norm)
    (htend_Z.norm.mul_const C_exp) (eventually_atTop.mpr ⟨W + 1, fun K hK ↦ ?_⟩)
  dsimp only
  have hphi_eq : ((((W.totient : ℝ) / (W : ℝ)) ^ t : ℝ) : ℂ) =
      ∏ p ∈ W.primeFactors, (1 - (p : ℂ)⁻¹) ^ t := by
    rw [Complex.ofReal_pow, totient_div_eq_prod_complex' (by omega), Finset.prod_pow]
  have hZ_ne : ∀ p ∈ Nat.primesBelow K,
      (∏ i : Fin t, shiftZetaLocalFactor p (z i) (z' i)) ≠ 0 := fun p hp ↦ by
    have hp2 := (Nat.prime_of_mem_primesBelow hp).two_le
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    unfold shiftZetaLocalFactor
    have h1 := norm_one_sub_natCast_cpow_ge_half' hp2 (hz i)
    have h2 := norm_one_sub_natCast_cpow_ge_half' hp2 (hz' i)
    have h12 : 0 < (z i + z' i).re := by rw [Complex.add_re]; linarith [hz i, hz' i]
    have h3 : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - (p : ℂ) ^ (-(1 + z i + z' i))‖ := by
      simpa [add_assoc] using norm_one_sub_natCast_cpow_ge_half' hp2 h12
    exact div_ne_zero (mul_ne_zero (fun hm ↦ by rw [hm, norm_zero] at h1; linarith)
      (fun hm ↦ by rw [hm, norm_zero] at h2; linarith))
      (fun hm ↦ by rw [hm, norm_zero] at h3; linarith)
  set P1 := W.primeFactors
  set P2 := (Nat.primesBelow K).filter (fun p ↦ ¬ p ∣ W)
  have hfiltW : (Nat.primesBelow K).filter (fun p ↦ p ∣ W) = P1 := by
    ext p; simp only [P1, Finset.mem_filter, Nat.mem_primesBelow, Nat.mem_primeFactors]
    exact ⟨fun ⟨⟨_, hpr⟩, hdvd⟩ ↦ ⟨hpr, hdvd, by omega⟩,
      fun ⟨hpr, hdvd, _⟩ ↦ ⟨⟨lt_of_le_of_lt (Nat.le_of_dvd (by omega) hdvd) hK, hpr⟩, hdvd⟩⟩
  let Etilde : ℕ → ℂ := fun p ↦
    if p ∣ W then (1 - (p : ℂ)⁻¹) ^ t else localEulerFactor (oneCoordForm t) W b₀ 1 (-h) p z z'
  have hEtilde_prod : ((((W.totient : ℝ) / (W : ℝ)) ^ t : ℝ) : ℂ) *
      (∏ p ∈ Nat.primesBelow K, localEulerFactor (oneCoordForm t) W b₀ 1 (-h) p z z') =
      ∏ p ∈ Nat.primesBelow K, Etilde p := by
    rw [hphi_eq, ← Finset.prod_filter_mul_prod_filter_not (Nat.primesBelow K) (fun p ↦ p ∣ W)
      (fun p ↦ localEulerFactor (oneCoordForm t) W b₀ 1 (-h) p z z'),
      ← Finset.prod_filter_mul_prod_filter_not (Nat.primesBelow K) (fun p ↦ p ∣ W) Etilde, hfiltW]
    have h1 : ∏ p ∈ P1, localEulerFactor (oneCoordForm t) W b₀ 1 (-h) p z z' = 1 :=
      Finset.prod_eq_one fun p hp ↦ localEulerFactor_of_dvd_W (oneCoordForm t) 1 (-h)
        (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp) hbW z z'
    have h2 : ∏ p ∈ P1, Etilde p = ∏ p ∈ P1, (1 - (p : ℂ)⁻¹) ^ t :=
      Finset.prod_congr rfl fun p hp ↦ by simp [Etilde, Nat.dvd_of_mem_primeFactors hp]
    have h3 : ∏ p ∈ P2, Etilde p =
        ∏ p ∈ P2, localEulerFactor (oneCoordForm t) W b₀ 1 (-h) p z z' :=
      Finset.prod_congr rfl fun p hp ↦ by simp [Etilde, (Finset.mem_filter.mp hp).2]
    rw [h1, one_mul, h2, h3]
  rw [hEtilde_prod]
  have hfactor : (∏ p ∈ Nat.primesBelow K, Etilde p) -
      (∏ p ∈ Nat.primesBelow K, ∏ i : Fin t, shiftZetaLocalFactor p (z i) (z' i)) =
      (∏ p ∈ Nat.primesBelow K, ∏ i : Fin t, shiftZetaLocalFactor p (z i) (z' i)) *
        ((∏ p ∈ Nat.primesBelow K,
          Etilde p / (∏ i : Fin t, shiftZetaLocalFactor p (z i) (z' i))) - 1) := by
    rw [mul_sub, mul_one, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun p hp ↦ (mul_div_cancel₀ _ (hZ_ne p hp)).symm
  rw [hfactor, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hprod_split :
      (∏ p ∈ Nat.primesBelow K, Etilde p / (∏ i : Fin t, shiftZetaLocalFactor p (z i) (z' i))) =
      (∏ x ∈ P1 ×ˢ (Finset.univ : Finset (Fin t)),
        (1 - (x.1 : ℂ)⁻¹) / shiftZetaLocalFactor x.1 (z x.2) (z' x.2)) *
      (∏ p ∈ P2, localEulerFactor (oneCoordForm t) W b₀ 1 (-h) p z z' /
        (∏ i : Fin t, shiftZetaLocalFactor p (z i) (z' i))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Nat.primesBelow K) (fun p ↦ p ∣ W), hfiltW]
    congr 1
    · rw [Finset.prod_product]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      simp only [Etilde, Nat.dvd_of_mem_primeFactors hp, ↓reduceIte, Finset.prod_div_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · exact Finset.prod_congr rfl fun p hp ↦ by simp [Etilde, (Finset.mem_filter.mp hp).2]
  rw [hprod_split]
  set A1 : ℂ := ∏ x ∈ P1 ×ˢ (Finset.univ : Finset (Fin t)),
    (1 - (x.1 : ℂ)⁻¹) / shiftZetaLocalFactor x.1 (z x.2) (z' x.2)
  set A2 : ℂ := ∏ p ∈ P2, localEulerFactor (oneCoordForm t) W b₀ 1 (-h) p z z' /
    (∏ i : Fin t, shiftZetaLocalFactor p (z i) (z' i))
  have hA1 : ‖A1 - 1‖ ≤ Real.exp (64 * (W : ℝ) * ∑ i : Fin t, ‖z i‖ * ‖z' i‖) - 1 := by
    have h1 := norm_prod_sub_one_le_exp (P1 ×ˢ (Finset.univ : Finset (Fin t)))
      (fun x ↦ (1 - (x.1 : ℂ)⁻¹) / shiftZetaLocalFactor x.1 (z x.2) (z' x.2))
      (fun x ↦ 64 * ‖z x.2‖ * ‖z' x.2‖) fun x hx ↦
        ⟨by positivity, norm_one_sub_inv_div_shiftZeta_sub_one_le
          (Nat.prime_of_mem_primeFactors (Finset.mem_product.mp hx).1).two_le (hz x.2) (hz' x.2)⟩
    refine h1.trans (sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1)
    rw [Finset.sum_product]
    have hcard : (P1.card : ℝ) ≤ (W : ℝ) := by
      have hle := Finset.card_le_card (s := P1) (t := Finset.Icc 1 W) fun p hp ↦
        Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos, Nat.le_of_mem_primeFactors hp⟩
      rw [Nat.card_Icc] at hle; exact_mod_cast (by omega : P1.card ≤ W)
    have hsum_eq : ∑ _p ∈ P1, ∑ i : Fin t, 64 * ‖z i‖ * ‖z' i‖ =
        (P1.card : ℝ) * (64 * ∑ i : Fin t, ‖z i‖ * ‖z' i‖) := by simp [Finset.mul_sum, mul_assoc]
    rw [hsum_eq]
    exact (mul_le_mul_of_nonneg_right hcard
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ by positivity))).trans_eq (by ring)
  set Kt : ℝ := 10 * ((t : ℝ) + 1) * (30 : ℝ) ^ t
  have hA2 : ‖A2 - 1‖ ≤ Real.exp (Kt / (w : ℝ) + Kt * shiftSingularSum w h) - 1 := by
    let b_fn : ℕ → ℝ := fun p ↦ if p ∈ shiftDiffPrimeSet w h then (p : ℝ)⁻¹ else ((p : ℝ) ^ 2)⁻¹
    have h1 := norm_prod_sub_one_le_exp P2
      (fun p ↦ localEulerFactor (oneCoordForm t) W b₀ 1 (-h) p z z' /
        (∏ i : Fin t, shiftZetaLocalFactor p (z i) (z' i)))
      (fun p ↦ Kt * b_fn p) fun p hp ↦ by
        obtain ⟨hpK, hndvd⟩ := Finset.mem_filter.mp hp
        refine ⟨mul_nonneg (by positivity) (by dsimp [b_fn]; split_ifs <;> positivity),
          norm_localEulerFactor_div_zetaProd_shift_le hh hW_dvd
            (Nat.prime_of_mem_primesBelow hpK) hndvd hz hz'⟩
    refine h1.trans (sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1)
    rw [← Finset.mul_sum]
    have hsum_P2 : ∑ p ∈ P2, b_fn p ≤ (w : ℝ)⁻¹ + shiftSingularSum w h := by
      have hpt : ∀ p ∈ P2, b_fn p ≤ ((p : ℝ) ^ 2)⁻¹ +
          (if p ∈ shiftDiffPrimeSet w h then (p : ℝ)⁻¹ else 0) := by
        intro p _
        dsimp only [b_fn]
        split_ifs
        · linarith [show (0 : ℝ) ≤ ((p : ℝ) ^ 2)⁻¹ by positivity]
        · simp
      have hsub1 : P2 ⊆ (Nat.primesBelow K).filter (w < ·) := fun p hp ↦ by
        obtain ⟨hpK, hndvd⟩ := Finset.mem_filter.mp hp
        refine Finset.mem_filter.mpr ⟨hpK, ?_⟩
        by_contra hle; exact hndvd (hW_dvd p (Nat.prime_of_mem_primesBelow hpK) (not_lt.mp hle))
      have hgood : ∑ p ∈ P2, ((p : ℝ) ^ 2)⁻¹ ≤ (w : ℝ)⁻¹ :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ ↦ by positivity).trans
          (sum_inv_sq_primesBelow_gt_le hw1 K)
      have hbad : ∑ p ∈ P2, (if p ∈ shiftDiffPrimeSet w h then (p : ℝ)⁻¹ else 0) ≤
          shiftSingularSum w h := by
        rw [← Finset.sum_filter, shiftSingularSum_def]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun p hp ↦ (Finset.mem_filter.mp hp).2) fun _ _ _ ↦ by positivity
      exact (Finset.sum_le_sum hpt).trans
        ((Finset.sum_add_distrib).trans_le (add_le_add hgood hbad))
    calc Kt * ∑ p ∈ P2, b_fn p ≤ Kt * ((w : ℝ)⁻¹ + shiftSingularSum w h) :=
          mul_le_mul_of_nonneg_left hsum_P2 (by positivity)
      _ = Kt / (w : ℝ) + Kt * shiftSingularSum w h := by rw [div_eq_mul_inv]; ring
  have hsp : A1 * A2 - 1 = (A1 - 1) * (A2 - 1) + (A1 - 1) + (A2 - 1) := by ring
  have hcomb : ‖A1 * A2 - 1‖ ≤ (1 + ‖A1 - 1‖) * (1 + ‖A2 - 1‖) - 1 := by
    rw [hsp]
    calc ‖(A1 - 1) * (A2 - 1) + (A1 - 1) + (A2 - 1)‖
        ≤ ‖(A1 - 1) * (A2 - 1) + (A1 - 1)‖ + ‖A2 - 1‖ := norm_add_le _ _
      _ ≤ ‖(A1 - 1) * (A2 - 1)‖ + ‖A1 - 1‖ + ‖A2 - 1‖ := by
          linarith [norm_add_le ((A1 - 1) * (A2 - 1)) (A1 - 1)]
      _ = (1 + ‖A1 - 1‖) * (1 + ‖A2 - 1‖) - 1 := by rw [norm_mul]; ring
  have hmul : (1 + ‖A1 - 1‖) * (1 + ‖A2 - 1‖) ≤
      Real.exp (64 * (W : ℝ) * ∑ i : Fin t, ‖z i‖ * ‖z' i‖) *
        Real.exp (Kt / (w : ℝ) + Kt * shiftSingularSum w h) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  rw [← Real.exp_add, ← add_assoc] at hmul
  linarith


end Dynamics

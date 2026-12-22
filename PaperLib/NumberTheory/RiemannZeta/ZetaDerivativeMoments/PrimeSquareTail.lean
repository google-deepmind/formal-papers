/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.Data.Finset.Interval

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import PaperLib.NumberTheory.ZetaDerivativeMoments.KirilaBlocks
import PaperLib.NumberTheory.RiemannZeta.ZetaDerivativeMoments.PerronSquared
import PaperLib.NumberTheory.RiemannZeta.ZetaDerivativeMoments.SelbergContour
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Prime-Square Tail Bound via Three-Exponential Contour Shift

Assuming the Riemann hypothesis, this module proves elementary telescoping bounds for prime powers
and bounds the smoothed prime-square tail sum over `p ∈ (y ^ 2, x₁]` via a three-exponential
rectangle contour shift on `[3 / 4, 3] × [-H, H]`, together with its `O(1)` specialization under
`(log (2 * |γ| + 2)) ^ 4 ≤ y`, under standard Lean axioms.

## Main declarations

* `PaperLib.ZetaDerivativeMoments.sum_Icc_inv_mul_sqrt_le`: telescoping bound
  `∑ m ∈ Icc A B, 1 / (m * √m) ≤ 2 / √A + 1 / (A * √A)` for `1 ≤ A`.
* `PaperLib.ZetaDerivativeMoments.sum_Icc_inv_mul_sqrt_le_two`: specialization at `A = 2` giving
  `∑ m ∈ Icc 2 N, 1 / (m * √m) ≤ 2`.
* `PaperLib.ZetaDerivativeMoments.sum_higher_prime_powers_le`: bound `≤ 4` on the `k ≥ 3` prime
  power sum `∑ Λ n / (√n * log n)`.
* `PaperLib.ZetaDerivativeMoments.prime_sq_tail_bound`: conditional bound
  `C * (1 + y ^ (-(1 / 4)) * log (2 * |γ| + 2))` on the smoothed prime-square tail cosine sum over
  `p ∈ (y ^ 2, x₁]` for `exp 2 ≤ y`, `y ^ 2 ≤ x₁`, `1 / 2 ≤ |γ|`, and `1 < σ`.
* `PaperLib.ZetaDerivativeMoments.prime_sq_tail_bound_of_log_le`: uniform `O(1)` specialization of
  `prime_sq_tail_bound` when `(log (2 * |γ| + 2)) ^ 4 ≤ y`.

## References

* S. Kirila (2020), *An upper bound for discrete moments of the derivative of the Riemann
  zeta-function*, *Mathematika* 66(2), 475–497, DOI: `10.1112/mtk.12008`, Section 4.
* Peng Gao, *Sharp lower bounds for moments of $\zeta'(\rho)$*, arXiv:2106.03057 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Complex Filter Finset MeasureTheory Metric Real
open scoped ArithmeticFunction Interval Topology

namespace PaperLib.ZetaDerivativeMoments

/-! ## Section 1: Elementary Telescoping Bounds for Prime Squares and Higher Prime Powers -/

private lemma sum_Icc_inv_sq_le_two (N : ℕ) :
    ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 := by
  have hterm : ∀ n ∈ Finset.Icc 2 N,
      (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) := fun n hn ↦ by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    rw [show (1 : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / (((n : ℝ) - 1) * (n : ℝ)) by
      field_simp [hn_pos.ne', (by linarith : (n : ℝ) - 1 ≠ 0)]; ring]
    exact one_div_le_one_div_of_le (mul_pos (by linarith) hn_pos) (by nlinarith only [hn_pos])
  refine (Finset.sum_le_sum hterm).trans ?_
  rcases lt_or_ge N 2 with hlt | hge
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
  · set m : ℕ := N - 1
    have hbij : ∑ n ∈ Finset.Icc 2 N, ((1 : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ)) =
        ∑ i ∈ Finset.range m, ((1 : ℝ) / ((i : ℝ) + 1) - 1 / (((i + 1 : ℕ) : ℝ) + 1)) := by
      refine Finset.sum_nbij (fun n ↦ n - 2)
        (fun n hn ↦ Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hn).2; omega))
        (fun a ha b hb hab ↦ by
          simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp at hab; omega)
        (fun i hi ↦ ⟨i + 2, Finset.mem_coe.mpr (Finset.mem_Icc.mpr
          ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩), by dsimp; omega⟩)
        (fun n hn ↦ by
          have hn1 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
          rw [show ((n - 2 : ℕ) : ℝ) + 1 = (n : ℝ) - 1 by rw [Nat.cast_sub hn1]; push_cast; ring,
            show (((n - 2 + 1 : ℕ) : ℝ) + 1) = (n : ℝ) by
              rw [Nat.cast_add, Nat.cast_sub hn1]; push_cast; ring])
    rw [hbij]
    have htel := Finset.sum_range_sub' (fun i : ℕ ↦ (1 : ℝ) / ((i : ℝ) + 1)) m
    simp only [Nat.cast_zero, zero_add, div_one] at htel
    rw [htel]
    linarith [show (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) by positivity]

private lemma inv_mul_sqrt_le_two_mul_sub {m : ℕ} (hm : 2 ≤ m) :
    (1 : ℝ) / ((m : ℝ) * Real.sqrt m) ≤
      2 * (1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt m) := by
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by linarith)
  have hsm1 : 0 < Real.sqrt ((m : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
  have hle : Real.sqrt ((m : ℝ) - 1) ≤ Real.sqrt m := Real.sqrt_le_sqrt (by linarith)
  have hpos : 0 < Real.sqrt m + Real.sqrt ((m : ℝ) - 1) := by linarith
  have hdiff : Real.sqrt m - Real.sqrt ((m : ℝ) - 1) =
      1 / (Real.sqrt m + Real.sqrt ((m : ℝ) - 1)) := by
    rw [eq_div_iff hpos.ne']
    have h1 : Real.sqrt m ^ 2 = (m : ℝ) := Real.sq_sqrt (by linarith)
    have h2 : Real.sqrt ((m : ℝ) - 1) ^ 2 = (m : ℝ) - 1 := Real.sq_sqrt (by linarith)
    nlinarith only [h1, h2]
  have hfrac : 2 * (1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt m) =
      1 / (Real.sqrt ((m : ℝ) - 1) * Real.sqrt m *
        ((Real.sqrt m + Real.sqrt ((m : ℝ) - 1)) / 2)) := by
    rw [div_sub_div _ _ hsm1.ne' hsm.ne', one_mul, mul_one, hdiff]
    field_simp [hsm.ne', hsm1.ne', hpos.ne']
  rw [hfrac]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have h1 : Real.sqrt ((m : ℝ) - 1) * Real.sqrt m ≤ (m : ℝ) := by
    calc Real.sqrt ((m : ℝ) - 1) * Real.sqrt m
        ≤ Real.sqrt m * Real.sqrt m := mul_le_mul_of_nonneg_right hle hsm.le
      _ = (m : ℝ) := Real.mul_self_sqrt (by linarith)
  exact mul_le_mul h1 (by linarith) (by positivity) (by linarith)

/-- Elementary telescoping bound `∑ m ∈ Icc A B, 1 / (m * √m) ≤ 2 / √A + 1 / (A * √A)`
for every `1 ≤ A`. -/
theorem sum_Icc_inv_mul_sqrt_le (A B : ℕ) (hA : 1 ≤ A) :
    ∑ m ∈ Finset.Icc A B, (1 : ℝ) / ((m : ℝ) * Real.sqrt m) ≤
      2 / Real.sqrt A + 1 / ((A : ℝ) * Real.sqrt A) := by
  rcases lt_or_ge B A with hlt | hle
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  · have hsplit : Finset.Icc A B = insert A (Finset.Icc (A + 1) B) := by
      ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have htail : ∑ m ∈ Finset.Icc (A + 1) B, (1 : ℝ) / ((m : ℝ) * Real.sqrt m) ≤
        2 / Real.sqrt A := by
      refine (Finset.sum_le_sum fun m hm ↦
        inv_mul_sqrt_le_two_mul_sub (by have := (Finset.mem_Icc.mp hm).1; omega)).trans ?_
      rw [← Finset.mul_sum]
      set M : ℕ := B - A
      have hbij : ∑ m ∈ Finset.Icc (A + 1) B,
          (1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt m) =
          ∑ i ∈ Finset.range M,
            (1 / Real.sqrt ((i : ℝ) + A) - 1 / Real.sqrt (((i + 1 : ℕ) : ℝ) + A)) := by
        refine Finset.sum_nbij (fun m ↦ m - (A + 1))
          (fun m hm ↦ by have h := Finset.mem_Icc.mp hm; exact Finset.mem_range.mpr (by omega))
          (fun a ha b hb hab ↦ by
            simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp at hab; omega)
          (fun i hi ↦ ⟨i + (A + 1), Finset.mem_coe.mpr (Finset.mem_Icc.mpr
            ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩), by dsimp; omega⟩)
          (fun m hm ↦ by
            have hm1 : A + 1 ≤ m := (Finset.mem_Icc.mp hm).1
            rw [show ((m - (A + 1) : ℕ) : ℝ) + A = (m : ℝ) - 1 by
                rw [Nat.cast_sub hm1]; push_cast; ring,
              show (((m - (A + 1) + 1 : ℕ) : ℝ) + A) = (m : ℝ) by
                rw [Nat.cast_add, Nat.cast_sub hm1]; push_cast; ring])
      rw [hbij]
      have htel := Finset.sum_range_sub' (fun i : ℕ ↦ (1 : ℝ) / Real.sqrt ((i : ℝ) + A)) M
      simp only [Nat.cast_zero, zero_add] at htel
      rw [htel]
      have hnn : (0 : ℝ) ≤ 1 / Real.sqrt ((M : ℝ) + A) := by positivity
      calc 2 * (1 / Real.sqrt A - 1 / Real.sqrt ((M : ℝ) + A))
          ≤ 2 * (1 / Real.sqrt A) := by linarith
        _ = 2 / Real.sqrt A := by ring
    linarith

/-- Elementary telescoping bound `∑ m ∈ Icc 2 N, 1 / (m * √m) ≤ 2`. -/
theorem sum_Icc_inv_mul_sqrt_le_two (N : ℕ) :
    ∑ m ∈ Finset.Icc 2 N, (1 : ℝ) / ((m : ℝ) * Real.sqrt m) ≤ 2 := by
  have hs2_lo : (1.4 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := by positivity
  have hbd : 2 / Real.sqrt 2 + 1 / ((2 : ℝ) * Real.sqrt 2) ≤ 2 := by
    rw [show (2 : ℝ) / Real.sqrt 2 + 1 / ((2 : ℝ) * Real.sqrt 2) = 5 / (2 * Real.sqrt 2) by
      field_simp [hs2_pos.ne']; ring, div_le_iff₀ (by positivity)]
    linarith
  exact (sum_Icc_inv_mul_sqrt_le 2 N (by decide)).trans (by simpa using hbd)

private lemma higher_prime_pow_decomp {n : ℕ} (hΛ : Λ n ≠ 0) (hnp : ¬ n.Prime)
    (hnsq : ¬ ((Nat.sqrt n).Prime ∧ (Nat.sqrt n) ^ 2 = n)) :
    ∃ p k, p.Prime ∧ 3 ≤ k ∧ p ^ k = n ∧ n.minFac = p ∧ n.factorization p = k := by
  obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff _).1
    (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ)
  have hk3 : 3 ≤ k := by
    by_contra hlt
    have h12 : k = 1 ∨ k = 2 := by omega
    rcases h12 with rfl | rfl
    · rw [pow_one] at hpk; exact hnp (hpk ▸ hp)
    · apply hnsq
      have hsqn : Nat.sqrt n = p := by rw [← hpk, pow_two, Nat.sqrt_eq]
      exact ⟨hsqn ▸ hp, by rw [hsqn, hpk]⟩
  exact ⟨p, k, hp, hk3, hpk, by rw [← hpk]; exact hp.pow_minFac hk.ne',
    by rw [← hpk, Nat.Prime.factorization_pow hp, Finsupp.single_eq_same]⟩

/-- Elementary bound `≤ 4` on the `k ≥ 3` prime-power sum `∑ Λ n / (√n * log n)`. -/
theorem sum_higher_prime_powers_le (N : ℕ) :
    ∑ n ∈ (Finset.Icc 2 N).filter
        (fun n ↦ ¬ n.Prime ∧ ¬ ((Nat.sqrt n).Prime ∧ (Nat.sqrt n) ^ 2 = n)),
      Λ n / (Real.sqrt n * Real.log n) ≤ 4 := by
  classical
  set S := (Finset.Icc 2 N).filter
    (fun n ↦ ¬ n.Prime ∧ ¬ ((Nat.sqrt n).Prime ∧ (Nat.sqrt n) ^ 2 = n))
  set K := Nat.log 2 N + 3
  set P := (Finset.Icc 2 N).filter Nat.Prime
  have hS_bd : ∑ n ∈ S, Λ n / (Real.sqrt n * Real.log n) ≤
      (1 / 3 : ℝ) * ∑ pk ∈ P ×ˢ Finset.Icc 3 K, (Real.sqrt (pk.1 : ℝ))⁻¹ ^ pk.2 := by
    have hnz : ∑ n ∈ S, Λ n / (Real.sqrt n * Real.log n) =
        ∑ n ∈ S.filter (fun n ↦ Λ n ≠ 0), Λ n / (Real.sqrt n * Real.log n) := by
      rw [Finset.sum_filter (s := S)]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      split_ifs with h
      · rfl
      · push Not at h; simp [h]
    rw [hnz]
    set S' := S.filter (fun n ↦ Λ n ≠ 0)
    have hterm_le : ∀ n ∈ S', Λ n / (Real.sqrt n * Real.log n) ≤
        (1 / 3 : ℝ) * (Real.sqrt (n.minFac : ℝ))⁻¹ ^ (n.factorization n.minFac) := fun n hn ↦ by
      obtain ⟨hnS, hΛ⟩ := Finset.mem_filter.mp hn
      obtain ⟨_, hnp, hnsq⟩ := Finset.mem_filter.mp hnS
      obtain ⟨p, k, hp, hk3, hpk, hmin, hfac⟩ := higher_prime_pow_decomp hΛ hnp hnsq
      have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
      have hΛ_eq : Λ n = Real.log (p : ℝ) := by
        rw [← hpk, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
          ArithmeticFunction.vonMangoldt_apply_prime hp]
      have hlogn_eq : Real.log (n : ℝ) = (k : ℝ) * Real.log (p : ℝ) := by
        rw [← hpk, Nat.cast_pow, Real.log_pow]
      have hΛ_le : Λ n / Real.log (n : ℝ) ≤ 1 / 3 := by
        have hsimp : Real.log (p : ℝ) / ((k : ℝ) * Real.log p) = 1 / (k : ℝ) := by
          field_simp [hlogp.ne']
        rw [hΛ_eq, hlogn_eq, hsimp]
        exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk3)
      have hsq : Real.sqrt (n : ℝ) = (Real.sqrt (p : ℝ)) ^ k := by
        rw [← hpk, Nat.cast_pow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
          ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul (Nat.cast_nonneg p),
          ← Real.rpow_natCast _ k, ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm]
      rw [hmin, hfac, inv_pow, ← one_div, ← hsq,
        show Λ n / (Real.sqrt n * Real.log n) = (Λ n / Real.log n) * (1 / Real.sqrt n) by ring]
      exact mul_le_mul_of_nonneg_right hΛ_le (by positivity)
    refine (Finset.sum_le_sum hterm_le).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    set f : ℕ → ℕ × ℕ := fun n ↦ (n.minFac, n.factorization n.minFac)
    have hmaps : S'.image f ⊆ P ×ˢ Finset.Icc 3 K := by
      intro pk hpk_img
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hpk_img
      obtain ⟨hnS, hΛ⟩ := Finset.mem_filter.mp hn
      obtain ⟨hnIcc, hnp, hnsq⟩ := Finset.mem_filter.mp hnS
      obtain ⟨p, k, hp, hk3, hpk, hmin, hfac⟩ := higher_prime_pow_decomp hΛ hnp hnsq
      have hp_le : p ≤ N := (Nat.le_self_pow (by omega) p).trans (hpk ▸ (Finset.mem_Icc.mp hnIcc).2)
      have hk_le : k ≤ K := by
        have h2k : 2 ^ k ≤ N :=
          (Nat.pow_le_pow_left hp.two_le k).trans (hpk ▸ (Finset.mem_Icc.mp hnIcc).2)
        have hlog : k ≤ Nat.log 2 N := Nat.le_log_of_pow_le one_lt_two h2k
        omega
      dsimp only [f]; rw [hmin, hfac]
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hp_le⟩, hp⟩,
          Finset.mem_Icc.mpr ⟨hk3, hk_le⟩⟩
    have hinj : Set.InjOn f (S' : Set ℕ) := by
      intro a ha b hb hab
      obtain ⟨haS, hΛa⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
      obtain ⟨hbS, hΛb⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
      obtain ⟨_, hnpa, hnsqa⟩ := Finset.mem_filter.mp haS
      obtain ⟨_, hnpb, hnsqb⟩ := Finset.mem_filter.mp hbS
      obtain ⟨pa, ka, _, _, hpka, hmina, hfaca⟩ := higher_prime_pow_decomp hΛa hnpa hnsqa
      obtain ⟨pb, kb, _, _, hpkb, hminb, hfacb⟩ := higher_prime_pow_decomp hΛb hnpb hnsqb
      dsimp only [f] at hab
      rw [hmina, hminb, hfaca, hfacb, Prod.mk.injEq] at hab
      rw [← hpka, ← hpkb, hab.1, hab.2]
    calc ∑ n ∈ S', (Real.sqrt (n.minFac : ℝ))⁻¹ ^ (n.factorization n.minFac)
        = ∑ pk ∈ S'.image f, (Real.sqrt (pk.1 : ℝ))⁻¹ ^ pk.2 :=
            (Finset.sum_image (f := fun pk : ℕ × ℕ ↦ (Real.sqrt (pk.1 : ℝ))⁻¹ ^ pk.2) hinj).symm
      _ ≤ ∑ pk ∈ P ×ˢ Finset.Icc 3 K, (Real.sqrt (pk.1 : ℝ))⁻¹ ^ pk.2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ ↦ by positivity
  refine hS_bd.trans ?_
  rw [Finset.sum_product]
  have hinner : ∀ p ∈ P,
      ∑ k ∈ Finset.Icc 3 K, (Real.sqrt (p : ℝ))⁻¹ ^ k ≤ 4 * (1 / ((p : ℝ) * Real.sqrt p)) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have hsp : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by linarith)
    set r : ℝ := (Real.sqrt (p : ℝ))⁻¹
    have hr_nn : 0 ≤ r := by positivity
    have hr_le : r ≤ 3 / 4 := by
      have h43 : (4 / 3 : ℝ) ≤ Real.sqrt (p : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3)]
        exact Real.sqrt_le_sqrt (by linarith)
      dsimp only [r]
      rw [inv_le_comm₀ hsp (by norm_num)]
      norm_num at h43 ⊢; linarith
    have hgeom : ∑ k ∈ Finset.Icc 3 K, r ^ k ≤ r ^ 3 * 4 := by
      set M := K - 2
      have hbij : ∑ k ∈ Finset.Icc 3 K, r ^ k = r ^ 3 * ∑ j ∈ Finset.range M, r ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij (fun k ↦ k - 3)
          (fun k hk ↦ Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega))
          (fun a ha b hb hab ↦ by
            simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp at hab; omega)
          (fun j hj ↦ ⟨j + 3, Finset.mem_coe.mpr (Finset.mem_Icc.mpr
            ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩), by dsimp; omega⟩)
          (fun k hk ↦ by
            have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
            rw [← pow_add, show 3 + (k - 3) = k by omega])
      rw [hbij]
      have hgs : ∑ j ∈ Finset.range M, r ^ j ≤ 1 / (1 - r) := by
        rw [geom_sum_eq (by linarith), show (r ^ M - 1) / (r - 1) = (1 - r ^ M) / (1 - r) by
          field_simp [(by linarith : r - 1 ≠ 0), (by linarith : 1 - r ≠ 0)]; ring]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_nn M]) (by linarith)
      have hinv4 : 1 / (1 - r) ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
      exact mul_le_mul_of_nonneg_left (hgs.trans hinv4) (pow_nonneg hr_nn 3)
    refine hgeom.trans_eq ?_
    have hcube : Real.sqrt (p : ℝ) ^ 3 = (p : ℝ) * Real.sqrt (p : ℝ) := by
      rw [pow_succ, Real.sq_sqrt (by linarith)]
    dsimp only [r]; rw [inv_pow, hcube]; ring
  calc (1 / 3 : ℝ) * ∑ p ∈ P, ∑ k ∈ Finset.Icc 3 K, (Real.sqrt (p : ℝ))⁻¹ ^ k
      ≤ (1 / 3 : ℝ) * ∑ p ∈ P, 4 * (1 / ((p : ℝ) * Real.sqrt p)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) (by norm_num)
    _ = (4 / 3 : ℝ) * ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * Real.sqrt p) := by
          rw [← Finset.mul_sum]; ring
    _ ≤ (4 / 3 : ℝ) * ∑ m ∈ Finset.Icc 2 N, (1 : ℝ) / ((m : ℝ) * Real.sqrt m) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ by positivity) (by norm_num)
    _ ≤ (4 / 3 : ℝ) * 2 := by gcongr; exact sum_Icc_inv_mul_sqrt_le_two N
    _ ≤ 4 := by norm_num

private lemma sum_nonprime_vonMangoldt_div_le (N : ℕ) :
    ∑ n ∈ (Finset.Icc 2 N).filter (fun n ↦ ¬ n.Prime),
      Λ n / ((n : ℝ) * Real.log n) ≤ 6 := by
  classical
  set S := (Finset.Icc 2 N).filter (fun n ↦ ¬ n.Prime)
  set Psq := fun n : ℕ ↦ ∃ p : ℕ, p.Prime ∧ n = p ^ 2
  rw [← Finset.sum_filter_add_sum_filter_not S Psq]
  have h1 : ∑ n ∈ S.filter Psq, Λ n / ((n : ℝ) * Real.log n) ≤ 2 := by
    have hle : ∑ n ∈ S.filter Psq, Λ n / ((n : ℝ) * Real.log n) ≤
        ∑ n ∈ S.filter Psq, (1 : ℝ) / (n : ℝ) := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).1
      have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
      rw [show Λ n / ((n : ℝ) * Real.log n) = (Λ n / Real.log n) * (1 / (n : ℝ)) by ring]
      exact mul_le_of_le_one_left (by positivity)
        ((div_le_one hlogn).mpr ArithmeticFunction.vonMangoldt_le_log)
    refine hle.trans ?_
    have hrew : ∑ n ∈ S.filter Psq, (1 : ℝ) / (n : ℝ) =
        ∑ n ∈ S.filter Psq, (1 : ℝ) / (n.minFac : ℝ) ^ 2 := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      obtain ⟨_, p, hp, rfl⟩ := Finset.mem_filter.mp hn
      rw [hp.pow_minFac (by norm_num), Nat.cast_pow]
    have hsub : (S.filter Psq).image Nat.minFac ⊆ Finset.Icc 2 N := by
      intro q hq
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hnS, p, hp, rfl⟩ := Finset.mem_filter.mp hn
      rw [hp.pow_minFac (by norm_num)]
      exact Finset.mem_Icc.mpr ⟨hp.two_le,
        (Nat.le_self_pow (by norm_num) p).trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hnS).1).2⟩
    have hinj : Set.InjOn Nat.minFac ((S.filter Psq) : Set ℕ) := by
      intro a ha b hb hab
      obtain ⟨_, pa, hpa, rfl⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
      obtain ⟨_, pb, hpb, rfl⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
      rw [hpa.pow_minFac (by norm_num), hpb.pow_minFac (by norm_num)] at hab
      rw [hab]
    rw [hrew, ← Finset.sum_image (f := fun q : ℕ ↦ (1 : ℝ) / (q : ℝ) ^ 2) hinj]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
      (sum_Icc_inv_sq_le_two N)
  have h2 : ∑ n ∈ S.filter (fun n ↦ ¬ Psq n), Λ n / ((n : ℝ) * Real.log n) ≤ 4 := by
    have hset : S.filter (fun n ↦ ¬ Psq n) =
        (Finset.Icc 2 N).filter
          (fun n ↦ ¬ n.Prime ∧ ¬ ((Nat.sqrt n).Prime ∧ (Nat.sqrt n) ^ 2 = n)) := by
      ext n; simp only [S, Psq, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hIcc, hnp⟩, hnsq⟩
        exact ⟨hIcc, hnp, fun ⟨hp, heq⟩ ↦ hnsq ⟨Nat.sqrt n, hp, heq.symm⟩⟩
      · rintro ⟨hIcc, hnp, hnsq⟩
        refine ⟨⟨hIcc, hnp⟩, ?_⟩
        rintro ⟨p, hp, rfl⟩
        have hsq : Nat.sqrt (p ^ 2) = p := by rw [pow_two, Nat.sqrt_eq]
        exact hnsq ⟨by rwa [hsq], by rw [hsq]⟩
    rw [hset]
    refine (Finset.sum_le_sum fun n hn ↦ ?_).trans (sum_higher_prime_powers_le N)
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      calc Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = (n : ℝ) := Real.sqrt_sq (by linarith)
    exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg
      (mul_pos (Real.sqrt_pos.mpr (by linarith)) hlogn)
      (mul_le_mul_of_nonneg_right hsqrt_le hlogn.le)
  linarith

/-! ## Section 2: Three-Exponential Contour Shift on `[3 / 4, 3] × [-H, H]` -/

private noncomputable def threeExpWeight (x₁ y : ℝ) (n : ℕ) : ℝ :=
  let a : ℝ := 1 / Real.log x₁
  let c : ℝ := 1 / Real.log x₁ - 1 / Real.log y
  let b : ℝ := 1 / Real.log y - 2 / Real.log x₁
  a * (if n ≤ ⌊x₁⌋₊ then Real.log (x₁ / (n : ℝ)) else 0) +
    b * (if n ≤ ⌊y⌋₊ then Real.log (y / (n : ℝ)) else 0) +
    c * (if n ≤ ⌊y ^ 2⌋₊ then Real.log (y ^ 2 / (n : ℝ)) else 0)

private lemma threeExpWeight_eq_zero_of_le {x₁ y : ℝ} (hy : 1 < y) (hyx : y ^ 2 < x₁)
    {n : ℕ} (hn1 : 1 ≤ n) (hny : n ≤ ⌊y⌋₊) :
    threeExpWeight x₁ y n = 0 := by
  have hy_pos : 0 < y := by linarith
  have hy2_pos : 0 < y ^ 2 := by positivity
  have hx₁_pos : 0 < x₁ := lt_trans hy2_pos hyx
  have hlogy : 0 < Real.log y := Real.log_pos hy
  have hlogx₁ : 0 < Real.log x₁ := Real.log_pos (by nlinarith)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hny2 : n ≤ ⌊y ^ 2⌋₊ := hny.trans (Nat.floor_mono (by nlinarith))
  have hnx₁ : n ≤ ⌊x₁⌋₊ := hny2.trans (Nat.floor_mono hyx.le)
  dsimp only [threeExpWeight]; simp only [hnx₁, hny, hny2, ↓reduceIte]
  rw [Real.log_div hx₁_pos.ne' hn_pos.ne', Real.log_div hy_pos.ne' hn_pos.ne',
    Real.log_div hy2_pos.ne' hn_pos.ne', Real.log_pow]
  push_cast; field_simp [hlogy.ne', hlogx₁.ne']; ring

private lemma threeExpWeight_mem_Icc_mid {x₁ y : ℝ} (hy : 1 < y) (hyx : y ^ 2 < x₁)
    {n : ℕ} (hny : ⌊y⌋₊ < n) (hny2 : n ≤ ⌊y ^ 2⌋₊) :
    0 ≤ threeExpWeight x₁ y n ∧ threeExpWeight x₁ y n ≤ 1 := by
  have hy_pos : 0 < y := by linarith
  have hy2_pos : 0 < y ^ 2 := by positivity
  have hx₁_pos : 0 < x₁ := lt_trans hy2_pos hyx
  have hlogy : 0 < Real.log y := Real.log_pos hy
  have hlogx₁ : 0 < Real.log x₁ := Real.log_pos (by nlinarith)
  have h2logy_lt : 2 * Real.log y < Real.log x₁ := by
    calc 2 * Real.log y = Real.log (y ^ 2) := by rw [Real.log_pow]; push_cast; ring
      _ < Real.log x₁ := Real.log_lt_log hy2_pos hyx
  have hnx₁ : n ≤ ⌊x₁⌋₊ := hny2.trans (Nat.floor_mono hyx.le)
  have hnot_y : ¬ n ≤ ⌊y⌋₊ := not_le.mpr hny
  have hy_lt_n : y < (n : ℝ) := (Nat.floor_lt hy_pos.le).mp hny
  have hn_le_y2 : (n : ℝ) ≤ y ^ 2 := (Nat.cast_le.mpr hny2).trans (Nat.floor_le hy2_pos.le)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hval : threeExpWeight x₁ y n =
      (Real.log (n : ℝ) - Real.log y) * (1 / Real.log y - 2 / Real.log x₁) := by
    dsimp only [threeExpWeight]
    simp only [hnx₁, hnot_y, hny2, ↓reduceIte, mul_zero, add_zero]
    rw [Real.log_div hx₁_pos.ne' hn_pos.ne', Real.log_div hy2_pos.ne' hn_pos.ne', Real.log_pow]
    push_cast; field_simp [hlogy.ne', hlogx₁.ne']; ring
  rw [hval]
  have h1 : 0 < Real.log (n : ℝ) - Real.log y := sub_pos.mpr (Real.log_lt_log hy_pos hy_lt_n)
  have h2 : Real.log (n : ℝ) - Real.log y ≤ Real.log y := by
    have : Real.log (n : ℝ) ≤ 2 * Real.log y := by
      calc Real.log (n : ℝ) ≤ Real.log (y ^ 2) := Real.log_le_log hn_pos hn_le_y2
        _ = 2 * Real.log y := by rw [Real.log_pow]; push_cast; ring
    linarith
  have h3 : 0 < 1 / Real.log y - 2 / Real.log x₁ := by
    rw [sub_pos, div_lt_div_iff₀ hlogx₁ hlogy]; linarith
  have h4 : 1 / Real.log y - 2 / Real.log x₁ ≤ 1 / Real.log y := by
    linarith [show (0 : ℝ) < 2 / Real.log x₁ by positivity]
  refine ⟨by positivity, ?_⟩
  calc (Real.log (n : ℝ) - Real.log y) * (1 / Real.log y - 2 / Real.log x₁)
      ≤ Real.log y * (1 / Real.log y) := mul_le_mul h2 h4 h3.le hlogy.le
    _ = 1 := by field_simp [hlogy.ne']

private lemma threeExpWeight_eq_tail {x₁ y : ℝ}
    {n : ℕ} (hny2 : ⌊y ^ 2⌋₊ < n) (hnx₁ : n ≤ ⌊x₁⌋₊) (hy : 1 < y) :
    threeExpWeight x₁ y n = Real.log (x₁ / (n : ℝ)) / Real.log x₁ := by
  have hnot_y2 : ¬ n ≤ ⌊y ^ 2⌋₊ := not_le.mpr hny2
  have hnot_y : ¬ n ≤ ⌊y⌋₊ := fun h ↦ hnot_y2 (h.trans (Nat.floor_mono (by nlinarith)))
  dsimp only [threeExpWeight]; simp only [hnx₁, hnot_y, hnot_y2, ↓reduceIte]; ring

private noncomputable def threeExpK (x₁ y : ℝ) (w : ℂ) : ℂ :=
  (((1 / Real.log x₁ : ℝ) : ℂ) * (x₁ : ℂ) ^ w +
    ((1 / Real.log y - 2 / Real.log x₁ : ℝ) : ℂ) * (y : ℂ) ^ w +
    ((1 / Real.log x₁ - 1 / Real.log y : ℝ) : ℂ) * ((y ^ 2 : ℝ) : ℂ) ^ w) / w ^ 2

private lemma three_exp_contour_identity (hRH : RiemannHypothesis)
    {x₁ y γ H σ : ℝ} (hy_gt1 : 1 < y) (hyx : y ^ 2 < x₁)
    (hγ_pos : 0 < γ) (hσ_gt1 : 1 < σ) (hσ_hi : σ ≤ 2) (hH_gt : 2 * γ < H) :
    let s : ℂ := (σ : ℂ) + ((2 * γ : ℝ) : ℂ) * I
    let F : ℂ → ℂ := fun z ↦ -logDeriv riemannZeta z * threeExpK x₁ y (z - s)
    ((2 * π : ℝ) : ℂ)⁻¹ * (∫ y' in (-H)..H, F ((3 : ℂ) + (y' : ℂ) * I)) =
      threeExpK x₁ y (1 - s) - (2 * (π : ℂ) * I)⁻¹ *
        ((∫ u in (3 / 4 : ℝ)..(3 : ℝ), F ((u : ℂ) + ((-H : ℝ) : ℂ) * I)) -
          (∫ u in (3 / 4 : ℝ)..(3 : ℝ), F ((u : ℂ) + (H : ℂ) * I)) -
          I * (∫ y' in (-H)..H, F (((3 / 4 : ℝ) : ℂ) + (y' : ℂ) * I))) := by
  intro s F
  have hy_pos : 0 < y := by linarith
  have hy2_pos : 0 < y ^ 2 := by positivity
  have hx₁_pos : 0 < x₁ := lt_trans hy2_pos hyx
  have hlogy_pos : 0 < Real.log y := Real.log_pos hy_gt1
  have hlogx₁_pos : 0 < Real.log x₁ := Real.log_pos (by nlinarith)
  set a : ℝ := 1 / Real.log x₁
  set b : ℝ := 1 / Real.log y - 2 / Real.log x₁
  set c : ℝ := 1 / Real.log x₁ - 1 / Real.log y
  have habc_sum : a + b + c = 0 := by dsimp only [a, b, c]; ring
  have habc_log : a * Real.log x₁ + b * Real.log y + c * Real.log (y ^ 2) = 0 := by
    dsimp only [a, b, c]; rw [Real.log_pow y 2]; push_cast
    field_simp [hlogy_pos.ne', hlogx₁_pos.ne']; ring
  have hs_re : s.re = σ := by simp [s]
  have hs_im : s.im = 2 * γ := by simp [s]
  set g : ℂ → ℂ := fun w ↦ (a : ℂ) * (x₁ : ℂ) ^ w + (b : ℂ) * (y : ℂ) ^ w +
    (c : ℂ) * ((y ^ 2 : ℝ) : ℂ) ^ w
  have hK_eq : ∀ w : ℂ, threeExpK x₁ y w = g w / w ^ 2 := fun _ ↦ rfl
  set z_bl : ℂ := (3 / 4 : ℂ) - (H : ℂ) * I
  set w_tr : ℂ := (3 : ℂ) + (H : ℂ) * I
  have hz_re : z_bl.re = 3 / 4 := by simp [z_bl]
  have hz_im : z_bl.im = -H := by simp [z_bl]
  have hw_re : w_tr.re = 3 := by simp [w_tr]
  have hw_im : w_tr.im = H := by simp [w_tr]
  set U : Set ℂ := Set.Ioo (5 / 8 : ℝ) 4 ×ℂ Set.Ioo (-(H + 1)) (H + 1)
  have hU_open : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have hRect_sub : Complex.Rectangle z_bl w_tr ⊆ U := by
    intro z hz
    rw [Complex.Rectangle, Complex.mem_reProdIm,
      Set.uIcc_of_le (by rw [hz_re, hw_re]; norm_num),
      Set.uIcc_of_le (by rw [hz_im, hw_im]; linarith)] at hz
    rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo]
    exact ⟨⟨by linarith [hz.1.1, hz_re], by linarith [hz.1.2, hw_re]⟩,
      ⟨by linarith [hz.2.1, hz_im], by linarith [hz.2.2, hw_im]⟩⟩
  set S_all : Finset ℂ := {s, 1}
  have hg_diff : Differentiable ℂ (fun w : ℂ ↦ g (w - s)) := by
    refine ((Differentiable.const_mul (Differentiable.const_cpow (differentiable_id.sub_const s)
        (Or.inl (ofReal_ne_zero.mpr hx₁_pos.ne'))) _).add
      (Differentiable.const_mul (Differentiable.const_cpow (differentiable_id.sub_const s)
        (Or.inl (ofReal_ne_zero.mpr hy_pos.ne'))) _)).add
      (Differentiable.const_mul (Differentiable.const_cpow (differentiable_id.sub_const s)
        (Or.inl (ofReal_ne_zero.mpr hy2_pos.ne'))) _)
  have hK_mero : ∀ z : ℂ, MeromorphicAt (fun w : ℂ ↦ threeExpK x₁ y (w - s)) z := fun z ↦
    (hg_diff.analyticAt z).meromorphicAt.div
      ((analyticAt_id.sub analyticAt_const).pow 2).meromorphicAt
  have hF_mero : ∀ z : ℂ, MeromorphicAt F z := fun z ↦
    (meromorphicAt_logDeriv_riemannZeta z).neg.mul (hK_mero z)
  have hF_diff : DifferentiableOn ℂ F (U \ (S_all : Set ℂ)) := by
    intro z hz
    obtain ⟨hzU, hzS⟩ := hz
    rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo] at hzU
    have hzs : z ≠ s := fun h ↦ hzS (by simp [S_all, h])
    have hz1 : z ≠ 1 := fun h ↦ hzS (by simp [S_all, h])
    have hζz : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_half_lt_re hRH (by linarith [hzU.1.1])
    have hlog_an : AnalyticAt ℂ (logDeriv riemannZeta) z :=
      AnalyticAt.logDeriv (analyticOn_riemannZeta z hz1) hζz
    have hK_diff : DifferentiableAt ℂ (fun w : ℂ ↦ threeExpK x₁ y (w - s)) z :=
      (hg_diff z).div ((differentiableAt_id.sub_const s).pow 2)
        (pow_ne_zero 2 (sub_ne_zero.mpr hzs))
    exact (hlog_an.differentiableAt.neg.mul hK_diff).differentiableWithinAt
  have hfront_off : ∀ z ∈ frontier (Complex.Rectangle z_bl w_tr), z ∉ (S_all : Set ℂ) := by
    intro z hz hmem
    rw [Complex.frontier_rectangle z_bl w_tr, hz_re, hw_re, hz_im, hw_im,
      Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by linarith)] at hz
    simp only [S_all, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl
    · simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_Icc, hs_re, hs_im] at hz
      rcases hz with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> linarith
    · simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_Icc, one_re, one_im] at hz
      rcases hz with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> linarith
  have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous hU_open hF_diff
    (Complex.isPiecewiseC1On_rectBoundary z_bl w_tr).absolutelyContinuousOnInterval
    (fun t _ ↦ hRect_sub (Complex.rectBoundary_mem_rectangle t)) (by simp)
    (fun t _ ↦ hfront_off _ (Complex.rectBoundary_mem_frontier t))
    (TauCeti.Contour.isNullHomologous_rectBoundary hRect_sub)
  have hs_ne1 : s ≠ 1 := fun h ↦ by
    have := congrArg Complex.im h; rw [hs_im, one_im] at this; linarith
  have hζs_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_half_lt_re hRH (by rw [hs_re]; linarith)
  have hres_s : TauCeti.Contour.residue F s = 0 := by
    refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (hF_mero s) ?_
    have hlog_cont : ContinuousAt (fun z : ℂ ↦ -logDeriv riemannZeta z) s :=
      (AnalyticAt.logDeriv (analyticOn_riemannZeta s hs_ne1) hζs_ne).neg.continuousAt
    have hg0 : g 0 = 0 := by
      dsimp only [g]; rw [Complex.cpow_zero, Complex.cpow_zero, Complex.cpow_zero]
      norm_cast; linarith [habc_sum]
    have hterm_der : ∀ (r v : ℝ), 0 < v →
        HasDerivAt (fun z : ℂ ↦ (r : ℂ) * (v : ℂ) ^ (z - s)) ((r * Real.log v : ℝ) : ℂ) s :=
      fun r v hv ↦ by
        have h := (((hasDerivAt_id s).sub_const s).const_cpow
          (Or.inl (ofReal_ne_zero.mpr hv.ne'))).const_mul (r : ℂ)
        simpa only [id_eq, sub_self, Complex.cpow_zero, one_mul, mul_one,
          Complex.ofReal_log hv.le, Complex.ofReal_mul] using h
    have hg_der : HasDerivAt (fun z : ℂ ↦ g (z - s)) 0 s := by
      convert ((hterm_der a x₁ hx₁_pos).add (hterm_der b y hy_pos)).add
        (hterm_der c (y ^ 2) hy2_pos) using 1
      norm_cast; exact habc_log.symm
    have hslope : Tendsto (fun z : ℂ ↦ g (z - s) / (z - s)) (𝓝[≠] s) (𝓝 0) :=
      (hasDerivAt_iff_tendsto_slope.mp hg_der).congr' (Filter.Eventually.of_forall fun z ↦ by
        rw [slope_def_field, sub_self, hg0, sub_zero])
    have hprod : Tendsto (fun z : ℂ ↦ -logDeriv riemannZeta z * (g (z - s) / (z - s)))
        (𝓝[≠] s) (𝓝 0) := by
      simpa only [mul_zero] using (hlog_cont.tendsto.mono_left nhdsWithin_le_nhds).mul hslope
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (hzs : z ≠ s)
    dsimp only [F]; rw [hK_eq]; field_simp [sub_ne_zero.mpr hzs]
  have hres_1 : TauCeti.Contour.residue F 1 = threeExpK x₁ y (1 - s) := by
    have hK_cont : ContinuousAt (fun w : ℂ ↦ threeExpK x₁ y (w - s)) 1 :=
      ((hg_diff 1).div ((differentiableAt_id.sub_const s).pow 2)
        (pow_ne_zero 2 (sub_ne_zero.mpr hs_ne1.symm))).continuousAt
    exact residue_neg_logDeriv_mul_one (hK_mero 1) hK_cont
  have hsum_res : ∑ z ∈ S_all,
      TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 z •
        TauCeti.Contour.residue F z = threeExpK x₁ y (1 - s) := by
    rw [Finset.sum_pair hs_ne1, hres_s, smul_zero, zero_add, hres_1]
    have hw1 : TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 1 = 1 :=
      TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
        rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im]
        simp only [one_re, one_im, Set.mem_Ioo]
        exact ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith, by linarith⟩⟩)
    rw [hw1, one_smul]
  have hF_cont_front : ContinuousOn F (frontier (Complex.Rectangle z_bl w_tr)) :=
    hF_diff.continuousOn.mono fun z hz ↦
      ⟨hRect_sub ((Complex.isClosed_rectangle z_bl w_tr).frontier_subset hz), hfront_off z hz⟩
  have hrect_int := Complex.integral_rectBoundary hF_cont_front
  rw [hz_re, hw_re, hz_im, hw_im] at hrect_int
  rw [hrect_int, hsum_res] at hres
  have h2piI_ne : (2 : ℂ) * (π : ℂ) * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero
  have hmul := congrArg (fun w : ℂ ↦ (2 * (π : ℂ) * I)⁻¹ * w) hres
  simp only [inv_mul_cancel_left₀ h2piI_ne, smul_eq_mul, Complex.ofReal_ofNat] at hmul
  have hI : (2 * (π : ℂ) * I)⁻¹ * I = ((2 * π : ℝ) : ℂ)⁻¹ := by
    push_cast; field_simp [ofReal_ne_zero.mpr Real.pi_pos.ne', I_ne_zero]
  set I_bot := ∫ u in (3 / 4 : ℝ)..(3 : ℝ), F ((u : ℂ) + ((-H : ℝ) : ℂ) * I)
  set I_top := ∫ u in (3 / 4 : ℝ)..(3 : ℝ), F ((u : ℂ) + (H : ℂ) * I)
  set I_right := ∫ y' in (-H)..H, F ((3 : ℂ) + (y' : ℂ) * I)
  set I_left := ∫ y' in (-H)..H, F (((3 / 4 : ℝ) : ℂ) + (y' : ℂ) * I)
  have hsplit : (2 * (π : ℂ) * I)⁻¹ * (I_bot - I_top + I * I_right - I * I_left) =
      ((2 * π : ℝ) : ℂ)⁻¹ * I_right +
        (2 * (π : ℂ) * I)⁻¹ * (I_bot - I_top - I * I_left) := by
    linear_combination I_right * hI
  rw [hsplit] at hmul; linear_combination hmul

private lemma three_exp_right_edge_bound
    {x₁ y γ H σ : ℝ} (hy_ge2 : 2 ≤ y) (hyx : y ^ 2 < x₁)
    (hγ_pos : 0 < γ) (hσ_gt1 : 1 < σ) (hσ_hi : σ ≤ 2)
    (hH_gt : 4 * γ + 2 ≤ H) (hH_ge_x4 : x₁ ^ 4 + 10 ≤ H)
    (habc_abs : |1 / Real.log x₁| + |1 / Real.log y - 2 / Real.log x₁| +
      |1 / Real.log x₁ - 1 / Real.log y| ≤ 1) :
    let s : ℂ := (σ : ℂ) + ((2 * γ : ℝ) : ℂ) * I
    let F : ℂ → ℂ := fun z ↦ -logDeriv riemannZeta z * threeExpK x₁ y (z - s)
    let Main_C : ℂ := ∑ n ∈ Finset.Icc 1 ⌊x₁⌋₊,
      (Λ n : ℂ) * (n : ℂ) ^ (-s) * (threeExpWeight x₁ y n : ℂ)
    ‖((2 * π : ℝ) : ℂ)⁻¹ * (∫ y' in (-H)..H, F ((3 : ℂ) + (y' : ℂ) * I)) - Main_C‖ ≤ 8 := by
  intro s F Main_C
  set a : ℝ := 1 / Real.log x₁
  set b : ℝ := 1 / Real.log y - 2 / Real.log x₁
  set c : ℝ := 1 / Real.log x₁ - 1 / Real.log y
  have hy_pos : 0 < y := by linarith
  have hy2_pos : 0 < y ^ 2 := by positivity
  have hx₁_pos : 0 < x₁ := lt_trans hy2_pos hyx
  have hx₁_ge2 : 2 ≤ x₁ := by nlinarith only [hy_ge2, hyx]
  have hH_pos : 0 < H := by linarith
  have hH_sub_2γ : H / 2 ≤ H - 2 * γ := by linarith
  have hMain_split : Main_C =
      (a : ℂ) * (∑ n ∈ Finset.Icc 1 ⌊x₁⌋₊,
          (Λ n : ℂ) * (n : ℂ) ^ (-s) * (Real.log (x₁ / (n : ℝ)) : ℂ)) +
      (b : ℂ) * (∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
          (Λ n : ℂ) * (n : ℂ) ^ (-s) * (Real.log (y / (n : ℝ)) : ℂ)) +
      (c : ℂ) * (∑ n ∈ Finset.Icc 1 ⌊y ^ 2⌋₊,
          (Λ n : ℂ) * (n : ℂ) ^ (-s) * (Real.log (y ^ 2 / (n : ℝ)) : ℂ)) := by
    have hrewrite : ∀ (v : ℝ), Finset.Icc 1 ⌊v⌋₊ ⊆ Finset.Icc 1 ⌊x₁⌋₊ →
        ∑ n ∈ Finset.Icc 1 ⌊v⌋₊, (Λ n : ℂ) * (n : ℂ) ^ (-s) * (Real.log (v / (n : ℝ)) : ℂ) =
        ∑ n ∈ Finset.Icc 1 ⌊x₁⌋₊, (Λ n : ℂ) * (n : ℂ) ^ (-s) *
          ((if n ≤ ⌊v⌋₊ then Real.log (v / (n : ℝ)) else 0 : ℝ) : ℂ) := fun v hsub ↦ by
      rw [← Finset.sum_subset hsub]
      · exact Finset.sum_congr rfl fun n hn ↦ by simp only [(Finset.mem_Icc.mp hn).2, ↓reduceIte]
      · intro n hn hnot
        have h1 : ¬ n ≤ ⌊v⌋₊ := fun h ↦ hnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, h⟩)
        simp only [h1, ↓reduceIte, Complex.ofReal_zero, mul_zero]
    rw [hrewrite y (Finset.Icc_subset_Icc le_rfl (Nat.floor_mono (by nlinarith only [hy_ge2,
      hyx]))),
      hrewrite (y ^ 2) (Finset.Icc_subset_Icc le_rfl (Nat.floor_mono hyx.le)),
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    dsimp only [threeExpWeight, a, b, c]
    simp only [(Finset.mem_Icc.mp hn).2, ↓reduceIte]; push_cast; ring
  have hcont_term : ∀ (v : ℝ), 0 < v →
      Continuous fun y' : ℝ ↦ (-logDeriv riemannZeta ((3 : ℂ) + (y' : ℂ) * I)) *
        ((v : ℂ) ^ (((3 - σ : ℝ) : ℂ) + ((y' - 2 * γ : ℝ) : ℂ) * I) /
          (((3 - σ : ℝ) : ℂ) + ((y' - 2 * γ : ℝ) : ℂ) * I) ^ 2) := fun v hv ↦ by
    have hcont_ld : Continuous fun y' : ℝ ↦ -logDeriv riemannZeta ((3 : ℂ) + (y' : ℂ) * I) := by
      refine continuous_iff_continuousAt.mpr fun y' ↦ ?_
      have hne1' : (3 : ℂ) + (y' : ℂ) * I ≠ 1 := fun h ↦ by
        have := congrArg Complex.re h; simp at this
      have hζ3 : riemannZeta ((3 : ℂ) + (y' : ℂ) * I) ≠ 0 :=
        riemannZeta_ne_zero_of_one_le_re (by simp)
      exact ((AnalyticAt.logDeriv (analyticOn_riemannZeta _ hne1') hζ3).neg.continuousAt).comp_of_eq
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt rfl
    have hcont_w : Continuous fun y' : ℝ ↦ ((3 - σ : ℝ) : ℂ) + ((y' - 2 * γ : ℝ) : ℂ) * I :=
      continuous_const.add
        ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).mul continuous_const)
    have hw_ne : ∀ y' : ℝ, (((3 - σ : ℝ) : ℂ) + ((y' - 2 * γ : ℝ) : ℂ) * I) ^ 2 ≠ 0 :=
      fun y' h ↦ by
        have := congrArg Complex.re (sq_eq_zero_iff.mp h)
        simp at this; linarith only [this, hσ_hi]
    exact hcont_ld.mul ((hcont_w.const_cpow (Or.inl (ofReal_ne_zero.mpr hv.ne'))).div
      (hcont_w.pow 2) hw_ne)
  set J : ℝ → ℂ := fun v ↦ ∫ y' in (-H)..H, (-logDeriv riemannZeta ((3 : ℂ) + (y' : ℂ) * I)) *
    ((v : ℂ) ^ (((3 - σ : ℝ) : ℂ) + ((y' - 2 * γ : ℝ) : ℂ) * I) /
      (((3 - σ : ℝ) : ℂ) + ((y' - 2 * γ : ℝ) : ℂ) * I) ^ 2)
  have hI_split : (∫ y' in (-H)..H, F ((3 : ℂ) + (y' : ℂ) * I)) =
      (a : ℂ) * J x₁ + (b : ℂ) * J y + (c : ℂ) * J (y ^ 2) := by
    have hpt : ∀ y' : ℝ, F ((3 : ℂ) + (y' : ℂ) * I) =
        (a : ℂ) * ((-logDeriv riemannZeta ((3 : ℂ) + (y' : ℂ) * I)) *
          ((x₁ : ℂ) ^ (((3 - σ : ℝ) : ℂ) + ((y' - 2 * γ : ℝ) : ℂ) * I) /
            (((3 - σ : ℝ) : ℂ) + ((y' - 2 * γ : ℝ) : ℂ) * I) ^ 2)) +
        (b : ℂ) * ((-logDeriv riemannZeta ((3 : ℂ) + (y' : ℂ) * I)) *
          ((y : ℂ) ^ (((3 - σ : ℝ) : ℂ) + ((y' - 2 * γ : ℝ) : ℂ) * I) /
            (((3 - σ : ℝ) : ℂ) + ((y' - 2 * γ : ℝ) : ℂ) * I) ^ 2)) +
        (c : ℂ) * ((-logDeriv riemannZeta ((3 : ℂ) + (y' : ℂ) * I)) *
          (((y ^ 2 : ℝ) : ℂ) ^ (((3 - σ : ℝ) : ℂ) + ((y' - 2 * γ : ℝ) : ℂ) * I) /
            (((3 - σ : ℝ) : ℂ) + ((y' - 2 * γ : ℝ) : ℂ) * I) ^ 2)) := fun y' ↦ by
      have hsub : (3 : ℂ) + (y' : ℂ) * I - s =
          ((3 - σ : ℝ) : ℂ) + ((y' - 2 * γ : ℝ) : ℂ) * I := by
        dsimp only [s]; push_cast; ring
      dsimp only [F, threeExpK, a, b, c]; rw [hsub]; ring
    dsimp only [J]; simp_rw [hpt]
    have h1 := ((hcont_term x₁ hx₁_pos).const_mul (a : ℂ)).intervalIntegrable
      (μ := MeasureTheory.volume) (-H) H
    have h2 := ((hcont_term y hy_pos).const_mul (b : ℂ)).intervalIntegrable
      (μ := MeasureTheory.volume) (-H) H
    have h3 := ((hcont_term (y ^ 2) hy2_pos).const_mul (c : ℂ)).intervalIntegrable
      (μ := MeasureTheory.volume) (-H) H
    rw [intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hper_sub : ∀ {v : ℝ}, 1 ≤ v → v ≤ x₁ →
      ‖((2 * π : ℝ) : ℂ)⁻¹ * J v - ∑ n ∈ Finset.Icc 1 ⌊v⌋₊,
        (Λ n : ℂ) * (n : ℂ) ^ (-s) * (Real.log (v / (n : ℝ)) : ℂ)‖ ≤ 8 := fun {v} hv hvx ↦ by
    have hper := norm_right_edge_perron_sq_sub_le (v := v) (σ := σ) (t := 2 * γ) (H := H)
      hv (by linarith only [hσ_gt1]) hσ_hi (by positivity) (by linarith only [hH_gt])
    have hv3 : v ^ (3 - σ) ≤ x₁ ^ (3 : ℕ) := by
      calc v ^ (3 - σ) ≤ x₁ ^ (3 - σ) :=
            Real.rpow_le_rpow (by linarith only [hv]) hvx (by linarith only [hσ_hi])
        _ ≤ x₁ ^ (3 : ℕ) := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hx₁_ge2])
              (by norm_num; linarith only [hσ_gt1])
    have hx3_le : x₁ ^ (3 : ℕ) ≤ x₁ ^ 4 / 2 := by
      calc x₁ ^ (3 : ℕ) = x₁ ^ 3 * 1 := by ring
        _ ≤ x₁ ^ 3 * (x₁ / 2) :=
            mul_le_mul_of_nonneg_left (by linarith only [hx₁_ge2]) (by positivity)
        _ = x₁ ^ 4 / 2 := by ring
    have hx4_nn : (0 : ℝ) ≤ x₁ ^ 4 := by positivity
    refine hper.trans ?_
    rw [div_le_iff₀ (by linarith only [hH_sub_2γ, hH_pos])]
    linarith only [hv3, hx3_le, hH_ge_x4, hH_sub_2γ, hx4_nn]
  rw [hI_split, hMain_split]
  have hrearr : ((2 * π : ℝ) : ℂ)⁻¹ * ((a : ℂ) * J x₁ + (b : ℂ) * J y + (c : ℂ) * J (y ^ 2)) -
      ((a : ℂ) * (∑ n ∈ Finset.Icc 1 ⌊x₁⌋₊,
          (Λ n : ℂ) * (n : ℂ) ^ (-s) * (Real.log (x₁ / (n : ℝ)) : ℂ)) +
        (b : ℂ) * (∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
          (Λ n : ℂ) * (n : ℂ) ^ (-s) * (Real.log (y / (n : ℝ)) : ℂ)) +
        (c : ℂ) * (∑ n ∈ Finset.Icc 1 ⌊y ^ 2⌋₊,
          (Λ n : ℂ) * (n : ℂ) ^ (-s) * (Real.log (y ^ 2 / (n : ℝ)) : ℂ))) =
      (a : ℂ) * (((2 * π : ℝ) : ℂ)⁻¹ * J x₁ - ∑ n ∈ Finset.Icc 1 ⌊x₁⌋₊,
          (Λ n : ℂ) * (n : ℂ) ^ (-s) * (Real.log (x₁ / (n : ℝ)) : ℂ)) +
      (b : ℂ) * (((2 * π : ℝ) : ℂ)⁻¹ * J y - ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
          (Λ n : ℂ) * (n : ℂ) ^ (-s) * (Real.log (y / (n : ℝ)) : ℂ)) +
      (c : ℂ) * (((2 * π : ℝ) : ℂ)⁻¹ * J (y ^ 2) - ∑ n ∈ Finset.Icc 1 ⌊y ^ 2⌋₊,
          (Λ n : ℂ) * (n : ℂ) ^ (-s) * (Real.log (y ^ 2 / (n : ℝ)) : ℂ)) := by ring
  rw [hrearr]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  have hbd1 : |a| * ‖((2 * π : ℝ) : ℂ)⁻¹ * J x₁ - _‖ ≤ |a| * 8 :=
    mul_le_mul_of_nonneg_left (hper_sub (by linarith only [hx₁_ge2]) le_rfl) (abs_nonneg a)
  have hbd2 : |b| * ‖((2 * π : ℝ) : ℂ)⁻¹ * J y - _‖ ≤ |b| * 8 :=
    mul_le_mul_of_nonneg_left
      (hper_sub (by linarith only [hy_ge2]) (by nlinarith only [hy_ge2, hyx])) (abs_nonneg b)
  have hbd3 : |c| * ‖((2 * π : ℝ) : ℂ)⁻¹ * J (y ^ 2) - _‖ ≤ |c| * 8 :=
    mul_le_mul_of_nonneg_left
      (hper_sub (by nlinarith only [hy_ge2]) hyx.le) (abs_nonneg c)
  linarith only [hbd1, hbd2, hbd3, habc_abs]

private lemma three_exp_contour_pointwise (hRH : RiemannHypothesis)
    {C_hor C_34 y x₁ γ H₀ H σ : ℝ}
    (hC_hor : 0 < C_hor) (hC_34 : 0 < C_34)
    (h34 : ∀ t : ℝ, ‖logDeriv riemannZeta ((3 / 4 : ℂ) + (t : ℂ) * I)‖ ≤
      C_34 * Real.log (|t| + 2))
    (hy : Real.exp 2 ≤ y) (hyx : y ^ 2 < x₁)
    (hγ : 1 / 2 ≤ γ) (hσ_gt1 : 1 < σ) (hσ_hi : σ ≤ 2)
    (hH_gt : 4 * γ + 10 ≤ H) (hH_ge_x4 : x₁ ^ 4 + 10 ≤ H)
    (hhor_bd : ∀ u : ℝ, -1 / 2 ≤ u → u ≤ 3 →
      ‖logDeriv riemannZeta ((u : ℂ) + (H : ℂ) * I)‖ ≤ C_hor * Real.log H₀ ^ 2 ∧
      ‖logDeriv riemannZeta ((u : ℂ) - (H : ℂ) * I)‖ ≤ C_hor * Real.log H₀ ^ 2)
    (hx3_logH₀_div : x₁ ^ 3 * Real.log H₀ ^ 2 / H ^ 2 ≤ 1) :
    |∑ n ∈ Finset.Icc 1 ⌊x₁⌋₊,
      (Λ n / (n : ℝ) ^ σ) * threeExpWeight x₁ y n *
        Real.cos (2 * γ * Real.log n)| ≤
      (9 + 18 * C_hor + C_34 * (4 * π + 384)) *
        (1 + y ^ (-(1 / 4 : ℝ)) * Real.log (2 * γ + 2)) := by
  have hlogy_ge2 : 2 ≤ Real.log y := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hy
  have hy_ge2 : 2 ≤ y := by
    have hexp2 : (2 : ℝ) ≤ Real.exp 2 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    linarith
  have hy_gt1 : 1 < y := by linarith
  have hy_pos : 0 < y := by linarith
  have hy2_pos : 0 < y ^ 2 := by positivity
  have hx₁_pos : 0 < x₁ := lt_trans hy2_pos hyx
  have hx₁_ge2 : 2 ≤ x₁ := by nlinarith only [hy_ge2, hyx]
  have hlogy_pos : 0 < Real.log y := by linarith
  have hlogx₁_gt : 2 * Real.log y < Real.log x₁ := by
    calc 2 * Real.log y = Real.log (y ^ 2) := by rw [Real.log_pow y 2]; push_cast; ring
      _ < Real.log x₁ := Real.log_lt_log hy2_pos hyx
  have hlogx₁_pos : 0 < Real.log x₁ := by linarith
  set a : ℝ := 1 / Real.log x₁
  set b : ℝ := 1 / Real.log y - 2 / Real.log x₁
  set c : ℝ := 1 / Real.log x₁ - 1 / Real.log y
  have habc_abs : |a| + |b| + |c| ≤ 1 := by
    have ha_pos : 0 < a := by positivity
    have hb_pos : 0 < b := by
      dsimp only [b]; rw [sub_pos, div_lt_div_iff₀ hlogx₁_pos hlogy_pos]; linarith
    have hc_neg : c < 0 := by
      dsimp only [c]; rw [sub_neg]; exact one_div_lt_one_div_of_lt hlogy_pos (by linarith)
    rw [abs_of_pos ha_pos, abs_of_pos hb_pos, abs_of_neg hc_neg]
    have hsum : a + b + -c = 2 / Real.log y - 2 / Real.log x₁ := by
      dsimp only [a, b, c]; ring
    have h2y : 2 / Real.log y ≤ 1 := (div_le_one hlogy_pos).mpr hlogy_ge2
    have h2x : 0 < 2 / Real.log x₁ := by positivity
    linarith
  have hγ_pos : 0 < γ := by linarith
  have hH_pos : 0 < H := by linarith
  have hH_sub_2γ : H / 2 ≤ H - 2 * γ := by linarith
  set s : ℂ := (σ : ℂ) + ((2 * γ : ℝ) : ℂ) * I
  set F : ℂ → ℂ := fun z ↦ -logDeriv riemannZeta z * threeExpK x₁ y (z - s)
  set I_bot : ℂ := ∫ u in (3 / 4 : ℝ)..(3 : ℝ), F ((u : ℂ) + ((-H : ℝ) : ℂ) * I)
  set I_top : ℂ := ∫ u in (3 / 4 : ℝ)..(3 : ℝ), F ((u : ℂ) + (H : ℂ) * I)
  set I_right : ℂ := ∫ y' in (-H)..H, F ((3 : ℂ) + (y' : ℂ) * I)
  set I_left : ℂ := ∫ y' in (-H)..H, F (((3 / 4 : ℝ) : ℂ) + (y' : ℂ) * I)
  have hdiv_res : ((2 * π : ℝ) : ℂ)⁻¹ * I_right =
      threeExpK x₁ y (1 - s) - (2 * (π : ℂ) * I)⁻¹ * (I_bot - I_top - I * I_left) :=
    three_exp_contour_identity hRH hy_gt1 hyx hγ_pos hσ_gt1 hσ_hi (by linarith)
  set Main_C : ℂ := ∑ n ∈ Finset.Icc 1 ⌊x₁⌋₊,
    (Λ n : ℂ) * (n : ℂ) ^ (-s) * (threeExpWeight x₁ y n : ℂ)
  have hMain_re : Main_C.re = ∑ n ∈ Finset.Icc 1 ⌊x₁⌋₊,
      (Λ n / (n : ℝ) ^ σ) * threeExpWeight x₁ y n * Real.cos (2 * γ * Real.log n) := by
    dsimp only [Main_C]; rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by have := (Finset.mem_Icc.mp hn).1; positivity
    have hcpow : (n : ℂ) ^ (-s) =
        (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * Complex.exp (((-(2 * γ * Real.log n) : ℝ) : ℂ) * I) := by
      rw [← Complex.ofReal_natCast,
        Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hn_pos.ne'),
        ← Complex.ofReal_log hn_pos.le, Real.rpow_def_of_pos hn_pos, Complex.ofReal_exp,
        ← Complex.exp_add]
      congr 1; dsimp only [s]; push_cast; ring
    rw [hcpow, show (Λ n : ℂ) * ((((n : ℝ) ^ (-σ) : ℝ) : ℂ) *
          Complex.exp (((-(2 * γ * Real.log n) : ℝ) : ℂ) * I)) * (threeExpWeight x₁ y n : ℂ) =
        ((Λ n * (n : ℝ) ^ (-σ) * threeExpWeight x₁ y n : ℝ) : ℂ) *
          Complex.exp (((-(2 * γ * Real.log n) : ℝ) : ℂ) * I) by push_cast; ring]
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.rpow_neg hn_pos.le]
    ring
  have hright_bd : ‖((2 * π : ℝ) : ℂ)⁻¹ * I_right - Main_C‖ ≤ 8 :=
    three_exp_right_edge_bound hy_ge2 hyx hγ_pos hσ_gt1 hσ_hi (by linarith) hH_ge_x4 habc_abs
  have hpole1_bd : ‖threeExpK x₁ y (1 - s)‖ ≤ 1 := by
    dsimp only [threeExpK]; rw [norm_div, norm_pow]
    have hnum : ‖(a : ℂ) * (x₁ : ℂ) ^ (1 - s) + (b : ℂ) * (y : ℂ) ^ (1 - s) +
        (c : ℂ) * ((y ^ 2 : ℝ) : ℂ) ^ (1 - s)‖ ≤ 1 := by
      refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos hx₁_pos,
        Complex.norm_cpow_eq_rpow_re_of_pos hy_pos,
        Complex.norm_cpow_eq_rpow_re_of_pos hy2_pos]
      have hre : (1 - s).re = 1 - σ := by simp [s]
      rw [hre]
      have h1 : |a| * x₁ ^ (1 - σ) ≤ |a| := mul_le_of_le_one_right (abs_nonneg a)
        (Real.rpow_le_one_of_one_le_of_nonpos (x := x₁) (by linarith only [hx₁_ge2])
          (by linarith only [hσ_gt1]))
      have h2 : |b| * y ^ (1 - σ) ≤ |b| := mul_le_of_le_one_right (abs_nonneg b)
        (Real.rpow_le_one_of_one_le_of_nonpos (x := y) (by linarith only [hy_ge2])
          (by linarith only [hσ_gt1]))
      have h3 : |c| * (y ^ 2) ^ (1 - σ) ≤ |c| := mul_le_of_le_one_right (abs_nonneg c)
        (Real.rpow_le_one_of_one_le_of_nonpos (x := y ^ 2) (by nlinarith only [hy_ge2])
          (by linarith only [hσ_gt1]))
      linarith only [h1, h2, h3, habc_abs]
    have hden : 1 ≤ ‖1 - s‖ := by
      have him : 2 * γ = |(1 - s).im| := by simp [s, abs_of_pos hγ_pos]
      linarith [Complex.abs_im_le_norm (1 - s)]
    rw [div_le_one (sq_pos_of_pos (by linarith))]
    exact hnum.trans (by nlinarith)
  have hhor_edge : ∀ y' : ℝ, |y'| = H →
      (∀ u : ℝ, -1 / 2 ≤ u → u ≤ 3 →
        ‖logDeriv riemannZeta ((u : ℂ) + (y' : ℂ) * I)‖ ≤ C_hor * Real.log H₀ ^ 2) →
      ‖∫ u in (3 / 4 : ℝ)..(3 : ℝ), F ((u : ℂ) + (y' : ℂ) * I)‖ ≤ 9 * C_hor := by
    intro y' hy' hld
    have hpt_h : ∀ u ∈ Set.uIoc (3 / 4 : ℝ) 3, ‖F ((u : ℂ) + (y' : ℂ) * I)‖ ≤ 4 * C_hor := by
      intro u hu; rw [Set.uIoc_of_le (by norm_num)] at hu
      dsimp only [F, threeExpK]; rw [norm_mul, norm_neg, norm_div, norm_pow]
      have hld_u := hld u (by linarith [hu.1]) hu.2
      have hnum : ‖(a : ℂ) * (x₁ : ℂ) ^ ((u : ℂ) + (y' : ℂ) * I - s) +
          (b : ℂ) * (y : ℂ) ^ ((u : ℂ) + (y' : ℂ) * I - s) +
          (c : ℂ) * ((y ^ 2 : ℝ) : ℂ) ^ ((u : ℂ) + (y' : ℂ) * I - s)‖ ≤ x₁ ^ 3 := by
        refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
          Complex.norm_cpow_eq_rpow_re_of_pos hx₁_pos,
          Complex.norm_cpow_eq_rpow_re_of_pos hy_pos,
          Complex.norm_cpow_eq_rpow_re_of_pos hy2_pos]
        have hre : ((u : ℂ) + (y' : ℂ) * I - s).re = u - σ := by simp [s]
        rw [hre]
        have hv : ∀ v : ℝ, 1 ≤ v → v ≤ x₁ → v ^ (u - σ) ≤ x₁ ^ (3 : ℕ) := fun v hv hvx ↦ by
          calc v ^ (u - σ) ≤ v ^ (3 : ℕ) := by
                rw [← Real.rpow_natCast]
                exact Real.rpow_le_rpow_of_exponent_le hv (by norm_num; linarith only [hu.2,
                  hσ_gt1])
            _ ≤ x₁ ^ (3 : ℕ) := pow_le_pow_left₀ (by linarith only [hv]) hvx 3
        have hm1 := mul_le_mul_of_nonneg_left (hv x₁ (by linarith only [hx₁_ge2]) le_rfl)
          (abs_nonneg a)
        have hm2 := mul_le_mul_of_nonneg_left
          (hv y (by linarith only [hy_ge2]) (by nlinarith only [hy_ge2, hyx])) (abs_nonneg b)
        have hm3 := mul_le_mul_of_nonneg_left
          (hv (y ^ 2) (by nlinarith only [hy_ge2]) hyx.le) (abs_nonneg c)
        have hsum : (|a| + |b| + |c|) * x₁ ^ (3 : ℕ) ≤ x₁ ^ (3 : ℕ) :=
          mul_le_of_le_one_left (by positivity) habc_abs
        linarith only [hm1, hm2, hm3, hsum]
      have hden : H / 2 ≤ ‖(u : ℂ) + (y' : ℂ) * I - s‖ := by
        have him : |((u : ℂ) + (y' : ℂ) * I - s).im| = |y' - 2 * γ| := by simp [s]
        have htri : H - 2 * γ ≤ |y' - 2 * γ| := by
          have := abs_sub_abs_le_abs_sub y' (2 * γ)
          rw [hy', abs_of_pos (by positivity)] at this; exact this
        calc H / 2 ≤ H - 2 * γ := hH_sub_2γ
          _ ≤ |y' - 2 * γ| := htri
          _ = |((u : ℂ) + (y' : ℂ) * I - s).im| := him.symm
          _ ≤ ‖(u : ℂ) + (y' : ℂ) * I - s‖ := Complex.abs_im_le_norm _
      have hden_sq : H ^ 2 / 4 ≤ ‖(u : ℂ) + (y' : ℂ) * I - s‖ ^ 2 := by
        have := sq_le_sq' (by linarith) hden; linarith
      calc ‖logDeriv riemannZeta ((u : ℂ) + (y' : ℂ) * I)‖ *
            (‖(a : ℂ) * (x₁ : ℂ) ^ ((u : ℂ) + (y' : ℂ) * I - s) +
              (b : ℂ) * (y : ℂ) ^ ((u : ℂ) + (y' : ℂ) * I - s) +
              (c : ℂ) * ((y ^ 2 : ℝ) : ℂ) ^ ((u : ℂ) + (y' : ℂ) * I - s)‖ /
              ‖(u : ℂ) + (y' : ℂ) * I - s‖ ^ 2)
          ≤ (C_hor * Real.log H₀ ^ 2) * (x₁ ^ 3 / (H ^ 2 / 4)) :=
            mul_le_mul hld_u (div_le_div₀ (by positivity) hnum (by positivity) hden_sq)
              (by positivity) (by positivity)
        _ = 4 * C_hor * (x₁ ^ 3 * Real.log H₀ ^ 2 / H ^ 2) := by ring
        _ ≤ 4 * C_hor * 1 := by gcongr
        _ = 4 * C_hor := mul_one _
    calc ‖∫ u in (3 / 4 : ℝ)..(3 : ℝ), F ((u : ℂ) + (y' : ℂ) * I)‖
        ≤ 4 * C_hor * |(3 : ℝ) - (3 / 4 : ℝ)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hpt_h
      _ = 9 * C_hor := by rw [show |(3 : ℝ) - (3 / 4 : ℝ)| = 9 / 4 by norm_num]; ring
  have hI_top : ‖I_top‖ ≤ 9 * C_hor :=
    hhor_edge H (abs_of_pos hH_pos) fun u h1 h2 ↦ (hhor_bd u h1 h2).1
  have hI_bot : ‖I_bot‖ ≤ 9 * C_hor :=
    hhor_edge (-H) (by rw [abs_neg, abs_of_pos hH_pos]) fun u h1 h2 ↦ by
      rw [show (u : ℂ) + ((-H : ℝ) : ℂ) * I = (u : ℂ) - (H : ℂ) * I by push_cast; ring]
      exact (hhor_bd u h1 h2).2
  have hu_nn : 0 ≤ y ^ (-(1 / 4 : ℝ)) * Real.log (2 * γ + 2) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by linarith only [hγ]))
  have hI_left : ‖I_left‖ ≤
      C_34 * (4 * π + 384) * (1 + y ^ (-(1 / 4 : ℝ)) * Real.log (2 * γ + 2)) := by
    have hpt_l : ∀ y' : ℝ, y' ∈ Set.Ioc (-H) H →
        ‖F (((3 / 4 : ℝ) : ℂ) + (y' : ℂ) * I)‖ ≤
          (C_34 * y ^ (-(1 / 4 : ℝ))) *
            (Real.log (|y'| + 2) / ((1 / 4 : ℝ) ^ 2 + (y' - 2 * γ) ^ 2)) := by
      intro y' _
      dsimp only [F, threeExpK]; rw [norm_mul, norm_neg, norm_div, norm_pow]
      have hld_l : ‖logDeriv riemannZeta (((3 / 4 : ℝ) : ℂ) + (y' : ℂ) * I)‖ ≤
          C_34 * Real.log (|y'| + 2) := by simpa using h34 y'
      have hnum_l : ‖(a : ℂ) * (x₁ : ℂ) ^ (((3 / 4 : ℝ) : ℂ) + (y' : ℂ) * I - s) +
          (b : ℂ) * (y : ℂ) ^ (((3 / 4 : ℝ) : ℂ) + (y' : ℂ) * I - s) +
          (c : ℂ) * ((y ^ 2 : ℝ) : ℂ) ^ (((3 / 4 : ℝ) : ℂ) + (y' : ℂ) * I - s)‖ ≤
          y ^ (-(1 / 4 : ℝ)) := by
        refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
          Complex.norm_cpow_eq_rpow_re_of_pos hx₁_pos,
          Complex.norm_cpow_eq_rpow_re_of_pos hy_pos,
          Complex.norm_cpow_eq_rpow_re_of_pos hy2_pos]
        have hre : (((3 / 4 : ℝ) : ℂ) + (y' : ℂ) * I - s).re = 3 / 4 - σ := by simp [s]
        rw [hre]
        have hv : ∀ v : ℝ, y ≤ v → v ^ (3 / 4 - σ) ≤ y ^ (-(1 / 4 : ℝ)) := fun v hvy ↦ by
          calc v ^ (3 / 4 - σ) ≤ v ^ (-(1 / 4 : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith only [hy_ge2, hvy])
                  (by linarith only [hσ_gt1])
            _ ≤ y ^ (-(1 / 4 : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos hy_pos hvy (by norm_num)
        have hm1 := mul_le_mul_of_nonneg_left (hv x₁ (by nlinarith only [hy_ge2, hyx]))
          (abs_nonneg a)
        have hm2 := mul_le_mul_of_nonneg_left (hv y le_rfl) (abs_nonneg b)
        have hm3 := mul_le_mul_of_nonneg_left (hv (y ^ 2) (by nlinarith only [hy_ge2]))
          (abs_nonneg c)
        have hsum : (|a| + |b| + |c|) * y ^ (-(1 / 4 : ℝ)) ≤ y ^ (-(1 / 4 : ℝ)) :=
          mul_le_of_le_one_left (by positivity) habc_abs
        linarith only [hm1, hm2, hm3, hsum]
      have hden_l : (1 / 4 : ℝ) ^ 2 + (y' - 2 * γ) ^ 2 ≤
          ‖((3 / 4 : ℝ) : ℂ) + (y' : ℂ) * I - s‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hre : (((3 / 4 : ℝ) : ℂ) + (y' : ℂ) * I - s).re = 3 / 4 - σ := by simp [s]
        have him : (((3 / 4 : ℝ) : ℂ) + (y' : ℂ) * I - s).im = y' - 2 * γ := by simp [s]
        rw [hre, him]; nlinarith only [hσ_gt1]
      calc ‖logDeriv riemannZeta (((3 / 4 : ℝ) : ℂ) + (y' : ℂ) * I)‖ *
            (‖(a : ℂ) * (x₁ : ℂ) ^ (((3 / 4 : ℝ) : ℂ) + (y' : ℂ) * I - s) +
              (b : ℂ) * (y : ℂ) ^ (((3 / 4 : ℝ) : ℂ) + (y' : ℂ) * I - s) +
              (c : ℂ) * ((y ^ 2 : ℝ) : ℂ) ^ (((3 / 4 : ℝ) : ℂ) + (y' : ℂ) * I - s)‖ /
              ‖((3 / 4 : ℝ) : ℂ) + (y' : ℂ) * I - s‖ ^ 2)
          ≤ (C_34 * Real.log (|y'| + 2)) *
              (y ^ (-(1 / 4 : ℝ)) / ((1 / 4 : ℝ) ^ 2 + (y' - 2 * γ) ^ 2)) :=
            mul_le_mul hld_l (div_le_div₀ (by positivity) hnum_l (by positivity) hden_l)
              (by positivity) (mul_nonneg hC_34.le (Real.log_nonneg (by linarith [abs_nonneg y'])))
        _ = (C_34 * y ^ (-(1 / 4 : ℝ))) *
              (Real.log (|y'| + 2) / ((1 / 4 : ℝ) ^ 2 + (y' - 2 * γ) ^ 2)) := by ring
    have hcont_l : Continuous fun y' : ℝ ↦ (C_34 * y ^ (-(1 / 4 : ℝ))) *
        (Real.log (|y'| + 2) / ((1 / 4 : ℝ) ^ 2 + (y' - 2 * γ) ^ 2)) :=
      continuous_const.mul
        (((continuous_abs.add continuous_const).log
            (fun y' ↦ by dsimp; linarith [abs_nonneg y'])).div
          (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
          (fun y' ↦ by positivity))
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (a := -H) (b := H)
      (by linarith only [hH_pos]) (Filter.Eventually.of_forall hpt_l)
        (hcont_l.intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul] at hnorm_le
    have hint_l := integral_log_div_sq_add_sq_le (a := 1 / 4) (by norm_num) (by norm_num)
      hH_pos.le (2 * γ)
    have hy_neg14_le1 : y ^ (-(1 / 4 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hy_ge2]) (by norm_num)
    have hpi_nn : (0 : ℝ) ≤ 4 * π := by positivity
    calc ‖I_left‖
        ≤ (C_34 * y ^ (-(1 / 4 : ℝ))) *
            ((π / (1 / 4 : ℝ)) * Real.log (|2 * γ| + 2) + 24 / (1 / 4 : ℝ) ^ 2) :=
          hnorm_le.trans (mul_le_mul_of_nonneg_left hint_l (by positivity))
      _ = C_34 * (4 * π * (y ^ (-(1 / 4 : ℝ)) * Real.log (2 * γ + 2)) +
            384 * y ^ (-(1 / 4 : ℝ))) := by
          rw [abs_of_pos (by positivity)]; ring
      _ ≤ C_34 * (4 * π * (y ^ (-(1 / 4 : ℝ)) * Real.log (2 * γ + 2)) + 384 * 1) := by gcongr
      _ ≤ C_34 * ((4 * π + 384) * (1 + y ^ (-(1 / 4 : ℝ)) * Real.log (2 * γ + 2))) :=
          mul_le_mul_of_nonneg_left (by nlinarith only [hpi_nn, hu_nn]) hC_34.le
      _ = C_34 * (4 * π + 384) * (1 + y ^ (-(1 / 4 : ℝ)) * Real.log (2 * γ + 2)) := by ring
  have hnorm_2piI : ‖(2 * (π : ℂ) * I)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  have h2pi_inv_le1 : (2 * π)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [Real.pi_gt_three])
  rw [← hMain_re]
  calc |Main_C.re| ≤ ‖Main_C‖ := Complex.abs_re_le_norm Main_C
    _ = ‖Main_C - ((2 * π : ℝ) : ℂ)⁻¹ * I_right +
          (threeExpK x₁ y (1 - s) - (2 * (π : ℂ) * I)⁻¹ * (I_bot - I_top - I * I_left))‖ := by
        congr 1; rw [hdiv_res]; ring
    _ ≤ ‖Main_C - ((2 * π : ℝ) : ℂ)⁻¹ * I_right‖ + ‖threeExpK x₁ y (1 - s)‖ +
          ‖(2 * (π : ℂ) * I)⁻¹ * (I_bot - I_top - I * I_left)‖ := by
        have h1 := norm_add_le (Main_C - ((2 * π : ℝ) : ℂ)⁻¹ * I_right)
          (threeExpK x₁ y (1 - s) - (2 * (π : ℂ) * I)⁻¹ * (I_bot - I_top - I * I_left))
        have h2 := norm_sub_le (threeExpK x₁ y (1 - s))
          ((2 * (π : ℂ) * I)⁻¹ * (I_bot - I_top - I * I_left))
        linarith only [h1, h2]
    _ ≤ 8 + 1 + 1 * (9 * C_hor + 9 * C_hor +
          C_34 * (4 * π + 384) * (1 + y ^ (-(1 / 4 : ℝ)) * Real.log (2 * γ + 2))) := by
        have hr : ‖Main_C - ((2 * π : ℝ) : ℂ)⁻¹ * I_right‖ ≤ 8 := by
          rw [norm_sub_rev]; exact hright_bd
        have hmid : ‖(2 * (π : ℂ) * I)⁻¹ * (I_bot - I_top - I * I_left)‖ ≤
            1 * (9 * C_hor + 9 * C_hor +
              C_34 * (4 * π + 384) * (1 + y ^ (-(1 / 4 : ℝ)) * Real.log (2 * γ + 2))) := by
          rw [norm_mul, hnorm_2piI]
          have h1 := norm_sub_le (I_bot - I_top) (I * I_left)
          have h2 := norm_sub_le I_bot I_top
          rw [norm_mul, Complex.norm_I, one_mul] at h1
          exact mul_le_mul h2pi_inv_le1 (by linarith only [h1, h2, hI_bot, hI_top, hI_left])
            (norm_nonneg _) zero_le_one
        linarith only [hr, hpole1_bd, hmid]
    _ ≤ (9 + 18 * C_hor + C_34 * (4 * π + 384)) *
          (1 + y ^ (-(1 / 4 : ℝ)) * Real.log (2 * γ + 2)) := by
        nlinarith only [hC_hor, hu_nn]

private lemma prime_sq_tail_bound_case (hRH : RiemannHypothesis) {C_hor C_34 : ℝ}
    (hC_hor : 0 < C_hor) (hC_34 : 0 < C_34)
    (hgood : ∀ T : ℝ, 2 ≤ T → ∃ T' : ℝ, T ≤ T' ∧ T' ≤ T + 1 ∧
      (∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ T') ∧
      ∀ σ : ℝ, (-1 / 2 : ℝ) ≤ σ → σ ≤ 3 →
        ‖logDeriv riemannZeta ((σ : ℂ) + (T' : ℂ) * I)‖ ≤ C_hor * (Real.log T) ^ 2 ∧
        ‖logDeriv riemannZeta ((σ : ℂ) - (T' : ℂ) * I)‖ ≤ C_hor * (Real.log T) ^ 2)
    (h34 : ∀ t : ℝ, ‖logDeriv riemannZeta ((3 / 4 : ℂ) + (t : ℂ) * I)‖ ≤
      C_34 * Real.log (|t| + 2))
    {y x₁ γ σ : ℝ} (hy : Real.exp 2 ≤ y) (hyx : y ^ 2 < x₁)
    (hγ : 1 / 2 ≤ γ) (hσ_gt1 : 1 < σ) (hσ_lt2 : σ < 2) :
    |∑ p ∈ (Finset.Ioc ⌊y ^ 2⌋₊ ⌊x₁⌋₊).filter Nat.Prime,
      (1 / (p : ℝ) ^ σ) * (Real.log (x₁ / (p : ℝ)) / Real.log x₁) *
        Real.cos (2 * γ * Real.log p)| ≤
      (9 + 18 * C_hor + C_34 * (4 * π + 384) + 18) *
        (1 + y ^ (-(1 / 4 : ℝ)) * Real.log (2 * γ + 2)) := by
  set C_pt : ℝ := 9 + 18 * C_hor + C_34 * (4 * π + 384)
  have hC_pt_pos : 0 < C_pt := by positivity
  have hy_ge2 : 2 ≤ y := by
    have hexp2 : (2 : ℝ) ≤ Real.exp 2 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    linarith
  have hy_gt1 : 1 < y := by linarith
  have hx₁_ge4 : 4 ≤ x₁ := by nlinarith
  have hx₁_pos : 0 < x₁ := by linarith
  have hlogy_ge2 : 2 ≤ Real.log y := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hy
  have hlogx₁_pos : 0 < Real.log x₁ := by
    have : 2 * Real.log y < Real.log x₁ := by
      calc 2 * Real.log y = Real.log (y ^ 2) := by rw [Real.log_pow y 2]; push_cast; ring
        _ < Real.log x₁ := Real.log_lt_log (by positivity) hyx
    linarith
  set H₀ : ℝ := max (x₁ ^ 4) (4 * γ) + 10
  have hH₀_ge2 : 2 ≤ H₀ := by
    have hnn : (0 : ℝ) ≤ x₁ ^ 4 := by positivity
    linarith [le_max_left (x₁ ^ 4) (4 * γ)]
  obtain ⟨H, hH_lo, _, _, hhor_bd⟩ := hgood H₀ hH₀_ge2
  have hH_gt : 4 * γ + 10 ≤ H := by linarith [le_max_right (x₁ ^ 4) (4 * γ)]
  have hH_ge_x4 : x₁ ^ 4 + 10 ≤ H := by linarith [le_max_left (x₁ ^ 4) (4 * γ)]
  have hH_pos : 0 < H := by linarith [le_max_left (x₁ ^ 4) (4 * γ)]
  have hx3_logH₀_div : x₁ ^ 3 * Real.log H₀ ^ 2 / H ^ 2 ≤ 1 := by
    have hH₀_pos : 0 < H₀ := by linarith
    have hq : Real.log H₀ ≤ 4 * H₀ ^ (1 / 4 : ℝ) := by
      have h1 : Real.log (H₀ ^ (1 / 4 : ℝ)) ≤ H₀ ^ (1 / 4 : ℝ) :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      rw [Real.log_rpow hH₀_pos] at h1; linarith
    have hsq : Real.log H₀ ^ 2 ≤ 16 * H₀ ^ (1 / 2 : ℝ) := by
      calc Real.log H₀ ^ 2 ≤ (4 * H₀ ^ (1 / 4 : ℝ)) ^ 2 :=
            sq_le_sq' (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ H₀)]) hq
        _ = 16 * (H₀ ^ (1 / 4 : ℝ) * H₀ ^ (1 / 4 : ℝ)) := by ring
        _ = 16 * H₀ ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hH₀_pos]; norm_num
    have hx6_le : x₁ ^ 6 ≤ H ^ (3 / 2 : ℝ) := by
      calc x₁ ^ 6 = (x₁ ^ 4) ^ (3 / 2 : ℝ) := by
            rw [← Real.rpow_natCast x₁ 4, ← Real.rpow_mul hx₁_pos.le, ← Real.rpow_natCast x₁ 6]
            norm_num
        _ ≤ H ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have h16x3 : 16 * x₁ ^ 3 ≤ x₁ ^ 6 := by
      have h16 : (16 : ℝ) ≤ x₁ ^ 3 :=
        (by norm_num : (16 : ℝ) ≤ 4 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hx₁_ge4 3)
      calc 16 * x₁ ^ 3 ≤ x₁ ^ 3 * x₁ ^ 3 := mul_le_mul_of_nonneg_right h16 (by positivity)
        _ = x₁ ^ 6 := by ring
    rw [div_le_one (by positivity)]
    calc x₁ ^ 3 * Real.log H₀ ^ 2
        ≤ x₁ ^ 3 * (16 * H ^ (1 / 2 : ℝ)) := by gcongr; exact hsq.trans (by gcongr)
      _ = (16 * x₁ ^ 3) * H ^ (1 / 2 : ℝ) := by ring
      _ ≤ H ^ (3 / 2 : ℝ) * H ^ (1 / 2 : ℝ) := by gcongr; exact h16x3.trans hx6_le
      _ = H ^ 2 := by rw [← Real.rpow_add hH_pos, ← Real.rpow_natCast]; norm_num
  set Main : ℝ → ℝ := fun σ' ↦ ∑ n ∈ Finset.Icc 1 ⌊x₁⌋₊,
    (Λ n / (n : ℝ) ^ σ') * threeExpWeight x₁ y n * Real.cos (2 * γ * Real.log n)
  set fac : ℝ := 1 + y ^ (-(1 / 4 : ℝ)) * Real.log (2 * γ + 2)
  have hfac_ge1 : 1 ≤ fac := by
    have : 0 ≤ y ^ (-(1 / 4 : ℝ)) * Real.log (2 * γ + 2) :=
      mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
    dsimp only [fac]; linarith
  have hint_bd : |∫ σ' in σ..(2 : ℝ), Main σ'| ≤ C_pt * fac := by
    have hpt : ∀ σ' ∈ Set.uIoc σ 2, ‖Main σ'‖ ≤ C_pt * fac := fun σ' hσ' ↦ by
      rw [Set.uIoc_of_le hσ_lt2.le] at hσ'; rw [Real.norm_eq_abs]
      exact three_exp_contour_pointwise hRH hC_hor hC_34 h34 hy hyx hγ
        (by linarith [hσ'.1]) hσ'.2 hH_gt hH_ge_x4 hhor_bd hx3_logH₀_div
    have hlen : |(2 : ℝ) - σ| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
    calc |∫ σ' in σ..(2 : ℝ), Main σ'|
        = ‖∫ σ' in σ..(2 : ℝ), Main σ'‖ := (Real.norm_eq_abs _).symm
      _ ≤ (C_pt * fac) * |(2 : ℝ) - σ| := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      _ ≤ (C_pt * fac) * 1 := mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = C_pt * fac := mul_one _
  have hint_eval : ∫ σ' in σ..(2 : ℝ), Main σ' =
      (∑ n ∈ Finset.Icc 2 ⌊x₁⌋₊,
        (Λ n / ((n : ℝ) ^ σ * Real.log n)) * threeExpWeight x₁ y n *
          Real.cos (2 * γ * Real.log n)) -
      (∑ n ∈ Finset.Icc 2 ⌊x₁⌋₊,
        (Λ n / ((n : ℝ) ^ (2 : ℕ) * Real.log n)) * threeExpWeight x₁ y n *
          Real.cos (2 * γ * Real.log n)) := by
    dsimp only [Main]
    rw [intervalIntegral.integral_finsetSum fun n hn ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by have := (Finset.mem_Icc.mp hn).1; positivity
      exact (((continuousOn_const.div
        ((continuous_const.rpow continuous_id fun _ ↦ Or.inl hn_pos.ne').continuousOn)
        (fun σ' _ ↦ (Real.rpow_pos_of_pos hn_pos σ').ne')).mul continuousOn_const).mul
        continuousOn_const).intervalIntegrable]
    have hdrop1 : ∑ n ∈ Finset.Icc 1 ⌊x₁⌋₊,
        (∫ σ' in σ..(2 : ℝ), (Λ n / (n : ℝ) ^ σ') * threeExpWeight x₁ y n *
          Real.cos (2 * γ * Real.log n)) =
        ∑ n ∈ Finset.Icc 2 ⌊x₁⌋₊,
          (∫ σ' in σ..(2 : ℝ), (Λ n / (n : ℝ) ^ σ') * threeExpWeight x₁ y n *
            Real.cos (2 * γ * Real.log n)) := by
      symm
      refine Finset.sum_subset (Finset.Icc_subset_Icc (by decide : 1 ≤ 2) le_rfl) fun n hn hnot ↦ ?_
      rw [Finset.mem_Icc] at hn hnot
      have : n = 1 := by omega
      subst this; simp
    rw [hdrop1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    have hconst : (fun σ' : ℝ ↦ (Λ n / (n : ℝ) ^ σ') * threeExpWeight x₁ y n *
        Real.cos (2 * γ * Real.log n)) =
        (fun σ' : ℝ ↦ (Λ n * threeExpWeight x₁ y n * Real.cos (2 * γ * Real.log n)) *
          (n : ℝ) ^ (-σ')) := by ext σ'; rw [Real.rpow_neg hn_pos.le]; ring
    rw [hconst, intervalIntegral.integral_const_mul]
    have hderiv : ∀ σ' ∈ Set.uIcc σ 2,
        HasDerivAt (fun v : ℝ ↦ -((n : ℝ) ^ (-v) / Real.log (n : ℝ))) ((n : ℝ) ^ (-σ')) σ' := by
      intro σ' _
      have h1 : HasDerivAt (fun v : ℝ ↦ (n : ℝ) ^ (-v))
          ((n : ℝ) ^ (-σ') * Real.log n * (-1)) σ' := by
        rw [show (fun v : ℝ ↦ (n : ℝ) ^ (-v)) = fun v : ℝ ↦ Real.exp (Real.log n * (-v)) by
          ext v; exact Real.rpow_def_of_pos hn_pos (-v)]
        convert ((hasDerivAt_neg σ').const_mul (Real.log (n : ℝ))).exp using 1
        rw [← Real.rpow_def_of_pos hn_pos (-σ')]; ring
      convert (h1.div_const (Real.log (n : ℝ))).neg using 1; field_simp [hlogn.ne']
    have hcont : ContinuousOn (fun σ' : ℝ ↦ (n : ℝ) ^ (-σ')) (Set.uIcc σ 2) :=
      (continuous_const.rpow continuous_neg fun _ ↦ Or.inl hn_pos.ne').continuousOn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
      Real.rpow_neg hn_pos.le, Real.rpow_neg hn_pos.le,
      show (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ (2 : ℕ) by rw [← Real.rpow_natCast]; norm_num]
    field_simp [hlogn.ne', (Real.rpow_pos_of_pos hn_pos σ).ne']; ring
  have hW_bd : ∀ n ∈ Finset.Icc 2 ⌊x₁⌋₊,
      0 ≤ threeExpWeight x₁ y n ∧ threeExpWeight x₁ y n ≤ 1 := fun n hn ↦ by
    obtain ⟨hn2, hnx₁⟩ := Finset.mem_Icc.mp hn
    by_cases h1 : n ≤ ⌊y⌋₊
    · rw [threeExpWeight_eq_zero_of_le hy_gt1 hyx (by omega) h1]; exact ⟨le_rfl, zero_le_one⟩
    · by_cases h2 : n ≤ ⌊y ^ 2⌋₊
      · exact threeExpWeight_mem_Icc_mid hy_gt1 hyx (not_le.mp h1) h2
      · rw [threeExpWeight_eq_tail (not_le.mp h2) hnx₁ hy_gt1]
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hn_le : (n : ℝ) ≤ x₁ := (Nat.cast_le.mpr hnx₁).trans (Nat.floor_le hx₁_pos.le)
        exact ⟨div_nonneg (Real.log_nonneg ((one_le_div hn_pos).mpr hn_le)) hlogx₁_pos.le,
          (div_le_one hlogx₁_pos).mpr (Real.log_le_log (div_pos hx₁_pos hn_pos)
            (div_le_self hx₁_pos.le (by exact_mod_cast (by omega : 1 ≤ n))))⟩
  have hsq_bd : |∑ n ∈ Finset.Icc 2 ⌊x₁⌋₊,
      (Λ n / ((n : ℝ) ^ (2 : ℕ) * Real.log n)) * threeExpWeight x₁ y n *
        Real.cos (2 * γ * Real.log n)| ≤ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun n hn ↦ ?_).trans (sum_Icc_inv_sq_le_two ⌊x₁⌋₊))
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
    have hW := hW_bd n hn
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hW.1]
    have hrew : Λ n / ((n : ℝ) ^ (2 : ℕ) * Real.log n) =
        (Λ n / Real.log n) * (1 / (n : ℝ) ^ 2) := by ring
    calc (Λ n / ((n : ℝ) ^ (2 : ℕ) * Real.log n)) * threeExpWeight x₁ y n *
          |Real.cos (2 * γ * Real.log n)|
        ≤ ((Λ n / Real.log n) * (1 / (n : ℝ) ^ 2)) * 1 * 1 :=
            mul_le_mul (mul_le_mul hrew.le hW.2 hW.1 (by positivity))
              (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
      _ ≤ 1 * (1 / (n : ℝ) ^ 2) * 1 * 1 := by
            gcongr; exact (div_le_one hlogn).mpr ArithmeticFunction.vonMangoldt_le_log
      _ = 1 / (n : ℝ) ^ 2 := by ring
  set S_σ : ℝ := ∑ n ∈ Finset.Icc 2 ⌊x₁⌋₊,
    (Λ n / ((n : ℝ) ^ σ * Real.log n)) * threeExpWeight x₁ y n *
      Real.cos (2 * γ * Real.log n)
  have hS_σ_bd : |S_σ| ≤ C_pt * fac + 2 := by
    rw [hint_eval] at hint_bd
    have htri := abs_sub_abs_le_abs_sub S_σ (∑ n ∈ Finset.Icc 2 ⌊x₁⌋₊,
      (Λ n / ((n : ℝ) ^ (2 : ℕ) * Real.log n)) * threeExpWeight x₁ y n *
        Real.cos (2 * γ * Real.log n))
    linarith
  have hsplit_prime : S_σ =
      (∑ p ∈ (Finset.Icc 2 ⌊x₁⌋₊).filter Nat.Prime,
        (Λ p / ((p : ℝ) ^ σ * Real.log p)) * threeExpWeight x₁ y p *
          Real.cos (2 * γ * Real.log p)) +
      (∑ n ∈ (Finset.Icc 2 ⌊x₁⌋₊).filter (fun n ↦ ¬ n.Prime),
        (Λ n / ((n : ℝ) ^ σ * Real.log n)) * threeExpWeight x₁ y n *
          Real.cos (2 * γ * Real.log n)) := by
    dsimp only [S_σ]; rw [Finset.sum_filter_add_sum_filter_not]
  have hnonprime_bd : |∑ n ∈ (Finset.Icc 2 ⌊x₁⌋₊).filter (fun n ↦ ¬ n.Prime),
      (Λ n / ((n : ℝ) ^ σ * Real.log n)) * threeExpWeight x₁ y n *
        Real.cos (2 * γ * Real.log n)| ≤ 6 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun n hn ↦ ?_).trans (sum_nonprime_vonMangoldt_div_le ⌊x₁⌋₊))
    have hnIcc := (Finset.mem_filter.mp hn).1
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hnIcc).1
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    have hW := hW_bd n hnIcc
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hW.1]
    have hpow : (n : ℝ) ≤ (n : ℝ) ^ σ := by
      calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (n : ℝ) ^ σ := Real.rpow_le_rpow_of_exponent_le hn_r hσ_gt1.le
    have hdiv_le : Λ n / ((n : ℝ) ^ σ * Real.log n) ≤ Λ n / ((n : ℝ) * Real.log n) := by gcongr
    calc (Λ n / ((n : ℝ) ^ σ * Real.log n)) * threeExpWeight x₁ y n *
          |Real.cos (2 * γ * Real.log n)|
        ≤ (Λ n / ((n : ℝ) * Real.log n)) * 1 * 1 :=
            mul_le_mul (mul_le_mul hdiv_le hW.2 hW.1 (by positivity))
              (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
      _ = Λ n / ((n : ℝ) * Real.log n) := by ring
  set P_all := (Finset.Icc 2 ⌊x₁⌋₊).filter Nat.Prime
  have hP_split : (∑ p ∈ P_all,
      (Λ p / ((p : ℝ) ^ σ * Real.log p)) * threeExpWeight x₁ y p *
        Real.cos (2 * γ * Real.log p)) =
      (∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊y ^ 2⌋₊).filter Nat.Prime,
        (1 / (p : ℝ) ^ σ) * threeExpWeight x₁ y p * Real.cos (2 * γ * Real.log p)) +
      (∑ p ∈ (Finset.Ioc ⌊y ^ 2⌋₊ ⌊x₁⌋₊).filter Nat.Prime,
        (1 / (p : ℝ) ^ σ) * (Real.log (x₁ / (p : ℝ)) / Real.log x₁) *
          Real.cos (2 * γ * Real.log p)) := by
    rw [← Finset.sum_filter_add_sum_filter_not P_all (fun p ↦ p ≤ ⌊y ^ 2⌋₊)]
    congr 1
    · rw [← Finset.sum_filter_add_sum_filter_not (P_all.filter (fun p ↦ p ≤ ⌊y ^ 2⌋₊))
        (fun p ↦ p ≤ ⌊y⌋₊)]
      have hzero : ∑ p ∈ (P_all.filter (fun p ↦ p ≤ ⌊y ^ 2⌋₊)).filter (fun p ↦ p ≤ ⌊y⌋₊),
          (Λ p / ((p : ℝ) ^ σ * Real.log p)) * threeExpWeight x₁ y p *
            Real.cos (2 * γ * Real.log p) = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        obtain ⟨hp1, hpy⟩ := Finset.mem_filter.mp hp
        have hp2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).1).1
        rw [threeExpWeight_eq_zero_of_le hy_gt1 hyx (by omega) hpy]; ring
      rw [hzero, zero_add]
      have hset : (P_all.filter (fun p ↦ p ≤ ⌊y ^ 2⌋₊)).filter (fun p ↦ ¬ p ≤ ⌊y⌋₊) =
          (Finset.Ioc ⌊y⌋₊ ⌊y ^ 2⌋₊).filter Nat.Prime := by
        ext p; simp only [P_all, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, not_le]
        have hfl_y2 : ⌊y ^ 2⌋₊ ≤ ⌊x₁⌋₊ := Nat.floor_mono hyx.le
        exact ⟨fun ⟨⟨⟨⟨_, _⟩, hp⟩, h2⟩, h1⟩ ↦ ⟨⟨h1, h2⟩, hp⟩,
          fun ⟨⟨h1, h2⟩, hp⟩ ↦ ⟨⟨⟨⟨hp.two_le, h2.trans hfl_y2⟩, hp⟩, h2⟩, h1⟩⟩
      rw [hset]; refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpp := (Finset.mem_filter.mp hp).2
      have hlogp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hpp.one_lt)).ne'
      rw [ArithmeticFunction.vonMangoldt_apply_prime hpp]; field_simp [hlogp]
    · have hset : P_all.filter (fun p ↦ ¬ p ≤ ⌊y ^ 2⌋₊) =
          (Finset.Ioc ⌊y ^ 2⌋₊ ⌊x₁⌋₊).filter Nat.Prime := by
        ext p; simp only [P_all, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, not_le]
        exact ⟨fun ⟨⟨⟨_, h2⟩, hp⟩, h1⟩ ↦ ⟨⟨h1, h2⟩, hp⟩,
          fun ⟨⟨h1, h2⟩, hp⟩ ↦ ⟨⟨⟨hp.two_le, h2⟩, hp⟩, h1⟩⟩
      rw [hset]; refine Finset.sum_congr rfl fun p hp ↦ ?_
      obtain ⟨hIoc, hpp⟩ := Finset.mem_filter.mp hp
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hIoc
      have hlogp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hpp.one_lt)).ne'
      rw [ArithmeticFunction.vonMangoldt_apply_prime hpp, threeExpWeight_eq_tail h1 h2 hy_gt1]
      field_simp [hlogp]
  have hmid_bd : |∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊y ^ 2⌋₊).filter Nat.Prime,
      (1 / (p : ℝ) ^ σ) * threeExpWeight x₁ y p * Real.cos (2 * γ * Real.log p)| ≤ 10 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun p hp ↦ ?_).trans
      (RiemannZeta.DerivativeMoments.sum_Ioc_prime_one_div_le_ten_of_le_pow
        hy_ge2 (by nlinarith) ?_)
    · obtain ⟨hIoc, hpp⟩ := Finset.mem_filter.mp hp
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hIoc
      have hW := threeExpWeight_mem_Icc_mid hy_gt1 hyx h1 h2
      have hp_r : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.one_le
      have hpow : (p : ℝ) ≤ (p : ℝ) ^ σ := by
        calc (p : ℝ) = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (p : ℝ) ^ σ := Real.rpow_le_rpow_of_exponent_le hp_r hσ_gt1.le
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hW.1]
      have hdiv_le : (1 : ℝ) / (p : ℝ) ^ σ ≤ 1 / (p : ℝ) :=
        one_div_le_one_div_of_le (by linarith) hpow
      calc (1 / (p : ℝ) ^ σ) * threeExpWeight x₁ y p * |Real.cos (2 * γ * Real.log p)|
          ≤ (1 / (p : ℝ)) * 1 * 1 :=
              mul_le_mul (mul_le_mul hdiv_le hW.2 hW.1 (by positivity))
                (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
        _ = 1 / (p : ℝ) := by ring
    · rw [← Real.rpow_natCast y 2]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [hsplit_prime, hP_split] at hS_σ_bd
  have htri1 := abs_sub_abs_le_abs_sub
    ((∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊y ^ 2⌋₊).filter Nat.Prime,
        (1 / (p : ℝ) ^ σ) * threeExpWeight x₁ y p * Real.cos (2 * γ * Real.log p)) +
      (∑ p ∈ (Finset.Ioc ⌊y ^ 2⌋₊ ⌊x₁⌋₊).filter Nat.Prime,
        (1 / (p : ℝ) ^ σ) * (Real.log (x₁ / (p : ℝ)) / Real.log x₁) *
          Real.cos (2 * γ * Real.log p)))
    (-(∑ n ∈ (Finset.Icc 2 ⌊x₁⌋₊).filter (fun n ↦ ¬ n.Prime),
        (Λ n / ((n : ℝ) ^ σ * Real.log n)) * threeExpWeight x₁ y n *
          Real.cos (2 * γ * Real.log n)))
  rw [sub_neg_eq_add, abs_neg] at htri1
  have htri2 := abs_sub_abs_le_abs_sub
    (∑ p ∈ (Finset.Ioc ⌊y ^ 2⌋₊ ⌊x₁⌋₊).filter Nat.Prime,
      (1 / (p : ℝ) ^ σ) * (Real.log (x₁ / (p : ℝ)) / Real.log x₁) *
        Real.cos (2 * γ * Real.log p))
    (-(∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊y ^ 2⌋₊).filter Nat.Prime,
      (1 / (p : ℝ) ^ σ) * threeExpWeight x₁ y p * Real.cos (2 * γ * Real.log p)))
  rw [sub_neg_eq_add, abs_neg, add_comm] at htri2
  have hcomb : |∑ p ∈ (Finset.Ioc ⌊y ^ 2⌋₊ ⌊x₁⌋₊).filter Nat.Prime,
      (1 / (p : ℝ) ^ σ) * (Real.log (x₁ / (p : ℝ)) / Real.log x₁) *
        Real.cos (2 * γ * Real.log p)| ≤ C_pt * fac + 18 := by linarith
  exact hcomb.trans (by nlinarith only [hfac_ge1])

/-- Conditional bound on the smoothed prime-square tail cosine sum over `p ∈ (y ^ 2, x₁]` via a
three-exponential contour shift on `[3 / 4, 3] × [-H, H]`. -/
theorem prime_sq_tail_bound (hRH : RiemannHypothesis) :
    ∃ C > 0, ∀ {y x₁ γ σ : ℝ}, Real.exp 2 ≤ y → y ^ 2 ≤ x₁ → 1 / 2 ≤ |γ| → 1 < σ →
      |∑ p ∈ (Finset.Ioc ⌊y ^ 2⌋₊ ⌊x₁⌋₊).filter Nat.Prime,
        (1 / (p : ℝ) ^ σ) * (Real.log (x₁ / (p : ℝ)) / Real.log x₁) *
          Real.cos (2 * γ * Real.log p)| ≤
        C * (1 + y ^ (-(1 / 4 : ℝ)) * Real.log (2 * |γ| + 2)) := by
  obtain ⟨C_hor, hC_hor, hgood⟩ := RiemannZeta.exists_good_height_and_logDeriv_bound
  obtain ⟨C_34, hC_34, h34⟩ := exists_norm_logDeriv_riemannZeta_three_quarters_le hRH
  set C_pt : ℝ := 9 + 18 * C_hor + C_34 * (4 * π + 384)
  have hC_pt_pos : 0 < C_pt := by positivity
  refine ⟨C_pt + 18, by positivity, fun {y x₁ γ σ} hy hyx hγ_abs hσ_gt1 ↦ ?_⟩
  have hfac_ge1 : 1 ≤ 1 + y ^ (-(1 / 4 : ℝ)) * Real.log (2 * |γ| + 2) := by
    have hy_pos : 0 < y := lt_of_lt_of_le (Real.exp_pos 2) hy
    linarith [mul_nonneg (Real.rpow_nonneg hy_pos.le (-(1 / 4 : ℝ)))
      (Real.log_nonneg (by linarith) : 0 ≤ Real.log (2 * |γ| + 2))]
  rcases eq_or_lt_of_le hyx with rfl | hyx_lt
  · rw [Finset.Ioc_self, Finset.filter_empty, Finset.sum_empty, abs_zero]
    exact mul_nonneg (by positivity) (by linarith)
  · have hcos_abs : ∀ p : ℕ,
        Real.cos (2 * γ * Real.log p) = Real.cos (2 * |γ| * Real.log p) := fun p ↦ by
      rcases abs_cases γ with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]
      · rw [h, show 2 * (-γ) * Real.log p = -(2 * γ * Real.log p) by ring, Real.cos_neg]
    have hsum_eq : ∑ p ∈ (Finset.Ioc ⌊y ^ 2⌋₊ ⌊x₁⌋₊).filter Nat.Prime,
          (1 / (p : ℝ) ^ σ) * (Real.log (x₁ / (p : ℝ)) / Real.log x₁) *
            Real.cos (2 * γ * Real.log p) =
        ∑ p ∈ (Finset.Ioc ⌊y ^ 2⌋₊ ⌊x₁⌋₊).filter Nat.Prime,
          (1 / (p : ℝ) ^ σ) * (Real.log (x₁ / (p : ℝ)) / Real.log x₁) *
            Real.cos (2 * |γ| * Real.log p) :=
      Finset.sum_congr rfl fun p _ ↦ by rw [hcos_abs p]
    rw [hsum_eq]
    rcases le_or_gt 2 σ with hσ_ge2 | hσ_lt2
    · have hy_pos : 0 < y := lt_of_lt_of_le (Real.exp_pos 2) hy
      have hx₁_pos : 0 < x₁ := lt_trans (by positivity) hyx_lt
      have hx₁_gt1 : 1 < x₁ := by
        have : (1 : ℝ) < Real.exp 2 := by
          have := Real.exp_one_gt_d9
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
        nlinarith
      have hlogx₁_pos : 0 < Real.log x₁ := Real.log_pos hx₁_gt1
      have hbd2 : |∑ p ∈ (Finset.Ioc ⌊y ^ 2⌋₊ ⌊x₁⌋₊).filter Nat.Prime,
          (1 / (p : ℝ) ^ σ) * (Real.log (x₁ / (p : ℝ)) / Real.log x₁) *
            Real.cos (2 * |γ| * Real.log p)| ≤ 2 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hsub : (Finset.Ioc ⌊y ^ 2⌋₊ ⌊x₁⌋₊).filter Nat.Prime ⊆ Finset.Icc 2 ⌊x₁⌋₊ := fun p hp ↦
          Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hp).2.two_le,
            (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2⟩
        refine (Finset.sum_le_sum fun p hp ↦ ?_).trans
          ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
            (sum_Icc_inv_sq_le_two ⌊x₁⌋₊))
        obtain ⟨hIoc, hpp⟩ := Finset.mem_filter.mp hp
        have hp_r1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.one_le
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
        have hp_le : (p : ℝ) ≤ x₁ :=
          (Nat.cast_le.mpr (Finset.mem_Ioc.mp hIoc).2).trans (Nat.floor_le hx₁_pos.le)
        have hpow : (p : ℝ) ^ (2 : ℕ) ≤ (p : ℝ) ^ σ := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hp_r1 (by exact_mod_cast hσ_ge2)
        have hdiv : (1 : ℝ) / (p : ℝ) ^ σ ≤ 1 / (p : ℝ) ^ 2 :=
          one_div_le_one_div_of_le (by positivity) hpow
        have hlog_nn : 0 ≤ Real.log (x₁ / (p : ℝ)) / Real.log x₁ :=
          div_nonneg (Real.log_nonneg ((one_le_div hp_pos).mpr hp_le)) hlogx₁_pos.le
        have hlog_le : Real.log (x₁ / (p : ℝ)) / Real.log x₁ ≤ 1 :=
          (div_le_one hlogx₁_pos).mpr
            (Real.log_le_log (div_pos hx₁_pos hp_pos) (div_le_self hx₁_pos.le hp_r1))
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hlog_nn]
        calc (1 / (p : ℝ) ^ σ) * (Real.log (x₁ / (p : ℝ)) / Real.log x₁) *
              |Real.cos (2 * |γ| * Real.log p)|
            ≤ (1 / (p : ℝ) ^ 2) * 1 * 1 :=
              mul_le_mul (mul_le_mul hdiv hlog_le hlog_nn (by positivity))
                (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
          _ = 1 / (p : ℝ) ^ 2 := by ring
      have h18 : (2 : ℝ) ≤ C_pt + 18 := by linarith
      exact hbd2.trans (by nlinarith only [h18, hfac_ge1])
    · exact prime_sq_tail_bound_case hRH hC_hor hC_34 hgood h34 hy hyx_lt hγ_abs hσ_gt1 hσ_lt2

/-- Uniform `O(1)` specialization of `prime_sq_tail_bound` when `(log (2 * |γ| + 2)) ^ 4 ≤ y`. -/
theorem prime_sq_tail_bound_of_log_le (hRH : RiemannHypothesis) :
    ∃ C > 0, ∀ {y x₁ γ σ : ℝ}, Real.exp 2 ≤ y → y ^ 2 ≤ x₁ → 1 / 2 ≤ |γ| → 1 < σ →
      (Real.log (2 * |γ| + 2)) ^ 4 ≤ y →
      |∑ p ∈ (Finset.Ioc ⌊y ^ 2⌋₊ ⌊x₁⌋₊).filter Nat.Prime,
        (1 / (p : ℝ) ^ σ) * (Real.log (x₁ / (p : ℝ)) / Real.log x₁) *
          Real.cos (2 * γ * Real.log p)| ≤ C := by
  obtain ⟨C₀, hC₀_pos, hbd⟩ := prime_sq_tail_bound hRH
  refine ⟨2 * C₀, by positivity, fun {y x₁ γ σ} hy hyx hγ hσ hlog ↦ ?_⟩
  have hy_pos : 0 < y := lt_of_lt_of_le (Real.exp_pos 2) hy
  set L : ℝ := Real.log (2 * |γ| + 2)
  have hL_nn : 0 ≤ L := Real.log_nonneg (by linarith)
  have hL_le : L ≤ y ^ (1 / 4 : ℝ) := by
    calc L = (L ^ 4) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast L 4, ← Real.rpow_mul hL_nn]; norm_num
      _ ≤ y ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (pow_nonneg hL_nn 4) hlog (by norm_num)
  have hprod_le : y ^ (-(1 / 4 : ℝ)) * L ≤ 1 := by
    calc y ^ (-(1 / 4 : ℝ)) * L ≤ y ^ (-(1 / 4 : ℝ)) * y ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hL_le (by positivity)
      _ = y ^ (-(1 / 4 : ℝ) + (1 / 4 : ℝ)) := (Real.rpow_add hy_pos _ _).symm
      _ = 1 := by norm_num
  exact (hbd hy hyx hγ hσ).trans (by nlinarith only [hC₀_pos, hprod_le])

-- Joint satisfiability check for `prime_sq_tail_bound` and `prime_sq_tail_bound_of_log_le`.
example (hRH : RiemannHypothesis) :
    Real.exp 2 ≤ (20 : ℝ) ∧ (20 : ℝ) ^ 2 ≤ 500 ∧ (1 / 2 : ℝ) ≤ |(1 : ℝ)| ∧
      (1 : ℝ) < 3 / 2 ∧ (Real.log (2 * |(1 : ℝ)| + 2)) ^ 4 ≤ 20 ∧
      401 ∈ (Finset.Ioc ⌊(20 : ℝ) ^ 2⌋₊ ⌊(500 : ℝ)⌋₊).filter Nat.Prime ∧
      ∃ C > 0,
        |∑ p ∈ (Finset.Ioc ⌊(20 : ℝ) ^ 2⌋₊ ⌊(500 : ℝ)⌋₊).filter Nat.Prime,
          (1 / (p : ℝ) ^ (3 / 2 : ℝ)) * (Real.log (500 / (p : ℝ)) / Real.log 500) *
            Real.cos (2 * 1 * Real.log p)| ≤ C := by
  have hexp2_lo : (4 : ℝ) ≤ Real.exp 2 := by
    have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
  have hexp2_hi : Real.exp 2 ≤ 20 := by
    have h1 : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
  have hlog_bd : (Real.log (2 * |(1 : ℝ)| + 2)) ^ 4 ≤ 20 := by
    have hlog4 : Real.log (2 * |(1 : ℝ)| + 2) ≤ 2 := by
      rw [abs_one]
      have h4_le : (2 : ℝ) * 1 + 2 ≤ Real.exp 2 := by linarith
      simpa [Real.log_exp] using Real.log_le_log (by norm_num) h4_le
    calc (Real.log (2 * |(1 : ℝ)| + 2)) ^ 4 ≤ 2 ^ 4 :=
          pow_le_pow_left₀ (Real.log_nonneg (by norm_num [abs_one])) hlog4 4
      _ ≤ 20 := by norm_num
  have h401 : Nat.Prime 401 := by
    by_contra hnp
    have hm := Nat.minFac_prime (by decide : 401 ≠ 1)
    have hsq : (401 : ℕ).minFac ^ 2 ≤ 401 := by
      simpa only [sq] using Nat.minFac_sq_le_self (by decide) hnp
    have hmem : (401 : ℕ).minFac ∈ Finset.Icc 2 20 := Finset.mem_Icc.mpr ⟨hm.two_le, by nlinarith⟩
    have hzero : ∀ d ∈ Finset.Icc 2 20, 401 % d ≠ 0 := by decide
    exact hzero _ hmem (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd 401))
  have hfl1 : ⌊(20 : ℝ) ^ 2⌋₊ = 400 := by norm_num
  have hfl2 : ⌊(500 : ℝ)⌋₊ = 500 := by norm_num
  have hmem : 401 ∈ (Finset.Ioc ⌊(20 : ℝ) ^ 2⌋₊ ⌊(500 : ℝ)⌋₊).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, h401⟩
  obtain ⟨C, hC, hbd⟩ := prime_sq_tail_bound_of_log_le hRH
  exact ⟨hexp2_hi, by norm_num, by norm_num, by norm_num, hlog_bd, hmem,
    ⟨C, hC, hbd hexp2_hi (by norm_num) (by norm_num) (by norm_num) hlog_bd⟩⟩

end PaperLib.ZetaDerivativeMoments

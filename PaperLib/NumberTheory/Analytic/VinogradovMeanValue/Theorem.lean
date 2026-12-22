/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Analytic.VinogradovMeanValue.Defs

import PaperLib.Analysis.NonlinearKineticDecoupling.VinogradovMeanValue

/-!
# Vinogradov's Mean Value Theorem and Target / Centered Corollaries

This module proves the supercritical Bourgain--Demeter--Guth / Wooley Vinogradov Mean Value
Theorem (`CircleMethod.vinogradov_mean_value`) for `CircleMethod.vinogradovCount` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) by bridging
`CircleMethod.vinogradovCount s k X` to `MeasureTheory.vinogradovCount s k ⌊X⌋₊` and invoking
`MeasureTheory.bourgainDemeterGuth_vinogradovMeanValue_supercritical` from
`PaperLib.Analysis.NonlinearKineticDecoupling.VinogradovMeanValue`.

Combined with the orthogonality inequality and translation invariance from
`PaperLib.NumberTheory.Analytic.VinogradovMeanValue.Defs`, this yields the uniform
target-shifted estimate `CircleMethod.vinogradovCountWithTarget_le_of_mean_value`, the
centered-interval estimate `CircleMethod.vinogradovCenteredCount_le_of_mean_value`, and the
critical specialization `CircleMethod.vinogradov_mean_value_critical`.

## Main results

* `CircleMethod.vinogradov_mean_value`: Vinogradov's mean value theorem in the supercritical
  regime `k * (k + 1) / 2 ≤ s` (proved under standard Lean axioms via `p`-adic nested efficient
  congruencing).
* `CircleMethod.vinogradov_mean_value_critical`: critical-exponent specialization
  `s = k * (k + 1) / 2`.
* `CircleMethod.vinogradovCountWithTarget_le_of_mean_value`: uniform target-shifted bound
  $J_{s, k}(X; h) \le C X^{2s - k(k + 1)/2 + \varepsilon}$ across all $h \in \mathbb{Z}^k$.
* `CircleMethod.vinogradovCenteredCount_le_of_mean_value`: centered-box bound on
  $[-\lfloor C_0 Y \rfloor_+, \lfloor C_0 Y \rfloor_+]$ for all $Y \ge 1$.

## References

* J. Bourgain, C. Demeter, and L. Guth, *Proof of the main conjecture in Vinogradov's Mean
  Value Theorem for degrees higher than three*, Ann. of Math. **184** (2016), no. 2, 633--682,
  `doi:10.4007/annals.2016.184.2.7`.
* T. D. Wooley, *Nested efficient congruencing and relatives of Vinogradov's mean value
  theorem*, Proc. Lond. Math. Soc. (3) **118** (2019), no. 4, 942--1016,
  `doi:10.1112/plms.12204`.
* R. C. Vaughan, *The Hardy--Littlewood Method*, 2nd ed., Cambridge Tracts in Mathematics
  **125**, Cambridge University Press, 1997, `doi:10.1017/cbo9780511470929`.
* Ataleshvara Bhargava, *Mean Value Estimates for a Real-Exponent Analogue of Waring's Problem*,
  arXiv:2608.18356 (2026) (source licensed under CC BY 4.0).

## Tags

analytic number theory, Vinogradov mean value theorem, circle method, Weyl sum,
efficient congruencing
-/

public section

namespace CircleMethod

/-- Exact real-cast identity `((k * (k + 1) / 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) + 1) / 2`. -/
theorem cast_mul_succ_div_two (k : ℕ) :
    ((k * (k + 1) / 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
  have hdvd : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
  have hmul : (2 : ℝ) * ((k * (k + 1) / 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) + 1) := by
    exact_mod_cast Nat.mul_div_cancel' hdvd
  linarith

private lemma vinogradovCount_eq_measureTheory (s k : ℕ) (X : ℝ) :
    vinogradovCount s k X = MeasureTheory.vinogradovCount s k ⌊X⌋₊ := by
  rw [vinogradovCount_eq_card, MeasureTheory.vinogradovCount_def]
  refine (Finset.card_bij
    (fun p _ ↦ (fun i ↦ ((p.1 i : ℕ) : ℤ) + 1, fun i ↦ ((p.2 i : ℕ) : ℤ) + 1)) ?_ ?_ ?_).symm
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [mem_vinogradovSolFinset, Finset.mem_Icc, Pi.zero_apply, add_zero]
    refine ⟨fun i ↦ ⟨by omega, by have := (p.1 i).isLt; omega⟩,
      fun i ↦ ⟨by omega, by have := (p.2 i).isLt; omega⟩, fun j ↦ ?_⟩
    exact_mod_cast hp j
  · intro p _ q _ hpq
    ext i
    · have hi := congr_fun (congr_arg Prod.fst hpq) i
      dsimp at hi
      omega
    · have hi := congr_fun (congr_arg Prod.snd hpq) i
      dsimp at hi
      omega
  · intro q hq
    simp only [mem_vinogradovSolFinset, Finset.mem_Icc, Pi.zero_apply, add_zero] at hq
    refine ⟨(fun i ↦ ⟨(q.1 i - 1).toNat, by have := hq.1 i; omega⟩,
      fun i ↦ ⟨(q.2 i - 1).toNat, by have := hq.2.1 i; omega⟩), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro j
      have h1 : ∀ i : Fin s, (((q.1 i - 1).toNat + 1 : ℕ) : ℤ) = q.1 i := fun i ↦ by
        have := hq.1 i; omega
      have h2 : ∀ i : Fin s, (((q.2 i - 1).toNat + 1 : ℕ) : ℤ) = q.2 i := fun i ↦ by
        have := hq.2.1 i; omega
      have hsum : (∑ i : Fin s, (((q.1 i - 1).toNat + 1 : ℕ) : ℤ) ^ (j.val + 1)) =
          ∑ i : Fin s, (((q.2 i - 1).toNat + 1 : ℕ) : ℤ) ^ (j.val + 1) := by
        simp only [h1, h2]
        exact hq.2.2 j
      exact_mod_cast hsum
    · ext i
      · have := hq.1 i; dsimp; omega
      · have := hq.2.1 i; dsimp; omega

private lemma supercritical_exponent_pos {s k : ℕ} (hs : k * (k + 1) / 2 ≤ s)
    {ε : ℝ} (hε : 0 < ε) : 0 < (2 * s : ℝ) - (k * (k + 1) / 2 : ℕ) + ε := by
  have hcast : ((k * (k + 1) / 2 : ℕ) : ℝ) ≤ (2 * s : ℝ) := by
    exact_mod_cast (by omega : k * (k + 1) / 2 ≤ 2 * s)
  linarith

/-- **Vinogradov's Mean Value Theorem** (Bourgain--Demeter--Guth 2016; Wooley 2019), proved
under standard Lean axioms via `PaperLib.Analysis.NonlinearKineticDecoupling.VinogradovMeanValue`:
for every degree `k ≥ 1`, variable count `s ≥ k * (k + 1) / 2`, and `ε > 0`, there exists `C > 0`
such that `(vinogradovCount s k X : ℝ) ≤ C * X ^ ((2 * s : ℝ) - (k * (k + 1) / 2 : ℕ) + ε)` for
all `X ≥ 1`. -/
theorem vinogradov_mean_value (s k : ℕ) (hk : 1 ≤ k) (hs : k * (k + 1) / 2 ≤ s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ X : ℝ, 1 ≤ X →
      (vinogradovCount s k X : ℝ) ≤ C * X ^ ((2 * s : ℝ) - (k * (k + 1) / 2 : ℕ) + ε) := by
  have hcrit : MeasureTheory.vinogradovCritical k ≤ s := by
    rwa [MeasureTheory.vinogradovCritical_def]
  obtain ⟨C, hCpos, hC⟩ :=
    MeasureTheory.bourgainDemeterGuth_vinogradovMeanValue_supercritical hk hcrit hε
  refine ⟨C, hCpos, fun X hX ↦ ?_⟩
  let N : ℕ := ⌊X⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by simpa using hX)
  have hNleX : (N : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hexp_nn : 0 ≤ (2 * s : ℝ) - (k * (k + 1) / 2 : ℕ) + ε :=
    (supercritical_exponent_pos hs hε).le
  have hbdN := hC N hN1
  rw [MeasureTheory.vinogradovCritical_def, ← vinogradovCount_eq_measureTheory s k X] at hbdN
  have hrpow :
      (N : ℝ) ^ ((2 * s : ℝ) - (k * (k + 1) / 2 : ℕ) + ε) ≤
        X ^ ((2 * s : ℝ) - (k * (k + 1) / 2 : ℕ) + ε) :=
    Real.rpow_le_rpow (Nat.cast_nonneg N) hNleX hexp_nn
  exact hbdN.trans (mul_le_mul_of_nonneg_left hrpow hCpos.le)

/-- Critical-exponent specialization of `CircleMethod.vinogradov_mean_value` at
`s = k * (k + 1) / 2`. -/
theorem vinogradov_mean_value_critical (k : ℕ) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ X : ℝ, 1 ≤ X →
      (vinogradovCount (k * (k + 1) / 2) k X : ℝ) ≤
        C * X ^ (((k * (k + 1) / 2 : ℕ) : ℝ) + ε) := by
  obtain ⟨C, hCpos, hC⟩ := vinogradov_mean_value (k * (k + 1) / 2) k hk le_rfl hε
  refine ⟨C, hCpos, fun X hX ↦ ?_⟩
  have heq : (2 * (k * (k + 1) / 2 : ℕ) : ℝ) - (k * (k + 1) / 2 : ℕ) + ε =
      ((k * (k + 1) / 2 : ℕ) : ℝ) + ε := by
    ring
  simpa only [heq] using hC X hX

/-- **Target-shifted Vinogradov mean value bound**: for `1 ≤ k`, `k * (k + 1) / 2 ≤ s`, and
`ε > 0`, there exists `C > 0` uniform over all `X ≥ 1` and all target shifts `h : Fin k → ℤ` such
that `(vinogradovCountWithTarget s k X h : ℝ) ≤ C * X ^ ((2 * s : ℝ) - (k * (k + 1) / 2 : ℕ) + ε)`.
-/
theorem vinogradovCountWithTarget_le_of_mean_value (s k : ℕ) (hk : 1 ≤ k)
    (hs : k * (k + 1) / 2 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ X : ℝ, 1 ≤ X → ∀ h : Fin k → ℤ,
      (vinogradovCountWithTarget s k X h : ℝ) ≤
        C * X ^ ((2 * s : ℝ) - (k * (k + 1) / 2 : ℕ) + ε) := by
  obtain ⟨C, hCpos, hC⟩ := vinogradov_mean_value s k hk hs hε
  refine ⟨C, hCpos, fun X hX h ↦ ?_⟩
  have hle : (vinogradovCountWithTarget s k X h : ℝ) ≤ (vinogradovCount s k X : ℝ) := by
    exact_mod_cast vinogradovCountWithTarget_le s k X h
  exact hle.trans (hC X hX)

/-- **Centered-interval Vinogradov mean value bound**: for `1 ≤ k`, `k * (k + 1) / 2 ≤ s`,
`C₀ > 0`, and `ε > 0`, there exists `C > 0` such that
`(vinogradovCenteredCount s k C₀ Y : ℝ) ≤ C * Y ^ ((2 * s : ℝ) - (k * (k + 1) / 2 : ℕ) + ε)`
for all `Y ≥ 1`. -/
theorem vinogradovCenteredCount_le_of_mean_value (s k : ℕ) (hk : 1 ≤ k)
    (hs : k * (k + 1) / 2 ≤ s) {C₀ ε : ℝ} (hC₀ : 0 < C₀) (hε : 0 < ε) :
    ∃ C > 0, ∀ Y : ℝ, 1 ≤ Y →
      (vinogradovCenteredCount s k C₀ Y : ℝ) ≤
        C * Y ^ ((2 * s : ℝ) - (k * (k + 1) / 2 : ℕ) + ε) := by
  obtain ⟨C₁, hC₁pos, hC₁⟩ := vinogradov_mean_value s k hk hs hε
  let e : ℝ := (2 * s : ℝ) - (k * (k + 1) / 2 : ℕ) + ε
  have he : 0 ≤ e := (supercritical_exponent_pos hs hε).le
  refine ⟨C₁ * (2 * C₀ + 1) ^ e, by positivity, fun Y hY ↦ ?_⟩
  have hX1 : 1 ≤ 2 * C₀ * Y + 1 := by nlinarith
  have hXle : 2 * C₀ * Y + 1 ≤ (2 * C₀ + 1) * Y := by nlinarith
  have hshift : (vinogradovCenteredCount s k C₀ Y : ℝ) ≤
      (vinogradovCount s k (2 * C₀ * Y + 1) : ℝ) := by
    exact_mod_cast vinogradovCenteredCount_le_of_nonneg s k hC₀.le (by linarith)
  have hbd := hshift.trans (hC₁ (2 * C₀ * Y + 1) hX1)
  have hrpow : (2 * C₀ * Y + 1) ^ e ≤ ((2 * C₀ + 1) * Y) ^ e :=
    Real.rpow_le_rpow (by linarith) hXle he
  calc (vinogradovCenteredCount s k C₀ Y : ℝ)
      ≤ C₁ * (2 * C₀ * Y + 1) ^ e := hbd
    _ ≤ C₁ * ((2 * C₀ + 1) * Y) ^ e := mul_le_mul_of_nonneg_left hrpow hC₁pos.le
    _ = C₁ * (2 * C₀ + 1) ^ e * Y ^ e := by
        rw [Real.mul_rpow (by positivity) (by linarith), mul_assoc]

end CircleMethod

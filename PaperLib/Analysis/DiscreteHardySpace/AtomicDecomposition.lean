/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.DiscreteHardySpace.Atoms

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Logic.Equiv.Nat
import PaperLib.Analysis.FunctionSpace.DiscreteHardySpace.AtomUniformBound
import PaperLib.Analysis.FunctionSpace.DiscreteHardySpace.FrequencySplit
import PaperLib.Analysis.FunctionSpace.DiscreteHardySpace.HighFreqAtoms
import PaperLib.Analysis.FunctionSpace.DiscreteHardySpace.WhitneyAtomic
import TauCeti.Analysis.MeanInequalities

/-!
# Atomic Decomposition of Discrete Hardy Spaces on `ℤ^n`

Formalization of the Boza–Carro atomic decomposition of real-variable discrete Hardy spaces
`H^p(ℤ^n)` (`0 < p ≤ 1`) on the integer lattice `ℤ^n` (`Fin n → ℤ`), together with `ℓ^r`, `ℓ^∞`,
`ℓ^1`, and pointwise convergence corollaries, and base-case and sharpness theorems, all proved
unconditionally under standard Lean foundational axioms:

1. **Boza–Carro atomic decomposition theorem**
   (`MeasureTheory.boza_carro_discrete_hardy_atomic_decomposition`): for `n ≥ 1` and `0 < p ≤ 1`,
   every `b ∈ H^p(ℤ^n)` decomposes as `b = ∑_{k = 0}^∞ λ_k a_k` in `H^p(ℤ^n)` with discrete
   `(p, ∞, d_p)`-atoms `a_k` and scalars `λ_k` obeying `∑' k, ‖λ_k‖ₑ ^ p ≤ C * ‖b‖_{H^p(ℤ^n)} ^ p`.
2. **Convergence corollaries**: `ℓ^r`, `ℓ^∞`, `ℓ^1`, and pointwise `HasSum` series convergence
   (`MeasureTheory.exists_atomic_decomp_tendsto_eLpNorm`,
   `MeasureTheory.exists_atomic_decomp_tendsto_eLpNorm_top`,
   `MeasureTheory.exists_atomic_decomp_hasSum_apply`).
3. **Uniform `H^1(ℤ^n)` atom inclusion**: every `(1, ∞, 0)`-atom on `ℤ^n` (`n ≥ 1`) satisfies
   `‖a‖_{H^1(ℤ^n)} ≤ A_n`, yielding `δ₀ - δ_{e₀} ∈ H^1(ℤ^n)`
   (`MeasureTheory.exists_discreteHardyEQuasinorm_one_le_of_isDiscreteAtom`,
   `MeasureTheory.memDiscreteHardy_one_of_isDiscreteAtom`,
   `MeasureTheory.memDiscreteHardy_one_dipole`,
   `MeasureTheory.exists_nonzero_memDiscreteHardy_one`).
4. **Dimension `n = 0` sharpness**: every atom on `ℤ^0` vanishes identically whereas
   `δ₀ ∈ H^p(ℤ^0)` is nonzero (`MeasureTheory.isDiscreteAtom_zero_dim_eq_zero`,
   `MeasureTheory.not_exists_atomic_pointwise_zero_dim`,
   `MeasureTheory.not_exists_atomic_decomp_zero_dim`).

## Main declarations

* `MeasureTheory.boza_carro_discrete_hardy_atomic_decomposition`.
* `MeasureTheory.exists_atomic_decomp_tendsto_eLpNorm`,
  `MeasureTheory.exists_atomic_decomp_tendsto_eLpNorm_top`,
  `MeasureTheory.IsDiscreteAtom.eLpNorm_one_le_one`,
  `MeasureTheory.exists_atomic_decomp_hasSum_apply`.
* `MeasureTheory.isDiscreteAtom_zero_radius_eq_zero`,
  `MeasureTheory.exists_discreteHardyEQuasinorm_one_le_of_isDiscreteAtom`,
  `MeasureTheory.memDiscreteHardy_one_of_isDiscreteAtom`,
  `MeasureTheory.memDiscreteHardy_one_dipole`, `MeasureTheory.exists_nonzero_memDiscreteHardy_one`.
* `MeasureTheory.isDiscreteAtom_zero_dim_eq_zero`,
  `MeasureTheory.not_exists_atomic_pointwise_zero_dim`,
  `MeasureTheory.not_exists_atomic_decomp_zero_dim`.

## References

* Pablo Rocha, *A note about the discrete Riesz potential on $\mathbb{Z}^n$*, arXiv:2407.15262
  (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace MeasureTheory

/-! ### 1. Boza–Carro Atomic Decomposition and Convergence Corollaries -/

section AtomicDecomposition

/-- Atomic decomposition of discrete Hardy spaces `H^p(ℤ^n)` (`n ≥ 1`, `0 < p ≤ 1`), due to
S. Boza and M. J. Carro (2002): there exists `C > 0` depending only on `n` and `p` such that
every `b ∈ H^p(ℤ^n)` decomposes as a series `∑ k, lam k • a k` of discrete `(p, ∞, d_p)`-atoms
`a k` centered at symmetric cubes `discreteSymmCube (k₀ k) (m k)` with scalar sequence `lam`
satisfying `∑' k, ‖lam k‖ₑ ^ p ≤ ENNReal.ofReal C * discreteHardyEQuasinorm p b ^ p` and
convergence in `discreteHardyEQuasinorm p`. -/
theorem boza_carro_discrete_hardy_atomic_decomposition {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    ∃ C > (0 : ℝ), ∀ b : (Fin n → ℤ) → ℂ, MemDiscreteHardy p b →
      ∃ (k₀ : ℕ → Fin n → ℤ) (m : ℕ → ℕ) (a : ℕ → (Fin n → ℤ) → ℂ) (lam : ℕ → ℂ),
        (∀ k : ℕ, IsDiscreteAtom p (k₀ k) (m k) (a k)) ∧
        (∑' k : ℕ, ‖lam k‖ₑ ^ p) ≤ ENNReal.ofReal C * discreteHardyEQuasinorm p b ^ p ∧
        Filter.Tendsto
          (fun N : ℕ ↦ discreteHardyEQuasinorm p (b - ∑ k ∈ Finset.range N, lam k • a k))
          Filter.atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 2 * (Nat.ceil (((n : ℝ) / p + 1) / 2) + 1) + 2 ≤ N := ⟨_, le_rfl⟩
  obtain ⟨C_hi, hC_hi, hHi⟩ := PaperLib.exists_highFreq_atomic_decomp (n := n) hp₀ hp₁
  obtain ⟨C_gm, hC_gm, hGM⟩ :=
    PaperLib.exists_tsum_discreteGrandMaximalENorm_rpow_le n hp₀ hp₁ N hN
  obtain ⟨C_lo, hC_lo, hLo⟩ := PaperLib.exists_whitney_atomic_decomp hn hp₀ hp₁ N
  refine ⟨C_hi + C_lo * C_gm, by positivity, fun b hb ↦ ?_⟩
  have hb_rpow_lt : discreteHardyEQuasinorm p b ^ p < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg hp₀.le hb.2.ne
  have hb_lp_lt : (∑' j : Fin n → ℤ, ‖b j‖ₑ ^ p) < ⊤ :=
    (PaperLib.tsum_enorm_rpow_le_hardy hp₀ b).trans_lt hb_rpow_lt
  obtain ⟨k₁, m₁, a₁, lam₁, hatom₁, hsum₁, hpt₁⟩ := hHi b hb_lp_lt
  have hgm_bd := hGM b hb
  have hgm_lt : (∑' j : Fin n → ℤ, PaperLib.discreteGrandMaximalENorm N (PaperLib.bLow b) j ^ p) <
      ⊤ :=
    hgm_bd.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb_rpow_lt)
  obtain ⟨k₂, m₂, a₂, lam₂, hatom₂, hsum₂, hpt₂⟩ := hLo (PaperLib.bLow b) hgm_lt
  obtain ⟨e⟩ : Nonempty (ℕ ≃ ℕ ⊕ ℕ) := ⟨Equiv.natSumNatEquivNat.symm⟩
  let k₀ : ℕ → Fin n → ℤ := fun r ↦ Sum.elim k₁ k₂ (e r)
  let m : ℕ → ℕ := fun r ↦ Sum.elim m₁ m₂ (e r)
  let a : ℕ → (Fin n → ℤ) → ℂ := fun r ↦ Sum.elim a₁ a₂ (e r)
  let lam : ℕ → ℂ := fun r ↦ Sum.elim lam₁ lam₂ (e r)
  have hatom : ∀ r : ℕ, IsDiscreteAtom p (k₀ r) (m r) (a r) := fun r ↦ by
    dsimp only [k₀, m, a]
    cases e r with
    | inl r₁ => exact hatom₁ r₁
    | inr r₂ => exact hatom₂ r₂
  have hsum : (∑' r : ℕ, ‖lam r‖ₑ ^ p) ≤
      ENNReal.ofReal (C_hi + C_lo * C_gm) * discreteHardyEQuasinorm p b ^ p := by
    have heq : (∑' r : ℕ, ‖lam r‖ₑ ^ p) =
        (∑' r₁ : ℕ, ‖lam₁ r₁‖ₑ ^ p) + ∑' r₂ : ℕ, ‖lam₂ r₂‖ₑ ^ p := by
      have h1 : (∑' r : ℕ, ‖lam r‖ₑ ^ p) = ∑' x : ℕ ⊕ ℕ, ‖Sum.elim lam₁ lam₂ x‖ₑ ^ p :=
        e.tsum_eq (fun x : ℕ ⊕ ℕ ↦ ‖Sum.elim lam₁ lam₂ x‖ₑ ^ p)
      rw [h1, Summable.tsum_sum (f := fun x : ℕ ⊕ ℕ ↦ ‖Sum.elim lam₁ lam₂ x‖ₑ ^ p)
        CompleteLattice.summable CompleteLattice.summable]
      rfl
    rw [heq]
    have h1 : (∑' r₁ : ℕ, ‖lam₁ r₁‖ₑ ^ p) ≤ ENNReal.ofReal C_hi * discreteHardyEQuasinorm p b ^ p :=
      hsum₁.trans (mul_le_mul_of_nonneg_left (PaperLib.tsum_enorm_rpow_le_hardy hp₀ b) bot_le)
    have h2 : (∑' r₂ : ℕ, ‖lam₂ r₂‖ₑ ^ p) ≤
        ENNReal.ofReal (C_lo * C_gm) * discreteHardyEQuasinorm p b ^ p :=
      hsum₂.trans ((mul_le_mul_of_nonneg_left hgm_bd bot_le).trans_eq (by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hC_lo.le]))
    calc
      (∑' r₁ : ℕ, ‖lam₁ r₁‖ₑ ^ p) + ∑' r₂ : ℕ, ‖lam₂ r₂‖ₑ ^ p
        ≤ ENNReal.ofReal C_hi * discreteHardyEQuasinorm p b ^ p +
            ENNReal.ofReal (C_lo * C_gm) * discreteHardyEQuasinorm p b ^ p := add_le_add h1 h2
      _ = ENNReal.ofReal (C_hi + C_lo * C_gm) * discreteHardyEQuasinorm p b ^ p := by
          rw [← add_mul, ← ENNReal.ofReal_add hC_hi.le (by positivity)]
  have hsum_lt : (∑' r : ℕ, ‖lam r‖ₑ ^ p) < ⊤ :=
    hsum.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb_rpow_lt)
  have hpt : ∀ j : Fin n → ℤ, HasSum (fun r : ℕ ↦ lam r * a r j) (b j) := fun j ↦ by
    have hsum_pair :
        HasSum (fun x : ℕ ⊕ ℕ ↦ Sum.elim lam₁ lam₂ x * Sum.elim a₁ a₂ x j)
          (PaperLib.bHigh b j + PaperLib.bLow b j) :=
      HasSum.sum (f := fun x : ℕ ⊕ ℕ ↦ Sum.elim lam₁ lam₂ x * Sum.elim a₁ a₂ x j)
        (hpt₁ j) (hpt₂ j)
    have hadd : PaperLib.bHigh b j + PaperLib.bLow b j = b j := by
      rw [PaperLib.bHigh_def, sub_add_cancel]
    rw [hadd] at hsum_pair
    exact e.hasSum_iff.mpr hsum_pair
  exact ⟨k₀, m, a, lam, hatom, hsum,
    PaperLib.tendsto_discreteHardyEQuasinorm_of_atomic_series hn hp₀ hp₁ hatom hsum_lt hpt⟩

/-- Atomic decomposition of `H^p(ℤ^n)` (`n ≥ 1`, `0 < p ≤ 1`) with partial-sum convergence in
`ℓ^r(ℤ^n)` for any finite exponent `r ≥ p`. -/
theorem exists_atomic_decomp_tendsto_eLpNorm {n : ℕ} (hn : 1 ≤ n)
    {p r : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) (hpr : p ≤ r) :
    ∃ C > (0 : ℝ), ∀ b : (Fin n → ℤ) → ℂ, MemDiscreteHardy p b →
      ∃ (k₀ : ℕ → Fin n → ℤ) (m : ℕ → ℕ) (a : ℕ → (Fin n → ℤ) → ℂ) (lam : ℕ → ℂ),
        (∀ k : ℕ, IsDiscreteAtom p (k₀ k) (m k) (a k)) ∧
        (∑' k : ℕ, ‖lam k‖ₑ ^ p) ≤ ENNReal.ofReal C * discreteHardyEQuasinorm p b ^ p ∧
        Filter.Tendsto
          (fun N : ℕ ↦ discreteHardyEQuasinorm p (b - ∑ k ∈ Finset.range N, lam k • a k))
          Filter.atTop (𝓝 0) ∧
        Filter.Tendsto
          (fun N : ℕ ↦
            eLpNorm (b - ∑ k ∈ Finset.range N, lam k • a k) (ENNReal.ofReal r) Measure.count)
          Filter.atTop (𝓝 0) := by
  obtain ⟨C, hC, hdecomp⟩ := boza_carro_discrete_hardy_atomic_decomposition hn hp₀ hp₁
  refine ⟨C, hC, fun b hb ↦ ?_⟩
  obtain ⟨k₀, m, a, lam, hatom, hsum, hconv⟩ := hdecomp b hb
  exact ⟨k₀, m, a, lam, hatom, hsum, hconv,
    tendsto_eLpNorm_of_tendsto_discreteHardyEQuasinorm hp₀ hpr hconv⟩

/-- Atomic decomposition of `H^p(ℤ^n)` (`n ≥ 1`, `0 < p ≤ 1`) with uniform `ℓ^∞(ℤ^n)` partial-sum
convergence. -/
theorem exists_atomic_decomp_tendsto_eLpNorm_top {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    ∃ C > (0 : ℝ), ∀ b : (Fin n → ℤ) → ℂ, MemDiscreteHardy p b →
      ∃ (k₀ : ℕ → Fin n → ℤ) (m : ℕ → ℕ) (a : ℕ → (Fin n → ℤ) → ℂ) (lam : ℕ → ℂ),
        (∀ k : ℕ, IsDiscreteAtom p (k₀ k) (m k) (a k)) ∧
        (∑' k : ℕ, ‖lam k‖ₑ ^ p) ≤ ENNReal.ofReal C * discreteHardyEQuasinorm p b ^ p ∧
        Filter.Tendsto
          (fun N : ℕ ↦ discreteHardyEQuasinorm p (b - ∑ k ∈ Finset.range N, lam k • a k))
          Filter.atTop (𝓝 0) ∧
        Filter.Tendsto
          (fun N : ℕ ↦ eLpNorm (b - ∑ k ∈ Finset.range N, lam k • a k) ⊤ Measure.count)
          Filter.atTop (𝓝 0) := by
  obtain ⟨C, hC, hdecomp⟩ := boza_carro_discrete_hardy_atomic_decomposition hn hp₀ hp₁
  refine ⟨C, hC, fun b hb ↦ ?_⟩
  obtain ⟨k₀, m, a, lam, hatom, hsum, hconv⟩ := hdecomp b hb
  exact ⟨k₀, m, a, lam, hatom, hsum, hconv,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv (fun _ ↦ bot_le)
      fun N ↦ eLpNorm_top_le_discreteHardyEQuasinorm hp₀ _⟩

private lemma sum_norm_le_one_of_isDiscreteAtom {n : ℕ} {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {k₀ : Fin n → ℤ} {m : ℕ} {a : (Fin n → ℤ) → ℂ} (ha : IsDiscreteAtom p k₀ m a) :
    ∑ j ∈ discreteSymmCube k₀ m, ‖a j‖ ≤ 1 := by
  have htsum := ha.tsum_norm_rpow_le zero_lt_one
  rw [tsum_eq_sum (s := discreteSymmCube k₀ m) fun j hj ↦ by
    simp [ha.eq_zero_of_notMem j hj]] at htsum
  simp only [Real.rpow_one] at htsum
  have hcard_one : (1 : ℝ) ≤ ((discreteSymmCube k₀ m).card : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (discreteSymmCube_nonempty k₀ m).card_pos
  exact htsum.trans
    (Real.rpow_le_one_of_one_le_of_nonpos hcard_one (sub_nonpos.mpr (one_le_one_div hp₀ hp₁)))

/-- Every discrete `(p, ∞, d_p)`-atom with `0 < p ≤ 1` has `ℓ¹(ℤ^n)` extended norm at most `1`. -/
theorem IsDiscreteAtom.eLpNorm_one_le_one {n : ℕ} {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {k₀ : Fin n → ℤ} {m : ℕ} {a : (Fin n → ℤ) → ℂ} (ha : IsDiscreteAtom p k₀ m a) :
    eLpNorm a 1 Measure.count ≤ 1 := by
  rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp, eLpNorm_ofReal_count_eq_tsum zero_lt_one]
  simp only [div_one, ENNReal.rpow_one]
  rw [tsum_eq_sum (s := discreteSymmCube k₀ m) fun j hj ↦ by simp [ha.eq_zero_of_notMem j hj]]
  calc
    ∑ j ∈ discreteSymmCube k₀ m, ‖a j‖ₑ
      = ENNReal.ofReal (∑ j ∈ discreteSymmCube k₀ m, ‖a j‖) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
        exact Finset.sum_congr rfl fun j _ ↦ (ofReal_norm (a j)).symm
    _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (sum_norm_le_one_of_isDiscreteAtom hp₀ hp₁ ha)

private lemma norm_le_one_of_isDiscreteAtom {n : ℕ} {p : ℝ} (hp₀ : 0 < p)
    {k₀ : Fin n → ℤ} {m : ℕ} {a : (Fin n → ℤ) → ℂ} (ha : IsDiscreteAtom p k₀ m a)
    (j : Fin n → ℤ) : ‖a j‖ ≤ 1 := by
  have hcard_one : (1 : ℝ) ≤ ((discreteSymmCube k₀ m).card : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (discreteSymmCube_nonempty k₀ m).card_pos
  exact (ha.norm_le j).trans
    (Real.rpow_le_one_of_one_le_of_nonpos hcard_one (neg_nonpos.mpr (one_div_nonneg.mpr hp₀.le)))

/-- Atomic decomposition of `H^p(ℤ^n)` (`n ≥ 1`, `0 < p ≤ 1`) with absolute `ℓ^1(ℕ)` scalar
summability `(∑' k, ‖lam k‖ₑ) ≤ (ENNReal.ofReal C) ^ (1 / p) * discreteHardyEQuasinorm p b`,
weighted `ℓ^1(ℤ^n)` series bound, and pointwise unconditionally convergent series representation
`HasSum (fun k ↦ lam k * a k j) (b j)` at every lattice site `j : Fin n → ℤ`. -/
theorem exists_atomic_decomp_hasSum_apply {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    ∃ C > (0 : ℝ), ∀ b : (Fin n → ℤ) → ℂ, MemDiscreteHardy p b →
      ∃ (k₀ : ℕ → Fin n → ℤ) (m : ℕ → ℕ) (a : ℕ → (Fin n → ℤ) → ℂ) (lam : ℕ → ℂ),
        (∀ k : ℕ, IsDiscreteAtom p (k₀ k) (m k) (a k)) ∧
        (∑' k : ℕ, ‖lam k‖ₑ ^ p) ≤ ENNReal.ofReal C * discreteHardyEQuasinorm p b ^ p ∧
        (∑' k : ℕ, ‖lam k‖ₑ * eLpNorm (a k) 1 Measure.count) ≤ ∑' k : ℕ, ‖lam k‖ₑ ∧
        (∑' k : ℕ, ‖lam k‖ₑ) ≤ (ENNReal.ofReal C) ^ (1 / p) * discreteHardyEQuasinorm p b ∧
        Summable (fun k : ℕ ↦ ‖lam k‖) ∧
        ∀ j : Fin n → ℤ, HasSum (fun k : ℕ ↦ lam k * a k j) (b j) := by
  obtain ⟨C, hC, hdecomp⟩ := boza_carro_discrete_hardy_atomic_decomposition hn hp₀ hp₁
  refine ⟨C, hC, fun b hb ↦ ?_⟩
  obtain ⟨k₀, m, a, lam, hatom, hsum, hconv⟩ := hdecomp b hb
  have hl1_atom : (∑' k : ℕ, ‖lam k‖ₑ * eLpNorm (a k) 1 Measure.count) ≤ ∑' k : ℕ, ‖lam k‖ₑ :=
    tsum_le_tsum fun k ↦ mul_le_of_le_one_right bot_le ((hatom k).eLpNorm_one_le_one hp₀ hp₁)
  have hl1_lam :
      (∑' k : ℕ, ‖lam k‖ₑ) ≤ (ENNReal.ofReal C) ^ (1 / p) * discreteHardyEQuasinorm p b := by
    have hemb := ENNReal.Lq_le_Lp_tsum (fun k : ℕ ↦ ‖lam k‖ₑ) hp₀ hp₁
    simp only [ENNReal.rpow_one, div_one] at hemb
    refine hemb.trans ((ENNReal.rpow_le_rpow hsum (one_div_nonneg.mpr hp₀.le)).trans_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp₀.le), ← ENNReal.rpow_mul,
      mul_one_div_cancel hp₀.ne', ENNReal.rpow_one]
  have hlt_top : (∑' k : ℕ, ‖lam k‖ₑ) < ⊤ :=
    hl1_lam.trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp₀.le) ENNReal.ofReal_ne_top) hb.2)
  have hsumm_lam : Summable (fun k : ℕ ↦ ‖lam k‖) := by
    refine summable_of_sum_le (c := (∑' k : ℕ, ‖lam k‖ₑ).toReal)
      (fun _ ↦ norm_nonneg _) fun s ↦ ?_
    have hs : ENNReal.ofReal (∑ k ∈ s, ‖lam k‖) ≤ ∑' k : ℕ, ‖lam k‖ₑ := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
      exact (Finset.sum_congr rfl fun k _ ↦ ofReal_norm (lam k)).trans_le (sum_le_tsum s)
    simpa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] using
      ENNReal.toReal_mono hlt_top.ne hs
  refine ⟨k₀, m, a, lam, hatom, hsum, hl1_atom, hl1_lam, hsumm_lam, fun j ↦ ?_⟩
  have hsumm_term : Summable (fun k : ℕ ↦ lam k * a k j) :=
    Summable.of_norm_bounded hsumm_lam fun k ↦ by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_le_one_of_isDiscreteAtom hp₀ (hatom k) j)
  have htend_b : Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, lam k * a k j)
      Filter.atTop (𝓝 (b j)) := by
    have heval : ∀ N : ℕ,
        (∑ k ∈ Finset.range N, lam k • a k) j = ∑ k ∈ Finset.range N, lam k * a k j :=
      fun N ↦ by simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simpa [heval] using tendsto_apply_of_tendsto_discreteHardyEQuasinorm hp₀ hconv j
  exact tendsto_nhds_unique hsumm_term.hasSum.tendsto_sum_nat htend_b ▸ hsumm_term.hasSum

end AtomicDecomposition

/-! ### 2. Uniform `H^1(ℤ^n)` Inclusion for `(1, ∞, 0)`-Atoms -/

section AtomInHardyOne

/-- Every discrete atom centered at a radius-`0` cube `discreteSymmCube k₀ 0 = {k₀}` vanishes
identically by its zero-sum condition. -/
theorem isDiscreteAtom_zero_radius_eq_zero {n : ℕ} {p : ℝ} (k₀ : Fin n → ℤ)
    {a : (Fin n → ℤ) → ℂ} (ha : IsDiscreteAtom p k₀ 0 a) : a = 0 := by
  ext j
  by_cases hj : j = k₀
  · subst hj
    have h0 := ha.sum_eq_zero
    rwa [discreteSymmCube_zero, Finset.sum_singleton] at h0
  · exact ha.eq_zero_of_notMem j (by simp [discreteSymmCube_zero, hj])

private lemma abs_neg_rpow_sub_le {u₀ q A B : ℝ} (hu₀ : 0 < u₀) (hq : 0 < q)
    (hA : u₀ ≤ A) (hB : u₀ ≤ B) :
    |A ^ (-q) - B ^ (-q)| ≤ q * u₀ ^ (-(q + 1)) * |A - B| := by
  wlog hle : A ≤ B generalizing A B
  · rw [abs_sub_comm (A ^ (-q)) (B ^ (-q)), abs_sub_comm A B]
    exact this hB hA (le_of_not_ge hle)
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  · have hderiv : ∀ x ∈ Icc A B,
        HasDerivAt (fun t : ℝ ↦ t ^ (-q)) ((-q) * x ^ (-q - 1)) x := fun x hx ↦
      Real.hasDerivAt_rpow_const (Or.inl (hu₀.trans_le (hA.trans hx.1)).ne')
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (-q))
      (fun t : ℝ ↦ (-q) * t ^ (-q - 1)) hlt
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      fun x hx ↦ hderiv x (Ioo_subset_Icc_self hx)
    have hBA_pos : 0 < B - A := sub_pos.mpr hlt
    have hdiff : B ^ (-q) - A ^ (-q) = (-q) * c ^ (-q - 1) * (B - A) :=
      ((eq_div_iff hBA_pos.ne').mp hc_eq).symm
    have hc_gt : u₀ < c := lt_of_le_of_lt hA hc_mem.1
    have hc_pow : c ^ (-(q + 1)) ≤ u₀ ^ (-(q + 1)) :=
      Real.rpow_le_rpow_of_nonpos hu₀ hc_gt.le (by linarith)
    have habs_AB : |A - B| = B - A := by rw [abs_sub_comm, abs_of_pos hBA_pos]
    calc
      |A ^ (-q) - B ^ (-q)| = |(-q) * c ^ (-q - 1) * (B - A)| := by
          rw [abs_sub_comm (A ^ (-q)) (B ^ (-q)), hdiff]
      _ = q * c ^ (-(q + 1)) * |A - B| := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos hq,
            abs_of_pos (Real.rpow_pos_of_pos (hu₀.trans hc_gt) _),
            abs_of_pos hBA_pos, habs_AB, show -q - 1 = -(q + 1) by ring]
      _ ≤ q * u₀ ^ (-(q + 1)) * |A - B| := by gcongr

private lemma abs_discretePoissonKernel_sub_le_farField {n m : ℕ} {t : ℝ} (ht : 0 < t)
    {k₀ i j : Fin n → ℤ} (hi : i ∈ discreteSymmCube k₀ m)
    (hj : 2 * √(n : ℝ) * (m : ℝ) < latticeNorm (j - k₀)) :
    |discretePoissonKernel n t (j - i) - discretePoissonKernel n t (j - k₀)| ≤
      (5 * ((n : ℝ) + 1) * √(n : ℝ) * (2 : ℝ) ^ n * discretePoissonConst n) * (m : ℝ) *
        latticeNorm (j - k₀) ^ (-((n : ℝ) + 1)) := by
  let y : ℝ := latticeNorm (j - k₀)
  let x : ℝ := latticeNorm (j - i)
  let d : ℝ := latticeNorm (i - k₀)
  have hd_le : d ≤ √(n : ℝ) * (m : ℝ) :=
    latticeNorm_le_sqrt_mul_of_forall_abs_le (Nat.cast_nonneg m) fun l ↦ by
      exact_mod_cast mem_discreteSymmCube_iff_abs.mp hi l
  have hy_pos : 0 < y := lt_of_le_of_lt (by positivity) hj
  have hy_le_xd : y ≤ x + d := by
    dsimp only [y, x, d]
    rw [show j - k₀ = (j - i) + (i - k₀) by abel]
    exact latticeNorm_add_le (j - i) (i - k₀)
  have hx_le_yd : x ≤ y + d := by
    dsimp only [y, x, d]
    rw [show j - i = (j - k₀) - (i - k₀) by abel]
    exact latticeNorm_sub_le (j - k₀) (i - k₀)
  have hx_pos : 0 < x := (half_pos hy_pos).trans (by linarith)
  have hjk_ne : j - k₀ ≠ 0 := latticeNorm_pos_iff.mp hy_pos
  have hji_ne : j - i ≠ 0 := latticeNorm_pos_iff.mp hx_pos
  have hsq_diff : |(t ^ 2 + x ^ 2) - (t ^ 2 + y ^ 2)| ≤ (5 / 2) * √(n : ℝ) * (m : ℝ) * y := by
    have habs_xy : |x - y| ≤ d := abs_le.mpr ⟨by linarith, by linarith⟩
    have hsum_xy : x + y ≤ (5 / 2) * y := by linarith
    have hxy_nonneg : 0 ≤ x + y := by positivity
    rw [show (t ^ 2 + x ^ 2) - (t ^ 2 + y ^ 2) = (x - y) * (x + y) by ring,
      abs_mul, abs_of_nonneg hxy_nonneg]
    exact (mul_le_mul (habs_xy.trans hd_le) hsum_xy hxy_nonneg (by positivity)).trans_eq (by ring)
  let q : ℝ := ((n : ℝ) + 1) / 2
  have hq_pos : 0 < q := by positivity
  let u₀ : ℝ := t ^ 2 + (y / 2) ^ 2
  have hu₀_pos : 0 < u₀ := by positivity
  have hmvt := abs_neg_rpow_sub_le hu₀_pos hq_pos
    (show u₀ ≤ t ^ 2 + x ^ 2 by dsimp only [u₀]; nlinarith)
    (show u₀ ≤ t ^ 2 + y ^ 2 by dsimp only [u₀]; nlinarith)
  have htu : t * u₀ ^ (-(q + 1)) ≤ (2 : ℝ) ^ (n + 2) * y ^ (-((n : ℝ) + 2)) := by
    have ht_le : t ≤ u₀ ^ ((1 : ℝ) / 2) := by
      rw [show t = (t ^ 2) ^ ((1 : ℝ) / 2) by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]; norm_num]
      exact Real.rpow_le_rpow (sq_nonneg t) (by dsimp only [u₀]; nlinarith) (by norm_num)
    have h1 : t * u₀ ^ (-(q + 1)) ≤ u₀ ^ (-(((n : ℝ) + 2) / 2)) :=
      (mul_le_mul_of_nonneg_right ht_le (by positivity)).trans_eq
        ((Real.rpow_add hu₀_pos _ _).symm.trans (by congr 1; dsimp only [q]; ring))
    have h2 : u₀ ^ (-(((n : ℝ) + 2) / 2)) ≤ ((y / 2) ^ 2) ^ (-(((n : ℝ) + 2) / 2)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by dsimp only [u₀]; nlinarith)
        (neg_nonpos.mpr (by positivity))
    have h3 : ((y / 2) ^ 2) ^ (-(((n : ℝ) + 2) / 2)) =
        (2 : ℝ) ^ (n + 2) * y ^ (-((n : ℝ) + 2)) := by
      rw [← Real.rpow_natCast (y / 2) 2, ← Real.rpow_mul (by positivity),
        show ((2 : ℕ) : ℝ) * (-(((n : ℝ) + 2) / 2)) = -((n : ℝ) + 2) by norm_num; ring,
        div_eq_mul_inv, Real.mul_rpow hy_pos.le (by norm_num),
        ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul (by norm_num),
        show (-1 : ℝ) * (-((n : ℝ) + 2)) = ((n + 2 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, mul_comm]
    exact h1.trans (h2.trans_eq h3)
  have hP_diff :
      discretePoissonKernel n t (j - i) - discretePoissonKernel n t (j - k₀) =
        discretePoissonConst n * t * ((t ^ 2 + x ^ 2) ^ (-q) - (t ^ 2 + y ^ 2) ^ (-q)) := by
    rw [discretePoissonKernel_def, discretePoissonKernel_def]
    simp only [hji_ne, hjk_ne, ↓reduceIte]
    change discretePoissonConst n * (t / (t ^ 2 + x ^ 2) ^ q) -
        discretePoissonConst n * (t / (t ^ 2 + y ^ 2) ^ q) = _
    rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity : 0 ≤ t ^ 2 + x ^ 2),
      div_eq_mul_inv, ← Real.rpow_neg (by positivity : 0 ≤ t ^ 2 + y ^ 2)]
    ring
  have hc_pos : 0 < discretePoissonConst n := discretePoissonConst_pos n
  rw [hP_diff, abs_mul, abs_of_pos (mul_pos hc_pos ht)]
  calc
    discretePoissonConst n * t * |(t ^ 2 + x ^ 2) ^ (-q) - (t ^ 2 + y ^ 2) ^ (-q)|
      ≤ discretePoissonConst n * q * (t * u₀ ^ (-(q + 1))) *
          |(t ^ 2 + x ^ 2) - (t ^ 2 + y ^ 2)| := by
        have hstep := mul_le_mul_of_nonneg_left hmvt (mul_pos hc_pos ht).le
        linarith
    _ ≤ discretePoissonConst n * q * ((2 : ℝ) ^ (n + 2) * y ^ (-((n : ℝ) + 2))) *
          ((5 / 2) * √(n : ℝ) * (m : ℝ) * y) :=
        mul_le_mul (mul_le_mul_of_nonneg_left htu (by positivity)) hsq_diff
          (abs_nonneg _) (by positivity)
    _ = (5 * ((n : ℝ) + 1) * √(n : ℝ) * (2 : ℝ) ^ n * discretePoissonConst n) * (m : ℝ) *
          y ^ (-((n : ℝ) + 1)) := by
        have hy_pow : y ^ (-((n : ℝ) + 2)) * y = y ^ (-((n : ℝ) + 1)) := by
          rw [← Real.rpow_add_one hy_pos.ne']; congr 1; ring
        dsimp only [q]
        rw [pow_add (2 : ℝ) n 2, show discretePoissonConst n * (((n : ℝ) + 1) / 2) *
            ((2 : ℝ) ^ n * 2 ^ 2 * y ^ (-((n : ℝ) + 2))) *
              (5 / 2 * √(n : ℝ) * (m : ℝ) * y) =
          (5 * ((n : ℝ) + 1) * √(n : ℝ) * (2 : ℝ) ^ n * discretePoissonConst n) * (m : ℝ) *
            (y ^ (-((n : ℝ) + 2)) * y) by ring, hy_pow]

private lemma sum_biUnion_ennreal_le {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℝ≥0∞) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (le_self_add.trans_eq
      (Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f))).trans
      (add_le_add le_rfl ih)

private abbrev dyadicCubeShell (n r R : ℕ) : Finset (Fin n → ℤ) :=
  discreteSymmCube (0 : Fin n → ℤ) (2 ^ (r + 1) * R) \ discreteSymmCube 0 (2 ^ r * R)

private lemma sdiff_discreteSymmCube_subset_shells {n : ℕ} (R : ℕ) :
    ∀ N : ℕ, discreteSymmCube (0 : Fin n → ℤ) (2 ^ N * R) \ discreteSymmCube 0 R ⊆
      (Finset.range N).biUnion (fun r ↦ dyadicCubeShell n r R)
  | 0 => by simp
  | N + 1 => fun k hk ↦ by
      rw [Finset.mem_sdiff] at hk
      by_cases hmid : k ∈ discreteSymmCube (0 : Fin n → ℤ) (2 ^ N * R)
      · obtain ⟨r, hr_mem, hr_shell⟩ := Finset.mem_biUnion.mp
          (sdiff_discreteSymmCube_subset_shells R N (Finset.mem_sdiff.mpr ⟨hmid, hk.2⟩))
        exact Finset.mem_biUnion.mpr
          ⟨r, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hr_mem)), hr_shell⟩
      · exact Finset.mem_biUnion.mpr ⟨N, Finset.mem_range.mpr (Nat.lt_succ_self N),
          Finset.mem_sdiff.mpr ⟨hk.1, hmid⟩⟩

private lemma sum_half_pow_le_two (N : ℕ) :
    ∑ r ∈ Finset.range N, ((1 / 2 : ℝ) ^ r) ≤ 2 := by
  have hident : ∑ r ∈ Finset.range N, ((1 / 2 : ℝ) ^ r) = 2 - 2 * (1 / 2 : ℝ) ^ N := by
    induction N with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  have hpos : 0 ≤ 2 * (1 / 2 : ℝ) ^ N := by positivity
  linarith

private lemma tsum_compl_discreteSymmCube_inv_rpow_le {n R : ℕ} (hR : 1 ≤ R) :
    (∑' k : Fin n → ℤ,
      if k ∉ discreteSymmCube (0 : Fin n → ℤ) R
      then ENNReal.ofReal (latticeNorm k ^ (-((n : ℝ) + 1))) else 0) ≤
        ENNReal.ofReal (2 * (5 : ℝ) ^ n / (R : ℝ)) := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ ?_
  let M : ℕ := F.sup (fun k ↦ Finset.univ.sup fun l : Fin n ↦ (k l).natAbs) + 1
  have hsub_cube : F.filter (fun k ↦ k ∉ discreteSymmCube (0 : Fin n → ℤ) R) ⊆
      discreteSymmCube (0 : Fin n → ℤ) (2 ^ M * R) \ discreteSymmCube 0 R := by
    intro k hk
    rw [Finset.mem_filter] at hk
    refine Finset.mem_sdiff.mpr ⟨mem_discreteSymmCube_iff_abs.mpr fun l ↦ ?_, hk.2⟩
    have hl_le : (k l).natAbs ≤ F.sup (fun x ↦ Finset.univ.sup fun i : Fin n ↦ (x i).natAbs) :=
      (Finset.le_sup (f := fun i : Fin n ↦ (k i).natAbs) (Finset.mem_univ l)).trans
        (Finset.le_sup (f := fun x ↦ Finset.univ.sup fun i : Fin n ↦ (x i).natAbs) hk.1)
    have hM_le : M ≤ 2 ^ M * R :=
      (Nat.lt_two_pow_self (n := M)).le.trans (Nat.le_mul_of_pos_right _ hR)
    simpa only [Pi.zero_apply, sub_zero, ← Int.natCast_natAbs] using
      (Int.ofNat_le.mpr (by omega : (k l).natAbs ≤ 2 ^ M * R))
  rw [← Finset.sum_filter]
  have hshell_bound : ∀ r : ℕ,
      (∑ k ∈ dyadicCubeShell n r R, ENNReal.ofReal (latticeNorm k ^ (-((n : ℝ) + 1)))) ≤
        ENNReal.ofReal (((5 : ℝ) ^ n / (R : ℝ)) * (1 / 2 : ℝ) ^ r) := by
    intro r
    let L : ℕ := 2 ^ r * R
    have hL_pos : 1 ≤ L := Nat.mul_pos (Nat.two_pow_pos r) hR
    have hL_real_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
    have hpt : ∀ k ∈ dyadicCubeShell n r R,
        ENNReal.ofReal (latticeNorm k ^ (-((n : ℝ) + 1))) ≤
          ENNReal.ofReal ((L : ℝ) ^ (-((n : ℝ) + 1))) := by
      intro k hk
      have hk_not : ¬ ∀ l : Fin n, |k l - 0| ≤ (L : ℤ) :=
        mt mem_discreteSymmCube_iff_abs.mpr (Finset.mem_sdiff.mp hk).2
      push Not at hk_not
      obtain ⟨l, hl⟩ := hk_not
      rw [sub_zero] at hl
      have hnorm_gt : (L : ℝ) < latticeNorm k :=
        (by exact_mod_cast hl : (L : ℝ) < |(k l : ℝ)|).trans_le (abs_coord_le_latticeNorm k l)
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_nonpos hL_real_pos hnorm_gt.le (neg_nonpos.mpr (by positivity)))
    have hcard : ((dyadicCubeShell n r R).card : ℝ) ≤ (5 : ℝ) ^ n * (L : ℝ) ^ n := by
      have h2L : 2 ^ (r + 1) * R = 2 * L := by simp [L, pow_succ', mul_assoc]
      have h1 : (dyadicCubeShell n r R).card ≤ (discreteSymmCube (0 : Fin n → ℤ) (2 * L)).card := by
        dsimp [dyadicCubeShell]; rw [h2L]; exact Finset.card_le_card Finset.sdiff_subset
      have h2 : (discreteSymmCube (0 : Fin n → ℤ) (2 * L)).card ≤ 5 ^ n * L ^ n := by
        rw [card_discreteSymmCube, ← mul_pow]
        exact Nat.pow_le_pow_left (by omega) n
      exact_mod_cast h1.trans h2
    calc
      (∑ k ∈ dyadicCubeShell n r R, ENNReal.ofReal (latticeNorm k ^ (-((n : ℝ) + 1))))
        ≤ ∑ _k ∈ dyadicCubeShell n r R, ENNReal.ofReal ((L : ℝ) ^ (-((n : ℝ) + 1))) :=
          Finset.sum_le_sum hpt
      _ ≤ ENNReal.ofReal (((5 : ℝ) ^ n * (L : ℝ) ^ n) * (L : ℝ) ^ (-((n : ℝ) + 1))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hL_real_pos.le _))
      _ = ENNReal.ofReal (((5 : ℝ) ^ n / (R : ℝ)) * (1 / 2 : ℝ) ^ r) := by
          congr 1
          have hL_pow : (L : ℝ) ^ n * (L : ℝ) ^ (-((n : ℝ) + 1)) = (L : ℝ)⁻¹ := by
            rw [← Real.rpow_natCast (L : ℝ) n, ← Real.rpow_add hL_real_pos,
              show (n : ℝ) + -((n : ℝ) + 1) = -1 by ring, Real.rpow_neg_one]
          rw [mul_assoc, hL_pow]
          simp only [L, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_inv, one_div, inv_pow]; ring
  calc
    (∑ k ∈ F.filter (fun k ↦ k ∉ discreteSymmCube (0 : Fin n → ℤ) R),
        ENNReal.ofReal (latticeNorm k ^ (-((n : ℝ) + 1))))
      ≤ ∑ r ∈ Finset.range M,
          ∑ k ∈ dyadicCubeShell n r R, ENNReal.ofReal (latticeNorm k ^ (-((n : ℝ) + 1))) :=
        (Finset.sum_le_sum_of_subset
          (hsub_cube.trans (sdiff_discreteSymmCube_subset_shells R M))).trans
          (sum_biUnion_ennreal_le _ _ _)
    _ ≤ ENNReal.ofReal (∑ r ∈ Finset.range M, ((5 : ℝ) ^ n / (R : ℝ)) * (1 / 2 : ℝ) ^ r) :=
        (Finset.sum_le_sum fun r _ ↦ hshell_bound r).trans_eq
          (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity).symm
    _ ≤ ENNReal.ofReal (2 * (5 : ℝ) ^ n / (R : ℝ)) := by
        refine ENNReal.ofReal_le_ofReal ?_; rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (sum_half_pow_le_two M) (by positivity)).trans_eq (by ring)

private lemma nearField_sum_discretePoissonMaximal_le {n s m : ℕ} {K : ℝ} (hK_pos : 0 < K)
    (hK : ∀ t : ℝ, 0 < t → ∑' j : Fin n → ℤ, discretePoissonKernel n t j ≤ K)
    {k₀ : Fin n → ℤ} {a : (Fin n → ℤ) → ℂ} (ha : IsDiscreteAtom 1 k₀ m a) :
    ∑ j ∈ discreteSymmCube k₀ (2 * s * m), discretePoissonMaximalENorm a j ≤
      ENNReal.ofReal ((2 * (s : ℝ) + 1) ^ n * K) := by
  let Q := discreteSymmCube k₀ m
  let Qtilde := discreteSymmCube k₀ (2 * s * m)
  have hQ_pos : (0 : ℝ) < (Q.card : ℝ) := by
    exact_mod_cast (discreteSymmCube_nonempty k₀ m).card_pos
  have hnear_pt : ∀ j ∈ Qtilde,
      discretePoissonMaximalENorm a j ≤ ENNReal.ofReal (K * (Q.card : ℝ)⁻¹) := by
    intro j _; rw [discretePoissonMaximalENorm_def]
    refine iSup_le fun ⟨t, ht⟩ ↦ ?_; rw [← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
    rw [discretePoissonConv_def, tsum_eq_sum (s := Q) fun i hi ↦ by
      simp [ha.eq_zero_of_notMem i hi]]
    have hsum_P : ∑ i ∈ Q, discretePoissonKernel n t (j - i) ≤ K :=
      (((summable_discretePoissonKernel n ht.le).comp_injective
        (Equiv.subLeft j).injective).sum_le_tsum Q
        fun _ _ ↦ discretePoissonKernel_nonneg n ht.le _).trans
        (((Equiv.subLeft j).tsum_eq (discretePoissonKernel n t)).trans_le (hK t ht))
    calc
      ‖∑ i ∈ Q, (discretePoissonKernel n t (j - i) : ℂ) * a i‖
        ≤ ∑ i ∈ Q, discretePoissonKernel n t (j - i) * ‖a i‖ := by
          refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (discretePoissonKernel_nonneg n ht.le _)]
      _ ≤ (∑ i ∈ Q, discretePoissonKernel n t (j - i)) * (Q.card : ℝ)⁻¹ := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (by simpa [Q, Real.rpow_neg_one] using ha.norm_le i)
            (discretePoissonKernel_nonneg n ht.le _)
      _ ≤ K * (Q.card : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hsum_P (inv_nonneg.mpr hQ_pos.le)
  have hcard_ratio : (Qtilde.card : ℝ) * (Q.card : ℝ)⁻¹ ≤ (2 * (s : ℝ) + 1) ^ n := by
    have hnat : Qtilde.card ≤ (2 * s + 1) ^ n * Q.card := by
      simp only [Qtilde, Q, card_discreteSymmCube, ← mul_pow]
      exact Nat.pow_le_pow_left (by nlinarith) n
    exact (div_le_iff₀ hQ_pos).mpr (by exact_mod_cast hnat)
  calc
    ∑ j ∈ Qtilde, discretePoissonMaximalENorm a j
      ≤ ∑ _j ∈ Qtilde, ENNReal.ofReal (K * (Q.card : ℝ)⁻¹) := Finset.sum_le_sum hnear_pt
    _ = ENNReal.ofReal (((Qtilde.card : ℝ) * (Q.card : ℝ)⁻¹) * K) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]; congr 1; ring
    _ ≤ ENNReal.ofReal ((2 * (s : ℝ) + 1) ^ n * K) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard_ratio hK_pos.le)

private lemma farField_tsum_discretePoissonMaximal_le {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {k₀ : Fin n → ℤ} {a : (Fin n → ℤ) → ℂ} (ha : IsDiscreteAtom 1 k₀ m a) :
    (∑' j : Fin n → ℤ, if j ∉ discreteSymmCube k₀ (2 * Nat.ceil √(n : ℝ) * m)
      then discretePoissonMaximalENorm a j else 0) ≤
        ENNReal.ofReal ((5 * ((n : ℝ) + 1) * √(n : ℝ) * (2 : ℝ) ^ n * discretePoissonConst n) *
          (5 : ℝ) ^ n) := by
  let s : ℕ := Nat.ceil √(n : ℝ)
  have hs_pos : 1 ≤ s := Nat.ceil_pos.mpr (zero_lt_one.trans_le
    (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)))
  have hsqrt_le_s : √(n : ℝ) ≤ (s : ℝ) := Nat.le_ceil _
  let R : ℕ := 2 * s * m
  have hR_pos : 1 ≤ R := Nat.mul_pos (Nat.mul_pos (by omega) hs_pos) hm
  let Q := discreteSymmCube k₀ m
  let Qtilde := discreteSymmCube k₀ R
  let C' : ℝ := 5 * ((n : ℝ) + 1) * √(n : ℝ) * (2 : ℝ) ^ n * discretePoissonConst n
  have hC'_nonneg : 0 ≤ C' := by
    have hc_pos : 0 < discretePoissonConst n := discretePoissonConst_pos n; positivity
  have hsum_a_norm : ∑ i ∈ Q, ‖a i‖ ≤ 1 := sum_norm_le_one_of_isDiscreteAtom zero_lt_one le_rfl ha
  have hfar_pt : ∀ j : Fin n → ℤ, j ∉ Qtilde → discretePoissonMaximalENorm a j ≤
      ENNReal.ofReal (C' * (m : ℝ) * latticeNorm (j - k₀) ^ (-((n : ℝ) + 1))) := by
    intro j hj
    have hj_norm : 2 * √(n : ℝ) * (m : ℝ) < latticeNorm (j - k₀) := by
      have hj_not : ¬ ∀ l : Fin n, |j l - k₀ l| ≤ (R : ℤ) :=
        mt mem_discreteSymmCube_iff_abs.mpr hj
      push Not at hj_not; obtain ⟨l, hl⟩ := hj_not
      have hl1 : (R : ℝ) + 1 ≤ |((j - k₀) l : ℝ)| := by
        simpa [Pi.sub_apply] using
          (Int.cast_le (R := ℝ)).mpr (by omega : (R : ℤ) + 1 ≤ |j l - k₀ l|)
      have hR_ge : 2 * √(n : ℝ) * (m : ℝ) ≤ (R : ℝ) := by
        simp only [R, Nat.cast_mul, Nat.cast_ofNat]; gcongr
      exact (hR_ge.trans_lt (lt_add_one (R : ℝ))).trans_le
        (hl1.trans (abs_coord_le_latticeNorm (j - k₀) l))
    rw [discretePoissonMaximalENorm_def]; refine iSup_le fun ⟨t, ht⟩ ↦ ?_
    rw [← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
    rw [discretePoissonConv_def, tsum_eq_sum (s := Q) fun i hi ↦ by
      simp [ha.eq_zero_of_notMem i hi]]
    have hzero : ∑ i ∈ Q, (discretePoissonKernel n t (j - k₀) : ℂ) * a i = 0 := by
      rw [← Finset.mul_sum, ha.sum_eq_zero, mul_zero]
    rw [← sub_zero (∑ i ∈ Q, (discretePoissonKernel n t (j - i) : ℂ) * a i), ← hzero,
      ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ ↦ show
        (discretePoissonKernel n t (j - i) : ℂ) * a i -
          (discretePoissonKernel n t (j - k₀) : ℂ) * a i =
        ((discretePoissonKernel n t (j - i) - discretePoissonKernel n t (j - k₀) : ℝ) : ℂ) * a i
        by push_cast; ring]
    calc
      ‖∑ i ∈ Q, ((discretePoissonKernel n t (j - i) -
          discretePoissonKernel n t (j - k₀) : ℝ) : ℂ) * a i‖
        ≤ ∑ i ∈ Q,
            |discretePoissonKernel n t (j - i) - discretePoissonKernel n t (j - k₀)| * ‖a i‖ := by
          refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (C' * (m : ℝ) * latticeNorm (j - k₀) ^ (-((n : ℝ) + 1))) * ∑ i ∈ Q, ‖a i‖ := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right
            (abs_discretePoissonKernel_sub_le_farField ht hi hj_norm) (norm_nonneg _)
      _ ≤ C' * (m : ℝ) * latticeNorm (j - k₀) ^ (-((n : ℝ) + 1)) :=
          mul_le_of_le_one_right (mul_nonneg (mul_nonneg hC'_nonneg (Nat.cast_nonneg m))
            (Real.rpow_nonneg (latticeNorm_nonneg _) _)) hsum_a_norm
  have h1 :
      (∑' j : Fin n → ℤ, if j ∉ Qtilde then discretePoissonMaximalENorm a j else 0) ≤
        ∑' j : Fin n → ℤ, if j ∉ Qtilde
          then ENNReal.ofReal (C' * (m : ℝ) * latticeNorm (j - k₀) ^ (-((n : ℝ) + 1))) else 0 :=
    tsum_le_tsum fun j ↦ by
      by_cases hj : j ∈ Qtilde
      · simp [hj]
      · simpa [hj] using hfar_pt j hj
  have hshift :
      (∑' j : Fin n → ℤ, if j ∉ Qtilde
        then ENNReal.ofReal (C' * (m : ℝ) * latticeNorm (j - k₀) ^ (-((n : ℝ) + 1))) else 0) =
      ENNReal.ofReal (C' * (m : ℝ)) *
        ∑' k : Fin n → ℤ, if k ∉ discreteSymmCube (0 : Fin n → ℤ) R
          then ENNReal.ofReal (latticeNorm k ^ (-((n : ℝ) + 1))) else 0 := by
    let g0 : (Fin n → ℤ) → ℝ≥0∞ := fun k ↦
      if k ∉ discreteSymmCube (0 : Fin n → ℤ) R
      then ENNReal.ofReal (latticeNorm k ^ (-((n : ℝ) + 1))) else 0
    rw [← (Equiv.subRight k₀).tsum_eq g0, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    have hmem_iff : j ∈ Qtilde ↔ j - k₀ ∈ discreteSymmCube (0 : Fin n → ℤ) R := by
      simp only [Qtilde, mem_discreteSymmCube_iff_abs, Pi.sub_apply, Pi.zero_apply, sub_zero]
    by_cases hj : j ∈ Qtilde
    · have hk : j - k₀ ∈ discreteSymmCube (0 : Fin n → ℤ) R := hmem_iff.mp hj
      simp only [g0, Equiv.subRight_apply, hj, hk, not_true_eq_false, ↓reduceIte, mul_zero]
    · have hk : j - k₀ ∉ discreteSymmCube (0 : Fin n → ℤ) R := mt hmem_iff.mpr hj
      simp only [g0, Equiv.subRight_apply, hj, hk, not_false_eq_true, ↓reduceIte]
      exact ENNReal.ofReal_mul (mul_nonneg hC'_nonneg (Nat.cast_nonneg m))
  refine h1.trans (hshift.trans_le ((mul_le_mul_of_nonneg_left
    (tsum_compl_discreteSymmCube_inv_rpow_le hR_pos) bot_le).trans ?_))
  rw [← ENNReal.ofReal_mul (mul_nonneg hC'_nonneg (Nat.cast_nonneg m))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
  have hdiv_le : 2 * (5 : ℝ) ^ n / (R : ℝ) ≤ (5 : ℝ) ^ n / (m : ℝ) := by
    have hsm : (m : ℝ) ≤ (s : ℝ) * (m : ℝ) := le_mul_of_one_le_left hm_real_pos.le hs_ge1
    rw [show (R : ℝ) = 2 * (s : ℝ) * (m : ℝ) by simp [R, mul_assoc],
      div_le_div_iff₀ (by positivity) hm_real_pos]
    have h5 : 0 ≤ (5 : ℝ) ^ n := by positivity
    nlinarith
  calc
    C' * (m : ℝ) * (2 * (5 : ℝ) ^ n / (R : ℝ))
      ≤ C' * (m : ℝ) * ((5 : ℝ) ^ n / (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hdiv_le (mul_nonneg hC'_nonneg hm_real_pos.le)
    _ = C' * (5 : ℝ) ^ n := by field_simp [hm_real_pos.ne']

/-- Uniform `H^1(ℤ^n)` quasinorm bound for discrete `(1, ∞, 0)`-atoms (`n ≥ 1`, proved under
standard Lean axioms): there exists a dimensional constant `A > 0` such that every discrete
`(1, ∞, 0)`-atom `a` on `ℤ^n` satisfies `discreteHardyEQuasinorm 1 a ≤ ENNReal.ofReal A`. -/
theorem exists_discreteHardyEQuasinorm_one_le_of_isDiscreteAtom {n : ℕ} (hn : 1 ≤ n) :
    ∃ A > (0 : ℝ), ∀ (k₀ : Fin n → ℤ) (m : ℕ) (a : (Fin n → ℤ) → ℂ),
      IsDiscreteAtom 1 k₀ m a → discreteHardyEQuasinorm 1 a ≤ ENNReal.ofReal A := by
  obtain ⟨K, hK_pos, hK⟩ := exists_tsum_discretePoissonKernel_le n
  let s : ℕ := Nat.ceil √(n : ℝ)
  let C' : ℝ := 5 * ((n : ℝ) + 1) * √(n : ℝ) * (2 : ℝ) ^ n * discretePoissonConst n
  have hC'_pos : 0 < C' := by
    have hc_pos : 0 < discretePoissonConst n := discretePoissonConst_pos n
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity
  let A : ℝ := 1 + (2 * (s : ℝ) + 1) ^ n * K + C' * (5 : ℝ) ^ n
  refine ⟨A, by positivity, fun k₀ m a ha ↦ ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rw [isDiscreteAtom_zero_radius_eq_zero k₀ ha, discreteHardyEQuasinorm_zero]; exact bot_le
  · let Qtilde := discreteSymmCube k₀ (2 * s * m)
    have hsplit : (∑' j : Fin n → ℤ, discretePoissonMaximalENorm a j) =
        (∑ j ∈ Qtilde, discretePoissonMaximalENorm a j) +
          ∑' j : Fin n → ℤ, if j ∉ Qtilde then discretePoissonMaximalENorm a j else 0 := by
      have hpt_eq : ∀ j : Fin n → ℤ, discretePoissonMaximalENorm a j =
          (if j ∈ Qtilde then discretePoissonMaximalENorm a j else 0) +
            (if j ∉ Qtilde then discretePoissonMaximalENorm a j else 0) := fun j ↦ by
        by_cases hj : j ∈ Qtilde <;> simp [hj]
      rw [tsum_congr hpt_eq, tsum_add, tsum_eq_sum (s := Qtilde) fun j hj ↦ by simp [hj]]
      exact congrArg (· + _) (Finset.sum_congr rfl fun j hj ↦ by simp [hj])
    have hl1_a : eLpNorm a (ENNReal.ofReal 1) Measure.count ≤ ENNReal.ofReal 1 := by
      simpa using ha.eLpNorm_one_le_one zero_lt_one le_rfl
    have hl1_max : eLpNorm (discretePoissonMaximalENorm a) (ENNReal.ofReal 1) Measure.count =
        ∑' j : Fin n → ℤ, discretePoissonMaximalENorm a j := by
      rw [eLpNorm_ofReal_count_eq_tsum zero_lt_one]; simp [eNorm_eq_self]
    rw [discreteHardyEQuasinorm_def, hl1_max, hsplit]
    refine (add_le_add hl1_a (add_le_add
      (nearField_sum_discretePoissonMaximal_le hK_pos hK ha)
      (farField_tsum_discretePoissonMaximal_le hn hm_pos ha))).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add zero_le_one (by positivity)]
    congr 1; dsimp only [A]; ring

/-- Every discrete `(1, ∞, 0)`-atom on `ℤ^n` (`n ≥ 1`) belongs to `H^1(ℤ^n)` (proved under
standard Lean axioms). -/
theorem memDiscreteHardy_one_of_isDiscreteAtom {n : ℕ} (hn : 1 ≤ n)
    {k₀ : Fin n → ℤ} {m : ℕ} {a : (Fin n → ℤ) → ℂ} (ha : IsDiscreteAtom 1 k₀ m a) :
    MemDiscreteHardy 1 a := by
  obtain ⟨A, _, hA⟩ := exists_discreteHardyEQuasinorm_one_le_of_isDiscreteAtom hn
  exact memDiscreteHardy_def.mpr ⟨zero_lt_one, (hA k₀ m a ha).trans_lt ENNReal.ofReal_lt_top⟩

/-- For every `n ≥ 1`, the lattice dipole `δ₀ - δ_{e₀}` (where `e₀ = Pi.single ⟨0, hn⟩ 1`) belongs
to `H^1(ℤ^n)` (proved under standard Lean axioms). -/
theorem memDiscreteHardy_one_dipole {n : ℕ} (hn : 1 ≤ n) :
    MemDiscreteHardy 1 (fun j : Fin n → ℤ ↦
      (if j = 0 then (1 : ℂ) else 0) -
        (if j = Pi.single (⟨0, hn⟩ : Fin n) 1 then (1 : ℂ) else 0)) := by
  let e0 : Fin n → ℤ := Pi.single ⟨0, hn⟩ 1
  have he0_ne : e0 ≠ 0 := fun h ↦ by simpa [e0] using congrArg (fun f : Fin n → ℤ ↦ f ⟨0, hn⟩) h
  have he0_mem : e0 ∈ discreteSymmCube (0 : Fin n → ℤ) 1 :=
    mem_discreteSymmCube_iff_abs.mpr fun l ↦ by by_cases hl : l = ⟨0, hn⟩ <;> simp [e0, hl]
  let w : ℝ := ((3 : ℝ) ^ n)⁻¹
  have hw_pos : 0 < w := by positivity
  let a : (Fin n → ℤ) → ℂ := fun j ↦
    if j = 0 then (w : ℂ) else if j = e0 then -(w : ℂ) else 0
  have ha : IsDiscreteAtom 1 0 1 a := by
    refine ⟨fun j hj ↦ ?_, fun j ↦ ?_, fun β hβ ↦ ?_⟩
    · have hn0 : j ≠ 0 := by rintro rfl; exact hj (self_mem_discreteSymmCube _ _)
      have hne0 : j ≠ e0 := by rintro rfl; exact hj he0_mem
      simp [a, hn0, hne0]
    · rw [← show w = ((discreteSymmCube (0 : Fin n → ℤ) 1).card : ℝ) ^ (-(1 / (1 : ℝ))) by
        simp [w, card_discreteSymmCube, Real.rpow_neg_one]]
      dsimp [a]
      split_ifs <;> simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw_pos, hw_pos.le]
    · have hord : discreteAtomOrder n 1 = 0 := by simp [discreteAtomOrder_def]
      have hβ0 : β = 0 := funext fun l ↦
        Finset.sum_eq_zero_iff.mp (by omega : ∑ i : Fin n, β i = 0) l (Finset.mem_univ l)
      subst hβ0; simp only [latticeMultiPow_zero_exp, one_mul]
      rw [← Finset.sum_subset (s₁ := {0, e0}) ?_ ?_, Finset.sum_pair he0_ne.symm]
      · simp [a, he0_ne]
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact self_mem_discreteSymmCube 0 1
        · exact (Finset.mem_singleton.mp hx') ▸ he0_mem
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj; simp [a, hj.1, hj.2]
  have hmem_a := (memDiscreteHardy_def.mp (memDiscreteHardy_one_of_isDiscreteAtom hn ha)).2
  refine memDiscreteHardy_def.mpr ⟨zero_lt_one, ?_⟩
  have hscale : (fun j : Fin n → ℤ ↦ (if j = 0 then (1 : ℂ) else 0) -
      (if j = e0 then (1 : ℂ) else 0)) = (((3 : ℂ) ^ n) • a) := by
    ext j; have h3w : ((3 : ℂ) ^ n) * (w : ℂ) = 1 := by simp [w]
    dsimp [a]
    by_cases hj0 : j = 0
    · subst hj0; simp [he0_ne.symm, h3w]
    · by_cases hje0 : j = e0
      · subst hje0; simp [he0_ne, h3w]
      · simp [hj0, hje0]
  rw [hscale, discreteHardyEQuasinorm_smul zero_lt_one]
  exact ENNReal.mul_lt_top eNorm_lt_top hmem_a

/-- Non-vacuity witness (`n ≥ 1`, proved under standard Lean axioms): `H^1(ℤ^n)` contains a
nonzero function. -/
theorem exists_nonzero_memDiscreteHardy_one {n : ℕ} (hn : 1 ≤ n) :
    ∃ b : (Fin n → ℤ) → ℂ, b ≠ 0 ∧ MemDiscreteHardy 1 b := by
  obtain ⟨a, hne, ha⟩ := exists_nonzero_isDiscreteAtom_one hn
  exact ⟨a, hne, memDiscreteHardy_one_of_isDiscreteAtom hn ha⟩

end AtomInHardyOne

/-! ### 3. Dimension `n = 0` Sharpness Counterexample -/

section ZeroDimSharpness

/-- In dimension `n = 0`, every discrete `(p, ∞, d_p)`-atom on `ℤ^0` vanishes identically because
every symmetric cube equals `{0}` and has total sum `0`. -/
theorem isDiscreteAtom_zero_dim_eq_zero {p : ℝ} (k₀ : Fin 0 → ℤ) (m : ℕ)
    {a : (Fin 0 → ℤ) → ℂ} (ha : IsDiscreteAtom p k₀ m a) : a = 0 := by
  have hcube : discreteSymmCube k₀ m = {k₀} := by
    ext j; simp only [Finset.mem_singleton, Subsingleton.elim j k₀]
    exact iff_of_true (self_mem_discreteSymmCube k₀ m) trivial
  have hsum := ha.sum_eq_zero
  rw [hcube, Finset.sum_singleton] at hsum
  ext j; simpa [Subsingleton.elim j k₀] using hsum

/-- Dimension `n = 0` pointwise sharpness counterexample (proved under standard Lean axioms): for
every `p > 0`, `δ₀ ∈ H^p(ℤ^0)` cannot be represented as the pointwise limit of partial sums of any
sequence of discrete `(p, ∞, d_p)`-atoms on `ℤ^0`. -/
theorem not_exists_atomic_pointwise_zero_dim {p : ℝ} (hp₀ : 0 < p) :
    ∃ b : (Fin 0 → ℤ) → ℂ, MemDiscreteHardy p b ∧
      ¬ ∃ (k₀ : ℕ → Fin 0 → ℤ) (m : ℕ → ℕ) (a : ℕ → (Fin 0 → ℤ) → ℂ) (lam : ℕ → ℂ),
        (∀ k : ℕ, IsDiscreteAtom p (k₀ k) (m k) (a k)) ∧
        Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, lam k * a k 0)
          Filter.atTop (𝓝 (b 0)) := by
  refine ⟨fun _ ↦ 1, memDiscreteHardy_zero_dim_single hp₀, ?_⟩
  rintro ⟨k₀, m, a, lam, hatom, htend⟩
  have hzero : ∀ N : ℕ, (∑ k ∈ Finset.range N, lam k * a k 0) = 0 := fun N ↦
    Finset.sum_eq_zero fun k _ ↦ by
      rw [isDiscreteAtom_zero_dim_eq_zero (k₀ k) (m k) (hatom k), Pi.zero_apply, mul_zero]
  simp_rw [hzero] at htend; exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds htend)

/-- Dimension `n = 0` sharpness counterexample (proved under standard Lean axioms): for `p > 0`,
`δ₀ ∈ H^p(ℤ^0)` admits no atomic decomposition converging in `discreteHardyEQuasinorm p`, showing
that `1 ≤ n` in `boza_carro_discrete_hardy_atomic_decomposition` is essential. -/
theorem not_exists_atomic_decomp_zero_dim {p : ℝ} (hp₀ : 0 < p) :
    ∃ b : (Fin 0 → ℤ) → ℂ, MemDiscreteHardy p b ∧
      ¬ ∃ (k₀ : ℕ → Fin 0 → ℤ) (m : ℕ → ℕ) (a : ℕ → (Fin 0 → ℤ) → ℂ) (lam : ℕ → ℂ),
        (∀ k : ℕ, IsDiscreteAtom p (k₀ k) (m k) (a k)) ∧
        Filter.Tendsto
          (fun N : ℕ ↦ discreteHardyEQuasinorm p (b - ∑ k ∈ Finset.range N, lam k • a k))
          Filter.atTop (𝓝 0) := by
  refine ⟨fun _ ↦ 1, memDiscreteHardy_zero_dim_single hp₀, fun ⟨k₀, m, a, lam, hatom, hconv⟩ ↦ ?_⟩
  have hpt := tendsto_apply_of_tendsto_discreteHardyEQuasinorm hp₀ hconv 0
  have hzero : ∀ N : ℕ, (∑ k ∈ Finset.range N, lam k • a k) 0 = 0 := fun N ↦ by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [isDiscreteAtom_zero_dim_eq_zero (k₀ k) (m k) (hatom k), Pi.zero_apply, mul_zero]
  simp_rw [hzero] at hpt; exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hpt)

end ZeroDimSharpness

end MeasureTheory

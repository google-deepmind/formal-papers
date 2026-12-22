/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Ultradifferentiable.Weight
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Komatsu Weight Sequence Calculus, Integral Representation, and Weight Matrices

This module extends the factorial-free weight-sequence calculus from
`PaperLib.Analysis.Ultradifferentiable.Weight` to general positive log-convex sequences
`M : ℕ → ℝ` without standing `M 0 = 1` or monotonicity normalization.

## Main declarations

* `Ultradifferentiable.IsPosWeightSeq`, `Ultradifferentiable.IsNormalizedWeight`,
  `Ultradifferentiable.IsLogConvexWeight`: positive, normalized (`1 = M 0 ≤ M 1`), and
  log-convex weight sequences, with bridges to `IsWeightSeq`.
* `Ultradifferentiable.WeightDom`, `Ultradifferentiable.WeightEquiv`: exponential-shift
  domination `M ⪯ N` and equivalence `M ≈ N` for general positive sequences.
* `Ultradifferentiable.exists_lc_tail_eq`: normalization-tail matching for proper log-convex
  sequences (`N j = M j` for large `j` with `IsWeightSeq N` and `IsProperWeight N`).
* `Ultradifferentiable.normAssocWeight`: normalized associated weight function
  `ω_M(t) = sup_{j ≥ 0} log (M 0 * t^j / M j)`.
* `Ultradifferentiable.normAssocWeight_eq_intervalIntegral`,
  `Ultradifferentiable.normAssocWeight_eq_intervalIntegral_quot`: Mandelbrojt–Komatsu integral
  representation `ω_M(t) = ∫ u in 0..t, Σ_M(u) / u = ∫ u in μ_1..t, Σ_M(u) / u`.
* `Ultradifferentiable.komatsu_weight_duality`: Komatsu reconstruction formula
  `M j = M 0 * sup_{t > 0} t^j / exp (ω_M(t))`.
* `Ultradifferentiable.bmtMatrixSeq`, `Ultradifferentiable.bmtLogPowerWeight`:
  Braun–Meise–Taylor associated weight matrices and exact closed forms for `(max 0 (log t)) ^ s`.

## Source correspondence

* Mandelbrojt (1952), Ch. I, 1.8.III; Komatsu (1973), (3.1), (3.11), Prop. 3.2.
* Braun–Meise–Taylor (1990); Rainer–Schindl (2014), Sect. 4–5.

## References

* Gerhard Schindl, *On equivalent reformulations of condition derivation closedness*,
  arXiv:2610.06868 (2026) (source licensed under CC BY 4.0).
-/

open Filter MeasureTheory Set Topology

namespace Ultradifferentiable

public section

/-! ### General positive and log-convex weight sequences -/

/-- A strictly positive weight sequence `M : ℕ → ℝ`. -/
def IsPosWeightSeq (M : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, 0 < M j

theorem isPosWeightSeq_def (M : ℕ → ℝ) :
    IsPosWeightSeq M = (∀ j : ℕ, 0 < M j) := by rw [IsPosWeightSeq]

@[simp, grind =]
theorem isPosWeightSeq_iff (M : ℕ → ℝ) :
    IsPosWeightSeq M ↔ ∀ j : ℕ, 0 < M j := Iff.rfl

/-- Normalization condition `1 = M 0 ≤ M 1` for a weight sequence. -/
def IsNormalizedWeight (M : ℕ → ℝ) : Prop :=
  M 0 = 1 ∧ M 0 ≤ M 1

theorem isNormalizedWeight_def (M : ℕ → ℝ) :
    IsNormalizedWeight M = (M 0 = 1 ∧ M 0 ≤ M 1) := by rw [IsNormalizedWeight]

@[simp, grind =]
theorem isNormalizedWeight_iff (M : ℕ → ℝ) :
    IsNormalizedWeight M ↔ M 0 = 1 ∧ M 0 ≤ M 1 := Iff.rfl

/-- A strictly positive, logarithmically convex weight sequence `M : ℕ → ℝ`
(`(M j) ^ 2 ≤ M (j - 1) * M (j + 1)` for all `j ≥ 1`), without assuming normalization. -/
def IsLogConvexWeight (M : ℕ → ℝ) : Prop :=
  (∀ j : ℕ, 0 < M j) ∧ ∀ j : ℕ, 1 ≤ j → (M j) ^ 2 ≤ M (j - 1) * M (j + 1)

theorem isLogConvexWeight_def (M : ℕ → ℝ) :
    IsLogConvexWeight M =
      ((∀ j : ℕ, 0 < M j) ∧ ∀ j : ℕ, 1 ≤ j → (M j) ^ 2 ≤ M (j - 1) * M (j + 1)) := by
  rw [IsLogConvexWeight]

@[simp, grind =]
theorem isLogConvexWeight_iff (M : ℕ → ℝ) :
    IsLogConvexWeight M ↔
      (∀ j : ℕ, 0 < M j) ∧ ∀ j : ℕ, 1 ≤ j → (M j) ^ 2 ≤ M (j - 1) * M (j + 1) := Iff.rfl

/-- Exponential-shift domination `M ⪯ N`: `∃ C ≥ 1, ∀ j, M j ≤ C ^ (j + 1) * N j`. -/
def WeightDom (M N : ℕ → ℝ) : Prop :=
  ∃ C ≥ (1 : ℝ), ∀ j : ℕ, M j ≤ C ^ (j + 1) * N j

theorem weightDom_def (M N : ℕ → ℝ) :
    WeightDom M N = (∃ C ≥ (1 : ℝ), ∀ j : ℕ, M j ≤ C ^ (j + 1) * N j) := by rw [WeightDom]

@[simp, grind =]
theorem weightDom_iff (M N : ℕ → ℝ) :
    WeightDom M N ↔ ∃ C ≥ (1 : ℝ), ∀ j : ℕ, M j ≤ C ^ (j + 1) * N j := Iff.rfl

/-- Exponential-shift equivalence `M ≈ N`: mutual domination `M ⪯ N` and `N ⪯ M`. -/
def WeightEquiv (M N : ℕ → ℝ) : Prop :=
  WeightDom M N ∧ WeightDom N M

theorem weightEquiv_def (M N : ℕ → ℝ) :
    WeightEquiv M N = (WeightDom M N ∧ WeightDom N M) := by rw [WeightEquiv]

@[simp, grind =]
theorem weightEquiv_iff (M N : ℕ → ℝ) :
    WeightEquiv M N ↔ WeightDom M N ∧ WeightDom N M := Iff.rfl

section LogConvexAPI

variable {M N P : ℕ → ℝ}

theorem IsLogConvexWeight.isPos (hM : IsLogConvexWeight M) : IsPosWeightSeq M := hM.1

theorem IsLogConvexWeight.pos (hM : IsLogConvexWeight M) (j : ℕ) : 0 < M j := hM.1 j

theorem IsLogConvexWeight.ne_zero (hM : IsLogConvexWeight M) (j : ℕ) : M j ≠ 0 :=
  ne_of_gt (hM.pos j)

theorem IsLogConvexWeight.logConvex (hM : IsLogConvexWeight M) {j : ℕ} (hj : 1 ≤ j) :
    (M j) ^ 2 ≤ M (j - 1) * M (j + 1) := hM.2 j hj

theorem IsWeightSeq.toIsLogConvexWeight (hM : IsWeightSeq M) : IsLogConvexWeight M :=
  ⟨hM.pos, fun _ hk ↦ hM.logConvex hk⟩

theorem weightQuot_zero_of_pos (hpos : ∀ j, 0 < M j) : weightQuot M 0 = 1 := by
  rw [weightQuot_def]; simp [(hpos 0).ne']

theorem weightQuot_pos_of_pos (hpos : ∀ j, 0 < M j) (k : ℕ) : 0 < weightQuot M k := by
  rw [weightQuot_def]; exact div_pos (hpos k) (hpos (k - 1))

theorem IsLogConvexWeight.weightQuot_pos (hM : IsLogConvexWeight M) (k : ℕ) :
    0 < weightQuot M k := weightQuot_pos_of_pos hM.pos k

theorem IsLogConvexWeight.weightQuot_mono (hM : IsLogConvexWeight M) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) : weightQuot M i ≤ weightQuot M j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    refine ih.trans ?_
    rw [weightQuot_def, weightQuot_succ, div_le_div_iff₀ (hM.pos (m - 1)) (hM.pos m)]
    simpa [sq, mul_comm] using hM.logConvex (hi.trans hm)

theorem prod_weightQuot_of_pos (hpos : ∀ j, 0 < M j) (k : ℕ) :
    M 0 * ∏ i ∈ Finset.Icc 1 k, weightQuot M i = M k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by ext i; simp; omega,
      Finset.prod_insert (by simp), mul_left_comm, ih, weightQuot_succ,
      div_mul_cancel₀ _ (hpos n).ne']

theorem IsLogConvexWeight.prod_weightQuot (hM : IsLogConvexWeight M) (k : ℕ) :
    M 0 * ∏ i ∈ Finset.Icc 1 k, weightQuot M i = M k :=
  prod_weightQuot_of_pos hM.pos k

theorem IsLogConvexWeight.div_eq_prod_weightQuot (hM : IsLogConvexWeight M) {a b : ℕ}
    (hab : a ≤ b) : M b / M a = ∏ i ∈ Finset.Icc (a + 1) b, weightQuot M i := by
  have h1 := hM.prod_weightQuot b
  have h2 := hM.prod_weightQuot a
  rw [show Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Icc (a + 1) b by ext i; simp; omega,
    Finset.prod_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by simp at h1 h2; omega)] at h1
  rw [← h1, ← mul_assoc, h2, mul_div_cancel_left₀ _ (hM.ne_zero a)]

theorem IsLogConvexWeight.div_zero_isLogConvexWeight (hM : IsLogConvexWeight M) :
    IsLogConvexWeight (fun j ↦ M j / M 0) := by
  refine ⟨fun j ↦ div_pos (hM.pos j) (hM.pos 0), fun j hj ↦ ?_⟩
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (hM.logConvex hj) (sq_nonneg (M 0))

theorem weightQuot_div_zero (hpos : ∀ j, 0 < M j) (k : ℕ) :
    weightQuot (fun j ↦ M j / M 0) k = weightQuot M k := by
  rw [weightQuot_def, weightQuot_def, div_div_div_cancel_right₀ (hpos 0).ne']

theorem IsLogConvexWeight.toIsWeightSeq (hM : IsLogConvexWeight M)
    (hnorm : IsNormalizedWeight M) : IsWeightSeq M := by
  refine ⟨hnorm.1, ?_, fun k hk ↦ hM.logConvex hk⟩
  have hq1 : 1 ≤ weightQuot M 1 := by
    rw [weightQuot_succ, one_le_div (hM.pos 0)]; exact hnorm.2
  have hq : ∀ k ≥ 1, 1 ≤ weightQuot M k := fun k hk ↦
    hq1.trans (hM.weightQuot_mono le_rfl hk)
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    refine ih.trans ?_
    have hstep : M m ≤ M (m + 1) := by
      have := hq (m + 1) (Nat.succ_pos m)
      rwa [weightQuot_succ, one_le_div (hM.pos m)] at this
    exact hstep

theorem IsLogConvexWeight.exists_rpow_pos_lower (hM : IsLogConvexWeight M) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ j : ℕ, 1 ≤ j → ε ≤ (M j) ^ ((j : ℝ)⁻¹) := by
  let c : ℝ := min (M 0) 1 * weightQuot M 1
  have hc : 0 < c := mul_pos (lt_min (hM.pos 0) zero_lt_one) (hM.weightQuot_pos 1)
  refine ⟨c, hc, fun j hj ↦ ?_⟩
  have hj0 : (j : ℝ) ≠ 0 := by positivity
  have hprod : (weightQuot M 1) ^ j ≤ ∏ i ∈ Finset.Icc 1 j, weightQuot M i := by
    calc (weightQuot M 1) ^ j
        = ∏ _i ∈ Finset.Icc 1 j, weightQuot M 1 := by
          rw [Finset.prod_const, Nat.card_Icc]; simp
      _ ≤ ∏ i ∈ Finset.Icc 1 j, weightQuot M i :=
          Finset.prod_le_prod₀ (fun _ _ ↦ (hM.weightQuot_pos 1).le)
            fun i hi ↦ hM.weightQuot_mono le_rfl (Finset.mem_Icc.mp hi).1
  have hM0_pow : (min (M 0) 1) ^ j ≤ M 0 := by
    calc (min (M 0) 1) ^ j ≤ min (M 0) 1 :=
          pow_le_of_le_one (lt_min (hM.pos 0) zero_lt_one).le (min_le_right _ _) (by omega)
      _ ≤ M 0 := min_le_left _ _
  have hpow : c ^ j ≤ M j := by
    rw [mul_pow, ← hM.prod_weightQuot j]
    exact mul_le_mul hM0_pow hprod (pow_nonneg (hM.weightQuot_pos 1).le j) (hM.pos 0).le
  exact (Real.rpow_le_rpow (pow_nonneg hc.le j) hpow (by positivity)).trans_eq' (by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le, mul_inv_cancel₀ hj0, Real.rpow_one])

theorem isProperWeight_div_zero_iff (hpos : ∀ j, 0 < M j) :
    IsProperWeight (fun j ↦ M j / M 0) ↔ IsProperWeight M := by
  have h0 : Tendsto (fun j : ℕ ↦ ((j : ℝ)⁻¹ : ℝ)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun j : ℕ ↦ (M 0) ^ ((j : ℝ)⁻¹)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.rpow_zero] using
      (Real.continuousAt_const_rpow (hpos 0).ne').tendsto.comp h0
  have hmul : (fun j : ℕ ↦ (M j / M 0) ^ ((j : ℝ)⁻¹)) =ᶠ[atTop]
      (fun j : ℕ ↦ (M 0)⁻¹ ^ ((j : ℝ)⁻¹) * (M j) ^ ((j : ℝ)⁻¹)) := by
    filter_upwards [eventually_ge_atTop 1] with j _
    rw [div_eq_mul_inv, mul_comm, Real.mul_rpow (inv_pos.mpr (hpos 0)).le (hpos j).le]
  have hinv' : Tendsto (fun j : ℕ ↦ (M 0)⁻¹ ^ ((j : ℝ)⁻¹)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.rpow_zero] using
      (Real.continuousAt_const_rpow (inv_pos.mpr (hpos 0)).ne').tendsto.comp h0
  constructor
  · intro hp
    have h1 := hp.congr' hmul
    have h2 : Tendsto (fun j : ℕ ↦ (M 0) ^ ((j : ℝ)⁻¹) *
        ((M 0)⁻¹ ^ ((j : ℝ)⁻¹) * (M j) ^ ((j : ℝ)⁻¹))) atTop atTop :=
      Tendsto.pos_mul_atTop zero_lt_one hinv h1
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with j _
    rw [← mul_assoc, ← Real.mul_rpow (hpos 0).le (inv_pos.mpr (hpos 0)).le,
      mul_inv_cancel₀ (hpos 0).ne', Real.one_rpow, one_mul]
  · intro hp
    exact (Tendsto.pos_mul_atTop zero_lt_one hinv' hp).congr' hmul.symm

theorem IsLogConvexWeight.isProperWeight_iff_tendsto_weightQuot (hM : IsLogConvexWeight M) :
    IsProperWeight M ↔ Tendsto (weightQuot M) atTop atTop := by
  let M' := fun j ↦ M j / M 0
  have hM' : IsLogConvexWeight M' := hM.div_zero_isLogConvexWeight
  have hq : weightQuot M' = weightQuot M := by
    ext k; exact weightQuot_div_zero hM.pos k
  rw [← isProperWeight_div_zero_iff hM.pos, ← hq]
  constructor
  · intro hp
    rw [isProperWeight_iff, tendsto_atTop_atTop] at hp
    rw [tendsto_atTop_atTop]
    intro b
    rcases hp b with ⟨K, hK⟩
    refine ⟨K + 1, fun k hk ↦ (hK k (by omega)).trans ?_⟩
    have hk1 : 1 ≤ k := by omega
    have hprod : M' k ≤ (weightQuot M' k) ^ k := by
      have := hM'.prod_weightQuot k
      have hM'0 : M' 0 = 1 := div_self (hM.ne_zero 0)
      rw [hM'0, one_mul] at this
      rw [← this]
      calc ∏ i ∈ Finset.Icc 1 k, weightQuot M' i
          ≤ ∏ _i ∈ Finset.Icc 1 k, weightQuot M' k :=
            Finset.prod_le_prod₀ (fun i _ ↦ (hM'.weightQuot_pos i).le)
              fun i hi ↦ hM'.weightQuot_mono (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
        _ = (weightQuot M' k) ^ k := by rw [Finset.prod_const, Nat.card_Icc]; simp
    exact (Real.rpow_le_rpow (hM'.pos k).le hprod (by positivity)).trans_eq (by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hM'.weightQuot_pos k).le,
        mul_inv_cancel₀ (by positivity : (k : ℝ) ≠ 0), Real.rpow_one])
  · intro hq_tend
    rw [isProperWeight_iff, tendsto_atTop_atTop]
    rw [tendsto_atTop_atTop] at hq_tend
    intro b
    let B : ℝ := max b 2
    have hB1 : 1 < B := lt_of_lt_of_le (by norm_num) (le_max_right b 2)
    have hB0 : 0 ≤ B := by positivity
    rcases hq_tend (B ^ 2) with ⟨K, hK⟩
    let K₀ := max K 1
    rcases (tendsto_pow_atTop_atTop_of_one_lt hB1).eventually_ge_atTop (M' K₀)⁻¹ |>.exists with
      ⟨m, hm⟩
    refine ⟨max (2 * K₀ + m) 1, fun k hk ↦ (le_max_left b 2).trans ?_⟩
    have hk1 : 1 ≤ k := (le_max_right _ _).trans hk
    have hkK : 2 * K₀ + m ≤ k := (le_max_left _ _).trans hk
    have hK₀_le : K₀ ≤ k := by omega
    have hdiv := hM'.div_eq_prod_weightQuot hK₀_le
    have htail : (B ^ 2) ^ (k - K₀) ≤ M' k / M' K₀ := by
      rw [hdiv]
      calc (B ^ 2) ^ (k - K₀)
          = ∏ _i ∈ Finset.Icc (K₀ + 1) k, B ^ 2 := by
            rw [Finset.prod_const, Nat.card_Icc, show k + 1 - (K₀ + 1) = k - K₀ by omega]
        _ ≤ ∏ i ∈ Finset.Icc (K₀ + 1) k, weightQuot M' i :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦
              hK i (by have := (Finset.mem_Icc.mp hi).1; omega)
    have hprod_ge : M' K₀ * (B ^ 2) ^ (k - K₀) ≤ M' k :=
      (mul_le_mul_of_nonneg_left htail (hM'.pos K₀).le).trans_eq
        (mul_div_cancel₀ _ (hM'.ne_zero K₀))
    have hexp : m + k ≤ 2 * (k - K₀) := by omega
    have hpow_ge : B ^ (m + k) ≤ (B ^ 2) ^ (k - K₀) := by
      rw [← pow_mul]; exact pow_le_pow_right₀ hB1.le hexp
    have hm' : 1 ≤ M' K₀ * B ^ m := by
      rw [mul_comm, ← div_le_iff₀ (hM'.pos K₀), one_div]; exact hm
    have hBk : B ^ k ≤ M' k := by
      calc B ^ k = 1 * B ^ k := (one_mul _).symm
        _ ≤ (M' K₀ * B ^ m) * B ^ k := mul_le_mul_of_nonneg_right hm' (pow_nonneg hB0 k)
        _ = M' K₀ * B ^ (m + k) := by rw [pow_add]; ring
        _ ≤ M' K₀ * (B ^ 2) ^ (k - K₀) := mul_le_mul_of_nonneg_left hpow_ge (hM'.pos K₀).le
        _ ≤ M' k := hprod_ge
    exact (Real.rpow_le_rpow (pow_nonneg hB0 k) hBk (by positivity)).trans_eq' (by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hB0,
        mul_inv_cancel₀ (Nat.cast_pos.mpr hk1).ne', Real.rpow_one])

theorem WeightDom.refl (M : ℕ → ℝ) : WeightDom M M :=
  ⟨1, le_rfl, fun j ↦ by simp⟩

theorem WeightDom.trans (h1 : WeightDom M N) (h2 : WeightDom N P) : WeightDom M P := by
  rcases h1 with ⟨C₁, hC₁, h1⟩; rcases h2 with ⟨C₂, hC₂, h2⟩
  refine ⟨C₁ * C₂, by nlinarith, fun j ↦ (h1 j).trans ?_⟩
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h2 j) (by positivity)

theorem WeightEquiv.refl (M : ℕ → ℝ) : WeightEquiv M M :=
  ⟨WeightDom.refl M, WeightDom.refl M⟩

theorem WeightEquiv.symm (h : WeightEquiv M N) : WeightEquiv N M := ⟨h.2, h.1⟩

theorem WeightEquiv.trans (h1 : WeightEquiv M N) (h2 : WeightEquiv N P) : WeightEquiv M P :=
  ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

theorem expEquiv_imp_weightEquiv {M N : ℕ → ℝ} (hpos : ∀ j, 0 ≤ M j) (hNpos : ∀ j, 0 ≤ N j)
    (h : ExpEquiv M N) : WeightEquiv M N := by
  rcases h with ⟨C, hC1, hC⟩
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  refine ⟨⟨C, hC1, fun j ↦ ?_⟩, ⟨C, hC1, fun j ↦ ?_⟩⟩
  · have h1 := mul_le_mul_of_nonneg_left (hC j).1 (pow_nonneg hC0.le j)
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hC0.ne', one_pow, one_mul] at h1
    exact h1.trans ((le_mul_of_one_le_right
      (mul_nonneg (by positivity) (hNpos j)) hC1).trans_eq (by rw [pow_succ]; ring))
  · exact (hC j).2.trans (by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (pow_nonneg hC0.le j) hC1) (hpos j))

theorem WeightDom.isProperWeight (hMN : WeightDom M N) (hMpos : ∀ j, 0 < M j)
    (hp : IsProperWeight M) : IsProperWeight N := by
  rcases hMN with ⟨C, hC1, hC⟩
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  have hNpos : ∀ j, 0 < N j := fun j ↦ by
    have := hC j; have := hMpos j
    by_contra hle; push Not at hle
    have hneg : C ^ (j + 1) * N j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    linarith
  rw [isProperWeight_iff, tendsto_atTop_atTop] at hp ⊢
  intro b
  rcases hp (b * C ^ 2) with ⟨K, hK⟩
  refine ⟨max K 1, fun j hj ↦ ?_⟩
  have hj1 : 1 ≤ j := (le_max_right _ _).trans hj
  have hjK : K ≤ j := (le_max_left _ _).trans hj
  have hle : M j ≤ (C ^ 2) ^ j * N j := by
    refine (hC j).trans (mul_le_mul_of_nonneg_right ?_ (hNpos j).le)
    rw [← pow_mul]; exact pow_le_pow_right₀ hC1 (by omega)
  have hrp : (M j) ^ ((j : ℝ)⁻¹) ≤ C ^ 2 * (N j) ^ ((j : ℝ)⁻¹) := by
    have hj0 : (j : ℝ) ≠ 0 := by positivity
    calc (M j) ^ ((j : ℝ)⁻¹)
        ≤ ((C ^ 2) ^ j * N j) ^ ((j : ℝ)⁻¹) :=
          Real.rpow_le_rpow (hMpos j).le hle (by positivity)
      _ = ((C ^ 2) ^ j) ^ ((j : ℝ)⁻¹) * (N j) ^ ((j : ℝ)⁻¹) :=
          Real.mul_rpow (by positivity) (hNpos j).le
      _ = C ^ 2 * (N j) ^ ((j : ℝ)⁻¹) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            mul_inv_cancel₀ hj0, Real.rpow_one]
  have h1 := (hK j hjK).trans hrp
  have hC2 : 0 < C ^ 2 := by positivity
  rw [mul_comm b (C ^ 2)] at h1
  exact le_of_mul_le_mul_left h1 hC2

theorem WeightEquiv.isProperWeight_iff (hMN : WeightEquiv M N) (hMpos : ∀ j, 0 < M j)
    (hNpos : ∀ j, 0 < N j) : IsProperWeight M ↔ IsProperWeight N :=
  ⟨fun h ↦ hMN.1.isProperWeight hMpos h, fun h ↦ hMN.2.isProperWeight hNpos h⟩

theorem WeightEquiv.isDiffStable_iff (hMN : WeightEquiv M N) (hMpos : ∀ j, 0 ≤ M j)
    (hNpos : ∀ j, 0 ≤ N j) : IsDiffStable M ↔ IsDiffStable N := by
  suffices h : ∀ A B : ℕ → ℝ, WeightEquiv A B → (∀ j, 0 ≤ A j) → (∀ j, 0 ≤ B j) →
      IsDiffStable A → IsDiffStable B from
    ⟨h M N hMN hMpos hNpos, h N M hMN.symm hNpos hMpos⟩
  rintro A B ⟨⟨C₁, hC₁, hAB⟩, ⟨C₂, hC₂, hBA⟩⟩ hApos hBpos ⟨D, hD1, hD⟩
  let C : ℝ := max C₁ C₂
  have hC1 : 1 ≤ C := le_max_of_le_left hC₁
  refine ⟨C ^ 3 * D, by nlinarith [one_le_pow₀ hC1 (n := 3)], fun j ↦ ?_⟩
  have hBA' : B (j + 1) ≤ C ^ (j + 2) * A (j + 1) :=
    (hBA (j + 1)).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _) (hApos (j + 1)))
  have hAB' : A j ≤ C ^ (j + 1) * B j :=
    (hAB j).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (le_max_left _ _) _) (hBpos j))
  have hCpow : C ^ (2 * j + 3) ≤ (C ^ 3) ^ (j + 1) := by
    rw [← pow_mul]; exact pow_le_pow_right₀ hC1 (by omega)
  calc B (j + 1) ≤ C ^ (j + 2) * A (j + 1) := hBA'
    _ ≤ C ^ (j + 2) * (D ^ (j + 1) * A j) :=
        mul_le_mul_of_nonneg_left (hD j) (by positivity)
    _ ≤ C ^ (j + 2) * (D ^ (j + 1) * (C ^ (j + 1) * B j)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hAB' (by positivity)) (by positivity)
    _ = C ^ (2 * j + 3) * D ^ (j + 1) * B j := by
        rw [show 2 * j + 3 = (j + 2) + (j + 1) by omega, pow_add]; ring
    _ ≤ (C ^ 3) ^ (j + 1) * D ^ (j + 1) * B j :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCpow (by positivity)) (hBpos j)
    _ = (C ^ 3 * D) ^ (j + 1) * B j := by rw [mul_pow]

/-- Any positive, log-convex, proper weight sequence `M` agrees for all sufficiently large
indices with a normalized (`IsWeightSeq`) proper weight sequence `N` equivalent to `M`. -/
theorem exists_lc_tail_eq (hM : IsLogConvexWeight M) (hp : IsProperWeight M) :
    ∃ N : ℕ → ℝ, IsWeightSeq N ∧ IsProperWeight N ∧ ∃ j₀ : ℕ,
      (∀ j ≥ j₀, N j = M j) ∧ WeightEquiv M N := by
  have hqt := hM.isProperWeight_iff_tendsto_weightQuot.mp hp
  rcases tendsto_atTop_atTop.mp hp 2 with ⟨K₁, hK₁⟩
  rcases tendsto_atTop_atTop.mp hqt (M 0 * weightQuot M 1) with ⟨K₂, hK₂⟩
  let j₀ : ℕ := max (max K₁ K₂) 2
  have hj₀_ge2 : 2 ≤ j₀ := le_max_right _ _
  have hj₀_ge1 : 1 ≤ j₀ := by omega
  have hj₀_pos : 0 < j₀ := by omega
  have hMj₀_ge1 : 1 ≤ M j₀ := by
    have h2 : 2 ≤ (M j₀) ^ ((j₀ : ℝ)⁻¹) := hK₁ j₀ ((le_max_left _ _).trans (le_max_left _ _))
    have h1 : 1 ≤ (M j₀) ^ ((j₀ : ℝ)⁻¹) := by linarith
    have hpow := Real.rpow_le_rpow zero_le_one h1 (Nat.cast_nonneg j₀)
    rwa [Real.one_rpow, ← Real.rpow_mul (hM.pos j₀).le,
      inv_mul_cancel₀ (Nat.cast_pos.mpr hj₀_pos).ne', Real.rpow_one] at hpow
  have hq_j₀ : M 0 * weightQuot M 1 ≤ weightQuot M j₀ :=
    hK₂ j₀ ((le_max_right _ _).trans (le_max_left _ _))
  have hMj₀_le_pow : M j₀ ≤ (weightQuot M j₀) ^ j₀ := by
    have hprod_eq : M j₀ = (M 0 * weightQuot M 1) * ∏ i ∈ Finset.Icc 2 j₀, weightQuot M i := by
      rw [← hM.prod_weightQuot j₀, mul_assoc,
        show Finset.Icc 1 j₀ = insert 1 (Finset.Icc 2 j₀) by ext i; simp; omega,
        Finset.prod_insert (by simp)]
    have hprod_le : ∏ i ∈ Finset.Icc 2 j₀, weightQuot M i ≤ (weightQuot M j₀) ^ (j₀ - 1) := by
      calc ∏ i ∈ Finset.Icc 2 j₀, weightQuot M i
          ≤ ∏ _i ∈ Finset.Icc 2 j₀, weightQuot M j₀ :=
            Finset.prod_le_prod₀ (fun i _ ↦ (hM.weightQuot_pos i).le)
              fun i hi ↦ hM.weightQuot_mono (by have := (Finset.mem_Icc.mp hi).1; omega)
                (Finset.mem_Icc.mp hi).2
        _ = (weightQuot M j₀) ^ (j₀ - 1) := by
            rw [Finset.prod_const, Nat.card_Icc, show j₀ + 1 - 2 = j₀ - 1 by omega]
    rw [hprod_eq]
    calc (M 0 * weightQuot M 1) * ∏ i ∈ Finset.Icc 2 j₀, weightQuot M i
        ≤ weightQuot M j₀ * (weightQuot M j₀) ^ (j₀ - 1) :=
          mul_le_mul hq_j₀ hprod_le (Finset.prod_nonneg fun i _ ↦ (hM.weightQuot_pos i).le)
            (hM.weightQuot_pos j₀).le
      _ = (weightQuot M j₀) ^ j₀ := by
          rw [← pow_succ', show j₀ - 1 + 1 = j₀ by omega]
  have hrpow_le_q : (M j₀) ^ ((j₀ : ℝ)⁻¹) ≤ weightQuot M (j₀ + 1) := by
    have h1 := Real.rpow_le_rpow (hM.pos j₀).le hMj₀_le_pow
      (inv_nonneg.mpr (Nat.cast_nonneg j₀))
    have h2 : ((weightQuot M j₀) ^ j₀) ^ ((j₀ : ℝ)⁻¹) = weightQuot M j₀ := by
      rw [← Real.rpow_natCast (weightQuot M j₀) j₀, ← Real.rpow_mul (hM.weightQuot_pos j₀).le,
        mul_inv_cancel₀ (Nat.cast_pos.mpr hj₀_pos).ne', Real.rpow_one]
    exact (h1.trans_eq h2).trans (hM.weightQuot_mono hj₀_ge1 (Nat.le_succ j₀))
  let N : ℕ → ℝ := fun j ↦ if j ≤ j₀ then (M j₀) ^ ((j : ℝ) / (j₀ : ℝ)) else M j
  have hdiv_j₀ : (j₀ : ℝ) / (j₀ : ℝ) = 1 := div_self (Nat.cast_pos.mpr hj₀_pos).ne'
  have hN_pos : ∀ j, 0 < N j := fun j ↦ by
    dsimp only [N]; split_ifs
    · exact Real.rpow_pos_of_pos (hM.pos j₀) _
    · exact hM.pos j
  have hN0 : N 0 = 1 := by simp [N]
  have htail : ∀ j ≥ j₀, N j = M j := fun j hj ↦ by
    dsimp only [N]; split_ifs with hle
    · have : j = j₀ := by omega
      rw [this, hdiv_j₀, Real.rpow_one]
    · rfl
  have hN_mono : Monotone N := by
    refine monotone_nat_of_le_succ fun j ↦ ?_
    dsimp only [N]
    split_ifs with h1 h2 h2
    · exact Real.rpow_le_rpow_of_exponent_le hMj₀_ge1
        (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) (Nat.cast_nonneg j₀))
    · have hj_eq : j = j₀ := by omega
      rw [hj_eq, hdiv_j₀, Real.rpow_one]
      have hq1 : 1 ≤ weightQuot M (j₀ + 1) :=
        (Real.one_le_rpow hMj₀_ge1 (by positivity)).trans hrpow_le_q
      rwa [weightQuot_succ, one_le_div (hM.pos j₀)] at hq1
    · omega
    · have hq_ge : 1 ≤ weightQuot M (j + 1) :=
        (Real.one_le_rpow hMj₀_ge1 (by positivity)).trans
          (hrpow_le_q.trans (hM.weightQuot_mono (Nat.succ_pos j₀) (by omega)))
      rwa [weightQuot_succ, one_le_div (hM.pos j)] at hq_ge
  have hN_lc : ∀ k ≥ 1, (N k) ^ 2 ≤ N (k - 1) * N (k + 1) := fun k hk ↦ by
    by_cases hlt : k < j₀
    · have h1 : k ≤ j₀ := hlt.le
      have h2 : k - 1 ≤ j₀ := by omega
      have h3 : k + 1 ≤ j₀ := hlt
      simp only [N, h1, h2, h3, ↓reduceIte]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hM.pos j₀).le,
        ← Real.rpow_add (hM.pos j₀)]
      refine le_of_eq (congrArg (M j₀ ^ ·) ?_)
      rw [Nat.cast_sub hk, Nat.cast_add, Nat.cast_one]
      ring
    · by_cases heq : k = j₀
      · rw [heq]
        have h1 : j₀ ≤ j₀ := le_rfl
        have h2 : j₀ - 1 ≤ j₀ := Nat.sub_le j₀ 1
        have h3 : ¬ j₀ + 1 ≤ j₀ := by omega
        simp only [N, h1, h2, h3, ↓reduceIte]
        rw [hdiv_j₀, Real.rpow_one]
        have hkm : ((j₀ - 1 : ℕ) : ℝ) / (j₀ : ℝ) = 1 - (j₀ : ℝ)⁻¹ := by
          rw [Nat.cast_sub hj₀_ge1, Nat.cast_one, sub_div, hdiv_j₀, one_div]
        have hmul_prod : (M j₀) ^ (1 - (j₀ : ℝ)⁻¹) * M (j₀ + 1) =
            (M j₀ * M j₀) * ((M j₀) ^ (-(j₀ : ℝ)⁻¹) * weightQuot M (j₀ + 1)) := by
          rw [sub_eq_add_neg, Real.rpow_add (hM.pos j₀), Real.rpow_one, weightQuot_succ]
          field_simp [(hM.ne_zero j₀)]
        rw [hkm, hmul_prod, sq]
        refine le_mul_of_one_le_right (mul_nonneg (hM.pos j₀).le (hM.pos j₀).le) ?_
        rw [Real.rpow_neg (hM.pos j₀).le, inv_mul_eq_div,
          one_le_div (Real.rpow_pos_of_pos (hM.pos j₀) _)]
        exact hrpow_le_q
      · have hgt : j₀ < k := by omega
        rw [htail k (by omega), htail (k - 1) (by omega), htail (k + 1) (by omega)]
        exact hM.logConvex hk
  have hN_ws : IsWeightSeq N := ⟨hN0, hN_mono, hN_lc⟩
  let S := Finset.range (j₀ + 1)
  have hSne : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  let C : ℝ := max 1 (S.sup' hSne fun j ↦ max (M j / N j) (N j / M j))
  have hC1 : 1 ≤ C := le_max_left _ _
  have hMN_dom : WeightDom M N := ⟨C, hC1, fun j ↦ by
    by_cases hj : j ≤ j₀
    · have hle : M j / N j ≤ C := (le_max_left _ _).trans
        ((Finset.le_sup' (fun j ↦ max (M j / N j) (N j / M j))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans (le_max_right _ _))
      have h1 : M j ≤ C * N j := (div_le_iff₀ (hN_pos j)).mp hle
      exact h1.trans (mul_le_mul_of_nonneg_right
        (by simpa using pow_le_pow_right₀ hC1 (Nat.succ_pos j)) (hN_pos j).le)
    · rw [htail j (by omega)]
      exact le_mul_of_one_le_left (hM.pos j).le (one_le_pow₀ hC1)⟩
  have hNM_dom : WeightDom N M := ⟨C, hC1, fun j ↦ by
    by_cases hj : j ≤ j₀
    · have hle : N j / M j ≤ C := (le_max_right _ _).trans
        ((Finset.le_sup' (fun j ↦ max (M j / N j) (N j / M j))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans (le_max_right _ _))
      have h1 : N j ≤ C * M j := (div_le_iff₀ (hM.pos j)).mp hle
      exact h1.trans (mul_le_mul_of_nonneg_right
        (by simpa using pow_le_pow_right₀ hC1 (Nat.succ_pos j)) (hM.pos j).le)
    · rw [htail j (by omega)]
      exact le_mul_of_one_le_left (hM.pos j).le (one_le_pow₀ hC1)⟩
  have hMN_eq : WeightEquiv M N := ⟨hMN_dom, hNM_dom⟩
  exact ⟨N, hN_ws, (hMN_eq.isProperWeight_iff hM.pos hN_pos).mp hp, j₀, htail, hMN_eq⟩

end LogConvexAPI

/-! ### Normalized associated weight function and integral representation -/

/-- Normalized associated weight function `ω_M(t) = sup_{j ≥ 0} log (M 0 * t^j / M j)`.
Agrees with `assocWeight M t` whenever `M 0 = 1`. -/
noncomputable def normAssocWeight (M : ℕ → ℝ) (t : ℝ) : ℝ :=
  assocWeight (fun j ↦ M j / M 0) t

theorem normAssocWeight_def (M : ℕ → ℝ) (t : ℝ) :
    normAssocWeight M t = assocWeight (fun j ↦ M j / M 0) t := by
  rw [normAssocWeight]

@[simp, grind =]
theorem normAssocWeight_eq_assocWeight {M : ℕ → ℝ} (h0 : M 0 = 1) (t : ℝ) :
    normAssocWeight M t = assocWeight M t := by
  simp [normAssocWeight_def, h0]

@[simp]
theorem normAssocWeight_zero {M : ℕ → ℝ} (hM0 : M 0 ≠ 0) : normAssocWeight M 0 = 0 := by
  rw [normAssocWeight_def, assocWeight_def]
  have hfun : (fun k : ℕ ↦ Real.log ((0 : ℝ) ^ k / (M k / M 0))) = fun _ ↦ 0 := by
    ext k; cases k with
    | zero => simp [div_self hM0]
    | succ k => simp
  rw [hfun]; simp

section NormAssocAPI

variable {M : ℕ → ℝ}

theorem IsLogConvexWeight.normAssocWeight_bddAbove (hM : IsLogConvexWeight M)
    (hp : IsProperWeight M) {t : ℝ} (ht : 0 < t) :
    BddAbove (Set.range fun k : ℕ ↦ Real.log (t ^ k / (M k / M 0))) := by
  have hp' := (isProperWeight_div_zero_iff hM.pos).mpr hp
  rcases tendsto_atTop_atTop.mp hp' t with ⟨K, hK⟩
  let K₀ := max K 1
  have hneg : ∀ k ≥ K₀, Real.log (t ^ k / (M k / M 0)) ≤ 0 := fun k hk ↦ by
    have hk1 : 1 ≤ k := (le_max_right K 1).trans hk
    have hpow : t ^ k ≤ M k / M 0 := by
      have h1 := hK k ((le_max_left K 1).trans hk)
      have hr := Real.rpow_le_rpow ht.le h1 (Nat.cast_nonneg k)
      conv_lhs at hr => rw [Real.rpow_natCast]
      rwa [← Real.rpow_mul (div_pos (hM.pos k) (hM.pos 0)).le,
        inv_mul_cancel₀ (Nat.cast_pos.mpr hk1).ne', Real.rpow_one] at hr
    exact Real.log_nonpos (div_nonneg (pow_nonneg ht.le k) (div_pos (hM.pos k) (hM.pos 0)).le)
      ((div_le_one (div_pos (hM.pos k) (hM.pos 0))).mpr hpow)
  let S := Finset.range (K₀ + 1)
  have hSne : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  refine ⟨max 0 (S.sup' hSne fun k ↦ Real.log (t ^ k / (M k / M 0))), ?_⟩
  rintro _ ⟨k, rfl⟩
  by_cases hk : k ≤ K₀
  · exact (Finset.le_sup' (fun k ↦ Real.log (t ^ k / (M k / M 0)))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_right _ _)
  · exact (hneg k (by omega)).trans (le_max_left _ _)

theorem IsLogConvexWeight.le_normAssocWeight (hM : IsLogConvexWeight M) (hp : IsProperWeight M)
    {t : ℝ} (ht : 0 < t) (k : ℕ) : Real.log (t ^ k / (M k / M 0)) ≤ normAssocWeight M t :=
  le_ciSup (hM.normAssocWeight_bddAbove hp ht) k

theorem IsLogConvexWeight.normAssocWeight_nonneg (hM : IsLogConvexWeight M)
    (hp : IsProperWeight M) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ normAssocWeight M t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [normAssocWeight_zero (hM.ne_zero 0)]
  · simpa [div_self (hM.ne_zero 0)] using hM.le_normAssocWeight hp ht_pos 0

theorem IsLogConvexWeight.pow_mul_exp_neg_normAssocWeight_le (hM : IsLogConvexWeight M)
    (hp : IsProperWeight M) {t : ℝ} (ht : 0 < t) (k : ℕ) :
    M 0 * t ^ k * Real.exp (-normAssocWeight M t) ≤ M k := by
  have hexp := Real.exp_le_exp.mpr (hM.le_normAssocWeight hp ht k)
  rw [Real.exp_log (div_pos (pow_pos ht k) (div_pos (hM.pos k) (hM.pos 0))),
    div_le_iff₀ (div_pos (hM.pos k) (hM.pos 0))] at hexp
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have hmul := mul_le_mul_of_nonneg_right hexp (hM.pos 0).le
  rw [mul_assoc, div_mul_cancel₀ _ (hM.ne_zero 0)] at hmul
  linarith

theorem IsLogConvexWeight.normAssocWeight_eq_zero_of_le (hM : IsLogConvexWeight M)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ weightQuot M 1) : normAssocWeight M t = 0 := by
  rcases eq_or_lt_of_le ht0 with rfl | ht
  · exact normAssocWeight_zero (hM.ne_zero 0)
  · have hlog_le : ∀ k : ℕ, Real.log (t ^ k / (M k / M 0)) ≤ 0 := fun k ↦ by
      have hle : t ^ k / (M k / M 0) ≤ 1 := by
        rw [div_le_one (div_pos (hM.pos k) (hM.pos 0)), le_div_iff₀ (hM.pos 0),
          ← hM.prod_weightQuot k, mul_comm (M 0)]
        refine mul_le_mul_of_nonneg_right ?_ (hM.pos 0).le
        calc t ^ k = ∏ _i ∈ Finset.Icc 1 k, t := by rw [Finset.prod_const, Nat.card_Icc]; simp
          _ ≤ ∏ i ∈ Finset.Icc 1 k, weightQuot M i :=
              Finset.prod_le_prod₀ (fun _ _ ↦ ht.le) fun i hi ↦
                ht1.trans (hM.weightQuot_mono le_rfl (Finset.mem_Icc.mp hi).1)
      exact Real.log_nonpos (div_nonneg (pow_nonneg ht.le k) (div_pos (hM.pos k) (hM.pos 0)).le) hle
    refine le_antisymm (ciSup_le hlog_le) ?_
    refine le_ciSup_of_le ⟨0, ?_⟩ 0 (by simp [div_self (hM.ne_zero 0)])
    rintro _ ⟨k, rfl⟩
    exact hlog_le k

theorem IsLogConvexWeight.le_quotCount_iff (hM : IsLogConvexWeight M) (hp : IsProperWeight M)
    (T : ℝ) {k : ℕ} (hk : 1 ≤ k) : k ≤ quotCount M T ↔ weightQuot M k ≤ T := by
  let S : Set ℕ := {i : ℕ | 1 ≤ i ∧ weightQuot M i ≤ T}
  have hSfin : S.Finite := by
    rcases tendsto_atTop_atTop.mp (hM.isProperWeight_iff_tendsto_weightQuot.mp hp) (T + 1) with
      ⟨K, hK⟩
    refine (Set.finite_Iio K).subset fun i hi ↦ ?_
    by_contra hge; simp only [Set.mem_Iio, not_lt] at hge; linarith [hK i hge, hi.2]
  have hS_eq : S = Set.Icc 1 (quotCount M T) := by
    by_cases hne : S.Nonempty
    · have hfn : hSfin.toFinset.Nonempty := hne.elim fun x hx ↦ ⟨x, hSfin.mem_toFinset.mpr hx⟩
      let m := hSfin.toFinset.max' hfn
      have hmS : m ∈ S := hSfin.mem_toFinset.mp (Finset.max'_mem _ hfn)
      have hSIcc : S = Set.Icc 1 m := Set.ext fun i ↦
        ⟨fun hi ↦ ⟨hi.1, Finset.le_max' _ i (hSfin.mem_toFinset.mpr hi)⟩,
          fun hi ↦ ⟨hi.1, (hM.weightQuot_mono hi.1 hi.2).trans hmS.2⟩⟩
      have hcard : quotCount M T = m := by
        rw [quotCount_def, show {k : ℕ | 1 ≤ k ∧ weightQuot M k ≤ T} = S from rfl, hSIcc,
          ← Finset.coe_Icc, Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_Icc]; omega
      rw [hcard, hSIcc]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, show quotCount M T = 0 by
        rw [quotCount_def, show {k : ℕ | 1 ≤ k ∧ weightQuot M k ≤ T} = S from rfl, hne]; simp]
      ext i; simp
  have hmem : k ∈ S ↔ k ∈ Set.Icc 1 (quotCount M T) := by rw [hS_eq]
  simpa [S, hk] using hmem.symm

theorem IsLogConvexWeight.quotCount_eq_zero_of_lt (hM : IsLogConvexWeight M)
    (hp : IsProperWeight M) {T : ℝ} (hT : T < weightQuot M 1) : quotCount M T = 0 := by
  by_contra hne
  have h1 : 1 ≤ quotCount M T := Nat.pos_of_ne_zero hne
  linarith [(hM.le_quotCount_iff hp T le_rfl).mp h1]

theorem IsLogConvexWeight.quotCount_mono (hM : IsLogConvexWeight M) (hp : IsProperWeight M) :
    Monotone (quotCount M) := by
  intro a b hab
  rcases Nat.eq_zero_or_pos (quotCount M a) with h0 | hpos
  · simp [h0]
  · exact (hM.le_quotCount_iff hp b hpos).mpr
      (((hM.le_quotCount_iff hp a hpos).mp le_rfl).trans hab)

theorem IsLogConvexWeight.normAssocWeight_eq_sum_quotCount (hM : IsLogConvexWeight M)
    (hp : IsProperWeight M) {T : ℝ} (hT : 0 < T) :
    normAssocWeight M T = ∑ k ∈ Finset.Icc 1 (quotCount M T), Real.log (T / weightQuot M k) := by
  have hlog_eq : ∀ n : ℕ,
      Real.log (T ^ n / (M n / M 0)) = ∑ i ∈ Finset.Icc 1 n, Real.log (T / weightQuot M i) :=
    fun n ↦ by
      have hprod : T ^ n / (M n / M 0) = ∏ i ∈ Finset.Icc 1 n, (T / weightQuot M i) := by
        rw [Finset.prod_div_distrib, Finset.prod_const, Nat.card_Icc,
          show n + 1 - 1 = n by omega, ← hM.prod_weightQuot n]
        field_simp [hM.ne_zero 0]
      rw [hprod, Real.log_prod fun i _ ↦ (div_pos hT (hM.weightQuot_pos i)).ne']
  let N := quotCount M T
  rw [normAssocWeight_def, assocWeight_def]
  refine le_antisymm (ciSup_le fun n ↦ ?_)
    (by rw [← hlog_eq N]; exact hM.le_normAssocWeight hp hT N)
  rw [hlog_eq n]
  by_cases hnN : n ≤ N
  · refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hnN) fun i hi _ ↦ ?_
    simp only [Finset.mem_Icc] at hi
    exact Real.log_nonneg ((one_le_div (hM.weightQuot_pos i)).mpr
      ((hM.le_quotCount_iff hp T hi.1).mp hi.2))
  · rw [show Finset.Icc 1 n = Finset.Icc 1 N ∪ Finset.Icc (N + 1) n by ext i; simp; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by simp at h1 h2; omega)]
    have htail : ∑ i ∈ Finset.Icc (N + 1) n, Real.log (T / weightQuot M i) ≤ 0 :=
      Finset.sum_nonpos fun i hi ↦ by
        simp only [Finset.mem_Icc] at hi
        have hlt : T < weightQuot M i := by
          by_contra hle; push Not at hle
          have := (hM.le_quotCount_iff hp T (by omega)).mpr hle; omega
        exact Real.log_nonpos (div_nonneg hT.le (hM.weightQuot_pos i).le)
          ((div_le_one (hM.weightQuot_pos i)).mpr hlt.le)
    linarith

theorem IsLogConvexWeight.monotoneOn_normAssocWeight (hM : IsLogConvexWeight M)
    (hp : IsProperWeight M) : MonotoneOn (normAssocWeight M) (Set.Ici 0) := by
  intro s hs t ht hst
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hs) with rfl | hs_pos
  · rw [normAssocWeight_zero (hM.ne_zero 0)]; exact hM.normAssocWeight_nonneg hp ht
  · have ht_pos : 0 < t := lt_of_lt_of_le hs_pos hst
    rw [normAssocWeight_def, assocWeight_def]
    refine ciSup_le fun k ↦ ?_
    have hle : Real.log (s ^ k / (M k / M 0)) ≤ Real.log (t ^ k / (M k / M 0)) :=
      Real.log_le_log (div_pos (pow_pos hs_pos k) (div_pos (hM.pos k) (hM.pos 0)))
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ hs_pos.le hst k)
          (div_pos (hM.pos k) (hM.pos 0)).le)
    exact hle.trans (hM.le_normAssocWeight hp ht_pos k)

/-- **Mandelbrojt–Komatsu integral representation** (`\eqref{assointrepr}`): for any positive,
log-convex, proper weight sequence `M` and any `t ≥ 0`,
`ω_M(t) = ∫ u in weightQuot M 1..t, (quotCount M u : ℝ) / u`. -/
theorem IsLogConvexWeight.normAssocWeight_eq_intervalIntegral_quot (hM : IsLogConvexWeight M)
    (hp : IsProperWeight M) {t : ℝ} (ht : 0 ≤ t) :
    normAssocWeight M t = ∫ u in weightQuot M 1..t, (quotCount M u : ℝ) / u := by
  let μ₁ := weightQuot M 1
  have hμ₁ : 0 < μ₁ := hM.weightQuot_pos 1
  by_cases ht_lt : t ≤ μ₁
  · rw [hM.normAssocWeight_eq_zero_of_le ht ht_lt]
    symm
    have hzero : (uIoo μ₁ t).EqOn (fun u ↦ (quotCount M u : ℝ) / u) (fun _ ↦ 0) := by
      intro u hu
      have hu_lt : u < μ₁ := by
        rw [uIoo_of_ge ht_lt] at hu; exact hu.2
      simp [hM.quotCount_eq_zero_of_lt hp hu_lt]
    rw [intervalIntegral.integral_congr_uIoo hzero, intervalIntegral.integral_zero]
  · push Not at ht_lt
    let N := quotCount M t
    have hN1 : 1 ≤ N := (hM.le_quotCount_iff hp t le_rfl).mpr ht_lt.le
    let pts : ℕ → ℝ := fun k ↦ if k < N then weightQuot M (k + 1) else t
    have hpts_mono : ∀ k < N, pts k ≤ pts (k + 1) := fun k hk ↦ by
      dsimp only [pts]
      simp only [hk, ↓reduceIte]
      split_ifs with hk1
      · exact hM.weightQuot_mono (Nat.succ_pos k) (Nat.succ_le_succ (Nat.le_succ k))
      · have hk_eq : k + 1 = N := by omega
        rw [hk_eq]
        exact (hM.le_quotCount_iff hp t hN1).mp le_rfl
    have hseg : ∀ k < N,
        IntervalIntegrable (fun u ↦ (quotCount M u : ℝ) / u) volume (pts k) (pts (k + 1)) ∧
        ∫ u in pts k..pts (k + 1), (quotCount M u : ℝ) / u =
          ((k + 1 : ℕ) : ℝ) * Real.log (pts (k + 1) / pts k) := fun k hk ↦ by
      have hle : pts k ≤ pts (k + 1) := hpts_mono k hk
      have hpos_k : 0 < pts k := by
        dsimp only [pts]; simp only [hk, ↓reduceIte]; exact hM.weightQuot_pos (k + 1)
      have hpos_k1 : 0 < pts (k + 1) := lt_of_lt_of_le hpos_k hle
      have heq_Ioo : (Ioo (pts k) (pts (k + 1))).EqOn
          (fun u ↦ (quotCount M u : ℝ) / u) (fun u ↦ ((k + 1 : ℕ) : ℝ) * u⁻¹) := by
        intro u hu
        have hlo : weightQuot M (k + 1) ≤ u := by
          dsimp only [pts] at hu; simp only [hk, ↓reduceIte] at hu; exact hu.1.le
        have hhi : u < weightQuot M (k + 2) := by
          dsimp only [pts] at hu
          split_ifs at hu with hkn
          · exact hu.2
          · have hk_eq : k + 1 = N := by omega
            have hlt_N1 : t < weightQuot M (N + 1) := by
              by_contra hge; push Not at hge
              have := (hM.le_quotCount_iff hp t (by omega)).mpr hge; omega
            rw [← hk_eq] at hlt_N1
            exact hu.2.trans hlt_N1
        have hq_eq : quotCount M u = k + 1 := by
          have hk1_le : k + 1 ≤ quotCount M u := (hM.le_quotCount_iff hp u (Nat.succ_pos k)).mpr hlo
          have hnot : ¬ (k + 2 ≤ quotCount M u) := fun h ↦ by
            linarith [(hM.le_quotCount_iff hp u (by omega)).mp h]
          omega
        simp [hq_eq, div_eq_mul_inv]
      have hcont : ContinuousOn (fun u : ℝ ↦ ((k + 1 : ℕ) : ℝ) * u⁻¹)
          (Set.uIcc (pts k) (pts (k + 1))) := by
        refine ContinuousOn.mul continuousOn_const (ContinuousOn.inv₀ continuousOn_id fun u hu ↦ ?_)
        rw [Set.uIcc_of_le hle] at hu
        exact (lt_of_lt_of_le hpos_k hu.1).ne'
      have hint_g : IntervalIntegrable (fun u ↦ ((k + 1 : ℕ) : ℝ) * u⁻¹)
          volume (pts k) (pts (k + 1)) := hcont.intervalIntegrable
      have hint_f : IntervalIntegrable (fun u ↦ (quotCount M u : ℝ) / u)
          volume (pts k) (pts (k + 1)) :=
        hint_g.congr_uIoo (uIoo_of_le hle ▸ heq_Ioo).symm
      refine ⟨hint_f, ?_⟩
      rw [intervalIntegral.integral_congr_Ioo_of_le hle heq_Ioo,
        intervalIntegral.integral_const_mul, integral_inv_of_pos hpos_k hpos_k1]
    have hsum_int : ∫ u in pts 0..pts N, (quotCount M u : ℝ) / u =
        ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * Real.log (pts (k + 1) / pts k) := by
      rw [← intervalIntegral.sum_integral_adjacent_intervals
        (fun k hk ↦ (hseg k hk).1)]
      exact Finset.sum_congr rfl fun k hk ↦ (hseg k (Finset.mem_range.mp hk)).2
    have hpts0 : pts 0 = μ₁ := by
      simp only [pts, show (0 : ℕ) < N by omega, ↓reduceIte]; rfl
    have hptsN : pts N = t := by simp [pts]
    rw [hpts0, hptsN] at hsum_int
    rw [hM.normAssocWeight_eq_sum_quotCount hp (lt_trans hμ₁ ht_lt), hsum_int]
    have hlog_sub : ∀ k ∈ Finset.range N,
        ((k + 1 : ℕ) : ℝ) * Real.log (pts (k + 1) / pts k) =
          ((k + 1 : ℕ) : ℝ) * (Real.log (pts (k + 1)) - Real.log (pts k)) := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have hpos_k : 0 < pts k := by
        dsimp only [pts]; simp only [hk', ↓reduceIte]; exact hM.weightQuot_pos (k + 1)
      have hpos_k1 : 0 < pts (k + 1) := lt_of_lt_of_le hpos_k (hpts_mono k hk')
      rw [Real.log_div hpos_k1.ne' hpos_k.ne']
    rw [Finset.sum_congr rfl hlog_sub]
    have hparts : ∑ k ∈ Finset.range N,
          ((k + 1 : ℕ) : ℝ) * (Real.log (pts (k + 1)) - Real.log (pts k)) =
        (N : ℝ) * Real.log t - ∑ k ∈ Finset.range N, Real.log (weightQuot M (k + 1)) := by
      clear hseg hsum_int hlog_sub
      have hgen : ∀ m ≤ N, ∑ k ∈ Finset.range m,
            ((k + 1 : ℕ) : ℝ) * (Real.log (pts (k + 1)) - Real.log (pts k)) =
          (m : ℝ) * Real.log (pts m) - ∑ k ∈ Finset.range m, Real.log (pts k) := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ, ih (by omega)]
          push_cast; ring
      have hN_eq := hgen N le_rfl
      rw [hptsN] at hN_eq
      rw [hN_eq]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := Finset.mem_range.mp hk
      simp [pts, hk']
    rw [hparts]
    have hIcc_eq : ∑ k ∈ Finset.Icc 1 N, Real.log (t / weightQuot M k) =
        ∑ k ∈ Finset.range N, Real.log (t / weightQuot M (k + 1)) := by
      rw [show Finset.Icc 1 N = (Finset.range N).map ⟨(· + 1), Nat.succ_injective⟩ by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨m, hm, hmk⟩ ↦ by omega⟩,
        Finset.sum_map]
      rfl
    rw [hIcc_eq]
    have hsplit : ∑ k ∈ Finset.range N, Real.log (t / weightQuot M (k + 1)) =
        ∑ k ∈ Finset.range N, (Real.log t - Real.log (weightQuot M (k + 1))) :=
      Finset.sum_congr rfl fun k _ ↦
        Real.log_div (lt_trans hμ₁ ht_lt).ne' (hM.weightQuot_pos (k + 1)).ne'
    rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Mandelbrojt–Komatsu integral representation from `0`** (`\eqref{assointrepr}`):
`ω_M(t) = ∫ u in (0 : ℝ)..t, (quotCount M u : ℝ) / u` for all `t ≥ 0`. -/
theorem IsLogConvexWeight.normAssocWeight_eq_intervalIntegral (hM : IsLogConvexWeight M)
    (hp : IsProperWeight M) {t : ℝ} (ht : 0 ≤ t) :
    normAssocWeight M t = ∫ u in (0 : ℝ)..t, (quotCount M u : ℝ) / u := by
  let μ₁ := weightQuot M 1
  have hμ₁ : 0 < μ₁ := hM.weightQuot_pos 1
  have hzero_Ioo : (uIoo 0 μ₁).EqOn (fun u ↦ (quotCount M u : ℝ) / u) (fun _ ↦ 0) := by
    intro u hu
    rw [uIoo_of_le hμ₁.le] at hu
    simp [hM.quotCount_eq_zero_of_lt hp hu.2]
  have hint_0_μ₁ : IntervalIntegrable (fun u ↦ (quotCount M u : ℝ) / u) volume 0 μ₁ :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo hzero_Ioo.symm
  have h0_μ₁ : ∫ u in (0 : ℝ)..μ₁, (quotCount M u : ℝ) / u = 0 := by
    rw [intervalIntegral.integral_congr_uIoo hzero_Ioo, intervalIntegral.integral_zero]
  by_cases ht_le : t ≤ μ₁
  · rw [hM.normAssocWeight_eq_zero_of_le ht ht_le]
    symm
    have hzero_t : (uIoo 0 t).EqOn (fun u ↦ (quotCount M u : ℝ) / u) (fun _ ↦ 0) := by
      intro u hu
      rw [uIoo_of_le ht] at hu
      simp [hM.quotCount_eq_zero_of_lt hp (lt_of_lt_of_le hu.2 ht_le)]
    rw [intervalIntegral.integral_congr_uIoo hzero_t, intervalIntegral.integral_zero]
  · push Not at ht_le
    have hint_μ₁_t : IntervalIntegrable (fun u ↦ (quotCount M u : ℝ) / u) volume μ₁ t := by
      let N := quotCount M t
      have hN1 : 1 ≤ N := (hM.le_quotCount_iff hp t le_rfl).mpr ht_le.le
      let pts : ℕ → ℝ := fun k ↦ if k < N then weightQuot M (k + 1) else t
      have hpts0 : pts 0 = μ₁ := by
        simp only [pts, show (0 : ℕ) < N by omega, ↓reduceIte]; rfl
      have hptsN : pts N = t := by simp [pts]
      rw [← hpts0, ← hptsN]
      refine IntervalIntegrable.trans_iterate fun k hk ↦ ?_
      have hle : pts k ≤ pts (k + 1) := by
        dsimp only [pts]; simp only [hk, ↓reduceIte]; split_ifs with hk1
        · exact hM.weightQuot_mono (Nat.succ_pos k) (Nat.succ_le_succ (Nat.le_succ k))
        · have : k + 1 = N := by omega
          rw [this]; exact (hM.le_quotCount_iff hp t hN1).mp le_rfl
      have hpos_k : 0 < pts k := by
        dsimp only [pts]; simp only [hk, ↓reduceIte]; exact hM.weightQuot_pos (k + 1)
      have heq_Ioo : (Ioo (pts k) (pts (k + 1))).EqOn
          (fun u ↦ (quotCount M u : ℝ) / u) (fun u ↦ ((k + 1 : ℕ) : ℝ) * u⁻¹) := by
        intro u hu
        have hlo : weightQuot M (k + 1) ≤ u := by
          dsimp only [pts] at hu; simp only [hk, ↓reduceIte] at hu; exact hu.1.le
        have hhi : u < weightQuot M (k + 2) := by
          dsimp only [pts] at hu
          split_ifs at hu with hkn
          · exact hu.2
          · have hk_eq : k + 1 = N := by omega
            have hlt_N1 : t < weightQuot M (N + 1) := by
              by_contra hge; push Not at hge
              have := (hM.le_quotCount_iff hp t (by omega)).mpr hge; omega
            rw [← hk_eq] at hlt_N1
            exact hu.2.trans hlt_N1
        have hq_eq : quotCount M u = k + 1 := by
          have hk1_le : k + 1 ≤ quotCount M u := (hM.le_quotCount_iff hp u (Nat.succ_pos k)).mpr hlo
          have hnot : ¬ (k + 2 ≤ quotCount M u) := fun h ↦ by
            linarith [(hM.le_quotCount_iff hp u (by omega)).mp h]
          omega
        simp [hq_eq, div_eq_mul_inv]
      have hcont : ContinuousOn (fun u : ℝ ↦ ((k + 1 : ℕ) : ℝ) * u⁻¹)
          (Set.uIcc (pts k) (pts (k + 1))) := by
        refine ContinuousOn.mul continuousOn_const (ContinuousOn.inv₀ continuousOn_id fun u hu ↦ ?_)
        rw [Set.uIcc_of_le hle] at hu
        exact (lt_of_lt_of_le hpos_k hu.1).ne'
      exact hcont.intervalIntegrable.congr_uIoo (uIoo_of_le hle ▸ heq_Ioo).symm
    calc normAssocWeight M t
        = ∫ u in μ₁..t, (quotCount M u : ℝ) / u :=
            hM.normAssocWeight_eq_intervalIntegral_quot hp ht
      _ = (∫ u in (0 : ℝ)..μ₁, (quotCount M u : ℝ) / u) +
            (∫ u in μ₁..t, (quotCount M u : ℝ) / u) := by rw [h0_μ₁, zero_add]
      _ = ∫ u in (0 : ℝ)..t, (quotCount M u : ℝ) / u :=
            intervalIntegral.integral_add_adjacent_intervals hint_0_μ₁ hint_μ₁_t

/-- **Komatsu weight duality / reconstruction** (`\eqref{Prop32Komatsu}`): for any positive,
log-convex, proper weight sequence `M` and every `j : ℕ`,
`M j = M 0 * sSup {x : ℝ | ∃ t > 0, x = t ^ j / Real.exp (normAssocWeight M t)}`. -/
theorem komatsu_weight_duality (hM : IsLogConvexWeight M) (hp : IsProperWeight M) (j : ℕ) :
    M j = M 0 * sSup {x : ℝ | ∃ t > (0 : ℝ), x = t ^ j / Real.exp (normAssocWeight M t)} := by
  have hsup : M j / M 0 =
      sSup {x : ℝ | ∃ t > (0 : ℝ), x = t ^ j / Real.exp (normAssocWeight M t)} := by
    symm
    refine IsGreatest.csSup_eq ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · refine ⟨weightQuot M 1, hM.weightQuot_pos 1, ?_⟩
        rw [hM.normAssocWeight_eq_zero_of_le (hM.weightQuot_pos 1).le le_rfl]
        simp [div_self (hM.ne_zero 0)]
      · let T := weightQuot M j
        have hT : 0 < T := hM.weightQuot_pos j
        refine ⟨T, hT, ?_⟩
        have hwT : normAssocWeight M T = Real.log (T ^ j / (M j / M 0)) := by
          rw [normAssocWeight_def, assocWeight_def]
          refine le_antisymm (ciSup_le fun k ↦ ?_) (hM.le_normAssocWeight hp hT j)
          refine Real.log_le_log (div_pos (pow_pos hT k) (div_pos (hM.pos k) (hM.pos 0))) ?_
          rw [div_le_div_iff₀ (div_pos (hM.pos k) (hM.pos 0)) (div_pos (hM.pos j) (hM.pos 0))]
          by_cases hkj : k ≤ j
          · have hle : M j / M k ≤ T ^ (j - k) := by
              rw [hM.div_eq_prod_weightQuot hkj]
              calc ∏ i ∈ Finset.Icc (k + 1) j, weightQuot M i
                  ≤ ∏ _i ∈ Finset.Icc (k + 1) j, T :=
                    Finset.prod_le_prod₀ (fun i _ ↦ (hM.weightQuot_pos i).le) fun i hi ↦
                      hM.weightQuot_mono (by have := (Finset.mem_Icc.mp hi).1; omega)
                        (Finset.mem_Icc.mp hi).2
                _ = T ^ (j - k) := by
                    rw [Finset.prod_const, Nat.card_Icc, show j + 1 - (k + 1) = j - k by omega]
            have hmul := mul_le_mul_of_nonneg_left hle (pow_nonneg hT.le k)
            rw [← pow_add, Nat.add_sub_of_le hkj] at hmul
            have h1 : T ^ k * M j ≤ T ^ j * M k := by
              have hmul' := mul_le_mul_of_nonneg_right hmul (hM.pos k).le
              rw [mul_assoc, div_mul_cancel₀ _ (hM.ne_zero k)] at hmul'
              linarith
            have h2 := div_le_div_of_nonneg_right h1 (hM.pos 0).le
            linarith [show T ^ k * (M j / M 0) = T ^ k * M j / M 0 by ring,
              show T ^ j * (M k / M 0) = T ^ j * M k / M 0 by ring]
          · have hjk : j ≤ k := by omega
            have hge : T ^ (k - j) ≤ M k / M j := by
              rw [hM.div_eq_prod_weightQuot hjk]
              calc T ^ (k - j)
                  = ∏ _i ∈ Finset.Icc (j + 1) k, T := by
                    rw [Finset.prod_const, Nat.card_Icc, show k + 1 - (j + 1) = k - j by omega]
                _ ≤ ∏ i ∈ Finset.Icc (j + 1) k, weightQuot M i :=
                    Finset.prod_le_prod₀ (fun _ _ ↦ hT.le) fun i hi ↦
                      hM.weightQuot_mono hj (by have := (Finset.mem_Icc.mp hi).1; omega)
            have hmul := mul_le_mul_of_nonneg_left hge (pow_nonneg hT.le j)
            rw [← pow_add, Nat.add_sub_of_le hjk] at hmul
            have h1 : T ^ k * M j ≤ T ^ j * M k := by
              have hmul' := mul_le_mul_of_nonneg_right hmul (hM.pos j).le
              rw [mul_assoc, div_mul_cancel₀ _ (hM.ne_zero j)] at hmul'
              linarith
            have h2 := div_le_div_of_nonneg_right h1 (hM.pos 0).le
            linarith [show T ^ k * (M j / M 0) = T ^ k * M j / M 0 by ring,
              show T ^ j * (M k / M 0) = T ^ j * M k / M 0 by ring]
        rw [hwT, Real.exp_log (div_pos (pow_pos hT j) (div_pos (hM.pos j) (hM.pos 0)))]
        field_simp [hT.ne', hM.ne_zero j, hM.ne_zero 0]
    · rintro _ ⟨t, ht, rfl⟩
      have h1 := hM.pow_mul_exp_neg_normAssocWeight_le hp ht j
      rw [Real.exp_neg, ← div_eq_mul_inv] at h1
      have h2 := (div_le_iff₀ (Real.exp_pos _)).mp h1
      rw [div_le_div_iff₀ (Real.exp_pos _) (hM.pos 0)]
      linarith
  rw [← hsup, mul_div_cancel₀ _ (hM.ne_zero 0)]

end NormAssocAPI

/-! ### Braun–Meise–Taylor associated weight matrices -/

/-- Logarithmic power weight function `ω_s(t) = (max 0 (log t)) ^ s`.
Vanishes identically on `[0, 1]` and equals `(log t) ^ s` for `t ≥ 1`. -/
noncomputable def bmtLogPowerWeight (s t : ℝ) : ℝ :=
  (max 0 (Real.log t)) ^ s

theorem bmtLogPowerWeight_def (s t : ℝ) :
    bmtLogPowerWeight s t = (max 0 (Real.log t)) ^ s := by rw [bmtLogPowerWeight]

@[simp, grind =]
theorem bmtLogPowerWeight_apply (s t : ℝ) :
    bmtLogPowerWeight s t = (max 0 (Real.log t)) ^ s := by rw [bmtLogPowerWeight]

theorem bmtLogPowerWeight_eq_zero_of_le_one {s t : ℝ} (hs : 0 < s) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : bmtLogPowerWeight s t = 0 := by
  have hmax : max 0 (Real.log t) = 0 := by
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simp
    · exact max_eq_left (Real.log_nonpos ht0 ht1)
  rw [bmtLogPowerWeight_apply, hmax, Real.zero_rpow hs.ne']

theorem bmtLogPowerWeight_eq_rpow_of_one_le {s t : ℝ} (ht : 1 ≤ t) :
    bmtLogPowerWeight s t = (Real.log t) ^ s := by
  rw [bmtLogPowerWeight_apply, max_eq_right (Real.log_nonneg ht)]

/-- Braun–Meise–Taylor Young-conjugate `φ_ω^*(x) = sup_{y ≥ 0} (x y - ω(exp y))`. -/
noncomputable def bmtYoungConj (ω : ℝ → ℝ) (x : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ y ≥ (0 : ℝ), v = x * y - ω (Real.exp y)}

theorem bmtYoungConj_def (ω : ℝ → ℝ) (x : ℝ) :
    bmtYoungConj ω x = sSup {v : ℝ | ∃ y ≥ (0 : ℝ), v = x * y - ω (Real.exp y)} := by
  rw [bmtYoungConj]

/-- Associated weight matrix sequence `W^{(ℓ)}_j = exp (ℓ⁻¹ * φ_ω^*(ℓ j))` for `ℓ > 0`. -/
noncomputable def bmtMatrixSeq (ω : ℝ → ℝ) (l : ℝ) (j : ℕ) : ℝ :=
  Real.exp (l⁻¹ * bmtYoungConj ω (l * (j : ℝ)))

theorem bmtMatrixSeq_def (ω : ℝ → ℝ) (l : ℝ) (j : ℕ) :
    bmtMatrixSeq ω l j = Real.exp (l⁻¹ * bmtYoungConj ω (l * (j : ℝ))) := by
  rw [bmtMatrixSeq]

/-- For `M ∈ ℒ𝒞` (`IsWeightSeq M` and `IsProperWeight M`), the `ℓ = 1` sequence of the
associated weight matrix of `ω_M` recovers `M` identically: `W^{(1)}_j = M_j`. -/
theorem bmtMatrixSeq_one_eq_self {M : ℕ → ℝ} (hM : IsWeightSeq M) (hp : IsProperWeight M)
    (j : ℕ) : bmtMatrixSeq (normAssocWeight M) 1 j = M j := by
  rw [bmtMatrixSeq_def, inv_one, one_mul, one_mul]
  have hdual := komatsu_weight_duality hM.toIsLogConvexWeight hp j
  rw [hM.zero_eq, one_mul] at hdual
  have hpos : 0 < M j := hM.pos j
  rw [← Real.exp_log hpos]
  congr 1
  rw [hdual, bmtYoungConj_def]
  have hMlog : IsLogConvexWeight M := hM.toIsLogConvexWeight
  have hμ₁ : 1 ≤ weightQuot M 1 := by
    rw [weightQuot_succ, one_le_div (hM.pos 0)]; exact hM.zero_eq ▸ hM.monotone (Nat.zero_le 1)
  have hw_le_one : ∀ t ∈ Ioc (0 : ℝ) 1, normAssocWeight M t = 0 := fun t ht ↦
    hMlog.normAssocWeight_eq_zero_of_le ht.1.le (ht.2.trans hμ₁)
  have hsup_ge1 : sSup {x : ℝ | ∃ t > (0 : ℝ), x = t ^ j / Real.exp (normAssocWeight M t)} =
      sSup {x : ℝ | ∃ t ≥ (1 : ℝ), x = t ^ j / Real.exp (normAssocWeight M t)} := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨1, 1, zero_lt_one, by simp [hw_le_one 1 ⟨zero_lt_one, le_rfl⟩]⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      by_cases ht1 : 1 ≤ t
      · refine le_csSup ?_ ⟨t, ht1, rfl⟩
        refine ⟨M j, ?_⟩
        rintro _ ⟨s, hs, rfl⟩
        have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
        have := hMlog.pow_mul_exp_neg_normAssocWeight_le hp hs0 j
        rwa [hM.zero_eq, one_mul, Real.exp_neg, ← div_eq_mul_inv] at this
      · push Not at ht1
        rw [hw_le_one t ⟨ht, ht1.le⟩, Real.exp_zero, div_one]
        calc t ^ j ≤ 1 ^ j := pow_le_pow_left₀ ht.le ht1.le j
          _ = 1 ^ j / Real.exp (normAssocWeight M 1) := by
              rw [hw_le_one 1 ⟨zero_lt_one, le_rfl⟩]; simp
          _ ≤ sSup {x : ℝ | ∃ t ≥ (1 : ℝ), x = t ^ j / Real.exp (normAssocWeight M t)} := by
              refine le_csSup ?_ ⟨1, le_rfl, rfl⟩
              refine ⟨M j, ?_⟩
              rintro _ ⟨s, hs, rfl⟩
              have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
              have := hMlog.pow_mul_exp_neg_normAssocWeight_le hp hs0 j
              rwa [hM.zero_eq, one_mul, Real.exp_neg, ← div_eq_mul_inv] at this
    · refine csSup_le ⟨1, 1, le_rfl, by simp [hw_le_one 1 ⟨zero_lt_one, le_rfl⟩]⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      refine le_csSup ?_ ⟨t, lt_of_lt_of_le zero_lt_one ht, rfl⟩
      refine ⟨M j, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      have := hMlog.pow_mul_exp_neg_normAssocWeight_le hp hs j
      rwa [hM.zero_eq, one_mul, Real.exp_neg, ← div_eq_mul_inv] at this
  have hlog_eq : ∀ y ≥ (0 : ℝ),
      (j : ℝ) * y - normAssocWeight M (Real.exp y) =
        Real.log ((Real.exp y) ^ j / Real.exp (normAssocWeight M (Real.exp y))) := fun y _ ↦ by
    rw [Real.log_div (pow_pos (Real.exp_pos y) j).ne' (Real.exp_pos _).ne',
      Real.log_pow, Real.log_exp, Real.log_exp]
  have hbdd_y :
      BddAbove {v : ℝ | ∃ y ≥ (0 : ℝ), v = (j : ℝ) * y - normAssocWeight M (Real.exp y)} := by
    refine ⟨Real.log (M j), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [hlog_eq y hy]
    refine Real.log_le_log (div_pos (pow_pos (Real.exp_pos y) j) (Real.exp_pos _)) ?_
    have := hMlog.pow_mul_exp_neg_normAssocWeight_le hp (Real.exp_pos y) j
    rwa [hM.zero_eq, one_mul, Real.exp_neg, ← div_eq_mul_inv] at this
  have hsup_y :
      sSup {v : ℝ | ∃ y ≥ (0 : ℝ), v = (j : ℝ) * y - normAssocWeight M (Real.exp y)} =
        Real.log (sSup {x : ℝ | ∃ t ≥ (1 : ℝ), x = t ^ j / Real.exp (normAssocWeight M t)}) := by
    rw [← hsup_ge1, ← hdual]
    refine le_antisymm (csSup_le ⟨0, 0, le_rfl, by simp [hw_le_one 1 ⟨zero_lt_one, le_rfl⟩]⟩ ?_) ?_
    · rintro _ ⟨y, hy, rfl⟩
      rw [hlog_eq y hy]
      refine Real.log_le_log (div_pos (pow_pos (Real.exp_pos y) j) (Real.exp_pos _)) ?_
      have := hMlog.pow_mul_exp_neg_normAssocWeight_le hp (Real.exp_pos y) j
      rwa [hM.zero_eq, one_mul, Real.exp_neg, ← div_eq_mul_inv] at this
    · rw [hdual, hsup_ge1]
      have hge1 : 1 ≤ sSup {x : ℝ | ∃ t ≥ (1 : ℝ), x = t ^ j / Real.exp (normAssocWeight M t)} := by
        refine le_csSup ?_ ⟨1, le_rfl, by simp [hw_le_one 1 ⟨zero_lt_one, le_rfl⟩]⟩
        refine ⟨M j, ?_⟩
        rintro _ ⟨s, hs, rfl⟩
        have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
        have := hMlog.pow_mul_exp_neg_normAssocWeight_le hp hs0 j
        rwa [hM.zero_eq, one_mul, Real.exp_neg, ← div_eq_mul_inv] at this
      have hS_pos : 0 < sSup {x : ℝ | ∃ t ≥ (1 : ℝ), x = t ^ j / Real.exp (normAssocWeight M t)} :=
        lt_of_lt_of_le zero_lt_one hge1
      rw [Real.log_le_iff_le_exp hS_pos]
      refine csSup_le ⟨1, 1, le_rfl, by simp [hw_le_one 1 ⟨zero_lt_one, le_rfl⟩]⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
      have hy : 0 ≤ Real.log t := Real.log_nonneg ht
      have hmem : Real.log (t ^ j / Real.exp (normAssocWeight M t)) ≤
          sSup {v : ℝ | ∃ y ≥ (0 : ℝ), v = (j : ℝ) * y - normAssocWeight M (Real.exp y)} := by
        refine le_csSup hbdd_y ⟨Real.log t, hy, ?_⟩
        rw [hlog_eq (Real.log t) hy, Real.exp_log ht_pos]
      have hexp := Real.exp_le_exp.mpr hmem
      rwa [Real.exp_log (div_pos (pow_pos ht_pos j) (Real.exp_pos _))] at hexp
  rw [hsup_y, ← hsup_ge1]

private lemma bmtYoungConj_bmtLogPowerWeight {s x : ℝ} (hs : 1 < s) (hx : 0 ≤ x) :
    bmtYoungConj (bmtLogPowerWeight s) x =
      (s ^ (-(s - 1)⁻¹) - s ^ (-(s / (s - 1)))) * x ^ (s / (s - 1)) := by
  have hs0 : 0 < s := lt_trans zero_lt_one hs
  have hs1 : 0 < s - 1 := sub_pos.mpr hs
  have heval : ∀ y ≥ (0 : ℝ), bmtLogPowerWeight s (Real.exp y) = y ^ s := fun y hy ↦ by
    rw [bmtLogPowerWeight_apply, Real.log_exp, max_eq_right hy]
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [Real.zero_rpow (div_pos hs0 hs1).ne', mul_zero, bmtYoungConj_def]
    refine IsGreatest.csSup_eq ⟨⟨0, le_rfl, by simp [Real.zero_rpow hs0.ne']⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [heval y hy, zero_mul, zero_sub]
    exact neg_nonpos.mpr (Real.rpow_nonneg hy s)
  · let y₀ : ℝ := (x / s) ^ ((s - 1)⁻¹)
    have hy₀ : 0 < y₀ := Real.rpow_pos_of_pos (div_pos hx_pos hs0) _
    let f : ℝ → ℝ := fun y ↦ x * y - y ^ s
    have hderiv : ∀ y > (0 : ℝ), HasDerivAt f (x - s * y ^ (s - 1)) y := fun y hy ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ x * y) x y := by
        simpa using (hasDerivAt_id y).const_mul x
      have h2 : HasDerivAt (fun y : ℝ ↦ y ^ s) (s * y ^ (s - 1)) y := Real.hasDerivAt_rpow_const
        (Or.inl hy.ne')
      exact h1.sub h2
    have hcont : ContinuousOn f (Set.Ici 0) :=
      (continuous_const.mul continuous_id).sub
        ((continuous_id : Continuous fun y : ℝ ↦ y).rpow_const fun _ ↦ Or.inr hs0.le)
        |>.continuousOn
    have hmax : ∀ y ≥ (0 : ℝ), f y ≤ f y₀ := fun y hy ↦ by
      rcases lt_trichotomy y y₀ with hlt | rfl | hgt
      · have hinc : ∀ z ∈ Set.Ioo y y₀, 0 ≤ deriv f z := fun z hz ↦ by
          have hz_pos : 0 < z := lt_of_le_of_lt hy hz.1
          rw [(hderiv z hz_pos).deriv, sub_nonneg]
          have hpow : z ^ (s - 1) ≤ y₀ ^ (s - 1) :=
            Real.rpow_le_rpow hz_pos.le hz.2.le hs1.le
          have hy₀_pow : y₀ ^ (s - 1) = x / s := by
            dsimp only [y₀]; rw [← Real.rpow_mul (div_pos hx_pos hs0).le,
              inv_mul_cancel₀ hs1.ne', Real.rpow_one]
          rw [hy₀_pow] at hpow
          exact (mul_le_mul_of_nonneg_left hpow hs0.le).trans_eq (mul_div_cancel₀ x hs0.ne')
        exact monotoneOn_of_deriv_nonneg (convex_Icc y y₀)
          (hcont.mono fun _ hz ↦ hy.trans hz.1)
          (fun z hz ↦ by
            rw [interior_Icc] at hz
            exact (hderiv z (lt_of_le_of_lt hy hz.1)).differentiableAt.differentiableWithinAt)
          (fun z hz ↦ by rw [interior_Icc] at hz; exact hinc z hz)
          (Set.left_mem_Icc.mpr hlt.le) (Set.right_mem_Icc.mpr hlt.le) hlt.le
      · exact le_rfl
      · have hdec : ∀ z ∈ Set.Ioo y₀ y, deriv f z ≤ 0 := fun z hz ↦ by
          have hz_pos : 0 < z := lt_trans hy₀ hz.1
          rw [(hderiv z hz_pos).deriv, sub_nonpos]
          have hpow : y₀ ^ (s - 1) ≤ z ^ (s - 1) :=
            Real.rpow_le_rpow hy₀.le hz.1.le hs1.le
          have hy₀_pow : y₀ ^ (s - 1) = x / s := by
            dsimp only [y₀]; rw [← Real.rpow_mul (div_pos hx_pos hs0).le,
              inv_mul_cancel₀ hs1.ne', Real.rpow_one]
          rw [hy₀_pow] at hpow
          exact (mul_div_cancel₀ x hs0.ne').symm.trans_le
            (mul_le_mul_of_nonneg_left hpow hs0.le)
        exact antitoneOn_of_deriv_nonpos (convex_Icc y₀ y)
          (hcont.mono fun _ hz ↦ hy₀.le.trans hz.1)
          (fun z hz ↦ by
            rw [interior_Icc] at hz
            exact (hderiv z (lt_trans hy₀ hz.1)).differentiableAt.differentiableWithinAt)
          (fun z hz ↦ by rw [interior_Icc] at hz; exact hdec z hz)
          (Set.left_mem_Icc.mpr hgt.le) (Set.right_mem_Icc.mpr hgt.le) hgt.le
    have hval : f y₀ = (s ^ (-(s - 1)⁻¹) - s ^ (-(s / (s - 1)))) * x ^ (s / (s - 1)) := by
      have hexp1 : 1 + (s - 1)⁻¹ = s / (s - 1) := by field_simp [hs1.ne']; ring
      have hexp2 : s * (s - 1)⁻¹ = s / (s - 1) := by ring
      have hy₀_s : y₀ ^ s = (x / s) ^ (s / (s - 1)) := by
        dsimp only [y₀]
        rw [← Real.rpow_mul (div_pos hx_pos hs0).le, mul_comm _ s, hexp2]
      have hxy₀ : x * y₀ = s ^ (-(s - 1)⁻¹) * x ^ (s / (s - 1)) := by
        dsimp only [y₀]
        rw [Real.div_rpow hx_pos.le hs0.le, div_eq_mul_inv, ← mul_assoc,
          mul_comm x (x ^ (s - 1)⁻¹), mul_comm (x ^ (s - 1)⁻¹) x,
          ← Real.rpow_one_add' hx_pos.le (by rw [hexp1]; exact (div_pos hs0 hs1).ne'),
          hexp1, ← Real.rpow_neg hs0.le]
        ring
      have hdiv_s : (x / s) ^ (s / (s - 1)) = s ^ (-(s / (s - 1))) * x ^ (s / (s - 1)) := by
        rw [Real.div_rpow hx_pos.le hs0.le, div_eq_mul_inv, ← Real.rpow_neg hs0.le, mul_comm]
      dsimp only [f]
      rw [hy₀_s, hxy₀, hdiv_s]; ring
    rw [bmtYoungConj_def, ← hval]
    refine IsGreatest.csSup_eq ⟨⟨y₀, hy₀.le, by rw [heval y₀ hy₀.le]⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [heval y hy]
    exact hmax y hy

/-- Exact formula for the associated weight matrix of `ω_s(t) = (max 0 (log t))^s` (`s > 1`):
`W^{(ℓ)}_j = exp ((s^{-(s-1)⁻¹} - s^{-s/(s-1)}) * ℓ^{(s-1)⁻¹} * j^{s/(s-1)})`. -/
theorem bmtMatrixSeq_bmtLogPowerWeight {s l : ℝ} (hs : 1 < s) (hl : 0 < l) (j : ℕ) :
    bmtMatrixSeq (bmtLogPowerWeight s) l j =
      Real.exp ((s ^ (-(s - 1)⁻¹) - s ^ (-(s / (s - 1)))) *
        l ^ ((s - 1)⁻¹) * (j : ℝ) ^ (s / (s - 1))) := by
  have hs1 : 0 < s - 1 := sub_pos.mpr hs
  rw [bmtMatrixSeq_def, bmtYoungConj_bmtLogPowerWeight hs (mul_nonneg hl.le (Nat.cast_nonneg j)),
    Real.mul_rpow hl.le (Nat.cast_nonneg j)]
  congr 1
  have hpow : l⁻¹ * l ^ (s / (s - 1)) = l ^ ((s - 1)⁻¹) := by
    rw [← Real.rpow_neg_one l, ← Real.rpow_add hl]
    congr 1; field_simp [hs1.ne']; ring
  calc l⁻¹ * ((s ^ (-(s - 1)⁻¹) - s ^ (-(s / (s - 1)))) *
          (l ^ (s / (s - 1)) * (j : ℝ) ^ (s / (s - 1))))
      = (s ^ (-(s - 1)⁻¹) - s ^ (-(s / (s - 1)))) *
          (l⁻¹ * l ^ (s / (s - 1))) * (j : ℝ) ^ (s / (s - 1)) := by ring
    _ = (s ^ (-(s - 1)⁻¹) - s ^ (-(s / (s - 1)))) *
          l ^ ((s - 1)⁻¹) * (j : ℝ) ^ (s / (s - 1)) := by rw [hpow]

/-- At `s = 2`, the associated weight matrix of `ω_2` consists precisely of the `q`-Gevrey
sequences: `W^{(ℓ)}_j = (exp (ℓ / 4)) ^ (j ^ 2)` for all `ℓ > 0` and `j : ℕ`. -/
theorem bmtMatrixSeq_bmtLogPowerWeight_two {l : ℝ} (hl : 0 < l) (j : ℕ) :
    bmtMatrixSeq (bmtLogPowerWeight 2) l j = (Real.exp (l / 4)) ^ (j ^ 2) := by
  rw [bmtMatrixSeq_bmtLogPowerWeight (by norm_num : (1 : ℝ) < 2) hl j, ← Real.exp_nsmul]
  congr 1
  rw [nsmul_eq_mul, Nat.cast_pow]
  norm_num [Real.rpow_two]
  ring

theorem bmtMatrixSeq_bmtLogPowerWeight_isWeightSeq {s l : ℝ} (hs : 1 < s) (hl : 0 < l) :
    IsWeightSeq (bmtMatrixSeq (bmtLogPowerWeight s) l) := by
  let R := s ^ (-(s - 1)⁻¹) - s ^ (-(s / (s - 1)))
  have hs0 : 0 < s := lt_trans zero_lt_one hs
  have hs1 : 0 < s - 1 := sub_pos.mpr hs
  have hR_pos : 0 < R := by
    dsimp only [R]
    rw [sub_pos]
    refine Real.rpow_lt_rpow_of_exponent_lt hs ?_
    rw [neg_lt_neg_iff, div_eq_mul_inv, lt_mul_iff_one_lt_left (inv_pos.mpr hs1)]
    exact hs
  let c := R * l ^ ((s - 1)⁻¹)
  have hc_pos : 0 < c := mul_pos hR_pos (Real.rpow_pos_of_pos hl _)
  have hW : ∀ j : ℕ, bmtMatrixSeq (bmtLogPowerWeight s) l j =
      Real.exp (c * (j : ℝ) ^ (s / (s - 1))) := fun j ↦ by
    rw [bmtMatrixSeq_bmtLogPowerWeight hs hl j]
  have hexp_ge1 : 1 < s / (s - 1) := by rw [lt_div_iff₀ hs1]; linarith
  have hexp_pos : 0 < s / (s - 1) := lt_trans zero_lt_one hexp_ge1
  refine ⟨by simp [hW 0, Real.zero_rpow hexp_pos.ne'], ?_, ?_⟩
  · intro a b hab
    rw [hW a, hW b, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg a) (Nat.cast_le.mpr hab) hexp_pos.le) hc_pos.le
  · intro k hk
    rw [hW k, hW (k - 1), hW (k + 1), ← Real.exp_nsmul, ← Real.exp_add, Real.exp_le_exp]
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ (s / (s - 1))) :=
      convexOn_rpow hexp_ge1.le
    have hmid := hconv.2 (Set.mem_Ici.mpr (Nat.cast_nonneg (k - 1)))
      (Set.mem_Ici.mpr (Nat.cast_nonneg (k + 1))) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hlin : (1 / 2 : ℝ) • ((k - 1 : ℕ) : ℝ) + (1 / 2 : ℝ) • ((k + 1 : ℕ) : ℝ) = (k : ℝ) := by
      rw [smul_eq_mul, smul_eq_mul, Nat.cast_sub hk, Nat.cast_add, Nat.cast_one]; ring
    rw [hlin, smul_eq_mul, smul_eq_mul] at hmid
    rw [two_nsmul]
    linarith [mul_le_mul_of_nonneg_left hmid hc_pos.le]

theorem bmtMatrixSeq_bmtLogPowerWeight_isProperWeight {s l : ℝ} (hs : 1 < s) (hl : 0 < l) :
    IsProperWeight (bmtMatrixSeq (bmtLogPowerWeight s) l) := by
  let R := s ^ (-(s - 1)⁻¹) - s ^ (-(s / (s - 1)))
  have hs1 : 0 < s - 1 := sub_pos.mpr hs
  have hR_pos : 0 < R := by
    dsimp only [R]; rw [sub_pos]
    refine Real.rpow_lt_rpow_of_exponent_lt hs ?_
    rw [neg_lt_neg_iff, div_eq_mul_inv, lt_mul_iff_one_lt_left (inv_pos.mpr hs1)]
    exact hs
  let c := R * l ^ ((s - 1)⁻¹)
  have hc_pos : 0 < c := mul_pos hR_pos (Real.rpow_pos_of_pos hl _)
  have hexp_gt1 : 1 < s / (s - 1) := by rw [lt_div_iff₀ hs1]; linarith
  have hexp_sub_pos : 0 < s / (s - 1) - 1 := sub_pos.mpr hexp_gt1
  rw [isProperWeight_iff, tendsto_atTop_atTop]
  intro b
  have htend : Tendsto (fun j : ℕ ↦ Real.exp (c * (j : ℝ) ^ (s / (s - 1) - 1))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hc_pos
      ((tendsto_rpow_atTop hexp_sub_pos).comp tendsto_natCast_atTop_atTop))
  rcases tendsto_atTop_atTop.mp htend b with ⟨K, hK⟩
  refine ⟨max K 1, fun k hk ↦ (hK k ((le_max_left K 1).trans hk)).trans_eq ?_⟩
  have hk1 : 1 ≤ k := (le_max_right K 1).trans hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  rw [bmtMatrixSeq_bmtLogPowerWeight hs hl k, ← Real.exp_mul]
  congr 1
  have hpow : (k : ℝ) ^ (s / (s - 1)) * (k : ℝ)⁻¹ = (k : ℝ) ^ (s / (s - 1) - 1) := by
    rw [← Real.rpow_neg_one (k : ℝ), ← Real.rpow_add hk_pos, ← sub_eq_add_neg]
  dsimp only [c, R]
  rw [← hpow]; ring

/-- Classic equivalence `\eqref{goodequivalenceclassic}`: for every `ℓ > 0` and all `t ≥ 0`,
`ℓ * ω_{W^{(ℓ)}}(t) ≤ ω_2(t) ≤ 2 * ℓ * ω_{W^{(ℓ)}}(t) + D_ℓ`, with `D_ℓ = ℓ ^ 2 / 16 + 1`. -/
theorem normAssocWeight_bmtLogPowerWeight_two_equiv {l : ℝ} (hl : 0 < l) :
    ∃ D > (0 : ℝ), ∀ t ≥ (0 : ℝ),
      l * normAssocWeight (bmtMatrixSeq (bmtLogPowerWeight 2) l) t ≤ bmtLogPowerWeight 2 t ∧
      bmtLogPowerWeight 2 t ≤
        2 * l * normAssocWeight (bmtMatrixSeq (bmtLogPowerWeight 2) l) t + D := by
  let W := bmtMatrixSeq (bmtLogPowerWeight 2) l
  have hW_ws : IsWeightSeq W := bmtMatrixSeq_bmtLogPowerWeight_isWeightSeq (by norm_num) hl
  have hW_prop : IsProperWeight W :=
    bmtMatrixSeq_bmtLogPowerWeight_isProperWeight (by norm_num) hl
  have hW_eq : ∀ j : ℕ, W j = Real.exp ((l / 4) * (j : ℝ) ^ 2) := fun j ↦ by
    dsimp only [W]
    rw [bmtMatrixSeq_bmtLogPowerWeight_two hl j, ← Real.exp_nsmul]; congr 1
    rw [nsmul_eq_mul, Nat.cast_pow]; ring
  refine ⟨l ^ 2 / 16 + 1, by positivity, fun t ht ↦ ?_⟩
  by_cases ht1 : t ≤ 1
  · have hq1 : 1 ≤ weightQuot W 1 := by
      rw [weightQuot_succ, one_le_div (hW_ws.pos 0)]
      exact hW_ws.monotone (Nat.zero_le 1)
    have hw0 : normAssocWeight W t = 0 :=
      hW_ws.toIsLogConvexWeight.normAssocWeight_eq_zero_of_le ht (ht1.trans hq1)
    rw [hw0, bmtLogPowerWeight_eq_zero_of_le_one (by norm_num) ht ht1]
    constructor <;> linarith [sq_nonneg l]
  · push Not at ht1
    have ht_pos : 0 < t := lt_trans zero_lt_one ht1
    have hlog_pos : 0 < Real.log t := Real.log_pos ht1
    have hω2 : bmtLogPowerWeight 2 t = (Real.log t) ^ 2 := by
      rw [bmtLogPowerWeight_eq_rpow_of_one_le ht1.le]; norm_cast
    rw [hω2]
    have hterm : ∀ j : ℕ, l * Real.log (t ^ j / (W j / W 0)) =
        (Real.log t) ^ 2 - ((l / 2) * (j : ℝ) - Real.log t) ^ 2 := fun j ↦ by
      rw [hW_ws.zero_eq, div_one, Real.log_div (pow_pos ht_pos j).ne' (hW_ws.pos j).ne',
        Real.log_pow, hW_eq j, Real.log_exp]
      ring
    have hleft : l * normAssocWeight W t ≤ (Real.log t) ^ 2 := by
      rw [← le_div_iff₀' hl, normAssocWeight_def, assocWeight_def]
      refine ciSup_le fun j ↦ ?_
      rw [le_div_iff₀' hl, hterm j]
      linarith [sq_nonneg ((l / 2) * (j : ℝ) - Real.log t)]
    have hright : (Real.log t) ^ 2 ≤ 2 * l * normAssocWeight W t + (l ^ 2 / 16 + 1) := by
      let y := 2 * Real.log t / l
      have hy0 : 0 ≤ y := div_nonneg (mul_nonneg (by norm_num) hlog_pos.le) hl.le
      let k : ℕ := Nat.floor (y + 1 / 2)
      have hk_lo : y - 1 / 2 ≤ (k : ℝ) := by
        have := Nat.lt_floor_add_one (y + 1 / 2)
        dsimp only [k]; linarith
      have hk_hi : (k : ℝ) ≤ y + 1 / 2 := Nat.floor_le (by linarith)
      have hdiff : |(l / 2) * (k : ℝ) - Real.log t| ≤ l / 4 := by
        have hlin : (l / 2) * (k : ℝ) - Real.log t = (l / 2) * ((k : ℝ) - y) := by
          dsimp only [y]; field_simp [hl.ne']
        rw [hlin, abs_mul, abs_of_pos (by positivity : 0 < l / 2)]
        have habs : |(k : ℝ) - y| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        nlinarith
      have hsq : ((l / 2) * (k : ℝ) - Real.log t) ^ 2 ≤ l ^ 2 / 16 := by
        calc ((l / 2) * (k : ℝ) - Real.log t) ^ 2
            = |(l / 2) * (k : ℝ) - Real.log t| ^ 2 := (sq_abs _).symm
          _ ≤ (l / 4) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
          _ = l ^ 2 / 16 := by ring
      have hle_k : Real.log (t ^ k / (W k / W 0)) ≤ normAssocWeight W t :=
        hW_ws.toIsLogConvexWeight.le_normAssocWeight hW_prop ht_pos k
      have hl_ge : (Real.log t) ^ 2 - l ^ 2 / 16 ≤ l * normAssocWeight W t := by
        have := mul_le_mul_of_nonneg_left hle_k hl.le
        rw [hterm k] at this
        linarith
      have hw_nn : 0 ≤ normAssocWeight W t :=
        hW_ws.toIsLogConvexWeight.normAssocWeight_nonneg hW_prop ht
      nlinarith
    exact ⟨hleft, hright⟩

end

end Ultradifferentiable

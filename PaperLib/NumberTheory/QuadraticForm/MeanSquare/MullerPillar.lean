module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.QuadraticForm.MeanSquare.Defs

import PaperLib.NumberTheory.QuadraticForm.MeanSquare.BinaryAsymptotic
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# W. Müller's Mean-Square Theorem for Quadratic Form Representation Numbers

This module provides W. Müller's (1992) mean-square asymptotic theorem (*Monatsh. Math.* **113**,
121–159, Theorem 6.1) on canonical `Matrix (Fin m) (Fin m) ℤ` half-Gram carriers for primitive even
positive-definite symmetric integer Gram matrices in `m ≥ 3` and `m = 2` variables, together with
ergonomic corollaries for `Icc 0 ⌊x⌋₊` sums, asymptotic equivalences, and
`TauCeti.BinaryQuadraticForm ℤ`.

The binary case (`m = 2`) and all of its corollaries are proved unconditionally under standard Lean
axioms via `PaperLib.NumberTheory.QuadraticForm.MeanSquare.BinaryAsymptotic`; the
higher-dimensional case (`m ≥ 3`) remains a registered megatheorem pillar with
`@[megatheorem_corollary]` corollaries.

## Main declarations

* `ModularForm.muller_gramReprCount_sq_sum_higher`: W. Müller's Theorem 6.1 (`m ≥ 3`) for primitive
  even positive-definite Gram matrices `Q : Matrix (Fin m) (Fin m) ℤ`, yielding `B > 0` with
  `∑_{1 ≤ n ≤ ⌊x⌋₊} r_Q(n)^2 = B x^(m - 1) + O(x^((m - 1)(4 m - 5) / (4 m - 3)))`.
* `ModularForm.muller_gramReprCount_sq_sum_binary`: unconditional proof of W. Müller's Theorem 6.1
  (`m = 2`) for primitive even positive-definite Gram matrices `Q : Matrix (Fin 2) (Fin 2) ℤ`,
  yielding `∑_{1 ≤ n ≤ ⌊x⌋₊} r_Q(n)^2 = mullerBinaryConst Q.det.natAbs * x * log x + O(x)`.
* `ModularForm.muller_gramReprCount_sq_sum_Icc_zero_higher`,
  `ModularForm.muller_gramReprCount_sq_sum_Icc_zero_binary`: `Icc 0 ⌊x⌋₊` summatory corollaries.
* `ModularForm.muller_gramReprCount_sq_sum_isEquivalent_higher`,
  `ModularForm.muller_gramReprCount_sq_sum_isEquivalent_binary`,
  `ModularForm.tendsto_gramReprCount_sq_sum_div_higher`,
  `ModularForm.tendsto_gramReprCount_sq_sum_div_binary`: `Asymptotics.IsEquivalent` and `Tendsto`
  leading-order corollaries.
* `TauCeti.BinaryQuadraticForm.muller_reprCount_sq_sum`,
  `TauCeti.BinaryQuadraticForm.muller_reprCount_sq_sum_Icc_zero`,
  `TauCeti.BinaryQuadraticForm.muller_reprCount_sq_sum_isEquivalent`: unconditional corollaries for
  primitive positive-definite binary quadratic forms `f : TauCeti.BinaryQuadraticForm ℤ`.

## References

* Zhipeng Lu, Xianchang Meng, *Asymptotic estimate on the distance energy of lattices*,
  arXiv:2211.12682 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

open Asymptotics Filter Finset Matrix
open scoped Real Topology

namespace ModularForm

/-- **W. Müller's mean-square theorem in dimension `m ≥ 3`** (*Monatsh. Math.* **113** (1992),
121–159, Theorem 6.1): for every primitive even positive-definite symmetric integer Gram matrix
`Q : Matrix (Fin m) (Fin m) ℤ` in `m ≥ 3` variables, there exists `B > 0` such that
`∑_{1 ≤ n ≤ ⌊x⌋₊} r_Q(n)^2 = B x^(m - 1) + O(x^((m - 1)(4 m - 5) / (4 m - 3)))` as `x → ∞`. -/
megatheorem muller_gramReprCount_sq_sum_higher {m : ℕ} (hm : 3 ≤ m)
    {Q : Matrix (Fin m) (Fin m) ℤ} (hQ : IsPrimitiveEvenPosDefGram Q) :
    ∃ B : ℝ, 0 < B ∧
      (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (gramReprCount Q n : ℝ) ^ 2) - B * x ^ (m - 1))
        =O[Filter.atTop]
          (fun x : ℝ ↦ x ^ (((m : ℝ) - 1) * (4 * (m : ℝ) - 5) / (4 * (m : ℝ) - 3)))

/-- **W. Müller's binary mean-square theorem (`m = 2`)** (*Monatsh. Math.* **113** (1992),
121–159, Theorem 6.1), proved unconditionally under standard Lean axioms: for every primitive even
positive-definite symmetric integer Gram matrix `Q : Matrix (Fin 2) (Fin 2) ℤ`,
`∑_{1 ≤ n ≤ ⌊x⌋₊} r_Q(n)^2 = mullerBinaryConst Q.det.natAbs * x * log x + O(x)` as `x → ∞`. -/
theorem muller_gramReprCount_sq_sum_binary {Q : Matrix (Fin 2) (Fin 2) ℤ}
    (hQ : IsPrimitiveEvenPosDefGram Q) :
    (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (gramReprCount Q n : ℝ) ^ 2) -
        mullerBinaryConst Q.det.natAbs * x * Real.log x)
      =O[Filter.atTop] (fun x : ℝ ↦ x) :=
  isBigO_sum_gramReprCount_sq_binary hQ

private theorem sum_Icc_zero_eq_one_add_sum_Icc_one {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℤ}
    (hQ : IsEvenPosDefGram Q) (x : ℝ) :
    (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, (gramReprCount Q n : ℝ) ^ 2) =
      1 + ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (gramReprCount Q n : ℝ) ^ 2 := by
  rw [← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le ⌊x⌋₊),
    Finset.sum_insert (by simp), zero_add, gramReprCount_zero hQ, Nat.cast_one, one_pow]

/-- `Icc 0 ⌊x⌋₊` summatory version of `ModularForm.muller_gramReprCount_sq_sum_higher` (`m ≥ 3`).
-/
@[megatheorem_corollary]
theorem muller_gramReprCount_sq_sum_Icc_zero_higher {m : ℕ} (hm : 3 ≤ m)
    {Q : Matrix (Fin m) (Fin m) ℤ} (hQ : IsPrimitiveEvenPosDefGram Q) :
    ∃ B : ℝ, 0 < B ∧
      (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, (gramReprCount Q n : ℝ) ^ 2) - B * x ^ (m - 1))
        =O[Filter.atTop]
          (fun x : ℝ ↦ x ^ (((m : ℝ) - 1) * (4 * (m : ℝ) - 5) / (4 * (m : ℝ) - 3))) := by
  obtain ⟨B, hB, hO⟩ := muller_gramReprCount_sq_sum_higher hm hQ
  refine ⟨B, hB, ?_⟩
  set e : ℝ := ((m : ℝ) - 1) * (4 * (m : ℝ) - 5) / (4 * (m : ℝ) - 3)
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have he_pos : 0 ≤ e := by
    dsimp [e]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hconst : (fun _ : ℝ ↦ (1 : ℝ)) =O[Filter.atTop] (fun x : ℝ ↦ x ^ e) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [Real.norm_eq_abs, abs_one, one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) e)]
    exact Real.one_le_rpow hx he_pos
  refine (hconst.add hO).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x _
  rw [sum_Icc_zero_eq_one_add_sum_Icc_one hQ.isEvenPosDefGram x]
  ring

/-- `Icc 0 ⌊x⌋₊` summatory version of `ModularForm.muller_gramReprCount_sq_sum_binary` (`m = 2`).
-/
theorem muller_gramReprCount_sq_sum_Icc_zero_binary {Q : Matrix (Fin 2) (Fin 2) ℤ}
    (hQ : IsPrimitiveEvenPosDefGram Q) :
    (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, (gramReprCount Q n : ℝ) ^ 2) -
        mullerBinaryConst Q.det.natAbs * x * Real.log x)
      =O[Filter.atTop] (fun x : ℝ ↦ x) := by
  have hO := muller_gramReprCount_sq_sum_binary hQ
  have hconst : (fun _ : ℝ ↦ (1 : ℝ)) =O[Filter.atTop] (fun x : ℝ ↦ x) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [Real.norm_eq_abs, abs_one, one_mul, Real.norm_of_nonneg (zero_le_one.trans hx)]
    exact hx
  refine (hconst.add hO).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x _
  rw [sum_Icc_zero_eq_one_add_sum_Icc_one hQ.isEvenPosDefGram x]
  ring

/-- Leading-order asymptotic equivalence (`~`) in dimension `m ≥ 3` from W. Müller's Theorem 6.1.
-/
@[megatheorem_corollary]
theorem muller_gramReprCount_sq_sum_isEquivalent_higher {m : ℕ} (hm : 3 ≤ m)
    {Q : Matrix (Fin m) (Fin m) ℤ} (hQ : IsPrimitiveEvenPosDefGram Q) :
    ∃ B : ℝ, 0 < B ∧
      (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (gramReprCount Q n : ℝ) ^ 2)
        ~[Filter.atTop] (fun x : ℝ ↦ B * x ^ (m - 1)) := by
  obtain ⟨B, hB, hO⟩ := muller_gramReprCount_sq_sum_higher hm hQ
  refine ⟨B, hB, ?_⟩
  rw [Asymptotics.IsEquivalent]
  set e : ℝ := ((m : ℝ) - 1) * (4 * (m : ℝ) - 5) / (4 * (m : ℝ) - 3)
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have he_lt : e < ((m - 1 : ℕ) : ℝ) := by
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast]
    dsimp [e]
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  have ho_pow : (fun x : ℝ ↦ x ^ e) =o[Filter.atTop] (fun x : ℝ ↦ x ^ (m - 1)) := by
    rw [Asymptotics.isLittleO_iff_tendsto' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx h0
      exact absurd h0 (pow_ne_zero _ hx.ne'))]
    have hdiff : 0 < ((m - 1 : ℕ) : ℝ) - e := sub_pos.mpr he_lt
    have hlim : Tendsto (fun x : ℝ ↦ (x ^ (((m - 1 : ℕ) : ℝ) - e))⁻¹) Filter.atTop (𝓝 0) :=
      (tendsto_rpow_atTop hdiff).inv_tendsto_atTop
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [← Real.rpow_natCast x (m - 1), ← Real.rpow_neg hx.le, ← Real.rpow_sub hx]
    congr 1; ring
  exact hO.trans_isLittleO (ho_pow.const_mul_right hB.ne')

/-- Ratio limit corollary in dimension `m ≥ 3` from W. Müller's Theorem 6.1. -/
@[megatheorem_corollary]
theorem tendsto_gramReprCount_sq_sum_div_higher {m : ℕ} (hm : 3 ≤ m)
    {Q : Matrix (Fin m) (Fin m) ℤ} (hQ : IsPrimitiveEvenPosDefGram Q) :
    ∃ B : ℝ, 0 < B ∧
      Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (gramReprCount Q n : ℝ) ^ 2) / x ^ (m - 1))
        Filter.atTop (𝓝 B) := by
  obtain ⟨B, hB, heq⟩ := muller_gramReprCount_sq_sum_isEquivalent_higher hm hQ
  refine ⟨B, hB, ?_⟩
  have hB0 : B ≠ 0 := hB.ne'
  have hz : ∀ᶠ x : ℝ in Filter.atTop, B * x ^ (m - 1) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact mul_ne_zero hB0 (pow_ne_zero _ hx.ne')
  have hlim := ((Asymptotics.isEquivalent_iff_tendsto_one hz).mp heq).const_mul B
  rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
  dsimp [Pi.div_apply]
  field_simp

/-- Leading-order asymptotic equivalence (`~`) in dimension `m = 2` from W. Müller's Theorem 6.1.
-/
theorem muller_gramReprCount_sq_sum_isEquivalent_binary {Q : Matrix (Fin 2) (Fin 2) ℤ}
    (hQ : IsPrimitiveEvenPosDefGram Q) :
    (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (gramReprCount Q n : ℝ) ^ 2)
      ~[Filter.atTop] (fun x : ℝ ↦ mullerBinaryConst Q.det.natAbs * x * Real.log x) := by
  rw [Asymptotics.IsEquivalent]
  have hO := muller_gramReprCount_sq_sum_binary hQ
  have hdet : 1 ≤ Q.det.natAbs := by
    have hp := hQ.isEvenPosDefGram.det_pos; omega
  have hA : mullerBinaryConst Q.det.natAbs ≠ 0 := (mullerBinaryConst_pos hdet).ne'
  have ho : (fun x : ℝ ↦ x) =o[Filter.atTop]
      (fun x : ℝ ↦ mullerBinaryConst Q.det.natAbs * x * Real.log x) := by
    rw [Asymptotics.isLittleO_iff_tendsto' (by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx h0
      have hx0 : 0 < x := zero_lt_one.trans hx
      have hlog : 0 < Real.log x := Real.log_pos hx
      exact absurd h0 (mul_ne_zero (mul_ne_zero hA hx0.ne') hlog.ne'))]
    have hlim : Tendsto (fun x : ℝ ↦ (mullerBinaryConst Q.det.natAbs * Real.log x)⁻¹)
        Filter.atTop (𝓝 0) :=
      ((Real.tendsto_log_atTop.const_mul_atTop (mullerBinaryConst_pos hdet)).inv_tendsto_atTop)
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : x ≠ 0 := (zero_lt_one.trans hx).ne'
    field_simp
  exact hO.trans_isLittleO ho

/-- Ratio limit corollary in dimension `m = 2` from W. Müller's Theorem 6.1. -/
theorem tendsto_gramReprCount_sq_sum_div_binary {Q : Matrix (Fin 2) (Fin 2) ℤ}
    (hQ : IsPrimitiveEvenPosDefGram Q) :
    Tendsto (fun x : ℝ ↦
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (gramReprCount Q n : ℝ) ^ 2) / (x * Real.log x))
      Filter.atTop (𝓝 (mullerBinaryConst Q.det.natAbs)) := by
  have heq := muller_gramReprCount_sq_sum_isEquivalent_binary hQ
  have hdet : 1 ≤ Q.det.natAbs := by have hp := hQ.isEvenPosDefGram.det_pos; omega
  have hA : mullerBinaryConst Q.det.natAbs ≠ 0 := (mullerBinaryConst_pos hdet).ne'
  have hz : ∀ᶠ x : ℝ in Filter.atTop, mullerBinaryConst Q.det.natAbs * x * Real.log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact mul_ne_zero (mul_ne_zero hA (zero_lt_one.trans hx).ne') (Real.log_pos hx).ne'
  have hlim := ((Asymptotics.isEquivalent_iff_tendsto_one hz).mp heq).const_mul
    (mullerBinaryConst Q.det.natAbs)
  rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x _
  dsimp [Pi.div_apply]
  field_simp

end ModularForm

namespace TauCeti.BinaryQuadraticForm

/-- **W. Müller's binary mean-square theorem for `TauCeti.BinaryQuadraticForm ℤ`** (proved
unconditionally under standard Lean axioms): for every primitive positive-definite integral binary
quadratic form `f` (`0 < f.a`, `f.discrim < 0`, `f.IsPrimitive`),
`∑_{1 ≤ n ≤ ⌊x⌋₊} (f.reprCount n)^2 = mullerBinaryConst (-f.discrim).natAbs * x * log x + O(x)`. -/
theorem muller_reprCount_sq_sum {f : BinaryQuadraticForm ℤ} (ha : 0 < f.a) (hD : f.discrim < 0)
    (hf : f.IsPrimitive) :
    (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (f.reprCount n : ℝ) ^ 2) -
        ModularForm.mullerBinaryConst (-f.discrim).natAbs * x * Real.log x)
      =O[Filter.atTop] (fun x : ℝ ↦ x) := by
  have hprim : ModularForm.IsPrimitiveEvenPosDefGram f.evenGram :=
    isPrimitiveEvenPosDefGram_evenGram.mpr ⟨ha, hD, hf⟩
  have hO := ModularForm.muller_gramReprCount_sq_sum_binary hprim
  simpa only [gramReprCount_evenGram ha hD, det_evenGram] using hO

/-- `Icc 0 ⌊x⌋₊` summatory version of `TauCeti.BinaryQuadraticForm.muller_reprCount_sq_sum`. -/
theorem muller_reprCount_sq_sum_Icc_zero {f : BinaryQuadraticForm ℤ} (ha : 0 < f.a)
    (hD : f.discrim < 0) (hf : f.IsPrimitive) :
    (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, (f.reprCount n : ℝ) ^ 2) -
        ModularForm.mullerBinaryConst (-f.discrim).natAbs * x * Real.log x)
      =O[Filter.atTop] (fun x : ℝ ↦ x) := by
  have hprim : ModularForm.IsPrimitiveEvenPosDefGram f.evenGram :=
    isPrimitiveEvenPosDefGram_evenGram.mpr ⟨ha, hD, hf⟩
  have hO := ModularForm.muller_gramReprCount_sq_sum_Icc_zero_binary hprim
  simpa only [gramReprCount_evenGram ha hD, det_evenGram] using hO

/-- Leading-order asymptotic equivalence (`~`) for `f.reprCount` of a primitive positive-definite
integral binary quadratic form `f`. -/
theorem muller_reprCount_sq_sum_isEquivalent {f : BinaryQuadraticForm ℤ} (ha : 0 < f.a)
    (hD : f.discrim < 0) (hf : f.IsPrimitive) :
    (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (f.reprCount n : ℝ) ^ 2)
      ~[Filter.atTop]
        (fun x : ℝ ↦ ModularForm.mullerBinaryConst (-f.discrim).natAbs * x * Real.log x) := by
  have hprim : ModularForm.IsPrimitiveEvenPosDefGram f.evenGram :=
    isPrimitiveEvenPosDefGram_evenGram.mpr ⟨ha, hD, hf⟩
  have heq := ModularForm.muller_gramReprCount_sq_sum_isEquivalent_binary hprim
  simpa only [gramReprCount_evenGram ha hD, det_evenGram] using heq

end TauCeti.BinaryQuadraticForm

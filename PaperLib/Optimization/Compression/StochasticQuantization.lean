/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Compression.Contractive
public import Mathlib.Basic.Real.Sign

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Multi-Level Stochastic Quantization (QSGD) Compressors

Reusable theory of multi-level stochastic quantization (`QSGD`) compression operators on
finite-dimensional real Euclidean spaces `EuclideanSpace ℝ ι` (`[Fintype ι]`), formalized under
standard Lean axioms:

- **Uniform probability measures on `[0, 1]` and `[0, 1]^ι`**:
  `Optimization.unitIntervalMeasure` (`volume.restrict (Set.Icc 0 1)`) and its finite product
  measure `Optimization.unitCubeMeasure ι`, together with `IsProbabilityMeasure` instances and
  exact scalar expectation and variance identities for randomized floor rounding `⌊r + ξ⌋`.
- **QSGD scaling factor and operators**:
  the normalization factor `Optimization.qsgdScale d s = 1 + min (d / s^2) (√d / s)`, the unscaled
  multi-level stochastic quantizer `Optimization.unscaledQsgdApply` sending `v` to
  `i ↦ (‖v‖ / s) * Real.sign (v i) * ⌊s * |v i| / ‖v‖ + ξ i⌋`, and the contractive rescaled
  quantizer `Optimization.qsgdApply` (`(qsgdScale d s)⁻¹ • unscaledQsgdApply s ξ v`),
  together with joint strong measurability of their uncurried maps on
  `(ι → ℝ) × EuclideanSpace ℝ ι`.
- **Unbiasedness, variance bound, and contractive compression guarantees**:
  for every `0 < s`, `unscaledQsgdApply s` is an unbiased compressor under `unitCubeMeasure ι`
  with relative variance parameter `min (d / s^2) (√d / s)`
  (`Optimization.isUnbiasedCompressor_unscaledQsgd`), and `qsgdApply s` is a stochastic
  `(qsgdScale d s)⁻¹`-contractive compressor (`Optimization.isContractiveCompressor_qsgd`) with
  `(qsgdScale d s)⁻¹ ∈ Set.Ioc 0 1`.
- **Strict scaling and impossibility of unbiasedness / `1`-contractivity**:
  strict inequality `1 < qsgdScale d s` for `1 ≤ d` and `0 < s`, together with impossibility of
  unbiasedness and of `1`-contractivity for `qsgdApply s` on any nonempty finite index type.

## Main declarations

- **Uniform `[0, 1]` and `[0, 1]^ι` measures**: `Optimization.unitIntervalMeasure`,
  `Optimization.unitIntervalMeasure_def`,
  `Optimization.instIsProbabilityMeasureUnitIntervalMeasure`, `Optimization.unitCubeMeasure`,
  `Optimization.unitCubeMeasure_def`, `Optimization.instIsProbabilityMeasureUnitCubeMeasure`.
- **QSGD scale & operators**: `Optimization.qsgdScale`, `Optimization.qsgdScale_def`,
  `Optimization.one_le_qsgdScale`, `Optimization.qsgdScale_pos`,
  `Optimization.qsgdScale_inv_mem_Ioc`, `Optimization.unscaledQsgdApply`,
  `Optimization.unscaledQsgdApply_def`, `Optimization.unscaledQsgdApply_apply`,
  `Optimization.unscaledQsgdApply_zero`, `Optimization.qsgdApply`, `Optimization.qsgdApply_def`,
  `Optimization.qsgdApply_apply`, `Optimization.qsgdApply_zero`.
- **Measurability, unbiasedness & contractive guarantees**:
  `Optimization.stronglyMeasurable_unscaledQsgdApply`,
  `Optimization.stronglyMeasurable_uncurry_unscaledQsgdApply`,
  `Optimization.stronglyMeasurable_qsgdApply`,
  `Optimization.stronglyMeasurable_uncurry_qsgdApply`,
  `Optimization.integral_unscaledQsgdApply`,
  `Optimization.integral_norm_unscaledQsgdApply_sub_sq_le`,
  `Optimization.isUnbiasedCompressor_unscaledQsgd`, `Optimization.integral_qsgdApply`,
  `Optimization.isContractiveCompressor_qsgd`.
- **Strict scaling & sharpness**: `Optimization.one_lt_qsgdScale`,
  `Optimization.not_isUnbiasedCompressor_qsgd`,
  `Optimization.not_isContractiveCompressor_qsgd_one`.

## References

* Pedro Valdeira, João Xavier, Cláudia Soares, Yuejie Chi, *Communication-efficient Vertical
  Federated Learning via Compressed Error Feedback*, arXiv:2406.14420 (2024) (source licensed
  under CC BY 4.0).
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace Optimization

/-! ### Uniform probability measures on `[0, 1]` and `[0, 1]^ι` -/

section UnitCubeMeasure

/-- Uniform probability measure on `[0, 1] ⊂ ℝ`, obtained by restricting Lebesgue `volume` to
`Set.Icc 0 1`. -/
noncomputable def unitIntervalMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Definitional unfolding of `Optimization.unitIntervalMeasure`. -/
theorem unitIntervalMeasure_def :
    unitIntervalMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  rfl

/-- `Optimization.unitIntervalMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureUnitIntervalMeasure :
    IsProbabilityMeasure unitIntervalMeasure := by
  rw [isProbabilityMeasure_iff, unitIntervalMeasure_def, Measure.restrict_apply_univ,
    Real.volume_Icc]
  simp

/-- Uniform product probability measure on the finite-dimensional unit cube `[0, 1]^ι` inside
`ι → ℝ`. -/
noncomputable def unitCubeMeasure (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι ↦ unitIntervalMeasure

/-- Definitional unfolding of `Optimization.unitCubeMeasure`. -/
theorem unitCubeMeasure_def (ι : Type*) [Fintype ι] :
    unitCubeMeasure ι = Measure.pi fun _ : ι ↦ unitIntervalMeasure := by
  rfl

/-- `Optimization.unitCubeMeasure ι` is a probability measure for every finite index type `ι`. -/
instance instIsProbabilityMeasureUnitCubeMeasure {ι : Type*} [Fintype ι] :
    IsProbabilityMeasure (unitCubeMeasure ι) := by
  rw [unitCubeMeasure_def]
  infer_instance

end UnitCubeMeasure

/-! ### Scalar randomized floor rounding helpers -/

private lemma floor_add_eq_of_mem_Ioo_sub (r : ℝ) {ξ : ℝ}
    (hξ : ξ ∈ Set.Ioo (0 : ℝ) (1 - (r - (⌊r⌋ : ℝ)))) :
    ⌊r + ξ⌋ = ⌊r⌋ := by
  refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
  · linarith [Int.floor_le r, hξ.1]
  · linarith [hξ.2]

private lemma floor_add_eq_add_one_of_mem_Ico_sub (r : ℝ) {ξ : ℝ}
    (hξ : ξ ∈ Set.Ico (1 - (r - (⌊r⌋ : ℝ))) 1) :
    ⌊r + ξ⌋ = ⌊r⌋ + 1 := by
  refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
  · push_cast
    linarith [hξ.1]
  · push_cast
    linarith [Int.lt_floor_add_one r, hξ.2]

private lemma Ioo_zero_one_eq_union_fract (r : ℝ) :
    Set.Ioo (0 : ℝ) 1 =
      Set.Ioo (0 : ℝ) (1 - (r - (⌊r⌋ : ℝ))) ∪ Set.Ico (1 - (r - (⌊r⌋ : ℝ))) 1 := by
  have hp_nonneg : 0 ≤ r - (⌊r⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le r)
  have hp_lt_one : r - (⌊r⌋ : ℝ) < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one r)
  ext ξ
  simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Ico]
  constructor
  · rintro ⟨h0, h1⟩
    by_cases hlt : ξ < 1 - (r - (⌊r⌋ : ℝ))
    · exact Or.inl ⟨h0, hlt⟩
    · exact Or.inr ⟨le_of_not_gt hlt, h1⟩
  · rintro (⟨h0, hlt⟩ | ⟨hle, h1⟩)
    · exact ⟨h0, by linarith⟩
    · exact ⟨by linarith, h1⟩

private lemma integral_step_on_unitIntervalMeasure (r c₁ c₂ : ℝ) (g : ℝ → ℝ)
    (hg₁ : ∀ ξ ∈ Set.Ioo (0 : ℝ) (1 - (r - (⌊r⌋ : ℝ))), g ξ = c₁)
    (hg₂ : ∀ ξ ∈ Set.Ico (1 - (r - (⌊r⌋ : ℝ))) 1, g ξ = c₂) :
    Integrable g unitIntervalMeasure ∧
      ∫ ξ, g ξ ∂unitIntervalMeasure =
        (1 - (r - (⌊r⌋ : ℝ))) * c₁ + (r - (⌊r⌋ : ℝ)) * c₂ := by
  set p : ℝ := r - (⌊r⌋ : ℝ)
  have hp_nonneg : 0 ≤ p := sub_nonneg.mpr (Int.floor_le r)
  have hp_lt_one : p < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one r)
  have h1p_nonneg : 0 ≤ 1 - p := by linarith
  have hres : unitIntervalMeasure = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
    rw [unitIntervalMeasure_def]
    exact (Measure.restrict_congr_set Ioo_ae_eq_Icc).symm
  have hvol₁ : volume (Set.Ioo (0 : ℝ) (1 - p)) < ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have hvol₂ : volume (Set.Ico (1 - p) 1) < ⊤ := by
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_lt_top
  have hint₁ : IntegrableOn g (Set.Ioo (0 : ℝ) (1 - p)) volume :=
    (integrableOn_const (hs := hvol₁.ne)).congr_fun (fun ξ hξ ↦ (hg₁ ξ hξ).symm) measurableSet_Ioo
  have hint₂ : IntegrableOn g (Set.Ico (1 - p) 1) volume :=
    (integrableOn_const (hs := hvol₂.ne)).congr_fun (fun ξ hξ ↦ (hg₂ ξ hξ).symm) measurableSet_Ico
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) (1 - p)) (Set.Ico (1 - p) 1) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ not_lt_of_ge h₂.1 h₁.2
  have hunion : Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) (1 - p) ∪ Set.Ico (1 - p) 1 :=
    Ioo_zero_one_eq_union_fract r
  refine ⟨?_, ?_⟩
  · rw [hres, hunion]
    exact hint₁.union hint₂
  · rw [hres, hunion, setIntegral_union hdisj measurableSet_Ico hint₁ hint₂,
      setIntegral_congr_fun measurableSet_Ioo hg₁, setIntegral_congr_fun measurableSet_Ico hg₂,
      setIntegral_const, setIntegral_const, measureReal_def, measureReal_def,
      Real.volume_Ioo, Real.volume_Ico]
    have hsub₁ : 1 - p - 0 = 1 - p := sub_zero _
    have hsub₂ : 1 - (1 - p) = p := by ring
    rw [hsub₁, hsub₂, ENNReal.toReal_ofReal h1p_nonneg, ENNReal.toReal_ofReal hp_nonneg,
      smul_eq_mul, smul_eq_mul]

private lemma integral_floor_add_unitIntervalMeasure (r : ℝ) :
    ∫ ξ, (⌊r + ξ⌋ : ℝ) ∂unitIntervalMeasure = r := by
  have h := integral_step_on_unitIntervalMeasure r (⌊r⌋ : ℝ) ((⌊r⌋ : ℝ) + 1)
    (fun ξ ↦ (⌊r + ξ⌋ : ℝ))
    (fun ξ hξ ↦ by exact_mod_cast floor_add_eq_of_mem_Ioo_sub r hξ)
    (fun ξ hξ ↦ by
      have hf := floor_add_eq_add_one_of_mem_Ico_sub r hξ
      exact_mod_cast hf)
  rw [h.2]
  ring

private lemma integrable_floor_add_sub_sq_unitIntervalMeasure (r : ℝ) :
    Integrable (fun ξ ↦ ((⌊r + ξ⌋ : ℝ) - r) ^ 2) unitIntervalMeasure :=
  (integral_step_on_unitIntervalMeasure r (((⌊r⌋ : ℝ) - r) ^ 2) (((⌊r⌋ : ℝ) + 1 - r) ^ 2)
    (fun ξ ↦ ((⌊r + ξ⌋ : ℝ) - r) ^ 2)
    (fun ξ hξ ↦ by
      have hf : (⌊r + ξ⌋ : ℝ) = (⌊r⌋ : ℝ) := by
        exact_mod_cast floor_add_eq_of_mem_Ioo_sub r hξ
      rw [hf])
    (fun ξ hξ ↦ by
      have hf : (⌊r + ξ⌋ : ℝ) = (⌊r⌋ : ℝ) + 1 := by
        exact_mod_cast floor_add_eq_add_one_of_mem_Ico_sub r hξ
      rw [hf])).1

private lemma integral_floor_add_sub_sq_unitIntervalMeasure (r : ℝ) :
    ∫ ξ, ((⌊r + ξ⌋ : ℝ) - r) ^ 2 ∂unitIntervalMeasure =
      (r - (⌊r⌋ : ℝ)) * (1 - (r - (⌊r⌋ : ℝ))) := by
  have h := integral_step_on_unitIntervalMeasure r (((⌊r⌋ : ℝ) - r) ^ 2) (((⌊r⌋ : ℝ) + 1 - r) ^ 2)
    (fun ξ ↦ ((⌊r + ξ⌋ : ℝ) - r) ^ 2)
    (fun ξ hξ ↦ by
      have hf : (⌊r + ξ⌋ : ℝ) = (⌊r⌋ : ℝ) := by
        exact_mod_cast floor_add_eq_of_mem_Ioo_sub r hξ
      rw [hf])
    (fun ξ hξ ↦ by
      have hf : (⌊r + ξ⌋ : ℝ) = (⌊r⌋ : ℝ) + 1 := by
        exact_mod_cast floor_add_eq_add_one_of_mem_Ico_sub r hξ
      rw [hf])
  rw [h.2]
  ring

private lemma fract_mul_one_sub_fract_nonneg (r : ℝ) :
    0 ≤ (r - (⌊r⌋ : ℝ)) * (1 - (r - (⌊r⌋ : ℝ))) := by
  have hp_nonneg : 0 ≤ r - (⌊r⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le r)
  have hp_lt_one : r - (⌊r⌋ : ℝ) < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one r)
  exact mul_nonneg hp_nonneg (by linarith)

private lemma fract_mul_one_sub_fract_le_quarter (r : ℝ) :
    (r - (⌊r⌋ : ℝ)) * (1 - (r - (⌊r⌋ : ℝ))) ≤ 1 / 4 := by
  nlinarith [sq_nonneg ((r - (⌊r⌋ : ℝ)) - 1 / 2)]

private lemma fract_mul_one_sub_fract_le_self {r : ℝ} (hr : 0 ≤ r) :
    (r - (⌊r⌋ : ℝ)) * (1 - (r - (⌊r⌋ : ℝ))) ≤ r := by
  have hfloor : (0 : ℝ) ≤ (⌊r⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr hr
  nlinarith [sq_nonneg (r - (⌊r⌋ : ℝ)), hfloor]

private lemma real_sign_mul_abs (x : ℝ) : Real.sign x * |x| = x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, abs_of_neg hx]
    ring
  · simp
  · rw [Real.sign_of_pos hx, abs_of_pos hx]
    ring

private lemma real_sign_sq_le_one (x : ℝ) : (Real.sign x) ^ 2 ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> rw [h] <;> norm_num

private lemma measurable_real_sign : Measurable Real.sign := by
  have heq : Real.sign = fun r : ℝ ↦ if r < 0 then (-1 : ℝ) else if 0 < r then 1 else 0 := by
    funext r
    exact rfl
  rw [heq]
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

/-! ### QSGD scaling factor and quantization operators -/

section QsgdOperators

/-- Normalization factor $1 + \min(d / s^2, \sqrt{d} / s)$ turning unscaled `s`-level stochastic
quantization on a `d`-dimensional Euclidean space into a contractive compressor. -/
noncomputable def qsgdScale (d : ℕ) (s : ℝ) : ℝ :=
  1 + min ((d : ℝ) / s ^ 2) (Real.sqrt (d : ℝ) / s)

/-- Definitional unfolding of `Optimization.qsgdScale`. -/
theorem qsgdScale_def (d : ℕ) (s : ℝ) :
    qsgdScale d s = 1 + min ((d : ℝ) / s ^ 2) (Real.sqrt (d : ℝ) / s) := by
  rfl

/-- For `0 < s`, the QSGD scaling factor satisfies `1 ≤ qsgdScale d s`. -/
theorem one_le_qsgdScale {d : ℕ} {s : ℝ} (hs : 0 < s) :
    1 ≤ qsgdScale d s := by
  rw [qsgdScale_def]
  have hmin : 0 ≤ min ((d : ℝ) / s ^ 2) (Real.sqrt (d : ℝ) / s) :=
    le_min (div_nonneg (Nat.cast_nonneg d) (sq_nonneg s))
      (div_nonneg (Real.sqrt_nonneg _) hs.le)
  linarith

/-- For `0 < s`, the QSGD scaling factor is strictly positive. -/
theorem qsgdScale_pos {d : ℕ} {s : ℝ} (hs : 0 < s) :
    0 < qsgdScale d s :=
  lt_of_lt_of_le zero_lt_one (one_le_qsgdScale hs)

/-- For `0 < s`, the inverse QSGD scaling factor lies in `(0, 1]`. -/
theorem qsgdScale_inv_mem_Ioc {d : ℕ} {s : ℝ} (hs : 0 < s) :
    (qsgdScale d s)⁻¹ ∈ Set.Ioc 0 1 :=
  ⟨inv_pos.mpr (qsgdScale_pos hs), inv_le_one_of_one_le₀ (one_le_qsgdScale hs)⟩

/-- Unscaled `s`-level stochastic quantization operator (`QSGD`) on `EuclideanSpace ℝ ι`:
each coordinate `i` of `v` is mapped to `(‖v‖ / s) * Real.sign (v i) * ⌊s * |v i| / ‖v‖ + ξ i⌋`. -/
noncomputable def unscaledQsgdApply {ι : Type*} [Fintype ι] (s : ℝ) (ξ : ι → ℝ)
    (v : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ (‖v‖ / s) * Real.sign (v i) * (⌊s * |v i| / ‖v‖ + ξ i⌋ : ℝ)

/-- Definitional unfolding of `Optimization.unscaledQsgdApply`. -/
theorem unscaledQsgdApply_def {ι : Type*} [Fintype ι] (s : ℝ) (ξ : ι → ℝ)
    (v : EuclideanSpace ℝ ι) :
    unscaledQsgdApply s ξ v =
      WithLp.toLp 2 fun i ↦ (‖v‖ / s) * Real.sign (v i) * (⌊s * |v i| / ‖v‖ + ξ i⌋ : ℝ) := by
  rfl

/-- Coordinatewise evaluation of `Optimization.unscaledQsgdApply`. -/
@[simp, grind =]
theorem unscaledQsgdApply_apply {ι : Type*} [Fintype ι] (s : ℝ) (ξ : ι → ℝ)
    (v : EuclideanSpace ℝ ι) (i : ι) :
    unscaledQsgdApply s ξ v i =
      (‖v‖ / s) * Real.sign (v i) * (⌊s * |v i| / ‖v‖ + ξ i⌋ : ℝ) := by
  rfl

/-- Evaluating `Optimization.unscaledQsgdApply` at the zero vector yields zero. -/
@[simp, grind =]
theorem unscaledQsgdApply_zero {ι : Type*} [Fintype ι] (s : ℝ) (ξ : ι → ℝ) :
    unscaledQsgdApply (ι := ι) s ξ 0 = 0 := by
  ext i
  simp

/-- Rescaled contractive `s`-level stochastic quantization operator on `EuclideanSpace ℝ ι`,
defined by scaling `Optimization.unscaledQsgdApply` by `(qsgdScale (Fintype.card ι) s)⁻¹`. -/
noncomputable def qsgdApply {ι : Type*} [Fintype ι] (s : ℝ) (ξ : ι → ℝ)
    (v : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (qsgdScale (Fintype.card ι) s)⁻¹ • unscaledQsgdApply s ξ v

/-- Definitional unfolding of `Optimization.qsgdApply`. -/
theorem qsgdApply_def {ι : Type*} [Fintype ι] (s : ℝ) (ξ : ι → ℝ)
    (v : EuclideanSpace ℝ ι) :
    qsgdApply s ξ v = (qsgdScale (Fintype.card ι) s)⁻¹ • unscaledQsgdApply s ξ v := by
  rfl

/-- Coordinatewise evaluation of `Optimization.qsgdApply`. -/
@[simp, grind =]
theorem qsgdApply_apply {ι : Type*} [Fintype ι] (s : ℝ) (ξ : ι → ℝ)
    (v : EuclideanSpace ℝ ι) (i : ι) :
    qsgdApply s ξ v i =
      (qsgdScale (Fintype.card ι) s)⁻¹ *
        ((‖v‖ / s) * Real.sign (v i) * (⌊s * |v i| / ‖v‖ + ξ i⌋ : ℝ)) := by
  rfl

/-- Evaluating `Optimization.qsgdApply` at the zero vector yields zero. -/
@[simp, grind =]
theorem qsgdApply_zero {ι : Type*} [Fintype ι] (s : ℝ) (ξ : ι → ℝ) :
    qsgdApply (ι := ι) s ξ 0 = 0 := by
  rw [qsgdApply_def, unscaledQsgdApply_zero, smul_zero]

/-- The uncurried unscaled QSGD operator `(ι → ℝ) × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι`
is jointly strongly measurable. -/
theorem stronglyMeasurable_uncurry_unscaledQsgdApply {ι : Type*} [Fintype ι] (s : ℝ) :
    StronglyMeasurable (Function.uncurry (unscaledQsgdApply (ι := ι) s)) := by
  classical
  have hsum_eq :
      Function.uncurry (unscaledQsgdApply (ι := ι) s) =
        ∑ i : ι, fun p : (ι → ℝ) × EuclideanSpace ℝ ι ↦
          (unscaledQsgdApply s p.1 p.2 i) • EuclideanSpace.single i (1 : ℝ) := by
    funext p
    rw [Finset.sum_apply]
    ext j
    dsimp only [Function.uncurry]
    have hproj :
        (∑ i : ι, (unscaledQsgdApply s p.1 p.2 i) • EuclideanSpace.single i (1 : ℝ)) j =
          ∑ i : ι, ((unscaledQsgdApply s p.1 p.2 i) • EuclideanSpace.single i (1 : ℝ)) j := by
      change (EuclideanSpace.proj (𝕜 := ℝ) j) _ = _
      rw [map_sum]
      rfl
    rw [hproj]
    simp
  rw [hsum_eq]
  refine Finset.univ.stronglyMeasurable_sum fun i _ ↦ ?_
  have hv_norm : Measurable (fun p : (ι → ℝ) × EuclideanSpace ℝ ι ↦ ‖p.2‖) :=
    continuous_norm.measurable.comp measurable_snd
  have hv_coord : Measurable (fun p : (ι → ℝ) × EuclideanSpace ℝ ι ↦ p.2 i) :=
    (measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 (ι → ℝ)).comp measurable_snd)
  have hξ_coord : Measurable (fun p : (ι → ℝ) × EuclideanSpace ℝ ι ↦ p.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have harg :
      Measurable (fun p : (ι → ℝ) × EuclideanSpace ℝ ι ↦ s * |p.2 i| / ‖p.2‖ + p.1 i) :=
    (((continuous_abs.measurable.comp hv_coord).const_mul s).div hv_norm).add hξ_coord
  have hfloor :
      Measurable (fun p : (ι → ℝ) × EuclideanSpace ℝ ι ↦
        (⌊s * |p.2 i| / ‖p.2‖ + p.1 i⌋ : ℝ)) :=
    (Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp (Int.measurable_floor.comp harg)
  have hcoord :
      StronglyMeasurable (fun p : (ι → ℝ) × EuclideanSpace ℝ ι ↦
        unscaledQsgdApply s p.1 p.2 i) := by
    simp_rw [unscaledQsgdApply_apply]
    exact (((hv_norm.div_const s).mul (measurable_real_sign.comp hv_coord)).mul
      hfloor).stronglyMeasurable
  exact (continuous_id.smul continuous_const).comp_stronglyMeasurable hcoord

/-- For every fixed vector `v`, `fun ξ ↦ unscaledQsgdApply s ξ v` is strongly measurable. -/
theorem stronglyMeasurable_unscaledQsgdApply {ι : Type*} [Fintype ι] (s : ℝ)
    (v : EuclideanSpace ℝ ι) :
    StronglyMeasurable (fun ξ : ι → ℝ ↦ unscaledQsgdApply s ξ v) := by
  classical
  have hsum_eq :
      (fun ξ : ι → ℝ ↦ unscaledQsgdApply s ξ v) =
        ∑ i : ι, fun ξ : ι → ℝ ↦
          (unscaledQsgdApply s ξ v i) • EuclideanSpace.single i (1 : ℝ) := by
    funext ξ
    rw [Finset.sum_apply]
    ext j
    have hproj :
        (∑ i : ι, (unscaledQsgdApply s ξ v i) • EuclideanSpace.single i (1 : ℝ)) j =
          ∑ i : ι, ((unscaledQsgdApply s ξ v i) • EuclideanSpace.single i (1 : ℝ)) j := by
      change (EuclideanSpace.proj (𝕜 := ℝ) j) _ = _
      rw [map_sum]
      rfl
    rw [hproj]
    simp
  rw [hsum_eq]
  refine Finset.univ.stronglyMeasurable_sum fun i _ ↦ ?_
  have hcoord : StronglyMeasurable (fun ξ : ι → ℝ ↦ unscaledQsgdApply s ξ v i) := by
    simp_rw [unscaledQsgdApply_apply]
    exact (measurable_const.mul ((Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp
      (Int.measurable_floor.comp
        (measurable_const.add (measurable_pi_apply i))))).stronglyMeasurable
  exact (continuous_id.smul continuous_const).comp_stronglyMeasurable hcoord

/-- The uncurried rescaled QSGD operator `(ι → ℝ) × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι`
is jointly strongly measurable. -/
theorem stronglyMeasurable_uncurry_qsgdApply {ι : Type*} [Fintype ι] (s : ℝ) :
    StronglyMeasurable (Function.uncurry (qsgdApply (ι := ι) s)) := by
  have heq :
      Function.uncurry (qsgdApply (ι := ι) s) =
        fun p : (ι → ℝ) × EuclideanSpace ℝ ι ↦
          (qsgdScale (Fintype.card ι) s)⁻¹ • unscaledQsgdApply s p.1 p.2 := by
    funext p
    exact qsgdApply_def s p.1 p.2
  rw [heq]
  exact (stronglyMeasurable_uncurry_unscaledQsgdApply (ι := ι) s).const_smul
    ((qsgdScale (Fintype.card ι) s)⁻¹)

/-- For every fixed vector `v`, `fun ξ ↦ qsgdApply s ξ v` is strongly measurable. -/
theorem stronglyMeasurable_qsgdApply {ι : Type*} [Fintype ι] (s : ℝ)
    (v : EuclideanSpace ℝ ι) :
    StronglyMeasurable (fun ξ : ι → ℝ ↦ qsgdApply s ξ v) := by
  simp_rw [qsgdApply_def]
  exact (stronglyMeasurable_unscaledQsgdApply s v).const_smul
    ((qsgdScale (Fintype.card ι) s)⁻¹)

end QsgdOperators

/-! ### Unbiasedness, variance bound, and contractive compression guarantees -/

private lemma ae_mem_Icc_unitCubeMeasure {ι : Type*} [Fintype ι] :
    ∀ᵐ ξ ∂(unitCubeMeasure ι), ∀ i : ι, ξ i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [Filter.eventually_all]
  intro i
  rw [unitCubeMeasure_def]
  have hae_interval : ∀ᵐ t ∂unitIntervalMeasure, t ∈ Set.Icc (0 : ℝ) 1 := by
    rw [unitIntervalMeasure_def]
    exact ae_restrict_mem measurableSet_Icc
  exact (Measure.quasiMeasurePreserving_eval (fun _ : ι ↦ unitIntervalMeasure)
    i).tendsto_ae.eventually hae_interval

private lemma memLp_unscaledQsgdApply {ι : Type*} [Fintype ι] (s : ℝ)
    (v : EuclideanSpace ℝ ι) :
    MemLp (fun ξ : ι → ℝ ↦ unscaledQsgdApply s ξ v) 2 (unitCubeMeasure ι) := by
  let B : ι → ℝ := fun i ↦
    |‖v‖ / s| * (|(⌊s * |v i| / ‖v‖⌋ : ℝ)| + |(⌊s * |v i| / ‖v‖ + 1⌋ : ℝ)|)
  refine MemLp.of_bound (stronglyMeasurable_unscaledQsgdApply s v).aestronglyMeasurable
    (Real.sqrt (∑ i : ι, (B i) ^ 2)) ?_
  filter_upwards [ae_mem_Icc_unitCubeMeasure] with ξ hξ
  refine Real.le_sqrt_of_sq_le ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcoord_le : |unscaledQsgdApply s ξ v i| ≤ B i := by
    rw [unscaledQsgdApply_apply, abs_mul, abs_mul]
    have hsign_le : |Real.sign (v i)| ≤ 1 := by
      rcases Real.sign_apply_eq (v i) with h | h | h <;> rw [h] <;> norm_num
    have hfloor_lo : ⌊s * |v i| / ‖v‖⌋ ≤ ⌊s * |v i| / ‖v‖ + ξ i⌋ :=
      Int.floor_mono (by linarith [(hξ i).1])
    have hfloor_hi : ⌊s * |v i| / ‖v‖ + ξ i⌋ ≤ ⌊s * |v i| / ‖v‖ + 1⌋ :=
      Int.floor_mono (by linarith [(hξ i).2])
    have hlo_r : (⌊s * |v i| / ‖v‖⌋ : ℝ) ≤ (⌊s * |v i| / ‖v‖ + ξ i⌋ : ℝ) := by
      exact_mod_cast hfloor_lo
    have hhi_r : (⌊s * |v i| / ‖v‖ + ξ i⌋ : ℝ) ≤ (⌊s * |v i| / ‖v‖ + 1⌋ : ℝ) := by
      exact_mod_cast hfloor_hi
    have habs_floor :
        |(⌊s * |v i| / ‖v‖ + ξ i⌋ : ℝ)| ≤
          |(⌊s * |v i| / ‖v‖⌋ : ℝ)| + |(⌊s * |v i| / ‖v‖ + 1⌋ : ℝ)| := by
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · linarith [neg_abs_le (⌊s * |v i| / ‖v‖⌋ : ℝ), abs_nonneg (⌊s * |v i| / ‖v‖ + 1⌋ : ℝ)]
      · linarith [abs_nonneg (⌊s * |v i| / ‖v‖⌋ : ℝ), le_abs_self (⌊s * |v i| / ‖v‖ + 1⌋ : ℝ)]
    calc
      |‖v‖ / s| * |Real.sign (v i)| * |(⌊s * |v i| / ‖v‖ + ξ i⌋ : ℝ)|
        ≤ |‖v‖ / s| * 1 *
            (|(⌊s * |v i| / ‖v‖⌋ : ℝ)| + |(⌊s * |v i| / ‖v‖ + 1⌋ : ℝ)|) := by
          gcongr
      _ = B i := by simp [B]
  have hB_nonneg : 0 ≤ B i := by
    positivity
  calc
    (unscaledQsgdApply s ξ v i) ^ 2 = |unscaledQsgdApply s ξ v i| ^ 2 := (sq_abs _).symm
    _ ≤ (B i) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcoord_le 2

private lemma sum_abs_le_sqrt_card_mul_norm {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) :
    ∑ i : ι, |v i| ≤ Real.sqrt (Fintype.card ι : ℝ) * ‖v‖ := by
  have hrhs_nonneg : 0 ≤ Real.sqrt (Fintype.card ι : ℝ) * ‖v‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun _ ↦ (1 : ℝ)) (fun i ↦ |v i|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sq_abs] at hcs
  rw [← EuclideanSpace.real_norm_sq_eq] at hcs
  have hsq_eq :
      (Real.sqrt (Fintype.card ι : ℝ) * ‖v‖) ^ 2 = (Fintype.card ι : ℝ) * ‖v‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [← hsq_eq] at hcs
  nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (v i)]

section CompressionGuarantees

/-- Unbiasedness of unscaled stochastic quantization: for `0 < s` and any
`v : EuclideanSpace ℝ ι`, `∫ ξ, unscaledQsgdApply s ξ v ∂(unitCubeMeasure ι) = v`. -/
theorem integral_unscaledQsgdApply {ι : Type*} [Fintype ι] {s : ℝ} (hs : 0 < s)
    (v : EuclideanSpace ℝ ι) :
    ∫ ξ, unscaledQsgdApply s ξ v ∂(unitCubeMeasure ι) = v := by
  by_cases hv : v = 0
  · subst hv
    simp
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hint : Integrable (fun ξ : ι → ℝ ↦ unscaledQsgdApply s ξ v) (unitCubeMeasure ι) :=
    (memLp_unscaledQsgdApply s v).integrable one_le_two
  ext i
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint
  change (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ ξ, unscaledQsgdApply s ξ v ∂(unitCubeMeasure ι)) = v i
  rw [← hproj]
  change ∫ ξ, unscaledQsgdApply s ξ v i ∂(unitCubeMeasure ι) = v i
  simp_rw [unscaledQsgdApply_apply]
  let g : ℝ → ℝ := fun t ↦ (‖v‖ / s) * Real.sign (v i) * (⌊s * |v i| / ‖v‖ + t⌋ : ℝ)
  have hg_meas : Measurable g :=
    measurable_const.mul ((Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp
      (Int.measurable_floor.comp (measurable_const.add measurable_id)))
  rw [unitCubeMeasure_def]
  change ∫ ξ : ι → ℝ, g (ξ i) ∂(Measure.pi fun _ : ι ↦ unitIntervalMeasure) = v i
  rw [MeasureTheory.integral_comp_eval hg_meas.aestronglyMeasurable]
  dsimp only [g]
  rw [integral_const_mul, integral_floor_add_unitIntervalMeasure]
  have hs_ne : s ≠ 0 := hs.ne'
  have hnorm_ne : ‖v‖ ≠ 0 := hnorm_pos.ne'
  calc
    (‖v‖ / s) * Real.sign (v i) * (s * |v i| / ‖v‖)
      = Real.sign (v i) * |v i| := by field_simp [hs_ne, hnorm_ne]
    _ = v i := real_sign_mul_abs (v i)

/-- Relative error variance bound of unscaled stochastic quantization: for `0 < s` and any
`v : EuclideanSpace ℝ ι`,
$\int \|\widetilde{Q}_s(\xi, v) - v\|^2\,d\mu(\xi) \le \min(d / s^2, \sqrt{d} / s)\|v\|^2$. -/
theorem integral_norm_unscaledQsgdApply_sub_sq_le {ι : Type*} [Fintype ι] {s : ℝ}
    (hs : 0 < s) (v : EuclideanSpace ℝ ι) :
    ∫ ξ, ‖unscaledQsgdApply s ξ v - v‖ ^ 2 ∂(unitCubeMeasure ι) ≤
      min ((Fintype.card ι : ℝ) / s ^ 2) (Real.sqrt (Fintype.card ι : ℝ) / s) * ‖v‖ ^ 2 := by
  by_cases hv : v = 0
  · subst hv
    simp
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hs_ne : s ≠ 0 := hs.ne'
  have hnorm_ne : ‖v‖ ≠ 0 := hnorm_pos.ne'
  let r : ι → ℝ := fun i ↦ s * |v i| / ‖v‖
  let p : ι → ℝ := fun i ↦ r i - (⌊r i⌋ : ℝ)
  let g : ι → ℝ → ℝ := fun i t ↦
    (‖v‖ / s) ^ 2 * (Real.sign (v i)) ^ 2 * ((⌊r i + t⌋ : ℝ) - r i) ^ 2
  have hpointwise : ∀ ξ : ι → ℝ,
      ‖unscaledQsgdApply s ξ v - v‖ ^ 2 = ∑ i : ι, g i (ξ i) := by
    intro ξ
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hvi : v i = (‖v‖ / s) * Real.sign (v i) * r i := by
      dsimp only [r]
      calc
        v i = Real.sign (v i) * |v i| := (real_sign_mul_abs (v i)).symm
        _ = (‖v‖ / s) * Real.sign (v i) * (s * |v i| / ‖v‖) := by
          field_simp [hs_ne, hnorm_ne]
    have hdiff :
        (unscaledQsgdApply s ξ v - v) i =
          (‖v‖ / s) * Real.sign (v i) * ((⌊r i + ξ i⌋ : ℝ) - r i) := by
      rw [PiLp.sub_apply, unscaledQsgdApply_apply]
      dsimp only [r] at hvi ⊢
      linear_combination -hvi
    rw [hdiff]
    dsimp only [g]
    ring
  have hg_int_interval : ∀ i : ι, Integrable (g i) unitIntervalMeasure := fun i ↦
    (integrable_floor_add_sub_sq_unitIntervalMeasure (r i)).const_mul _
  have hg_int_cube : ∀ i : ι,
      Integrable (fun ξ : ι → ℝ ↦ g i (ξ i)) (unitCubeMeasure ι) := by
    intro i
    rw [unitCubeMeasure_def]
    exact MeasureTheory.integrable_comp_eval (hg_int_interval i)
  simp_rw [hpointwise]
  rw [integral_finsetSum Finset.univ fun i _ ↦ hg_int_cube i]
  have hterm_eq : ∀ i : ι,
      ∫ ξ, g i (ξ i) ∂(unitCubeMeasure ι) =
        (‖v‖ / s) ^ 2 * (Real.sign (v i)) ^ 2 * (p i * (1 - p i)) := by
    intro i
    rw [unitCubeMeasure_def,
      MeasureTheory.integral_comp_eval (hg_int_interval i).aestronglyMeasurable]
    dsimp only [g, p]
    rw [integral_const_mul, integral_floor_add_sub_sq_unitIntervalMeasure]
  simp_rw [hterm_eq]
  have hsum_le :
      ∑ i : ι, (‖v‖ / s) ^ 2 * (Real.sign (v i)) ^ 2 * (p i * (1 - p i)) ≤
        ∑ i : ι, (‖v‖ ^ 2 / s ^ 2) * (p i * (1 - p i)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hp_nn : 0 ≤ p i * (1 - p i) := fract_mul_one_sub_fract_nonneg (r i)
    have hsign : (Real.sign (v i)) ^ 2 ≤ 1 := real_sign_sq_le_one (v i)
    calc
      (‖v‖ / s) ^ 2 * (Real.sign (v i)) ^ 2 * (p i * (1 - p i))
        ≤ (‖v‖ / s) ^ 2 * 1 * (p i * (1 - p i)) := by gcongr
      _ = (‖v‖ ^ 2 / s ^ 2) * (p i * (1 - p i)) := by ring
  rw [min_mul_of_nonneg _ _ (sq_nonneg ‖v‖)]
  refine hsum_le.trans (le_min ?_ ?_)
  · calc
      ∑ i : ι, (‖v‖ ^ 2 / s ^ 2) * (p i * (1 - p i))
        ≤ ∑ _i : ι, (‖v‖ ^ 2 / s ^ 2) * 1 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hp_le : p i * (1 - p i) ≤ 1 :=
            (fract_mul_one_sub_fract_le_quarter (r i)).trans (by norm_num)
          gcongr
      _ = ((Fintype.card ι : ℝ) / s ^ 2) * ‖v‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  · calc
      ∑ i : ι, (‖v‖ ^ 2 / s ^ 2) * (p i * (1 - p i))
        ≤ ∑ i : ι, (‖v‖ ^ 2 / s ^ 2) * r i := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hr_nn : 0 ≤ r i := div_nonneg (mul_nonneg hs.le (abs_nonneg _)) hnorm_pos.le
          have hp_le : p i * (1 - p i) ≤ r i := fract_mul_one_sub_fract_le_self hr_nn
          gcongr
      _ = (‖v‖ / s) * ∑ i : ι, |v i| := by
          rw [← Finset.mul_sum]
          dsimp only [r]
          have hsum_div :
              ∑ i : ι, s * |v i| / ‖v‖ = (s / ‖v‖) * ∑ i : ι, |v i| := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
          rw [hsum_div]
          field_simp [hs_ne, hnorm_ne]
      _ ≤ (‖v‖ / s) * (Real.sqrt (Fintype.card ι : ℝ) * ‖v‖) :=
          mul_le_mul_of_nonneg_left (sum_abs_le_sqrt_card_mul_norm v)
            (div_nonneg hnorm_pos.le hs.le)
      _ = (Real.sqrt (Fintype.card ι : ℝ) / s) * ‖v‖ ^ 2 := by ring

/-- For `0 < s`, `Optimization.unscaledQsgdApply s` is an unbiased compressor on
`EuclideanSpace ℝ ι` under `Optimization.unitCubeMeasure ι` with relative variance parameter
`min (d / s^2) (√d / s)`. -/
theorem isUnbiasedCompressor_unscaledQsgd {ι : Type*} [Fintype ι] {s : ℝ} (hs : 0 < s) :
    IsUnbiasedCompressor (unscaledQsgdApply (ι := ι) s) (unitCubeMeasure ι)
      (min ((Fintype.card ι : ℝ) / s ^ 2) (Real.sqrt (Fintype.card ι : ℝ) / s)) := by
  rw [isUnbiasedCompressor_iff]
  exact ⟨memLp_unscaledQsgdApply s, integral_unscaledQsgdApply hs,
    integral_norm_unscaledQsgdApply_sub_sq_le hs⟩

/-- Expectation of the rescaled contractive QSGD operator: for `0 < s`,
`∫ ξ, qsgdApply s ξ v ∂(unitCubeMeasure ι) = (qsgdScale (Fintype.card ι) s)⁻¹ • v`. -/
theorem integral_qsgdApply {ι : Type*} [Fintype ι] {s : ℝ} (hs : 0 < s)
    (v : EuclideanSpace ℝ ι) :
    ∫ ξ, qsgdApply s ξ v ∂(unitCubeMeasure ι) = (qsgdScale (Fintype.card ι) s)⁻¹ • v := by
  simp_rw [qsgdApply_def]
  rw [integral_smul, integral_unscaledQsgdApply hs]

/-- For `0 < s`, `Optimization.qsgdApply s` is a stochastic `(qsgdScale d s)⁻¹`-contractive
compressor on `EuclideanSpace ℝ ι` under `Optimization.unitCubeMeasure ι`. -/
theorem isContractiveCompressor_qsgd {ι : Type*} [Fintype ι] {s : ℝ} (hs : 0 < s) :
    IsContractiveCompressor (qsgdApply (ι := ι) s) (unitCubeMeasure ι)
      ((qsgdScale (Fintype.card ι) s)⁻¹) := by
  have hω_nonneg :
      0 ≤ min ((Fintype.card ι : ℝ) / s ^ 2) (Real.sqrt (Fintype.card ι : ℝ) / s) :=
    le_min (div_nonneg (Nat.cast_nonneg _) (sq_nonneg s))
      (div_nonneg (Real.sqrt_nonneg _) hs.le)
  have hscale :
      min ((Fintype.card ι : ℝ) / s ^ 2) (Real.sqrt (Fintype.card ι : ℝ) / s) + 1 =
        qsgdScale (Fintype.card ι) s := by
    rw [qsgdScale_def, add_comm]
  have hsmul := (isUnbiasedCompressor_unscaledQsgd (ι := ι) hs).isContractiveCompressor_smul
    hω_nonneg
  simpa only [hscale, ← qsgdApply_def] using hsmul

end CompressionGuarantees

/-! ### Strict scaling and sharpness -/

private lemma norm_integral_sq_le_integral_norm_sq {Ξ H : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {μ : Measure Ξ} [IsProbabilityMeasure μ] {g : Ξ → H} (hg : MemLp g 2 μ) :
    ‖∫ ξ, g ξ ∂μ‖ ^ 2 ≤ ∫ ξ, ‖g ξ‖ ^ 2 ∂μ := by
  set m : H := ∫ ξ, g ξ ∂μ
  have hg_int : Integrable g μ := hg.integrable one_le_two
  have hg_sq : Integrable (fun ξ ↦ ‖g ξ‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hinner_int : Integrable (fun ξ ↦ 2 * ⟪m, g ξ⟫_ℝ) μ :=
    (hg_int.const_inner m).const_mul 2
  have hconst_int : Integrable (fun _ : Ξ ↦ ‖m‖ ^ 2) μ := integrable_const _
  have hpt : ∀ ξ, 2 * ⟪m, g ξ⟫_ℝ - ‖m‖ ^ 2 ≤ ‖g ξ‖ ^ 2 := by
    intro ξ
    have hnn : 0 ≤ ‖g ξ - m‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, real_inner_comm m (g ξ)] at hnn
    linarith
  have hint_le : ∫ ξ, (2 * ⟪m, g ξ⟫_ℝ - ‖m‖ ^ 2) ∂μ ≤ ∫ ξ, ‖g ξ‖ ^ 2 ∂μ :=
    integral_mono (hinner_int.sub hconst_int) hg_sq hpt
  rw [integral_sub hinner_int hconst_int, integral_const_mul, integral_inner hg_int m,
    real_inner_self_eq_norm_sq, integral_const, probReal_univ, one_smul] at hint_le
  linarith

section Sharpness

/-- Whenever `1 ≤ d` and `0 < s`, the QSGD scaling factor satisfies `1 < qsgdScale d s`. -/
theorem one_lt_qsgdScale {d : ℕ} {s : ℝ} (hd : 1 ≤ d) (hs : 0 < s) :
    1 < qsgdScale d s := by
  rw [qsgdScale_def]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hmin_pos : 0 < min ((d : ℝ) / s ^ 2) (Real.sqrt (d : ℝ) / s) :=
    lt_min (div_pos hd_pos (sq_pos_of_pos hs)) (div_pos (Real.sqrt_pos.mpr hd_pos) hs)
  linarith

/-- On any nonempty finite index type `ι` with `0 < s`, the contractive rescaled operator
`Optimization.qsgdApply s` is biased and therefore fails `Optimization.IsUnbiasedCompressor`
for every variance parameter `ω : ℝ`. -/
theorem not_isUnbiasedCompressor_qsgd {ι : Type*} [Fintype ι] [Nonempty ι] {s : ℝ}
    (hs : 0 < s) (ω : ℝ) :
    ¬ IsUnbiasedCompressor (qsgdApply (ι := ι) s) (unitCubeMeasure ι) ω := by
  intro hC
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 fun _ : ι ↦ (1 : ℝ)
  have hint := hC.integral_eq v
  rw [integral_qsgdApply hs v] at hint
  have hcoord := congr_arg (fun w : EuclideanSpace ℝ ι ↦ w i₀) hint
  change (qsgdScale (Fintype.card ι) s)⁻¹ * (1 : ℝ) = 1 at hcoord
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hgt : 1 < qsgdScale (Fintype.card ι) s := one_lt_qsgdScale hd hs
  have hlt : (qsgdScale (Fintype.card ι) s)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
  linarith

/-- On any nonempty finite index type `ι` with `0 < s`, `Optimization.qsgdApply s` is not a
`1`-contractive compressor. -/
theorem not_isContractiveCompressor_qsgd_one {ι : Type*} [Fintype ι] [Nonempty ι] {s : ℝ}
    (hs : 0 < s) :
    ¬ IsContractiveCompressor (qsgdApply (ι := ι) s) (unitCubeMeasure ι) 1 := by
  intro hC
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 fun _ : ι ↦ (1 : ℝ)
  have hv_ne : v ≠ 0 := by
    intro h0
    have hcoord : v i₀ = 0 := by simp [h0]
    change (1 : ℝ) = 0 at hcoord
    norm_num at hcoord
  have hnorm_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  have hmem_sub : MemLp (fun ξ ↦ qsgdApply s ξ v - v) 2 (unitCubeMeasure ι) := hC.memLp_sub v
  have hjensen := norm_integral_sq_le_integral_norm_sq hmem_sub
  have hint_sub :
      ∫ ξ, (qsgdApply s ξ v - v) ∂(unitCubeMeasure ι) =
        ((qsgdScale (Fintype.card ι) s)⁻¹ - 1) • v := by
    rw [integral_sub (hC.integrable v) (integrable_const v), integral_qsgdApply hs v,
      integral_const, probReal_univ, one_smul, sub_smul, one_smul]
  rw [hint_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hjensen
  have hle_zero : ∫ ξ, ‖qsgdApply s ξ v - v‖ ^ 2 ∂(unitCubeMeasure ι) ≤ 0 := by
    simpa using hC.integral_norm_sub_sq_le v
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hlt : (qsgdScale (Fintype.card ι) s)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (one_lt_qsgdScale hd hs)
  have hpos : 0 < ((qsgdScale (Fintype.card ι) s)⁻¹ - 1) ^ 2 * ‖v‖ ^ 2 :=
    mul_pos (sq_pos_of_ne_zero (by linarith)) hnorm_pos
  linarith

end Sharpness

end Optimization

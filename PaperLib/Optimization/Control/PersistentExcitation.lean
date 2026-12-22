/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace

import PaperLib.Optimization.FirstOrder.DescentRecurrence
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Persistent Excitation, Normalizing Signals, and Blockwise Exponential Descent

Reusable optimization and adaptive-identification infrastructure on arbitrary real inner product
spaces `E` (`[NormedAddCommGroup E] [InnerProductSpace ℝ E]`):

1. **Normalizing signal and uniform $\ell^\infty$ bounds**: the regressor normalizer
   `Optimization.normalizingSignal` ($1 + \|\varphi_k\|^2$), positivity and norm bounds, the
   normalized inner-product and projection bounds
   `Optimization.abs_inner_div_sqrt_normalizingSignal_le`,
   `Optimization.norm_sq_div_normalizingSignal_le_one`,
   `Optimization.norm_div_normalizingSignal_le_inv_sqrt`,
   `Optimization.norm_inner_smul_div_normalizingSignal_le`, and the uniform square-root upper bound
   `Optimization.supSqrtNormalizingSignal` under `Memℓp φ ∞`.
2. **Persistent excitation predicates**: `Optimization.IsPersistentlyExciting` ($L^1$ sliding-window
   excitation) and `Optimization.IsL2PersistentlyExciting` ($L^2$ sliding-window excitation),
   window-index shifted characterizations, scaling to arbitrary vectors, normalized window lower
   bounds under `Memℓp φ ∞`, linear-isometry equivalence preservation, and Cauchy--Schwarz /
   bounded-regressor equivalence between $L^1$ and $L^2$ persistent excitation.
3. **Blockwise exponential descent**: `Optimization.block_linear_descent_le_exp` and
   `Optimization.block_linear_descent_le_exp_floor`, reducing antitone block-contractive scalar
   Lyapunov sequences over window $\Delta T > 0$ to `Optimization.linear_descent_le_exp`.
4. **Euclidean specializations and witnesses**: `Optimization.memℓp_infty_of_norm_le`,
   `Optimization.exists_norm_le_of_memℓp_infty`,
   `Optimization.isPersistentlyExciting_euclideanSpace_iff`, and concrete positive and sharpness
   witnesses on `EuclideanSpace ℝ (Fin 2)` (`Optimization.altBasis2`, `Optimization.constUnit2`,
   `Optimization.unboundedAxis2`).

## Main declarations

- **Normalizing signal**: `Optimization.normalizingSignal`, `Optimization.normalizingSignal_def`,
  `Optimization.normalizingSignal_apply`, `Optimization.one_le_normalizingSignal`,
  `Optimization.normalizingSignal_pos`, `Optimization.norm_sq_le_normalizingSignal`,
  `Optimization.norm_sq_div_normalizingSignal_le_one`,
  `Optimization.norm_le_sqrt_normalizingSignal`, `Optimization.one_le_sqrt_normalizingSignal`,
  `Optimization.sqrt_normalizingSignal_pos`, `Optimization.norm_div_normalizingSignal_le_inv_sqrt`,
  `Optimization.abs_inner_div_sqrt_normalizingSignal_le`,
  `Optimization.norm_inner_smul_div_normalizingSignal_le`,
  `Optimization.bddAbove_normalizingSignal_of_memℓp`,
  `Optimization.bddAbove_sqrt_normalizingSignal_of_memℓp`,
  `Optimization.supSqrtNormalizingSignal`, `Optimization.supSqrtNormalizingSignal_def`,
  `Optimization.le_supSqrtNormalizingSignal`, `Optimization.one_le_supSqrtNormalizingSignal`,
  `Optimization.supSqrtNormalizingSignal_pos`, `Optimization.normalizingSignal_le_supSqrt_sq`,
  `Optimization.div_supSqrtNormalizingSignal_le`.
- **Persistent excitation**: `Optimization.IsPersistentlyExciting`,
  `Optimization.isPersistentlyExciting_def`, `Optimization.isPersistentlyExciting_iff`,
  `Optimization.isPersistentlyExciting_iff_sub`, `Optimization.IsPersistentlyExciting.pos_window`,
  `Optimization.IsPersistentlyExciting.pos_level`,
  `Optimization.IsPersistentlyExciting.window_sum_ge`,
  `Optimization.IsPersistentlyExciting.mono_level`,
  `Optimization.IsPersistentlyExciting.le_sum_abs_inner`,
  `Optimization.IsPersistentlyExciting.le_sum_abs_inner_sub`,
  `Optimization.IsPersistentlyExciting.le_sum_abs_inner_div_sqrt`,
  `Optimization.IsPersistentlyExciting.comp_linearIsometryEquiv`,
  `Optimization.IsPersistentlyExciting.of_comp_linearIsometry`,
  `Optimization.IsL2PersistentlyExciting`, `Optimization.isL2PersistentlyExciting_def`,
  `Optimization.isL2PersistentlyExciting_iff`,
  `Optimization.IsL2PersistentlyExciting.pos_window`,
  `Optimization.IsL2PersistentlyExciting.pos_level`,
  `Optimization.IsPersistentlyExciting.isL2PersistentlyExciting`,
  `Optimization.IsL2PersistentlyExciting.isPersistentlyExciting_of_bdd`,
  `Optimization.IsL2PersistentlyExciting.le_sum_inner_sq`.
- **Blockwise exponential descent**: `Optimization.block_linear_descent_le_exp`,
  `Optimization.block_linear_descent_le_exp_floor`.
- **Euclidean specializations & witnesses**: `Optimization.memℓp_infty_of_norm_le`,
  `Optimization.exists_norm_le_of_memℓp_infty`,
  `Optimization.isPersistentlyExciting_euclideanSpace_iff`, `Optimization.altBasis2`,
  `Optimization.altBasis2_def`, `Optimization.altBasis2_apply`,
  `Optimization.memℓp_infty_altBasis2`, `Optimization.isPersistentlyExciting_altBasis2`,
  `Optimization.not_isPersistentlyExciting_altBasis2_one`, `Optimization.constUnit2`,
  `Optimization.constUnit2_def`, `Optimization.constUnit2_apply`,
  `Optimization.not_isPersistentlyExciting_constUnit2`, `Optimization.unboundedAxis2`,
  `Optimization.unboundedAxis2_def`, `Optimization.unboundedAxis2_apply`,
  `Optimization.not_memℓp_infty_unboundedAxis2`.

## References

* Yingnan Cui, Anuradha M. Annaswamy, *Accelerated Performance and Accelerated Learning with
  Discrete-Time High-Order Tuners*, arXiv:2203.16438 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace ENNReal

namespace Optimization

/-! ### 1. Normalizing signal and uniform `ℓ^∞` bounds -/

section NormalizingSignal

variable {E : Type*} [NormedAddCommGroup E]

/-- Squared normalizing signal `1 + ‖φ k‖ ^ 2` at step `k` for a regressor sequence `φ : ℕ → E`. -/
def normalizingSignal (φ : ℕ → E) (k : ℕ) : ℝ :=
  1 + ‖φ k‖ ^ 2

/-- Definitional equality for `Optimization.normalizingSignal`. -/
theorem normalizingSignal_def (φ : ℕ → E) :
    normalizingSignal φ = fun k ↦ 1 + ‖φ k‖ ^ 2 :=
  rfl

@[simp, grind =]
theorem normalizingSignal_apply (φ : ℕ → E) (k : ℕ) :
    normalizingSignal φ k = 1 + ‖φ k‖ ^ 2 :=
  rfl

/-- `Optimization.normalizingSignal` is bounded below by `1`. -/
theorem one_le_normalizingSignal (φ : ℕ → E) (k : ℕ) : 1 ≤ normalizingSignal φ k := by
  simp only [normalizingSignal_apply]
  linarith [sq_nonneg ‖φ k‖]

/-- `Optimization.normalizingSignal` is strictly positive at every index. -/
theorem normalizingSignal_pos (φ : ℕ → E) (k : ℕ) : 0 < normalizingSignal φ k :=
  zero_lt_one.trans_le (one_le_normalizingSignal φ k)

/-- The squared regressor norm `‖φ k‖ ^ 2` is bounded above by `normalizingSignal φ k`. -/
theorem norm_sq_le_normalizingSignal (φ : ℕ → E) (k : ℕ) :
    ‖φ k‖ ^ 2 ≤ normalizingSignal φ k := by
  simp only [normalizingSignal_apply]
  linarith

/-- The normalized squared regressor norm `‖φ k‖ ^ 2 / normalizingSignal φ k` is at most `1`. -/
theorem norm_sq_div_normalizingSignal_le_one (φ : ℕ → E) (k : ℕ) :
    ‖φ k‖ ^ 2 / normalizingSignal φ k ≤ 1 :=
  (div_le_one (normalizingSignal_pos φ k)).mpr (norm_sq_le_normalizingSignal φ k)

/-- The regressor norm `‖φ k‖` is bounded above by `Real.sqrt (normalizingSignal φ k)`. -/
theorem norm_le_sqrt_normalizingSignal (φ : ℕ → E) (k : ℕ) :
    ‖φ k‖ ≤ Real.sqrt (normalizingSignal φ k) :=
  Real.le_sqrt_of_sq_le (norm_sq_le_normalizingSignal φ k)

/-- `Real.sqrt (normalizingSignal φ k)` is bounded below by `1`. -/
theorem one_le_sqrt_normalizingSignal (φ : ℕ → E) (k : ℕ) :
    1 ≤ Real.sqrt (normalizingSignal φ k) := by
  simp [Real.le_sqrt_of_sq_le]

/-- `Real.sqrt (normalizingSignal φ k)` is strictly positive at every index. -/
theorem sqrt_normalizingSignal_pos (φ : ℕ → E) (k : ℕ) :
    0 < Real.sqrt (normalizingSignal φ k) :=
  zero_lt_one.trans_le (one_le_sqrt_normalizingSignal φ k)

/-- Normalized regressor ratio bound:
`‖φ k‖ / normalizingSignal φ k ≤ 1 / Real.sqrt (normalizingSignal φ k)`. -/
theorem norm_div_normalizingSignal_le_inv_sqrt (φ : ℕ → E) (k : ℕ) :
    ‖φ k‖ / normalizingSignal φ k ≤ 1 / Real.sqrt (normalizingSignal φ k) := by
  have hs_pos : 0 < Real.sqrt (normalizingSignal φ k) := sqrt_normalizingSignal_pos φ k
  have hsq : Real.sqrt (normalizingSignal φ k) * Real.sqrt (normalizingSignal φ k) =
      normalizingSignal φ k := Real.mul_self_sqrt (normalizingSignal_pos φ k).le
  calc ‖φ k‖ / normalizingSignal φ k
      = ‖φ k‖ / (Real.sqrt (normalizingSignal φ k) * Real.sqrt (normalizingSignal φ k)) := by
          rw [hsq]
    _ ≤ 1 / Real.sqrt (normalizingSignal φ k) := by
          rw [div_le_div_iff₀ (mul_pos hs_pos hs_pos) hs_pos]
          nlinarith [norm_le_sqrt_normalizingSignal φ k]

/-- Normalized Cauchy--Schwarz bound: `|⟪φ k, x⟫_ℝ| / Real.sqrt (normalizingSignal φ k) ≤ ‖x‖`. -/
theorem abs_inner_div_sqrt_normalizingSignal_le [InnerProductSpace ℝ E]
    (φ : ℕ → E) (k : ℕ) (x : E) :
    |⟪φ k, x⟫_ℝ| / Real.sqrt (normalizingSignal φ k) ≤ ‖x‖ := by
  rw [div_le_iff₀ (sqrt_normalizingSignal_pos φ k)]
  calc |⟪φ k, x⟫_ℝ|
      ≤ ‖φ k‖ * ‖x‖ := abs_real_inner_le_norm (φ k) x
    _ ≤ Real.sqrt (normalizingSignal φ k) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (norm_le_sqrt_normalizingSignal φ k) (norm_nonneg x)
    _ = ‖x‖ * Real.sqrt (normalizingSignal φ k) := mul_comm _ _

/-- Normalized rank-one projection bound:
`‖(⟪φ k, x⟫_ℝ / normalizingSignal φ k) • φ k‖ ≤
  |⟪φ k, x⟫_ℝ| / Real.sqrt (normalizingSignal φ k)`. -/
theorem norm_inner_smul_div_normalizingSignal_le [InnerProductSpace ℝ E]
    (φ : ℕ → E) (k : ℕ) (x : E) :
    ‖(⟪φ k, x⟫_ℝ / normalizingSignal φ k) • φ k‖ ≤
      |⟪φ k, x⟫_ℝ| / Real.sqrt (normalizingSignal φ k) := by
  have hN_pos : 0 < normalizingSignal φ k := normalizingSignal_pos φ k
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hN_pos]
  calc (|⟪φ k, x⟫_ℝ| / normalizingSignal φ k) * ‖φ k‖
      = |⟪φ k, x⟫_ℝ| * (‖φ k‖ / normalizingSignal φ k) := by ring
    _ ≤ |⟪φ k, x⟫_ℝ| * (1 / Real.sqrt (normalizingSignal φ k)) :=
        mul_le_mul_of_nonneg_left (norm_div_normalizingSignal_le_inv_sqrt φ k) (abs_nonneg _)
    _ = |⟪φ k, x⟫_ℝ| / Real.sqrt (normalizingSignal φ k) := by ring

/-- If `φ` is `Memℓp φ ∞`, then the range of `normalizingSignal φ` is bounded above. -/
theorem bddAbove_normalizingSignal_of_memℓp {φ : ℕ → E} (hφ : Memℓp φ ∞) :
    BddAbove (Set.range (normalizingSignal φ)) := by
  obtain ⟨C, hC⟩ := memℓp_infty_iff.mp hφ
  have hC_nonneg : 0 ≤ C := (norm_nonneg (φ 0)).trans (hC ⟨0, rfl⟩)
  refine ⟨1 + C ^ 2, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hk : ‖φ k‖ ≤ C := hC ⟨k, rfl⟩
  rw [normalizingSignal_apply]
  linarith [pow_le_pow_left₀ (norm_nonneg (φ k)) hk 2]

/-- If `φ` is `Memℓp φ ∞`, then `k ↦ Real.sqrt (normalizingSignal φ k)` is bounded above. -/
theorem bddAbove_sqrt_normalizingSignal_of_memℓp {φ : ℕ → E} (hφ : Memℓp φ ∞) :
    BddAbove (Set.range fun k ↦ Real.sqrt (normalizingSignal φ k)) := by
  obtain ⟨B, hB⟩ := bddAbove_normalizingSignal_of_memℓp hφ
  refine ⟨Real.sqrt B, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact Real.sqrt_le_sqrt (hB ⟨k, rfl⟩)

/-- Uniform supremum of `Real.sqrt (normalizingSignal φ k)` over `k : ℕ` (guarded by `Memℓp φ ∞`
in downstream bounds). -/
noncomputable def supSqrtNormalizingSignal (φ : ℕ → E) : ℝ :=
  sSup (Set.range fun k ↦ Real.sqrt (normalizingSignal φ k))

/-- Definitional equality for `Optimization.supSqrtNormalizingSignal`. -/
theorem supSqrtNormalizingSignal_def (φ : ℕ → E) :
    supSqrtNormalizingSignal φ = sSup (Set.range fun k ↦ Real.sqrt (normalizingSignal φ k)) :=
  rfl

/-- Under `Memℓp φ ∞`, every `Real.sqrt (normalizingSignal φ k)` is at most
`supSqrtNormalizingSignal φ`. -/
theorem le_supSqrtNormalizingSignal {φ : ℕ → E} (hφ : Memℓp φ ∞) (k : ℕ) :
    Real.sqrt (normalizingSignal φ k) ≤ supSqrtNormalizingSignal φ := by
  rw [supSqrtNormalizingSignal_def]
  exact le_csSup (bddAbove_sqrt_normalizingSignal_of_memℓp hφ) (Set.mem_range_self k)

/-- Under `Memℓp φ ∞`, `1 ≤ supSqrtNormalizingSignal φ`. -/
theorem one_le_supSqrtNormalizingSignal {φ : ℕ → E} (hφ : Memℓp φ ∞) :
    1 ≤ supSqrtNormalizingSignal φ :=
  (one_le_sqrt_normalizingSignal φ 0).trans (le_supSqrtNormalizingSignal hφ 0)

/-- Under `Memℓp φ ∞`, `0 < supSqrtNormalizingSignal φ`. -/
theorem supSqrtNormalizingSignal_pos {φ : ℕ → E} (hφ : Memℓp φ ∞) :
    0 < supSqrtNormalizingSignal φ :=
  zero_lt_one.trans_le (one_le_supSqrtNormalizingSignal hφ)

/-- Under `Memℓp φ ∞`, `normalizingSignal φ k ≤ supSqrtNormalizingSignal φ ^ 2`. -/
theorem normalizingSignal_le_supSqrt_sq {φ : ℕ → E} (hφ : Memℓp φ ∞) (k : ℕ) :
    normalizingSignal φ k ≤ supSqrtNormalizingSignal φ ^ 2 := by
  have hsq : Real.sqrt (normalizingSignal φ k) ^ 2 = normalizingSignal φ k :=
    Real.sq_sqrt (normalizingSignal_pos φ k).le
  rw [← hsq]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_supSqrtNormalizingSignal hφ k) 2

/-- Under `Memℓp φ ∞` and `0 ≤ c`, replacing `Real.sqrt (normalizingSignal φ k)` by
`supSqrtNormalizingSignal φ` in the denominator yields a lower bound. -/
theorem div_supSqrtNormalizingSignal_le {φ : ℕ → E} (hφ : Memℓp φ ∞) {c : ℝ} (hc : 0 ≤ c)
    (k : ℕ) :
    c / supSqrtNormalizingSignal φ ≤ c / Real.sqrt (normalizingSignal φ k) :=
  div_le_div_of_nonneg_left hc (sqrt_normalizingSignal_pos φ k)
    (le_supSqrtNormalizingSignal hφ k)

end NormalizingSignal

/-! ### 2. Persistent excitation (`L¹` and `L²`) -/

section PersistentExcitation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A regressor sequence `φ : ℕ → E` is *persistently exciting* with window `ΔT > 0` and level
`ε > 0` if on every window `Finset.Ico t (t + ΔT)` and every unit direction `w : E`, the window
average of `|⟪φ i, w⟫_ℝ|` is at least `ε`. -/
def IsPersistentlyExciting (φ : ℕ → E) (ΔT : ℕ) (ε : ℝ) : Prop :=
  0 < ΔT ∧ 0 < ε ∧ ∀ (t : ℕ) (w : E), ‖w‖ = 1 →
    ε ≤ (1 / (ΔT : ℝ)) * ∑ i ∈ Finset.Ico t (t + ΔT), |⟪φ i, w⟫_ℝ|

/-- Definitional equality for `Optimization.IsPersistentlyExciting`. -/
theorem isPersistentlyExciting_def (φ : ℕ → E) (ΔT : ℕ) (ε : ℝ) :
    IsPersistentlyExciting φ ΔT ε = (0 < ΔT ∧ 0 < ε ∧ ∀ (t : ℕ) (w : E), ‖w‖ = 1 →
      ε ≤ (1 / (ΔT : ℝ)) * ∑ i ∈ Finset.Ico t (t + ΔT), |⟪φ i, w⟫_ℝ|) :=
  rfl

@[simp, grind =]
theorem isPersistentlyExciting_iff {φ : ℕ → E} {ΔT : ℕ} {ε : ℝ} :
    IsPersistentlyExciting φ ΔT ε ↔ 0 < ΔT ∧ 0 < ε ∧ ∀ (t : ℕ) (w : E), ‖w‖ = 1 →
      ε ≤ (1 / (ΔT : ℝ)) * ∑ i ∈ Finset.Ico t (t + ΔT), |⟪φ i, w⟫_ℝ| :=
  Iff.rfl

/-- Backward-window characterization of `IsPersistentlyExciting` indexed by `k ≥ ΔT`. -/
theorem isPersistentlyExciting_iff_sub {φ : ℕ → E} {ΔT : ℕ} {ε : ℝ} :
    IsPersistentlyExciting φ ΔT ε ↔
      0 < ΔT ∧ 0 < ε ∧ ∀ (k : ℕ) (w : E), ΔT ≤ k → ‖w‖ = 1 →
        ε ≤ (1 / (ΔT : ℝ)) * ∑ i ∈ Finset.Ico (k - ΔT) k, |⟪φ i, w⟫_ℝ| := by
  rw [isPersistentlyExciting_iff]
  refine ⟨fun ⟨hΔT, hε, h⟩ ↦ ⟨hΔT, hε, fun k w hk hw ↦ ?_⟩,
    fun ⟨hΔT, hε, h⟩ ↦ ⟨hΔT, hε, fun t w hw ↦ ?_⟩⟩
  · simpa [Nat.sub_add_cancel hk] using h (k - ΔT) w hw
  · simpa [Nat.add_sub_cancel] using h (t + ΔT) w (Nat.le_add_left ΔT t) hw

/-- Window positivity extracted from `IsPersistentlyExciting`. -/
theorem IsPersistentlyExciting.pos_window {φ : ℕ → E} {ΔT : ℕ} {ε : ℝ}
    (h : IsPersistentlyExciting φ ΔT ε) : 0 < ΔT :=
  h.1

/-- Excitation-level positivity extracted from `IsPersistentlyExciting`. -/
theorem IsPersistentlyExciting.pos_level {φ : ℕ → E} {ΔT : ℕ} {ε : ℝ}
    (h : IsPersistentlyExciting φ ΔT ε) : 0 < ε :=
  h.2.1

/-- Unnormalized window sum lower bound along unit directions `w : E` (`‖w‖ = 1`). -/
theorem IsPersistentlyExciting.window_sum_ge {φ : ℕ → E} {ΔT : ℕ} {ε : ℝ}
    (h : IsPersistentlyExciting φ ΔT ε) (t : ℕ) {w : E} (hw : ‖w‖ = 1) :
    (ΔT : ℝ) * ε ≤ ∑ i ∈ Finset.Ico t (t + ΔT), |⟪φ i, w⟫_ℝ| := by
  have hΔT_pos : (0 : ℝ) < (ΔT : ℝ) := Nat.cast_pos.mpr h.pos_window
  have havg := h.2.2 t w hw
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hΔT_pos] at havg
  linarith

/-- Monotonicity of `IsPersistentlyExciting` in the positive excitation level `ε`. -/
theorem IsPersistentlyExciting.mono_level {φ : ℕ → E} {ΔT : ℕ} {ε ε' : ℝ}
    (h : IsPersistentlyExciting φ ΔT ε) (hε' : 0 < ε') (hle : ε' ≤ ε) :
    IsPersistentlyExciting φ ΔT ε' :=
  ⟨h.pos_window, hε', fun t w hw ↦ hle.trans (h.2.2 t w hw)⟩

/-- Homogeneous window sum lower bound for arbitrary vectors `v : E`. -/
theorem IsPersistentlyExciting.le_sum_abs_inner {φ : ℕ → E} {ΔT : ℕ} {ε : ℝ}
    (h : IsPersistentlyExciting φ ΔT ε) (t : ℕ) (v : E) :
    (ΔT : ℝ) * ε * ‖v‖ ≤ ∑ i ∈ Finset.Ico t (t + ΔT), |⟪φ i, v⟫_ℝ| := by
  by_cases hv : v = 0
  · simp [hv]
  · have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set w : E := (‖v‖⁻¹) • v
    have hw : ‖w‖ = 1 := by
      simp [w, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_norm.le),
        inv_mul_cancel₀ hv_norm.ne']
    have hv_eq : v = ‖v‖ • w := by
      simp [w, smul_smul, mul_inv_cancel₀ hv_norm.ne']
    have hwin := mul_le_mul_of_nonneg_left (h.window_sum_ge t hw) hv_norm.le
    rw [Finset.mul_sum] at hwin
    have hsum : ∑ i ∈ Finset.Ico t (t + ΔT), ‖v‖ * |⟪φ i, w⟫_ℝ| =
        ∑ i ∈ Finset.Ico t (t + ΔT), |⟪φ i, v⟫_ℝ| := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hterm : |⟪φ i, v⟫_ℝ| = ‖v‖ * |⟪φ i, w⟫_ℝ| := by
        conv_lhs => rw [hv_eq]
        rw [real_inner_smul_right, abs_mul, abs_of_nonneg hv_norm.le]
      exact hterm.symm
    linarith

/-- Backward-window homogeneous lower bound for arbitrary vectors `v : E` and `k ≥ ΔT`. -/
theorem IsPersistentlyExciting.le_sum_abs_inner_sub {φ : ℕ → E} {ΔT : ℕ} {ε : ℝ}
    (h : IsPersistentlyExciting φ ΔT ε) {k : ℕ} (hk : ΔT ≤ k) (v : E) :
    (ΔT : ℝ) * ε * ‖v‖ ≤ ∑ i ∈ Finset.Ico (k - ΔT) k, |⟪φ i, v⟫_ℝ| := by
  simpa [Nat.sub_add_cancel hk] using h.le_sum_abs_inner (k - ΔT) v

/-- Under `Memℓp φ ∞`, persistent excitation yields a normalized backward-window lower bound with
rate `(ΔT : ℝ) * (ε / supSqrtNormalizingSignal φ)`. -/
theorem IsPersistentlyExciting.le_sum_abs_inner_div_sqrt {φ : ℕ → E} {ΔT : ℕ} {ε : ℝ}
    (h : IsPersistentlyExciting φ ΔT ε) (hφ : Memℓp φ ∞) {k : ℕ} (hk : ΔT ≤ k) (v : E) :
    (ΔT : ℝ) * (ε / supSqrtNormalizingSignal φ) * ‖v‖ ≤
      ∑ i ∈ Finset.Ico (k - ΔT) k, |⟪φ i, v⟫_ℝ| / Real.sqrt (normalizingSignal φ i) := by
  have hS_pos : 0 < supSqrtNormalizingSignal φ := supSqrtNormalizingSignal_pos hφ
  have hbase := div_le_div_of_nonneg_right (h.le_sum_abs_inner_sub hk v) hS_pos.le
  rw [Finset.sum_div] at hbase
  have hterm : ∑ i ∈ Finset.Ico (k - ΔT) k, |⟪φ i, v⟫_ℝ| / supSqrtNormalizingSignal φ ≤
      ∑ i ∈ Finset.Ico (k - ΔT) k, |⟪φ i, v⟫_ℝ| / Real.sqrt (normalizingSignal φ i) :=
    Finset.sum_le_sum fun i _ ↦ div_supSqrtNormalizingSignal_le hφ (abs_nonneg _) i
  have hlin : (ΔT : ℝ) * (ε / supSqrtNormalizingSignal φ) * ‖v‖ =
      (ΔT : ℝ) * ε * ‖v‖ / supSqrtNormalizingSignal φ := by
    ring
  linarith

/-- Linear isometric equivalences preserve `IsPersistentlyExciting`. -/
theorem IsPersistentlyExciting.comp_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {φ : ℕ → E} {ΔT : ℕ} {ε : ℝ}
    (h : IsPersistentlyExciting φ ΔT ε) (e : E ≃ₗᵢ[ℝ] F) :
    IsPersistentlyExciting (fun k ↦ e (φ k)) ΔT ε := by
  refine ⟨h.pos_window, h.pos_level, fun t w hw ↦ ?_⟩
  have hsymm_norm : ‖e.symm w‖ = 1 := by simpa using hw
  have hinner : ∀ i, |⟪e (φ i), w⟫_ℝ| = |⟪φ i, e.symm w⟫_ℝ| := fun i ↦ by
    rw [e.inner_map_eq_flip]
  simpa only [hinner] using h.2.2 t (e.symm w) hsymm_norm

/-- Pulling back `IsPersistentlyExciting` along a linear isometry `T : E →ₗᵢ[ℝ] F`. -/
theorem IsPersistentlyExciting.of_comp_linearIsometry {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {φ : ℕ → E} {ΔT : ℕ} {ε : ℝ} (T : E →ₗᵢ[ℝ] F)
    (h : IsPersistentlyExciting (fun k ↦ T (φ k)) ΔT ε) :
    IsPersistentlyExciting φ ΔT ε := by
  refine ⟨h.pos_window, h.pos_level, fun t w hw ↦ ?_⟩
  have hwT : ‖T w‖ = 1 := by simpa using hw
  have hinner : ∀ i, |⟪φ i, w⟫_ℝ| = |⟪T (φ i), T w⟫_ℝ| := fun i ↦ by
    rw [T.inner_map_map]
  simpa only [hinner] using h.2.2 t (T w) hwT

/-- A regressor sequence `φ : ℕ → E` is *$L^2$-persistently exciting* with window `ΔT > 0` and level
`ε > 0` if on every window `Finset.Ico t (t + ΔT)` and every unit direction `w : E`, the window
average of `⟪φ i, w⟫_ℝ ^ 2` is at least `ε`. -/
def IsL2PersistentlyExciting (φ : ℕ → E) (ΔT : ℕ) (ε : ℝ) : Prop :=
  0 < ΔT ∧ 0 < ε ∧ ∀ (t : ℕ) (w : E), ‖w‖ = 1 →
    ε ≤ (1 / (ΔT : ℝ)) * ∑ i ∈ Finset.Ico t (t + ΔT), ⟪φ i, w⟫_ℝ ^ 2

/-- Definitional equality for `Optimization.IsL2PersistentlyExciting`. -/
theorem isL2PersistentlyExciting_def (φ : ℕ → E) (ΔT : ℕ) (ε : ℝ) :
    IsL2PersistentlyExciting φ ΔT ε = (0 < ΔT ∧ 0 < ε ∧ ∀ (t : ℕ) (w : E), ‖w‖ = 1 →
      ε ≤ (1 / (ΔT : ℝ)) * ∑ i ∈ Finset.Ico t (t + ΔT), ⟪φ i, w⟫_ℝ ^ 2) :=
  rfl

@[simp, grind =]
theorem isL2PersistentlyExciting_iff {φ : ℕ → E} {ΔT : ℕ} {ε : ℝ} :
    IsL2PersistentlyExciting φ ΔT ε ↔ 0 < ΔT ∧ 0 < ε ∧ ∀ (t : ℕ) (w : E), ‖w‖ = 1 →
      ε ≤ (1 / (ΔT : ℝ)) * ∑ i ∈ Finset.Ico t (t + ΔT), ⟪φ i, w⟫_ℝ ^ 2 :=
  Iff.rfl

/-- Window positivity extracted from `IsL2PersistentlyExciting`. -/
theorem IsL2PersistentlyExciting.pos_window {φ : ℕ → E} {ΔT : ℕ} {ε : ℝ}
    (h : IsL2PersistentlyExciting φ ΔT ε) : 0 < ΔT :=
  h.1

/-- Excitation-level positivity extracted from `IsL2PersistentlyExciting`. -/
theorem IsL2PersistentlyExciting.pos_level {φ : ℕ → E} {ΔT : ℕ} {ε : ℝ}
    (h : IsL2PersistentlyExciting φ ΔT ε) : 0 < ε :=
  h.2.1

/-- Homogeneous $L^2$ window sum lower bound for arbitrary vectors `v : E`. -/
theorem IsL2PersistentlyExciting.le_sum_inner_sq {φ : ℕ → E} {ΔT : ℕ} {ε : ℝ}
    (h : IsL2PersistentlyExciting φ ΔT ε) (t : ℕ) (v : E) :
    (ΔT : ℝ) * ε * ‖v‖ ^ 2 ≤ ∑ i ∈ Finset.Ico t (t + ΔT), ⟪φ i, v⟫_ℝ ^ 2 := by
  have hΔT_pos : (0 : ℝ) < (ΔT : ℝ) := Nat.cast_pos.mpr h.pos_window
  by_cases hv : v = 0
  · simp [hv]
  · have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set w : E := (‖v‖⁻¹) • v
    have hw : ‖w‖ = 1 := by
      simp [w, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_norm.le),
        inv_mul_cancel₀ hv_norm.ne']
    have hv_eq : v = ‖v‖ • w := by
      simp [w, smul_smul, mul_inv_cancel₀ hv_norm.ne']
    have havg := h.2.2 t w hw
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hΔT_pos] at havg
    have hwin := mul_le_mul_of_nonneg_left (show (ΔT : ℝ) * ε ≤
      ∑ i ∈ Finset.Ico t (t + ΔT), ⟪φ i, w⟫_ℝ ^ 2 by linarith) (sq_nonneg ‖v‖)
    rw [Finset.mul_sum] at hwin
    have hsum : ∑ i ∈ Finset.Ico t (t + ΔT), ‖v‖ ^ 2 * ⟪φ i, w⟫_ℝ ^ 2 =
        ∑ i ∈ Finset.Ico t (t + ΔT), ⟪φ i, v⟫_ℝ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hterm : ⟪φ i, v⟫_ℝ ^ 2 = ‖v‖ ^ 2 * ⟪φ i, w⟫_ℝ ^ 2 := by
        conv_lhs => rw [hv_eq]
        rw [real_inner_smul_right, mul_pow]
      exact hterm.symm
    linarith

/-- Persistent excitation implies $L^2$ persistent excitation with level `ε ^ 2` via
Cauchy--Schwarz (`Finset.sum_mul_sq_le_sq_mul_sq`). -/
theorem IsPersistentlyExciting.isL2PersistentlyExciting {φ : ℕ → E} {ΔT : ℕ} {ε : ℝ}
    (h : IsPersistentlyExciting φ ΔT ε) :
    IsL2PersistentlyExciting φ ΔT (ε ^ 2) := by
  refine ⟨h.pos_window, sq_pos_of_pos h.pos_level, fun t w hw ↦ ?_⟩
  have hΔT_pos : (0 : ℝ) < (ΔT : ℝ) := Nat.cast_pos.mpr h.pos_window
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico t (t + ΔT))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ |⟪φ i, w⟫_ℝ|)
  have hcard : (∑ _i ∈ Finset.Ico t (t + ΔT), (1 : ℝ) ^ 2) = (ΔT : ℝ) := by
    simp [Nat.card_Ico]
  have hsq_abs : (∑ i ∈ Finset.Ico t (t + ΔT), |⟪φ i, w⟫_ℝ| ^ 2) =
      ∑ i ∈ Finset.Ico t (t + ΔT), ⟪φ i, w⟫_ℝ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ sq_abs _
  simp only [one_mul] at hcs
  rw [hcard, hsq_abs] at hcs
  have hwin : (ΔT : ℝ) * ε ≤ ∑ i ∈ Finset.Ico t (t + ΔT), |⟪φ i, w⟫_ℝ| := h.window_sum_ge t hw
  have hsq_win : ((ΔT : ℝ) * ε) ^ 2 ≤ (∑ i ∈ Finset.Ico t (t + ΔT), |⟪φ i, w⟫_ℝ|) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hΔT_pos.le h.pos_level.le) hwin 2
  have hmul : (ΔT : ℝ) * ((ΔT : ℝ) * ε ^ 2) ≤
      (ΔT : ℝ) * ∑ i ∈ Finset.Ico t (t + ΔT), ⟪φ i, w⟫_ℝ ^ 2 := by
    linarith [show ((ΔT : ℝ) * ε) ^ 2 = (ΔT : ℝ) * ((ΔT : ℝ) * ε ^ 2) by ring]
  have hle : (ΔT : ℝ) * ε ^ 2 ≤ ∑ i ∈ Finset.Ico t (t + ΔT), ⟪φ i, w⟫_ℝ ^ 2 :=
    le_of_mul_le_mul_left hmul hΔT_pos
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hΔT_pos]
  linarith

/-- Boundedness (`∀ k, ‖φ k‖ ≤ M` with `M > 0`) upgrades $L^2$ persistent excitation to $L^1$
persistent excitation with level `ε / M`. -/
theorem IsL2PersistentlyExciting.isPersistentlyExciting_of_bdd {φ : ℕ → E} {ΔT : ℕ} {ε M : ℝ}
    (h : IsL2PersistentlyExciting φ ΔT ε) (hM : 0 < M) (hφ : ∀ k, ‖φ k‖ ≤ M) :
    IsPersistentlyExciting φ ΔT (ε / M) := by
  refine ⟨h.pos_window, div_pos h.pos_level hM, fun t w hw ↦ ?_⟩
  have hΔT_pos : (0 : ℝ) < (ΔT : ℝ) := Nat.cast_pos.mpr h.pos_window
  have hterm : ∀ i, ⟪φ i, w⟫_ℝ ^ 2 ≤ M * |⟪φ i, w⟫_ℝ| := fun i ↦ by
    have habs : |⟪φ i, w⟫_ℝ| ≤ M := by
      calc |⟪φ i, w⟫_ℝ|
          ≤ ‖φ i‖ * ‖w‖ := abs_real_inner_le_norm (φ i) w
        _ = ‖φ i‖ := by rw [hw, mul_one]
        _ ≤ M := hφ i
    calc ⟪φ i, w⟫_ℝ ^ 2
        = |⟪φ i, w⟫_ℝ| * |⟪φ i, w⟫_ℝ| := by rw [← sq_abs, sq]
      _ ≤ M * |⟪φ i, w⟫_ℝ| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
  have hsum : ∑ i ∈ Finset.Ico t (t + ΔT), ⟪φ i, w⟫_ℝ ^ 2 ≤
      M * ∑ i ∈ Finset.Ico t (t + ΔT), |⟪φ i, w⟫_ℝ| := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hterm i
  have havg := h.2.2 t w hw
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hΔT_pos] at havg
  have hmul : (ΔT : ℝ) * (ε / M) * M ≤ M * ∑ i ∈ Finset.Ico t (t + ΔT), |⟪φ i, w⟫_ℝ| := by
    calc (ΔT : ℝ) * (ε / M) * M
        = ε * (ΔT : ℝ) := by field_simp [hM.ne']
      _ ≤ ∑ i ∈ Finset.Ico t (t + ΔT), ⟪φ i, w⟫_ℝ ^ 2 := havg
      _ ≤ M * ∑ i ∈ Finset.Ico t (t + ΔT), |⟪φ i, w⟫_ℝ| := hsum
  have hle : (ΔT : ℝ) * (ε / M) ≤ ∑ i ∈ Finset.Ico t (t + ΔT), |⟪φ i, w⟫_ℝ| :=
    le_of_mul_le_mul_right (by linarith) hM
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hΔT_pos]
  linarith

end PersistentExcitation

/-! ### 3. Blockwise exponential descent -/

section BlockDescent

/-- Blockwise exponential descent from an antitone Lyapunov sequence `V : ℕ → ℝ` contracting across
every block of length `ΔT > 0`: reduces directly to `Optimization.linear_descent_le_exp` along the
subsequence `j ↦ V (j * ΔT)`. -/
theorem block_linear_descent_le_exp {ΔT : ℕ} (hΔT : 0 < ΔT) {μ : ℝ} {V : ℕ → ℝ}
    (hV_nonneg : ∀ k, 0 ≤ V k) (hV_antitone : ∀ k, V (k + 1) ≤ V k)
    (hblock : ∀ k ≥ ΔT, V k ≤ (1 - μ) * V (k - ΔT)) (k : ℕ) :
    V k ≤ Real.exp (-μ * ((k / ΔT : ℕ) : ℝ)) * V 0 := by
  have hanti : Antitone V := antitone_nat_of_succ_le hV_antitone
  have hdiv_le : (k / ΔT) * ΔT ≤ k := (Nat.le_div_iff_mul_le hΔT).mp le_rfl
  have hVk_le : V k ≤ V ((k / ΔT) * ΔT) := hanti hdiv_le
  have hstep : ∀ j ≥ 0, μ * V (j * ΔT) ≤ V (j * ΔT) - V ((j + 1) * ΔT) := fun j _ ↦ by
    have hge : ΔT ≤ (j + 1) * ΔT := Nat.le_mul_of_pos_left ΔT (Nat.succ_pos j)
    have hsub : (j + 1) * ΔT - ΔT = j * ΔT := by
      rw [add_mul, one_mul, Nat.add_sub_cancel]
    have hb := hblock ((j + 1) * ΔT) hge
    rw [hsub] at hb
    linarith
  have hexp := linear_descent_le_exp (γ := μ) (k₀ := 0) (k := k / ΔT)
    (Δ := fun j ↦ V (j * ΔT)) (fun j _ ↦ hV_nonneg (j * ΔT)) hstep (Nat.zero_le _)
  simp only [Nat.sub_zero, zero_mul] at hexp
  exact hVk_le.trans hexp

/-- Floor-cast formulation of `Optimization.block_linear_descent_le_exp`. -/
theorem block_linear_descent_le_exp_floor {ΔT : ℕ} (hΔT : 0 < ΔT) {μ : ℝ} {V : ℕ → ℝ}
    (hV_nonneg : ∀ k, 0 ≤ V k) (hV_antitone : ∀ k, V (k + 1) ≤ V k)
    (hblock : ∀ k ≥ ΔT, V k ≤ (1 - μ) * V (k - ΔT)) (k : ℕ) :
    V k ≤ Real.exp (-μ * (Nat.floor ((k : ℝ) / (ΔT : ℝ)) : ℝ)) * V 0 := by
  rw [Nat.floor_div_eq_div]
  exact block_linear_descent_le_exp hΔT hV_nonneg hV_antitone hblock k

end BlockDescent

/-! ### 4. `Memℓp ∞` norm bounds, `EuclideanSpace` characterizations, and witnesses -/

section EuclideanAndBoundedness

/-- Any sequence `φ : ι → E` with uniformly bounded norm (`∀ k, ‖φ k‖ ≤ C`) satisfies
`Memℓp φ ∞`. -/
theorem memℓp_infty_of_norm_le {ι E : Type*} [NormedAddCommGroup E] {φ : ι → E} {C : ℝ}
    (h : ∀ k, ‖φ k‖ ≤ C) : Memℓp φ ∞ :=
  memℓp_infty_iff.mpr ⟨C, Set.forall_mem_range.mpr h⟩

/-- Every `Memℓp φ ∞` sequence admits a nonnegative uniform norm bound `C ≥ 0`. -/
theorem exists_norm_le_of_memℓp_infty {ι E : Type*} [NormedAddCommGroup E] {φ : ι → E}
    (hφ : Memℓp φ ∞) : ∃ C ≥ 0, ∀ k, ‖φ k‖ ≤ C := by
  obtain ⟨C, hC⟩ := memℓp_infty_iff.mp hφ
  exact ⟨max C 0, le_max_right C 0, fun k ↦ (hC ⟨k, rfl⟩).trans (le_max_left C 0)⟩

/-- Coordinate characterization of `IsPersistentlyExciting` on `EuclideanSpace ℝ (Fin d)`. -/
theorem isPersistentlyExciting_euclideanSpace_iff {d : ℕ}
    (φ : ℕ → EuclideanSpace ℝ (Fin d)) (ΔT : ℕ) (ε : ℝ) :
    IsPersistentlyExciting φ ΔT ε ↔
      0 < ΔT ∧ 0 < ε ∧ ∀ (t : ℕ) (w : EuclideanSpace ℝ (Fin d)),
        (∑ j : Fin d, w j ^ 2) = 1 →
          ε ≤ (1 / (ΔT : ℝ)) * ∑ i ∈ Finset.Ico t (t + ΔT), |∑ j : Fin d, φ i j * w j| := by
  have hnorm : ∀ w : EuclideanSpace ℝ (Fin d), (‖w‖ = 1 ↔ (∑ j : Fin d, w j ^ 2) = 1) := by
    intro w
    rw [← EuclideanSpace.real_norm_sq_eq w]
    exact ⟨fun h ↦ by rw [h, one_pow], fun h ↦ by
      have hsq : ‖w‖ ^ 2 = 1 ^ 2 := by simpa using h
      exact (sq_eq_sq₀ (norm_nonneg w) zero_le_one).mp hsq⟩
  have hinner : ∀ (i : ℕ) (w : EuclideanSpace ℝ (Fin d)),
      |⟪φ i, w⟫_ℝ| = |∑ j : Fin d, φ i j * w j| := by
    intro i w
    simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  simp only [isPersistentlyExciting_iff, hnorm, hinner]

/-- Alternating standard-basis sequence in `EuclideanSpace ℝ (Fin 2)`: `(1, 0)` at even steps and
`(0, 1)` at odd steps. -/
def altBasis2 (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (if k % 2 = 0 then ![1, 0] else ![0, 1])

/-- Definitional equality for `Optimization.altBasis2`. -/
theorem altBasis2_def :
    altBasis2 = fun k ↦ WithLp.toLp 2 (if k % 2 = 0 then ![1, 0] else ![0, 1]) :=
  rfl

@[simp, grind =]
theorem altBasis2_apply (k : ℕ) :
    altBasis2 k = WithLp.toLp 2 (if k % 2 = 0 then ![1, 0] else ![0, 1]) :=
  rfl

/-- `Optimization.altBasis2` is bounded in `ℓ^∞` (in fact has unit norm at every step). -/
theorem memℓp_infty_altBasis2 : Memℓp altBasis2 ∞ := by
  refine memℓp_infty_of_norm_le (C := 1) fun k ↦ ?_
  rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  by_cases hk : k % 2 = 0 <;> simp [hk]

/-- Positive witness: `Optimization.altBasis2` is persistently exciting with window `ΔT = 2` and
sharp level `ε = 1 / 2`. -/
theorem isPersistentlyExciting_altBasis2 : IsPersistentlyExciting altBasis2 2 (1 / 2) := by
  rw [isPersistentlyExciting_euclideanSpace_iff]
  refine ⟨by norm_num, by norm_num, fun t w hw ↦ ?_⟩
  rw [Fin.sum_univ_two] at hw
  have hsum_ico : Finset.Ico t (t + 2) = {t, t + 1} := by
    ext i
    simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hne : t ≠ t + 1 := Nat.ne_of_lt (Nat.lt_succ_self t)
  rw [hsum_ico, Finset.sum_pair hne]
  have hmod : (t % 2 = 0 ∧ (t + 1) % 2 ≠ 0) ∨ (t % 2 ≠ 0 ∧ (t + 1) % 2 = 0) := by omega
  have hpair : |∑ j : Fin 2, altBasis2 t j * w j| +
      |∑ j : Fin 2, altBasis2 (t + 1) j * w j| = |w 0| + |w 1| := by
    rcases hmod with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · simp [Fin.sum_univ_two, h0, h1]
    · simp [Fin.sum_univ_two, h0, h1, add_comm]
  have hw0_le : |w 0| ≤ 1 := by
    have hsq : |w 0| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg (w 1)]
    exact le_of_sq_le_sq hsq zero_le_one
  have hw1_le : |w 1| ≤ 1 := by
    have hsq : |w 1| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg (w 0)]
    exact le_of_sq_le_sq hsq zero_le_one
  have hone_le : 1 ≤ |w 0| + |w 1| := by
    have h0 : w 0 ^ 2 ≤ |w 0| := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (w 0)]
    have h1 : w 1 ^ 2 ≤ |w 1| := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (w 1)]
    linarith
  rw [hpair]
  norm_num
  linarith

/-- Window-sharpness counterexample: `Optimization.altBasis2` fails persistent excitation on
windows of length `ΔT = 1` for every `ε`. -/
theorem not_isPersistentlyExciting_altBasis2_one :
    ∀ ε, ¬ IsPersistentlyExciting altBasis2 1 ε := by
  intro ε h
  rw [isPersistentlyExciting_euclideanSpace_iff] at h
  obtain ⟨_, hε, hall⟩ := h
  have hbad := hall 0 (WithLp.toLp 2 ![0, 1]) (by simp [Fin.sum_univ_two])
  simp [Fin.sum_univ_two] at hbad
  linarith

/-- Constant unit vector sequence `k ↦ (1, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
def constUnit2 (_ : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

/-- Definitional equality for `Optimization.constUnit2`. -/
theorem constUnit2_def : constUnit2 = fun _ ↦ WithLp.toLp 2 ![1, 0] :=
  rfl

@[simp, grind =]
theorem constUnit2_apply (k : ℕ) : constUnit2 k = WithLp.toLp 2 ![1, 0] :=
  rfl

/-- Rank-deficient boundedness counterexample: `Optimization.constUnit2` fails persistent
excitation for every window `ΔT` and level `ε` along the orthogonal unit direction `(0, 1)`. -/
theorem not_isPersistentlyExciting_constUnit2 :
    ∀ ΔT ε, ¬ IsPersistentlyExciting constUnit2 ΔT ε := by
  intro ΔT ε h
  rw [isPersistentlyExciting_euclideanSpace_iff] at h
  obtain ⟨_, hε, hall⟩ := h
  have hbad := hall 0 (WithLp.toLp 2 ![0, 1]) (by simp [Fin.sum_univ_two])
  simp [Fin.sum_univ_two] at hbad
  linarith

/-- Unbounded axis sequence `k ↦ (k, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
def unboundedAxis2 (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(k : ℝ), 0]

/-- Definitional equality for `Optimization.unboundedAxis2`. -/
theorem unboundedAxis2_def : unboundedAxis2 = fun k : ℕ ↦ WithLp.toLp 2 ![(k : ℝ), 0] :=
  rfl

@[simp, grind =]
theorem unboundedAxis2_apply (k : ℕ) : unboundedAxis2 k = WithLp.toLp 2 ![(k : ℝ), 0] :=
  rfl

/-- Unboundedness witness: `Optimization.unboundedAxis2` does not satisfy `Memℓp · ∞`. -/
theorem not_memℓp_infty_unboundedAxis2 : ¬ Memℓp unboundedAxis2 ∞ := by
  intro h
  obtain ⟨C, _, hC⟩ := exists_norm_le_of_memℓp_infty h
  obtain ⟨k, hk⟩ := exists_nat_gt C
  have hnorm : ‖unboundedAxis2 k‖ = (k : ℝ) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp
  have hk_le := hC k
  rw [hnorm] at hk_le
  linarith

end EuclideanAndBoundedness

end Optimization

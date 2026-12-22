/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.CenteredLogRatio
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Discrete Orthonormal 1D and 2D Haar Wavelet Transforms

Finite-dimensional discrete orthonormal Haar wavelet analysis in one and two dimensions, together
with its canonical bridge to `Convexity.zeroSumHyperplane`:

1. **Single-step 1D filter bank** (`Fourier.haarStepCoarse`, `Fourier.haarStepDetail`,
   `Fourier.haarStepInv`, `Fourier.haarStepLinearEquiv`, `Fourier.haarStepHomeomorph`): decomposes
   `Fin (2 * m) → ℝ` via `(s_{2j} ± s_{2j+1}) / √2` with mutual inversion, sum scaling, Parseval
   and inner-product preservation, and zero-detail iff pairwise constancy.
2. **Multilevel 1D Haar DWT** (`Fourier.HaarDetailIdx`, `Fourier.haarScaling1D`,
   `Fourier.haarDWT1D`, `Fourier.haarIDWT1D`, `Fourier.haarDWT1DLinearEquiv`,
   `Fourier.haarDWT1DHomeomorph`): `L`-level transform on `Fin (2 ^ L) → ℝ`, coarsest scaling
   `(∑ i, s i) / √(2 ^ L)`, zero-sum hyperplane restriction (`Fourier.haarDWT1DZeroSumLinearEquiv`,
   `Fourier.haarDWT1DZeroSumHomeomorph`), Parseval conservation, and `L^∞` bounds.
3. **2D separable Haar DWT** (`Fourier.haarStep2D`, `Fourier.haarStepInv2D`,
   `Fourier.HaarDetailIdx2D`, `Fourier.haarScaling2D`, `Fourier.haarDWT2D`, `Fourier.haarIDWT2D`):
   single-step and `k`-level transforms on `Fin (2 ^ k) × Fin (2 ^ k) → ℝ` with coarsest scaling
   `(∑ p, s p) / 2 ^ k`, zero-sum restriction, Parseval conservation, `L^∞` bounds, and
   `Fourier.haarDetailIdx2DEquiv1D`.
4. **Nontrivial concrete witnesses**: `L = 1` (`Fin 2`), `L = 2` (`Fin 4`), and 2D `k = 1`
   (`Fin 2 × Fin 2`) positive zero-sum and negative non-zero-sum witnesses.

## Main declarations

`haarStepCoarse`, `haarStepDetail`, `haarStepInv`, `haarStepLinearEquiv`, `haarStepHomeomorph`,
`sum_haarStepCoarse`, `inner_haarStepCoarse_add_haarStepDetail`, `parseval_haarStep`,
`haarStepDetail_eq_zero_iff`, `HaarDetailIdx`, `card_haarDetailIdx`, `haarScaling1D`,
`haarDWT1DCoarse`, `haarDWT1DDetail`, `haarDWT1D`, `haarIDWT1D`, `haarDWT1DLinearEquiv`,
`haarDWT1DHomeomorph`, `haarDWT1DCoarse_eq_sum_div_sqrt`, `haarDWT1DCoarse_eq_zero_iff`,
`haarDWT1DZeroSumLinearEquiv`, `haarDWT1DZeroSumHomeomorph`, `inner_haarDWT1D`,
`parseval_haarDWT1D`, `norm_haarDWT1DDetail_le`, `norm_haarIDWT1D_le`, `haarStep2DCoarse`,
`haarStep2DDetail`, `haarStep2D`, `haarStepInv2D`, `haarStep2DLinearEquiv`,
`haarStep2DHomeomorph`, `sum_haarStep2DCoarse`, `parseval_haarStep2D`, `HaarDetailIdx2D`,
`card_haarDetailIdx2D`, `haarScaling2D`, `haarDWT2DCoarse`, `haarDWT2DDetail`, `haarDWT2D`,
`haarIDWT2D`, `haarDWT2DLinearEquiv`, `haarDWT2DHomeomorph`, `haarDWT2DCoarse_eq_sum_div`,
`haarDWT2DZeroSumLinearEquiv`, `haarDWT2DZeroSumHomeomorph`, `parseval_haarDWT2D`,
`norm_haarDWT2DDetail_le`, `haarDetailIdx2DEquiv1D`.

## References

* Xun Tang, Lexing Ying, *Solving the Fokker-Planck equation of discretized Dean-Kawasaki models
  with functional hierarchical tensor*, arXiv:2503.22816 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Fourier

/-! ### 1. Single-Step 1D Orthonormal Haar Filter Bank -/

section HaarStep1D

private def finTwoMulEquiv (m : ℕ) : Fin m × Fin 2 ≃ Fin (2 * m) where
  toFun p := ⟨2 * p.1.val + p.2.val, by omega⟩
  invFun i := (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩)
  left_inv p := by ext <;> simp <;> omega
  right_inv i := by ext; simp; omega
private lemma sum_fin_two_mul {M : Type*} [AddCommMonoid M] (m : ℕ) (f : Fin (2 * m) → M) :
    ∑ i : Fin (2 * m), f i =
        ∑ j : Fin m, (f ⟨2 * j.val, by omega⟩ + f ⟨2 * j.val + 1, by omega⟩) := by
  rw [← (finTwoMulEquiv m).sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Fin.sum_univ_two]; rfl
private lemma sqrt_two_mul_self : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
private lemma sqrt_two_ne_zero : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
private lemma two_div_sqrt_two : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
  rw [show (2 : ℝ) / Real.sqrt 2 = (Real.sqrt 2 * Real.sqrt 2) / Real.sqrt 2 by
    rw [sqrt_two_mul_self], mul_div_cancel_right₀ _ sqrt_two_ne_zero]
private lemma div_sqrt_self {x : ℝ} (hx : 0 < x) : x / Real.sqrt x = Real.sqrt x := by
  rw [div_eq_iff (Real.sqrt_pos.mpr hx).ne', Real.mul_self_sqrt hx.le]
private lemma sqrt_two_pow_eq (n : ℕ) : (Real.sqrt 2) ^ n = Real.sqrt ((2 : ℝ) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_succ', Real.sqrt_mul zero_le_two, ih]
private lemma sum_fin_cast {a b : ℕ} (h : a = b) (f : Fin b → ℝ) :
    ∑ i : Fin a, (f ∘ Fin.cast h) i = ∑ j : Fin b, f j :=
  Fintype.sum_equiv (Fin.castOrderIso h).toEquiv _ _ fun _ ↦ rfl
private lemma sum_fin_cast_mul {a b : ℕ} (h : a = b) (f g : Fin b → ℝ) :
    ∑ i : Fin a, (f ∘ Fin.cast h) i * (g ∘ Fin.cast h) i = ∑ j : Fin b, f j * g j :=
  Fintype.sum_equiv (Fin.castOrderIso h).toEquiv _ _ fun _ ↦ rfl
private lemma sq_le_sum_sq {ι : Type*} [Fintype ι] (f : ι → ℝ) (i : ι) :
    f i ^ 2 ≤ ∑ j : ι, f j ^ 2 :=
  Finset.single_le_sum (fun j _ ↦ sq_nonneg (f j)) (Finset.mem_univ i)
private lemma sum_sq_le_card_mul_norm_sq {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    ∑ i : ι, f i ^ 2 ≤ (Fintype.card ι : ℝ) * ‖f‖ ^ 2 := by
  calc ∑ i : ι, f i ^ 2 ≤ ∑ _i : ι, ‖f‖ ^ 2 := Finset.sum_le_sum fun i _ ↦
        sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg f)]; simpa only [Real.norm_eq_abs] using
          norm_le_pi_norm f i)
    _ = (Fintype.card ι : ℝ) * ‖f‖ ^ 2 := by simp
private lemma abs_le_sqrt_mul_of_sq_le {C x B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hx : x ^ 2 ≤ C * B ^ 2) : |x| ≤ Real.sqrt C * B := by
  rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg C) hB), mul_pow, Real.sq_sqrt hC]
  exact Real.abs_le_sqrt hx
private lemma abs_le_sqrt_card_mul_norm {κ : Type*} [Fintype κ] {x : ℝ} {g : κ → ℝ}
    (hx : x ^ 2 ≤ ∑ j : κ, g j ^ 2) : |x| ≤ Real.sqrt (Fintype.card κ) * ‖g‖ :=
  abs_le_sqrt_mul_of_sq_le (Nat.cast_nonneg _) (norm_nonneg g)
    (hx.trans (sum_sq_le_card_mul_norm_sq g))
private lemma norm_le_sqrt_card_mul_norm {ι κ : Type*} [Fintype ι] [Fintype κ] {f : ι → ℝ}
    {g : κ → ℝ} (hsum : ∑ i : ι, f i ^ 2 ≤ ∑ j : κ, g j ^ 2) :
    ‖f‖ ≤ Real.sqrt (Fintype.card κ) * ‖g‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg g))]
  intro i; rw [Real.norm_eq_abs]
  exact abs_le_sqrt_card_mul_norm ((sq_le_sum_sq f i).trans hsum)
private lemma norm_inv_le_sqrt_mul_norm {ι α : Type*} [Fintype ι] [Fintype α] {y : ℝ}
    {c : ι → ℝ} {f : α → ℝ} (hsum : ∑ a : α, f a ^ 2 = y ^ 2 + ∑ i : ι, c i ^ 2) :
    ‖f‖ ≤ Real.sqrt (1 + Fintype.card ι) * ‖(y, c)‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg (y, c)))]
  intro a
  have hp1 : y ^ 2 ≤ ‖(y, c)‖ ^ 2 := sq_le_sq.mpr (by
    rw [abs_of_nonneg (norm_nonneg (y, c))]; simpa only [Real.norm_eq_abs] using norm_fst_le (y, c))
  have hp2 : ‖c‖ ≤ ‖(y, c)‖ := norm_snd_le (y, c)
  have hbound : f a ^ 2 ≤ (1 + (Fintype.card ι : ℝ)) * ‖(y, c)‖ ^ 2 := by
    calc f a ^ 2 ≤ ∑ b : α, f b ^ 2 := sq_le_sum_sq f a
      _ = y ^ 2 + ∑ i : ι, c i ^ 2 := hsum
      _ ≤ ‖(y, c)‖ ^ 2 + (Fintype.card ι : ℝ) * ‖c‖ ^ 2 :=
            add_le_add hp1 (sum_sq_le_card_mul_norm_sq c)
      _ ≤ ‖(y, c)‖ ^ 2 + (Fintype.card ι : ℝ) * ‖(y, c)‖ ^ 2 := by gcongr
      _ = (1 + (Fintype.card ι : ℝ)) * ‖(y, c)‖ ^ 2 := by ring
  rw [Real.norm_eq_abs]; exact abs_le_sqrt_mul_of_sq_le (by positivity) (norm_nonneg (y, c)) hbound

/-- Single-step 1D Haar coarse (low-pass) filter: `j ↦ (s (2j) + s (2j + 1)) / √2`. -/
noncomputable def haarStepCoarse {m : ℕ} (s : Fin (2 * m) → ℝ) : Fin m → ℝ :=
  fun j ↦ (s ⟨2 * j.val, by omega⟩ + s ⟨2 * j.val + 1, by omega⟩) / Real.sqrt 2
/-- Single-step 1D Haar detail (high-pass) filter: `j ↦ (s (2j) - s (2j + 1)) / √2`. -/
noncomputable def haarStepDetail {m : ℕ} (s : Fin (2 * m) → ℝ) : Fin m → ℝ :=
  fun j ↦ (s ⟨2 * j.val, by omega⟩ - s ⟨2 * j.val + 1, by omega⟩) / Real.sqrt 2
/-- Single-step 1D inverse Haar filter bank reconstructing `Fin (2 * m) → ℝ` from `(y, c)`. -/
noncomputable def haarStepInv {m : ℕ} (y c : Fin m → ℝ) : Fin (2 * m) → ℝ := fun i ↦
  if i.val % 2 = 0 then (y ⟨i.val / 2, by omega⟩ + c ⟨i.val / 2, by omega⟩) / Real.sqrt 2
  else (y ⟨i.val / 2, by omega⟩ - c ⟨i.val / 2, by omega⟩) / Real.sqrt 2

section
variable {m : ℕ}
lemma haarStepCoarse_def (s : Fin (2 * m) → ℝ) : haarStepCoarse s =
    fun j ↦ (s ⟨2 * j.val, by omega⟩ + s ⟨2 * j.val + 1, by omega⟩) / Real.sqrt 2 := rfl
@[simp, grind =] lemma haarStepCoarse_apply (s : Fin (2 * m) → ℝ) (j : Fin m) :
    haarStepCoarse s j =
        (s ⟨2 * j.val, by omega⟩ + s ⟨2 * j.val + 1, by omega⟩) / Real.sqrt 2 := rfl
lemma haarStepDetail_def (s : Fin (2 * m) → ℝ) : haarStepDetail s =
    fun j ↦ (s ⟨2 * j.val, by omega⟩ - s ⟨2 * j.val + 1, by omega⟩) / Real.sqrt 2 := rfl
@[simp, grind =] lemma haarStepDetail_apply (s : Fin (2 * m) → ℝ) (j : Fin m) :
    haarStepDetail s j =
        (s ⟨2 * j.val, by omega⟩ - s ⟨2 * j.val + 1, by omega⟩) / Real.sqrt 2 := rfl
lemma haarStepInv_def (y c : Fin m → ℝ) : haarStepInv y c = fun i ↦
    if i.val % 2 = 0 then (y ⟨i.val / 2, by omega⟩ + c ⟨i.val / 2, by omega⟩) / Real.sqrt 2
    else (y ⟨i.val / 2, by omega⟩ - c ⟨i.val / 2, by omega⟩) / Real.sqrt 2 := rfl
@[simp, grind =] lemma haarStepInv_apply (y c : Fin m → ℝ) (i : Fin (2 * m)) :
    haarStepInv y c i = if i.val % 2 = 0
      then (y ⟨i.val / 2, by omega⟩ + c ⟨i.val / 2, by omega⟩) / Real.sqrt 2
      else (y ⟨i.val / 2, by omega⟩ - c ⟨i.val / 2, by omega⟩) / Real.sqrt 2 := rfl
lemma haarStepInv_even (y c : Fin m → ℝ) (j : Fin m) :
    haarStepInv y c ⟨2 * j.val, by omega⟩ = (y j + c j) / Real.sqrt 2 := by
  have hj : (⟨2 * j.val / 2, by have := j.isLt; omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
  rw [haarStepInv_apply, ite_eq_left (by simp), hj]
lemma haarStepInv_odd (y c : Fin m → ℝ) (j : Fin m) :
    haarStepInv y c ⟨2 * j.val + 1, by omega⟩ = (y j - c j) / Real.sqrt 2 := by
  have hj : (⟨(2 * j.val + 1) / 2, by have := j.isLt; omega⟩ : Fin m) = j :=
      Fin.ext (by dsimp; omega)
  rw [haarStepInv_apply, ite_eq_right (by dsimp; omega), hj]
@[simp] lemma haarStepCoarse_zero : haarStepCoarse (0 : Fin (2 * m) → ℝ) = 0 := by ext j; simp
@[simp] lemma haarStepCoarse_add (s t : Fin (2 * m) → ℝ) :
    haarStepCoarse (s + t) = haarStepCoarse s + haarStepCoarse t := by ext j; simp; ring
@[simp] lemma haarStepCoarse_smul (a : ℝ) (s : Fin (2 * m) → ℝ) :
    haarStepCoarse (a • s) = a • haarStepCoarse s := by ext j; simp; ring
@[simp] lemma haarStepDetail_zero : haarStepDetail (0 : Fin (2 * m) → ℝ) = 0 := by ext j; simp
@[simp] lemma haarStepDetail_add (s t : Fin (2 * m) → ℝ) :
    haarStepDetail (s + t) = haarStepDetail s + haarStepDetail t := by ext j; simp; ring
@[simp] lemma haarStepDetail_smul (a : ℝ) (s : Fin (2 * m) → ℝ) :
    haarStepDetail (a • s) = a • haarStepDetail s := by ext j; simp; ring
@[simp] lemma haarStepInv_zero : haarStepInv (0 : Fin m → ℝ) 0 = 0 := by ext i; simp
@[simp] lemma haarStepInv_add (y₁ c₁ y₂ c₂ : Fin m → ℝ) :
    haarStepInv (y₁ + y₂) (c₁ + c₂) = haarStepInv y₁ c₁ + haarStepInv y₂ c₂ := by
  ext i; simp only [haarStepInv_apply, Pi.add_apply]; split_ifs <;> ring
@[simp] lemma haarStepInv_smul (a : ℝ) (y c : Fin m → ℝ) :
    haarStepInv (a • y) (a • c) = a • haarStepInv y c := by
  ext i; simp only [haarStepInv_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

/-- On a constant vector, `haarStepCoarse` rescales the constant by `√2`. -/
theorem haarStepCoarse_const (a : ℝ) :
    haarStepCoarse (fun _ : Fin (2 * m) ↦ a) = fun _ ↦ Real.sqrt 2 * a := by
  ext j; rw [haarStepCoarse_apply, ← two_mul, mul_div_right_comm, two_div_sqrt_two]
/-- On a constant vector, `haarStepDetail` vanishes identically. -/
theorem haarStepDetail_const (a : ℝ) :
    haarStepDetail (fun _ : Fin (2 * m) ↦ a) = 0 := by ext j; simp
/-- Left-inverse identity for the single-step 1D Haar filter bank. -/
@[simp] theorem haarStepInv_haarStepCoarse_haarStepDetail (s : Fin (2 * m) → ℝ) :
    haarStepInv (haarStepCoarse s) (haarStepDetail s) = s := by
  ext i; rw [haarStepInv_apply]; split_ifs with hmod
  · have hi : (⟨2 * (i.val / 2), by have := i.isLt; omega⟩ : Fin (2 * m)) = i :=
      Fin.ext (by dsimp; omega)
    rw [haarStepCoarse_apply, haarStepDetail_apply, ← add_div, div_div, sqrt_two_mul_self, hi]; ring
  · have hi : (⟨2 * (i.val / 2) + 1, by have := i.isLt; omega⟩ : Fin (2 * m)) = i :=
      Fin.ext (by dsimp; omega)
    rw [haarStepCoarse_apply, haarStepDetail_apply, ← sub_div, div_div, sqrt_two_mul_self, hi]; ring
/-- Right-inverse coarse projection for `Fourier.haarStepInv`. -/
@[simp] theorem haarStepCoarse_haarStepInv (y c : Fin m → ℝ) :
    haarStepCoarse (haarStepInv y c) = y := by
  ext j; rw [haarStepCoarse_apply, haarStepInv_even, haarStepInv_odd,
    ← add_div, div_div, sqrt_two_mul_self]; ring
/-- Right-inverse detail projection for `Fourier.haarStepInv`. -/
@[simp] theorem haarStepDetail_haarStepInv (y c : Fin m → ℝ) :
    haarStepDetail (haarStepInv y c) = c := by
  ext j; rw [haarStepDetail_apply, haarStepInv_even, haarStepInv_odd,
    ← sub_div, div_div, sqrt_two_mul_self]; ring
/-- Exact sum-scaling identity: `∑ j, haarStepCoarse s j = (∑ i, s i) / √2`. -/
theorem sum_haarStepCoarse (s : Fin (2 * m) → ℝ) :
    ∑ j : Fin m, haarStepCoarse s j = (∑ i : Fin (2 * m), s i) / Real.sqrt 2 := by
  rw [sum_fin_two_mul, Finset.sum_div]; rfl
/-- Inner-product preservation for the single-step 1D orthonormal Haar filter bank. -/
theorem inner_haarStepCoarse_add_haarStepDetail (s t : Fin (2 * m) → ℝ) :
    ∑ j : Fin m, haarStepCoarse s j * haarStepCoarse t j +
        ∑ j : Fin m, haarStepDetail s j * haarStepDetail t j = ∑ i : Fin (2 * m), s i * t i := by
  rw [← Finset.sum_add_distrib, sum_fin_two_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [haarStepCoarse_apply, haarStepDetail_apply]
  rw [div_mul_div_comm, div_mul_div_comm, sqrt_two_mul_self, ← add_div]; ring
/-- Parseval energy conservation for the single-step 1D orthonormal Haar filter bank. -/
theorem parseval_haarStep (s : Fin (2 * m) → ℝ) :
    ∑ j : Fin m, haarStepCoarse s j ^ 2 + ∑ j : Fin m, haarStepDetail s j ^ 2 =
      ∑ i : Fin (2 * m), s i ^ 2 := by
  simpa only [sq] using inner_haarStepCoarse_add_haarStepDetail s s
/-- Inner-product preservation in inverse coordinates for `Fourier.haarStepInv`. -/
theorem inner_haarStepInv (y₁ c₁ y₂ c₂ : Fin m → ℝ) :
    ∑ i : Fin (2 * m), haarStepInv y₁ c₁ i * haarStepInv y₂ c₂ i =
      ∑ j : Fin m, y₁ j * y₂ j + ∑ j : Fin m, c₁ j * c₂ j := by
  rw [← inner_haarStepCoarse_add_haarStepDetail (haarStepInv y₁ c₁) (haarStepInv y₂ c₂),
    haarStepCoarse_haarStepInv, haarStepDetail_haarStepInv,
    haarStepCoarse_haarStepInv, haarStepDetail_haarStepInv]
/-- Parseval energy conservation in inverse coordinates for `Fourier.haarStepInv`. -/
theorem sum_sq_haarStepInv (y c : Fin m → ℝ) :
    ∑ i : Fin (2 * m), haarStepInv y c i ^ 2 = ∑ j : Fin m, y j ^ 2 + ∑ j : Fin m, c j ^ 2 := by
  simpa only [sq] using inner_haarStepInv y c y c
/-- The single-step 1D Haar detail vanishes iff `s` is constant on adjacent pairs `(2j, 2j + 1)`. -/
theorem haarStepDetail_eq_zero_iff (s : Fin (2 * m) → ℝ) :
    haarStepDetail s = 0 ↔ ∀ j : Fin m, s ⟨2 * j.val, by omega⟩ = s ⟨2 * j.val + 1, by omega⟩ := by
  refine ⟨fun h j ↦ ?_, fun h ↦ by ext j; simp [haarStepDetail_apply, h j]⟩
  have hj := congr_fun h j; rw [haarStepDetail_apply, Pi.zero_apply, div_eq_zero_iff] at hj
  exact hj.elim (fun hsub ↦ by linarith) fun hsq ↦ absurd hsq sqrt_two_ne_zero
end

/-- Single-step 1D Haar filter bank as an `ℝ`-linear equivalence. -/
noncomputable def haarStepLinearEquiv (m : ℕ) :
    (Fin (2 * m) → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) × (Fin m → ℝ) where
  toFun s := (haarStepCoarse s, haarStepDetail s)
  map_add' s t := Prod.ext (haarStepCoarse_add s t) (haarStepDetail_add s t)
  map_smul' a s := Prod.ext (haarStepCoarse_smul a s) (haarStepDetail_smul a s)
  invFun p := haarStepInv p.1 p.2; left_inv := haarStepInv_haarStepCoarse_haarStepDetail
  right_inv p := Prod.ext (haarStepCoarse_haarStepInv p.1 p.2) (haarStepDetail_haarStepInv p.1 p.2)
@[simp, grind =] lemma haarStepLinearEquiv_apply {m : ℕ} (s : Fin (2 * m) → ℝ) :
    haarStepLinearEquiv m s = (haarStepCoarse s, haarStepDetail s) := rfl
@[simp, grind =] lemma haarStepLinearEquiv_symm_apply {m : ℕ} (p : (Fin m → ℝ) × (Fin m → ℝ)) :
    (haarStepLinearEquiv m).symm p = haarStepInv p.1 p.2 := rfl

/-- Single-step 1D Haar filter bank as a homeomorphism. -/
noncomputable def haarStepHomeomorph (m : ℕ) :
    (Fin (2 * m) → ℝ) ≃ₜ (Fin m → ℝ) × (Fin m → ℝ) where
  toEquiv := (haarStepLinearEquiv m).toEquiv
  continuous_toFun := (haarStepLinearEquiv m).toLinearMap.continuous_of_finiteDimensional
  continuous_invFun := (haarStepLinearEquiv m).symm.toLinearMap.continuous_of_finiteDimensional
@[simp, grind =] lemma haarStepHomeomorph_apply {m : ℕ} (s : Fin (2 * m) → ℝ) :
    haarStepHomeomorph m s = (haarStepCoarse s, haarStepDetail s) := rfl
@[simp, grind =] lemma haarStepHomeomorph_symm_apply {m : ℕ} (p : (Fin m → ℝ) × (Fin m → ℝ)) :
    (haarStepHomeomorph m).symm p = haarStepInv p.1 p.2 := rfl

end HaarStep1D

/-! ### 2. Multilevel 1D Discrete Haar Wavelet Transform -/

section HaarDWT1D

/-- Canonical dyadic detail index type for an `L`-level 1D discrete Haar wavelet transform. -/
abbrev HaarDetailIdx (L : ℕ) : Type := Σ l : Fin L, Fin (2 ^ l.val)

/-- For every `L : ℕ`, `Fourier.HaarDetailIdx L` has cardinality `2 ^ L - 1`. -/
theorem card_haarDetailIdx (L : ℕ) : Fintype.card (HaarDetailIdx L) = 2 ^ L - 1 := by
  rw [Fintype.card_sigma]
  induction L with
  | zero => simp
  | succ L ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Fintype.card_fin] at ih ⊢
      have hpos : 1 ≤ 2 ^ L := Nat.one_le_two_pow; rw [ih, pow_succ]; omega

private lemma sum_haarDetailIdx_succ {M : Type*} [AddCommMonoid M] (L : ℕ)
    (f : HaarDetailIdx (L + 1) → M) : ∑ idx : HaarDetailIdx (L + 1), f idx =
    (∑ idx : HaarDetailIdx L, f ⟨idx.1.castSucc, idx.2⟩) +
      ∑ k : Fin (2 ^ L), f ⟨Fin.last L, k⟩ := by
  rw [Fintype.sum_sigma, Fin.sum_univ_castSucc]; congr 1; rw [Fintype.sum_sigma]; rfl

/-- Intermediate scaling vector at level `l ≤ L` of the `L`-level 1D Haar wavelet transform. -/
noncomputable def haarScaling1D : (L : ℕ) → (Fin (2 ^ L) → ℝ) → (l : ℕ) → l ≤ L → (Fin (2 ^ l) → ℝ)
  | 0, s, l, hl => s ∘ Fin.cast (by rw [Nat.le_zero.mp hl])
  | L + 1, s, l, hl => if h : l = L + 1 then s ∘ Fin.cast (by rw [h])
      else haarScaling1D L (haarStepCoarse (s ∘ Fin.cast (pow_succ' 2 L).symm)) l (by omega)
/-- Level `L` of `haarScaling1D L s` is `s`. -/
@[simp] theorem haarScaling1D_self (L : ℕ) (s : Fin (2 ^ L) → ℝ) :
    haarScaling1D L s L le_rfl = s := by cases L <;> simp [haarScaling1D]
/-- Level-reduction identity for `haarScaling1D` from `L + 1` to `L`. -/
theorem haarScaling1D_succ_level {L : ℕ} (s : Fin (2 ^ (L + 1)) → ℝ) {l : ℕ} (hl : l ≤ L) :
    haarScaling1D (L + 1) s l (Nat.le_succ_of_le hl) =
      haarScaling1D L (haarStepCoarse (s ∘ Fin.cast (pow_succ' 2 L).symm)) l hl := by
  simp [haarScaling1D, Nat.ne_of_lt (Nat.lt_succ_of_le hl)]
/-- One-step coarsening recurrence for `Fourier.haarScaling1D`. -/
theorem haarScaling1D_succ {L : ℕ} (s : Fin (2 ^ L) → ℝ) {l : ℕ} (hl : l + 1 ≤ L) :
    haarScaling1D L s l (Nat.le_of_succ_le hl) =
      haarStepCoarse (haarScaling1D L s (l + 1) hl ∘ Fin.cast (pow_succ' 2 l).symm) := by
  induction L generalizing l with
  | zero => omega
  | succ L ih =>
      rcases Nat.lt_or_eq_of_le hl with hlt | heq
      · have hl' : l + 1 ≤ L := Nat.lt_succ_iff.mp hlt
        rw [haarScaling1D_succ_level s (Nat.le_of_succ_le hl'), haarScaling1D_succ_level s hl']
        exact ih _ hl'
      · obtain rfl : l = L := Nat.succ.inj heq
        rw [haarScaling1D_succ_level s le_rfl, haarScaling1D_self]
        rw [show haarScaling1D (l + 1) s (l + 1) hl = s by
          rw [haarScaling1D]; exact dite_eq_left rfl]

/-- Coarsest scaling coefficient (level `0`) of the `L`-level 1D Haar transform. -/
noncomputable def haarDWT1DCoarse (L : ℕ) (s : Fin (2 ^ L) → ℝ) : ℝ :=
  haarScaling1D L s 0 (Nat.zero_le L) ⟨0, by simp⟩
/-- Detail coefficients at all scales of the `L`-level 1D Haar transform. -/
noncomputable def haarDWT1DDetail (L : ℕ) (s : Fin (2 ^ L) → ℝ) : HaarDetailIdx L → ℝ :=
  fun ⟨l, k⟩ ↦ haarStepDetail (haarScaling1D L s (l.val +
      1) l.isLt ∘ Fin.cast (pow_succ' 2 l.val).symm) k
/-- Full `L`-level 1D discrete Haar wavelet transform. -/
noncomputable def haarDWT1D (L : ℕ) (s : Fin (2 ^ L) → ℝ) : ℝ × (HaarDetailIdx L → ℝ) :=
  (haarDWT1DCoarse L s, haarDWT1DDetail L s)
/-- Exact inverse `L`-level 1D discrete Haar wavelet transform. -/
noncomputable def haarIDWT1D : (L : ℕ) → ℝ × (HaarDetailIdx L → ℝ) → (Fin (2 ^ L) → ℝ)
  | 0, (y0, _) => fun _ ↦ y0
  | L + 1, (y0, c) =>
      haarStepInv (haarIDWT1D L (y0, fun ⟨l, k⟩ ↦ c ⟨l.castSucc, k⟩))
        (fun k ↦ c ⟨Fin.last L, k⟩) ∘ Fin.cast (pow_succ' 2 L)

lemma haarDWT1DCoarse_def (L : ℕ) (s : Fin (2 ^ L) → ℝ) :
    haarDWT1DCoarse L s = haarScaling1D L s 0 (Nat.zero_le L) ⟨0, by simp⟩ := rfl
lemma haarDWT1DDetail_def (L : ℕ) (s : Fin (2 ^ L) → ℝ) : haarDWT1DDetail L s = fun ⟨l, k⟩ ↦
    haarStepDetail (haarScaling1D L s (l.val +
        1) l.isLt ∘ Fin.cast (pow_succ' 2 l.val).symm) k := rfl
lemma haarDWT1D_def (L : ℕ) (s : Fin (2 ^ L) → ℝ) :
    haarDWT1D L s = (haarDWT1DCoarse L s, haarDWT1DDetail L s) := rfl
@[simp] lemma haarDWT1DCoarse_zero (s : Fin (2 ^ 0) → ℝ) :
    haarDWT1DCoarse 0 s = s ⟨0, by simp⟩ := rfl
lemma haarDWT1DCoarse_succ {L : ℕ} (s : Fin (2 ^ (L + 1)) → ℝ) : haarDWT1DCoarse (L + 1) s =
    haarDWT1DCoarse L (haarStepCoarse (s ∘ Fin.cast (pow_succ' 2 L).symm)) := by
  rw [haarDWT1DCoarse_def, haarScaling1D_succ_level s (Nat.zero_le L), haarDWT1DCoarse_def]
@[simp, grind =] lemma haarDWT1DDetail_castSucc {L : ℕ} (s : Fin (2 ^ (L + 1)) → ℝ) (l : Fin L)
    (k : Fin (2 ^ l.val)) : haarDWT1DDetail (L + 1) s ⟨l.castSucc, k⟩ =
      haarDWT1DDetail L (haarStepCoarse (s ∘ Fin.cast (pow_succ' 2 L).symm)) ⟨l, k⟩ := by
  rw [haarDWT1DDetail_def, haarDWT1DDetail_def]; dsimp only [Fin.val_castSucc]
  rw [haarScaling1D_succ_level s l.isLt]
@[simp, grind =] lemma haarDWT1DDetail_last {L : ℕ} (s : Fin (2 ^ (L + 1)) → ℝ)
    (k : Fin (2 ^ L)) :
    haarDWT1DDetail (L + 1) s ⟨Fin.last L, k⟩ =
      haarStepDetail (s ∘ Fin.cast (pow_succ' 2 L).symm) k := by
  rw [haarDWT1DDetail_def]; dsimp only [Fin.val_last]
  rw [show haarScaling1D (L + 1) s (L + 1) (Fin.last L).isLt = s by
    rw [haarScaling1D]; exact dite_eq_left rfl]
@[simp] lemma haarIDWT1D_zero (y0 : ℝ) (c : HaarDetailIdx 0 → ℝ) :
    haarIDWT1D 0 (y0, c) = fun _ ↦ y0 := rfl
lemma haarIDWT1D_succ (L : ℕ) (y0 : ℝ) (c : HaarDetailIdx (L + 1) → ℝ) :
    haarIDWT1D (L + 1) (y0, c) = haarStepInv (haarIDWT1D L (y0, fun ⟨l, k⟩ ↦ c ⟨l.castSucc, k⟩))
      (fun k ↦ c ⟨Fin.last L, k⟩) ∘ Fin.cast (pow_succ' 2 L) := rfl

@[simp] lemma haarDWT1DCoarse_add (L : ℕ) (s t : Fin (2 ^ L) → ℝ) :
    haarDWT1DCoarse L (s + t) = haarDWT1DCoarse L s + haarDWT1DCoarse L t := by
  induction L with
  | zero => rfl
  | succ L ih => simp only [haarDWT1DCoarse_succ, show (s + t) ∘ Fin.cast (pow_succ' 2 L).symm =
      s ∘ Fin.cast (pow_succ' 2 L).symm + t ∘ Fin.cast (pow_succ' 2 L).symm from rfl,
      haarStepCoarse_add, ih]
@[simp] lemma haarDWT1DCoarse_smul (L : ℕ) (a : ℝ) (s : Fin (2 ^ L) → ℝ) :
    haarDWT1DCoarse L (a • s) = a * haarDWT1DCoarse L s := by
  induction L with
  | zero => rfl
  | succ L ih => simp only [haarDWT1DCoarse_succ, show (a • s) ∘ Fin.cast (pow_succ' 2 L).symm =
      a • (s ∘ Fin.cast (pow_succ' 2 L).symm) from rfl, haarStepCoarse_smul, ih]
@[simp] lemma haarDWT1DCoarse_zero_vec (L : ℕ) : haarDWT1DCoarse L 0 = 0 := by
  simpa using haarDWT1DCoarse_smul L 0 0
@[simp] lemma haarDWT1DDetail_add (L : ℕ) (s t : Fin (2 ^ L) → ℝ) :
    haarDWT1DDetail L (s + t) = haarDWT1DDetail L s + haarDWT1DDetail L t := by
  induction L with
  | zero => ext ⟨l, _⟩; exact Fin.elim0 l
  | succ L ih =>
      have hc : (s + t) ∘ Fin.cast (pow_succ' 2 L).symm =
          s ∘ Fin.cast (pow_succ' 2 L).symm + t ∘ Fin.cast (pow_succ' 2 L).symm := rfl
      ext ⟨l, k⟩; induction l using Fin.lastCases with
      | last => simp [haarDWT1DDetail_last, hc]; ring
      | cast l' => simp [haarDWT1DDetail_castSucc, hc, ih]
@[simp] lemma haarDWT1DDetail_smul (L : ℕ) (a : ℝ) (s : Fin (2 ^ L) → ℝ) :
    haarDWT1DDetail L (a • s) = a • haarDWT1DDetail L s := by
  induction L with
  | zero => ext ⟨l, _⟩; exact Fin.elim0 l
  | succ L ih =>
      have hc : (a • s) ∘ Fin.cast (pow_succ' 2 L).symm =
          a • (s ∘ Fin.cast (pow_succ' 2 L).symm) := rfl
      ext ⟨l, k⟩; induction l using Fin.lastCases with
      | last => simp [haarDWT1DDetail_last, hc]; ring
      | cast l' => simp [haarDWT1DDetail_castSucc, hc, ih]
@[simp] lemma haarDWT1DDetail_zero_vec (L : ℕ) : haarDWT1DDetail L 0 = 0 := by
  simpa using haarDWT1DDetail_smul L 0 0

/-- Exact left-inverse identity `haarIDWT1D L (haarDWT1D L s) = s`. -/
@[simp] theorem haarIDWT1D_haarDWT1D (L : ℕ) (s : Fin (2 ^ L) → ℝ) :
    haarIDWT1D L (haarDWT1D L s) = s := by
  induction L with
  | zero =>
      ext i; rw [haarDWT1D_def, haarIDWT1D_zero, haarDWT1DCoarse_zero]
      exact congrArg s (Fin.ext (by have := i.isLt; simp at this; omega))
  | succ L ih =>
      rw [haarDWT1D_def, haarIDWT1D_succ, haarDWT1DCoarse_succ]
      have hsub : (fun p : HaarDetailIdx L ↦ haarDWT1DDetail (L + 1) s ⟨p.1.castSucc, p.2⟩) =
          haarDWT1DDetail L (haarStepCoarse (s ∘ Fin.cast (pow_succ' 2 L).symm)) := by
        ext ⟨l, k⟩; exact haarDWT1DDetail_castSucc s l k
      have htop : (fun k : Fin (2 ^ L) ↦ haarDWT1DDetail (L + 1) s ⟨Fin.last L, k⟩) =
          haarStepDetail (s ∘ Fin.cast (pow_succ' 2 L).symm) := by
        ext k; exact haarDWT1DDetail_last s k
      rw [hsub, htop, ← haarDWT1D_def, ih, haarStepInv_haarStepCoarse_haarStepDetail]; ext i; rfl

/-- Exact right-inverse identity `haarDWT1D L (haarIDWT1D L p) = p`. -/
@[simp] theorem haarDWT1D_haarIDWT1D (L : ℕ) (p : ℝ × (HaarDetailIdx L → ℝ)) :
    haarDWT1D L (haarIDWT1D L p) = p := by
  induction L with
  | zero =>
      rcases p with ⟨y0, c⟩; refine Prod.ext (by simp [haarDWT1D_def]) ?_
      ext ⟨l, _⟩; exact Fin.elim0 l
  | succ L ih =>
      rcases p with ⟨y0, c⟩
      let cSub : HaarDetailIdx L → ℝ := fun q ↦ c ⟨q.1.castSucc, q.2⟩
      have hcomp : haarIDWT1D (L + 1) (y0, c) ∘ Fin.cast (pow_succ' 2 L).symm =
          haarStepInv (haarIDWT1D L (y0, cSub)) (fun k ↦ c ⟨Fin.last L, k⟩) := by
        rw [haarIDWT1D_succ]; ext i; rfl
      have hih := ih (y0, cSub)
      refine Prod.ext ?_ ?_
      · simp only [haarDWT1D_def]; rw [haarDWT1DCoarse_succ, hcomp, haarStepCoarse_haarStepInv]
        exact congrArg Prod.fst hih
      · ext ⟨l, k⟩; simp only [haarDWT1D_def]
        induction l using Fin.lastCases with
        | last => rw [haarDWT1DDetail_last, hcomp, haarStepDetail_haarStepInv]
        | cast l' => rw [haarDWT1DDetail_castSucc, hcomp, haarStepCoarse_haarStepInv]
                     exact congrFun (congrArg Prod.snd hih) ⟨l', k⟩

/-- The `L`-level 1D discrete Haar wavelet transform as an `ℝ`-linear equivalence. -/
noncomputable def haarDWT1DLinearEquiv (L : ℕ) :
    (Fin (2 ^ L) → ℝ) ≃ₗ[ℝ] ℝ × (HaarDetailIdx L → ℝ) where
  toFun := haarDWT1D L
  map_add' s t := Prod.ext (haarDWT1DCoarse_add L s t) (haarDWT1DDetail_add L s t)
  map_smul' a s := Prod.ext (haarDWT1DCoarse_smul L a s) (haarDWT1DDetail_smul L a s)
  invFun := haarIDWT1D L; left_inv := haarIDWT1D_haarDWT1D L; right_inv := haarDWT1D_haarIDWT1D L
@[simp, grind =] lemma haarDWT1DLinearEquiv_apply (L : ℕ) (s : Fin (2 ^ L) → ℝ) :
    haarDWT1DLinearEquiv L s = haarDWT1D L s := rfl
@[simp, grind =] lemma haarDWT1DLinearEquiv_symm_apply (L : ℕ) (p : ℝ × (HaarDetailIdx L → ℝ)) :
    (haarDWT1DLinearEquiv L).symm p = haarIDWT1D L p := rfl

/-- The `L`-level 1D discrete Haar wavelet transform as a homeomorphism. -/
noncomputable def haarDWT1DHomeomorph (L : ℕ) :
    (Fin (2 ^ L) → ℝ) ≃ₜ ℝ × (HaarDetailIdx L → ℝ) where
  toEquiv := (haarDWT1DLinearEquiv L).toEquiv
  continuous_toFun := (haarDWT1DLinearEquiv L).toLinearMap.continuous_of_finiteDimensional
  continuous_invFun := (haarDWT1DLinearEquiv L).symm.toLinearMap.continuous_of_finiteDimensional
@[simp, grind =] lemma haarDWT1DHomeomorph_apply (L : ℕ) (s : Fin (2 ^ L) → ℝ) :
    haarDWT1DHomeomorph L s = haarDWT1D L s := rfl
@[simp, grind =] lemma haarDWT1DHomeomorph_symm_apply (L : ℕ) (p : ℝ × (HaarDetailIdx L → ℝ)) :
    (haarDWT1DHomeomorph L).symm p = haarIDWT1D L p := rfl

/-- Exact coarsest scaling formula: `haarDWT1DCoarse L s = (∑ i, s i) / √(2 ^ L)`. -/
theorem haarDWT1DCoarse_eq_sum_div_sqrt (L : ℕ) (s : Fin (2 ^ L) → ℝ) :
    haarDWT1DCoarse L s = (∑ i : Fin (2 ^ L), s i) / Real.sqrt ((2 : ℝ) ^ L) := by
  induction L with
  | zero => simp
  | succ L ih =>
      rw [haarDWT1DCoarse_succ, ih, sum_haarStepCoarse]
      conv_lhs => rw [sum_fin_cast (pow_succ' 2 L).symm s]
      rw [div_div, show Real.sqrt 2 * Real.sqrt ((2 : ℝ) ^ L) = Real.sqrt ((2 : ℝ) ^ (L + 1)) by
        rw [pow_succ', Real.sqrt_mul zero_le_two]]
/-- Coarsest scaling formula in terms of `(Real.sqrt 2) ^ L`. -/
theorem haarDWT1DCoarse_eq_sum_div_sqrt_pow (L : ℕ) (s : Fin (2 ^ L) → ℝ) :
    haarDWT1DCoarse L s = (∑ i : Fin (2 ^ L), s i) / (Real.sqrt 2) ^ L := by
  rw [haarDWT1DCoarse_eq_sum_div_sqrt, sqrt_two_pow_eq]
/-- On a constant vector `fun _ ↦ a`, `haarDWT1DCoarse L` equals `√(2 ^ L) * a`. -/
theorem haarDWT1DCoarse_const (L : ℕ) (a : ℝ) :
    haarDWT1DCoarse L (fun _ : Fin (2 ^ L) ↦ a) = Real.sqrt ((2 : ℝ) ^ L) * a := by
  rw [haarDWT1DCoarse_eq_sum_div_sqrt]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_div_right_comm, div_sqrt_self (by positivity)]
/-- On any constant vector, all 1D Haar detail coefficients vanish identically. -/
theorem haarDWT1DDetail_const (L : ℕ) (a : ℝ) :
    haarDWT1DDetail L (fun _ : Fin (2 ^ L) ↦ a) = 0 := by
  induction L generalizing a with
  | zero => ext ⟨l, _⟩; exact Fin.elim0 l
  | succ L ih =>
      ext ⟨l, k⟩; induction l using Fin.lastCases with
      | last => rw [haarDWT1DDetail_last]; exact congrFun (haarStepDetail_const a) k
      | cast l' =>
          rw [haarDWT1DDetail_castSucc]
          change haarDWT1DDetail L (haarStepCoarse (fun _ : Fin (2 * 2 ^ L) ↦ a)) ⟨l', k⟩ = 0
          rw [haarStepCoarse_const, ih]; rfl
/-- Characterization of zero coarsest scaling coefficient. -/
theorem haarDWT1DCoarse_eq_zero_iff (L : ℕ) (s : Fin (2 ^ L) → ℝ) :
    haarDWT1DCoarse L s = 0 ↔ ∑ i : Fin (2 ^ L), s i = 0 := by
  rw [haarDWT1DCoarse_eq_sum_div_sqrt, div_eq_zero_iff,
    or_iff_left (Real.sqrt_pos.mpr (by positivity)).ne']
/-- Membership characterization of `Convexity.zeroSumHyperplane (Fin (2 ^ L))`. -/
theorem haarDWT1DCoarse_eq_zero_iff_mem_zeroSumHyperplane (L : ℕ) (s : Fin (2 ^ L) → ℝ) :
    haarDWT1DCoarse L s = 0 ↔ s ∈ Convexity.zeroSumHyperplane (Fin (2 ^ L)) :=
  (haarDWT1DCoarse_eq_zero_iff L s).trans Convexity.mem_zeroSumHyperplane.symm
/-- Reconstructing with zero coarsest scaling coefficient lies in `Convexity.zeroSumHyperplane`. -/
theorem haarIDWT1D_zero_mem_zeroSumHyperplane (L : ℕ) (c : HaarDetailIdx L → ℝ) :
    haarIDWT1D L (0, c) ∈ Convexity.zeroSumHyperplane (Fin (2 ^ L)) := by
  rw [← haarDWT1DCoarse_eq_zero_iff_mem_zeroSumHyperplane]
  exact congrArg Prod.fst (haarDWT1D_haarIDWT1D L (0, c))

/-- Explicit `ℝ`-linear equivalence between `Convexity.zeroSumHyperplane (Fin (2 ^ L))` and
`HaarDetailIdx L → ℝ`. -/
noncomputable def haarDWT1DZeroSumLinearEquiv (L : ℕ) :
    Convexity.zeroSumHyperplane (Fin (2 ^ L)) ≃ₗ[ℝ] (HaarDetailIdx L → ℝ) where
  toFun s := haarDWT1DDetail L s.val
  map_add' s t := haarDWT1DDetail_add L s.val t.val
  map_smul' a s := haarDWT1DDetail_smul L a s.val
  invFun c := ⟨haarIDWT1D L (0, c), haarIDWT1D_zero_mem_zeroSumHyperplane L c⟩
  left_inv s := Subtype.ext <| by
    dsimp only
    rw [← (haarDWT1DCoarse_eq_zero_iff_mem_zeroSumHyperplane L s.val).mpr s.property, ←
        haarDWT1D_def]
    exact haarIDWT1D_haarDWT1D L s.val
  right_inv c := congrArg Prod.snd (haarDWT1D_haarIDWT1D L (0, c))
@[simp, grind =] lemma haarDWT1DZeroSumLinearEquiv_apply (L : ℕ)
    (s : Convexity.zeroSumHyperplane (Fin (2 ^ L))) :
    haarDWT1DZeroSumLinearEquiv L s = haarDWT1DDetail L s.val := rfl
@[simp, grind =] lemma haarDWT1DZeroSumLinearEquiv_symm_apply (L : ℕ) (c : HaarDetailIdx L → ℝ) :
    ((haarDWT1DZeroSumLinearEquiv L).symm c : Fin (2 ^ L) → ℝ) = haarIDWT1D L (0, c) := rfl

/-- Explicit homeomorphism between `Convexity.zeroSumHyperplane (Fin (2 ^ L))` and
`HaarDetailIdx L → ℝ`. -/
noncomputable def haarDWT1DZeroSumHomeomorph (L : ℕ) :
    Convexity.zeroSumHyperplane (Fin (2 ^ L)) ≃ₜ (HaarDetailIdx L → ℝ) where
  toEquiv := (haarDWT1DZeroSumLinearEquiv L).toEquiv
  continuous_toFun := (haarDWT1DZeroSumLinearEquiv L).toLinearMap.continuous_of_finiteDimensional
  continuous_invFun :=
    (haarDWT1DZeroSumLinearEquiv L).symm.toLinearMap.continuous_of_finiteDimensional
@[simp, grind =] lemma haarDWT1DZeroSumHomeomorph_apply (L : ℕ)
    (s : Convexity.zeroSumHyperplane (Fin (2 ^ L))) :
    haarDWT1DZeroSumHomeomorph L s = haarDWT1DDetail L s.val := rfl
@[simp, grind =] lemma haarDWT1DZeroSumHomeomorph_symm_apply (L : ℕ) (c : HaarDetailIdx L → ℝ) :
    ((haarDWT1DZeroSumHomeomorph L).symm c : Fin (2 ^ L) → ℝ) = haarIDWT1D L (0, c) := rfl

/-- Polarized inner-product preservation for the `L`-level 1D discrete Haar wavelet transform. -/
theorem inner_haarDWT1D (L : ℕ) (s t : Fin (2 ^ L) → ℝ) :
    haarDWT1DCoarse L s * haarDWT1DCoarse L t +
        ∑ idx : HaarDetailIdx L, haarDWT1DDetail L s idx * haarDWT1DDetail L t idx =
      ∑ i : Fin (2 ^ L), s i * t i := by
  induction L with
  | zero => simp
  | succ L ih =>
      rw [haarDWT1DCoarse_succ, haarDWT1DCoarse_succ, sum_haarDetailIdx_succ]
      simp only [haarDWT1DDetail_castSucc, haarDWT1DDetail_last]
      rw [← add_assoc, ih, inner_haarStepCoarse_add_haarStepDetail,
        sum_fin_cast_mul (pow_succ' 2 L).symm]
/-- Exact Parseval energy conservation for the `L`-level 1D discrete Haar wavelet transform. -/
theorem parseval_haarDWT1D (L : ℕ) (s : Fin (2 ^ L) → ℝ) :
    haarDWT1DCoarse L s ^ 2 + ∑ idx : HaarDetailIdx L, haarDWT1DDetail L s idx ^ 2 =
      ∑ i : Fin (2 ^ L), s i ^ 2 := by simpa only [sq] using inner_haarDWT1D L s s
/-- Inner-product preservation in inverse coordinates for `Fourier.haarIDWT1D`. -/
theorem inner_haarIDWT1D (L : ℕ) (p q : ℝ × (HaarDetailIdx L → ℝ)) :
    ∑ i : Fin (2 ^ L), haarIDWT1D L p i * haarIDWT1D L q i =
      p.1 * q.1 + ∑ idx : HaarDetailIdx L, p.2 idx * q.2 idx := by
  have hp := haarDWT1D_haarIDWT1D L p; have hq := haarDWT1D_haarIDWT1D L q
  rw [← inner_haarDWT1D L (haarIDWT1D L p) (haarIDWT1D L q),
    show haarDWT1DCoarse L (haarIDWT1D L p) = p.1 from congrArg Prod.fst hp,
    show haarDWT1DCoarse L (haarIDWT1D L q) = q.1 from congrArg Prod.fst hq,
    show haarDWT1DDetail L (haarIDWT1D L p) = p.2 from congrArg Prod.snd hp,
    show haarDWT1DDetail L (haarIDWT1D L q) = q.2 from congrArg Prod.snd hq]
/-- Parseval energy conservation in inverse coordinates for `Fourier.haarIDWT1D`. -/
theorem sum_sq_haarIDWT1D (L : ℕ) (p : ℝ × (HaarDetailIdx L → ℝ)) :
    ∑ i : Fin (2 ^ L), haarIDWT1D L p i ^ 2 = p.1 ^ 2 + ∑ idx : HaarDetailIdx L, p.2 idx ^ 2 := by
  simpa only [sq] using inner_haarIDWT1D L p p
/-- Parseval energy conservation on the zero-sum hyperplane. -/
theorem parseval_haarDWT1D_of_mem_zeroSumHyperplane (L : ℕ) {s : Fin (2 ^ L) → ℝ}
    (hs : s ∈ Convexity.zeroSumHyperplane (Fin (2 ^ L))) :
    ∑ idx : HaarDetailIdx L, haarDWT1DDetail L s idx ^ 2 = ∑ i : Fin (2 ^ L), s i ^ 2 := by
  simpa [(haarDWT1DCoarse_eq_zero_iff_mem_zeroSumHyperplane L s).mpr hs] using
    parseval_haarDWT1D L s
/-- Coordinate bound on the coarsest 1D Haar scaling coefficient. -/
theorem abs_haarDWT1DCoarse_le (L : ℕ) (s : Fin (2 ^ L) → ℝ) :
    |haarDWT1DCoarse L s| ≤ Real.sqrt ((2 : ℝ) ^ L) * ‖s‖ := by
  have hsq : haarDWT1DCoarse L s ^ 2 ≤ ∑ i : Fin (2 ^ L), s i ^ 2 := by
    rw [← parseval_haarDWT1D L s]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  simpa only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using abs_le_sqrt_card_mul_norm hsq
/-- Uniform `L^∞` bound on the 1D Haar detail vector. -/
theorem norm_haarDWT1DDetail_le (L : ℕ) (s : Fin (2 ^ L) → ℝ) :
    ‖haarDWT1DDetail L s‖ ≤ Real.sqrt ((2 : ℝ) ^ L) * ‖s‖ := by
  have hle : ∑ idx : HaarDetailIdx L, haarDWT1DDetail L s idx ^ 2 ≤ ∑ i : Fin (2 ^ L), s i ^ 2 := by
    rw [← parseval_haarDWT1D L s]; exact le_add_of_nonneg_left (sq_nonneg _)
  simpa only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using norm_le_sqrt_card_mul_norm hle
/-- Uniform coordinate bound on every 1D Haar detail coefficient. -/
theorem abs_haarDWT1DDetail_le (L : ℕ) (s : Fin (2 ^ L) → ℝ) (idx : HaarDetailIdx L) :
    |haarDWT1DDetail L s idx| ≤ Real.sqrt ((2 : ℝ) ^ L) * ‖s‖ := by
  rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm _ idx).trans (norm_haarDWT1DDetail_le L s)
/-- Uniform `L^∞` bound on the full 1D Haar transform. -/
theorem norm_haarDWT1D_le (L : ℕ) (s : Fin (2 ^ L) → ℝ) :
    ‖haarDWT1D L s‖ ≤ Real.sqrt ((2 : ℝ) ^ L) * ‖s‖ := by
  rw [haarDWT1D_def, Prod.norm_def, max_le_iff]
  exact ⟨by simpa only [Real.norm_eq_abs] using abs_haarDWT1DCoarse_le L s,
    norm_haarDWT1DDetail_le L s⟩
/-- Uniform `L^∞` bound on the inverse 1D Haar transform. -/
theorem norm_haarIDWT1D_le (L : ℕ) (p : ℝ × (HaarDetailIdx L → ℝ)) :
    ‖haarIDWT1D L p‖ ≤ Real.sqrt ((2 : ℝ) ^ L) * ‖p‖ := by
  have hcard : (1 : ℝ) + (Fintype.card (HaarDetailIdx L) : ℝ) = (2 : ℝ) ^ L := by
    rw [card_haarDetailIdx, Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
  simpa only [hcard] using norm_inv_le_sqrt_mul_norm (sum_sq_haarIDWT1D L p)
/-- Uniform `L^∞` bound on zero-mean inverse 1D Haar reconstruction. -/
theorem norm_haarIDWT1D_zero_le (L : ℕ) (c : HaarDetailIdx L → ℝ) :
    ‖haarIDWT1D L (0, c)‖ ≤ Real.sqrt ((2 : ℝ) ^ L - 1) * ‖c‖ := by
  have hsum : ∑ i : Fin (2 ^ L), haarIDWT1D L (0, c) i ^ 2 ≤
      ∑ idx : HaarDetailIdx L, c idx ^ 2 := by simpa using (sum_sq_haarIDWT1D L (0, c)).le
  simpa only [card_haarDetailIdx, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one] using norm_le_sqrt_card_mul_norm hsum

end HaarDWT1D

/-! ### 3. 2D Separable Discrete Haar Wavelet Transform and Dyadic Tree Bijection -/

section HaarStep2D

private lemma sum_prod_two_mul (m : ℕ) (f : Fin (2 * m) × Fin (2 * m) → ℝ) :
    ∑ p : Fin (2 * m) × Fin (2 * m), f p = ∑ i : Fin m, ∑ j : Fin m,
      (f (⟨2 * i.val, by omega⟩, ⟨2 * j.val, by omega⟩) +
        f (⟨2 * i.val, by omega⟩, ⟨2 * j.val + 1, by omega⟩) +
        f (⟨2 * i.val + 1, by omega⟩, ⟨2 * j.val, by omega⟩) +
        f (⟨2 * i.val + 1, by omega⟩, ⟨2 * j.val + 1, by omega⟩)) := by
  rw [Fintype.sum_prod_type, sum_fin_two_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [sum_fin_two_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Single-step 2D separable Haar coarse (`LL`) subband. -/
noncomputable def haarStep2DCoarse {m : ℕ} (s : Fin (2 * m) × Fin (2 * m) → ℝ) :
    Fin m × Fin m → ℝ :=
  fun p ↦ haarStepCoarse (fun r ↦ haarStepCoarse (fun c ↦ s (r, c)) p.2) p.1
/-- Single-step 2D separable Haar detail subbands `(LH, HL, HH)` on `Fin 3 × Fin m × Fin m`. -/
noncomputable def haarStep2DDetail {m : ℕ} (s : Fin (2 * m) × Fin (2 * m) → ℝ) :
    Fin 3 × Fin m × Fin m → ℝ := fun q ↦
  if q.1 = 0 then haarStepCoarse (fun r ↦ haarStepDetail (fun c ↦ s (r, c)) q.2.2) q.2.1
  else if q.1 = 1 then haarStepDetail (fun r ↦ haarStepCoarse (fun c ↦ s (r, c)) q.2.2) q.2.1
  else haarStepDetail (fun r ↦ haarStepDetail (fun c ↦ s (r, c)) q.2.2) q.2.1
/-- Single-step 2D separable Haar filter bank `(LL, (LH, HL, HH))`. -/
noncomputable def haarStep2D {m : ℕ} (s : Fin (2 * m) × Fin (2 * m) → ℝ) :
    (Fin m × Fin m → ℝ) × (Fin 3 × Fin m × Fin m → ℝ) := (haarStep2DCoarse s, haarStep2DDetail s)
/-- Single-step 2D separable inverse Haar filter bank. -/
noncomputable def haarStepInv2D {m : ℕ} (ll : Fin m × Fin m → ℝ) (d : Fin 3 × Fin m × Fin m → ℝ) :
    Fin (2 * m) × Fin (2 * m) → ℝ := fun p ↦
  haarStepInv (fun j ↦ haarStepInv (fun i ↦ ll (i, j)) (fun i ↦ d (1, i, j)) p.1)
    (fun j ↦ haarStepInv (fun i ↦ d (0, i, j)) (fun i ↦ d (2, i, j)) p.1) p.2

section
variable {m : ℕ}
lemma haarStep2DCoarse_def (s : Fin (2 * m) × Fin (2 * m) → ℝ) : haarStep2DCoarse s =
    fun p ↦ haarStepCoarse (fun r ↦ haarStepCoarse (fun c ↦ s (r, c)) p.2) p.1 := rfl
lemma haarStep2DDetail_def (s : Fin (2 * m) × Fin (2 * m) → ℝ) : haarStep2DDetail s = fun q ↦
    if q.1 = 0 then haarStepCoarse (fun r ↦ haarStepDetail (fun c ↦ s (r, c)) q.2.2) q.2.1
    else if q.1 = 1 then haarStepDetail (fun r ↦ haarStepCoarse (fun c ↦ s (r, c)) q.2.2) q.2.1
    else haarStepDetail (fun r ↦ haarStepDetail (fun c ↦ s (r, c)) q.2.2) q.2.1 := rfl
lemma haarStep2D_def (s : Fin (2 * m) × Fin (2 * m) → ℝ) :
    haarStep2D s = (haarStep2DCoarse s, haarStep2DDetail s) := rfl
lemma haarStepInv2D_def (ll : Fin m × Fin m → ℝ) (d : Fin 3 × Fin m × Fin m → ℝ) :
    haarStepInv2D ll d = fun p ↦
      haarStepInv (fun j ↦ haarStepInv (fun i ↦ ll (i, j)) (fun i ↦ d (1, i, j)) p.1)
        (fun j ↦ haarStepInv (fun i ↦ d (0, i, j)) (fun i ↦ d (2, i, j)) p.1) p.2 := rfl

@[simp, grind =] lemma haarStep2DCoarse_apply (s : Fin (2 * m) × Fin (2 * m) → ℝ) (i j : Fin m) :
    haarStep2DCoarse s (i, j) = (s (⟨2 * i.val, by omega⟩, ⟨2 * j.val, by omega⟩) +
      s (⟨2 * i.val, by omega⟩, ⟨2 * j.val + 1, by omega⟩) +
      s (⟨2 * i.val + 1, by omega⟩, ⟨2 * j.val, by omega⟩) +
      s (⟨2 * i.val + 1, by omega⟩, ⟨2 * j.val + 1, by omega⟩)) / 2 := by
  simp only [haarStep2DCoarse, haarStepCoarse_apply, ← add_div, div_div, sqrt_two_mul_self]; ring
@[simp, grind =] lemma haarStep2DDetail_apply_zero (s : Fin (2 * m) × Fin (2 * m) → ℝ)
    (i j : Fin m) : haarStep2DDetail s (0, i, j) =
      (s (⟨2 * i.val, by omega⟩, ⟨2 * j.val, by omega⟩) -
        s (⟨2 * i.val, by omega⟩, ⟨2 * j.val + 1, by omega⟩) +
        s (⟨2 * i.val + 1, by omega⟩, ⟨2 * j.val, by omega⟩) -
        s (⟨2 * i.val + 1, by omega⟩, ⟨2 * j.val + 1, by omega⟩)) / 2 := by
  simp only [haarStep2DDetail, ↓reduceIte, haarStepCoarse_apply, haarStepDetail_apply,
    ← add_div, div_div, sqrt_two_mul_self]; ring
@[simp, grind =] lemma haarStep2DDetail_apply_one (s : Fin (2 * m) × Fin (2 * m) → ℝ)
    (i j : Fin m) : haarStep2DDetail s (1, i, j) =
      (s (⟨2 * i.val, by omega⟩, ⟨2 * j.val, by omega⟩) +
        s (⟨2 * i.val, by omega⟩, ⟨2 * j.val + 1, by omega⟩) -
        s (⟨2 * i.val + 1, by omega⟩, ⟨2 * j.val, by omega⟩) -
        s (⟨2 * i.val + 1, by omega⟩, ⟨2 * j.val + 1, by omega⟩)) / 2 := by
  simp only [haarStep2DDetail, Fin.reduceEq, ↓reduceIte, haarStepDetail_apply, haarStepCoarse_apply,
    ← sub_div, div_div, sqrt_two_mul_self]; ring
@[simp, grind =] lemma haarStep2DDetail_apply_two (s : Fin (2 * m) × Fin (2 * m) → ℝ)
    (i j : Fin m) : haarStep2DDetail s (2, i, j) =
      (s (⟨2 * i.val, by omega⟩, ⟨2 * j.val, by omega⟩) -
        s (⟨2 * i.val, by omega⟩, ⟨2 * j.val + 1, by omega⟩) -
        s (⟨2 * i.val + 1, by omega⟩, ⟨2 * j.val, by omega⟩) +
        s (⟨2 * i.val + 1, by omega⟩, ⟨2 * j.val + 1, by omega⟩)) / 2 := by
  simp only [haarStep2DDetail, Fin.reduceEq, ↓reduceIte, haarStepDetail_apply,
    ← sub_div, div_div, sqrt_two_mul_self]; ring
@[simp] lemma haarStep2DCoarse_zero :
    haarStep2DCoarse (0 : Fin (2 * m) × Fin (2 * m) → ℝ) = 0 := by ext ⟨i, j⟩; simp
@[simp] lemma haarStep2DCoarse_add (s t : Fin (2 * m) × Fin (2 * m) → ℝ) :
    haarStep2DCoarse (s + t) = haarStep2DCoarse s + haarStep2DCoarse t := by
  ext ⟨i, j⟩; simp; ring
@[simp] lemma haarStep2DCoarse_smul (a : ℝ) (s : Fin (2 * m) × Fin (2 * m) → ℝ) :
    haarStep2DCoarse (a • s) = a • haarStep2DCoarse s := by ext ⟨i, j⟩; simp; ring
@[simp] lemma haarStep2DDetail_zero :
    haarStep2DDetail (0 : Fin (2 * m) × Fin (2 * m) → ℝ) = 0 := by
  ext ⟨b, i, j⟩; fin_cases b <;> simp
@[simp] lemma haarStep2DDetail_add (s t : Fin (2 * m) × Fin (2 * m) → ℝ) :
    haarStep2DDetail (s + t) = haarStep2DDetail s + haarStep2DDetail t := by
  ext ⟨b, i, j⟩; fin_cases b <;> (simp; ring)
@[simp] lemma haarStep2DDetail_smul (a : ℝ) (s : Fin (2 * m) × Fin (2 * m) → ℝ) :
    haarStep2DDetail (a • s) = a • haarStep2DDetail s := by
  ext ⟨b, i, j⟩; fin_cases b <;> (simp; ring)
@[simp] lemma haarStepInv2D_zero : haarStepInv2D (0 : Fin m × Fin m → ℝ) 0 = 0 := by
  ext ⟨r, c⟩; simp [haarStepInv2D_def]
@[simp] lemma haarStepInv2D_add (ll₁ ll₂ : Fin m × Fin m → ℝ)
    (d₁ d₂ : Fin 3 × Fin m × Fin m → ℝ) :
    haarStepInv2D (ll₁ + ll₂) (d₁ + d₂) = haarStepInv2D ll₁ d₁ + haarStepInv2D ll₂ d₂ := by
  ext ⟨r, c⟩; simp only [haarStepInv2D_def, haarStepInv_apply, Pi.add_apply]; split_ifs <;> ring
@[simp] lemma haarStepInv2D_smul (a : ℝ) (ll : Fin m × Fin m → ℝ)
    (d : Fin 3 × Fin m × Fin m → ℝ) :
    haarStepInv2D (a • ll) (a • d) = a • haarStepInv2D ll d := by
  ext ⟨r, c⟩; simp only [haarStepInv2D_def, haarStepInv_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Left-inverse identity for the single-step 2D separable Haar filter bank. -/
@[simp] theorem haarStepInv2D_haarStep2DCoarse_haarStep2DDetail
    (s : Fin (2 * m) × Fin (2 * m) → ℝ) :
    haarStepInv2D (haarStep2DCoarse s) (haarStep2DDetail s) = s := by
  ext ⟨r, c⟩
  have h1 : (fun j ↦ haarStepInv (fun i ↦ haarStep2DCoarse s (i, j))
      (fun i ↦ haarStep2DDetail s (1, i, j)) r) = haarStepCoarse (fun c' ↦ s (r, c')) := by
    ext j; simpa only [haarStep2DCoarse_def, haarStep2DDetail_def, Fin.reduceEq, ↓reduceIte] using
      congr_fun (haarStepInv_haarStepCoarse_haarStepDetail
        (fun r' ↦ haarStepCoarse (fun c' ↦ s (r', c')) j)) r
  have h2 : (fun j ↦ haarStepInv (fun i ↦ haarStep2DDetail s (0, i, j))
      (fun i ↦ haarStep2DDetail s (2, i, j)) r) = haarStepDetail (fun c' ↦ s (r, c')) := by
    ext j; simpa only [haarStep2DDetail_def, ↓reduceIte, Fin.reduceEq] using
      congr_fun (haarStepInv_haarStepCoarse_haarStepDetail
        (fun r' ↦ haarStepDetail (fun c' ↦ s (r', c')) j)) r
  rw [haarStepInv2D_def]; dsimp only; rw [h1, h2]
  exact congr_fun (haarStepInv_haarStepCoarse_haarStepDetail (fun c' ↦ s (r, c'))) c

private lemma haarStepCoarse_row_haarStepInv2D (ll : Fin m × Fin m → ℝ)
    (d : Fin 3 × Fin m × Fin m → ℝ) (r : Fin (2 * m)) :
    haarStepCoarse (fun c ↦ haarStepInv2D ll d (r, c)) =
      fun j ↦ haarStepInv (fun i ↦ ll (i, j)) (fun i ↦ d (1, i, j)) r := by
  ext j; exact congr_fun (haarStepCoarse_haarStepInv _ _) j
private lemma haarStepDetail_row_haarStepInv2D (ll : Fin m × Fin m → ℝ)
    (d : Fin 3 × Fin m × Fin m → ℝ) (r : Fin (2 * m)) :
    haarStepDetail (fun c ↦ haarStepInv2D ll d (r, c)) =
      fun j ↦ haarStepInv (fun i ↦ d (0, i, j)) (fun i ↦ d (2, i, j)) r := by
  ext j; exact congr_fun (haarStepDetail_haarStepInv _ _) j

/-- Right-inverse coarse projection for `Fourier.haarStepInv2D`. -/
@[simp] theorem haarStep2DCoarse_haarStepInv2D (ll : Fin m × Fin m → ℝ)
    (d : Fin 3 × Fin m × Fin m → ℝ) : haarStep2DCoarse (haarStepInv2D ll d) = ll := by
  ext ⟨i, j⟩; rw [haarStep2DCoarse_def]; simp_rw [haarStepCoarse_row_haarStepInv2D]
  exact congr_fun (haarStepCoarse_haarStepInv (fun i' ↦ ll (i', j)) (fun i' ↦ d (1, i', j))) i
/-- Right-inverse detail projection for `Fourier.haarStepInv2D`. -/
@[simp] theorem haarStep2DDetail_haarStepInv2D (ll : Fin m × Fin m → ℝ)
    (d : Fin 3 × Fin m × Fin m → ℝ) : haarStep2DDetail (haarStepInv2D ll d) = d := by
  ext ⟨b, i, j⟩; rw [haarStep2DDetail_def]
  simp_rw [haarStepCoarse_row_haarStepInv2D, haarStepDetail_row_haarStepInv2D]; fin_cases b
  · exact congr_fun (haarStepCoarse_haarStepInv (fun i' ↦ d (0, i', j)) (fun i' ↦ d (2, i', j))) i
  · exact congr_fun (haarStepDetail_haarStepInv (fun i' ↦ ll (i', j)) (fun i' ↦ d (1, i', j))) i
  · exact congr_fun (haarStepDetail_haarStepInv (fun i' ↦ d (0, i', j)) (fun i' ↦ d (2, i', j))) i
/-- Exact sum-scaling identity for the single-step 2D Haar coarse subband. -/
theorem sum_haarStep2DCoarse (s : Fin (2 * m) × Fin (2 * m) → ℝ) :
    ∑ p : Fin m × Fin m, haarStep2DCoarse s p = (∑ p : Fin (2 * m) × Fin (2 * m), s p) / 2 := by
  rw [Fintype.sum_prod_type, sum_prod_two_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by simp [haarStep2DCoarse_apply]
/-- Inner-product preservation for the single-step 2D separable orthonormal Haar filter bank. -/
theorem inner_haarStep2D (s t : Fin (2 * m) × Fin (2 * m) → ℝ) :
    ∑ p : Fin m × Fin m, haarStep2DCoarse s p * haarStep2DCoarse t p +
        ∑ q : Fin 3 × Fin m × Fin m, haarStep2DDetail s q * haarStep2DDetail t q =
      ∑ p : Fin (2 * m) × Fin (2 * m), s p * t p := by
  rw [sum_prod_two_mul, Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [Fin.isValue, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [haarStep2DCoarse_apply, haarStep2DDetail_apply_zero, haarStep2DDetail_apply_one,
    haarStep2DDetail_apply_two]; ring
/-- Parseval energy conservation for the single-step 2D separable orthonormal Haar filter bank. -/
theorem parseval_haarStep2D (s : Fin (2 * m) × Fin (2 * m) → ℝ) :
    ∑ p : Fin m × Fin m, haarStep2DCoarse s p ^ 2 +
        ∑ q : Fin 3 × Fin m × Fin m, haarStep2DDetail s q ^ 2 =
      ∑ p : Fin (2 * m) × Fin (2 * m), s p ^ 2 := by simpa only [sq] using inner_haarStep2D s s
end

/-- Single-step 2D separable Haar filter bank as an `ℝ`-linear equivalence. -/
noncomputable def haarStep2DLinearEquiv (m : ℕ) :
    (Fin (2 * m) × Fin (2 * m) → ℝ) ≃ₗ[ℝ] (Fin m × Fin m → ℝ) × (Fin 3 × Fin m × Fin m → ℝ) where
  toFun := haarStep2D
  map_add' s t := Prod.ext (haarStep2DCoarse_add s t) (haarStep2DDetail_add s t)
  map_smul' a s := Prod.ext (haarStep2DCoarse_smul a s) (haarStep2DDetail_smul a s)
  invFun p := haarStepInv2D p.1 p.2; left_inv := haarStepInv2D_haarStep2DCoarse_haarStep2DDetail
  right_inv p := Prod.ext (haarStep2DCoarse_haarStepInv2D p.1 p.2)
    (haarStep2DDetail_haarStepInv2D p.1 p.2)
@[simp, grind =] lemma haarStep2DLinearEquiv_apply {m : ℕ} (s : Fin (2 * m) × Fin (2 * m) → ℝ) :
    haarStep2DLinearEquiv m s = haarStep2D s := rfl
@[simp, grind =] lemma haarStep2DLinearEquiv_symm_apply {m : ℕ}
    (p : (Fin m × Fin m → ℝ) × (Fin 3 × Fin m × Fin m → ℝ)) :
    (haarStep2DLinearEquiv m).symm p = haarStepInv2D p.1 p.2 := rfl

/-- Single-step 2D separable Haar filter bank as a homeomorphism. -/
noncomputable def haarStep2DHomeomorph (m : ℕ) :
    (Fin (2 * m) × Fin (2 * m) → ℝ) ≃ₜ (Fin m × Fin m → ℝ) × (Fin 3 × Fin m × Fin m → ℝ) where
  toEquiv := (haarStep2DLinearEquiv m).toEquiv
  continuous_toFun := (haarStep2DLinearEquiv m).toLinearMap.continuous_of_finiteDimensional
  continuous_invFun := (haarStep2DLinearEquiv m).symm.toLinearMap.continuous_of_finiteDimensional
@[simp, grind =] lemma haarStep2DHomeomorph_apply {m : ℕ} (s : Fin (2 * m) × Fin (2 * m) → ℝ) :
    haarStep2DHomeomorph m s = haarStep2D s := rfl
@[simp, grind =] lemma haarStep2DHomeomorph_symm_apply {m : ℕ}
    (p : (Fin m × Fin m → ℝ) × (Fin 3 × Fin m × Fin m → ℝ)) :
    (haarStep2DHomeomorph m).symm p = haarStepInv2D p.1 p.2 := rfl

end HaarStep2D

section HaarDWT2D

private lemma sum_prod_fin_cast {a b : ℕ} (h : a = b) (f : Fin b × Fin b → ℝ) :
    ∑ p : Fin a × Fin a, (f ∘ Prod.map (Fin.cast h) (Fin.cast h)) p = ∑ q : Fin b × Fin b, f q :=
  Fintype.sum_equiv (Equiv.prodCongr (Fin.castOrderIso h).toEquiv
    (Fin.castOrderIso h).toEquiv) _ _ fun _ ↦ rfl
private lemma sum_prod_fin_cast_mul {a b : ℕ} (h : a = b) (f g : Fin b × Fin b → ℝ) :
    ∑ p : Fin a × Fin a, (f ∘ Prod.map (Fin.cast h) (Fin.cast h)) p *
        (g ∘ Prod.map (Fin.cast h) (Fin.cast h)) p = ∑ q : Fin b × Fin b, f q * g q :=
  Fintype.sum_equiv (Equiv.prodCongr (Fin.castOrderIso h).toEquiv
    (Fin.castOrderIso h).toEquiv) _ _ fun _ ↦ rfl

/-- Canonical detail index type for a `k`-level 2D separable discrete Haar wavelet transform. -/
abbrev HaarDetailIdx2D (k : ℕ) : Type := Σ l : Fin k, Fin 3 × Fin (2 ^ l.val) × Fin (2 ^ l.val)

/-- For every `k : ℕ`, `Fourier.HaarDetailIdx2D k` has cardinality `4 ^ k - 1`. -/
theorem card_haarDetailIdx2D (k : ℕ) : Fintype.card (HaarDetailIdx2D k) = 4 ^ k - 1 := by
  rw [Fintype.card_sigma]
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Fintype.card_prod, Fintype.card_fin] at ih ⊢
      have h4 : 2 ^ k * 2 ^ k = 4 ^ k := by rw [← mul_pow]; norm_num
      have hpos : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num); rw [ih, h4, pow_succ]; omega
/-- Cardinality of `Fourier.HaarDetailIdx2D k` expressed as `2 ^ (2 * k) - 1`. -/
theorem card_haarDetailIdx2D_eq_two_pow (k : ℕ) :
    Fintype.card (HaarDetailIdx2D k) = 2 ^ (2 * k) - 1 := by
  rw [card_haarDetailIdx2D, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]

private lemma sum_haarDetailIdx2D_succ {M : Type*} [AddCommMonoid M] (k : ℕ)
    (f : HaarDetailIdx2D (k + 1) → M) : ∑ idx : HaarDetailIdx2D (k + 1), f idx =
    (∑ idx : HaarDetailIdx2D k, f ⟨idx.1.castSucc, idx.2⟩) +
      ∑ q : Fin 3 × Fin (2 ^ k) × Fin (2 ^ k), f ⟨Fin.last k, q⟩ := by
  rw [Fintype.sum_sigma, Fin.sum_univ_castSucc]; congr 1; rw [Fintype.sum_sigma]; rfl

/-- Intermediate 2D scaling grid at level `l ≤ k` of the `k`-level 2D separable Haar transform. -/
noncomputable def haarScaling2D : (k : ℕ) → (Fin (2 ^ k) × Fin (2 ^ k) → ℝ) → (l : ℕ) → l ≤ k →
    (Fin (2 ^ l) × Fin (2 ^ l) → ℝ)
  | 0, s, l, hl => s ∘ Prod.map (Fin.cast (by rw [Nat.le_zero.mp hl]))
      (Fin.cast (by rw [Nat.le_zero.mp hl]))
  | k + 1, s, l, hl => if h : l = k + 1 then
      s ∘ Prod.map (Fin.cast (by rw [h])) (Fin.cast (by rw [h]))
      else haarScaling2D k (haarStep2DCoarse
        (s ∘ Prod.map (Fin.cast (pow_succ' 2 k).symm) (Fin.cast (pow_succ' 2 k).symm))) l (by omega)
/-- Level `k` of `haarScaling2D k s` is `s`. -/
@[simp] theorem haarScaling2D_self (k : ℕ) (s : Fin (2 ^ k) × Fin (2 ^ k) → ℝ) :
    haarScaling2D k s k le_rfl = s := by cases k <;> simp [haarScaling2D]
/-- Level-reduction identity for `haarScaling2D` from `k + 1` to `k`. -/
theorem haarScaling2D_succ_level {k : ℕ} (s : Fin (2 ^ (k + 1)) × Fin (2 ^ (k + 1)) → ℝ)
    {l : ℕ} (hl : l ≤ k) : haarScaling2D (k + 1) s l (Nat.le_succ_of_le hl) = haarScaling2D k
      (haarStep2DCoarse (s ∘ Prod.map (Fin.cast (pow_succ' 2 k).symm)
        (Fin.cast (pow_succ' 2 k).symm))) l hl := by
  simp [haarScaling2D, Nat.ne_of_lt (Nat.lt_succ_of_le hl)]

/-- Coarsest scaling coefficient (level `0`) of the `k`-level 2D Haar transform. -/
noncomputable def haarDWT2DCoarse (k : ℕ) (s : Fin (2 ^ k) × Fin (2 ^ k) → ℝ) : ℝ :=
  haarScaling2D k s 0 (Nat.zero_le k) (⟨0, by simp⟩, ⟨0, by simp⟩)
/-- Detail coefficients at all scales and bands of the `k`-level 2D Haar transform. -/
noncomputable def haarDWT2DDetail (k : ℕ) (s : Fin (2 ^ k) × Fin (2 ^ k) → ℝ) :
    HaarDetailIdx2D k → ℝ := fun ⟨l, q⟩ ↦ haarStep2DDetail (haarScaling2D k s (l.val + 1) l.isLt ∘
  Prod.map (Fin.cast (pow_succ' 2 l.val).symm) (Fin.cast (pow_succ' 2 l.val).symm)) q
/-- Full `k`-level 2D separable discrete Haar wavelet transform. -/
noncomputable def haarDWT2D (k : ℕ) (s : Fin (2 ^ k) × Fin (2 ^ k) → ℝ) :
    ℝ × (HaarDetailIdx2D k → ℝ) := (haarDWT2DCoarse k s, haarDWT2DDetail k s)
/-- Exact inverse `k`-level 2D separable discrete Haar wavelet transform. -/
noncomputable def haarIDWT2D :
    (k : ℕ) → ℝ × (HaarDetailIdx2D k → ℝ) → (Fin (2 ^ k) × Fin (2 ^ k) → ℝ)
  | 0, (y0, _) => fun _ ↦ y0
  | k + 1, (y0, c) => haarStepInv2D (haarIDWT2D k (y0, fun ⟨l, q⟩ ↦ c ⟨l.castSucc, q⟩))
      (fun q ↦ c ⟨Fin.last k, q⟩) ∘ Prod.map (Fin.cast (pow_succ' 2 k)) (Fin.cast (pow_succ' 2 k))

lemma haarDWT2DCoarse_def (k : ℕ) (s : Fin (2 ^ k) × Fin (2 ^ k) → ℝ) :
    haarDWT2DCoarse k s = haarScaling2D k s 0 (Nat.zero_le k) (⟨0, by simp⟩, ⟨0, by simp⟩) := rfl
lemma haarDWT2DDetail_def (k : ℕ) (s : Fin (2 ^ k) × Fin (2 ^ k) → ℝ) :
    haarDWT2DDetail k s = fun ⟨l, q⟩ ↦ haarStep2DDetail (haarScaling2D k s (l.val + 1) l.isLt ∘
      Prod.map (Fin.cast (pow_succ' 2 l.val).symm) (Fin.cast (pow_succ' 2 l.val).symm)) q := rfl
lemma haarDWT2D_def (k : ℕ) (s : Fin (2 ^ k) × Fin (2 ^ k) → ℝ) :
    haarDWT2D k s = (haarDWT2DCoarse k s, haarDWT2DDetail k s) := rfl
@[simp] lemma haarDWT2DCoarse_zero (s : Fin (2 ^ 0) × Fin (2 ^ 0) → ℝ) :
    haarDWT2DCoarse 0 s = s (⟨0, by simp⟩, ⟨0, by simp⟩) := rfl
lemma haarDWT2DCoarse_succ {k : ℕ} (s : Fin (2 ^ (k + 1)) × Fin (2 ^ (k + 1)) → ℝ) :
    haarDWT2DCoarse (k + 1) s = haarDWT2DCoarse k (haarStep2DCoarse
      (s ∘ Prod.map (Fin.cast (pow_succ' 2 k).symm) (Fin.cast (pow_succ' 2 k).symm))) := by
  rw [haarDWT2DCoarse_def, haarScaling2D_succ_level s (Nat.zero_le k), haarDWT2DCoarse_def]
@[simp, grind =] lemma haarDWT2DDetail_castSucc {k : ℕ}
    (s : Fin (2 ^ (k + 1)) × Fin (2 ^ (k + 1)) → ℝ) (l : Fin k)
    (q : Fin 3 × Fin (2 ^ l.val) × Fin (2 ^ l.val)) :
    haarDWT2DDetail (k + 1) s ⟨l.castSucc, q⟩ = haarDWT2DDetail k (haarStep2DCoarse
      (s ∘ Prod.map (Fin.cast (pow_succ' 2 k).symm) (Fin.cast (pow_succ' 2 k).symm))) ⟨l, q⟩ := by
  rw [haarDWT2DDetail_def, haarDWT2DDetail_def]; dsimp only [Fin.val_castSucc]
  rw [haarScaling2D_succ_level s l.isLt]
@[simp, grind =] lemma haarDWT2DDetail_last {k : ℕ}
    (s : Fin (2 ^ (k + 1)) × Fin (2 ^ (k + 1)) → ℝ) (q : Fin 3 × Fin (2 ^ k) × Fin (2 ^ k)) :
    haarDWT2DDetail (k + 1) s ⟨Fin.last k, q⟩ = haarStep2DDetail
      (s ∘ Prod.map (Fin.cast (pow_succ' 2 k).symm) (Fin.cast (pow_succ' 2 k).symm)) q := by
  rw [haarDWT2DDetail_def]; dsimp only [Fin.val_last]
  rw [show haarScaling2D (k + 1) s (k + 1) (Fin.last k).isLt = s by
    rw [haarScaling2D]; exact dite_eq_left rfl]
@[simp] lemma haarIDWT2D_zero (y0 : ℝ) (c : HaarDetailIdx2D 0 → ℝ) :
    haarIDWT2D 0 (y0, c) = fun _ ↦ y0 := rfl
lemma haarIDWT2D_succ (k : ℕ) (y0 : ℝ) (c : HaarDetailIdx2D (k + 1) → ℝ) :
    haarIDWT2D (k + 1) (y0, c) = haarStepInv2D (haarIDWT2D k (y0, fun ⟨l, q⟩ ↦ c ⟨l.castSucc, q⟩))
      (fun q ↦ c ⟨Fin.last k, q⟩) ∘
      Prod.map (Fin.cast (pow_succ' 2 k)) (Fin.cast (pow_succ' 2 k)) := rfl

@[simp] lemma haarDWT2DCoarse_add (k : ℕ) (s t : Fin (2 ^ k) × Fin (2 ^ k) → ℝ) :
    haarDWT2DCoarse k (s + t) = haarDWT2DCoarse k s + haarDWT2DCoarse k t := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [haarDWT2DCoarse_succ, show (s + t) ∘ Prod.map
      (Fin.cast (pow_succ' 2 k).symm) (Fin.cast (pow_succ' 2 k).symm) =
      s ∘ Prod.map (Fin.cast (pow_succ' 2 k).symm) (Fin.cast (pow_succ' 2 k).symm) +
      t ∘ Prod.map (Fin.cast (pow_succ' 2 k).symm) (Fin.cast (pow_succ' 2 k).symm) from rfl,
      haarStep2DCoarse_add, ih]
@[simp] lemma haarDWT2DCoarse_smul (k : ℕ) (a : ℝ) (s : Fin (2 ^ k) × Fin (2 ^ k) → ℝ) :
    haarDWT2DCoarse k (a • s) = a * haarDWT2DCoarse k s := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [haarDWT2DCoarse_succ, show (a • s) ∘ Prod.map
      (Fin.cast (pow_succ' 2 k).symm) (Fin.cast (pow_succ' 2 k).symm) =
      a • (s ∘ Prod.map (Fin.cast (pow_succ' 2 k).symm) (Fin.cast (pow_succ' 2 k).symm)) from rfl,
      haarStep2DCoarse_smul, ih]
@[simp] lemma haarDWT2DDetail_add (k : ℕ) (s t : Fin (2 ^ k) × Fin (2 ^ k) → ℝ) :
    haarDWT2DDetail k (s + t) = haarDWT2DDetail k s + haarDWT2DDetail k t := by
  induction k with
  | zero => ext ⟨l, _⟩; exact Fin.elim0 l
  | succ k ih =>
      have hc : (s + t) ∘ Prod.map (Fin.cast (pow_succ' 2 k).symm) (Fin.cast (pow_succ' 2 k).symm) =
          s ∘ Prod.map (Fin.cast (pow_succ' 2 k).symm) (Fin.cast (pow_succ' 2 k).symm) +
          t ∘ Prod.map (Fin.cast (pow_succ' 2 k).symm) (Fin.cast (pow_succ' 2 k).symm) := rfl
      ext ⟨l, q⟩; induction l using Fin.lastCases with
      | last => simp [haarDWT2DDetail_last, hc]
      | cast l' => simp [haarDWT2DDetail_castSucc, hc, ih]
@[simp] lemma haarDWT2DDetail_smul (k : ℕ) (a : ℝ) (s : Fin (2 ^ k) × Fin (2 ^ k) → ℝ) :
    haarDWT2DDetail k (a • s) = a • haarDWT2DDetail k s := by
  induction k with
  | zero => ext ⟨l, _⟩; exact Fin.elim0 l
  | succ k ih =>
      have hc : (a • s) ∘ Prod.map (Fin.cast (pow_succ' 2 k).symm) (Fin.cast (pow_succ' 2 k).symm) =
          a • (s ∘ Prod.map (Fin.cast (pow_succ' 2 k).symm) (Fin.cast (pow_succ' 2 k).symm)) := rfl
      ext ⟨l, q⟩; induction l using Fin.lastCases with
      | last => simp [haarDWT2DDetail_last, hc]
      | cast l' => simp [haarDWT2DDetail_castSucc, hc, ih]

/-- Exact left-inverse identity `haarIDWT2D k (haarDWT2D k s) = s`. -/
@[simp] theorem haarIDWT2D_haarDWT2D (k : ℕ) (s : Fin (2 ^ k) × Fin (2 ^ k) → ℝ) :
    haarIDWT2D k (haarDWT2D k s) = s := by
  induction k with
  | zero =>
      ext ⟨i, j⟩; rw [haarDWT2D_def, haarIDWT2D_zero, haarDWT2DCoarse_zero]
      exact congrArg s (Prod.ext (Fin.ext (by have := i.isLt; simp at this; omega))
        (Fin.ext (by have := j.isLt; simp at this; omega)))
  | succ k ih =>
      rw [haarDWT2D_def, haarIDWT2D_succ, haarDWT2DCoarse_succ]
      have hsub : (fun p : HaarDetailIdx2D k ↦ haarDWT2DDetail (k + 1) s ⟨p.1.castSucc, p.2⟩) =
          haarDWT2DDetail k (haarStep2DCoarse (s ∘
            Prod.map (Fin.cast (pow_succ' 2 k).symm) (Fin.cast (pow_succ' 2 k).symm))) := by
        ext ⟨l, q⟩; exact haarDWT2DDetail_castSucc s l q
      have htop : (fun q : Fin 3 × Fin (2 ^ k) × Fin (2 ^ k) ↦
          haarDWT2DDetail (k + 1) s ⟨Fin.last k, q⟩) = haarStep2DDetail (s ∘ Prod.map
            (Fin.cast (pow_succ' 2 k).symm) (Fin.cast (pow_succ' 2 k).symm)) := by
        ext q; exact haarDWT2DDetail_last s q
      rw [hsub, htop, ← haarDWT2D_def, ih, haarStepInv2D_haarStep2DCoarse_haarStep2DDetail]
      ext ⟨i, j⟩; rfl

/-- Exact right-inverse identity `haarDWT2D k (haarIDWT2D k p) = p`. -/
@[simp] theorem haarDWT2D_haarIDWT2D (k : ℕ) (p : ℝ × (HaarDetailIdx2D k → ℝ)) :
    haarDWT2D k (haarIDWT2D k p) = p := by
  induction k with
  | zero =>
      rcases p with ⟨y0, c⟩; refine Prod.ext (by simp [haarDWT2D_def]) ?_
      ext ⟨l, _⟩; exact Fin.elim0 l
  | succ k ih =>
      rcases p with ⟨y0, c⟩
      let cSub : HaarDetailIdx2D k → ℝ := fun q ↦ c ⟨q.1.castSucc, q.2⟩
      have hcomp : haarIDWT2D (k + 1) (y0, c) ∘
          Prod.map (Fin.cast (pow_succ' 2 k).symm) (Fin.cast (pow_succ' 2 k).symm) =
          haarStepInv2D (haarIDWT2D k (y0, cSub)) (fun q ↦ c ⟨Fin.last k, q⟩) := by
        rw [haarIDWT2D_succ]; ext ⟨i, j⟩; rfl
      have hih := ih (y0, cSub)
      refine Prod.ext ?_ ?_
      · simp only [haarDWT2D_def]; rw [haarDWT2DCoarse_succ, hcomp, haarStep2DCoarse_haarStepInv2D]
        exact congrArg Prod.fst hih
      · ext ⟨l, q⟩; simp only [haarDWT2D_def]
        induction l using Fin.lastCases with
        | last => rw [haarDWT2DDetail_last, hcomp, haarStep2DDetail_haarStepInv2D]
        | cast l' => rw [haarDWT2DDetail_castSucc, hcomp, haarStep2DCoarse_haarStepInv2D]
                     exact congrFun (congrArg Prod.snd hih) ⟨l', q⟩

/-- The `k`-level 2D separable discrete Haar wavelet transform as an `ℝ`-linear equivalence. -/
noncomputable def haarDWT2DLinearEquiv (k : ℕ) :
    (Fin (2 ^ k) × Fin (2 ^ k) → ℝ) ≃ₗ[ℝ] ℝ × (HaarDetailIdx2D k → ℝ) where
  toFun := haarDWT2D k
  map_add' s t := Prod.ext (haarDWT2DCoarse_add k s t) (haarDWT2DDetail_add k s t)
  map_smul' a s := Prod.ext (haarDWT2DCoarse_smul k a s) (haarDWT2DDetail_smul k a s)
  invFun := haarIDWT2D k; left_inv := haarIDWT2D_haarDWT2D k; right_inv := haarDWT2D_haarIDWT2D k
@[simp, grind =] lemma haarDWT2DLinearEquiv_apply (k : ℕ) (s : Fin (2 ^ k) × Fin (2 ^ k) → ℝ) :
    haarDWT2DLinearEquiv k s = haarDWT2D k s := rfl
@[simp, grind =] lemma haarDWT2DLinearEquiv_symm_apply (k : ℕ) (p : ℝ × (HaarDetailIdx2D k → ℝ)) :
    (haarDWT2DLinearEquiv k).symm p = haarIDWT2D k p := rfl

/-- The `k`-level 2D separable discrete Haar wavelet transform as a homeomorphism. -/
noncomputable def haarDWT2DHomeomorph (k : ℕ) :
    (Fin (2 ^ k) × Fin (2 ^ k) → ℝ) ≃ₜ ℝ × (HaarDetailIdx2D k → ℝ) where
  toEquiv := (haarDWT2DLinearEquiv k).toEquiv
  continuous_toFun := (haarDWT2DLinearEquiv k).toLinearMap.continuous_of_finiteDimensional
  continuous_invFun := (haarDWT2DLinearEquiv k).symm.toLinearMap.continuous_of_finiteDimensional
@[simp, grind =] lemma haarDWT2DHomeomorph_apply (k : ℕ) (s : Fin (2 ^ k) × Fin (2 ^ k) → ℝ) :
    haarDWT2DHomeomorph k s = haarDWT2D k s := rfl
@[simp, grind =] lemma haarDWT2DHomeomorph_symm_apply (k : ℕ) (p : ℝ × (HaarDetailIdx2D k → ℝ)) :
    (haarDWT2DHomeomorph k).symm p = haarIDWT2D k p := rfl

/-- Exact coarsest scaling formula: `haarDWT2DCoarse k s = (∑ p, s p) / 2 ^ k`. -/
theorem haarDWT2DCoarse_eq_sum_div (k : ℕ) (s : Fin (2 ^ k) × Fin (2 ^ k) → ℝ) :
    haarDWT2DCoarse k s = (∑ p : Fin (2 ^ k) × Fin (2 ^ k), s p) / (2 : ℝ) ^ k := by
  induction k with
  | zero => simp [Fintype.sum_prod_type]
  | succ k ih =>
      rw [haarDWT2DCoarse_succ, ih, sum_haarStep2DCoarse]
      conv_lhs => rw [sum_prod_fin_cast (pow_succ' 2 k).symm s]
      rw [div_div, show (2 : ℝ) * (2 : ℝ) ^ k = (2 : ℝ) ^ (k + 1) by rw [pow_succ']]
/-- On any constant 2D grid `fun _ ↦ a`, all 2D Haar detail coefficients vanish identically. -/
theorem haarDWT2DDetail_const (k : ℕ) (a : ℝ) :
    haarDWT2DDetail k (fun _ : Fin (2 ^ k) × Fin (2 ^ k) ↦ a) = 0 := by
  induction k generalizing a with
  | zero => ext ⟨l, _⟩; exact Fin.elim0 l
  | succ k ih =>
      ext ⟨l, q⟩; induction l using Fin.lastCases with
      | last => rcases q with ⟨b, i, j⟩; fin_cases b <;> simp
      | cast l' =>
          rw [haarDWT2DDetail_castSucc]
          have hcoarse : haarStep2DCoarse (fun _ : Fin (2 * 2 ^ k) × Fin (2 * 2 ^ k) ↦ a) =
              fun _ ↦ 2 * a := by ext ⟨i, j⟩; simp; ring
          change haarDWT2DDetail k
            (haarStep2DCoarse (fun _ : Fin (2 * 2 ^ k) × Fin (2 * 2 ^ k) ↦ a)) ⟨l', q⟩ = 0
          rw [hcoarse, ih]; rfl
/-- Characterization of zero coarsest 2D Haar scaling coefficient. -/
theorem haarDWT2DCoarse_eq_zero_iff (k : ℕ) (s : Fin (2 ^ k) × Fin (2 ^ k) → ℝ) :
    haarDWT2DCoarse k s = 0 ↔ ∑ p : Fin (2 ^ k) × Fin (2 ^ k), s p = 0 := by
  rw [haarDWT2DCoarse_eq_sum_div, div_eq_zero_iff, or_iff_left (by positivity : (2 : ℝ) ^ k ≠ 0)]
/-- Membership characterization of `Convexity.zeroSumHyperplane` in 2D via `haarDWT2DCoarse`. -/
theorem haarDWT2DCoarse_eq_zero_iff_mem_zeroSumHyperplane (k : ℕ)
    (s : Fin (2 ^ k) × Fin (2 ^ k) → ℝ) :
    haarDWT2DCoarse k s = 0 ↔ s ∈ Convexity.zeroSumHyperplane (Fin (2 ^ k) × Fin (2 ^ k)) :=
  (haarDWT2DCoarse_eq_zero_iff k s).trans Convexity.mem_zeroSumHyperplane.symm
/-- Reconstructing a 2D grid with zero coarsest scaling coefficient lies in
`Convexity.zeroSumHyperplane (Fin (2 ^ k) × Fin (2 ^ k))`. -/
theorem haarIDWT2D_zero_mem_zeroSumHyperplane (k : ℕ) (c : HaarDetailIdx2D k → ℝ) :
    haarIDWT2D k (0, c) ∈ Convexity.zeroSumHyperplane (Fin (2 ^ k) × Fin (2 ^ k)) := by
  rw [← haarDWT2DCoarse_eq_zero_iff_mem_zeroSumHyperplane]
  exact congrArg Prod.fst (haarDWT2D_haarIDWT2D k (0, c))

/-- Explicit `ℝ`-linear equivalence between `Convexity.zeroSumHyperplane` in 2D and
`HaarDetailIdx2D k → ℝ`. -/
noncomputable def haarDWT2DZeroSumLinearEquiv (k : ℕ) :
    Convexity.zeroSumHyperplane (Fin (2 ^ k) × Fin (2 ^ k)) ≃ₗ[ℝ] (HaarDetailIdx2D k → ℝ) where
  toFun s := haarDWT2DDetail k s.val
  map_add' s t := haarDWT2DDetail_add k s.val t.val
  map_smul' a s := haarDWT2DDetail_smul k a s.val
  invFun c := ⟨haarIDWT2D k (0, c), haarIDWT2D_zero_mem_zeroSumHyperplane k c⟩
  left_inv s := Subtype.ext <| by
    dsimp only
    rw [← (haarDWT2DCoarse_eq_zero_iff_mem_zeroSumHyperplane k s.val).mpr s.property, ←
        haarDWT2D_def]
    exact haarIDWT2D_haarDWT2D k s.val
  right_inv c := congrArg Prod.snd (haarDWT2D_haarIDWT2D k (0, c))
@[simp, grind =] lemma haarDWT2DZeroSumLinearEquiv_apply (k : ℕ)
    (s : Convexity.zeroSumHyperplane (Fin (2 ^ k) × Fin (2 ^ k))) :
    haarDWT2DZeroSumLinearEquiv k s = haarDWT2DDetail k s.val := rfl
@[simp, grind =] lemma haarDWT2DZeroSumLinearEquiv_symm_apply (k : ℕ) (c : HaarDetailIdx2D k → ℝ) :
    ((haarDWT2DZeroSumLinearEquiv k).symm c : Fin (2 ^ k) × Fin (2 ^ k) → ℝ) =
      haarIDWT2D k (0, c) := rfl

/-- Explicit homeomorphism between `Convexity.zeroSumHyperplane` in 2D and
`HaarDetailIdx2D k → ℝ`. -/
noncomputable def haarDWT2DZeroSumHomeomorph (k : ℕ) :
    Convexity.zeroSumHyperplane (Fin (2 ^ k) × Fin (2 ^ k)) ≃ₜ (HaarDetailIdx2D k → ℝ) where
  toEquiv := (haarDWT2DZeroSumLinearEquiv k).toEquiv
  continuous_toFun := (haarDWT2DZeroSumLinearEquiv k).toLinearMap.continuous_of_finiteDimensional
  continuous_invFun :=
    (haarDWT2DZeroSumLinearEquiv k).symm.toLinearMap.continuous_of_finiteDimensional
@[simp, grind =] lemma haarDWT2DZeroSumHomeomorph_apply (k : ℕ)
    (s : Convexity.zeroSumHyperplane (Fin (2 ^ k) × Fin (2 ^ k))) :
    haarDWT2DZeroSumHomeomorph k s = haarDWT2DDetail k s.val := rfl
@[simp, grind =] lemma haarDWT2DZeroSumHomeomorph_symm_apply (k : ℕ) (c : HaarDetailIdx2D k → ℝ) :
    ((haarDWT2DZeroSumHomeomorph k).symm c : Fin (2 ^ k) × Fin (2 ^ k) → ℝ) =
      haarIDWT2D k (0, c) := rfl

/-- Polarized inner-product preservation for the `k`-level 2D separable Haar transform. -/
theorem inner_haarDWT2D (k : ℕ) (s t : Fin (2 ^ k) × Fin (2 ^ k) → ℝ) :
    haarDWT2DCoarse k s * haarDWT2DCoarse k t +
        ∑ idx : HaarDetailIdx2D k, haarDWT2DDetail k s idx * haarDWT2DDetail k t idx =
      ∑ p : Fin (2 ^ k) × Fin (2 ^ k), s p * t p := by
  induction k with
  | zero => simp [Fintype.sum_prod_type]
  | succ k ih =>
      rw [haarDWT2DCoarse_succ, haarDWT2DCoarse_succ, sum_haarDetailIdx2D_succ]
      simp only [haarDWT2DDetail_castSucc, haarDWT2DDetail_last]
      rw [← add_assoc, ih, inner_haarStep2D, sum_prod_fin_cast_mul (pow_succ' 2 k).symm]
/-- Exact Parseval energy conservation for the `k`-level 2D separable Haar transform. -/
theorem parseval_haarDWT2D (k : ℕ) (s : Fin (2 ^ k) × Fin (2 ^ k) → ℝ) :
    haarDWT2DCoarse k s ^ 2 + ∑ idx : HaarDetailIdx2D k, haarDWT2DDetail k s idx ^ 2 =
      ∑ p : Fin (2 ^ k) × Fin (2 ^ k), s p ^ 2 := by simpa only [sq] using inner_haarDWT2D k s s
/-- Parseval energy conservation in inverse coordinates for `Fourier.haarIDWT2D`. -/
theorem sum_sq_haarIDWT2D (k : ℕ) (p : ℝ × (HaarDetailIdx2D k → ℝ)) :
    ∑ x : Fin (2 ^ k) × Fin (2 ^ k), haarIDWT2D k p x ^ 2 =
      p.1 ^ 2 + ∑ idx : HaarDetailIdx2D k, p.2 idx ^ 2 := by
  have hp := haarDWT2D_haarIDWT2D k p
  rw [← parseval_haarDWT2D k (haarIDWT2D k p),
    show haarDWT2DCoarse k (haarIDWT2D k p) = p.1 from congrArg Prod.fst hp,
    show haarDWT2DDetail k (haarIDWT2D k p) = p.2 from congrArg Prod.snd hp]
private lemma sqrt_card_fin_prod (k : ℕ) :
    Real.sqrt (Fintype.card (Fin (2 ^ k) × Fin (2 ^ k))) = (2 : ℝ) ^ k := by
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← sq, Real.sqrt_sq (by positivity)]
/-- Coordinate bound on the coarsest 2D Haar scaling coefficient. -/
theorem abs_haarDWT2DCoarse_le (k : ℕ) (s : Fin (2 ^ k) × Fin (2 ^ k) → ℝ) :
    |haarDWT2DCoarse k s| ≤ (2 : ℝ) ^ k * ‖s‖ := by
  have hsq : haarDWT2DCoarse k s ^ 2 ≤ ∑ p : Fin (2 ^ k) × Fin (2 ^ k), s p ^ 2 := by
    rw [← parseval_haarDWT2D k s]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  simpa only [sqrt_card_fin_prod] using abs_le_sqrt_card_mul_norm hsq
/-- Uniform `L^∞` bound on the 2D Haar detail vector: `‖haarDWT2DDetail k s‖ ≤ 2 ^ k * ‖s‖`. -/
theorem norm_haarDWT2DDetail_le (k : ℕ) (s : Fin (2 ^ k) × Fin (2 ^ k) → ℝ) :
    ‖haarDWT2DDetail k s‖ ≤ (2 : ℝ) ^ k * ‖s‖ := by
  have hle : ∑ idx : HaarDetailIdx2D k, haarDWT2DDetail k s idx ^ 2 ≤
      ∑ p : Fin (2 ^ k) × Fin (2 ^ k), s p ^ 2 := by
    rw [← parseval_haarDWT2D k s]; exact le_add_of_nonneg_left (sq_nonneg _)
  simpa only [sqrt_card_fin_prod] using norm_le_sqrt_card_mul_norm hle
/-- Uniform coordinate bound on every 2D Haar detail coefficient. -/
theorem abs_haarDWT2DDetail_le (k : ℕ) (s : Fin (2 ^ k) × Fin (2 ^ k) → ℝ)
    (idx : HaarDetailIdx2D k) : |haarDWT2DDetail k s idx| ≤ (2 : ℝ) ^ k * ‖s‖ := by
  rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm _ idx).trans (norm_haarDWT2DDetail_le k s)
/-- Uniform `L^∞` bound on the full 2D Haar transform: `‖haarDWT2D k s‖ ≤ 2 ^ k * ‖s‖`. -/
theorem norm_haarDWT2D_le (k : ℕ) (s : Fin (2 ^ k) × Fin (2 ^ k) → ℝ) :
    ‖haarDWT2D k s‖ ≤ (2 : ℝ) ^ k * ‖s‖ := by
  rw [haarDWT2D_def, Prod.norm_def, max_le_iff]
  exact ⟨by simpa only [Real.norm_eq_abs] using abs_haarDWT2DCoarse_le k s,
    norm_haarDWT2DDetail_le k s⟩
/-- Uniform `L^∞` bound on the inverse 2D Haar transform: `‖haarIDWT2D k p‖ ≤ 2 ^ k * ‖p‖`. -/
theorem norm_haarIDWT2D_le (k : ℕ) (p : ℝ × (HaarDetailIdx2D k → ℝ)) :
    ‖haarIDWT2D k p‖ ≤ (2 : ℝ) ^ k * ‖p‖ := by
  have hcard : (1 : ℝ) + (Fintype.card (HaarDetailIdx2D k) : ℝ) = ((2 : ℝ) ^ k) ^ 2 := by
    rw [card_haarDetailIdx2D_eq_two_pow, Nat.cast_sub Nat.one_le_two_pow]
    push_cast; rw [mul_comm, pow_mul]; ring
  have h := norm_inv_le_sqrt_mul_norm (sum_sq_haarIDWT2D k p)
  rw [hcard, Real.sqrt_sq (by positivity)] at h; exact h

end HaarDWT2D

section HaarIdxEquiv2DTo1D

private lemma sigma_fin_eq {L : ℕ} {a b : Fin L} {x : Fin (2 ^ a.val)} {y : Fin (2 ^ b.val)}
    (hab : a.val = b.val) (hxy : x.val = y.val) : (⟨a, x⟩ : HaarDetailIdx L) = ⟨b, y⟩ := by
  obtain rfl : a = b := Fin.ext hab; exact congrArg (Sigma.mk a) (Fin.ext hxy)
private lemma sigma_2d_eq {k : ℕ} {l₁ l₂ : Fin k} {b₁ b₂ : Fin 3}
    {i₁ j₁ : Fin (2 ^ l₁.val)} {i₂ j₂ : Fin (2 ^ l₂.val)}
    (hl : l₁.val = l₂.val) (hb : b₁ = b₂) (hi : i₁.val = i₂.val) (hj : j₁.val = j₂.val) :
    (⟨l₁, b₁, i₁, j₁⟩ : HaarDetailIdx2D k) = ⟨l₂, b₂, i₂, j₂⟩ := by
  obtain rfl : l₁ = l₂ := Fin.ext hl; subst hb
  obtain rfl : i₁ = i₂ := Fin.ext hi; obtain rfl : j₁ = j₂ := Fin.ext hj; rfl

/-- Explicit canonical bijection between `HaarDetailIdx2D k` and `HaarDetailIdx (2 * k)`. -/
def haarDetailIdx2DEquiv1D (k : ℕ) : HaarDetailIdx2D k ≃ HaarDetailIdx (2 * k) where
  toFun p :=
    let l := p.1; let b := p.2.1; let i := p.2.2.1; let j := p.2.2.2
    if b = 0 then ⟨⟨2 * l.val, by omega⟩, ⟨i.val * 2 ^ l.val + j.val, by
      dsimp only; rw [two_mul, pow_add]; nlinarith [i.isLt, j.isLt]⟩⟩
    else if b = 1 then ⟨⟨2 * l.val + 1, by omega⟩, ⟨i.val * 2 ^ l.val + j.val, by
      dsimp only; have hlt : i.val * 2 ^ l.val + j.val < 2 ^ (2 * l.val) := by
        rw [two_mul, pow_add]; nlinarith [i.isLt, j.isLt]
      rw [pow_succ']; omega⟩⟩
    else ⟨⟨2 * l.val + 1, by omega⟩, ⟨2 ^ (2 * l.val) + i.val * 2 ^ l.val + j.val, by
      dsimp only; have hlt : i.val * 2 ^ l.val + j.val < 2 ^ (2 * l.val) := by
        rw [two_mul, pow_add]; nlinarith [i.isLt, j.isLt]
      rw [pow_succ']; omega⟩⟩
  invFun q :=
    let m := q.1; let idx := q.2; let l : Fin k := ⟨m.val / 2, by omega⟩
    if hm : m.val % 2 = 0 then ⟨l, 0,
      ⟨idx.val / 2 ^ l.val, Nat.div_lt_of_lt_mul (by
        rw [← pow_add, ← two_mul, show 2 * l.val = m.val by dsimp [l]; omega]; exact idx.isLt)⟩,
      ⟨idx.val % 2 ^ l.val, Nat.mod_lt _ (Nat.two_pow_pos _)⟩⟩
    else if hhalf : idx.val < 2 ^ (2 * l.val) then ⟨l, 1,
      ⟨idx.val / 2 ^ l.val, Nat.div_lt_of_lt_mul (by rw [← pow_add, ← two_mul]; exact hhalf)⟩,
      ⟨idx.val % 2 ^ l.val, Nat.mod_lt _ (Nat.two_pow_pos _)⟩⟩
    else ⟨l, 2,
      ⟨(idx.val - 2 ^ (2 * l.val)) / 2 ^ l.val, Nat.div_lt_of_lt_mul (by
        have hm1 : m.val = 2 * (m.val / 2) + 1 := by omega
        have h2 : idx.val < 2 ^ (2 * (m.val / 2) + 1) := by rw [← hm1]; exact idx.isLt
        change idx.val - 2 ^ (2 * (m.val / 2)) < 2 ^ (m.val / 2) * 2 ^ (m.val / 2)
        rw [pow_succ'] at h2; rw [← pow_add, ← two_mul]; omega)⟩,
      ⟨(idx.val - 2 ^ (2 * l.val)) % 2 ^ l.val, Nat.mod_lt _ (Nat.two_pow_pos _)⟩⟩
  left_inv := by
    rintro ⟨l, b, i, j⟩
    have hpos : 0 < 2 ^ l.val := Nat.two_pow_pos l.val
    have hlt : i.val * 2 ^ l.val + j.val < 2 ^ (2 * l.val) := by
        rw [two_mul, pow_add]; nlinarith [i.isLt, j.isLt]
    fin_cases b
    · dsimp only; rw [ite_eq_left (by decide)]; dsimp only; rw [dite_eq_left (by omega)]
      refine sigma_2d_eq (by dsimp; omega) rfl ?_ ?_ <;> dsimp only
      · rw [show (2 * l.val) / 2 = l.val by omega, mul_comm i.val, Nat.mul_add_div hpos,
          Nat.div_eq_of_lt j.isLt, add_zero]
      · rw [show (2 * l.val) / 2 =
          l.val by omega, mul_comm i.val, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    · dsimp only; rw [ite_eq_right (by decide), ite_eq_left (by decide)]; dsimp only
      have hl : (2 * l.val + 1) / 2 = l.val := by omega
      rw [dite_eq_right (by omega), dite_eq_left (by rw [hl]; exact hlt)]
      refine sigma_2d_eq (by dsimp; omega) rfl ?_ ?_ <;> dsimp only
      · rw [hl, mul_comm i.val, Nat.mul_add_div hpos, Nat.div_eq_of_lt j.isLt, add_zero]
      · rw [hl, mul_comm i.val, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    · dsimp only; rw [ite_eq_right (by decide), ite_eq_right (by decide)]; dsimp only
      have hl : (2 * l.val + 1) / 2 = l.val := by omega
      have hsub : 2 ^ (2 * l.val) + i.val * 2 ^ l.val + j.val - 2 ^ (2 * ((2 * l.val + 1) / 2)) =
          i.val * 2 ^ l.val + j.val := by rw [hl]; omega
      rw [dite_eq_right (by omega), dite_eq_right (by rw [hl]; omega)]
      refine sigma_2d_eq (by dsimp; omega) rfl ?_ ?_ <;> dsimp only
      · rw [hsub, hl, mul_comm i.val, Nat.mul_add_div hpos, Nat.div_eq_of_lt j.isLt, add_zero]
      · rw [hsub, hl, mul_comm i.val, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  right_inv := by
    rintro ⟨m, idx⟩; dsimp only
    by_cases hm : m.val % 2 = 0
    · rw [dite_eq_left hm]; dsimp only; rw [ite_eq_left rfl]
      refine sigma_fin_eq (by dsimp; omega) ?_; dsimp only
      rw [mul_comm (idx.val / _), Nat.div_add_mod]
    · rw [dite_eq_right hm]
      by_cases hhalf : idx.val < 2 ^ (2 * (m.val / 2))
      · rw [dite_eq_left hhalf]; dsimp only; rw [ite_eq_right (by decide), ite_eq_left (by decide)]
        refine sigma_fin_eq (by dsimp; omega) ?_; dsimp only
        rw [mul_comm (idx.val / _), Nat.div_add_mod]
      · rw [dite_eq_right hhalf]; dsimp only
        rw [ite_eq_right (by decide), ite_eq_right (by decide)]
        refine sigma_fin_eq (by dsimp; omega) ?_; dsimp only
        rw [add_assoc, mul_comm ((idx.val - _) / _), Nat.div_add_mod]; omega

@[simp, grind =] lemma haarDetailIdx2DEquiv1D_zero_fst {k : ℕ} (l : Fin k) (i j : Fin (2 ^ l.val)) :
    (haarDetailIdx2DEquiv1D k ⟨l, 0, i, j⟩).1.val = 2 * l.val := by dsimp [haarDetailIdx2DEquiv1D]
@[simp, grind =] lemma haarDetailIdx2DEquiv1D_zero_snd {k : ℕ} (l : Fin k) (i j : Fin (2 ^ l.val)) :
    (haarDetailIdx2DEquiv1D k ⟨l, 0, i, j⟩).2.val = i.val * 2 ^ l.val + j.val := by
  dsimp [haarDetailIdx2DEquiv1D]
@[simp, grind =] lemma haarDetailIdx2DEquiv1D_one_fst {k : ℕ} (l : Fin k) (i j : Fin (2 ^ l.val)) :
    (haarDetailIdx2DEquiv1D k ⟨l, 1, i, j⟩).1.val = 2 * l.val + 1 := by
        dsimp [haarDetailIdx2DEquiv1D]
@[simp, grind =] lemma haarDetailIdx2DEquiv1D_one_snd {k : ℕ} (l : Fin k) (i j : Fin (2 ^ l.val)) :
    (haarDetailIdx2DEquiv1D k ⟨l, 1, i, j⟩).2.val = i.val * 2 ^ l.val + j.val := by
  dsimp [haarDetailIdx2DEquiv1D]
@[simp, grind =] lemma haarDetailIdx2DEquiv1D_two_fst {k : ℕ} (l : Fin k) (i j : Fin (2 ^ l.val)) :
    (haarDetailIdx2DEquiv1D k ⟨l, 2, i, j⟩).1.val = 2 * l.val + 1 := by
        dsimp [haarDetailIdx2DEquiv1D]
@[simp, grind =] lemma haarDetailIdx2DEquiv1D_two_snd {k : ℕ} (l : Fin k) (i j : Fin (2 ^ l.val)) :
    (haarDetailIdx2DEquiv1D k ⟨l, 2, i, j⟩).2.val =
        2 ^ (2 * l.val) + i.val * 2 ^ l.val + j.val := by
  dsimp [haarDetailIdx2DEquiv1D]
@[simp, grind =] lemma haarDetailIdx2DEquiv1D_symm_even_fst {k : ℕ} (m : Fin (2 * k))
    (idx : Fin (2 ^ m.val)) (hm : m.val % 2 = 0) :
    ((haarDetailIdx2DEquiv1D k).symm ⟨m, idx⟩).1.val = m.val / 2 := by
  dsimp [haarDetailIdx2DEquiv1D]; rw [dite_eq_left hm]
@[simp, grind =] lemma haarDetailIdx2DEquiv1D_symm_even_band {k : ℕ} (m : Fin (2 * k))
    (idx : Fin (2 ^ m.val)) (hm : m.val % 2 = 0) :
    ((haarDetailIdx2DEquiv1D k).symm ⟨m, idx⟩).2.1 = 0 := by
  dsimp [haarDetailIdx2DEquiv1D]; rw [dite_eq_left hm]
/-- Reindexing a finite sum over `HaarDetailIdx (2 * k)` along `Fourier.haarDetailIdx2DEquiv1D`. -/
theorem sum_comp_haarDetailIdx2DEquiv1D {M : Type*} [AddCommMonoid M] (k : ℕ)
    (f : HaarDetailIdx (2 * k) → M) :
    ∑ p : HaarDetailIdx2D k, f (haarDetailIdx2DEquiv1D k p) = ∑ q : HaarDetailIdx (2 * k), f q :=
  (haarDetailIdx2DEquiv1D k).sum_comp f

end HaarIdxEquiv2DTo1D

/-! ### 4. Nontrivial Concrete Witnesses (`L = 1`, `L = 2`, and 2D `k = 1`) -/

section Witnesses

/-- Positive zero-sum witness at `L = 1` (`Fin 2`). -/
theorem witness_haarDWT1D_fin2_zeroSum :
    let s : Fin 2 → ℝ := ![1, -1]
    s ∈ Convexity.zeroSumHyperplane (Fin 2) ∧ haarDWT1DCoarse 1 s = 0 ∧
      haarDWT1DDetail 1 s ⟨0, ⟨0, by norm_num⟩⟩ = Real.sqrt 2 ∧
      (haarDWT1DCoarse 1 s) ^ 2 + ∑ idx : HaarDetailIdx 1, (haarDWT1DDetail 1 s idx) ^ 2 = 2 ∧
      haarIDWT1D 1 (0, fun _ ↦ Real.sqrt 2) = s := by
  intro s
  have hmem : s ∈ Convexity.zeroSumHyperplane (Fin 2) := by
    rw [Convexity.mem_zeroSumHyperplane, Fin.sum_univ_two]; norm_num [s]
  have hcoarse : haarDWT1DCoarse 1 s = 0 :=
    (haarDWT1DCoarse_eq_zero_iff_mem_zeroSumHyperplane 1 s).mpr hmem
  have hdet : haarDWT1DDetail 1 s ⟨0, ⟨0, by norm_num⟩⟩ = Real.sqrt 2 := by
    change haarDWT1DDetail 1 s ⟨Fin.last 0, ⟨0, by norm_num⟩⟩ = Real.sqrt 2
    rw [haarDWT1DDetail_last, haarStepDetail_apply]; change (s 0 - s 1) / Real.sqrt 2 = Real.sqrt 2
    norm_num [s]
  refine ⟨hmem, hcoarse, hdet, ?_, ?_⟩
  · rw [parseval_haarDWT1D]; change ∑ i : Fin 2, s i ^ 2 = 2; rw [Fin.sum_univ_two]; norm_num [s]
  · have hdet_eq : haarDWT1DDetail 1 s = fun _ ↦ Real.sqrt 2 := by
      ext ⟨l, k⟩; obtain rfl : l = 0 := Subsingleton.elim l 0
      have hk : k = ⟨0, by norm_num⟩ :=
        Fin.ext (Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq k.isLt (by simp)))
      subst hk; exact hdet
    rw [← hdet_eq, ← hcoarse, ← haarDWT1D_def, haarIDWT1D_haarDWT1D]

/-- Negative non-zero-sum witness at `L = 1` (`Fin 2`). -/
theorem witness_haarDWT1D_fin2_nonZeroSum :
    let s : Fin 2 → ℝ := ![1, 3]
    s ∉ Convexity.zeroSumHyperplane (Fin 2) ∧ haarDWT1DCoarse 1 s = 2 * Real.sqrt 2 ∧
      haarDWT1DCoarse 1 s ≠ 0 ∧ haarDWT1DDetail 1 s ⟨0, ⟨0, by norm_num⟩⟩ = -Real.sqrt 2 ∧
      (haarDWT1DCoarse 1 s) ^ 2 + ∑ idx : HaarDetailIdx 1, (haarDWT1DDetail 1 s idx) ^ 2 = 10 := by
  intro s
  have hcoarse : haarDWT1DCoarse 1 s = 2 * Real.sqrt 2 := by
    rw [haarDWT1DCoarse_eq_sum_div_sqrt]; change (∑ i : Fin 2, s i) / Real.sqrt (2 ^ 1) = _
    rw [Fin.sum_univ_two]; norm_num [s]
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_div_assoc, two_div_sqrt_two]
  refine ⟨?_, hcoarse, by rw [hcoarse]; positivity, ?_, ?_⟩
  · rw [Convexity.mem_zeroSumHyperplane, Fin.sum_univ_two]; norm_num [s]
  · change haarDWT1DDetail 1 s ⟨Fin.last 0, ⟨0, by norm_num⟩⟩ = -Real.sqrt 2
    rw [haarDWT1DDetail_last, haarStepDetail_apply]; change (s 0 - s 1) / Real.sqrt 2 = -Real.sqrt 2
    norm_num [s]; rw [neg_div, two_div_sqrt_two]
  · rw [parseval_haarDWT1D]; change ∑ i : Fin 2, s i ^ 2 = 10; rw [Fin.sum_univ_two]; norm_num [s]

/-- Positive zero-sum witness at `L = 2` (`Fin 4`). -/
theorem witness_haarDWT1D_fin4_zeroSum :
    let s : Fin 4 → ℝ := ![3, 1, -1, -3]
    s ∈ Convexity.zeroSumHyperplane (Fin 4) ∧ haarDWT1DCoarse 2 s = 0 ∧
      haarDWT1DDetail 2 s ⟨0, ⟨0, by norm_num⟩⟩ = 4 ∧
      haarDWT1DDetail 2 s ⟨1, ⟨0, by norm_num⟩⟩ = Real.sqrt 2 ∧
      haarDWT1DDetail 2 s ⟨1, ⟨1, by norm_num⟩⟩ = Real.sqrt 2 ∧
      (haarDWT1DCoarse 2 s) ^ 2 + ∑ idx : HaarDetailIdx 2, (haarDWT1DDetail 2 s idx) ^ 2 = 20 := by
  intro s
  have hmem : s ∈ Convexity.zeroSumHyperplane (Fin 4) := by
    rw [Convexity.mem_zeroSumHyperplane, Fin.sum_univ_four]; norm_num [s]
  refine ⟨hmem, (haarDWT1DCoarse_eq_zero_iff_mem_zeroSumHyperplane 2 s).mpr hmem, ?_, ?_, ?_, ?_⟩
  · change haarDWT1DDetail 2 s ⟨(0 : Fin 1).castSucc, ⟨0, by norm_num⟩⟩ = 4
    rw [haarDWT1DDetail_castSucc]; change haarDWT1DDetail 1 _ ⟨Fin.last 0, ⟨0, by norm_num⟩⟩ = 4
    rw [haarDWT1DDetail_last, haarStepDetail_apply]
    change ((s 0 + s 1) / Real.sqrt 2 - (s 2 + s 3) / Real.sqrt 2) / Real.sqrt 2 = 4
    norm_num [s]; rw [← sub_div, div_div, sqrt_two_mul_self]; norm_num
  · change haarDWT1DDetail 2 s ⟨Fin.last 1, ⟨0, by norm_num⟩⟩ = Real.sqrt 2
    rw [haarDWT1DDetail_last, haarStepDetail_apply]; change (s 0 - s 1) / Real.sqrt 2 = Real.sqrt 2
    norm_num [s]
  · change haarDWT1DDetail 2 s ⟨Fin.last 1, ⟨1, by norm_num⟩⟩ = Real.sqrt 2
    rw [haarDWT1DDetail_last, haarStepDetail_apply]; change (s 2 - s 3) / Real.sqrt 2 = Real.sqrt 2
    norm_num [s]
  · rw [parseval_haarDWT1D]; change ∑ i : Fin 4, s i ^ 2 = 20; rw [Fin.sum_univ_four]; norm_num [s]

/-- Negative constant witness at `L = 2` (`Fin 4`). -/
theorem witness_haarDWT1D_fin4_const :
    let s : Fin 4 → ℝ := fun _ ↦ 1
    s ∉ Convexity.zeroSumHyperplane (Fin 4) ∧ haarDWT1DCoarse 2 s = 2 ∧
      haarDWT1DCoarse 2 s ≠ 0 ∧ haarDWT1DDetail 2 s = 0 := by
  intro s; refine ⟨?_, ?_, ?_, haarDWT1DDetail_const 2 1⟩
  · rw [Convexity.mem_zeroSumHyperplane, Fin.sum_univ_four]; norm_num [s]
  · change haarDWT1DCoarse 2 (fun _ : Fin (2 ^ 2) ↦ 1) = 2
    rw [haarDWT1DCoarse_const, Real.sqrt_sq zero_le_two]; ring
  · change haarDWT1DCoarse 2 (fun _ : Fin (2 ^ 2) ↦ 1) ≠ 0; rw [haarDWT1DCoarse_const]; positivity

/-- Positive zero-sum witness in 2D at `k = 1` (`Fin 2 × Fin 2`). -/
theorem witness_haarDWT2D_fin2_zeroSum :
    let s : Fin 2 × Fin 2 → ℝ := fun p ↦
      match p with | (0, 0) => 4 | (0, 1) => -2 | (1, 0) => 0 | (1, 1) => -2
    s ∈ Convexity.zeroSumHyperplane (Fin 2 × Fin 2) ∧ haarDWT2DCoarse 1 s = 0 ∧
      haarDWT2DDetail 1 s ⟨0, 0, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩ = 4 ∧
      haarDWT2DDetail 1 s ⟨0, 1, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩ = 2 ∧
      haarDWT2DDetail 1 s ⟨0, 2, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩ = 2 ∧
      (haarDWT2DCoarse 1 s) ^ 2 +
        ∑ idx : HaarDetailIdx2D 1, (haarDWT2DDetail 1 s idx) ^ 2 = 24 := by
  intro s
  have hmem : s ∈ Convexity.zeroSumHyperplane (Fin 2 × Fin 2) := by
    rw [Convexity.mem_zeroSumHyperplane]; simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num [s]
  refine ⟨hmem, (haarDWT2DCoarse_eq_zero_iff_mem_zeroSumHyperplane 1 s).mpr hmem, ?_, ?_, ?_, ?_⟩
  · change haarDWT2DDetail 1 s ⟨Fin.last 0, 0, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩ = 4
    rw [haarDWT2DDetail_last, haarStep2DDetail_apply_zero]; norm_num [s]
  · change haarDWT2DDetail 1 s ⟨Fin.last 0, 1, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩ = 2
    rw [haarDWT2DDetail_last, haarStep2DDetail_apply_one]; norm_num [s]
  · change haarDWT2DDetail 1 s ⟨Fin.last 0, 2, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩ = 2
    rw [haarDWT2DDetail_last, haarStep2DDetail_apply_two]; norm_num [s]
  · rw [parseval_haarDWT2D]; change ∑ p : Fin 2 × Fin 2, s p ^ 2 = 24
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two]; norm_num [s]

/-- Negative constant witness in 2D at `k = 1` (`Fin 2 × Fin 2`) and explicit
`haarDetailIdx2DEquiv1D 1` verification. -/
theorem witness_haarDWT2D_fin2_const :
    let s : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1
    s ∉ Convexity.zeroSumHyperplane (Fin 2 × Fin 2) ∧ haarDWT2DCoarse 1 s = 2 ∧
      haarDWT2DCoarse 1 s ≠ 0 ∧ haarDWT2DDetail 1 s = 0 ∧
      (haarDetailIdx2DEquiv1D 1 ⟨0, 0, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩).1.val = 0 ∧
      (haarDetailIdx2DEquiv1D 1 ⟨0, 1, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩).1.val = 1 ∧
      (haarDetailIdx2DEquiv1D 1 ⟨0, 2, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩).1.val = 1 := by
  refine ⟨?_, ?_, ?_, haarDWT2DDetail_const 1 1, ?_, ?_, ?_⟩
  · rw [Convexity.mem_zeroSumHyperplane]; simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  · rw [haarDWT2DCoarse_eq_sum_div]; change (∑ p : Fin 2 × Fin 2, (1 : ℝ)) / (2 : ℝ) ^ 1 = 2
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two]; norm_num
  · rw [haarDWT2DCoarse_eq_sum_div]; change (∑ p : Fin 2 × Fin 2, (1 : ℝ)) / (2 : ℝ) ^ 1 ≠ 0
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two]; norm_num
  · rw [haarDetailIdx2DEquiv1D_zero_fst (l := (0 : Fin 1))]; simp
  · rw [haarDetailIdx2DEquiv1D_one_fst (l := (0 : Fin 1))]; simp
  · rw [haarDetailIdx2DEquiv1D_two_fst (l := (0 : Fin 1))]; simp

end Witnesses

end Fourier

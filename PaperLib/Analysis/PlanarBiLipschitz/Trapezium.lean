module

public import PaperLib.Analysis.PlanarBiLipschitz.DiskToSquare
public import Mathlib.Analysis.Convex.Hull

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology

/-!
# Piecewise-Affine Bi-Lipschitz Parameterization of Planar Trapezia

This module develops explicit piecewise-affine bi-Lipschitz parameterizations of planar trapezia
in `EuclideanSpace ℝ (Fin 2)` from the closed unit square `[0, 1]²`:
1. The canonical standardized trapezium `EuclideanSpace.stdTrapezium b₁ b₂ x₀ h`.
2. The explicit two-triangle piecewise-affine map `EuclideanSpace.stdTrapeziumMap` and its inverse
   `EuclideanSpace.stdTrapeziumMapInv`.
3. Quantitative forward (`b₂ + l₂`) and backward (`√(b₂² + (3 / 2) l₂²) / (b₁ h)`) Lipschitz
   bounds, boundary preservation, and isometric transport to arbitrary planar trapezia.

## Main declarations

- `EuclideanSpace.stdTrapezium`: convex hull of `{!₂[0, 0], !₂[b₂, 0], !₂[x₀, h], !₂[x₀ + b₁, h]}`.
- `EuclideanSpace.stdTrapeziumMap`, `EuclideanSpace.stdTrapeziumMapInv`: explicit diagonal-split
  piecewise-affine bijection between `[0, 1]²` and `stdTrapezium b₁ b₂ x₀ h` and its inverse.
- `EuclideanSpace.exists_symmBiLipschitzOnWith_unitSquare_stdTrapezium`,
  `EuclideanSpace.exists_symmBiLipschitzOnWith_unitSquare_trapezium`: quantitative piecewise-affine
  bi-Lipschitz parameterizations of standardized and isometrically placed planar trapezia.

## References

* Michael Dymond, Vojtěch Kaluža, *Planar bilipschitz extension from separated nets*,
  arXiv:2410.22294 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Filter Function Metric Set Topology

namespace EuclideanSpace

section Trapezium

/-- The canonical standardized planar trapezium in `EuclideanSpace ℝ (Fin 2)` with bottom edge
`[0, b₂] × {0}` and top edge `[x₀, x₀ + b₁] × {h}`. -/
def stdTrapezium (b₁ b₂ x₀ h : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ { !₂[(0 : ℝ), 0], !₂[b₂, 0], !₂[x₀, h], !₂[x₀ + b₁, h] }

theorem stdTrapezium_def (b₁ b₂ x₀ h : ℝ) :
    stdTrapezium b₁ b₂ x₀ h =
      convexHull ℝ { !₂[(0 : ℝ), 0], !₂[b₂, 0], !₂[x₀, h], !₂[x₀ + b₁, h] } :=
  rfl

/-- Positive witness: `0 ∈ stdTrapezium b₁ b₂ x₀ h`. -/
theorem zero_mem_stdTrapezium (b₁ b₂ x₀ h : ℝ) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ stdTrapezium b₁ b₂ x₀ h := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) = !₂[(0 : ℝ), 0] := by
    ext i; fin_cases i <;> simp
  rw [stdTrapezium_def, h0]
  exact subset_convexHull ℝ _ (by simp)

/-- Negative witness: for `0 < h`, `!₂[0, -1] ∉ stdTrapezium b₁ b₂ x₀ h`. -/
theorem not_mem_stdTrapezium_zero_neg_one {b₁ b₂ x₀ h : ℝ} (hh : 0 < h) :
    (!₂[(0 : ℝ), -1] : EuclideanSpace ℝ (Fin 2)) ∉ stdTrapezium b₁ b₂ x₀ h := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {q | 0 ≤ q 1}
  have hS : Convex ℝ S := fun u hu v hv a b ha hb _ ↦ by
    simp only [S, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hu hv ⊢
    nlinarith
  have hV : { !₂[(0 : ℝ), 0], !₂[b₂, 0], !₂[x₀, h], !₂[x₀ + b₁, h] } ⊆ S := fun v hv ↦ by
    rcases hv with rfl | rfl | rfl | rfl <;> simp [S, hh.le]
  intro hmem
  have h0 : (0 : ℝ) ≤ (!₂[(0 : ℝ), -1] : EuclideanSpace ℝ (Fin 2)) 1 := (convexHull_min hV hS) hmem
  change (0 : ℝ) ≤ -1 at h0
  linarith

/-- Explicit piecewise-affine map `[0, 1]² → stdTrapezium b₁ b₂ x₀ h` split along the diagonal
`s + t = 1` (`def:pbl-trap-std`). -/
noncomputable def stdTrapeziumMap (b₁ b₂ x₀ h : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if p 0 + p 1 ≤ 1 then
    !₂[b₂ * p 0 + x₀ * p 1, h * p 1]
  else
    !₂[b₂ - b₁ + b₁ * p 0 + (x₀ + b₁ - b₂) * p 1, h * p 1]

/-- Explicit inverse of `stdTrapeziumMap b₁ b₂ x₀ h` split along the image diagonal
`h * u + (b₂ - x₀) * v = b₂ * h`. -/
noncomputable def stdTrapeziumMapInv (b₁ b₂ x₀ h : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if h * q 0 + (b₂ - x₀) * q 1 ≤ b₂ * h then
    !₂[(h * q 0 - x₀ * q 1) / (b₂ * h), q 1 / h]
  else
    !₂[(h * (q 0 - b₂ + b₁) - (x₀ + b₁ - b₂) * q 1) / (b₁ * h), q 1 / h]

theorem stdTrapeziumMap_def (b₁ b₂ x₀ h : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    stdTrapeziumMap b₁ b₂ x₀ h p =
      if p 0 + p 1 ≤ 1 then
        !₂[b₂ * p 0 + x₀ * p 1, h * p 1]
      else
        !₂[b₂ - b₁ + b₁ * p 0 + (x₀ + b₁ - b₂) * p 1, h * p 1] :=
  rfl

theorem stdTrapeziumMapInv_def (b₁ b₂ x₀ h : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    stdTrapeziumMapInv b₁ b₂ x₀ h q =
      if h * q 0 + (b₂ - x₀) * q 1 ≤ b₂ * h then
        !₂[(h * q 0 - x₀ * q 1) / (b₂ * h), q 1 / h]
      else
        !₂[(h * (q 0 - b₂ + b₁) - (x₀ + b₁ - b₂) * q 1) / (b₁ * h), q 1 / h] :=
  rfl

@[simp, grind =]
theorem stdTrapeziumMap_apply_one (b₁ b₂ x₀ h : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    stdTrapeziumMap b₁ b₂ x₀ h p 1 = h * p 1 := by
  by_cases hp : p 0 + p 1 ≤ 1 <;> simp [stdTrapeziumMap, hp]

@[simp, grind =]
theorem stdTrapeziumMapInv_apply_one (b₁ b₂ x₀ h : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    stdTrapeziumMapInv b₁ b₂ x₀ h q 1 = q 1 / h := by
  by_cases hq : h * q 0 + (b₂ - x₀) * q 1 ≤ b₂ * h <;> simp [stdTrapeziumMapInv, hq]

private lemma stdTrapeziumMap_eq_piece2 {b₁ b₂ x₀ h : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p 0 + p 1 ≤ 1) :
    stdTrapeziumMap b₁ b₂ x₀ h p = !₂[b₂ * p 0 + x₀ * p 1, h * p 1] := by
  simp [stdTrapeziumMap, hp]

private lemma stdTrapeziumMap_eq_piece1 {b₁ b₂ x₀ h : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : 1 ≤ p 0 + p 1) :
    stdTrapeziumMap b₁ b₂ x₀ h p = !₂[b₂ - b₁ + b₁ * p 0 + (x₀ + b₁ - b₂) * p 1, h * p 1] := by
  by_cases hle : p 0 + p 1 ≤ 1
  · have heq : p 0 + p 1 = 1 := le_antisymm hle hp
    rw [stdTrapeziumMap_eq_piece2 hle]
    ext i
    fin_cases i
    · change b₂ * p 0 + x₀ * p 1 = b₂ - b₁ + b₁ * p 0 + (x₀ + b₁ - b₂) * p 1
      linear_combination (b₂ - b₁) * heq
    · simp
  · simp [stdTrapeziumMap, hle]

private lemma stdTrapeziumMapInv_eq_piece2 {b₁ b₂ x₀ h : ℝ} {q : EuclideanSpace ℝ (Fin 2)}
    (hq : h * q 0 + (b₂ - x₀) * q 1 ≤ b₂ * h) :
    stdTrapeziumMapInv b₁ b₂ x₀ h q = !₂[(h * q 0 - x₀ * q 1) / (b₂ * h), q 1 / h] := by
  simp [stdTrapeziumMapInv, hq]

private lemma stdTrapeziumMapInv_eq_piece1 {b₁ b₂ x₀ h : ℝ} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hh : h ≠ 0) {q : EuclideanSpace ℝ (Fin 2)} (hq : b₂ * h ≤ h * q 0 + (b₂ - x₀) * q 1) :
    stdTrapeziumMapInv b₁ b₂ x₀ h q =
      !₂[(h * (q 0 - b₂ + b₁) - (x₀ + b₁ - b₂) * q 1) / (b₁ * h), q 1 / h] := by
  by_cases hle : h * q 0 + (b₂ - x₀) * q 1 ≤ b₂ * h
  · have heq : h * q 0 + (b₂ - x₀) * q 1 = b₂ * h := le_antisymm hle hq
    rw [stdTrapeziumMapInv_eq_piece2 hle]
    ext i
    fin_cases i
    · change (h * q 0 - x₀ * q 1) / (b₂ * h) =
        (h * (q 0 - b₂ + b₁) - (x₀ + b₁ - b₂) * q 1) / (b₁ * h)
      field_simp [hb₁, hb₂, hh]
      linear_combination (b₁ - b₂) * heq
    · simp
  · simp [stdTrapeziumMapInv, hle]

private lemma stdTrapezium_mem_iff_ineq {b₁ b₂ x₀ h : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hh : 0 < h) (q : EuclideanSpace ℝ (Fin 2)) :
    q ∈ stdTrapezium b₁ b₂ x₀ h ↔
      q 1 ∈ Icc 0 h ∧ (x₀ / h) * q 1 ≤ q 0 ∧ q 0 ≤ b₂ + ((x₀ + b₁ - b₂) / h) * q 1 := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {q | q 1 ∈ Icc 0 h ∧ (x₀ / h) * q 1 ≤ q 0 ∧ q 0 ≤ b₂ + ((x₀ + b₁ - b₂) / h) * q 1}
  have hS_conv : Convex ℝ S := by
    intro u hu v hv a b ha hb hab
    simp only [S, mem_ofPred_eq, mem_Icc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hu hv ⊢
    refine ⟨⟨by nlinarith [hu.1.1, hv.1.1], by nlinarith [hu.1.2, hv.1.2, hab]⟩,
      by nlinarith [hu.2.1, hv.2.1], by nlinarith [hu.2.2, hv.2.2, hab]⟩
  have hV_sub : { !₂[(0 : ℝ), 0], !₂[b₂, 0], !₂[x₀, h], !₂[x₀ + b₁, h] } ⊆ S := by
    intro v hv
    rcases hv with rfl | rfl | rfl | rfl
    · simp [S, hh.le, hb₂.le]
    · simp [S, hh.le, hb₂.le]
    · simp only [S, mem_ofPred_eq, mem_Icc, Matrix.cons_val_one, Matrix.cons_val_zero, hh.le,
        le_refl, and_true, true_and]
      have heq1 : x₀ / h * h = x₀ := div_mul_cancel₀ x₀ hh.ne'
      have heq2 : (x₀ + b₁ - b₂) / h * h = x₀ + b₁ - b₂ := div_mul_cancel₀ _ hh.ne'
      rw [heq1, heq2]
      exact ⟨le_rfl, by linarith [hb₁.le]⟩
    · simp only [S, mem_ofPred_eq, mem_Icc, Matrix.cons_val_one, Matrix.cons_val_zero, hh.le,
        le_refl, and_true, true_and]
      have heq1 : x₀ / h * h = x₀ := div_mul_cancel₀ x₀ hh.ne'
      have heq2 : (x₀ + b₁ - b₂) / h * h = x₀ + b₁ - b₂ := div_mul_cancel₀ _ hh.ne'
      rw [heq1, heq2]
      exact ⟨by linarith [hb₁.le], by linarith⟩
  refine ⟨fun hq ↦ (convexHull_min hV_sub hS_conv) hq, fun hq ↦ ?_⟩
  rcases hq with ⟨⟨hq1_0, hq1_h⟩, hleft, hright⟩
  by_cases hdiag : h * q 0 + (b₂ - x₀) * q 1 ≤ b₂ * h
  · let c₂ := q 1 / h
    let c₁ := (h * q 0 - x₀ * q 1) / (b₂ * h)
    let c₀ := 1 - c₁ - c₂
    have hc₂ : 0 ≤ c₂ := div_nonneg hq1_0 hh.le
    have hc₁ : 0 ≤ c₁ := by
      refine div_nonneg ?_ (mul_pos hb₂ hh).le
      have : x₀ * q 1 ≤ h * q 0 := by
        calc x₀ * q 1 = h * ((x₀ / h) * q 1) := by field_simp [hh.ne']
          _ ≤ h * q 0 := mul_le_mul_of_nonneg_left hleft hh.le
      linarith
    have hc₀ : 0 ≤ c₀ := by
      have hsum : c₁ + c₂ ≤ 1 := by
        rw [show c₁ + c₂ = (h * q 0 + (b₂ - x₀) * q 1) / (b₂ * h) by
          simp only [c₁, c₂]; field_simp [hb₂.ne', hh.ne']; ring]
        exact (div_le_one (mul_pos hb₂ hh)).mpr hdiag
      linarith
    have hcomb : c₀ • !₂[(0 : ℝ), 0] + c₁ • !₂[b₂, 0] + c₂ • !₂[x₀, h] = q := by
      ext i
      fin_cases i
      · change c₀ * 0 + c₁ * b₂ + c₂ * x₀ = q 0
        simp only [c₀, c₁, c₂]
        field_simp [hb₂.ne', hh.ne']
        ring
      · change c₀ * 0 + c₁ * 0 + c₂ * h = q 1
        simp only [c₀, c₁, c₂]
        field_simp [hh.ne']
        ring
    rw [← hcomb, stdTrapezium_def]
    let w : Fin 4 → ℝ := ![c₀, c₁, c₂, 0]
    let z : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[b₂, 0], !₂[x₀, h], !₂[x₀ + b₁, h]]
    have hw₀ : ∀ i : Fin 4, 0 ≤ w i := fun i ↦ by fin_cases i <;> simp [w, hc₀, hc₁, hc₂]
    have hw₁ : ∑ i : Fin 4, w i = 1 := by
      rw [Fin.sum_univ_four]
      change c₀ + c₁ + c₂ + 0 = 1
      simp only [c₀]
      ring
    have hz : ∀ i : Fin 4, z i ∈ ({ !₂[(0 : ℝ), 0], !₂[b₂, 0], !₂[x₀, h], !₂[x₀ + b₁, h] } :
        Set (EuclideanSpace ℝ (Fin 2))) := fun i ↦ by
      fin_cases i <;> simp [z]
    have heq : ∑ i : Fin 4, w i • z i =
        c₀ • !₂[(0 : ℝ), 0] + c₁ • !₂[b₂, 0] + c₂ • !₂[x₀, h] := by
      rw [Fin.sum_univ_four]
      simp [w, z, add_assoc]
    rw [← heq]
    exact mem_convexHull_of_exists_fintype w z hw₀ hw₁ hz rfl
  · push Not at hdiag
    let t := q 1 / h
    let s := (h * (q 0 - b₂ + b₁) - (x₀ + b₁ - b₂) * q 1) / (b₁ * h)
    let c₀₁ := 1 - s
    let c₁₀ := 1 - t
    let c₁₁ := s + t - 1
    have hs1 : s ≤ 1 := by
      rw [div_le_one (mul_pos hb₁ hh)]
      have hmul : h * q 0 ≤ h * (b₂ + ((x₀ + b₁ - b₂) / h) * q 1) :=
        mul_le_mul_of_nonneg_left hright hh.le
      have heq : h * (b₂ + ((x₀ + b₁ - b₂) / h) * q 1) =
          h * b₂ + (x₀ + b₁ - b₂) * q 1 := by
        field_simp [hh.ne']
      linarith
    have hc₀₁ : 0 ≤ c₀₁ := sub_nonneg.mpr hs1
    have hc₁₀ : 0 ≤ c₁₀ := sub_nonneg.mpr ((div_le_one hh).mpr hq1_h)
    have hc₁₁ : 0 ≤ c₁₁ := by
      have hst : 1 ≤ s + t := by
        rw [show s + t = (h * (q 0 - b₂ + b₁) - (x₀ - b₂) * q 1) / (b₁ * h) by
          simp only [s, t]; field_simp [hb₁.ne', hh.ne']; ring]
        rw [le_div_iff₀ (mul_pos hb₁ hh)]
        linarith
      linarith
    have hcomb : c₁₀ • !₂[b₂, 0] + c₀₁ • !₂[x₀, h] + c₁₁ • !₂[x₀ + b₁, h] = q := by
      ext i
      fin_cases i
      · change c₁₀ * b₂ + c₀₁ * x₀ + c₁₁ * (x₀ + b₁) = q 0
        simp only [c₁₀, c₀₁, c₁₁, s, t]
        field_simp [hb₁.ne', hh.ne']
        ring
      · change c₁₀ * 0 + c₀₁ * h + c₁₁ * h = q 1
        simp only [c₁₀, c₀₁, c₁₁, s, t]
        field_simp [hb₁.ne', hh.ne']
        ring
    rw [← hcomb, stdTrapezium_def]
    let w : Fin 4 → ℝ := ![0, c₁₀, c₀₁, c₁₁]
    let z : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[b₂, 0], !₂[x₀, h], !₂[x₀ + b₁, h]]
    have hw₀ : ∀ i : Fin 4, 0 ≤ w i := fun i ↦ by fin_cases i <;> simp [w, hc₁₀, hc₀₁, hc₁₁]
    have hw₁ : ∑ i : Fin 4, w i = 1 := by
      rw [Fin.sum_univ_four]
      change 0 + c₁₀ + c₀₁ + c₁₁ = 1
      simp only [c₁₀, c₀₁, c₁₁]
      ring
    have hz : ∀ i : Fin 4, z i ∈ ({ !₂[(0 : ℝ), 0], !₂[b₂, 0], !₂[x₀, h], !₂[x₀ + b₁, h] } :
        Set (EuclideanSpace ℝ (Fin 2))) := fun i ↦ by
      fin_cases i <;> simp [z]
    have heq : ∑ i : Fin 4, w i • z i =
        c₁₀ • !₂[b₂, 0] + c₀₁ • !₂[x₀, h] + c₁₁ • !₂[x₀ + b₁, h] := by
      rw [Fin.sum_univ_four]
      simp [w, z, add_assoc]
    rw [← heq]
    exact mem_convexHull_of_exists_fintype w z hw₀ hw₁ hz rfl

private lemma stdTrapeziumMap_piece2_lip {b₂ x₀ h l₂ : ℝ} (hb₂ : 0 < b₂)
    (hl₂ : x₀ ^ 2 + h ^ 2 = l₂ ^ 2) (hl₂_pos : 0 ≤ l₂) (u v : EuclideanSpace ℝ (Fin 2)) :
    ‖(!₂[b₂ * u 0 + x₀ * u 1, h * u 1] : EuclideanSpace ℝ (Fin 2)) -
        !₂[b₂ * v 0 + x₀ * v 1, h * v 1]‖ ≤ (b₂ + l₂) * ‖u - v‖ := by
  let s := u 0 - v 0
  let t := u 1 - v 1
  have hnorm_uv : ‖u - v‖ ^ 2 = s ^ 2 + t ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two]
    simp [s, t, Real.norm_eq_abs, sq_abs]
  have hnorm_T : ‖(!₂[b₂ * u 0 + x₀ * u 1, h * u 1] : EuclideanSpace ℝ (Fin 2)) -
      !₂[b₂ * v 0 + x₀ * v 1, h * v 1]‖ ^ 2 =
      (b₂ * s + x₀ * t) ^ 2 + (h * t) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs,
      s, t]
    ring
  have hx₀_le : |x₀| ≤ l₂ := by
    refine le_of_sq_le_sq ?_ hl₂_pos
    rw [sq_abs, ← hl₂]
    linarith [sq_nonneg h]
  have h2st : 2 * x₀ * s * t ≤ l₂ * (s ^ 2 + t ^ 2) := by
    have h1 : 2 * x₀ * s * t ≤ 2 * |x₀| * |s| * |t| := by
      have : x₀ * s * t ≤ |x₀ * s * t| := le_abs_self _
      rw [abs_mul, abs_mul] at this
      linarith
    have h2 : 2 * |s| * |t| ≤ s ^ 2 + t ^ 2 := by
      nlinarith [sq_nonneg (|s| - |t|), sq_abs s, sq_abs t]
    calc 2 * x₀ * s * t ≤ |x₀| * (2 * |s| * |t|) := by linarith
      _ ≤ l₂ * (s ^ 2 + t ^ 2) :=
          mul_le_mul hx₀_le h2 (by positivity) hl₂_pos
  have hsq : ‖(!₂[b₂ * u 0 + x₀ * u 1, h * u 1] : EuclideanSpace ℝ (Fin 2)) -
      !₂[b₂ * v 0 + x₀ * v 1, h * v 1]‖ ^ 2 ≤ ((b₂ + l₂) * ‖u - v‖) ^ 2 := by
    rw [hnorm_T]
    rw [mul_pow (b₂ + l₂) ‖u - v‖ 2]
    rw [hnorm_uv]
    have h2 : 2 * b₂ * (x₀ * s * t) ≤ b₂ * l₂ * (s ^ 2 + t ^ 2) := by
      have := mul_le_mul_of_nonneg_left h2st hb₂.le
      linarith
    calc (b₂ * s + x₀ * t) ^ 2 + (h * t) ^ 2
        = b₂ ^ 2 * s ^ 2 + 2 * b₂ * (x₀ * s * t) + (x₀ ^ 2 + h ^ 2) * t ^ 2 := by ring
      _ = b₂ ^ 2 * s ^ 2 + 2 * b₂ * (x₀ * s * t) + l₂ ^ 2 * t ^ 2 := by rw [hl₂]
      _ ≤ b₂ ^ 2 * s ^ 2 + b₂ * l₂ * (s ^ 2 + t ^ 2) + l₂ ^ 2 * t ^ 2 := by linarith
      _ ≤ (b₂ + l₂) ^ 2 * (s ^ 2 + t ^ 2) := by
          have hpos : 0 ≤ b₂ * l₂ * (s ^ 2 + t ^ 2) := by positivity
          nlinarith [sq_nonneg s, sq_nonneg t, sq_nonneg b₂, sq_nonneg l₂]
  exact le_of_sq_le_sq hsq (by positivity)

private lemma stdTrapeziumMapInv_piece2_lip {b₂ x₀ h l₂ : ℝ} (hb₂ : 0 < b₂) (hh : 0 < h)
    (hl₂ : x₀ ^ 2 + h ^ 2 = l₂ ^ 2) (u v : EuclideanSpace ℝ (Fin 2)) :
    ‖(!₂[(h * u 0 - x₀ * u 1) / (b₂ * h), u 1 / h] : EuclideanSpace ℝ (Fin 2)) -
        !₂[(h * v 0 - x₀ * v 1) / (b₂ * h), v 1 / h]‖ ≤
      (Real.sqrt (b₂ ^ 2 + (3 / 2 : ℝ) * l₂ ^ 2) / (b₂ * h)) * ‖u - v‖ := by
  let s := u 0 - v 0
  let t := u 1 - v 1
  have hnorm_uv : ‖u - v‖ ^ 2 = s ^ 2 + t ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two]
    simp [s, t, Real.norm_eq_abs, sq_abs]
  have hnorm_inv : ‖(!₂[(h * u 0 - x₀ * u 1) / (b₂ * h), u 1 / h] : EuclideanSpace ℝ (Fin 2)) -
      !₂[(h * v 0 - x₀ * v 1) / (b₂ * h), v 1 / h]‖ ^ 2 =
      ((h * s - x₀ * t) ^ 2 + (b₂ * t) ^ 2) / (b₂ * h) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs,
      s, t]
    field_simp [hb₂.ne', hh.ne']
    ring
  have hcross : -(2 * h * x₀ * s * t) ≤ ((1 / 2 : ℝ) * l₂ ^ 2) * (s ^ 2 + t ^ 2) := by
    have h1 : -(2 * h * x₀ * s * t) ≤ 2 * (h * |x₀|) * (|s| * |t|) := by
      have : -(h * x₀ * s * t) ≤ |-(h * x₀ * s * t)| := le_abs_self _
      rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos hh] at this
      linarith
    have h2 : 2 * |s| * |t| ≤ s ^ 2 + t ^ 2 := by
      nlinarith [sq_nonneg (|s| - |t|), sq_abs s, sq_abs t]
    have h3 : 2 * (h * |x₀|) ≤ x₀ ^ 2 + h ^ 2 := by
      nlinarith [sq_nonneg (|x₀| - h), sq_abs x₀]
    calc -(2 * h * x₀ * s * t) ≤ (h * |x₀|) * (2 * |s| * |t|) := by linarith
      _ ≤ ((1 / 2 : ℝ) * (x₀ ^ 2 + h ^ 2)) * (s ^ 2 + t ^ 2) :=
          mul_le_mul (by linarith) h2 (by positivity) (by positivity)
      _ = ((1 / 2 : ℝ) * l₂ ^ 2) * (s ^ 2 + t ^ 2) := by rw [hl₂]
  have hsq : ‖(!₂[(h * u 0 - x₀ * u 1) / (b₂ * h), u 1 / h] : EuclideanSpace ℝ (Fin 2)) -
      !₂[(h * v 0 - x₀ * v 1) / (b₂ * h), v 1 / h]‖ ^ 2 ≤
      ((Real.sqrt (b₂ ^ 2 + (3 / 2 : ℝ) * l₂ ^ 2) / (b₂ * h)) * ‖u - v‖) ^ 2 := by
    rw [hnorm_inv]
    rw [mul_pow (Real.sqrt (b₂ ^ 2 + (3 / 2 : ℝ) * l₂ ^ 2) / (b₂ * h)) ‖u - v‖ 2]
    rw [hnorm_uv, div_pow, Real.sq_sqrt (by positivity)]
    calc ((h * s - x₀ * t) ^ 2 + (b₂ * t) ^ 2) / (b₂ * h) ^ 2
        ≤ ((b₂ ^ 2 + (3 / 2 : ℝ) * l₂ ^ 2) * (s ^ 2 + t ^ 2)) / (b₂ * h) ^ 2 := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have hnum : (h * s - x₀ * t) ^ 2 + (b₂ * t) ^ 2 =
              h ^ 2 * s ^ 2 - 2 * h * x₀ * s * t + (x₀ ^ 2 + b₂ ^ 2) * t ^ 2 := by ring
          rw [hnum]
          have hh_le : h ^ 2 ≤ l₂ ^ 2 := by linarith [sq_nonneg x₀]
          have hx₀_le : x₀ ^ 2 ≤ l₂ ^ 2 := by linarith [sq_nonneg h]
          nlinarith [sq_nonneg s, sq_nonneg t, sq_nonneg b₂, sq_nonneg l₂]
      _ = (b₂ ^ 2 + (3 / 2 : ℝ) * l₂ ^ 2) / (b₂ * h) ^ 2 * (s ^ 2 + t ^ 2) := by ring
  exact le_of_sq_le_sq hsq (by positivity)

/-- **Quantitative piecewise-affine bi-Lipschitz parameterization of a standardized trapezium**
(`thm:pbl-trap-bilipschitz`). Given `h > 0`, `0 < b₁ ≤ b₂`, and leg lengths `l₁ ≤ l₂` where
`l₂ = √(x₀ ^ 2 + h ^ 2)` and `l₁ = √((x₀ + b₁ - b₂) ^ 2 + h ^ 2)`, `stdTrapeziumMap b₁ b₂ x₀ h`
is a bijection from `[0, 1]²` onto `stdTrapezium b₁ b₂ x₀ h` carrying `frontier [0, 1]²` onto
`frontier (stdTrapezium b₁ b₂ x₀ h)`, and satisfies the explicit Lipschitz bounds `b₂ + l₂`
forward and `√(b₂ ^ 2 + (3 / 2) * l₂ ^ 2) / (b₁ * h)` backward. -/
theorem exists_symmBiLipschitzOnWith_unitSquare_stdTrapezium
    {b₁ b₂ x₀ h l₁ l₂ : ℝ} (hh : 0 < h) (hb₁ : 0 < b₁) (hb : b₁ ≤ b₂)
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hl₁₂ : l₁ ≤ l₂)
    (hleg₁ : (x₀ + b₁ - b₂) ^ 2 + h ^ 2 = l₁ ^ 2)
    (hleg₂ : x₀ ^ 2 + h ^ 2 = l₂ ^ 2) :
    let T := stdTrapeziumMap b₁ b₂ x₀ h
    let K := max (b₂ + l₂) (Real.sqrt (b₂ ^ 2 + (3 / 2 : ℝ) * l₂ ^ 2) / (b₁ * h))
    BijOn T unitSquare (stdTrapezium b₁ b₂ x₀ h) ∧
      T '' frontier unitSquare = frontier (stdTrapezium b₁ b₂ x₀ h) ∧
      (∀ x ∈ unitSquare, ∀ y ∈ unitSquare, ‖T x - T y‖ ≤ (b₂ + l₂) * ‖x - y‖) ∧
      (∀ x ∈ unitSquare, ∀ y ∈ unitSquare,
        ‖x - y‖ ≤ (Real.sqrt (b₂ ^ 2 + (3 / 2 : ℝ) * l₂ ^ 2) / (b₁ * h)) * ‖T x - T y‖) ∧
      SymmBiLipschitzOnWith K T unitSquare := by
  have hb₂ : 0 < b₂ := hb₁.trans_le hb
  let unitSq : Set (EuclideanSpace ℝ (Fin 2)) := unitSquare
  have hunitSq_conv : Convex ℝ unitSq := convex_unitSquare
  have hunitSq_closed : IsClosed unitSq := isClosed_unitSquare
  set T := stdTrapeziumMap b₁ b₂ x₀ h
  set Tinv := stdTrapeziumMapInv b₁ b₂ x₀ h
  set K := max (b₂ + l₂) (Real.sqrt (b₂ ^ 2 + (3 / 2 : ℝ) * l₂ ^ 2) / (b₁ * h))
  let Δ₂ : Set (EuclideanSpace ℝ (Fin 2)) := {p | p ∈ unitSq ∧ p 0 + p 1 ≤ 1}
  let Δ₁ : Set (EuclideanSpace ℝ (Fin 2)) := {p | p ∈ unitSq ∧ 1 ≤ p 0 + p 1}
  have hΔ₂_closed : IsClosed Δ₂ :=
    hunitSq_closed.inter (isClosed_le ((PiLp.continuous_apply 2 _ 0).add
      (PiLp.continuous_apply 2 _ 1)) continuous_const)
  have hΔ₁_closed : IsClosed Δ₁ :=
    hunitSq_closed.inter (isClosed_le continuous_const ((PiLp.continuous_apply 2 _ 0).add
      (PiLp.continuous_apply 2 _ 1)))
  have hcov_sq : unitSq ⊆ Δ₂ ∪ Δ₁ := fun p hp ↦ by
    rcases le_total (p 0 + p 1) 1 with hle | hle
    · exact Or.inl ⟨hp, hle⟩
    · exact Or.inr ⟨hp, hle⟩
  let T₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ !₂[b₂ * p 0 + x₀ * p 1, h * p 1]
  let T₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ !₂[b₂ - b₁ + b₁ * p 0 + (x₀ + b₁ - b₂) * p 1, h * p 1]
  have hT_eq₂ : EqOn T T₂ Δ₂ := fun p hp ↦ stdTrapeziumMap_eq_piece2 hp.2
  have hT_eq₁ : EqOn T T₁ Δ₁ := fun p hp ↦ stdTrapeziumMap_eq_piece1 hp.2
  have hT₂_lip : ∀ u ∈ Δ₂, ∀ v ∈ Δ₂, dist (T₂ u) (T₂ v) ≤ (b₂ + l₂) * ‖u - v‖ := fun u _ v _ ↦ by
    simpa only [dist_eq_norm, T₂] using stdTrapeziumMap_piece2_lip hb₂ hleg₂ hl₂.le u v
  have hT₁_lip : ∀ u ∈ Δ₁, ∀ v ∈ Δ₁, dist (T₁ u) (T₁ v) ≤ (b₂ + l₂) * ‖u - v‖ := by
    intro u _ v _
    have h1 : T₁ u - T₁ v =
        !₂[b₁ * u 0 + (x₀ + b₁ - b₂) * u 1, h * u 1] -
          !₂[b₁ * v 0 + (x₀ + b₁ - b₂) * v 1, h * v 1] := by
      ext i
      fin_cases i
      · simp [T₁]; ring
      · simp [T₁]
    rw [dist_eq_norm, h1]
    have h2 := stdTrapeziumMap_piece2_lip hb₁ hleg₁ hl₁.le u v
    have hle_c : b₁ + l₁ ≤ b₂ + l₂ := add_le_add hb hl₁₂
    exact h2.trans (mul_le_mul_of_nonneg_right hle_c (norm_nonneg _))
  have hT_lip : ∀ x ∈ unitSq, ∀ y ∈ unitSq, ‖T x - T y‖ ≤ (b₂ + l₂) * ‖x - y‖ := by
    intro x hx y hy
    let A : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) := ![Δ₂, Δ₁]
    let f_piece : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := ![T₂, T₁]
    have hA_closed : ∀ i : Fin 2, IsClosed (A i) := fun i ↦ by fin_cases i <;> assumption
    have hA_loc : ∀ p ∈ unitSq, ∃ U ∈ 𝓝 p, {i : Fin 2 | (U ∩ A i).Nonempty}.Finite :=
      fun p _ ↦ ⟨univ, Filter.univ_mem, Set.toFinite _⟩
    have hA_cov : unitSq ⊆ ⋃ i : Fin 2, A i := by
      intro p hp
      rcases hcov_sq hp with h2 | h1
      · exact mem_iUnion.mpr ⟨0, h2⟩
      · exact mem_iUnion.mpr ⟨1, h1⟩
    have hf_eq : ∀ i : Fin 2, EqOn T (f_piece i) (A i) := fun i ↦ by
      fin_cases i
      · exact hT_eq₂
      · exact hT_eq₁
    have hf_lip : ∀ i : Fin 2, ∀ u ∈ A i, ∀ v ∈ A i,
        dist (f_piece i u) (f_piece i v) ≤ (b₂ + l₂) * ‖u - v‖ :=
      fun i ↦ by
        fin_cases i
        · exact hT₂_lip
        · exact hT₁_lip
    have hres := dist_le_mul_of_locallyFinite_isClosed_cover_convex hunitSq_conv hA_closed
      hA_loc hA_cov hf_eq hf_lip x hx y hy
    simpa only [dist_eq_norm] using hres
  let P := stdTrapezium b₁ b₂ x₀ h
  have hP_conv : Convex ℝ P := convex_convexHull ℝ _
  let P₂ : Set (EuclideanSpace ℝ (Fin 2)) := {q | q ∈ P ∧ h * q 0 + (b₂ - x₀) * q 1 ≤ b₂ * h}
  let P₁ : Set (EuclideanSpace ℝ (Fin 2)) := {q | q ∈ P ∧ b₂ * h ≤ h * q 0 + (b₂ - x₀) * q 1}
  have hP_closed : IsClosed P := by
    have hfin : ({ !₂[(0 : ℝ), 0], !₂[b₂, 0], !₂[x₀, h], !₂[x₀ + b₁, h] } :
        Set (EuclideanSpace ℝ (Fin 2))).Finite :=
      Set.Finite.insert _ (Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _)))
    exact hfin.isClosed_convexHull ℝ
  have hP₂_closed : IsClosed P₂ :=
    hP_closed.inter (isClosed_le ((continuous_const.mul (PiLp.continuous_apply 2 _ 0)).add
      (continuous_const.mul (PiLp.continuous_apply 2 _ 1))) continuous_const)
  have hP₁_closed : IsClosed P₁ :=
    hP_closed.inter (isClosed_le continuous_const ((continuous_const.mul
      (PiLp.continuous_apply 2 _ 0)).add (continuous_const.mul (PiLp.continuous_apply 2 _ 1))))
  let G₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun q ↦ !₂[(h * q 0 - x₀ * q 1) / (b₂ * h), q 1 / h]
  let G₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun q ↦ !₂[(h * (q 0 - b₂ + b₁) - (x₀ + b₁ - b₂) * q 1) / (b₁ * h), q 1 / h]
  have hTinv_eq₂ : EqOn Tinv G₂ P₂ := fun q hq ↦ stdTrapeziumMapInv_eq_piece2 hq.2
  have hTinv_eq₁ : EqOn Tinv G₁ P₁ :=
    fun q hq ↦ stdTrapeziumMapInv_eq_piece1 hb₁.ne' hb₂.ne' hh.ne' hq.2
  set C_inv := Real.sqrt (b₂ ^ 2 + (3 / 2 : ℝ) * l₂ ^ 2) / (b₁ * h)
  have hG₂_lip : ∀ u ∈ P₂, ∀ v ∈ P₂, dist (G₂ u) (G₂ v) ≤ C_inv * ‖u - v‖ := fun u _ v _ ↦ by
    have h2 := stdTrapeziumMapInv_piece2_lip hb₂ hh hleg₂ u v
    have hle_d : Real.sqrt (b₂ ^ 2 + (3 / 2 : ℝ) * l₂ ^ 2) / (b₂ * h) ≤ C_inv :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (mul_pos hb₁ hh)
        (mul_le_mul_of_nonneg_right hb hh.le)
    rw [dist_eq_norm]
    exact h2.trans (mul_le_mul_of_nonneg_right hle_d (norm_nonneg _))
  have hG₁_lip : ∀ u ∈ P₁, ∀ v ∈ P₁, dist (G₁ u) (G₁ v) ≤ C_inv * ‖u - v‖ := fun u _ v _ ↦ by
    have hdiff : G₁ u - G₁ v =
        !₂[(h * u 0 - (x₀ + b₁ - b₂) * u 1) / (b₁ * h), u 1 / h] -
          !₂[(h * v 0 - (x₀ + b₁ - b₂) * v 1) / (b₁ * h), v 1 / h] := by
      ext i
      fin_cases i
      · change (h * (u 0 - b₂ + b₁) - (x₀ + b₁ - b₂) * u 1) / (b₁ * h) -
            (h * (v 0 - b₂ + b₁) - (x₀ + b₁ - b₂) * v 1) / (b₁ * h) =
          (h * u 0 - (x₀ + b₁ - b₂) * u 1) / (b₁ * h) -
            (h * v 0 - (x₀ + b₁ - b₂) * v 1) / (b₁ * h)
        field_simp [hb₁.ne', hh.ne']
        ring
      · simp [G₁]
    rw [dist_eq_norm, hdiff]
    have h1 := stdTrapeziumMapInv_piece2_lip hb₁ hh hleg₁ u v
    have hle_num : Real.sqrt (b₁ ^ 2 + (3 / 2 : ℝ) * l₁ ^ 2) ≤
        Real.sqrt (b₂ ^ 2 + (3 / 2 : ℝ) * l₂ ^ 2) := by
      refine Real.sqrt_le_sqrt ?_
      have hsq_b : b₁ ^ 2 ≤ b₂ ^ 2 := sq_le_sq' (by linarith) hb
      have hsq_l : l₁ ^ 2 ≤ l₂ ^ 2 := sq_le_sq' (by linarith) hl₁₂
      linarith
    have hle_d : Real.sqrt (b₁ ^ 2 + (3 / 2 : ℝ) * l₁ ^ 2) / (b₁ * h) ≤ C_inv :=
      div_le_div_of_nonneg_right hle_num (mul_pos hb₁ hh).le
    exact h1.trans (mul_le_mul_of_nonneg_right hle_d (norm_nonneg _))
  have hTinv_lip : ∀ u ∈ P, ∀ v ∈ P, ‖Tinv u - Tinv v‖ ≤ C_inv * ‖u - v‖ := by
    intro u hu v hv
    let A : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) := ![P₂, P₁]
    let f_piece : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := ![G₂, G₁]
    have hA_closed : ∀ i : Fin 2, IsClosed (A i) := fun i ↦ by fin_cases i <;> assumption
    have hA_loc : ∀ p ∈ P, ∃ U ∈ 𝓝 p, {i : Fin 2 | (U ∩ A i).Nonempty}.Finite :=
      fun p _ ↦ ⟨univ, Filter.univ_mem, Set.toFinite _⟩
    have hA_cov : P ⊆ ⋃ i : Fin 2, A i := fun q hq ↦ by
      rcases le_total (h * q 0 + (b₂ - x₀) * q 1) (b₂ * h) with hle | hle
      · exact mem_iUnion.mpr ⟨0, ⟨hq, hle⟩⟩
      · exact mem_iUnion.mpr ⟨1, ⟨hq, hle⟩⟩
    have hf_eq : ∀ i : Fin 2, EqOn Tinv (f_piece i) (A i) := fun i ↦ by
      fin_cases i
      · exact hTinv_eq₂
      · exact hTinv_eq₁
    have hf_lip : ∀ i : Fin 2, ∀ a ∈ A i, ∀ b ∈ A i,
        dist (f_piece i a) (f_piece i b) ≤ C_inv * ‖a - b‖ :=
      fun i ↦ by
        fin_cases i
        · exact hG₂_lip
        · exact hG₁_lip
    have hres := dist_le_mul_of_locallyFinite_isClosed_cover_convex hP_conv hA_closed hA_loc hA_cov
      hf_eq hf_lip u hu v hv
    simpa only [dist_eq_norm] using hres
  have hmaps_fwd : MapsTo T unitSq P := by
    intro p hp
    rcases hp with ⟨hp0, hp1⟩
    rw [stdTrapezium_mem_iff_ineq hb₁ hb₂ hh]
    by_cases hsum : p 0 + p 1 ≤ 1
    · rw [show T p = !₂[b₂ * p 0 + x₀ * p 1, h * p 1] from stdTrapeziumMap_eq_piece2 hsum]
      refine ⟨⟨mul_nonneg hh.le hp1.1, mul_le_of_le_one_right hh.le hp1.2⟩, ?_, ?_⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        have heq : (x₀ / h) * (h * p 1) = x₀ * p 1 := by field_simp [hh.ne']
        rw [heq]
        linarith [mul_nonneg hb₂.le hp0.1]
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        have heq : ((x₀ + b₁ - b₂) / h) * (h * p 1) = (x₀ + b₁ - b₂) * p 1 := by
          field_simp [hh.ne']
        rw [heq]
        nlinarith [hb₁.le, hp0.1, hp1.1]
    · push Not at hsum
      rw [show T p = !₂[b₂ - b₁ + b₁ * p 0 + (x₀ + b₁ - b₂) * p 1, h * p 1] from
        stdTrapeziumMap_eq_piece1 hsum.le]
      refine ⟨⟨mul_nonneg hh.le hp1.1, mul_le_of_le_one_right hh.le hp1.2⟩, ?_, ?_⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        have heq : (x₀ / h) * (h * p 1) = x₀ * p 1 := by field_simp [hh.ne']
        rw [heq]
        nlinarith [hb₂.le, hb₁.le, hp0.2, hp1.2]
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        have heq : ((x₀ + b₁ - b₂) / h) * (h * p 1) = (x₀ + b₁ - b₂) * p 1 := by
          field_simp [hh.ne']
        rw [heq]
        nlinarith [hb₁.le, hp0.2]
  have hmaps_bwd : MapsTo Tinv P unitSq := by
    intro q hq
    rw [stdTrapezium_mem_iff_ineq hb₁ hb₂ hh] at hq
    rcases hq with ⟨⟨hq1_0, hq1_h⟩, hleft, hright⟩
    by_cases hdiag : h * q 0 + (b₂ - x₀) * q 1 ≤ b₂ * h
    · rw [show Tinv q = !₂[(h * q 0 - x₀ * q 1) / (b₂ * h), q 1 / h] from
        stdTrapeziumMapInv_eq_piece2 hdiag]
      refine ⟨⟨?_, ?_⟩, div_nonneg hq1_0 hh.le, (div_le_one hh).mpr hq1_h⟩
      · refine div_nonneg ?_ (mul_pos hb₂ hh).le
        have : x₀ * q 1 ≤ h * q 0 := by
          calc x₀ * q 1 = h * ((x₀ / h) * q 1) := by field_simp [hh.ne']
            _ ≤ h * q 0 := mul_le_mul_of_nonneg_left hleft hh.le
        linarith
      · change (h * q 0 - x₀ * q 1) / (b₂ * h) ≤ 1
        rw [div_le_one (mul_pos hb₂ hh)]
        nlinarith [hb₂.le, hq1_0]
    · push Not at hdiag
      rw [show Tinv q = !₂[(h * (q 0 - b₂ + b₁) - (x₀ + b₁ - b₂) * q 1) / (b₁ * h), q 1 / h] from
        stdTrapeziumMapInv_eq_piece1 hb₁.ne' hb₂.ne' hh.ne' hdiag.le]
      refine ⟨⟨?_, ?_⟩, div_nonneg hq1_0 hh.le, (div_le_one hh).mpr hq1_h⟩
      · refine div_nonneg ?_ (mul_pos hb₁ hh).le
        nlinarith [hb₁.le, hq1_h]
      · change (h * (q 0 - b₂ + b₁) - (x₀ + b₁ - b₂) * q 1) / (b₁ * h) ≤ 1
        rw [div_le_one (mul_pos hb₁ hh)]
        have hmul : h * q 0 ≤ h * (b₂ + ((x₀ + b₁ - b₂) / h) * q 1) :=
          mul_le_mul_of_nonneg_left hright hh.le
        have heq : h * (b₂ + ((x₀ + b₁ - b₂) / h) * q 1) =
            h * b₂ + (x₀ + b₁ - b₂) * q 1 := by
          field_simp [hh.ne']
        linarith
  have hleft : LeftInvOn Tinv T unitSq := by
    intro p _
    by_cases hsum : p 0 + p 1 ≤ 1
    · have hp_eq : T p = !₂[b₂ * p 0 + x₀ * p 1, h * p 1] := stdTrapeziumMap_eq_piece2 hsum
      have hdiag : h * (T p 0) + (b₂ - x₀) * (T p 1) ≤ b₂ * h := by
        rw [hp_eq]
        change h * (b₂ * p 0 + x₀ * p 1) + (b₂ - x₀) * (h * p 1) ≤ b₂ * h
        have hid : h * (b₂ * p 0 + x₀ * p 1) + (b₂ - x₀) * (h * p 1) =
            b₂ * h * (p 0 + p 1) := by ring
        rw [hid]
        calc b₂ * h * (p 0 + p 1) ≤ b₂ * h * 1 :=
            mul_le_mul_of_nonneg_left hsum (mul_pos hb₂ hh).le
          _ = b₂ * h := mul_one _
      rw [show Tinv (T p) = !₂[(h * (T p 0) - x₀ * (T p 1)) / (b₂ * h), (T p 1) / h] from
        stdTrapeziumMapInv_eq_piece2 hdiag, hp_eq]
      ext i
      fin_cases i
      · change (h * (b₂ * p 0 + x₀ * p 1) - x₀ * (h * p 1)) / (b₂ * h) = p 0
        field_simp [hb₂.ne', hh.ne']
        ring
      · change (h * p 1) / h = p 1
        field_simp [hh.ne']
    · push Not at hsum
      have hp_eq : T p = !₂[b₂ - b₁ + b₁ * p 0 + (x₀ + b₁ - b₂) * p 1, h * p 1] :=
        stdTrapeziumMap_eq_piece1 hsum.le
      have hdiag : b₂ * h ≤ h * (T p 0) + (b₂ - x₀) * (T p 1) := by
        rw [hp_eq]
        change b₂ * h ≤ h * (b₂ - b₁ + b₁ * p 0 + (x₀ + b₁ - b₂) * p 1) + (b₂ - x₀) * (h * p 1)
        have hid : h * (b₂ - b₁ + b₁ * p 0 + (x₀ + b₁ - b₂) * p 1) + (b₂ - x₀) * (h * p 1) =
            b₂ * h + b₁ * h * (p 0 + p 1 - 1) := by ring
        rw [hid]
        have hpos : 0 ≤ b₁ * h * (p 0 + p 1 - 1) :=
          mul_nonneg (mul_pos hb₁ hh).le (by linarith)
        linarith
      rw [show Tinv (T p) =
          !₂[(h * (T p 0 - b₂ + b₁) - (x₀ + b₁ - b₂) * (T p 1)) / (b₁ * h), (T p 1) / h] from
        stdTrapeziumMapInv_eq_piece1 hb₁.ne' hb₂.ne' hh.ne' hdiag, hp_eq]
      ext i
      fin_cases i
      · change (h * (b₂ - b₁ + b₁ * p 0 + (x₀ + b₁ - b₂) * p 1 - b₂ + b₁) -
            (x₀ + b₁ - b₂) * (h * p 1)) / (b₁ * h) = p 0
        field_simp [hb₁.ne', hh.ne']
        ring
      · change (h * p 1) / h = p 1
        field_simp [hh.ne']
  have hright : RightInvOn Tinv T P := by
    intro q _
    by_cases hdiag : h * q 0 + (b₂ - x₀) * q 1 ≤ b₂ * h
    · have hq_eq : Tinv q = !₂[(h * q 0 - x₀ * q 1) / (b₂ * h), q 1 / h] :=
        stdTrapeziumMapInv_eq_piece2 hdiag
      have hsum : Tinv q 0 + Tinv q 1 ≤ 1 := by
        rw [hq_eq]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [show (h * q 0 - x₀ * q 1) / (b₂ * h) + q 1 / h =
            (h * q 0 + (b₂ - x₀) * q 1) / (b₂ * h) by field_simp [hb₂.ne', hh.ne']; ring]
        exact (div_le_one (mul_pos hb₂ hh)).mpr hdiag
      rw [show T (Tinv q) = !₂[b₂ * (Tinv q 0) + x₀ * (Tinv q 1), h * (Tinv q 1)] from
        stdTrapeziumMap_eq_piece2 hsum, hq_eq]
      ext i
      fin_cases i
      · change b₂ * ((h * q 0 - x₀ * q 1) / (b₂ * h)) + x₀ * (q 1 / h) = q 0
        field_simp [hb₂.ne', hh.ne']
        ring
      · change h * (q 1 / h) = q 1
        field_simp [hh.ne']
    · push Not at hdiag
      have hq_eq : Tinv q =
          !₂[(h * (q 0 - b₂ + b₁) - (x₀ + b₁ - b₂) * q 1) / (b₁ * h), q 1 / h] :=
        stdTrapeziumMapInv_eq_piece1 hb₁.ne' hb₂.ne' hh.ne' hdiag.le
      have hsum : 1 ≤ Tinv q 0 + Tinv q 1 := by
        rw [hq_eq]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [show (h * (q 0 - b₂ + b₁) - (x₀ + b₁ - b₂) * q 1) / (b₁ * h) + q 1 / h =
            (h * (q 0 - b₂ + b₁) - (x₀ - b₂) * q 1) / (b₁ * h) by
          field_simp [hb₁.ne', hh.ne']; ring]
        rw [le_div_iff₀ (mul_pos hb₁ hh)]
        linarith
      rw [show T (Tinv q) =
          !₂[b₂ - b₁ + b₁ * (Tinv q 0) + (x₀ + b₁ - b₂) * (Tinv q 1), h * (Tinv q 1)] from
        stdTrapeziumMap_eq_piece1 hsum, hq_eq]
      ext i
      fin_cases i
      · change b₂ - b₁ + b₁ * ((h * (q 0 - b₂ + b₁) - (x₀ + b₁ - b₂) * q 1) / (b₁ * h)) +
            (x₀ + b₁ - b₂) * (q 1 / h) = q 0
        field_simp [hb₁.ne', hh.ne']
        ring
      · change h * (q 1 / h) = q 1
        field_simp [hh.ne']
  have hBij : BijOn T unitSq P := ⟨hmaps_fwd, hleft.injOn, hright.surjOn hmaps_bwd⟩
  have hlower : ∀ x ∈ unitSq, ∀ y ∈ unitSq, ‖x - y‖ ≤ C_inv * ‖T x - T y‖ := by
    intro x hx y hy
    have hinv := hTinv_lip (T x) (hmaps_fwd hx) (T y) (hmaps_fwd hy)
    rwa [hleft hx, hleft hy] at hinv
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hBi : SymmBiLipschitzOnWith K T unitSq := by
    refine ⟨hK_pos, fun x hx y hy ↦ ⟨?_, ?_⟩⟩
    · have h1 := hlower x hx y hy
      have hC_le_K : C_inv ≤ K := le_max_right _ _
      have h2 := h1.trans (mul_le_mul_of_nonneg_right hC_le_K (norm_nonneg _))
      exact (inv_mul_le_iff₀ hK_pos).mpr (by simpa only [dist_eq_norm] using h2)
    · have h1 := hT_lip x hx y hy
      have hF_le_K : b₂ + l₂ ≤ K := le_max_left _ _
      simpa only [dist_eq_norm] using h1.trans (mul_le_mul_of_nonneg_right hF_le_K (norm_nonneg _))
  have hfr : T '' frontier unitSquare = frontier P := by
    rw [← frontier_image_unitSquare_of_symmBiLipschitzOnWith hBi, hBij.image_eq]
  exact ⟨hBij, hfr, hT_lip, hlower, hBi⟩

/-- **Isometric transport of `exists_symmBiLipschitzOnWith_unitSquare_stdTrapezium`** to an
arbitrary planar trapezium `P = Φ '' stdTrapezium b₁ b₂ x₀ h` via an ambient Euclidean isometry
`Φ : ℝ² ≃ᵢ ℝ²` (`thm:pbl-trap-bilipschitz`). -/
theorem exists_symmBiLipschitzOnWith_unitSquare_trapezium
    (Φ : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))
    {b₁ b₂ x₀ h l₁ l₂ : ℝ} (hh : 0 < h) (hb₁ : 0 < b₁) (hb : b₁ ≤ b₂)
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hl₁₂ : l₁ ≤ l₂)
    (hleg₁ : (x₀ + b₁ - b₂) ^ 2 + h ^ 2 = l₁ ^ 2)
    (hleg₂ : x₀ ^ 2 + h ^ 2 = l₂ ^ 2) :
    let P := Φ '' stdTrapezium b₁ b₂ x₀ h
    let K := max (b₂ + l₂) (Real.sqrt (b₂ ^ 2 + (3 / 2 : ℝ) * l₂ ^ 2) / (b₁ * h))
    ∃ T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      BijOn T unitSquare P ∧ T '' frontier unitSquare = frontier P ∧
      (∀ x ∈ unitSquare, ∀ y ∈ unitSquare, ‖T x - T y‖ ≤ (b₂ + l₂) * ‖x - y‖) ∧
      (∀ x ∈ unitSquare, ∀ y ∈ unitSquare,
        ‖x - y‖ ≤ (Real.sqrt (b₂ ^ 2 + (3 / 2 : ℝ) * l₂ ^ 2) / (b₁ * h)) * ‖T x - T y‖) ∧
      SymmBiLipschitzOnWith K T unitSquare := by
  obtain ⟨hBij, hfr, hup, hlow, hBi⟩ :=
    exists_symmBiLipschitzOnWith_unitSquare_stdTrapezium hh hb₁ hb hl₁ hl₂ hl₁₂ hleg₁ hleg₂
  refine ⟨Φ ∘ stdTrapeziumMap b₁ b₂ x₀ h, Φ.injective.bijOn_image.comp hBij, ?_, ?_, ?_, ?_⟩
  · rw [image_comp, hfr]
    simpa using (Φ.toHomeomorph.image_frontier (stdTrapezium b₁ b₂ x₀ h))
  · intro x hx y hy
    simpa only [Function.comp_apply, ← dist_eq_norm, Φ.dist_eq] using hup x hx y hy
  · intro x hx y hy
    simpa only [Function.comp_apply, ← dist_eq_norm, Φ.dist_eq] using hlow x hx y hy
  · refine ⟨hBi.pos, fun x hx y hy ↦ ?_⟩
    simpa only [Function.comp_apply, Φ.dist_eq] using hBi.2 hx hy

end Trapezium

end EuclideanSpace

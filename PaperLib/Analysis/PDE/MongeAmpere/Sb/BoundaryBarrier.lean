/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.MatrixDecomp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic
import TauCeti.Analysis.PDE.Regularity.KrylovSafonov.MeasureEstimate
public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Euclidean

/-!
# Krylov Boundary Barriers and Dyadic Covering Helpers

This module provides the half-ball geometry (`halfBall`, `closedHalfBall`), the finite dyadic cube
covering pigeonhole lemma (`exists_dyadic_cube_cover_half_measure`), the 1D `rpow` mean-value
bound (`rpow_neg_sub_ge_deriv`), and the radial Krylov–Safonov annulus barrier comparison lemma
(`barrier_rpow_pde_annulus`) used by `BoundaryHarnack`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal Matrix RealInnerProductSpace

/-- The open upper half-ball `ball z₀ r ∩ {y | 0 < y i₀}` in `EuclideanSpace ℝ (Fin (m + 1))`. -/
@[expose] def halfBall {m : ℕ} (z₀ : EuclideanSpace ℝ (Fin (m + 1))) (i₀ : Fin (m + 1))
    (r : ℝ) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  ball z₀ r ∩ {y | 0 < y i₀}

/-- The closed upper half-ball `closedBall z₀ r ∩ {y | 0 ≤ y i₀}`. -/
@[expose] def closedHalfBall {m : ℕ} (z₀ : EuclideanSpace ℝ (Fin (m + 1))) (i₀ : Fin (m + 1))
    (r : ℝ) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  closedBall z₀ r ∩ {y | 0 ≤ y i₀}

@[simp]
theorem mem_halfBall {m : ℕ} {z₀ y : EuclideanSpace ℝ (Fin (m + 1))} {i₀ : Fin (m + 1)} {r : ℝ} :
    y ∈ halfBall z₀ i₀ r ↔ dist y z₀ < r ∧ 0 < y i₀ := Iff.rfl

@[simp]
theorem mem_closedHalfBall {m : ℕ} {z₀ y : EuclideanSpace ℝ (Fin (m + 1))} {i₀ : Fin (m + 1)}
    {r : ℝ} :
    y ∈ closedHalfBall z₀ i₀ r ↔ dist y z₀ ≤ r ∧ 0 ≤ y i₀ := Iff.rfl

theorem isOpen_halfBall {m : ℕ} (z₀ : EuclideanSpace ℝ (Fin (m + 1))) (i₀ : Fin (m + 1))
    (r : ℝ) : IsOpen (halfBall z₀ i₀ r) :=
  isOpen_ball.inter (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i₀))

theorem halfBall_subset_closedHalfBall {m : ℕ} {z₀ : EuclideanSpace ℝ (Fin (m + 1))}
    {i₀ : Fin (m + 1)} {r : ℝ} : halfBall z₀ i₀ r ⊆ closedHalfBall z₀ i₀ r :=
  fun _ h ↦ mem_closedHalfBall.2 ⟨(mem_halfBall.1 h).1.le, (mem_halfBall.1 h).2.le⟩

theorem closedHalfBall_subset_closedHalfBall {m : ℕ} {z₀ : EuclideanSpace ℝ (Fin (m + 1))}
    {i₀ : Fin (m + 1)} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    closedHalfBall z₀ i₀ r₁ ⊆ closedHalfBall z₀ i₀ r₂ :=
  fun _ ⟨h1, h2⟩ ↦ ⟨h1.trans h, h2⟩

theorem halfBall_subset_halfBall {m : ℕ} {z₀ : EuclideanSpace ℝ (Fin (m + 1))}
    {i₀ : Fin (m + 1)} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    halfBall z₀ i₀ r₁ ⊆ halfBall z₀ i₀ r₂ :=
  fun _ ⟨h1, h2⟩ ↦ ⟨h1.trans_le h, h2⟩

section Helpers

private lemma volume_ball_ratio {m : ℕ} (c : EuclideanSpace ℝ (Fin (m + 1)))
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 ≤ r₂) :
    volume (ball c r₂) = ENNReal.ofReal ((r₂ / r₁) ^ (m + 1)) * volume (ball c r₁) := by
  have h1 := Measure.addHaar_ball
    (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) c hr₁.le
  have h2 := Measure.addHaar_ball
    (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) c hr₂
  rw [finrank_euclideanSpace_fin] at h1 h2
  have hpow : r₂ ^ (m + 1) = (r₂ / r₁) ^ (m + 1) * r₁ ^ (m + 1) := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hr₁.ne')]
  rw [h2, h1, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← hpow]

private lemma one_add_div_four_pow_le_four_thirds (m : ℕ) :
    (1 + 1 / (4 * ((m + 1 : ℕ) : ℝ))) ^ (m + 1) ≤ 4 / 3 := by
  have hn : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos m)
  have h1 : (1 + 1 / (4 * ((m + 1 : ℕ) : ℝ))) ^ (m + 1) ≤ Real.exp (1 / 4) := by
    calc (1 + 1 / (4 * ((m + 1 : ℕ) : ℝ))) ^ (m + 1)
        ≤ (Real.exp (1 / (4 * ((m + 1 : ℕ) : ℝ)))) ^ (m + 1) := by
            refine pow_le_pow_left₀ (by positivity) ?_ _
            linarith [Real.add_one_le_exp (1 / (4 * ((m + 1 : ℕ) : ℝ)))]
      _ = Real.exp (((m + 1 : ℕ) : ℝ) * (1 / (4 * ((m + 1 : ℕ) : ℝ)))) :=
            (Real.exp_natCast_mul _ _).symm
      _ = Real.exp (1 / 4) := by congr 1; field_simp [hn.ne']
  have h2 : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
    have he := Real.add_one_le_exp (-(1 / 4 : ℝ))
    rw [Real.exp_neg] at he
    have h34 : (3 / 4 : ℝ) ≤ (Real.exp (1 / 4))⁻¹ := by linarith
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 4) h34
    rw [inv_inv] at hinv
    linarith
  exact h1.trans h2

/-- Finite dyadic cube covering and pigeonhole lemma: if a set `A` covers at least half the
volume of `ball c_r (r / 32)`, then at dyadic level `k` with
`r / (256 n √n) < 2 ^ k ≤ r / (128 n √n)`, some cube `Q_euc k j₀` meeting `ball c_r (r / 32)`
satisfies `volume (A ∩ Q_euc k j₀) ≥ (3 / 8) * volume (Q_euc k j₀)`. -/
theorem exists_dyadic_cube_cover_half_measure {m : ℕ}
    (c_r : EuclideanSpace ℝ (Fin (m + 1))) {r : ℝ} (hr : 0 < r)
    {A : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hA : ENNReal.ofReal (1 / 2 : ℝ) * volume (ball c_r (r / 32)) ≤
      volume (A ∩ ball c_r (r / 32))) :
    ∃ (k : ℤ) (j₀ : Fin (m + 1) → ℤ),
      r / (256 * ((m + 1 : ℕ) : ℝ) * √((m + 1 : ℕ) : ℝ)) < (2 : ℝ) ^ k ∧
      (2 : ℝ) ^ k ≤ r / (128 * ((m + 1 : ℕ) : ℝ) * √((m + 1 : ℕ) : ℝ)) ∧
      (ball c_r (r / 32) ∩ (WithLp.ofLp ⁻¹' dyadicCube k j₀)).Nonempty ∧
      ENNReal.ofReal (3 / 8 : ℝ) *
        volume (WithLp.ofLp ⁻¹' dyadicCube k j₀ : Set (EuclideanSpace ℝ (Fin (m + 1)))) ≤
        volume (A ∩ (WithLp.ofLp ⁻¹' dyadicCube k j₀)) := by
  classical
  set n_r : ℝ := ((m + 1 : ℕ) : ℝ)
  have hn_pos : 0 < n_r := Nat.cast_pos.2 (Nat.succ_pos m)
  have hsn_pos : 0 < √n_r := Real.sqrt_pos.2 hn_pos
  set target : ℝ := r / (128 * n_r * √n_r)
  have htarget_pos : 0 < target := by positivity
  set k : ℤ := ⌊Real.logb 2 target⌋
  have hlog_le : (k : ℝ) ≤ Real.logb 2 target := Int.floor_le _
  have hlog_lt : Real.logb 2 target < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have h2k_hi : (2 : ℝ) ^ k ≤ target := by
    have h1 : (2 : ℝ) ^ (k : ℝ) ≤ target :=
      (Real.le_logb_iff_rpow_le (by norm_num) htarget_pos).1 hlog_le
    rwa [Real.rpow_intCast] at h1
  have h2k_lo : target / 2 < (2 : ℝ) ^ k := by
    have h1 : target < (2 : ℝ) ^ ((k : ℝ) + 1) :=
      (Real.logb_lt_iff_lt_rpow (by norm_num) htarget_pos).1 hlog_lt
    rw [Real.rpow_add two_pos, Real.rpow_intCast, Real.rpow_one] at h1
    linarith
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  have hlo_eq : target / 2 = r / (256 * n_r * √n_r) := by dsimp [target]; ring
  set ρ₁ : ℝ := (2 : ℝ) ^ k * √n_r
  have hρ₁_pos : 0 < ρ₁ := mul_pos h2k_pos hsn_pos
  have hρ₁_hi : ρ₁ ≤ r / (128 * n_r) := by
    calc ρ₁ = (2 : ℝ) ^ k * √n_r := rfl
      _ ≤ (r / (128 * n_r * √n_r)) * √n_r := mul_le_mul_of_nonneg_right h2k_hi hsn_pos.le
      _ = r / (128 * n_r) := by field_simp [hsn_pos.ne']
  set r_s : ℝ := r / 32
  have hrs_pos : 0 < r_s := by dsimp [r_s]; linarith
  set r_big : ℝ := r_s + ρ₁
  have hrbig_pos : 0 < r_big := by linarith
  let Q_euc : (Fin (m + 1) → ℤ) → Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    fun j ↦ WithLp.ofLp ⁻¹' dyadicCube k j
  let box : Finset (Fin (m + 1) → ℤ) :=
    Fintype.piFinset fun i ↦
      Finset.Icc ⌊(c_r i - r_s) / (2 : ℝ) ^ k⌋ ⌊(c_r i + r_s) / (2 : ℝ) ^ k⌋
  let F : Finset (Fin (m + 1) → ℤ) := box.filter fun j ↦ (ball c_r r_s ∩ Q_euc j).Nonempty
  have hmem_F : ∀ x ∈ ball c_r r_s, dyadicIndex k x.ofLp ∈ F := fun x hx ↦ by
    refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i ↦ Finset.mem_Icc.2 ⟨?_, ?_⟩, ?_⟩
    · rw [dyadicIndex_apply]
      have hd : |x i - c_r i| ≤ r_s := by
        calc |x i - c_r i| = ‖(x - c_r) i‖ := by simp
          _ ≤ ‖x - c_r‖ := PiLp.norm_apply_le (x - c_r) i
          _ = dist x c_r := (dist_eq_norm x c_r).symm
          _ ≤ r_s := (mem_ball.1 hx).le
      exact Int.floor_mono (div_le_div_of_nonneg_right (by linarith [(abs_le.1 hd).1]) h2k_pos.le)
    · rw [dyadicIndex_apply]
      have hd : |x i - c_r i| ≤ r_s := by
        calc |x i - c_r i| = ‖(x - c_r) i‖ := by simp
          _ ≤ ‖x - c_r‖ := PiLp.norm_apply_le (x - c_r) i
          _ = dist x c_r := (dist_eq_norm x c_r).symm
          _ ≤ r_s := (mem_ball.1 hx).le
      exact Int.floor_mono (div_le_div_of_nonneg_right (by linarith [(abs_le.1 hd).2]) h2k_pos.le)
    · exact ⟨x, hx, mem_dyadicCube_dyadicIndex k x.ofLp⟩
  have hF_ne : F.Nonempty := ⟨dyadicIndex k c_r.ofLp, hmem_F c_r (mem_ball_self hrs_pos)⟩
  have hcov : ball c_r r_s ⊆ ⋃ j ∈ F, Q_euc j := fun x hx ↦
    mem_iUnion₂.2 ⟨dyadicIndex k x.ofLp, hmem_F x hx, mem_dyadicCube_dyadicIndex k x.ofLp⟩
  have hQ_sub_big : ∀ j ∈ F, Q_euc j ⊆ ball c_r r_big := fun j hj y hy ↦ by
    obtain ⟨x, hxb, hxQ⟩ := (Finset.mem_filter.1 hj).2
    have hd : dist y x < ρ₁ := by
      have h := dist_toLp_lt_of_mem_dyadicCube hy hxQ
      simpa [ρ₁, n_r, Fintype.card_fin] using h
    rw [mem_ball]
    calc dist y c_r ≤ dist y x + dist x c_r := dist_triangle y x c_r
      _ < ρ₁ + r_s := add_lt_add hd (mem_ball.1 hxb)
      _ = r_big := by ring
  have hQ_meas : ∀ j : Fin (m + 1) → ℤ, MeasurableSet (Q_euc j) := fun j ↦
    (measurableSet_dyadicCube k j).preimage (PiLp.continuous_ofLp 2 _).measurable
  have hQ_disj : Set.PairwiseDisjoint (F : Set (Fin (m + 1) → ℤ)) Q_euc := fun j₁ _ j₂ _ hne ↦
    (disjoint_dyadicCube.2 hne).preimage WithLp.ofLp
  have hsum_Q_le : ∑ j ∈ F, volume (Q_euc j) ≤ volume (ball c_r r_big) := by
    rw [← measure_biUnion_finset hQ_disj (fun j _ ↦ hQ_meas j)]
    exact measure_mono (iUnion₂_subset hQ_sub_big)
  have hratio : volume (ball c_r r_big) ≤
      ENNReal.ofReal (4 / 3 : ℝ) * volume (ball c_r r_s) := by
    rw [volume_ball_ratio c_r hrs_pos hrbig_pos.le]
    gcongr
    have hdiv : r_big / r_s ≤ 1 + 1 / (4 * n_r) := by
      have h1 : ρ₁ / r_s ≤ 1 / (4 * n_r) := by
        calc ρ₁ / r_s ≤ (r / (128 * n_r)) / (r / 32) :=
              div_le_div_of_nonneg_right hρ₁_hi hrs_pos.le
          _ = 1 / (4 * n_r) := by field_simp [hr.ne', hn_pos.ne']; ring
      have h2 : r_big / r_s = 1 + ρ₁ / r_s := by
        dsimp [r_big]; rw [add_div, div_self hrs_pos.ne']
      linarith
    exact (pow_le_pow_left₀ (by positivity) hdiv _).trans
      (one_add_div_four_pow_le_four_thirds m)
  -- Suppose for contradiction every `j ∈ F` has `volume (A ∩ Q_euc j) < (3/8) volume (Q_euc j)`.
  by_contra hnone
  push Not at hnone
  have hQ_fin : ∀ j : Fin (m + 1) → ℤ, volume (Q_euc j) ≠ ∞ := fun j ↦ by
    rw [show volume (Q_euc j) = volume (dyadicCube k j) from
      (PiLp.volume_preserving_ofLp (Fin (m + 1))).measure_preimage
        (measurableSet_dyadicCube k j).nullMeasurableSet]
    exact volume_dyadicCube_ne_top k j
  have hBs_pos : 0 < volume (ball c_r r_s) := measure_ball_pos volume c_r hrs_pos
  have hBs_fin : volume (ball c_r r_s) ≠ ∞ := measure_ball_lt_top.ne
  have hBbig_fin : volume (ball c_r r_big) ≠ ∞ := measure_ball_lt_top.ne
  have hlt_j : ∀ j ∈ F,
      (volume (A ∩ Q_euc j)).toReal < (3 / 8 : ℝ) * (volume (Q_euc j)).toReal := fun j hj ↦ by
    have hj_ne := (Finset.mem_filter.1 hj).2
    have hlt := hnone k j (by rwa [← hlo_eq]) h2k_hi hj_ne
    have hfin_lhs : volume (A ∩ Q_euc j) ≠ ∞ :=
      ne_top_of_le_ne_top (hQ_fin j) (measure_mono inter_subset_right)
    have hfin_rhs : ENNReal.ofReal (3 / 8 : ℝ) * volume (Q_euc j) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hQ_fin j)
    have hlt_r := (ENNReal.toReal_lt_toReal hfin_lhs hfin_rhs).2 hlt
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hlt_r
  have hsum_strict : ∑ j ∈ F, (volume (A ∩ Q_euc j)).toReal <
      ∑ j ∈ F, (3 / 8 : ℝ) * (volume (Q_euc j)).toReal :=
    Finset.sum_lt_sum_of_nonempty hF_ne hlt_j
  have hcov_A : A ∩ ball c_r r_s ⊆ ⋃ j ∈ F, (A ∩ Q_euc j) := fun x ⟨hxA, hxb⟩ ↦ by
    obtain ⟨j, hjF, hjQ⟩ := mem_iUnion₂.1 (hcov hxb)
    exact mem_iUnion₂.2 ⟨j, hjF, hxA, hjQ⟩
  have hsub_vol : volume (A ∩ ball c_r r_s) ≤ ∑ j ∈ F, volume (A ∩ Q_euc j) :=
    (measure_mono hcov_A).trans (measure_biUnion_finset_le F _)
  have hAB_fin : volume (A ∩ ball c_r r_s) ≠ ∞ :=
    ne_top_of_le_ne_top hBs_fin (measure_mono inter_subset_right)
  have hsum_A_fin : ∑ j ∈ F, volume (A ∩ Q_euc j) ≠ ∞ :=
    ENNReal.sum_lt_top.2 (fun j _ ↦
      (lt_of_le_of_lt (measure_mono inter_subset_right) (hQ_fin j).lt_top)) |>.ne
  have hsum_Q_fin : ∑ j ∈ F, volume (Q_euc j) ≠ ∞ :=
    (ENNReal.sum_lt_top.2 fun j _ ↦ (hQ_fin j).lt_top).ne
  have hlhs_r : (1 / 2 : ℝ) * (volume (ball c_r r_s)).toReal ≤
      (volume (A ∩ ball c_r r_s)).toReal := by
    have h := (ENNReal.toReal_le_toReal
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBs_fin) hAB_fin).2 hA
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at h
  have hsub_r : (volume (A ∩ ball c_r r_s)).toReal ≤
      ∑ j ∈ F, (volume (A ∩ Q_euc j)).toReal := by
    have h := (ENNReal.toReal_le_toReal hAB_fin hsum_A_fin).2 hsub_vol
    rwa [ENNReal.toReal_sum fun j _ ↦
      ne_top_of_le_ne_top (hQ_fin j) (measure_mono inter_subset_right)] at h
  have hrhs_r : ∑ j ∈ F, (volume (Q_euc j)).toReal ≤
      (4 / 3 : ℝ) * (volume (ball c_r r_s)).toReal := by
    have h1 := (ENNReal.toReal_le_toReal hsum_Q_fin hBbig_fin).2 hsum_Q_le
    rw [ENNReal.toReal_sum fun j _ ↦ hQ_fin j] at h1
    have h2 := (ENNReal.toReal_le_toReal hBbig_fin
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBs_fin)).2 hratio
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at h2
    exact h1.trans h2
  have hchain : (1 / 2 : ℝ) * (volume (ball c_r r_s)).toReal <
      (1 / 2 : ℝ) * (volume (ball c_r r_s)).toReal := by
    calc (1 / 2 : ℝ) * (volume (ball c_r r_s)).toReal
        ≤ (volume (A ∩ ball c_r r_s)).toReal := hlhs_r
      _ ≤ ∑ j ∈ F, (volume (A ∩ Q_euc j)).toReal := hsub_r
      _ < ∑ j ∈ F, (3 / 8 : ℝ) * (volume (Q_euc j)).toReal := hsum_strict
      _ = (3 / 8 : ℝ) * ∑ j ∈ F, (volume (Q_euc j)).toReal := (Finset.mul_sum _ _ _).symm
      _ ≤ (3 / 8 : ℝ) * ((4 / 3 : ℝ) * (volume (ball c_r r_s)).toReal) :=
            mul_le_mul_of_nonneg_left hrhs_r (by norm_num)
      _ = (1 / 2 : ℝ) * (volume (ball c_r r_s)).toReal := by ring
  exact lt_irrefl _ hchain

/-- Elementary convexity / MVT lower bound for `t ↦ t ^ (-β)` on `(0, ∞)`: for `0 < a ≤ b` and
`β > 0`, `β * b ^ (-β - 1) * (b - a) ≤ a ^ (-β) - b ^ (-β)`. -/
theorem rpow_neg_sub_ge_deriv {β a b : ℝ} (hβ : 0 < β) (ha : 0 < a) (hab : a ≤ b) :
    β * b ^ (-β - 1) * (b - a) ≤ a ^ (-β) - b ^ (-β) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (-β)) (Icc a b) := fun t ht ↦
    (Real.continuousAt_rpow_const t (-β) (Or.inl (lt_of_lt_of_le ha ht.1).ne')).continuousWithinAt
  have hdiff : ∀ t ∈ Ioo a b, HasDerivAt (fun s : ℝ ↦ s ^ (-β)) (-β * t ^ (-β - 1)) t :=
    fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (ha.trans ht.1).ne')
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (-β))
    (fun t ↦ -β * t ^ (-β - 1)) hlt hcont hdiff
  have hba : 0 < b - a := sub_pos.2 hlt
  have heq : a ^ (-β) - b ^ (-β) = β * c ^ (-β - 1) * (b - a) := by
    have h1 := (eq_div_iff hba.ne').1 hslope
    linarith
  rw [heq]
  have hc_pos : 0 < c := ha.trans hc.1
  have hpow : b ^ (-β - 1) ≤ c ^ (-β - 1) :=
    Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hβ.le) hba.le

/-- The principal elliptic operator applied to `y ↦ ‖y - c‖ ^ 2` equals `2 * A.trace`. -/
private lemma sum_mul_fderiv_fderiv_norm_sq_sub {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (c x : EuclideanSpace ℝ (Fin (m + 1))) :
    ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      A i j * fderiv ℝ (fderiv ℝ fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖y - c‖ ^ 2) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = 2 * A.trace := by
  have hD2id : fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ y)) x = 0 := by
    have h1 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ y) =
        fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 1))) :=
      funext fun _ ↦ fderiv_fun_id
    rw [h1]
    exact (hasFDerivAt_const _ x).fderiv
  have hhes : ∀ i j : Fin (m + 1),
      fderiv ℝ (fderiv ℝ fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖y - c‖ ^ 2) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        if i = j then 2 else 0 := fun i j ↦ by
    rw [fderiv_fderiv_norm_sq_sub_comp_apply (i := fun y ↦ y) contDiffAt_id, hD2id]
    simp only [fderiv_fun_id, ContinuousLinearMap.id_apply, zero_apply, inner_zero_right, add_zero,
      EuclideanSpace.inner_single_right, PiLp.single_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  simp_rw [hhes]
  calc ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), A i j * (if i = j then (2 : ℝ) else 0)
      = ∑ i : Fin (m + 1), A i i * 2 := Finset.sum_congr rfl fun i _ ↦ by simp
    _ = 2 * A.trace := by
          rw [Matrix.trace, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.diag_apply, mul_comm]

/-- Trace bounds from `UniformlyEllipticOn`: `(m + 1) * lam ≤ (a x).trace ≤ (m + 1) * Lam`. -/
private lemma trace_bounds_of_uniformlyEllipticOn {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {lam Lam : ℝ} (ha : UniformlyEllipticOn U a lam Lam) {x : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : x ∈ U) :
    ((m + 1 : ℕ) : ℝ) * lam ≤ (a x).trace ∧ (a x).trace ≤ ((m + 1 : ℕ) : ℝ) * Lam := by
  have hdiag : ∀ i : Fin (m + 1),
      (a x).toQuadraticForm' (EuclideanSpace.single i (1 : ℝ)).ofLp = a x i i := fun i ↦ by
    simp only [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, PiLp.single_apply]
    simp [Finset.sum_ite_eq']
  have hnorm : ∀ i : Fin (m + 1), ‖(EuclideanSpace.single i (1 : ℝ) :
      EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := fun i ↦ by
    simp [PiLp.norm_single]
  constructor
  · have hlo : ∀ i : Fin (m + 1), lam ≤ a x i i := fun i ↦ by
      have h := ha.lower_bound hx (EuclideanSpace.single i 1)
      rw [hdiag i, hnorm i, one_pow, mul_one] at h
      exact h
    calc ((m + 1 : ℕ) : ℝ) * lam = ∑ _i : Fin (m + 1), lam := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin (m + 1), a x i i := Finset.sum_le_sum fun i _ ↦ hlo i
      _ = (a x).trace := rfl
  · have hhi : ∀ i : Fin (m + 1), a x i i ≤ Lam := fun i ↦ by
      have h := ha.upper_bound hx (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)
      have hq : (EuclideanSpace.single i (1 : ℝ)).ofLp ⬝ᵥ
          a x *ᵥ (EuclideanSpace.single i (1 : ℝ)).ofLp = a x i i := by
        simpa only [Matrix.toQuadraticForm'_apply] using hdiag i
      rw [hq, hnorm i, mul_one, mul_one] at h
      exact (abs_le.1 h).2
    calc (a x).trace = ∑ i : Fin (m + 1), a x i i := rfl
      _ ≤ ∑ _i : Fin (m + 1), Lam := Finset.sum_le_sum fun i _ ↦ hhi i
      _ = ((m + 1 : ℕ) : ℝ) * Lam := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The frontier of an annulus `closedBall c R \ ball c ρ` (`0 < ρ < R`) lies in the union of
the two bounding spheres `sphere c R ∪ sphere c ρ`. -/
private lemma frontier_annulus_subset {m : ℕ} (c : EuclideanSpace ℝ (Fin (m + 1)))
    {ρ R : ℝ} :
    frontier (closedBall c R \ ball c ρ) ⊆ sphere c R ∪ sphere c ρ := by
  intro x hx
  have hcl : IsClosed (closedBall c R \ ball c ρ) := isClosed_closedBall.sdiff isOpen_ball
  rw [hcl.frontier_eq] at hx
  rcases hx with ⟨⟨hxR, hxρ⟩, hxnotint⟩
  rw [mem_closedBall] at hxR
  rw [mem_ball, not_lt] at hxρ
  have hopen : IsOpen (ball c R \ closedBall c ρ) := isOpen_ball.sdiff isClosed_closedBall
  have hsub : ball c R \ closedBall c ρ ⊆ closedBall c R \ ball c ρ :=
    fun y ⟨h1, h2⟩ ↦ ⟨ball_subset_closedBall h1, fun h ↦ h2 (ball_subset_closedBall h)⟩
  have hnot : ¬ (dist x c < R ∧ ρ < dist x c) := by
    rintro ⟨h1, h2⟩
    exact hxnotint (mem_interior.2 ⟨ball c R \ closedBall c ρ, hsub, hopen, h1, not_le.2 h2⟩)
  rcases eq_or_lt_of_le hxR with hR | hltR
  · exact Or.inl (mem_sphere.2 hR)
  · rcases eq_or_lt_of_le hxρ with hρ | hltρ
    · exact Or.inr (mem_sphere.2 hρ.symm)
    · exact absurd ⟨hltR, hltρ⟩ hnot

/-- The interior of an annulus `closedBall c R \ ball c ρ` is contained in
`ball c R \ closedBall c ρ` when `0 < ρ`. -/
private lemma interior_annulus_subset {m : ℕ} (c : EuclideanSpace ℝ (Fin (m + 1)))
    {ρ R : ℝ} (hρ : 0 < ρ) :
    interior (closedBall c R \ ball c ρ) ⊆ ball c R \ closedBall c ρ := by
  intro x hx
  have h1 : x ∈ interior (closedBall c R) :=
    interior_mono sdiff_subset hx
  have h2 : x ∈ interior (ball c ρ)ᶜ :=
    interior_mono (fun y (hy : y ∈ closedBall c R \ ball c ρ) ↦ hy.2) hx
  refine ⟨?_, ?_⟩
  · by_contra hnot
    have hxcl : x ∈ closedBall c R := interior_subset h1
    have heq : dist x c = R := le_antisymm (mem_closedBall.1 hxcl) (not_lt.1 hnot)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x h1
    by_cases hR0 : R = 0
    · have hxc : x = c := dist_eq_zero.1 (heq.trans hR0)
      subst hxc
      let v : EuclideanSpace ℝ (Fin (m + 1)) := (δ / 2) • EuclideanSpace.single 0 1
      have hv : x + v ∈ ball x δ := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
          (by linarith), PiLp.norm_single, norm_one, mul_one]; linarith
      have hin : x + v ∈ closedBall x R := interior_subset (hball hv)
      rw [hR0, mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
        (by linarith), PiLp.norm_single, norm_one, mul_one] at hin
      linarith
    · have hRpos : 0 < R := lt_of_le_of_ne (heq ▸ dist_nonneg) (Ne.symm hR0)
      let t : ℝ := δ / (2 * R)
      have ht : 0 < t := by positivity
      let y : EuclideanSpace ℝ (Fin (m + 1)) := x + t • (x - c)
      have hy_dist : dist y x < δ := by
        rw [dist_eq_norm, show y - x = t • (x - c) by dsimp [y]; abel, norm_smul,
          Real.norm_of_nonneg ht.le, ← dist_eq_norm, heq]
        dsimp [t]; field_simp [hRpos.ne']; linarith
      have hin : y ∈ closedBall c R := interior_subset (hball (mem_ball.2 hy_dist))
      have hyc : dist y c = (1 + t) * R := by
        rw [dist_eq_norm, show y - c = (1 + t) • (x - c) by dsimp [y]; module, norm_smul,
          Real.norm_of_nonneg (by linarith), ← dist_eq_norm, heq]
      have : (1 + t) * R ≤ R := by rw [← hyc]; exact mem_closedBall.1 hin
      nlinarith
  · rw [mem_closedBall, not_le]
    have hxc : x ∈ (ball c ρ)ᶜ := interior_subset h2
    rw [mem_compl_iff, mem_ball, not_lt] at hxc
    by_contra hnot
    have heq : dist x c = ρ := le_antisymm (not_lt.1 hnot) hxc
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x h2
    let t : ℝ := min (1 / 2) (δ / (2 * ρ))
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let y : EuclideanSpace ℝ (Fin (m + 1)) := x - t • (x - c)
    have hy_dist : dist y x < δ := by
      rw [dist_eq_norm, show y - x = -(t • (x - c)) by dsimp [y]; abel, norm_neg, norm_smul,
        Real.norm_of_nonneg ht_pos.le, ← dist_eq_norm, heq]
      have hle : t ≤ δ / (2 * ρ) := min_le_right _ _
      calc t * ρ ≤ (δ / (2 * ρ)) * ρ := mul_le_mul_of_nonneg_right hle hρ.le
        _ = δ / 2 := by field_simp [hρ.ne']
        _ < δ := by linarith
    have hout : y ∉ ball c ρ := interior_subset (hball (mem_ball.2 hy_dist))
    have hyc : dist y c = (1 - t) * ρ := by
      rw [dist_eq_norm, show y - c = (1 - t) • (x - c) by dsimp [y]; module, norm_smul,
        Real.norm_of_nonneg (by linarith), ← dist_eq_norm, heq]
    rw [mem_ball, hyc, not_lt] at hout
    nlinarith

/-- **Radial Krylov–Safonov annulus barrier comparison.** On `K = closedBall c R \ ball c ρ`
(`0 < ρ < R`), if `q` is continuous on `K`, `C²` on `ball c R \ closedBall c ρ`, satisfies
`L q ≤ K_rhs` in `ball c R \ closedBall c ρ`, `q ≥ 0` on `sphere c R`, and `q ≥ m_in` on
`sphere c ρ`, then `q x ≥ m_in * ψ x - Q x` everywhere on `K`, where
`β = max 1 ((m + 1) * Lam / lam)`,
`ψ x = ((‖x - c‖² + ρ²)^(-β) - (R² + ρ²)^(-β)) / ((2 ρ²)^(-β) - (R² + ρ²)^(-β))`,
and `Q x = (K_rhs / (2 * lam)) * (R² - ‖x - c‖²)`. -/
theorem barrier_rpow_pde_annulus {m : ℕ}
    (c : EuclideanSpace ℝ (Fin (m + 1))) {ρ R lam Lam K_rhs m_in : ℝ}
    (hρ : 0 < ρ) (hρR : ρ < R) (hlam : 0 < lam)
    (hK : 0 ≤ K_rhs) (hmin : 0 ≤ m_in)
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {q : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (ha : UniformlyEllipticOn (ball c R \ closedBall c ρ) a lam Lam)
    (hcont : ContinuousOn q (closedBall c R \ ball c ρ))
    (hcd : ContDiffOn ℝ 2 q (ball c R \ closedBall c ρ))
    (hsuper : ∀ x ∈ ball c R \ closedBall c ρ,
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        a x i j * fderiv ℝ (fderiv ℝ q) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ K_rhs)
    (hbdry_R : ∀ x ∈ sphere c R, 0 ≤ q x)
    (hbdry_ρ : ∀ x ∈ sphere c ρ, m_in ≤ q x) :
    let β : ℝ := max 1 (((m + 1 : ℕ) : ℝ) * Lam / lam)
    let denom : ℝ := (2 * ρ ^ 2) ^ (-β) - (R ^ 2 + ρ ^ 2) ^ (-β)
    ∀ x ∈ closedBall c R \ ball c ρ,
      m_in * (((‖x - c‖ ^ 2 + ρ ^ 2) ^ (-β) - (R ^ 2 + ρ ^ 2) ^ (-β)) / denom) -
        (K_rhs / (2 * lam)) * (R ^ 2 - ‖x - c‖ ^ 2) ≤ q x := by
  intro β denom
  have hβ_ge1 : 1 ≤ β := le_max_left _ _
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ_ge1
  have h2ρ_lt : 2 * ρ ^ 2 < R ^ 2 + ρ ^ 2 := by nlinarith
  have hdenom_pos : 0 < denom := by
    dsimp [denom]
    have hlt : (R ^ 2 + ρ ^ 2) ^ (-β) < (2 * ρ ^ 2) ^ (-β) :=
      Real.rpow_lt_rpow_of_neg (by positivity) h2ρ_lt (neg_lt_zero.2 hβ_pos)
    linarith
  let Kset : Set (EuclideanSpace ℝ (Fin (m + 1))) := closedBall c R \ ball c ρ
  have hK_cpt : IsCompact Kset := (isCompact_closedBall c R).diff isOpen_ball
  let g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y ↦ (1 * ‖y - c‖ ^ 2 + ρ ^ 2) ^ (-β)
  let ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun y ↦ (g y - (R ^ 2 + ρ ^ 2) ^ (-β)) / denom
  let Q : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun y ↦ (K_rhs / (2 * lam)) * (R ^ 2 - ‖y - c‖ ^ 2)
  let f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y ↦ q y - m_in * ψ y + Q y
  have hψ_cd : ∀ y : EuclideanSpace ℝ (Fin (m + 1)), ContDiffAt ℝ 2 ψ y := fun y ↦ by
    have hg : ContDiffAt ℝ 2 g y :=
      contDiffAt_rpow_mul_norm_sq_sub_add zero_le_one (sq_pos_of_pos hρ) β
    exact (hg.sub contDiffAt_const).div_const denom
  have hQ_cd : ∀ y : EuclideanSpace ℝ (Fin (m + 1)), ContDiffAt ℝ 2 Q y := fun y ↦
    contDiffAt_const.mul (contDiffAt_const.sub ((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ))
  have hf_cont : ContinuousOn f Kset := by
    have hψ_cont : Continuous ψ := continuous_iff_continuousAt.2 fun y ↦ (hψ_cd y).continuousAt
    have hQ_cont : Continuous Q := continuous_iff_continuousAt.2 fun y ↦ (hQ_cd y).continuousAt
    exact (hcont.sub (continuousOn_const.mul hψ_cont.continuousOn)).add hQ_cont.continuousOn
  have hopen_ann : IsOpen (ball c R \ closedBall c ρ) := isOpen_ball.sdiff isClosed_closedBall
  have hf_cd : ∀ ⦃y⦄, y ∈ interior Kset → ContDiffAt ℝ 2 f y := fun y hy ↦ by
    have hy' : y ∈ ball c R \ closedBall c ρ := interior_annulus_subset c hρ hy
    have hq_at : ContDiffAt ℝ 2 q y := hcd.contDiffAt (hopen_ann.mem_nhds hy')
    exact (hq_at.sub (contDiffAt_const.mul (hψ_cd y))).add (hQ_cd y)
  have hf_super : ∀ ⦃y⦄, y ∈ interior Kset →
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        a y i j * fderiv ℝ (fderiv ℝ f) y
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ f y 0 ≤ (0 : ℝ) * f y := fun y hy ↦ by
    rw [map_zero, add_zero, zero_mul]
    have hy' : y ∈ ball c R \ closedBall c ρ := interior_annulus_subset c hρ hy
    have hD2_f : fderiv ℝ (fderiv ℝ f) y =
        fderiv ℝ (fderiv ℝ q) y -
          (m_in / denom) • fderiv ℝ (fderiv ℝ g) y -
          (K_rhs / (2 * lam)) •
            fderiv ℝ (fderiv ℝ fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖z - c‖ ^ 2) y := by
      have hnsq_cd : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖z - c‖ ^ 2) :=
        (contDiff_id.sub contDiff_const).norm_sq ℝ
      have hcdg : ContDiff ℝ 2 g := contDiff_iff_contDiffAt.2 fun z ↦
        contDiffAt_rpow_mul_norm_sq_sub_add zero_le_one (sq_pos_of_pos hρ) β
      have h1 : fderiv ℝ f =ᶠ[𝓝 y] fun z ↦
          fderiv ℝ q z - (m_in / denom) • fderiv ℝ g z -
            (K_rhs / (2 * lam)) • fderiv ℝ (fun t ↦ ‖t - c‖ ^ 2) z := by
        filter_upwards [hopen_ann.mem_nhds hy'] with z hz
        have hqz : DifferentiableAt ℝ q z :=
          (hcd.contDiffAt (hopen_ann.mem_nhds hz)).differentiableAt two_ne_zero
        have hgz : DifferentiableAt ℝ g z :=
          (hcdg.contDiffAt (x := z)).differentiableAt two_ne_zero
        have hnz : DifferentiableAt ℝ (fun t : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖t - c‖ ^ 2) z :=
          hnsq_cd.contDiffAt.differentiableAt two_ne_zero
        have hf_rw : f = fun t ↦ (q t - ((m_in / denom) * g t -
            (m_in / denom) * (R ^ 2 + ρ ^ 2) ^ (-β))) +
            ((K_rhs / (2 * lam)) * R ^ 2 - (K_rhs / (2 * lam)) * ‖t - c‖ ^ 2) := by
          ext t; dsimp [f, ψ, Q]; ring
        rw [hf_rw]
        have hd1 : HasFDerivAt (fun t ↦ (m_in / denom) * g t -
            (m_in / denom) * (R ^ 2 + ρ ^ 2) ^ (-β)) ((m_in / denom) • fderiv ℝ g z) z :=
          (hgz.hasFDerivAt.const_mul (m_in / denom)).sub_const _
        have hd2 : HasFDerivAt (fun t ↦ (K_rhs / (2 * lam)) * R ^ 2 -
            (K_rhs / (2 * lam)) * ‖t - c‖ ^ 2)
            (-((K_rhs / (2 * lam)) • fderiv ℝ (fun t ↦ ‖t - c‖ ^ 2) z)) z := by
          simpa using (hnz.hasFDerivAt.const_mul (K_rhs / (2 * lam))).const_sub _
        have hd := (hqz.hasFDerivAt.fun_sub hd1).fun_add hd2
        rw [hd.fderiv, ← sub_eq_add_neg]
      rw [h1.fderiv_eq (𝕜 := ℝ)]
      have hq2 : DifferentiableAt ℝ (fderiv ℝ q) y :=
        ((hcd.fderiv_of_isOpen (m := 1) hopen_ann (by norm_num)).contDiffAt
          (hopen_ann.mem_nhds hy')).differentiableAt one_ne_zero
      have hg2 : DifferentiableAt ℝ (fderiv ℝ g) y :=
        (hcdg.fderiv_right (m := 1) (by norm_num)).contDiffAt.differentiableAt one_ne_zero
      have hn2 : DifferentiableAt ℝ
          (fderiv ℝ (fun t : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖t - c‖ ^ 2)) y :=
        (hnsq_cd.fderiv_right (m := 1) (by norm_num)).contDiffAt.differentiableAt one_ne_zero
      exact ((hq2.hasFDerivAt.sub (hg2.hasFDerivAt.const_smul (m_in / denom))).sub
        (hn2.hasFDerivAt.const_smul (K_rhs / (2 * lam)))).fderiv
    have hsplit : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        a y i j * fderiv ℝ (fderiv ℝ f) y
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        (∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ q) y
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) -
        (m_in / denom) * (∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ g) y
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) -
        (K_rhs / (2 * lam)) * (∑ i, ∑ j, a y i j *
          fderiv ℝ (fderiv ℝ fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖z - c‖ ^ 2) y
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
      rw [hD2_f]
      simp only [sub_apply, smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
      congr 1
      · congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit]
    have htr := trace_bounds_of_uniformlyEllipticOn ha hy'
    have hLg : 0 ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        a y i j * fderiv ℝ (fderiv ℝ g) y
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      have htr_le : (a y).trace ≤ (β + 1) * lam := by
        have hβ_ge : ((m + 1 : ℕ) : ℝ) * Lam / lam ≤ β := le_max_right _ _
        have h1 : ((m + 1 : ℕ) : ℝ) * Lam ≤ β * lam := (div_le_iff₀ hlam).1 hβ_ge
        linarith [htr.2]
      have hρ_le : ρ ^ 2 ≤ 1 * ‖y - c‖ ^ 2 := by
        rw [one_mul]
        have hyρ : ρ < dist y c := not_le.1 (mt mem_closedBall.2 hy'.2)
        rw [dist_eq_norm] at hyρ
        exact sq_le_sq' (by linarith) hyρ.le
      exact sum_mul_fderiv_fderiv_rpow_mul_norm_sq_sub_add_nonneg zero_le_one (sq_pos_of_pos hρ)
        hβ_pos.le hlam.le (ha.lower_bound hy') htr_le hρ_le
    have hLn := sum_mul_fderiv_fderiv_norm_sq_sub (a y) c y
    have htr_ge_lam : lam ≤ (a y).trace := by
      have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      nlinarith [htr.1]
    have hLq : ∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ q) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ K_rhs := hsuper y hy'
    have hterm1 : 0 ≤ (m_in / denom) * ∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ g) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
      mul_nonneg (div_nonneg hmin hdenom_pos.le) hLg
    have hterm2 : K_rhs ≤ (K_rhs / (2 * lam)) * (2 * (a y).trace) := by
      have heq : (K_rhs / (2 * lam)) * (2 * (a y).trace) = K_rhs * ((a y).trace / lam) := by
        field_simp [hlam.ne']
      rw [heq]
      have h1 : 1 ≤ (a y).trace / lam := (one_le_div hlam).2 htr_ge_lam
      nlinarith
    rw [hLn]
    linarith
  have hf_bdry : ∀ ⦃y⦄, y ∈ frontier Kset → (0 : ℝ) ≤ f y := fun y hy ↦ by
    rcases frontier_annulus_subset c hy with hyR | hyρ
    · have hnorm : ‖y - c‖ = R := by rw [← dist_eq_norm]; exact mem_sphere.1 hyR
      have hψ0 : ψ y = 0 := by dsimp [ψ, g]; rw [hnorm, one_mul, sub_self, zero_div]
      have hQ0 : Q y = 0 := by dsimp [Q]; rw [hnorm, sub_self, mul_zero]
      dsimp [f]; rw [hψ0, hQ0]; linarith [hbdry_R y hyR]
    · have hnorm : ‖y - c‖ = ρ := by rw [← dist_eq_norm]; exact mem_sphere.1 hyρ
      have hψ1 : ψ y = 1 := by
        dsimp [ψ, g, denom]
        rw [hnorm, one_mul, show ρ ^ 2 + ρ ^ 2 = 2 * ρ ^ 2 by ring]
        exact div_self hdenom_pos.ne'
      have hQnn : 0 ≤ Q y := by
        dsimp [Q]; rw [hnorm]
        exact mul_nonneg (by positivity) (sub_nonneg.2 (sq_le_sq' (by linarith) hρR.le))
      dsimp [f]; rw [hψ1, mul_one]; linarith [hbdry_ρ y hyρ]
  have hge := ge_of_sum_mul_fderiv_fderiv_add_fderiv_le_mul_ge_frontier
    (b := fun _ ↦ 0) (c := fun _ ↦ 0) (β := 0) (m := 0) hK_cpt hlam
    (fun y hy ↦ ha.lower_bound (interior_annulus_subset c hρ hy))
    (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) le_rfl hf_cont hf_cd hf_super hf_bdry
  intro x hx
  have h := hge hx
  dsimp [f, ψ, g, Q] at h
  rw [one_mul] at h
  linarith

end Helpers

end TauCeti.PDE

end

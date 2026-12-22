/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.AnalyticBesov.QuadWeightHerglotz
public import Mathlib.Analysis.Complex.Basic

import PaperLib.Analysis.Complex.BlochCarleson.DyadicHerglotz
import PaperLib.Analysis.Complex.BlochCarleson.KahaneMartingale
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Boundary Square-Root Decay for 4-Adic Weight Herglotz Functions

Proves the boundary $\sqrt{\mathrm{Re}\, H_\delta}$ decay lemma
(`Complex.tendsto_integral_sqrt_re_weightHerglotz`): for every $0 < \delta < 1$,
$$\int_0^1 \sqrt{\mathrm{Re}\, H_\delta\bigl((1 - 4^{-(m+1)}) e^{2\pi i\varphi}\bigr)}
  \,d\varphi \longrightarrow 0 \quad (m \to \infty).$$

## Main declarations

* `Complex.tendsto_integral_sqrt_re_weightHerglotz`: boundary $\sqrt{\mathrm{Re}\, H_\delta}$
  convergence to $0$ along $r_m = 1 - 4^{-(m+1)}$.

## References

* Anton Baranov, Michael Hartz, Ilgiz Kayumov, Rachid Zarouf, *Analytic capacities in Besov
  spaces*, arXiv:2401.00235 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Complex

open Filter Finset MeasureTheory Metric Set Topology
open scoped Real

section BoundarySqrtIntegral

private lemma sq_intervalIntegral_le_of_nonneg {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf_int : IntervalIntegrable f volume a b)
    (hf2_int : IntervalIntegrable (fun x ↦ f x ^ 2) volume a b) :
    (∫ x in a..b, f x) ^ 2 ≤ (b - a) * ∫ x in a..b, f x ^ 2 := by
  by_cases heq : a = b
  · subst heq; simp
  · have hlt : a < b := lt_of_le_of_ne hab heq
    set c : ℝ := (∫ x in a..b, f x) / (b - a)
    have hnonneg : 0 ≤ ∫ x in a..b, (f x - c) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun x _ ↦ sq_nonneg _
    have hexpand : (fun x : ℝ ↦ (f x - c) ^ 2) = fun x ↦ (f x ^ 2 - 2 * c * f x) + c ^ 2 := by
      ext x; ring
    rw [hexpand, intervalIntegral.integral_add (hf2_int.sub (hf_int.const_mul (2 * c)))
        intervalIntegrable_const,
      intervalIntegral.integral_sub hf2_int (hf_int.const_mul (2 * c)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hnonneg
    have hquad : 0 ≤ (∫ x in a..b, f x ^ 2) - (∫ x in a..b, f x) ^ 2 / (b - a) := by
      calc 0 ≤ (∫ x in a..b, f x ^ 2) - 2 * c * (∫ x in a..b, f x) + (b - a) * c ^ 2 := hnonneg
        _ = (∫ x in a..b, f x ^ 2) - (∫ x in a..b, f x) ^ 2 / (b - a) := by
            dsimp [c]; field_simp [(sub_pos.mpr hlt).ne']; ring
    rw [sub_nonneg, div_le_iff₀ (sub_pos.mpr hlt)] at hquad
    linarith

private lemma distMod1_ge_of_not_mem_collar {n M k q : ℕ} (hnM : n ≤ M) (hM1 : 1 ≤ M)
    (hk : k < 4 ^ n) (hq : q < 4 ^ M)
    (hq_not : q ∉ (Finset.range (4 ^ (M - n) + 2)).image
      fun i ↦ (k * 4 ^ (M - n) + 4 ^ M - 1 + i) % 4 ^ M)
    {θ φ : ℝ} (hθ : θ ∈ Icc ((q : ℝ) / (4 : ℝ) ^ M) (((q + 1 : ℕ) : ℝ) / (4 : ℝ) ^ M))
    (hφ : φ ∈ Icc ((k : ℝ) / (4 : ℝ) ^ n) (((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n)) :
    ∃ s : ℝ, |s| ≤ 1 / 2 ∧ unitCircleTurn (θ - φ) = unitCircleTurn s ∧ (4 : ℝ)⁻¹ ^ M ≤ |s| := by
  set L := 4 ^ (M - n)
  set q₀ := k * L
  have h4M_eq : 4 ^ M = 4 ^ n * L := by
    dsimp [L]; rw [← pow_add, Nat.add_sub_cancel' hnM]
  have h4M_ge4 : 4 ≤ 4 ^ M := by
    calc 4 = 4 ^ 1 := (pow_one 4).symm
      _ ≤ 4 ^ M := Nat.pow_le_pow_right (by omega) hM1
  have hq₀_ub : q₀ + L ≤ 4 ^ M := by
    rw [h4M_eq]; dsimp [q₀]; nlinarith [Nat.succ_le_of_lt hk]
  have hnot_range : ∀ i : ℕ, i < L + 2 → q ≠ (q₀ + 4 ^ M - 1 + i) % 4 ^ M := fun i hi heq ↦
    hq_not (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, heq.symm⟩)
  have hq_out : q + 1 < q₀ ∨ q₀ + L < q := by
    by_contra! h
    rcases h with ⟨h1, h2⟩
    by_cases hq_ge : q₀ ≤ q
    · refine hnot_range (q - q₀ + 1) (by omega) ?_
      rw [show q₀ + 4 ^ M - 1 + (q - q₀ + 1) = q + 4 ^ M by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hq]
    · refine hnot_range 0 (by omega) ?_
      rw [add_zero]
      by_cases hq0 : q₀ = 0
      · exfalso; omega
      · rw [show q₀ + 4 ^ M - 1 = q + 4 ^ M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hq]
  have hwrap : ¬ (q = 0 ∧ q₀ + L = 4 ^ M) ∧ ¬ (q = 4 ^ M - 1 ∧ q₀ = 0) := by
    constructor
    · rintro ⟨hqz, htop⟩
      refine hnot_range (L + 1) (by omega) ?_
      rw [show q₀ + 4 ^ M - 1 + (L + 1) = 4 ^ M * 2 by omega,
        Nat.mul_mod_right, hqz]
    · rintro ⟨hqtop, hqz⟩
      refine hnot_range 0 (Nat.zero_lt_succ _) ?_
      rw [hqz, zero_add, add_zero, Nat.mod_eq_of_lt (by omega), hqtop]
  have h4M_pos : (0 : ℝ) < (4 : ℝ) ^ M := by positivity
  have h4M_inv : (4 : ℝ)⁻¹ ^ M = ((4 : ℝ) ^ M)⁻¹ := inv_pow 4 M
  have hφ_M : φ ∈ Icc ((q₀ : ℝ) / (4 : ℝ) ^ M) (((q₀ + L : ℕ) : ℝ) / (4 : ℝ) ^ M) := by
    have h4M_eq_R : (4 : ℝ) ^ M = (4 : ℝ) ^ n * (L : ℝ) := by exact_mod_cast h4M_eq
    have heq1 : (k : ℝ) / (4 : ℝ) ^ n = (q₀ : ℝ) / (4 : ℝ) ^ M := by
      rw [h4M_eq_R]; dsimp [q₀]; push_cast
      have hL : (0 : ℝ) < L := by positivity
      field_simp [hL.ne']
    have heq2 : ((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n = ((q₀ + L : ℕ) : ℝ) / (4 : ℝ) ^ M := by
      rw [h4M_eq_R]; dsimp [q₀]; push_cast
      have hL : (0 : ℝ) < L := by positivity
      field_simp [hL.ne']
    rwa [heq1, heq2] at hφ
  have hboth : (4 : ℝ)⁻¹ ^ M ≤ |θ - φ| ∧ (4 : ℝ)⁻¹ ^ M ≤ 1 - |θ - φ| := by
    rcases hq_out with hleft | hright
    · have h1 : (4 : ℝ)⁻¹ ^ M ≤ φ - θ := by
        have hnat : q + 1 + 1 ≤ q₀ := by omega
        have hcast : ((q + 1 : ℕ) : ℝ) + 1 ≤ (q₀ : ℝ) := by exact_mod_cast hnat
        have hsub : 1 ≤ (q₀ : ℝ) - ((q + 1 : ℕ) : ℝ) := by linarith
        rw [h4M_inv]
        calc ((4 : ℝ) ^ M)⁻¹ ≤ ((q₀ : ℝ) - ((q + 1 : ℕ) : ℝ)) / (4 : ℝ) ^ M :=
              (one_div _).symm.trans_le (div_le_div_of_nonneg_right hsub h4M_pos.le)
          _ = (q₀ : ℝ) / (4 : ℝ) ^ M - ((q + 1 : ℕ) : ℝ) / (4 : ℝ) ^ M := sub_div _ _ _
          _ ≤ φ - θ := by linarith [hφ_M.1, hθ.2]
      have h2 : φ - θ ≤ 1 - (4 : ℝ)⁻¹ ^ M := by
        have hnot_top : q₀ + L + 1 ≤ q + 4 ^ M := by
          by_contra! hle; exact hwrap.1 ⟨by omega, by omega⟩
        have hnat : q₀ + L + 1 ≤ q + 4 ^ M := hnot_top
        have hcast : ((q₀ + L : ℕ) : ℝ) + 1 ≤ (q : ℝ) + (4 : ℝ) ^ M := by exact_mod_cast hnat
        have hsub : ((q₀ + L : ℕ) : ℝ) - (q : ℝ) ≤ (4 : ℝ) ^ M - 1 := by linarith
        rw [h4M_inv]
        calc φ - θ ≤ ((q₀ + L : ℕ) : ℝ) / (4 : ℝ) ^ M - (q : ℝ) / (4 : ℝ) ^ M := by
              linarith [hφ_M.2, hθ.1]
          _ = (((q₀ + L : ℕ) : ℝ) - (q : ℝ)) / (4 : ℝ) ^ M := (sub_div _ _ _).symm
          _ ≤ ((4 : ℝ) ^ M - 1) / (4 : ℝ) ^ M := div_le_div_of_nonneg_right hsub h4M_pos.le
          _ = 1 - ((4 : ℝ) ^ M)⁻¹ := by field_simp [h4M_pos.ne']
      rw [abs_of_neg (by linarith [show (0 : ℝ) < (4 : ℝ)⁻¹ ^ M by positivity])]
      constructor <;> linarith
    · have h1 : (4 : ℝ)⁻¹ ^ M ≤ θ - φ := by
        have hnat : q₀ + L + 1 ≤ q := by omega
        have hcast : ((q₀ + L : ℕ) : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hnat
        have hsub : 1 ≤ (q : ℝ) - ((q₀ + L : ℕ) : ℝ) := by linarith
        rw [h4M_inv]
        calc ((4 : ℝ) ^ M)⁻¹ ≤ ((q : ℝ) - ((q₀ + L : ℕ) : ℝ)) / (4 : ℝ) ^ M :=
              (one_div _).symm.trans_le (div_le_div_of_nonneg_right hsub h4M_pos.le)
          _ = (q : ℝ) / (4 : ℝ) ^ M - ((q₀ + L : ℕ) : ℝ) / (4 : ℝ) ^ M := sub_div _ _ _
          _ ≤ θ - φ := by linarith [hθ.1, hφ_M.2]
      have h2 : θ - φ ≤ 1 - (4 : ℝ)⁻¹ ^ M := by
        have hnot_top : q + 1 + 1 ≤ q₀ + 4 ^ M := by
          by_contra! hle; exact hwrap.2 ⟨by omega, by omega⟩
        have hcast : ((q + 1 : ℕ) : ℝ) + 1 ≤ (q₀ : ℝ) + (4 : ℝ) ^ M := by exact_mod_cast hnot_top
        have hsub : ((q + 1 : ℕ) : ℝ) - (q₀ : ℝ) ≤ (4 : ℝ) ^ M - 1 := by linarith
        rw [h4M_inv]
        calc θ - φ ≤ ((q + 1 : ℕ) : ℝ) / (4 : ℝ) ^ M - (q₀ : ℝ) / (4 : ℝ) ^ M := by
              linarith [hθ.2, hφ_M.1]
          _ = (((q + 1 : ℕ) : ℝ) - (q₀ : ℝ)) / (4 : ℝ) ^ M := (sub_div _ _ _).symm
          _ ≤ ((4 : ℝ) ^ M - 1) / (4 : ℝ) ^ M := div_le_div_of_nonneg_right hsub h4M_pos.le
          _ = 1 - ((4 : ℝ) ^ M)⁻¹ := by field_simp [h4M_pos.ne']
      rw [abs_of_nonneg (by linarith [show (0 : ℝ) < (4 : ℝ)⁻¹ ^ M by positivity])]
      constructor <;> linarith
  have h4M_inv_pos : (0 : ℝ) < (4 : ℝ)⁻¹ ^ M := by positivity
  by_cases h1 : |θ - φ| ≤ 1 / 2
  · exact ⟨θ - φ, h1, rfl, hboth.1⟩
  · rw [not_le] at h1
    rcases lt_or_gt_of_ne (by intro h0; rw [h0, abs_zero] at h1; norm_num at h1 : θ - φ ≠ 0) with
        hneg | hpos
    · have hval : θ - φ < -1 / 2 := by rw [abs_of_neg hneg] at h1; linarith
      have hlow : -1 + (4 : ℝ)⁻¹ ^ M ≤ θ - φ := by
        have hneg' : |θ - φ| = -(θ - φ) := abs_of_neg hneg
        linarith [hboth.2]
      refine ⟨θ - φ + 1, by rw [abs_le]; constructor <;> linarith,
        (unitCircleTurn_periodic (θ - φ)).symm, ?_⟩
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hval : 1 / 2 < θ - φ := by rw [abs_of_pos hpos] at h1; linarith
      have hup : θ - φ ≤ 1 - (4 : ℝ)⁻¹ ^ M := by
        have hpos' : |θ - φ| = θ - φ := abs_of_pos hpos
        linarith [hboth.2]
      refine ⟨θ - φ - 1, by rw [abs_le]; constructor <;> linarith,
        by simpa [sub_add_cancel] using unitCircleTurn_periodic (θ - φ - 1), ?_⟩
      rw [abs_of_neg (by linarith)]
      linarith

private lemma integral_poissonTurn_sub_le_one {a b r θ : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hb1 : b ≤ 1) (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ φ in a..b, poissonTurn r (θ - φ) ≤ 1 := by
  have hcont_φ : Continuous (fun φ ↦ poissonTurn r (θ - φ)) :=
    (continuous_poissonTurn hr0.le hr1).comp (continuous_const.sub continuous_id)
  have h01 : ∫ φ in (0 : ℝ)..1, poissonTurn r (θ - φ) = 1 := by
    calc ∫ φ in (0 : ℝ)..1, poissonTurn r (θ - φ)
        = ∫ φ in (θ - 1)..θ, poissonTurn r φ := by
          simp [intervalIntegral.integral_comp_sub_left]
      _ = ∫ φ in (0 : ℝ)..1, poissonTurn r φ := by
          have hper' := (poissonTurn_periodic r).intervalIntegral_add_eq (θ - 1) 0
          simpa [show (θ - 1) + 1 = θ by ring] using hper'
      _ = 1 := integral_poissonTurn_eq_one hr0 hr1
  calc ∫ φ in a..b, poissonTurn r (θ - φ)
      ≤ ∫ φ in (0 : ℝ)..1, poissonTurn r (θ - φ) :=
        intervalIntegral.integral_mono_interval ha0 hab hb1
          (Eventually.of_forall fun _ ↦ poissonTurn_nonneg hr0.le hr1 _)
          (hcont_φ.intervalIntegrable _ _)
    _ = 1 := h01

private lemma stage_integral_re_split {δ : ℝ} (n M j k : ℕ) (hMj : M ≤ j) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ φ in ((k : ℝ) / (4 : ℝ) ^ n)..(((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n),
        (dyadicHerglotzStage (quadWeightNode δ) (2 * j) ((r : ℂ) * unitCircleTurn φ)).re =
      ∑ q ∈ Finset.range (4 ^ M), ∑ u ∈ Finset.range (4 ^ (j - M)),
        quadWeightNode δ (2 * j) (4 ^ (j - M) * q + u) *
          ∫ θ in (((4 ^ (j - M) * q + u : ℕ) : ℝ) / (4 : ℝ) ^ j)..
            (((4 ^ (j - M) * q + u + 1 : ℕ) : ℝ) / (4 : ℝ) ^ j),
            ∫ φ in ((k : ℝ) / (4 : ℝ) ^ n)..(((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n),
              poissonTurn r (θ - φ) := by
  set a : ℝ := (k : ℝ) / (4 : ℝ) ^ n
  set b : ℝ := ((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n
  have hab : a ≤ b := by dsimp [a, b]; gcongr; omega
  have hre_eq : ∀ φ : ℝ,
      (dyadicHerglotzStage (quadWeightNode δ) (2 * j) ((r : ℂ) * unitCircleTurn φ)).re =
        ∑ p ∈ Finset.range (4 ^ j), quadWeightNode δ (2 * j) p *
          ∫ θ in ((p : ℝ) / (4 : ℝ) ^ j)..(((p + 1 : ℕ) : ℝ) / (4 : ℝ) ^ j),
            poissonTurn r (θ - φ) := fun φ ↦ by
    have hz := r_mul_unitCircleTurn_mem_ball hr0.le hr1 φ
    rw [dyadicHerglotzStage_def, Complex.re_sum, show 2 ^ (2 * j) = 4 ^ j by rw [pow_mul]; norm_num]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Complex.re_ofReal_mul]; congr 1
    rw [show (2 : ℝ) ^ (2 * j) = (4 : ℝ) ^ j by rw [pow_mul]; norm_num]
    have hre := (Complex.reCLM.intervalIntegral_comp_comm
      ((continuous_herglotzTurn hz).intervalIntegrable (μ := volume)
        ((p : ℝ) / (4 : ℝ) ^ j) (((p + 1 : ℕ) : ℝ) / (4 : ℝ) ^ j))).symm
    simp only [Complex.reCLM_apply] at hre
    rw [hre]
    exact intervalIntegral.integral_congr fun θ _ ↦ re_herglotzTurn_eq_poissonTurn r φ θ
  simp_rw [hre_eq]
  have hcont_p : Continuous (fun x : ℝ × ℝ ↦ poissonTurn r (x.2 - x.1)) :=
    (continuous_poissonTurn hr0.le hr1).comp (continuous_snd.sub continuous_fst)
  have hsum_int : ∀ p ∈ Finset.range (4 ^ j),
      IntervalIntegrable (fun φ ↦ quadWeightNode δ (2 * j) p *
        ∫ θ in ((p : ℝ) / (4 : ℝ) ^ j)..(((p + 1 : ℕ) : ℝ) / (4 : ℝ) ^ j),
          poissonTurn r (θ - φ)) volume a b := fun p _ ↦
    (continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hcont_p _ _)).intervalIntegrable a b
  rw [intervalIntegral.integral_finsetSum hsum_int]
  have hswap : ∀ p ∈ Finset.range (4 ^ j),
      (∫ φ in a..b, quadWeightNode δ (2 * j) p *
        ∫ θ in ((p : ℝ) / (4 : ℝ) ^ j)..(((p + 1 : ℕ) : ℝ) / (4 : ℝ) ^ j),
          poissonTurn r (θ - φ)) =
      quadWeightNode δ (2 * j) p *
        ∫ θ in ((p : ℝ) / (4 : ℝ) ^ j)..(((p + 1 : ℕ) : ℝ) / (4 : ℝ) ^ j),
          ∫ φ in a..b, poissonTurn r (θ - φ) := fun p _ ↦ by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    refine MeasureTheory.intervalIntegral_intervalIntegral_swap ?_
    exact (hcont_p.continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  rw [Finset.sum_congr rfl hswap,
    show 4 ^ j = 4 ^ M * 4 ^ (j - M) by rw [← pow_add, Nat.add_sub_cancel' hMj],
    ← Finset.sum_product']
  refine Finset.sum_bij' (fun p _ ↦ (p / 4 ^ (j - M), p % 4 ^ (j - M)))
    (fun x _ ↦ 4 ^ (j - M) * x.1 + x.2) ?_ ?_ ?_ ?_ ?_
  · intro p hp; rw [Finset.mem_range] at hp
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by linarith)),
      Finset.mem_range.mpr (Nat.mod_lt p (pow_pos (by omega) _))⟩
  · rintro ⟨q, u⟩ hx; rcases Finset.mem_product.mp hx with ⟨hq, hu⟩
    rw [Finset.mem_range] at hq hu ⊢; nlinarith
  · intro p _; dsimp; exact Nat.div_add_mod p _
  · rintro ⟨q, u⟩ hx; rcases Finset.mem_product.mp hx with ⟨_, hu⟩
    rw [Finset.mem_range] at hu
    have h4p : 0 < 4 ^ (j - M) := pow_pos (by omega) _
    ext <;> dsimp
    · rw [Nat.mul_add_div h4p, Nat.div_eq_of_lt hu, add_zero]
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hu]
  · intro p _; dsimp; rw [Nat.div_add_mod]

private lemma stage_block_inner_near_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {M j q : ℕ} (hMj : M ≤ j) (hq : q < 4 ^ M) {a b r : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) (hr0 : 0 < r) (hr1 : r < 1) :
    ∑ u ∈ Finset.range (4 ^ (j - M)), quadWeightNode δ (2 * j) (4 ^ (j - M) * q + u) *
        ∫ θ in (((4 ^ (j - M) * q + u : ℕ) : ℝ) / (4 : ℝ) ^ j)..
          (((4 ^ (j - M) * q + u + 1 : ℕ) : ℝ) / (4 : ℝ) ^ j),
          ∫ φ in a..b, poissonTurn r (θ - φ) ≤
      quadWeightNode δ (2 * M) q * (4 : ℝ)⁻¹ ^ M := by
  have hcont_p : Continuous (Function.uncurry fun θ φ : ℝ ↦ poissonTurn r (θ - φ)) :=
    (continuous_poissonTurn hr0.le hr1).comp (continuous_fst.sub continuous_snd)
  have hterm : ∀ u ∈ Finset.range (4 ^ (j - M)),
      quadWeightNode δ (2 * j) (4 ^ (j - M) * q + u) *
        ∫ θ in (((4 ^ (j - M) * q + u : ℕ) : ℝ) / (4 : ℝ) ^ j)..
          (((4 ^ (j - M) * q + u + 1 : ℕ) : ℝ) / (4 : ℝ) ^ j),
          ∫ φ in a..b, poissonTurn r (θ - φ) ≤
        quadWeightNode δ (2 * j) (4 ^ (j - M) * q + u) * (4 : ℝ)⁻¹ ^ j := fun u _ ↦ by
    set t0 : ℝ := ((4 ^ (j - M) * q + u : ℕ) : ℝ) / (4 : ℝ) ^ j
    set t1 : ℝ := ((4 ^ (j - M) * q + u + 1 : ℕ) : ℝ) / (4 : ℝ) ^ j
    have ht01 : t0 ≤ t1 := div_le_div_of_nonneg_right
      (by exact_mod_cast (by omega : 4 ^ (j - M) * q + u ≤ 4 ^ (j - M) * q + u + 1))
      (by positivity)
    have hlen : t1 - t0 = (4 : ℝ)⁻¹ ^ j := by dsimp [t0, t1]; push_cast; rw [inv_pow]; ring
    have hle := intervalIntegral.integral_mono_on (μ := volume) ht01
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) hcont_p a b).intervalIntegrable _ _)
      intervalIntegrable_const fun θ _ ↦ integral_poissonTurn_sub_le_one ha0 hab hb1 hr0 hr1
    rw [intervalIntegral.integral_const, hlen, smul_eq_mul, mul_one] at hle
    exact mul_le_mul_of_nonneg_left hle (quadWeightNode_pos hδ0 hδ1 _ _).le
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, show 2 * j = 2 * (M + (j - M)) by omega,
    sum_descendants_quadWeightNode δ M (j - M) q hq]
  have h4inv_id : (4 : ℝ) ^ (j - M) * (4 : ℝ)⁻¹ ^ j = (4 : ℝ)⁻¹ ^ M := by
    rw [show (4 : ℝ)⁻¹ ^ j = (4 : ℝ)⁻¹ ^ M * (4 : ℝ)⁻¹ ^ (j - M) by
      rw [← pow_add, Nat.add_sub_cancel' hMj]]
    have hcancel : (4 : ℝ) ^ (j - M) * (4 : ℝ)⁻¹ ^ (j - M) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
    calc (4 : ℝ) ^ (j - M) * ((4 : ℝ)⁻¹ ^ M * (4 : ℝ)⁻¹ ^ (j - M))
        = ((4 : ℝ) ^ (j - M) * (4 : ℝ)⁻¹ ^ (j - M)) * (4 : ℝ)⁻¹ ^ M := by ring
      _ = (4 : ℝ)⁻¹ ^ M := by rw [hcancel, one_mul]
  rw [mul_right_comm, h4inv_id]
  exact (mul_comm _ _).le

private lemma stage_block_inner_far_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {n M j k q : ℕ} (hnM : n ≤ M) (hM1 : 1 ≤ M) (hMj : M ≤ j) (hk : k < 4 ^ n) (hq : q < 4 ^ M)
    (hq_not : q ∉ (Finset.range (4 ^ (M - n) + 2)).image
      fun i ↦ (k * 4 ^ (M - n) + 4 ^ M - 1 + i) % 4 ^ M)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∑ u ∈ Finset.range (4 ^ (j - M)), quadWeightNode δ (2 * j) (4 ^ (j - M) * q + u) *
        ∫ θ in (((4 ^ (j - M) * q + u : ℕ) : ℝ) / (4 : ℝ) ^ j)..
          (((4 ^ (j - M) * q + u + 1 : ℕ) : ℝ) / (4 : ℝ) ^ j),
          ∫ φ in ((k : ℝ) / (4 : ℝ) ^ n)..(((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n),
            poissonTurn r (θ - φ) ≤
      (4 * (1 - r ^ 2) * (16 : ℝ) ^ M) * (quadWeightNode δ (2 * M) q * (4 : ℝ)⁻¹ ^ M) := by
  set a : ℝ := (k : ℝ) / (4 : ℝ) ^ n
  set b : ℝ := ((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hab : a ≤ b := by dsimp [a, b]; gcongr; omega
  have hb1 : b ≤ 1 := by
    dsimp [b]; rw [div_le_one (by positivity)]; exact_mod_cast (by omega : k + 1 ≤ 4 ^ n)
  have hcont_p : Continuous (Function.uncurry fun θ φ : ℝ ↦ poissonTurn r (θ - φ)) :=
    (continuous_poissonTurn hr0.le hr1).comp (continuous_fst.sub continuous_snd)
  have hterm : ∀ u ∈ Finset.range (4 ^ (j - M)),
      quadWeightNode δ (2 * j) (4 ^ (j - M) * q + u) *
        ∫ θ in (((4 ^ (j - M) * q + u : ℕ) : ℝ) / (4 : ℝ) ^ j)..
          (((4 ^ (j - M) * q + u + 1 : ℕ) : ℝ) / (4 : ℝ) ^ j),
          ∫ φ in a..b, poissonTurn r (θ - φ) ≤
        quadWeightNode δ (2 * j) (4 ^ (j - M) * q + u) *
          ((4 * (1 - r ^ 2) * (16 : ℝ) ^ M) * (4 : ℝ)⁻¹ ^ j) := fun u hu ↦ by
    rw [Finset.mem_range] at hu
    set t0 : ℝ := ((4 ^ (j - M) * q + u : ℕ) : ℝ) / (4 : ℝ) ^ j
    set t1 : ℝ := ((4 ^ (j - M) * q + u + 1 : ℕ) : ℝ) / (4 : ℝ) ^ j
    have ht01 : t0 ≤ t1 := div_le_div_of_nonneg_right
      (by exact_mod_cast (by omega : 4 ^ (j - M) * q + u ≤ 4 ^ (j - M) * q + u + 1))
      (by positivity)
    have hlen : t1 - t0 = (4 : ℝ)⁻¹ ^ j := by dsimp [t0, t1]; push_cast; rw [inv_pow]; ring
    have hsub_t :
        Icc t0 t1 ⊆ Icc ((q : ℝ) / (4 : ℝ) ^ M) (((q + 1 : ℕ) : ℝ) / (4 : ℝ) ^ M) := by
      intro θ hθ
      have h4j_pos : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
      have h4M_pos : (0 : ℝ) < (4 : ℝ) ^ M := by positivity
      have hpowj : (4 : ℝ) ^ j = (4 : ℝ) ^ M * (4 : ℝ) ^ (j - M) := by
        exact_mod_cast (by rw [← pow_add, Nat.add_sub_cancel' hMj] : 4 ^ j = 4 ^ M * 4 ^ (j - M))
      refine ⟨le_trans ?_ hθ.1, hθ.2.trans ?_⟩
      · rw [div_le_div_iff₀ h4M_pos h4j_pos, hpowj]; push_cast
        nlinarith [show (0 : ℝ) ≤ (4 : ℝ) ^ M by positivity, show (0 : ℝ) ≤ (u : ℝ) by positivity]
      · rw [div_le_div_iff₀ h4j_pos h4M_pos, hpowj]; push_cast
        have hu1 : (u : ℝ) + 1 ≤ (4 : ℝ) ^ (j - M) := by exact_mod_cast hu
        nlinarith [show (0 : ℝ) ≤ (4 : ℝ) ^ M by positivity]
    have hJ_far : ∀ θ ∈ Icc t0 t1,
        ∫ φ in a..b, poissonTurn r (θ - φ) ≤ 4 * (1 - r ^ 2) * (16 : ℝ) ^ M := fun θ hθ ↦ by
      have hpt : ∀ φ ∈ Icc a b, poissonTurn r (θ - φ) ≤ 4 * (1 - r ^ 2) * (16 : ℝ) ^ M :=
        fun φ hφ ↦ by
          obtain ⟨s, hs_le, hs_turn, hs_ge⟩ :=
            distMod1_ge_of_not_mem_collar hnM hM1 hk hq hq_not (hsub_t hθ) hφ
          rw [poissonTurn_def, hs_turn]
          have hnorm_ge : (4 : ℝ)⁻¹ ^ M / 2 ≤ ‖unitCircleTurn s - (r : ℂ)‖ := by
            have := norm_unitCircleTurn_sub_ofReal_ge hr0.le hr1 hs_le; linarith
          have hsq : ((4 : ℝ)⁻¹ ^ M) ^ 2 / 4 ≤ ‖unitCircleTurn s - (r : ℂ)‖ ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) hnorm_ge 2; linarith
          have h16 : ((4 : ℝ)⁻¹ ^ M) ^ 2 / 4 = (4 * (16 : ℝ) ^ M)⁻¹ := by
            rw [← pow_mul, inv_pow, mul_comm M 2, pow_mul, show (4 : ℝ) ^ 2 = 16 by norm_num]
            field_simp [show (16 : ℝ) ^ M ≠ 0 by positivity]
          calc (1 - r ^ 2) / ‖unitCircleTurn s - (r : ℂ)‖ ^ 2
              ≤ (1 - r ^ 2) / (((4 : ℝ)⁻¹ ^ M) ^ 2 / 4) :=
                div_le_div_of_nonneg_left (by nlinarith [hr0, hr1]) (by positivity) hsq
            _ = 4 * (1 - r ^ 2) * (16 : ℝ) ^ M := by rw [h16, div_inv_eq_mul]; ring
      have hmono := intervalIntegral.integral_mono_on (μ := volume) hab
        (((continuous_poissonTurn hr0.le hr1).comp
          (continuous_const.sub continuous_id)).intervalIntegrable a b)
        intervalIntegrable_const hpt
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have h1r2 : 0 ≤ 1 - r ^ 2 := by nlinarith
      exact hmono.trans (mul_le_of_le_one_left (by positivity) (by linarith))
    have hle := intervalIntegral.integral_mono_on (μ := volume) ht01
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) hcont_p a b).intervalIntegrable _ _)
      intervalIntegrable_const hJ_far
    rw [intervalIntegral.integral_const, hlen, smul_eq_mul, mul_comm ((4 : ℝ)⁻¹ ^ j)] at hle
    exact mul_le_mul_of_nonneg_left hle (quadWeightNode_pos hδ0 hδ1 _ _).le
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [← Finset.sum_mul, show 2 * j = 2 * (M + (j - M)) by omega,
    sum_descendants_quadWeightNode δ M (j - M) q hq]
  have h4inv_id : (4 : ℝ) ^ (j - M) * (4 : ℝ)⁻¹ ^ j = (4 : ℝ)⁻¹ ^ M := by
    rw [show (4 : ℝ)⁻¹ ^ j = (4 : ℝ)⁻¹ ^ M * (4 : ℝ)⁻¹ ^ (j - M) by
      rw [← pow_add, Nat.add_sub_cancel' hMj]]
    have hcancel : (4 : ℝ) ^ (j - M) * (4 : ℝ)⁻¹ ^ (j - M) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
    calc (4 : ℝ) ^ (j - M) * ((4 : ℝ)⁻¹ ^ M * (4 : ℝ)⁻¹ ^ (j - M))
        = ((4 : ℝ) ^ (j - M) * (4 : ℝ)⁻¹ ^ (j - M)) * (4 : ℝ)⁻¹ ^ M := by ring
      _ = (4 : ℝ)⁻¹ ^ M := by rw [hcancel, one_mul]
  calc (4 : ℝ) ^ (j - M) * quadWeightNode δ (2 * M) q *
        ((4 * (1 - r ^ 2) * (16 : ℝ) ^ M) * (4 : ℝ)⁻¹ ^ j)
      = (4 * (1 - r ^ 2) * (16 : ℝ) ^ M) *
          (quadWeightNode δ (2 * M) q * ((4 : ℝ) ^ (j - M) * (4 : ℝ)⁻¹ ^ j)) := by ring
    _ = (4 * (1 - r ^ 2) * (16 : ℝ) ^ M) * (quadWeightNode δ (2 * M) q * (4 : ℝ)⁻¹ ^ M) := by
        rw [h4inv_id]

private lemma stage_block_S_near_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {n M k : ℕ} (hnM : n ≤ M) (hk : k < 4 ^ n) :
    ∑ q ∈ (Finset.range (4 ^ (M - n) + 2)).image
        (fun i ↦ (k * 4 ^ (M - n) + 4 ^ M - 1 + i) % 4 ^ M),
        quadWeightNode δ (2 * M) q * (4 : ℝ)⁻¹ ^ M ≤
      quadWeightNode δ (2 * n) k * (4 : ℝ)⁻¹ ^ n + 2 * ((1 + δ) / 4) ^ M := by
  set L := 4 ^ (M - n)
  set q₀ := k * L
  set S_int : Finset ℕ := (Finset.range L).image fun i ↦ q₀ + i
  set qL : ℕ := (q₀ + 4 ^ M - 1) % 4 ^ M
  set qR : ℕ := (q₀ + L) % 4 ^ M
  have hcov : ((Finset.range (4 ^ (M - n) + 2)).image
      (fun i ↦ (k * 4 ^ (M - n) + 4 ^ M - 1 + i) % 4 ^ M)) ⊆ S_int ∪ {qL, qR} := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    rcases (by omega : i = 0 ∨ (1 ≤ i ∧ i ≤ L) ∨ i = L + 1) with rfl | ⟨hi1, hi2⟩ | rfl
    · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    · refine Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨i - 1, Finset.mem_range.mpr (by omega), ?_⟩)
      have hlt : q₀ + (i - 1) < 4 ^ M := by
        have h4M_eq : 4 ^ M = 4 ^ n * L := by dsimp [L]; rw [← pow_add, Nat.add_sub_cancel' hnM]
        have hkl : (k + 1) * L ≤ 4 ^ n * L := Nat.mul_le_mul_right L hk
        calc q₀ + (i - 1) = k * L + (i - 1) := rfl
          _ < k * L + L := by omega
          _ = (k + 1) * L := by ring
          _ ≤ 4 ^ n * L := hkl
          _ = 4 ^ M := h4M_eq.symm
      rw [show k * 4 ^ (M - n) + 4 ^ M - 1 + i = (q₀ + (i - 1)) + 4 ^ M by dsimp [q₀, L]; omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    · refine Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr ?_))
      dsimp [qR, q₀, L]
      have h4M_pos : 0 < 4 ^ M := by positivity
      have hge1 : 1 ≤ k * 4 ^ (M - n) + 4 ^ M := by omega
      rw [show k * 4 ^ (M - n) + 4 ^ M - 1 + (4 ^ (M - n) + 1) =
        (k * 4 ^ (M - n) + 4 ^ (M - n)) + 4 ^ M by omega, Nat.add_mod_right]
  have hsum_int : ∑ q ∈ S_int, quadWeightNode δ (2 * M) q * (4 : ℝ)⁻¹ ^ M =
      quadWeightNode δ (2 * n) k * (4 : ℝ)⁻¹ ^ n := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega), ← Finset.sum_mul]
    dsimp [L]
    rw [show 2 * M = 2 * (n + (M - n)) by omega,
      show q₀ = 4 ^ (M - n) * k by dsimp [q₀, L]; ring]
    simp_rw [sum_descendants_quadWeightNode δ n (M - n) k hk]
    have h4inv : (4 : ℝ) ^ (M - n) * (4 : ℝ)⁻¹ ^ M = (4 : ℝ)⁻¹ ^ n := by
      rw [show (4 : ℝ)⁻¹ ^ M = (4 : ℝ)⁻¹ ^ n * (4 : ℝ)⁻¹ ^ (M - n) by
        rw [← pow_add, Nat.add_sub_cancel' hnM]]
      have hcancel : (4 : ℝ) ^ (M - n) * (4 : ℝ)⁻¹ ^ (M - n) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
      calc (4 : ℝ) ^ (M - n) * ((4 : ℝ)⁻¹ ^ n * (4 : ℝ)⁻¹ ^ (M - n))
          = ((4 : ℝ) ^ (M - n) * (4 : ℝ)⁻¹ ^ (M - n)) * (4 : ℝ)⁻¹ ^ n := by ring
        _ = (4 : ℝ)⁻¹ ^ n := by rw [hcancel, one_mul]
    rw [mul_right_comm, h4inv, mul_comm]
  have hsum_bnd : ∑ q ∈ ({qL, qR} : Finset ℕ), quadWeightNode δ (2 * M) q * (4 : ℝ)⁻¹ ^ M ≤
      2 * ((1 + δ) / 4) ^ M := by
    have hpt : ∀ q, quadWeightNode δ (2 * M) q * (4 : ℝ)⁻¹ ^ M ≤ ((1 + δ) / 4) ^ M := fun q ↦ by
      rw [div_pow, inv_pow, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (quadWeightNode_two_mul_le hδ0 hδ1 M q) (by positivity)
    calc ∑ q ∈ ({qL, qR} : Finset ℕ), quadWeightNode δ (2 * M) q * (4 : ℝ)⁻¹ ^ M
        ≤ ∑ _q ∈ ({qL, qR} : Finset ℕ), ((1 + δ) / 4) ^ M := Finset.sum_le_sum fun q _ ↦ hpt q
      _ = (({qL, qR} : Finset ℕ).card : ℝ) * ((1 + δ) / 4) ^ M := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * ((1 + δ) / 4) ^ M := by gcongr; exact_mod_cast Finset.card_le_two
  calc ∑ q ∈ (Finset.range (4 ^ (M - n) + 2)).image
        (fun i ↦ (k * 4 ^ (M - n) + 4 ^ M - 1 + i) % 4 ^ M),
        quadWeightNode δ (2 * M) q * (4 : ℝ)⁻¹ ^ M
      ≤ ∑ q ∈ S_int ∪ {qL, qR}, quadWeightNode δ (2 * M) q * (4 : ℝ)⁻¹ ^ M :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun q _ _ ↦
          mul_nonneg (quadWeightNode_pos hδ0 hδ1 _ _).le (by positivity)
    _ ≤ ∑ q ∈ S_int, quadWeightNode δ (2 * M) q * (4 : ℝ)⁻¹ ^ M +
          ∑ q ∈ ({qL, qR} : Finset ℕ), quadWeightNode δ (2 * M) q * (4 : ℝ)⁻¹ ^ M := by
        have hle := Finset.sum_union_inter (s₁ := S_int) (s₂ := {qL, qR})
          (f := fun q ↦ quadWeightNode δ (2 * M) q * (4 : ℝ)⁻¹ ^ M)
        have hinter_nn : 0 ≤ ∑ q ∈ S_int ∩ {qL, qR},
            quadWeightNode δ (2 * M) q * (4 : ℝ)⁻¹ ^ M :=
          Finset.sum_nonneg fun q _ ↦
            mul_nonneg (quadWeightNode_pos hδ0 hδ1 _ _).le (by positivity)
        linarith
    _ ≤ quadWeightNode δ (2 * n) k * (4 : ℝ)⁻¹ ^ n + 2 * ((1 + δ) / 4) ^ M := by
        linarith [hsum_int, hsum_bnd]

private lemma stage_block_sum_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {n M j k : ℕ} (hnM : n ≤ M) (hM1 : 1 ≤ M) (hMj : M ≤ j) (hk : k < 4 ^ n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ φ in ((k : ℝ) / (4 : ℝ) ^ n)..(((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n),
        (dyadicHerglotzStage (quadWeightNode δ) (2 * j) ((r : ℂ) * unitCircleTurn φ)).re ≤
      quadWeightNode δ (2 * n) k * (4 : ℝ)⁻¹ ^ n + 2 * ((1 + δ) / 4) ^ M +
        4 * (1 - r ^ 2) * (16 : ℝ) ^ M := by
  have ha0 : 0 ≤ (k : ℝ) / (4 : ℝ) ^ n := by positivity
  have hab : (k : ℝ) / (4 : ℝ) ^ n ≤ ((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n := by gcongr; omega
  have hb1 : ((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast (by omega : k + 1 ≤ 4 ^ n)
  rw [stage_integral_re_split n M j k hMj hr0 hr1]
  set S_near : Finset ℕ := (Finset.range (4 ^ (M - n) + 2)).image
    fun i ↦ (k * 4 ^ (M - n) + 4 ^ M - 1 + i) % 4 ^ M
  have hS_sub : S_near ⊆ Finset.range (4 ^ M) := fun q hq ↦ by
    rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))
  have hsplit_S :
      ∑ q ∈ Finset.range (4 ^ M), ∑ u ∈ Finset.range (4 ^ (j - M)),
          quadWeightNode δ (2 * j) (4 ^ (j - M) * q + u) *
            ∫ θ in (((4 ^ (j - M) * q + u : ℕ) : ℝ) / (4 : ℝ) ^ j)..
              (((4 ^ (j - M) * q + u + 1 : ℕ) : ℝ) / (4 : ℝ) ^ j),
              ∫ φ in ((k : ℝ) / (4 : ℝ) ^ n)..(((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n),
                poissonTurn r (θ - φ) ≤
        ∑ q ∈ S_near, quadWeightNode δ (2 * M) q * (4 : ℝ)⁻¹ ^ M +
          ∑ q ∈ (Finset.range (4 ^ M)) \ S_near,
            (4 * (1 - r ^ 2) * (16 : ℝ) ^ M) * (quadWeightNode δ (2 * M) q * (4 : ℝ)⁻¹ ^ M) := by
    rw [← Finset.sum_sdiff hS_sub, add_comm]
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_sum fun q hq ↦ ?_
      exact stage_block_inner_near_le hδ0 hδ1 hMj (Finset.mem_range.mp (hS_sub hq))
        ha0 hab hb1 hr0 hr1
    · refine Finset.sum_le_sum fun q hq ↦ ?_
      have hq' := Finset.mem_sdiff.mp hq
      exact stage_block_inner_far_le hδ0 hδ1 hnM hM1 hMj hk (Finset.mem_range.mp hq'.1)
        hq'.2 hr0 hr1
  have hS_near_le := stage_block_S_near_le hδ0 hδ1 hnM hk
  have hfar_le : ∑ q ∈ (Finset.range (4 ^ M)) \ S_near,
        (4 * (1 - r ^ 2) * (16 : ℝ) ^ M) * (quadWeightNode δ (2 * M) q * (4 : ℝ)⁻¹ ^ M) ≤
      4 * (1 - r ^ 2) * (16 : ℝ) ^ M := by
    rw [← Finset.mul_sum]
    have htot :
        ∑ q ∈ (Finset.range (4 ^ M)) \ S_near, quadWeightNode δ (2 * M) q * (4 : ℝ)⁻¹ ^ M ≤ 1 := by
      calc ∑ q ∈ (Finset.range (4 ^ M)) \ S_near, quadWeightNode δ (2 * M) q * (4 : ℝ)⁻¹ ^ M
          ≤ ∑ q ∈ Finset.range (4 ^ M), quadWeightNode δ (2 * M) q * (4 : ℝ)⁻¹ ^ M :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun q _ _ ↦
              mul_nonneg (quadWeightNode_pos hδ0 hδ1 _ _).le (by positivity)
        _ = 1 := by
            rw [← Finset.sum_mul, sum_quadWeightNode, inv_pow, mul_inv_cancel₀ (by positivity)]
    have h1r2 : 0 ≤ 1 - r ^ 2 := by nlinarith
    exact mul_le_of_le_one_right (by positivity) htot
  exact hsplit_S.trans (add_le_add hS_near_le hfar_le)

private lemma integral_re_weightHerglotz_block_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {n M k : ℕ} (hnM : n ≤ M) (hM1 : 1 ≤ M) (hk : k < 4 ^ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ φ in ((k : ℝ) / (4 : ℝ) ^ n)..(((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n),
        (weightHerglotz δ ((r : ℂ) * unitCircleTurn φ)).re ≤
      quadWeightNode δ (2 * n) k * (4 : ℝ)⁻¹ ^ n + 2 * ((1 + δ) / 4) ^ M +
        4 * (1 - r ^ 2) * (16 : ℝ) ^ M := by
  set a : ℝ := (k : ℝ) / (4 : ℝ) ^ n
  set b : ℝ := ((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n
  have hab : a ≤ b := by dsimp [a, b]; gcongr; omega
  have htend_int : Tendsto (fun j : ℕ ↦
      ∫ φ in a..b, (dyadicHerglotzStage (quadWeightNode δ) (2 * (M + j))
        ((r : ℂ) * unitCircleTurn φ)).re)
      atTop (𝓝 (∫ φ in a..b, (weightHerglotz δ ((r : ℂ) * unitCircleTurn φ)).re)) := by
    simp_rw [intervalIntegral.integral_of_le hab]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (F := fun j φ ↦
        (dyadicHerglotzStage (quadWeightNode δ) (2 * (M + j)) ((r : ℂ) * unitCircleTurn φ)).re)
      (f := fun φ ↦ (weightHerglotz δ ((r : ℂ) * unitCircleTurn φ)).re)
      (bound := fun _ ↦ ‖dyadicHerglotzStage (quadWeightNode δ) 0 0‖ + 1 +
        (4 * Real.pi * δ / (1 - ((1 + r) / 2)) ^ 2) * 2 + 10 / (1 - r)) ?_ ?_ ?_ ?_
    · intro j
      refine Continuous.aestronglyMeasurable (Continuous.comp Complex.continuous_re ?_)
      exact ((differentiableOn_dyadicHerglotzStage (quadWeightNode δ)
        (2 * (M + j))).continuousOn).comp_continuous
        (continuous_const.mul continuous_unitCircleTurn)
        fun φ ↦ r_mul_unitCircleTurn_mem_ball hr0.le hr1 φ
    · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
    · intro j
      filter_upwards with φ
      have hz : (r : ℂ) * unitCircleTurn φ ∈ ball (0 : ℂ) ((1 + r) / 2) := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le, norm_unitCircleTurn,
          mul_one]
        linarith
      have h0_bd : ‖dyadicHerglotzStage (quadWeightNode δ) 0 ((r : ℂ) * unitCircleTurn φ)‖ ≤
          2 / (1 - r) := by
        rw [dyadicHerglotzStage_def, pow_zero, Finset.range_one, Finset.sum_singleton,
          Nat.cast_zero, zero_div, Nat.cast_one, one_div, pow_zero, quadWeightNode_zero,
          Complex.ofReal_one, one_mul]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 / (1 - r))
          fun θ _ ↦ ?_).trans_eq (by simp)
        rw [herglotzTurn_def, norm_div]
        have hnum : ‖unitCircleTurn θ + (r : ℂ) * unitCircleTurn φ‖ ≤ 2 := by
          have := norm_add_le (unitCircleTurn θ) ((r : ℂ) * unitCircleTurn φ)
          rw [norm_unitCircleTurn, norm_mul, Complex.norm_of_nonneg hr0.le, norm_unitCircleTurn,
            mul_one] at this
          linarith
        have hden : 1 - r ≤ ‖unitCircleTurn θ - (r : ℂ) * unitCircleTurn φ‖ := by
          have := one_sub_norm_le_norm_unitCircleTurn_sub ((r : ℂ) * unitCircleTurn φ) θ
          rwa [norm_mul, Complex.norm_of_nonneg hr0.le, norm_unitCircleTurn, mul_one] at this
        exact div_le_div₀ (by norm_num) hnum (by linarith) hden
      have hdiff_sum : ‖∑ m ∈ Finset.range (2 * (M + j)),
            dyadicHerglotzDiff (quadWeightNode δ) m ((r : ℂ) * unitCircleTurn φ)‖ ≤
          (4 * Real.pi * δ / (1 - ((1 + r) / 2)) ^ 2) * 2 := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ m ∈ Finset.range (2 * (M + j)),
              ‖dyadicHerglotzDiff (quadWeightNode δ) m ((r : ℂ) * unitCircleTurn φ)‖
            ≤ ∑ m ∈ Finset.range (2 * (M + j)),
                (4 * Real.pi * δ / (1 - ((1 + r) / 2)) ^ 2) * (2 : ℝ)⁻¹ ^ m :=
              Finset.sum_le_sum fun m _ ↦
                norm_dyadicHerglotzDiff_quadWeight_le hδ0 hδ1 (by linarith : (1 + r) / 2 < 1) m hz
          _ ≤ (4 * Real.pi * δ / (1 - ((1 + r) / 2)) ^ 2) * 2 := by
              rw [← Finset.mul_sum]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hts := (summable_geometric_of_lt_one (by norm_num)
                (by norm_num : (2 : ℝ)⁻¹ < 1)).sum_le_tsum (Finset.range (2 * (M + j)))
                  (fun _ _ ↦ by positivity)
              rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)] at hts
              norm_num at hts; simpa [one_div] using hts
      rw [stage_eq_add_sum_diff, Real.norm_eq_abs]
      refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
      have h10 : 2 / (1 - r) ≤ 10 / (1 - r) :=
        div_le_div_of_nonneg_right (by norm_num) (by linarith)
      linarith [norm_nonneg (dyadicHerglotzStage (quadWeightNode δ) 0 0)]
    · filter_upwards with φ
      have hz := r_mul_unitCircleTurn_mem_ball hr0.le hr1 φ
      have h2m : Tendsto (fun j : ℕ ↦ 2 * (M + j)) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun j hj ↦ by omega⟩
      exact (Complex.continuous_re.continuousAt.tendsto.comp
        (tendsto_stage_weightHerglotz hδ0 hδ1 hz)).comp h2m
  exact le_of_tendsto htend_int (Eventually.of_forall fun j ↦
    stage_block_sum_le hδ0 hδ1 hnM hM1 (by omega) hk hr0 hr1)

private lemma integral_sqrt_re_weightHerglotz_block_le {δ η ηn ρ r : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {n M k : ℕ} (hnM : n ≤ M) (hM1 : 1 ≤ M) (hk : k < 4 ^ n)
    (hr0 : 0 < r) (hr1 : r < 1) (hηn : 0 < ηn) (hηn_eq : ηn = (η / 3) / (2 : ℝ) ^ n)
    (herr : 2 * ρ ^ M + 4 * (1 - r ^ 2) * (16 : ℝ) ^ M ≤ ηn ^ 2)
    (hρ_eq : ρ = (1 + δ) / 4) :
    let f : ℝ → ℝ := fun φ ↦ (weightHerglotz δ ((r : ℂ) * unitCircleTurn φ)).re
    ∫ φ in ((k : ℝ) / (4 : ℝ) ^ n)..(((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n), Real.sqrt (f φ) ≤
      (4 : ℝ)⁻¹ ^ n * Real.sqrt (quadWeightNode δ (2 * n) k) + (4 : ℝ)⁻¹ ^ n * (η / 3) := by
  subst hρ_eq
  set f : ℝ → ℝ := fun φ ↦ (weightHerglotz δ ((r : ℂ) * unitCircleTurn φ)).re
  have hf_cont : Continuous f :=
    Complex.continuous_re.comp
      ((differentiableOn_weightHerglotz hδ0.le hδ1).continuousOn.comp_continuous
        (continuous_const.mul continuous_unitCircleTurn)
        fun φ ↦ r_mul_unitCircleTurn_mem_ball hr0.le hr1 φ)
  have hf_nn : ∀ φ, 0 ≤ f φ := fun φ ↦
    weightHerglotz_re_nonneg hδ0.le hδ1 (r_mul_unitCircleTurn_mem_ball hr0.le hr1 φ)
  have hsqrt_cont : Continuous (fun φ ↦ Real.sqrt (f φ)) := hf_cont.sqrt
  set a : ℝ := (k : ℝ) / (4 : ℝ) ^ n
  set b : ℝ := ((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n
  have hab : a ≤ b := by dsimp [a, b]; gcongr; omega
  have hcs := sq_intervalIntegral_le_of_nonneg hab (hsqrt_cont.intervalIntegrable a b)
    ((hf_cont.intervalIntegrable a b).congr fun φ _ ↦ (Real.sq_sqrt (hf_nn φ)).symm)
  simp_rw [fun φ ↦ Real.sq_sqrt (hf_nn φ)] at hcs
  have hlen : b - a = (4 : ℝ)⁻¹ ^ n := by dsimp [a, b]; push_cast; rw [inv_pow]; ring
  have hint_le := integral_re_weightHerglotz_block_le hδ0.le hδ1 hnM hM1 hk hr0 hr1
  have hcs2 : (∫ φ in a..b, Real.sqrt (f φ)) ^ 2 ≤
      (4 : ℝ)⁻¹ ^ n * (quadWeightNode δ (2 * n) k * (4 : ℝ)⁻¹ ^ n +
        (2 * ((1 + δ) / 4) ^ M + 4 * (1 - r ^ 2) * (16 : ℝ) ^ M)) := by
    rw [hlen] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hsqrt_le := Real.le_sqrt_of_sq_le hcs2
  have hsubadd : Real.sqrt ((4 : ℝ)⁻¹ ^ n * (quadWeightNode δ (2 * n) k * (4 : ℝ)⁻¹ ^ n +
        (2 * ((1 + δ) / 4) ^ M + 4 * (1 - r ^ 2) * (16 : ℝ) ^ M))) ≤
      Real.sqrt ((4 : ℝ)⁻¹ ^ n * (quadWeightNode δ (2 * n) k * (4 : ℝ)⁻¹ ^ n)) +
        Real.sqrt ((4 : ℝ)⁻¹ ^ n * (2 * ((1 + δ) / 4) ^ M + 4 * (1 - r ^ 2) * (16 : ℝ) ^ M)) := by
    rw [mul_add]
    have h1_nn : 0 ≤ (4 : ℝ)⁻¹ ^ n * (quadWeightNode δ (2 * n) k * (4 : ℝ)⁻¹ ^ n) :=
      mul_nonneg (by positivity)
        (mul_nonneg (quadWeightNode_pos hδ0.le hδ1 (2 * n) k).le (by positivity))
    have h1mr2 : 0 ≤ 1 - r ^ 2 := by nlinarith [hr0, hr1]
    have h2_nn : 0 ≤ (4 : ℝ)⁻¹ ^ n *
        (2 * ((1 + δ) / 4) ^ M + 4 * (1 - r ^ 2) * (16 : ℝ) ^ M) :=
      mul_nonneg (by positivity) (add_nonneg (by positivity)
        (mul_nonneg (mul_nonneg (by norm_num) h1mr2) (by positivity)))
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [Real.sqrt_nonneg ((4 : ℝ)⁻¹ ^ n * (quadWeightNode δ (2 * n) k * (4 : ℝ)⁻¹ ^ n)),
      Real.sqrt_nonneg ((4 : ℝ)⁻¹ ^ n * (2 * ((1 + δ) / 4) ^ M + 4 * (1 - r ^ 2) * (16 : ℝ) ^ M)),
      Real.sq_sqrt h1_nn, Real.sq_sqrt h2_nn]
  have hterm1 : Real.sqrt ((4 : ℝ)⁻¹ ^ n * (quadWeightNode δ (2 * n) k * (4 : ℝ)⁻¹ ^ n)) =
      (4 : ℝ)⁻¹ ^ n * Real.sqrt (quadWeightNode δ (2 * n) k) := by
    rw [show (4 : ℝ)⁻¹ ^ n * (quadWeightNode δ (2 * n) k * (4 : ℝ)⁻¹ ^ n) =
        ((4 : ℝ)⁻¹ ^ n) ^ 2 * quadWeightNode δ (2 * n) k by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hterm2 : Real.sqrt ((4 : ℝ)⁻¹ ^ n *
        (2 * ((1 + δ) / 4) ^ M + 4 * (1 - r ^ 2) * (16 : ℝ) ^ M)) ≤
      (4 : ℝ)⁻¹ ^ n * (η / 3) := by
    rw [Real.sqrt_mul (by positivity)]
    have hrt4 : Real.sqrt ((4 : ℝ)⁻¹ ^ n) = (2 : ℝ)⁻¹ ^ n := by
      rw [show (4 : ℝ)⁻¹ ^ n = ((2 : ℝ)⁻¹ ^ n) ^ 2 by
        rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num, Real.sqrt_sq (by positivity)]
    have hrt_err : Real.sqrt (2 * ((1 + δ) / 4) ^ M + 4 * (1 - r ^ 2) * (16 : ℝ) ^ M) ≤ ηn :=
      Real.sqrt_le_iff.mpr ⟨hηn.le, herr⟩
    rw [hrt4]
    calc (2 : ℝ)⁻¹ ^ n * Real.sqrt (2 * ((1 + δ) / 4) ^ M + 4 * (1 - r ^ 2) * (16 : ℝ) ^ M)
        ≤ (2 : ℝ)⁻¹ ^ n * ηn := mul_le_mul_of_nonneg_left hrt_err (by positivity)
      _ = (4 : ℝ)⁻¹ ^ n * (η / 3) := by
          rw [hηn_eq, div_eq_mul_inv, ← inv_pow]
          calc (2 : ℝ)⁻¹ ^ n * (η / 3 * (2 : ℝ)⁻¹ ^ n)
              = ((2 : ℝ)⁻¹ * (2 : ℝ)⁻¹) ^ n * (η / 3) := by rw [mul_pow]; ring
            _ = (4 : ℝ)⁻¹ ^ n * (η / 3) := by norm_num
  linarith [hsqrt_le, hsubadd, hterm1, hterm2]

/-- Boundary decay of
$\int_0^1 \sqrt{\mathrm{Re}\, H_\delta((1 - 4^{-(m+1)}) e^{2\pi i\varphi})}\,d\varphi \to 0$
as $m \to \infty$ for $0 < \delta < 1$. -/
theorem tendsto_integral_sqrt_re_weightHerglotz {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Tendsto (fun m : ℕ ↦
      ∫ φ in (0 : ℝ)..1, Real.sqrt ((weightHerglotz δ
        (((1 - (4 : ℝ)⁻¹ ^ (m + 1) : ℝ) : ℂ) * unitCircleTurn φ)).re)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  set q : ℝ := (Real.sqrt (1 + δ) + Real.sqrt (1 - δ)) / 2
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hq1 : q < 1 := sqrt_sum_ratio_lt_one hδ0 hδ1
  obtain ⟨n, hn_lt⟩ := exists_pow_lt_of_lt_one (show 0 < η / 3 by positivity) hq1
  set ηn : ℝ := (η / 3) / (2 : ℝ) ^ n
  have hηn : 0 < ηn := by dsimp [ηn]; positivity
  set ρ : ℝ := (1 + δ) / 4
  have hρ0 : 0 < ρ := by dsimp [ρ]; positivity
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  obtain ⟨M₀, hM₀_lt⟩ := exists_pow_lt_of_lt_one (show 0 < ηn ^ 2 / 4 by positivity) hρ1
  set M : ℕ := max n (max 1 M₀)
  have hnM : n ≤ M := le_max_left _ _
  have hM1 : 1 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM₀M : M₀ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hρM : 2 * ρ ^ M < ηn ^ 2 / 2 := by
    have : ρ ^ M ≤ ρ ^ M₀ := pow_le_pow_of_le_one hρ0.le hρ1.le hM₀M
    linarith
  obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one
    (show 0 < ηn ^ 2 / (16 * (16 : ℝ) ^ M) by positivity) (by norm_num : (4 : ℝ)⁻¹ < 1)
  refine ⟨m₀, fun m hm ↦ ?_⟩
  set r : ℝ := 1 - (4 : ℝ)⁻¹ ^ (m + 1)
  have hr4 : (4 : ℝ)⁻¹ ^ (m + 1) ≤ 1 / 4 := by
    have : (4 : ℝ)⁻¹ ^ (m + 1) ≤ (4 : ℝ)⁻¹ ^ 1 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    simpa using this
  have hr0 : 0 < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith [show (0 : ℝ) < (4 : ℝ)⁻¹ ^ (m + 1) by positivity]
  have h4M_err : 4 * (1 - r ^ 2) * (16 : ℝ) ^ M < ηn ^ 2 / 2 := by
    have h1r : 1 - r ^ 2 ≤ 2 * (4 : ℝ)⁻¹ ^ (m + 1) := by
      have : 1 - r = (4 : ℝ)⁻¹ ^ (m + 1) := by dsimp [r]; ring
      nlinarith [hr0, hr1]
    have h4m : (4 : ℝ)⁻¹ ^ (m + 1) < (4 : ℝ)⁻¹ ^ m₀ :=
      lt_of_lt_of_le (pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num)
        (by omega : m < m + 1)) (pow_le_pow_of_le_one (by positivity) (by norm_num) hm)
    have hlt_all : (4 : ℝ)⁻¹ ^ (m + 1) < ηn ^ 2 / (16 * (16 : ℝ) ^ M) := h4m.trans hm₀
    have : 8 * (4 : ℝ)⁻¹ ^ (m + 1) * (16 : ℝ) ^ M < ηn ^ 2 / 2 := by
      rw [mul_assoc, lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      calc 8 * ((4 : ℝ)⁻¹ ^ (m + 1) * (16 : ℝ) ^ M) * 2
          = (16 * (16 : ℝ) ^ M) * (4 : ℝ)⁻¹ ^ (m + 1) := by ring
        _ < (16 * (16 : ℝ) ^ M) * (ηn ^ 2 / (16 * (16 : ℝ) ^ M)) :=
            mul_lt_mul_of_pos_left hlt_all (by positivity)
        _ = ηn ^ 2 := by field_simp [show (16 : ℝ) ^ M ≠ 0 by positivity]
    nlinarith [show (0 : ℝ) ≤ (16 : ℝ) ^ M by positivity]
  set f : ℝ → ℝ := fun φ ↦ (weightHerglotz δ ((r : ℂ) * unitCircleTurn φ)).re
  have hf_cont : Continuous f :=
    Complex.continuous_re.comp
      ((differentiableOn_weightHerglotz hδ0.le hδ1).continuousOn.comp_continuous
        (continuous_const.mul continuous_unitCircleTurn)
        fun φ ↦ r_mul_unitCircleTurn_mem_ball hr0.le hr1 φ)
  have hsqrt_cont : Continuous (fun φ ↦ Real.sqrt (f φ)) := hf_cont.sqrt
  have hsplit : ∫ φ in (0 : ℝ)..1, Real.sqrt (f φ) =
      ∑ k ∈ Finset.range (4 ^ n),
        ∫ φ in ((k : ℝ) / (4 : ℝ) ^ n)..(((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n), Real.sqrt (f φ) := by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (a := fun k : ℕ ↦ (k : ℝ) / (4 : ℝ) ^ n) (f := fun φ ↦ Real.sqrt (f φ)) (n := 4 ^ n)
      fun k _ ↦ hsqrt_cont.intervalIntegrable _ _
    simpa [div_self (show (4 : ℝ) ^ n ≠ 0 by positivity)] using hadj.symm
  have hblk_le : ∀ k ∈ Finset.range (4 ^ n),
      ∫ φ in ((k : ℝ) / (4 : ℝ) ^ n)..(((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n), Real.sqrt (f φ) ≤
        (4 : ℝ)⁻¹ ^ n * Real.sqrt (quadWeightNode δ (2 * n) k) +
          (4 : ℝ)⁻¹ ^ n * (η / 3) := fun k hk ↦
    integral_sqrt_re_weightHerglotz_block_le hδ0 hδ1 hnM hM1 (Finset.mem_range.mp hk) hr0 hr1 hηn
      rfl (by linarith) rfl
  have htot : ∫ φ in (0 : ℝ)..1, Real.sqrt (f φ) ≤ q ^ n + η / 3 := by
    rw [hsplit]
    calc ∑ k ∈ Finset.range (4 ^ n),
          ∫ φ in ((k : ℝ) / (4 : ℝ) ^ n)..(((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n), Real.sqrt (f φ)
        ≤ ∑ k ∈ Finset.range (4 ^ n),
            ((4 : ℝ)⁻¹ ^ n * Real.sqrt (quadWeightNode δ (2 * n) k) + (4 : ℝ)⁻¹ ^ n * (η / 3)) :=
          Finset.sum_le_sum hblk_le
      _ = (4 : ℝ)⁻¹ ^ n * (∑ k ∈ Finset.range (4 ^ n), Real.sqrt (quadWeightNode δ (2 * n) k)) +
            (4 : ℝ) ^ n * ((4 : ℝ)⁻¹ ^ n * (η / 3)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
          push_cast; rfl
      _ = q ^ n + η / 3 := by
          rw [sum_sqrt_quadWeightNode hδ0.le hδ1 n]
          have h1 : (4 : ℝ)⁻¹ ^ n * ((2 : ℝ) ^ n * (Real.sqrt (1 + δ) + Real.sqrt (1 - δ)) ^ n) =
              q ^ n := by
            dsimp [q]
            rw [div_pow]
            calc (4 : ℝ)⁻¹ ^ n * ((2 : ℝ) ^ n * (Real.sqrt (1 + δ) + Real.sqrt (1 - δ)) ^ n)
                = (((4 : ℝ)⁻¹ * 2) ^ n) * (Real.sqrt (1 + δ) + Real.sqrt (1 - δ)) ^ n := by
                  rw [mul_pow]; ring
              _ = (Real.sqrt (1 + δ) + Real.sqrt (1 - δ)) ^ n / (2 : ℝ) ^ n := by
                  norm_num; rw [one_div, inv_pow, div_eq_mul_inv]; ring
          have h2 : (4 : ℝ) ^ n * ((4 : ℝ)⁻¹ ^ n * (η / 3)) = η / 3 := by
            rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, one_mul]
          rw [h1, h2]
  have hint_nn : 0 ≤ ∫ φ in (0 : ℝ)..1, Real.sqrt (f φ) :=
    intervalIntegral.integral_nonneg zero_le_one fun φ _ ↦ Real.sqrt_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hint_nn]
  linarith [hn_lt]

end BoundarySqrtIntegral

end Complex

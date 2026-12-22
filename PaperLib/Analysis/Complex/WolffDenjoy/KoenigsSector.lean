/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.WolffDenjoy.HerglotzRate

import PaperLib.Analysis.Complex.Fuchsian.FunnelAnnulus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.HolomorphicFunctions.NormalFamilies

/-!
# Koenigs Linearization and Sector Inversion on the Upper Half-Plane

Builds on `PaperLib.Analysis.Complex.WolffDenjoy.HerglotzRate` to establish:

1. **Koenigs Linearizer `Ψ(w) = lim_{n→∞} f^[n] w / lam ^ n` under logarithmic integrability**:
   `Complex.uhp_koenigs_linearizer_spec` and `Complex.uhp_exists_koenigs_of_extremalRate` prove
   that when `f : {w | 0 < w.im} → {w | 0 < w.im}` has slope `lam > 1` in every `uhpSector c` and
   satisfies the extremal rate (`Integrable (fun t ↦ Real.log (1 + |t|)) μ`), the normalized
   iterates converge locally uniformly on `{w | 0 < w.im}` to a holomorphic Koenigs linearizer `Ψ`
   with `w.im ≤ (Ψ w).im`, `Ψ (f w) = lam * Ψ w`, and `Ψ w / w → 1` in every `uhpSector c`.
2. **Cauchy Derivative Control and Banach Local Inversion in Sectors**:
   `Complex.uhp_koenigs_deriv_close_one` and `Complex.uhp_koenigs_local_inv` show
   `‖deriv Ψ w - 1‖ ≤ 1 / 4` on `U_M = uhpSector (2 * M) ∩ {R_M < w.im}` and construct a
   holomorphic local inverse `Function.invFunOn Ψ U_M` on `uhpSector M ∩ {R'_M < z.im}`
   intertwining multiplication by `lam` with `f`.

## Main declarations

- `Complex.exists_im_ge_of_eventually_cobounded_uhpSector`.
- `Complex.uhp_koenigs_linearizer_spec`, `Complex.uhp_exists_koenigs_of_extremalRate`.
- `Complex.uhp_koenigs_deriv_close_one`, `Complex.uhp_koenigs_local_inv`.

## References

* Rahim Kargar, *Characterizations of extremal hyperbolic rates via Herglotz measures and
  Koenigs linearization*, arXiv:2608.18781 (2026) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal UpperHalfPlane

namespace Complex

/-! ### Section 1: Koenigs Linearizer on ℍ Under Logarithmic Integrability -/

section UhpKoenigsLinearizer

private lemma exists_norm_ge_of_eventually_cobounded_uhpSector {c : ℝ} {P : ℂ → Prop}
    (h : ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (uhpSector c), P w) :
    ∃ R₀ ≥ (1 : ℝ), ∀ w ∈ uhpSector c, R₀ ≤ ‖w‖ → P w := by
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_inf_iff.mp h
  obtain ⟨R, -, hRU⟩ := (Filter.hasBasis_cobounded_norm (E := ℂ)).mem_iff.mp hU
  refine ⟨max R 1, le_max_right R 1, fun w hw hnorm ↦ ?_⟩
  exact hUV.symm.subset ⟨hRU ((le_max_left R 1).trans hnorm), hV hw⟩

/-- Any property holding eventually along `cobounded ℂ ⊓ 𝓟 (uhpSector c)` holds for all
`w ∈ uhpSector c` with sufficiently large imaginary part `R₀ ≤ w.im` (`R₀ ≥ 1`). -/
theorem exists_im_ge_of_eventually_cobounded_uhpSector {c : ℝ} {P : ℂ → Prop}
    (h : ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (uhpSector c), P w) :
    ∃ R₀ ≥ (1 : ℝ), ∀ w ∈ uhpSector c, R₀ ≤ w.im → P w := by
  obtain ⟨R₀, hR₀, hP⟩ := exists_norm_ge_of_eventually_cobounded_uhpSector h
  refine ⟨R₀, hR₀, fun w hw hwim ↦ hP w hw ?_⟩
  exact hwim.trans ((le_abs_self w.im).trans (Complex.abs_im_le_norm w))

private lemma norm_nevanlinnaKernel_div_le {c : ℝ} (hc : 0 < c) {w : ℂ} (hw : w ∈ uhpSector c)
    (t : ℝ) :
    ‖TauCeti.nevanlinnaKernel w t / w‖ ≤
      w.im⁻¹ ^ 2 + min (|t| / w.im) (2 * √(1 + c ^ 2)) := by
  have hw_im : 0 < w.im := (mem_uhpSector_iff.mp hw).1
  have hw_re : |w.re| < c * w.im := (mem_uhpSector_iff.mp hw).2
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_im
  have hw_norm_ge : w.im ≤ ‖w‖ := (le_abs_self w.im).trans (Complex.abs_im_le_norm w)
  have hw_norm_le : ‖w‖ ≤ √(1 + c ^ 2) * w.im := by
    have hsq : ‖w‖ ^ 2 ≤ (√(1 + c ^ 2) * w.im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, Real.sq_sqrt (by positivity)]
      have hre2 : w.re ^ 2 ≤ (c * w.im) ^ 2 := by
        rw [← sq_abs w.re]; exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hw_re.le
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg w) (by positivity)).mp hsq
  have htw_ge_im : w.im ≤ ‖(t : ℂ) - w‖ := by
    simpa [abs_of_pos hw_im] using Complex.abs_im_le_norm ((t : ℂ) - w)
  have hnum_le : ‖(1 : ℂ) + (t : ℂ) * w‖ ≤ 1 + |t| * ‖w‖ :=
    (norm_add_le _ _).trans_eq (by simp [Complex.norm_real])
  rw [TauCeti.nevanlinnaKernel_def, div_div, norm_div, norm_mul]
  have hsqrt_ge1 : 1 ≤ √(1 + c ^ 2) := Real.one_le_sqrt.mpr (by linarith [sq_nonneg c])
  have h1 : 1 / (‖(t : ℂ) - w‖ * ‖w‖) ≤ w.im⁻¹ ^ 2 := by
    rw [inv_pow, ← one_div, one_div_le_one_div (mul_pos (lt_of_lt_of_le hw_im htw_ge_im)
      (lt_of_lt_of_le hw_im hw_norm_ge)) (sq_pos_of_pos hw_im), sq]
    exact mul_le_mul htw_ge_im hw_norm_ge hw_im.le (norm_nonneg _)
  rcases le_or_gt |t| (2 * ‖w‖) with ht | ht
  · have h2 : |t| * ‖w‖ / (‖(t : ℂ) - w‖ * ‖w‖) ≤ |t| / w.im := by
      rw [mul_div_mul_right _ _ (norm_ne_zero_iff.mpr hw_ne)]
      exact div_le_div_of_nonneg_left (abs_nonneg t) hw_im htw_ge_im
    have h3 : |t| / w.im ≤ 2 * √(1 + c ^ 2) := by rw [div_le_iff₀ hw_im]; linarith
    calc ‖(1 : ℂ) + (t : ℂ) * w‖ / (‖(t : ℂ) - w‖ * ‖w‖)
        ≤ (1 + |t| * ‖w‖) / (‖(t : ℂ) - w‖ * ‖w‖) :=
          div_le_div_of_nonneg_right hnum_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = 1 / (‖(t : ℂ) - w‖ * ‖w‖) + |t| * ‖w‖ / (‖(t : ℂ) - w‖ * ‖w‖) := add_div _ _ _
      _ ≤ w.im⁻¹ ^ 2 + |t| / w.im := add_le_add h1 h2
      _ = w.im⁻¹ ^ 2 + min (|t| / w.im) (2 * √(1 + c ^ 2)) := by rw [min_eq_left h3]
  · have htw_ge_t : |t| / 2 ≤ ‖(t : ℂ) - w‖ := by
      have h1' := norm_sub_norm_le (t : ℂ) w
      rw [Complex.norm_real, Real.norm_eq_abs] at h1'; linarith
    have h2 : |t| * ‖w‖ / (‖(t : ℂ) - w‖ * ‖w‖) ≤ 2 := by
      rw [mul_div_mul_right _ _ (norm_ne_zero_iff.mpr hw_ne),
        div_le_iff₀ (lt_of_lt_of_le (by linarith [hw_im, hw_norm_ge]) htw_ge_t)]
      linarith
    have hmin_ge : 2 ≤ min (|t| / w.im) (2 * √(1 + c ^ 2)) :=
      le_min (by rw [le_div_iff₀ hw_im]; linarith) (by linarith)
    calc ‖(1 : ℂ) + (t : ℂ) * w‖ / (‖(t : ℂ) - w‖ * ‖w‖)
        ≤ (1 + |t| * ‖w‖) / (‖(t : ℂ) - w‖ * ‖w‖) :=
          div_le_div_of_nonneg_right hnum_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = 1 / (‖(t : ℂ) - w‖ * ‖w‖) + |t| * ‖w‖ / (‖(t : ℂ) - w‖ * ‖w‖) := add_div _ _ _
      _ ≤ w.im⁻¹ ^ 2 + 2 := add_le_add h1 h2
      _ ≤ w.im⁻¹ ^ 2 + min (|t| / w.im) (2 * √(1 + c ^ 2)) := add_le_add le_rfl hmin_ge

private lemma integrable_min_div_tsum {lam C₁ y_min : ℝ} (hlam : 1 < lam) (hC₁ : 0 < C₁)
    (hy_min : 0 < y_min) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hlog : Integrable (fun t : ℝ ↦ Real.log (1 + |t|)) μ) :
    let u : ℝ → ℕ → ℝ → ℝ := fun y k t ↦
      (y * lam ^ k)⁻¹ ^ 2 + min (|t| / (y * lam ^ k)) (2 * √(1 + C₁ ^ 2))
    (∀ y ≥ y_min, ∀ k : ℕ, Integrable (u y k) μ) ∧
      (∀ y ≥ y_min, Summable (fun k : ℕ ↦ ∫ t : ℝ, u y k t ∂μ)) ∧
      Tendsto (fun y : ℝ ↦ ∑' k : ℕ, ∫ t : ℝ, u y k t ∂μ) atTop (𝓝 0) := by
  intro u
  have hlam_pos : 0 < lam := by linarith
  have hlam_inv_lt : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam
  have hlam_inv2_lt : lam⁻¹ ^ 2 < 1 :=
    pow_lt_one₀ (inv_pos.mpr hlam_pos).le hlam_inv_lt two_ne_zero
  have hu_nn : ∀ y k t, 0 < y → 0 ≤ u y k t := fun _ _ _ _ ↦ by dsimp only [u]; positivity
  have hu_int : ∀ y > 0, ∀ k : ℕ, Integrable (u y k) μ := fun y hy k ↦ by
    refine Integrable.of_bound
      ((by dsimp only [u]; fun_prop : Continuous (u y k)).aestronglyMeasurable)
      ((y * lam ^ k)⁻¹ ^ 2 + 2 * √(1 + C₁ ^ 2)) (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_of_nonneg (hu_nn y k t hy)]
    exact add_le_add le_rfl (min_le_right _ _)
  have htsum_bound : ∃ B > 0, ∀ t : ℝ, ∀ N : ℕ,
      ∑ k ∈ Finset.range N, u y_min k t ≤ B * (1 + Real.log (1 + |t|)) := by
    set K₁ : ℝ := 1 + |Real.log y_min| / Real.log lam + (Real.log lam)⁻¹
    set B₀ : ℝ := (y_min ^ 2 * (1 - lam⁻¹ ^ 2))⁻¹ + (1 - lam⁻¹)⁻¹
    set B₁ : ℝ := (y_min ^ 2 * (1 - lam⁻¹ ^ 2))⁻¹ + 2 * √(1 + C₁ ^ 2) * K₁ + (1 - lam⁻¹)⁻¹
    refine ⟨max B₀ B₁ + 1, by positivity, fun t N ↦ ?_⟩
    have hsq_sum : ∑ k ∈ Finset.range N, (y_min * lam ^ k)⁻¹ ^ 2 ≤
        (y_min ^ 2 * (1 - lam⁻¹ ^ 2))⁻¹ := by
      calc ∑ k ∈ Finset.range N, (y_min * lam ^ k)⁻¹ ^ 2
          = y_min⁻¹ ^ 2 * ∑ k ∈ Finset.range N, (lam⁻¹ ^ 2) ^ k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by
              rw [mul_inv, mul_pow, inv_pow, inv_pow, ← pow_mul, mul_comm k 2, pow_mul]; ring
        _ ≤ y_min⁻¹ ^ 2 * (1 - lam⁻¹ ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left (sum_range_pow_le (sq_nonneg _) hlam_inv2_lt N) (sq_nonneg _)
        _ = (y_min ^ 2 * (1 - lam⁻¹ ^ 2))⁻¹ := by rw [inv_pow, mul_inv]
    have hex_k : ∃ k : ℕ, |t| ≤ y_min * lam ^ k := by
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (|t| / y_min) hlam
      exact ⟨k, by rw [div_lt_iff₀ hy_min] at hk; linarith⟩
    classical
    let k₀ : ℕ := Nat.find hex_k
    have hk₀_ge : |t| ≤ y_min * lam ^ k₀ := Nat.find_spec hex_k
    have hk₀_lt : ∀ k < k₀, y_min * lam ^ k < |t| := fun k hk ↦ not_le.mp (Nat.find_min hex_k hk)
    have hmin_tail : ∀ M : ℕ, ∑ j ∈ Finset.range M,
        min (|t| / (y_min * lam ^ (k₀ + j))) (2 * √(1 + C₁ ^ 2)) ≤ (1 - lam⁻¹)⁻¹ := fun M ↦ by
      calc ∑ j ∈ Finset.range M, min (|t| / (y_min * lam ^ (k₀ + j))) (2 * √(1 + C₁ ^ 2))
          ≤ ∑ j ∈ Finset.range M, lam⁻¹ ^ j := Finset.sum_le_sum fun j _ ↦ by
            refine (min_le_left _ _).trans ?_
            rw [pow_add, div_le_iff₀ (mul_pos hy_min (mul_pos (pow_pos hlam_pos k₀)
              (pow_pos hlam_pos j)))]
            calc |t| ≤ y_min * lam ^ k₀ := hk₀_ge
              _ = lam⁻¹ ^ j * (y_min * (lam ^ k₀ * lam ^ j)) := by
                  rw [inv_pow]; field_simp [hlam_pos.ne']
        _ ≤ (1 - lam⁻¹)⁻¹ := sum_range_pow_le (inv_pos.mpr hlam_pos).le hlam_inv_lt M
    rcases le_or_gt |t| y_min with ht_le | ht_gt
    · have hk₀_0 : k₀ = 0 := by rw [Nat.find_eq_zero]; simpa using ht_le
      have hmin_le : ∑ k ∈ Finset.range N, min (|t| / (y_min * lam ^ k)) (2 * √(1 + C₁ ^ 2)) ≤
          (1 - lam⁻¹)⁻¹ := by simpa [hk₀_0] using hmin_tail N
      have hlog_nn : 0 ≤ Real.log (1 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
      calc ∑ k ∈ Finset.range N, u y_min k t
          = ∑ k ∈ Finset.range N, (y_min * lam ^ k)⁻¹ ^ 2 +
              ∑ k ∈ Finset.range N, min (|t| / (y_min * lam ^ k)) (2 * √(1 + C₁ ^ 2)) :=
            Finset.sum_add_distrib
        _ ≤ B₀ := add_le_add hsq_sum hmin_le
        _ ≤ (max B₀ B₁ + 1) * (1 + Real.log (1 + |t|)) := by
            have hB₀_nn : 0 ≤ B₀ := by
              have := sub_pos.mpr hlam_inv2_lt; have := sub_pos.mpr hlam_inv_lt; positivity
            nlinarith [le_max_left B₀ B₁, hB₀_nn, hlog_nn]
    · have hk₀_le : (k₀ : ℝ) ≤ K₁ * (1 + Real.log (1 + |t|)) :=
        nat_find_pow_gt_le hy_min hlam (abs_nonneg t) k₀ fun k hk ↦ (hk₀_lt k hk).le
      have hsplit : ∑ k ∈ Finset.range N, min (|t| / (y_min * lam ^ k)) (2 * √(1 + C₁ ^ 2)) ≤
          2 * √(1 + C₁ ^ 2) * K₁ * (1 + Real.log (1 + |t|)) + (1 - lam⁻¹)⁻¹ := by
        have hsum_split : ∑ k ∈ Finset.range N, min (|t| / (y_min * lam ^ k)) (2 * √(1 + C₁ ^ 2)) ≤
            ∑ k ∈ Finset.range (min N k₀),
              min (|t| / (y_min * lam ^ k)) (2 * √(1 + C₁ ^ 2)) +
            ∑ j ∈ Finset.range (N - k₀),
              min (|t| / (y_min * lam ^ (k₀ + j))) (2 * √(1 + C₁ ^ 2)) := by
          rcases le_or_gt N k₀ with hNk | hNk
          · rw [Nat.sub_eq_zero_of_le hNk, Finset.range_zero, Finset.sum_empty, add_zero,
              min_eq_left hNk]
          · rw [min_eq_right hNk.le, ← Finset.sum_range_add
              (fun k ↦ min (|t| / (y_min * lam ^ k)) (2 * √(1 + C₁ ^ 2))) k₀ (N - k₀),
              Nat.add_sub_cancel' hNk.le]
        have hhead : ∑ k ∈ Finset.range (min N k₀),
            min (|t| / (y_min * lam ^ k)) (2 * √(1 + C₁ ^ 2)) ≤
            2 * √(1 + C₁ ^ 2) * K₁ * (1 + Real.log (1 + |t|)) := by
          calc ∑ k ∈ Finset.range (min N k₀),
                min (|t| / (y_min * lam ^ k)) (2 * √(1 + C₁ ^ 2))
              ≤ ∑ _k ∈ Finset.range (min N k₀), 2 * √(1 + C₁ ^ 2) :=
                Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
            _ = (min N k₀ : ℕ) * (2 * √(1 + C₁ ^ 2)) := by simp
            _ ≤ (k₀ : ℝ) * (2 * √(1 + C₁ ^ 2)) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right N k₀) (by positivity)
            _ ≤ (K₁ * (1 + Real.log (1 + |t|))) * (2 * √(1 + C₁ ^ 2)) :=
                mul_le_mul_of_nonneg_right hk₀_le (by positivity)
            _ = 2 * √(1 + C₁ ^ 2) * K₁ * (1 + Real.log (1 + |t|)) := by ring
        exact hsum_split.trans (add_le_add hhead (hmin_tail (N - k₀)))
      have hlog_nn : 0 ≤ Real.log (1 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
      calc ∑ k ∈ Finset.range N, u y_min k t
          = ∑ k ∈ Finset.range N, (y_min * lam ^ k)⁻¹ ^ 2 +
              ∑ k ∈ Finset.range N, min (|t| / (y_min * lam ^ k)) (2 * √(1 + C₁ ^ 2)) :=
            Finset.sum_add_distrib
        _ ≤ ((y_min ^ 2 * (1 - lam⁻¹ ^ 2))⁻¹ + (1 - lam⁻¹)⁻¹) * (1 + Real.log (1 + |t|)) +
              2 * √(1 + C₁ ^ 2) * K₁ * (1 + Real.log (1 + |t|)) := by
            have hpos1 : 0 < 1 - lam⁻¹ ^ 2 := sub_pos.mpr hlam_inv2_lt
            have hpos2 : 0 < 1 - lam⁻¹ := sub_pos.mpr hlam_inv_lt
            have : (y_min ^ 2 * (1 - lam⁻¹ ^ 2))⁻¹ + (1 - lam⁻¹)⁻¹ ≤
                ((y_min ^ 2 * (1 - lam⁻¹ ^ 2))⁻¹ + (1 - lam⁻¹)⁻¹) * (1 + Real.log (1 + |t|)) :=
              le_mul_of_one_le_right (by positivity) (by linarith)
            linarith [hsq_sum, hsplit]
        _ = B₁ * (1 + Real.log (1 + |t|)) := by ring
        _ ≤ (max B₀ B₁ + 1) * (1 + Real.log (1 + |t|)) :=
            mul_le_mul_of_nonneg_right (by linarith [le_max_right B₀ B₁]) (by linarith)
  obtain ⟨B, hB_pos, hB_bound⟩ := htsum_bound
  have hu_mono : ∀ {y₁ y₂ : ℝ}, 0 < y₁ → y₁ ≤ y₂ → ∀ k t, u y₂ k t ≤ u y₁ k t := by
    intro y₁ y₂ hy₁ hy₁₂ k t
    dsimp only [u]
    refine add_le_add ?_ (min_le_min (div_le_div_of_nonneg_left (abs_nonneg t)
      (mul_pos hy₁ (pow_pos hlam_pos k)) (mul_le_mul_of_nonneg_right hy₁₂
      (pow_nonneg hlam_pos.le k))) le_rfl)
    exact pow_le_pow_left₀ (inv_nonneg.mpr (mul_pos (hy₁.trans_le hy₁₂) (pow_pos hlam_pos k)).le)
      (inv_anti₀ (mul_pos hy₁ (pow_pos hlam_pos k))
        (mul_le_mul_of_nonneg_right hy₁₂ (pow_nonneg hlam_pos.le k))) 2
  have hsum_ymin : Summable (fun k : ℕ ↦ ∫ t : ℝ, u y_min k t ∂μ) := by
    have hton : ∑' k : ℕ, ENNReal.ofReal (∫ t : ℝ, u y_min k t ∂μ) =
        ∫⁻ t : ℝ, ∑' k : ℕ, ENNReal.ofReal (u y_min k t) ∂μ := by
      have hof : ∀ k, ENNReal.ofReal (∫ t : ℝ, u y_min k t ∂μ) =
          ∫⁻ t : ℝ, ENNReal.ofReal (u y_min k t) ∂μ := fun k ↦
        ofReal_integral_eq_lintegral_ofReal (hu_int y_min hy_min k)
          (ae_of_all _ fun t ↦ hu_nn y_min k t hy_min)
      simp_rw [hof]
      exact (lintegral_tsum fun k ↦ (by dsimp only [u]; fun_prop :
        Measurable fun t ↦ ENNReal.ofReal (u y_min k t)).aemeasurable).symm
    have hlt_top : ∑' k : ℕ, ENNReal.ofReal (∫ t : ℝ, u y_min k t ∂μ) < ⊤ := by
      rw [hton]
      have hle_t : ∀ t, ∑' k : ℕ, ENNReal.ofReal (u y_min k t) ≤
          ENNReal.ofReal (B * (1 + Real.log (1 + |t|))) := fun t ↦ by
        refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hu_nn y_min k t hy_min]
        exact ENNReal.ofReal_le_ofReal (hB_bound t N)
      have hint_top := integrable_log_one_add_abs_iff_lintegral.mp hlog
      calc ∫⁻ t : ℝ, ∑' k : ℕ, ENNReal.ofReal (u y_min k t) ∂μ
          ≤ ∫⁻ t : ℝ, ENNReal.ofReal (B * (1 + Real.log (1 + |t|))) ∂μ := lintegral_mono hle_t
        _ = ENNReal.ofReal B * ∫⁻ t : ℝ, ENNReal.ofReal (1 + Real.log (1 + |t|)) ∂μ := by
            rw [← lintegral_const_mul _ (by fun_prop)]
            exact lintegral_congr_ae (ae_of_all _ fun t ↦ ENNReal.ofReal_mul hB_pos.le)
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint_top
    refine summable_of_sum_range_le (fun k ↦ integral_nonneg fun t ↦ hu_nn y_min k t hy_min)
      (c := (∑' k : ℕ, ENNReal.ofReal (∫ t : ℝ, u y_min k t ∂μ)).toReal) fun N ↦ ?_
    rw [← ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ ↦
      integral_nonneg fun t ↦ hu_nn y_min k t hy_min)]
    exact ENNReal.toReal_mono hlt_top.ne (by
      rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ integral_nonneg fun t ↦ hu_nn y_min k t hy_min]
      exact CompleteLattice.summable.sum_le_tsum _ fun _ _ ↦ bot_le)
  have hsum_y : ∀ y ≥ y_min, Summable (fun k : ℕ ↦ ∫ t : ℝ, u y k t ∂μ) := fun y hy ↦
    Summable.of_nonneg_of_le
      (fun k ↦ integral_nonneg fun t ↦ hu_nn y k t (hy_min.trans_le hy))
      (fun k ↦ integral_mono (hu_int y (hy_min.trans_le hy) k) (hu_int y_min hy_min k)
        (fun t ↦ hu_mono hy_min hy k t))
      hsum_ymin
  refine ⟨fun y hy k ↦ hu_int y (hy_min.trans_le hy) k, hsum_y, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hsum_ymin.hasSum.tendsto_sum_nat) (ε / 2) (half_pos hε)
  have htail_N : ∑' k : ℕ, ∫ t : ℝ, u y_min (k + N) t ∂μ < ε / 2 := by
    have h1 := hN N le_rfl
    rw [Real.dist_eq, abs_sub_comm] at h1
    have heq := (eq_sub_of_add_eq' (hsum_ymin.sum_add_tsum_nat_add N)).symm
    have hlt := (abs_lt.mp h1).2
    linarith
  have hfin_lim : Tendsto (fun y : ℝ ↦ ∑ k ∈ Finset.range N, ∫ t : ℝ, u y k t ∂μ)
      atTop (𝓝 0) := by
    have hterm_lim : ∀ k : ℕ,
        Tendsto (fun y : ℝ ↦ ∫ t : ℝ, u y k t ∂μ) atTop (𝓝 0) := fun k ↦ by
      rw [show (0 : ℝ) = ∫ _t : ℝ, (0 : ℝ) ∂μ by simp]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun t ↦ u y_min k t)
        (eventually_ge_atTop y_min |>.mono fun y hy ↦
          (hu_int y (hy_min.trans_le hy) k).aestronglyMeasurable)
        (eventually_ge_atTop y_min |>.mono fun y hy ↦ ae_of_all _ fun t ↦ by
          rw [Real.norm_of_nonneg (hu_nn y k t (hy_min.trans_le hy))]
          exact hu_mono hy_min hy k t)
        (hu_int y_min hy_min k)
        (ae_of_all _ fun t ↦ ?_)
      have h1 : Tendsto (fun y : ℝ ↦ (y * lam ^ k)⁻¹ ^ 2) atTop (𝓝 0) := by
        have hdiv : Tendsto (fun y : ℝ ↦ (y * lam ^ k)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_id.atTop_mul_const (pow_pos hlam_pos k))
        simpa using hdiv.pow 2
      have h2 : Tendsto (fun y : ℝ ↦ min (|t| / (y * lam ^ k)) (2 * √(1 + C₁ ^ 2)))
          atTop (𝓝 0) := by
        have hdiv : Tendsto (fun y : ℝ ↦ |t| / (y * lam ^ k)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_const (pow_pos hlam_pos k))
        have hmin0 : min (0 : ℝ) (2 * √(1 + C₁ ^ 2)) = 0 :=
          min_eq_left (mul_nonneg two_pos.le (Real.sqrt_nonneg _))
        rw [← hmin0]
        exact hdiv.min tendsto_const_nhds
      simpa [u] using h1.add h2
    suffices ∀ M : ℕ, Tendsto (fun y : ℝ ↦ ∑ k ∈ Finset.range M, ∫ t : ℝ, u y k t ∂μ)
        atTop (𝓝 0) from this N
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
      simp only [Finset.sum_range_succ]
      simpa using ih.add (hterm_lim m)
  have hfin_lim' := hfin_lim
  clear hfin_lim
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (hfin_lim'.eventually (Iio_mem_nhds (half_pos hε)))
  refine ⟨max y_min R₁, fun y hy ↦ ?_⟩
  have hy_min' : y_min ≤ y := (le_max_left y_min R₁).trans hy
  have hy_R₁ : R₁ ≤ y := (le_max_right y_min R₁).trans hy
  have hsum_pos : 0 ≤ ∑' k : ℕ, ∫ t : ℝ, u y k t ∂μ :=
    tsum_nonneg fun k ↦ integral_nonneg fun t ↦ hu_nn y k t (hy_min.trans_le hy_min')
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsum_pos, ← (hsum_y y hy_min').sum_add_tsum_nat_add N]
  have htail_y : ∑' k : ℕ, ∫ t : ℝ, u y (k + N) t ∂μ ≤ ∑' k : ℕ, ∫ t : ℝ, u y_min (k + N) t ∂μ :=
    ((hsum_y y hy_min').comp_injective (add_left_injective N)).tsum_le_tsum
      (fun k ↦ integral_mono (hu_int y (hy_min.trans_le hy_min') (k + N))
        (hu_int y_min hy_min (k + N)) fun t ↦ hu_mono hy_min hy_min' (k + N) t)
      (hsum_ymin.comp_injective (add_left_injective N))
  linarith [hR₁ y hy_R₁]

private lemma uhp_dist_step_bounded_on_uhpSector {f : ℂ → ℂ} {lam a : ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ]
    (hf_diff : DifferentiableOn ℂ f {w : ℂ | 0 < w.im})
    (hf_maps : MapsTo f {w : ℂ | 0 < w.im} {w : ℂ | 0 < w.im})
    (hlam : 1 < lam)
    (hslope : ∀ c > 0, Tendsto (fun w ↦ f w / w) (cobounded ℂ ⊓ 𝓟 (uhpSector c)) (𝓝 (lam : ℂ)))
    (hf_rep : ∀ w : ℂ, 0 < w.im →
      f w = (a : ℂ) + (lam : ℂ) * w + ∫ t : ℝ, TauCeti.nevanlinnaKernel w t ∂μ)
    {c : ℝ} (hc : 0 < c) :
    ∃ D : ℝ, ∀ w : ℂ, ∀ hw : w ∈ uhpSector c ∩ {z : ℂ | 1 ≤ z.im},
      dist (⟨f w, hf_maps (mem_uhpSector_iff.mp hw.1).1⟩ : ℍ)
        ⟨w, (mem_uhpSector_iff.mp hw.1).1⟩ ≤ D := by
  obtain ⟨R₀, hR₀, hS_bd⟩ := exists_norm_ge_of_eventually_cobounded_uhpSector
    ((hslope c hc).eventually (Metric.ball_mem_nhds (lam : ℂ) one_pos))
  let K : Set ℂ := closedBall (0 : ℂ) R₀ ∩ {z : ℂ | 1 ≤ z.im}
  have hK_comp : IsCompact K := (isCompact_closedBall (0 : ℂ) R₀).inter_right
    (isClosed_le continuous_const Complex.continuous_im)
  have hK_sub : K ⊆ {z : ℂ | 0 < z.im} := fun z hz ↦ by
    have h1 : 1 ≤ z.im := hz.2; exact lt_of_lt_of_le zero_lt_one h1
  let d_fn : ℂ → ℝ := fun z ↦ 2 * Real.arsinh (dist (f z) z / (2 * √((f z).im * z.im)))
  have hd_cont : ContinuousOn d_fn K := by
    refine ContinuousOn.mul continuousOn_const (Real.continuous_arsinh.comp_continuousOn ?_)
    have hnorm_cont : ContinuousOn (fun z : ℂ ↦ dist (f z) z) K :=
      (((hf_diff.continuousOn.mono hK_sub).sub continuousOn_id).norm).congr
        fun z _ ↦ by rw [Complex.dist_eq]; rfl
    refine hnorm_cont.div (ContinuousOn.mul continuousOn_const ?_) fun z hz ↦ ?_
    · exact ((Complex.continuous_im.comp_continuousOn (hf_diff.continuousOn.mono hK_sub)).mul
        Complex.continuous_im.continuousOn).sqrt
    · have him : 0 < (f z).im * z.im := mul_pos (hf_maps (hK_sub hz)) (hK_sub hz)
      positivity
  obtain ⟨D₁, hD₁⟩ := hK_comp.exists_bound_of_continuousOn hd_cont
  set D₂ : ℝ := √(1 + c ^ 2) / lam + (lam - 1) * √(1 + c ^ 2) / √lam
  refine ⟨max D₁ D₂, fun w hw ↦ ?_⟩
  rcases le_or_gt ‖w‖ R₀ with hw_le | hw_gt
  · have hwK : w ∈ K := ⟨mem_closedBall_zero_iff.mpr hw_le, hw.2⟩
    have heq : dist (⟨f w, hf_maps (mem_uhpSector_iff.mp hw.1).1⟩ : ℍ)
        ⟨w, (mem_uhpSector_iff.mp hw.1).1⟩ = d_fn w := by
      rw [UpperHalfPlane.dist_eq]; rfl
    exact heq.symm ▸ (le_abs_self _).trans ((hD₁ w hwK).trans (le_max_left D₁ D₂))
  · have hw_sec := mem_uhpSector_iff.mp hw.1
    have hw_pos : 0 < w.im := hw_sec.1
    have hfw_pos : 0 < (f w).im := hf_maps hw_pos
    have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_sec
    have hnorm_le : ‖w‖ ≤ √(1 + c ^ 2) * w.im := by
      have hsq : ‖w‖ ^ 2 ≤ (√(1 + c ^ 2) * w.im) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, Real.sq_sqrt (by positivity)]
        have hre2 : w.re ^ 2 ≤ (c * w.im) ^ 2 := by
          rw [← sq_abs w.re]; exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hw_sec.2.le
        nlinarith
      exact (sq_le_sq₀ (norm_nonneg w) (by positivity)).mp hsq
    have him_ge : lam * w.im ≤ (f w).im := uhp_mul_im_le_im hf_rep hw_pos
    have hfw_ball : ‖f w / w - (lam : ℂ)‖ < 1 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hS_bd w hw.1 hw_gt.le
    let wH : ℍ := ⟨w, hw_pos⟩
    let fwH : ℍ := ⟨f w, hfw_pos⟩
    let lwH : ℍ :=
      ⟨(lam : ℂ) * w, by rw [Complex.im_ofReal_mul]; exact mul_pos (by linarith) hw_pos⟩
    have h1 : dist fwH lwH ≤ √(1 + c ^ 2) / lam := by
      have hdist := UpperHalfPlane.dist_le_dist_coe_div_sqrt fwH lwH
      have hcoe : dist (fwH : ℂ) (lwH : ℂ) = ‖f w / w - (lam : ℂ)‖ * ‖w‖ := by
        rw [Complex.dist_eq, ← norm_mul, sub_mul, div_mul_cancel₀ _ hw_ne]
      have hden : lam * w.im ≤ √(fwH.im * lwH.im) := by
        have hlw_im : lwH.im = lam * w.im := by simp [lwH]
        have hfw_im : lam * w.im ≤ fwH.im := him_ge
        have hlw_nn : 0 ≤ lam * w.im := mul_nonneg (by linarith) hw_pos.le
        rw [hlw_im]
        exact Real.le_sqrt_of_sq_le
          ((mul_le_mul_of_nonneg_right hfw_im hlw_nn).trans_eq' (sq (lam * w.im)).symm)
      calc dist fwH lwH ≤ (‖f w / w - (lam : ℂ)‖ * ‖w‖) / √(fwH.im * lwH.im) := by
            simpa [hcoe] using hdist
        _ ≤ (1 * (√(1 + c ^ 2) * w.im)) / (lam * w.im) :=
            div_le_div₀ (by positivity)
              (mul_le_mul hfw_ball.le hnorm_le (norm_nonneg _) zero_le_one)
              (mul_pos (by linarith) hw_pos) hden
        _ = √(1 + c ^ 2) / lam := by field_simp [hw_pos.ne', (by linarith : lam ≠ 0)]
    have h2 : dist lwH wH ≤ (lam - 1) * √(1 + c ^ 2) / √lam := by
      have hdist := UpperHalfPlane.dist_le_dist_coe_div_sqrt lwH wH
      have hcoe : dist (lwH : ℂ) (wH : ℂ) = (lam - 1) * ‖w‖ := by
        rw [Complex.dist_eq, show (lwH : ℂ) - (wH : ℂ) = ((lam - 1 : ℝ) : ℂ) * w by
          dsimp only [lwH, wH]; push_cast; ring, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
      have hden : √(lwH.im * wH.im) = √lam * w.im := by
        have hlw_im : lwH.im = lam * w.im := by simp [lwH]
        have hwH_im : wH.im = w.im := rfl
        rw [hlw_im, hwH_im, show lam * w.im * w.im = lam * w.im ^ 2 by ring,
          Real.sqrt_mul (by linarith), Real.sqrt_sq hw_pos.le]
      calc dist lwH wH ≤ ((lam - 1) * ‖w‖) / (√lam * w.im) := by simpa [hcoe, hden] using hdist
        _ ≤ ((lam - 1) * (√(1 + c ^ 2) * w.im)) / (√lam * w.im) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hnorm_le (by linarith)) (by positivity)
        _ = (lam - 1) * √(1 + c ^ 2) / √lam := by
            field_simp [hw_pos.ne', (Real.sqrt_pos.mpr (by linarith : 0 < lam)).ne']
    exact (dist_triangle fwH lwH wH).trans ((add_le_add h1 h2).trans (le_max_right D₁ D₂))

private lemma uhp_koenigs_seq_bound {f : ℂ → ℂ} {lam a : ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hlam : 1 < lam)
    (hf_maps : MapsTo f {w : ℂ | 0 < w.im} {w : ℂ | 0 < w.im})
    (hf_rep : ∀ w : ℂ, 0 < w.im →
      f w = (a : ℂ) + (lam : ℂ) * w + ∫ t : ℝ, TauCeti.nevanlinnaKernel w t ∂μ)
    (hlog : Integrable (fun t : ℝ ↦ Real.log (1 + |t|)) μ)
    {S : Set ℂ} (hS_uhp : S ⊆ {w : ℂ | 0 < w.im}) {y_min C₁ : ℝ} (hy_min : 0 < y_min)
    (hC₁ : 0 < C₁) (hS_im : ∀ w ∈ S, y_min ≤ w.im)
    (hS_sec : ∀ w ∈ S, ∀ k : ℕ, f^[k] w ∈ uhpSector C₁) :
    let u : ℝ → ℕ → ℝ → ℝ := fun y k t ↦
      (y * lam ^ k)⁻¹ ^ 2 + min (|t| / (y * lam ^ k)) (2 * √(1 + C₁ ^ 2))
    let M : ℝ → ℕ → ℝ := fun y k ↦ |a| / (lam * y * lam ^ k) + lam⁻¹ * ∫ t : ℝ, u y k t ∂μ
    (∀ y ≥ y_min, Summable (M y)) ∧
      Tendsto (fun y : ℝ ↦ ∑' k : ℕ, M y k) atTop (𝓝 0) ∧
      (∀ y ≥ y_min, ∀ k : ℕ, 0 ≤ M y k) ∧
      (∀ k : ℕ, ∀ w ∈ S, ‖f^[k + 1] w / ((lam : ℂ) * f^[k] w) - 1‖ ≤ M y_min k) := by
  intro u M
  obtain ⟨hu_int, hsum_u, hu_tend⟩ := integrable_min_div_tsum hlam hC₁ hy_min hlog
  have hlam_pos : 0 < lam := by linarith
  have hlam_inv_lt : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam
  have hM_nn : ∀ y ≥ y_min, ∀ k : ℕ, 0 ≤ M y k := fun y hy k ↦ by
    dsimp only [M]
    have h1 : 0 ≤ |a| / (lam * y * lam ^ k) :=
      div_nonneg (abs_nonneg a) (mul_nonneg (mul_nonneg hlam_pos.le (hy_min.trans_le hy).le)
        (pow_nonneg hlam_pos.le k))
    have h2 : 0 ≤ lam⁻¹ * ∫ t : ℝ, u y k t ∂μ := by
      have hy_pos : 0 < y := hy_min.trans_le hy
      exact mul_nonneg (inv_pos.mpr hlam_pos).le
        (integral_nonneg fun t ↦ by dsimp only [u]; positivity)
    linarith
  have hM_sum : ∀ y ≥ y_min, Summable (M y) := fun y hy ↦ by
    have h1 : Summable (fun k : ℕ ↦ (|a| / (lam * y)) * lam⁻¹ ^ k) :=
      (summable_geometric_of_lt_one (inv_pos.mpr hlam_pos).le hlam_inv_lt).mul_left _
    have h1' : Summable (fun k : ℕ ↦ |a| / (lam * y * lam ^ k)) :=
      h1.congr fun k ↦ by rw [inv_pow]; ring
    exact h1'.add ((hsum_u y hy).mul_left lam⁻¹)
  have hM_tend : Tendsto (fun y : ℝ ↦ ∑' k : ℕ, M y k) atTop (𝓝 0) := by
    have htsum_eq : ∀ y ≥ y_min, ∑' k : ℕ, M y k =
        (|a| / (lam * y)) * (1 - lam⁻¹)⁻¹ + lam⁻¹ * ∑' k : ℕ, ∫ t : ℝ, u y k t ∂μ := fun y hy ↦ by
      have h1 : Summable (fun k : ℕ ↦ |a| / (lam * y * lam ^ k)) := by
        refine ((summable_geometric_of_lt_one (inv_pos.mpr hlam_pos).le hlam_inv_lt).mul_left
          (|a| / (lam * y))).congr fun k ↦ by rw [inv_pow]; ring
      have h2 : Summable (fun k : ℕ ↦ lam⁻¹ * ∫ t : ℝ, u y k t ∂μ) := (hsum_u y hy).mul_left lam⁻¹
      rw [h1.tsum_add h2, tsum_mul_left]
      congr 1
      calc ∑' k : ℕ, |a| / (lam * y * lam ^ k)
          = ∑' k : ℕ, (|a| / (lam * y)) * lam⁻¹ ^ k := tsum_congr fun k ↦ by rw [inv_pow]; ring
        _ = (|a| / (lam * y)) * ∑' k : ℕ, lam⁻¹ ^ k := tsum_mul_left
        _ = (|a| / (lam * y)) * (1 - lam⁻¹)⁻¹ := by
            rw [tsum_geometric_of_lt_one (inv_pos.mpr hlam_pos).le hlam_inv_lt]
    have hfirst : Tendsto (fun y : ℝ ↦ (|a| / (lam * y)) * (1 - lam⁻¹)⁻¹) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun y : ℝ ↦ |a| / (lam * y)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop hlam_pos)
      simpa using hdiv.mul_const (1 - lam⁻¹)⁻¹
    have hu_tend' : Tendsto (fun y : ℝ ↦ lam⁻¹ * ∑' k : ℕ, ∫ t : ℝ, u y k t ∂μ) atTop (𝓝 0) := by
      simpa only [mul_zero] using hu_tend.const_mul lam⁻¹
    have hlim0 := hfirst.add hu_tend'
    rw [add_zero] at hlim0
    exact hlim0.congr' (eventually_ge_atTop y_min |>.mono fun y hy ↦ (htsum_eq y hy).symm)
  refine ⟨hM_sum, hM_tend, hM_nn, fun k w hw ↦ ?_⟩
  have hwk_sec := hS_sec w hw k
  have hwk_im : y_min * lam ^ k ≤ (f^[k] w).im := by
    have him_ge : ∀ m : ℕ, lam ^ m * w.im ≤ (f^[m] w).im := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        calc lam ^ (m + 1) * w.im = lam * (lam ^ m * w.im) := by ring
          _ ≤ lam * (f^[m] w).im := mul_le_mul_of_nonneg_left ih hlam_pos.le
          _ ≤ (f (f^[m] w)).im := uhp_mul_im_le_im hf_rep (hf_maps.iterate m (hS_uhp hw))
    calc y_min * lam ^ k ≤ w.im * lam ^ k :=
          mul_le_mul_of_nonneg_right (hS_im w hw) (pow_nonneg hlam_pos.le k)
      _ = lam ^ k * w.im := by ring
      _ ≤ (f^[k] w).im := him_ge k
  have hwk_im_pos : 0 < (f^[k] w).im := (mem_uhpSector_iff.mp hwk_sec).1
  have hwk_ne : f^[k] w ≠ 0 := fun h ↦ by simp [h] at hwk_im_pos
  have hlam_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_pos.ne'
  have hdiv_eq : f^[k + 1] w / ((lam : ℂ) * f^[k] w) - 1 =
      (a : ℂ) / ((lam : ℂ) * f^[k] w) +
        (lam : ℂ)⁻¹ * ∫ t : ℝ, TauCeti.nevanlinnaKernel (f^[k] w) t / f^[k] w ∂μ := by
    rw [Function.iterate_succ_apply', hf_rep (f^[k] w) hwk_im_pos,
      integral_div (f^[k] w) (fun t ↦ TauCeti.nevanlinnaKernel (f^[k] w) t) (μ := μ)]
    field_simp [hlam_ne, hwk_ne]
    ring
  rw [hdiv_eq]
  have hnorm_w_ge : y_min * lam ^ k ≤ ‖f^[k] w‖ :=
    hwk_im.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have h1 : ‖(a : ℂ) / ((lam : ℂ) * f^[k] w)‖ ≤ |a| / (lam * y_min * lam ^ k) := by
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg hlam_pos.le]
    calc |a| / (lam * ‖f^[k] w‖) ≤ |a| / (lam * (y_min * lam ^ k)) :=
          div_le_div_of_nonneg_left (abs_nonneg a) (by positivity)
            (mul_le_mul_of_nonneg_left hnorm_w_ge hlam_pos.le)
      _ = |a| / (lam * y_min * lam ^ k) := by ring
  have hint_ker : Integrable (fun t : ℝ ↦ ‖TauCeti.nevanlinnaKernel (f^[k] w) t / f^[k] w‖) μ :=
    ((TauCeti.integrable_nevanlinnaKernel hwk_im_pos μ).div_const (f^[k] w)).norm
  have h2 : ‖(lam : ℂ)⁻¹ * ∫ t : ℝ, TauCeti.nevanlinnaKernel (f^[k] w) t / f^[k] w ∂μ‖ ≤
      lam⁻¹ * ∫ t : ℝ, u y_min k t ∂μ := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hlam_pos).le
    refine (norm_integral_le_integral_norm _).trans (integral_mono hint_ker (hu_int y_min le_rfl k)
      fun t ↦ ?_)
    refine (norm_nevanlinnaKernel_div_le hC₁ hwk_sec t).trans ?_
    dsimp only [u]
    have hinv_le : (f^[k] w).im⁻¹ ≤ (y_min * lam ^ k)⁻¹ := inv_anti₀ (by positivity) hwk_im
    refine add_le_add (pow_le_pow_left₀ (by positivity) hinv_le 2) ?_
    exact min_le_min (div_le_div_of_nonneg_left (abs_nonneg t) (by positivity) hwk_im) le_rfl
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- Construction and properties of the normalized Koenigs linearizer `Ψ(w) = lim f^[n] w / lam ^ n`
under logarithmic integrability of the Nevanlinna measure `μ`. -/
theorem uhp_koenigs_linearizer_spec {f : ℂ → ℂ} {lam a : ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ]
    (hf_diff : DifferentiableOn ℂ f {w : ℂ | 0 < w.im})
    (hf_maps : MapsTo f {w : ℂ | 0 < w.im} {w : ℂ | 0 < w.im})
    (hlam : 1 < lam)
    (hslope : ∀ c > 0, Tendsto (fun w ↦ f w / w) (cobounded ℂ ⊓ 𝓟 (uhpSector c)) (𝓝 (lam : ℂ)))
    (hf_rep : ∀ w : ℂ, 0 < w.im →
      f w = (a : ℂ) + (lam : ℂ) * w + ∫ t : ℝ, TauCeti.nevanlinnaKernel w t ∂μ)
    (hlog : Integrable (fun t : ℝ ↦ Real.log (1 + |t|)) μ) :
    ∃ Ψ : ℂ → ℂ, DifferentiableOn ℂ Ψ {w : ℂ | 0 < w.im} ∧
      (∀ w : ℂ, 0 < w.im → w.im ≤ (Ψ w).im) ∧
      (∀ w : ℂ, 0 < w.im → Ψ (f w) = (lam : ℂ) * Ψ w) ∧
      (∀ c > 0, Tendsto (fun w ↦ Ψ w / w) (cobounded ℂ ⊓ 𝓟 (uhpSector c)) (𝓝 1)) := by
  have hlam_pos : 0 < lam := by linarith
  have hlam_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_pos.ne'
  let Q : ℕ → ℂ → ℂ := fun n w ↦ f^[n] w / ((lam : ℂ) ^ n * w)
  let Δ : ℕ → ℂ → ℂ := fun k w ↦ Q (k + 1) w - Q k w
  let Ψ : ℂ → ℂ := fun w ↦ w * (1 + ∑' k : ℕ, Δ k w)
  have hQ_sum : ∀ (n : ℕ) {w : ℂ}, 0 < w.im →
      1 + ∑ k ∈ Finset.range n, Δ k w = Q n w := fun n w hw ↦ by
    have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
    have hQ0 : Q 0 w = 1 := by simp [Q, div_self hw0]
    dsimp only [Δ]
    rw [Finset.sum_range_sub (fun k ↦ Q k w) n, hQ0]
    ring
  have hQ_step : ∀ (k : ℕ) {w : ℂ}, 0 < w.im →
      Δ k w = (f^[k + 1] w / ((lam : ℂ) * f^[k] w) - 1) * Q k w := fun k w hw ↦ by
    have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
    have hwk0 : f^[k] w ≠ 0 := fun h ↦ by have := hf_maps.iterate k hw; simp [h] at this
    dsimp only [Δ, Q]; rw [pow_succ']; field_simp [hlam_ne, hw0, hwk0]
  have hprod_bound : ∀ {S : Set ℂ} {M : ℕ → ℝ}, (∀ k, 0 ≤ M k) → Summable M →
      (∀ k, ∀ w ∈ S, ‖f^[k + 1] w / ((lam : ℂ) * f^[k] w) - 1‖ ≤ M k) →
      ∀ (k : ℕ) {w : ℂ}, w ∈ S → 0 < w.im →
      ‖Q k w‖ ≤ Real.exp (∑' j : ℕ, M j) ∧
        ‖Δ k w‖ ≤ Real.exp (∑' j : ℕ, M j) * M k := by
    intro S M hM_nn hM_sum hbd k w hwS hw_im
    have hQ_le : ∀ n : ℕ, ‖Q n w‖ ≤ Real.exp (∑' j : ℕ, M j) := fun n ↦ by
      have hprod : ‖Q n w‖ ≤ ∏ j ∈ Finset.range n, (1 + M j) := by
        induction n with
        | zero =>
          have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw_im
          simp [Q, div_self hw0]
        | succ n ih =>
          have h1 : Q (n + 1) w = Q n w * (1 + (f^[n + 1] w / ((lam : ℂ) * f^[n] w) - 1)) := by
            have h := hQ_step n hw_im; dsimp only [Δ] at h; linear_combination h
          rw [h1, norm_mul, Finset.prod_range_succ]
          refine mul_le_mul ih ?_ (norm_nonneg _)
            (Finset.prod_nonneg fun j _ ↦ by linarith [hM_nn j])
          exact (norm_add_le _ _).trans (by simpa using hbd n w hwS)
      calc ‖Q n w‖ ≤ ∏ j ∈ Finset.range n, (1 + M j) := hprod
        _ ≤ ∏ j ∈ Finset.range n, Real.exp (M j) :=
            Finset.prod_le_prod₀ (fun j _ ↦ by linarith [hM_nn j])
              (fun j _ ↦ by linarith [Real.add_one_le_exp (M j)])
        _ = Real.exp (∑ j ∈ Finset.range n, M j) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp (∑' j : ℕ, M j) :=
            Real.exp_le_exp.mpr (hM_sum.sum_le_tsum _ fun j _ ↦ hM_nn j)
    refine ⟨hQ_le k, ?_⟩
    rw [hQ_step k hw_im, norm_mul, mul_comm (Real.exp _)]
    exact mul_le_mul (hbd k w hwS) (hQ_le k) (norm_nonneg _) (hM_nn k)
  have hQ_tend_pt : ∀ w : ℂ, 0 < w.im →
      Tendsto (fun n : ℕ ↦ f^[n] w / (lam : ℂ) ^ n) atTop (𝓝 (Ψ w)) := by
    intro w hw
    set C_in : ℝ := |w.re| / w.im + 1
    have hC_in : 0 < C_in := by positivity
    have hw_sec : {w} ⊆ uhpSector C_in := singleton_subset_iff.mpr <| by
      rw [mem_uhpSector_iff]; refine ⟨hw, ?_⟩
      dsimp only [C_in]; rw [add_mul, div_mul_cancel₀ _ hw.ne']; linarith
    obtain ⟨C₁, hC₁, hsec⟩ := uhp_orbit_sector_uniform hf_diff hf_maps hlam
      (fun z hz ↦ uhp_mul_im_le_im hf_rep hz) (singleton_subset_iff.mpr hw) hC_in hw_sec
      (D := dist (⟨f w, hf_maps hw⟩ : ℍ) ⟨w, hw⟩)
      (fun z hz ↦ by obtain rfl := mem_singleton_iff.mp hz; rfl)
    obtain ⟨hM_sum, _, hM_nn, hM_bd⟩ := uhp_koenigs_seq_bound hlam hf_maps hf_rep hlog
      (singleton_subset_iff.mpr hw) hw hC₁
      (fun z hz ↦ by obtain rfl := mem_singleton_iff.mp hz; rfl)
      (fun z hz ↦ by obtain rfl := mem_singleton_iff.mp hz; exact hsec z (mem_singleton z))
    let M_w : ℕ → ℝ := fun k ↦ |a| / (lam * w.im * lam ^ k) +
      lam⁻¹ * ∫ t : ℝ,
        ((w.im * lam ^ k)⁻¹ ^ 2 + min (|t| / (w.im * lam ^ k)) (2 * √(1 + C₁ ^ 2))) ∂μ
    have hΔ_sum : Summable (fun k : ℕ ↦ ‖Δ k w‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        ((hM_sum w.im le_rfl).mul_left (Real.exp (∑' j : ℕ, M_w j)))
      exact (hprod_bound (hM_nn w.im le_rfl) (hM_sum w.im le_rfl) hM_bd k (mem_singleton w) hw).2
    have hQ_tend : Tendsto (fun n : ℕ ↦ Q n w) atTop (𝓝 (1 + ∑' k : ℕ, Δ k w)) :=
      (tendsto_const_nhds.add hΔ_sum.of_norm.hasSum.tendsto_sum_nat).congr fun n ↦ hQ_sum n hw
    refine (hQ_tend.const_mul w).congr fun n ↦ ?_
    have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
    dsimp only [Q]; field_simp [hw0, hlam_ne]
  have hΨ_diff : DifferentiableOn ℂ Ψ {w : ℂ | 0 < w.im} := by
    have hloc : TendstoLocallyUniformlyOn (fun n w ↦ f^[n] w / (lam : ℂ) ^ n) Ψ atTop
        {w : ℂ | 0 < w.im} := by
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact UpperHalfPlane.isOpen_upperHalfPlaneSet]
      intro K hK_sub hK_comp
      rcases K.eq_empty_or_nonempty with rfl | hK_ne
      · simp [TendstoUniformlyOn]
      obtain ⟨w_min, hw_min_K, hw_min⟩ :=
        hK_comp.exists_isMinOn hK_ne Complex.continuous_im.continuousOn
      set y_min : ℝ := w_min.im
      have hy_min : 0 < y_min := hK_sub hw_min_K
      obtain ⟨B_re, hB_re⟩ := hK_comp.exists_bound_of_continuousOn
        Complex.continuous_re.continuousOn
      set C_in : ℝ := B_re / y_min + 1
      have hC_in : 0 < C_in := by
        have h0 : 0 ≤ B_re := (norm_nonneg (w_min.re)).trans (hB_re w_min hw_min_K)
        positivity
      have hK_sec : K ⊆ uhpSector C_in := fun w hwK ↦ by
        rw [mem_uhpSector_iff]; refine ⟨hK_sub hwK, ?_⟩
        have hre : |w.re| ≤ B_re := by simpa [Real.norm_eq_abs] using hB_re w hwK
        have him : y_min ≤ w.im := hw_min hwK
        dsimp only [C_in]
        have hle1 : B_re / y_min * y_min ≤ B_re / y_min * w.im :=
          mul_le_mul_of_nonneg_left him (div_nonneg ((abs_nonneg w.re).trans hre) hy_min.le)
        rw [div_mul_cancel₀ _ hy_min.ne'] at hle1
        linarith [show 0 < w.im from hK_sub hwK]
      let step_dist : ℂ → ℝ := fun w ↦
        2 * Real.arsinh (dist (f w) w / (2 * √((f w).im * w.im)))
      have hd_cont : ContinuousOn step_dist K := by
        refine ContinuousOn.mul continuousOn_const (Real.continuous_arsinh.comp_continuousOn ?_)
        have hnorm_cont : ContinuousOn (fun w : ℂ ↦ dist (f w) w) K :=
          (((hf_diff.continuousOn.mono hK_sub).sub continuousOn_id).norm).congr
            fun w _ ↦ by rw [Complex.dist_eq]; rfl
        refine hnorm_cont.div (ContinuousOn.mul continuousOn_const ?_) fun w hwK ↦ ?_
        · exact ((Complex.continuous_im.comp_continuousOn (hf_diff.continuousOn.mono hK_sub)).mul
            Complex.continuous_im.continuousOn).sqrt
        · have him : 0 < (f w).im * w.im := mul_pos (hf_maps (hK_sub hwK)) (hK_sub hwK)
          positivity
      obtain ⟨D_K, hD_K⟩ := hK_comp.exists_bound_of_continuousOn hd_cont
      obtain ⟨C₁, hC₁, hsec⟩ := uhp_orbit_sector_uniform hf_diff hf_maps hlam
        (fun z hz ↦ uhp_mul_im_le_im hf_rep hz) hK_sub hC_in hK_sec fun w hwK ↦ by
          have heq : dist (⟨f w, hf_maps (hK_sub hwK)⟩ : ℍ) ⟨w, hK_sub hwK⟩ = step_dist w := by
            rw [UpperHalfPlane.dist_eq]; rfl
          exact heq.symm ▸ (le_abs_self _).trans (hD_K w hwK)
      obtain ⟨hM_sum, _, hM_nn, hM_bd⟩ := uhp_koenigs_seq_bound hlam hf_maps hf_rep hlog
        hK_sub hy_min hC₁ (fun w hwK ↦ hw_min hwK) hsec
      have hQ_unif := tendstoUniformlyOn_tsum_nat ((hM_sum y_min le_rfl).mul_left
        (Real.exp (∑' j : ℕ, _))) (f := Δ) (s := K) fun k w hwK ↦
        (hprod_bound (hM_nn y_min le_rfl) (hM_sum y_min le_rfl) hM_bd k hwK (hK_sub hwK)).2
      obtain ⟨B_norm, hB_norm⟩ := hK_comp.exists_bound_of_continuousOn continuousOn_id
      have hB_nn : 0 ≤ B_norm := (norm_nonneg w_min).trans (hB_norm w_min hw_min_K)
      rw [Metric.tendstoUniformlyOn_iff] at hQ_unif ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hQ_unif (ε / (B_norm + 1)) (by positivity))
      refine eventually_atTop.mpr ⟨N, fun n hn w hwK ↦ ?_⟩
      have hdist_Q := hN n hn w hwK
      have hsub : Ψ w - f^[n] w / (lam : ℂ) ^ n =
          w * ((1 + ∑' k : ℕ, Δ k w) - (1 + ∑ k ∈ Finset.range n, Δ k w)) := by
        rw [hQ_sum n (hK_sub hwK)]
        have hw0 : w ≠ 0 := fun h ↦ by have := hK_sub hwK; simp [h] at this
        dsimp only [Ψ, Q]; field_simp [hw0, hlam_ne]
      rw [dist_eq_norm, hsub, norm_mul]
      rw [dist_eq_norm] at hdist_Q
      calc ‖w‖ * ‖(1 + ∑' k : ℕ, Δ k w) - (1 + ∑ k ∈ Finset.range n, Δ k w)‖
          = ‖w‖ * ‖(∑' k : ℕ, Δ k w) - (∑ k ∈ Finset.range n, Δ k w)‖ := by congr 2; ring
        _ ≤ B_norm * ‖(∑' k : ℕ, Δ k w) - (∑ k ∈ Finset.range n, Δ k w)‖ :=
            mul_le_mul_of_nonneg_right (hB_norm w hwK) (norm_nonneg _)
        _ ≤ B_norm * (ε / (B_norm + 1)) := by
            have := mul_le_mul_of_nonneg_left hdist_Q.le hB_nn
            nlinarith [hdist_Q, hB_nn, show 0 < B_norm + 1 by positivity]
        _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    refine hloc.differentiableOn (Eventually.of_forall fun n ↦ ?_)
      UpperHalfPlane.isOpen_upperHalfPlaneSet
    have hit_diff : ∀ m : ℕ, DifferentiableOn ℂ (f^[m]) {w : ℂ | 0 < w.im} := fun m ↦ by
      induction m with
      | zero => exact differentiableOn_id
      | succ m ih => rw [Function.iterate_succ']; exact hf_diff.comp ih (hf_maps.iterate m)
    exact (hit_diff n).div_const ((lam : ℂ) ^ n)
  have hΨ_im : ∀ w : ℂ, 0 < w.im → w.im ≤ (Ψ w).im := fun w hw ↦ by
    have him_le : ∀ n : ℕ, w.im ≤ (f^[n] w / (lam : ℂ) ^ n).im := fun n ↦ by
      have him_n : lam ^ n * w.im ≤ (f^[n] w).im := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          calc lam ^ (n + 1) * w.im = lam * (lam ^ n * w.im) := by ring
            _ ≤ lam * (f^[n] w).im := mul_le_mul_of_nonneg_left ih hlam_pos.le
            _ ≤ (f (f^[n] w)).im := uhp_mul_im_le_im hf_rep (hf_maps.iterate n hw)
      have heq_im : (f^[n] w / (lam : ℂ) ^ n).im = (f^[n] w).im / lam ^ n := by
        rw [show (lam : ℂ) ^ n = ((lam ^ n : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_im]
      rw [heq_im, le_div_iff₀ (pow_pos hlam_pos n)]
      linarith
    exact ge_of_tendsto ((Complex.continuous_im.tendsto (Ψ w)).comp (hQ_tend_pt w hw))
      (Eventually.of_forall him_le)
  have hΨ_eq : ∀ w : ℂ, 0 < w.im → Ψ (f w) = (lam : ℂ) * Ψ w := fun w hw ↦ by
    have h1 := hQ_tend_pt (f w) (hf_maps hw)
    have h2 : Tendsto (fun n : ℕ ↦ (lam : ℂ) * (f^[n + 1] w / (lam : ℂ) ^ (n + 1))) atTop
        (𝓝 ((lam : ℂ) * Ψ w)) :=
      ((hQ_tend_pt w hw).comp (tendsto_add_atTop_nat 1)).const_mul (lam : ℂ)
    have heq : (fun n : ℕ ↦ f^[n] (f w) / (lam : ℂ) ^ n) =
        fun n : ℕ ↦ (lam : ℂ) * (f^[n + 1] w / (lam : ℂ) ^ (n + 1)) := by
      ext n; rw [Function.iterate_succ_apply, pow_succ']; field_simp [hlam_ne]
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hΨ_lim : ∀ c > 0, Tendsto (fun w ↦ Ψ w / w) (cobounded ℂ ⊓ 𝓟 (uhpSector c)) (𝓝 1) := by
    intro c hc
    obtain ⟨D, hD⟩ := uhp_dist_step_bounded_on_uhpSector hf_diff hf_maps hlam hslope hf_rep hc
    let S₀ : Set ℂ := uhpSector c ∩ {z : ℂ | 1 ≤ z.im}
    have hS₀_uhp : S₀ ⊆ {w : ℂ | 0 < w.im} := fun _ hz ↦ (mem_uhpSector_iff.mp hz.1).1
    obtain ⟨C₁, hC₁, hsec⟩ := uhp_orbit_sector_uniform hf_diff hf_maps hlam
      (fun z hz ↦ uhp_mul_im_le_im hf_rep hz) hS₀_uhp hc (fun _ hz ↦ hz.1) hD
    obtain ⟨hM_sum, hM_tend, hM_nn, _⟩ := uhp_koenigs_seq_bound hlam hf_maps hf_rep hlog
      hS₀_uhp one_pos hC₁ (fun _ hz ↦ hz.2) hsec
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hex_δ : ∃ δ > 0, Real.exp δ * δ < ε := by
      have hcont : ContinuousAt (fun x : ℝ ↦ Real.exp x * x) 0 :=
        Real.continuous_exp.continuousAt.mul continuousAt_id
      have hlim : Tendsto (fun x : ℝ ↦ Real.exp x * x) (𝓝 0) (𝓝 0) := by
        simpa only [mul_zero] using hcont.tendsto
      obtain ⟨η, hη, hη_lt⟩ := Metric.tendsto_nhds_nhds.mp hlim ε hε
      refine ⟨min (η / 2) 1, by positivity, ?_⟩
      have hd : dist (min (η / 2) 1) 0 < η := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
        exact (min_le_left _ _).trans_lt (half_lt_self hη)
      simpa [Real.dist_eq] using (le_abs_self _).trans_lt (hη_lt hd)
    obtain ⟨δ, hδ_pos, hδ_lt⟩ := hex_δ
    obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (hM_tend.eventually (Metric.ball_mem_nhds 0 hδ_pos))
    set R : ℝ := max 1 R₁
    have hR1 : 1 ≤ R := le_max_left 1 R₁
    let M_R : ℕ → ℝ := fun k ↦ |a| / (lam * R * lam ^ k) +
      lam⁻¹ * ∫ t : ℝ,
        ((R * lam ^ k)⁻¹ ^ 2 + min (|t| / (R * lam ^ k)) (2 * √(1 + C₁ ^ 2))) ∂μ
    have htsum_nn : 0 ≤ ∑' k : ℕ, M_R k := by
      have h0 := (hM_sum R hR1).sum_le_tsum ∅ fun k _ ↦ hM_nn R hR1 k
      simpa only [Finset.sum_empty] using h0
    have hR_sum_lt : ∑' k : ℕ, M_R k < δ := by
      have h := hR₁ R (le_max_right 1 R₁)
      change dist (∑' k : ℕ, M_R k) 0 < δ at h
      rw [Real.dist_eq, sub_zero, abs_of_nonneg htsum_nn] at h
      exact h
    let S_R : Set ℂ := uhpSector c ∩ {z : ℂ | R ≤ z.im}
    have hS_R_uhp : S_R ⊆ {w : ℂ | 0 < w.im} := fun _ hz ↦ (mem_uhpSector_iff.mp hz.1).1
    have hS_R_sec : ∀ w ∈ S_R, ∀ k : ℕ, f^[k] w ∈ uhpSector C₁ := fun w hw ↦
      hsec w ⟨hw.1, hR1.trans hw.2⟩
    obtain ⟨_, _, _, hM_R_bd⟩ := uhp_koenigs_seq_bound hlam hf_maps hf_rep hlog
      hS_R_uhp (by positivity : 0 < R) hC₁ (fun _ hz ↦ hz.2) hS_R_sec
    filter_upwards [mem_inf_of_right (mem_principal_self _),
      (tendsto_im_atTop_of_cobounded_uhpSector c).eventually_ge_atTop R] with w hw_sec hw_im
    have hw_S_R : w ∈ S_R := ⟨hw_sec, hw_im⟩
    have hw_pos : 0 < w.im := (mem_uhpSector_iff.mp hw_sec).1
    have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw_pos
    have hΔ_sum : Summable (fun k : ℕ ↦ ‖Δ k w‖) := Summable.of_nonneg_of_le
      (fun _ ↦ norm_nonneg _)
      (fun k ↦ (hprod_bound (hM_nn R hR1) (hM_sum R hR1) hM_R_bd k hw_S_R hw_pos).2)
      ((hM_sum R hR1).mul_left (Real.exp (∑' j : ℕ, M_R j)))
    have hΨ_div : Ψ w / w - 1 = ∑' k : ℕ, Δ k w := by
      dsimp only [Ψ]; field_simp [hw0]; ring
    rw [dist_eq_norm, hΨ_div]
    calc ‖∑' k : ℕ, Δ k w‖ ≤ ∑' k : ℕ, ‖Δ k w‖ := norm_tsum_le_tsum_norm hΔ_sum
      _ ≤ ∑' k : ℕ, Real.exp (∑' j : ℕ, M_R j) * M_R k := hΔ_sum.tsum_le_tsum
          (fun k ↦ (hprod_bound (hM_nn R hR1) (hM_sum R hR1) hM_R_bd k hw_S_R hw_pos).2)
          ((hM_sum R hR1).mul_left (Real.exp (∑' j : ℕ, M_R j)))
      _ = Real.exp (∑' j : ℕ, M_R j) * ∑' k : ℕ, M_R k := tsum_mul_left
      _ ≤ Real.exp δ * δ := mul_le_mul (Real.exp_le_exp.mpr hR_sum_lt.le) hR_sum_lt.le
          htsum_nn (Real.exp_pos δ).le
      _ < ε := hδ_lt
  exact ⟨Ψ, hΨ_diff, hΨ_im, hΨ_eq, hΨ_lim⟩

/-- **Existence of normalized Koenigs linearizer at extremal hyperbolic rate**: under extremal
hyperbolic rate on `{w : ℂ | 0 < w.im}`, there exists a holomorphic Koenigs map
`Ψ : {w | 0 < w.im} → {w | 0 < w.im}` satisfying `Ψ (f w) = lam * Ψ w` and `Ψ w / w → 1`
in every `uhpSector c`. -/
theorem uhp_exists_koenigs_of_extremalRate {f : ℂ → ℂ} {lam : ℝ}
    (hf_diff : DifferentiableOn ℂ f {w : ℂ | 0 < w.im})
    (hf_maps : MapsTo f {w : ℂ | 0 < w.im} {w : ℂ | 0 < w.im})
    (hlam : 1 < lam)
    (hslope : ∀ c > 0, Tendsto (fun w ↦ f w / w) (cobounded ℂ ⊓ 𝓟 (uhpSector c)) (𝓝 (lam : ℂ)))
    (hext : ∃ w₀ w₁ : ℍ, ∃ C : ℝ, ∀ n : ℕ,
      |dist (⟨f^[n] (w₀ : ℂ), hf_maps.iterate n w₀.im_pos⟩ : ℍ) w₁ - n * Real.log lam| ≤ C) :
    ∃ Ψ : ℂ → ℂ, DifferentiableOn ℂ Ψ {w : ℂ | 0 < w.im} ∧
      MapsTo Ψ {w : ℂ | 0 < w.im} {w : ℂ | 0 < w.im} ∧
      (∀ w : ℂ, 0 < w.im → Ψ (f w) = (lam : ℂ) * Ψ w) ∧
      (∀ c > 0, Tendsto (fun w ↦ Ψ w / w) (cobounded ℂ ⊓ 𝓟 (uhpSector c)) (𝓝 1)) := by
  obtain ⟨a, μ, hμ, hf_rep⟩ := uhp_exists_nevanlinna_of_tendsto_slope hf_diff hf_maps hslope
  have hlog := (uhp_extremalRate_iff_integrable_log hf_diff hf_maps hlam hslope hf_rep).mp hext
  obtain ⟨Ψ, hΨ_diff, hΨ_im, hΨ_eq, hΨ_lim⟩ :=
    uhp_koenigs_linearizer_spec hf_diff hf_maps hlam hslope hf_rep hlog
  exact ⟨Ψ, hΨ_diff, fun w hw ↦ lt_of_lt_of_le hw (hΨ_im w hw), hΨ_eq, hΨ_lim⟩

end UhpKoenigsLinearizer

/-! ### Section 2: Cauchy Derivative Bound and Banach Local Inversion -/

section LocalInversion

/-- Cauchy derivative estimate for a Koenigs map `Ψ` with `Ψ w / w → 1` in sectors:
`‖deriv Ψ w - 1‖ ≤ 1 / 4` on `uhpSector (2 * M) ∩ {R_M < w.im}`. -/
theorem uhp_koenigs_deriv_close_one {Ψ : ℂ → ℂ}
    (hΨ_diff : DifferentiableOn ℂ Ψ {w : ℂ | 0 < w.im})
    (hΨ_lim : ∀ c > 0, Tendsto (fun w ↦ Ψ w / w) (cobounded ℂ ⊓ 𝓟 (uhpSector c)) (𝓝 1))
    {M : ℝ} (hM : 0 < M) :
    ∃ R_M > 0, ∀ w ∈ uhpSector (2 * M), R_M < w.im → ‖deriv Ψ w - 1‖ ≤ 1 / 4 := by
  set c₁ : ℝ := 4 * M + 1
  have hc₁ : 0 < c₁ := by positivity
  set ε : ℝ := (12 * √(1 + c₁ ^ 2))⁻¹
  have hε : 0 < ε := by positivity
  obtain ⟨R₀, hR₀, hlim⟩ := exists_im_ge_of_eventually_cobounded_uhpSector
    ((hΨ_lim c₁ hc₁).eventually (Metric.ball_mem_nhds 1 hε))
  refine ⟨2 * R₀, by positivity, fun w hw_sec hw_im ↦ ?_⟩
  have hw_uhp := mem_uhpSector_iff.mp hw_sec
  have hr : 0 < w.im / 2 := half_pos hw_uhp.1
  have hball_sub : closedBall w (w.im / 2) ⊆ {z : ℂ | 0 < z.im} := fun z hz ↦ by
    have h1 : |z.im - w.im| ≤ ‖z - w‖ := by simpa using Complex.abs_im_le_norm (z - w)
    have h2 : w.im / 2 ≤ z.im := by
      linarith [(abs_le.mp (h1.trans (mem_closedBall_iff_norm.mp hz))).1]
    exact lt_of_lt_of_le hr h2
  have hbound : ∀ z ∈ closedBall w (w.im / 2), ‖Ψ z - z‖ ≤ (1 / 8) * w.im := fun z hz ↦ by
    have hzw : ‖z - w‖ ≤ w.im / 2 := mem_closedBall_iff_norm.mp hz
    have hzim_abs : |z.im - w.im| ≤ w.im / 2 :=
      (by simpa using Complex.abs_im_le_norm (z - w) : |z.im - w.im| ≤ ‖z - w‖).trans hzw
    have hre_abs : |z.re - w.re| ≤ w.im / 2 :=
      (by simpa using Complex.abs_re_le_norm (z - w) : |z.re - w.re| ≤ ‖z - w‖).trans hzw
    have hzim_ge : w.im / 2 ≤ z.im := by linarith [(abs_le.mp hzim_abs).1]
    have hzim_le : z.im ≤ 3 / 2 * w.im := by linarith [(abs_le.mp hzim_abs).2]
    have hzim_pos : 0 < z.im := lt_of_lt_of_le hr hzim_ge
    have hz_sec : z ∈ uhpSector c₁ := by
      rw [mem_uhpSector_iff]; refine ⟨hzim_pos, ?_⟩
      have hre : |z.re| ≤ |w.re| + |z.re - w.re| := by
        simpa [sub_add_cancel] using abs_add_le w.re (z.re - w.re)
      dsimp only [c₁]; nlinarith [hw_uhp.2]
    have hz_ball : ‖Ψ z / z - 1‖ < ε := by
      simpa [Metric.mem_ball, dist_eq_norm] using hlim z hz_sec (by linarith)
    have hz_norm : ‖z‖ ≤ √(1 + c₁ ^ 2) * z.im := by
      have hsq : ‖z‖ ^ 2 ≤ (√(1 + c₁ ^ 2) * z.im) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, Real.sq_sqrt (by positivity)]
        have hre2 : z.re ^ 2 ≤ (c₁ * z.im) ^ 2 := by
          rw [← sq_abs z.re]
          exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (mem_uhpSector_iff.mp hz_sec).2.le
        nlinarith
      exact (sq_le_sq₀ (norm_nonneg z) (by positivity)).mp hsq
    have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hzim_pos
    calc ‖Ψ z - z‖ = ‖z‖ * ‖Ψ z / z - 1‖ := by
          rw [← norm_mul, mul_sub, mul_one, mul_div_cancel₀ _ hz_ne]
      _ ≤ (√(1 + c₁ ^ 2) * (3 / 2 * w.im)) * ε :=
          mul_le_mul (hz_norm.trans (mul_le_mul_of_nonneg_left hzim_le (by positivity)))
            hz_ball.le (norm_nonneg _)
            (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) hw_uhp.1.le))
      _ = (1 / 8) * w.im := by
          dsimp only [ε]
          have hsq_pos : 0 < √(1 + c₁ ^ 2) :=
            Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg one_pos (sq_nonneg c₁))
          field_simp [hsq_pos.ne']; ring
  have hderiv := TauCeti.norm_deriv_le_of_forall_mem_closedBall_norm_le
    (hΨ_diff.sub differentiableOn_id) hr hball_sub hbound
  have hdiff_at : DifferentiableAt ℂ Ψ w :=
    hΨ_diff.differentiableAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hw_uhp.1)
  rw [deriv_sub hdiff_at differentiableAt_id, deriv_id] at hderiv
  exact hderiv.trans_eq (by field_simp [hw_uhp.1.ne']; ring)

/-- Local holomorphic inversion of the Koenigs linearizer `Ψ` on `uhpSector M ∩ {R'_M < z.im}`
into `U_M = uhpSector (2 * M) ∩ {R_M < w.im}`, intertwining multiplication by `lam` with `f`. -/
theorem uhp_koenigs_local_inv {f Ψ : ℂ → ℂ} {lam : ℝ}
    (hlam : 1 < lam)
    (hslope : ∀ c > 0, Tendsto (fun w ↦ f w / w) (cobounded ℂ ⊓ 𝓟 (uhpSector c)) (𝓝 (lam : ℂ)))
    (hf_step : ∀ w : ℂ, 0 < w.im → lam * w.im ≤ (f w).im)
    (hΨ_diff : DifferentiableOn ℂ Ψ {w : ℂ | 0 < w.im})
    (hΨ_eq : ∀ w : ℂ, 0 < w.im → Ψ (f w) = (lam : ℂ) * Ψ w)
    (hΨ_lim : ∀ c > 0, Tendsto (fun w ↦ Ψ w / w) (cobounded ℂ ⊓ 𝓟 (uhpSector c)) (𝓝 1))
    {M : ℝ} (hM : 0 < M) {R_M : ℝ} (hR_M : 0 < R_M)
    (hderiv_bd : ∀ w ∈ uhpSector (2 * M), R_M < w.im → ‖deriv Ψ w - 1‖ ≤ 1 / 4) :
    let U_M : Set ℂ := uhpSector (2 * M) ∩ {w : ℂ | R_M < w.im}
    IsOpen U_M ∧ InjOn Ψ U_M ∧
      ∃ R'_M ≥ max (2 * R_M) 1,
        let V'_M : Set ℂ := uhpSector M ∩ {z : ℂ | R'_M < z.im}
        V'_M ⊆ Ψ '' U_M ∧
        DifferentiableOn ℂ (Function.invFunOn Ψ U_M) V'_M ∧
        (∀ z ∈ V'_M, Function.invFunOn Ψ U_M z ∈ closedBall z ((1 / 4) * z.im) ∩ U_M ∧
          f (Function.invFunOn Ψ U_M z) ∈ U_M ∧
          Function.invFunOn Ψ U_M ((lam : ℂ) * z) = f (Function.invFunOn Ψ U_M z)) := by
  intro U_M
  have hU_open : IsOpen U_M :=
    (isOpen_uhpSector (2 * M)).inter (isOpen_lt continuous_const Complex.continuous_im)
  have hU_conv : Convex ℝ U_M := (convex_uhpSector (2 * M)).inter <| by
    intro u hu v hv a b ha hb hab
    simp only [mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul] at hu hv ⊢
    rcases eq_or_lt_of_le ha with rfl | _
    · rw [show b = 1 by linarith]; linarith
    · nlinarith
  have hU_uhp : U_M ⊆ {w : ℂ | 0 < w.im} := fun _ hw ↦ (mem_uhpSector_iff.mp hw.1).1
  have hdiff_sub : ∀ w ∈ U_M, DifferentiableAt ℂ (fun ζ ↦ Ψ ζ - ζ) w := fun w hw ↦
    (hΨ_diff.differentiableAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (hU_uhp hw))).sub
      differentiableAt_fun_id
  have hmvt : ∀ w₁ ∈ U_M, ∀ w₂ ∈ U_M, ‖(Ψ w₁ - w₁) - (Ψ w₂ - w₂)‖ ≤ (1 / 4) * ‖w₁ - w₂‖ :=
    fun w₁ hw₁ w₂ hw₂ ↦ by
      refine hU_conv.norm_image_sub_le_of_norm_deriv_le hdiff_sub (fun w hw ↦ ?_) hw₂ hw₁
      have hdw : DifferentiableAt ℂ Ψ w :=
        hΨ_diff.differentiableAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (hU_uhp hw))
      change ‖deriv (Ψ - fun ζ ↦ ζ) w‖ ≤ 1 / 4
      rw [deriv_sub hdw differentiableAt_fun_id, deriv_id'']
      exact hderiv_bd w hw.1 hw.2
  have hU_inj : InjOn Ψ U_M := fun w₁ hw₁ w₂ hw₂ heq ↦ by
    have h1 := hmvt w₁ hw₁ w₂ hw₂
    rw [heq, show (Ψ w₂ - w₁) - (Ψ w₂ - w₂) = -(w₁ - w₂) by ring, norm_neg] at h1
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))
  refine ⟨hU_open, hU_inj, ?_⟩
  set δ_M : ℝ := min (1 / 4) (M / (3 * M + 2))
  have hδ_pos : 0 < δ_M := by positivity
  have hδ_le14 : δ_M ≤ 1 / 4 := min_le_left _ _
  have hδ_ratio : M + δ_M ≤ (3 / 2 * M) * (1 - δ_M) := by
    have h1 : δ_M * (3 * M + 2) ≤ M :=
      (le_div_iff₀ (by positivity : 0 < 3 * M + 2)).mp (min_le_right _ _)
    linarith
  set ε₁ : ℝ := δ_M / (2 * √(1 + M ^ 2))
  have hε₁_pos : 0 < ε₁ := by positivity
  obtain ⟨R₁, hR₁, hΨ_bd⟩ := exists_im_ge_of_eventually_cobounded_uhpSector
    ((hΨ_lim M hM).eventually (Metric.ball_mem_nhds 1 hε₁_pos))
  set ε₂ : ℝ := lam * M / (10 * (1 + M) ^ 2)
  have hε₂_pos : 0 < ε₂ := by positivity
  obtain ⟨R₂, hR₂, hf_bd⟩ := exists_im_ge_of_eventually_cobounded_uhpSector
    ((hslope (3 / 2 * M) (by positivity)).eventually
      (Metric.ball_mem_nhds (lam : ℂ) hε₂_pos))
  set R'_M : ℝ := max (max (2 * R_M) 1) (max R₁ (2 * max R_M R₂))
  have hR'_ge : max (2 * R_M) 1 ≤ R'_M := le_max_left _ _
  refine ⟨R'_M, hR'_ge, ?_⟩
  intro V'_M
  have hball_U : ∀ z ∈ V'_M, closedBall z (δ_M * z.im) ⊆ U_M := fun z hz w hw ↦ by
    have hz_sec := mem_uhpSector_iff.mp hz.1
    have hzw : ‖w - z‖ ≤ δ_M * z.im := mem_closedBall_iff_norm.mp hw
    have him_diff : |w.im - z.im| ≤ δ_M * z.im :=
      (by simpa using Complex.abs_im_le_norm (w - z) : |w.im - z.im| ≤ ‖w - z‖).trans hzw
    have hre_diff : |w.re - z.re| ≤ δ_M * z.im :=
      (by simpa using Complex.abs_re_le_norm (w - z) : |w.re - z.re| ≤ ‖w - z‖).trans hzw
    have hw_im_ge : (1 - δ_M) * z.im ≤ w.im := by linarith [(abs_le.mp him_diff).1]
    have hw_im_gt : R_M < w.im := by
      have h1 : R_M < (3 / 4) * z.im := by
        have : 2 * R_M ≤ R'_M := (le_max_left _ _).trans hR'_ge
        linarith [show R'_M < z.im from hz.2]
      nlinarith [hz_sec.1]
    have hw_re_lt : |w.re| < (3 / 2 * M) * w.im := by
      have hre : |w.re| ≤ |z.re| + |w.re - z.re| := by
        simpa [sub_add_cancel] using abs_add_le z.re (w.re - z.re)
      exact (by linarith [hz_sec.2] : |w.re| < (M + δ_M) * z.im).trans_le
        ((mul_le_mul_of_nonneg_right hδ_ratio hz_sec.1.le).trans (by nlinarith [hw_im_ge]))
    exact ⟨mem_uhpSector_iff.mpr ⟨lt_trans hR_M hw_im_gt,
      hw_re_lt.trans (by nlinarith [lt_trans hR_M hw_im_gt])⟩, hw_im_gt⟩
  have hball_maps : ∀ z ∈ V'_M, MapsTo (fun w ↦ z + w - Ψ w) (closedBall z (δ_M * z.im))
      (closedBall z (δ_M * z.im)) := fun z hz w hw ↦ by
    have hz_sec := mem_uhpSector_iff.mp hz.1
    have h1 := hmvt w (hball_U z hz hw) z
      (hball_U z hz (mem_closedBall_self (mul_nonneg hδ_pos.le hz_sec.1.le)))
    have hz_ball : ‖Ψ z / z - 1‖ < ε₁ := by
      have hzR₁ : R₁ ≤ z.im :=
        ((le_max_left R₁ _).trans (le_max_right _ _)).trans (show R'_M < z.im from hz.2).le
      simpa [Metric.mem_ball, dist_eq_norm] using hΨ_bd z hz.1 hzR₁
    have hz_norm : ‖z‖ ≤ √(1 + M ^ 2) * z.im := by
      have hsq : ‖z‖ ^ 2 ≤ (√(1 + M ^ 2) * z.im) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, Real.sq_sqrt (by positivity)]
        have hre2 : z.re ^ 2 ≤ (M * z.im) ^ 2 := by
          rw [← sq_abs z.re]
          exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hM.le hz_sec.1.le)).mpr hz_sec.2.le
        nlinarith [hz_sec.1]
      exact (sq_le_sq₀ (norm_nonneg z) (mul_nonneg (Real.sqrt_nonneg _) hz_sec.1.le)).mp hsq
    have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz_sec
    have h2 : ‖z - Ψ z‖ ≤ (1 / 2) * (δ_M * z.im) := by
      calc ‖z - Ψ z‖ = ‖-(Ψ z - z)‖ := by ring_nf
        _ = ‖z‖ * ‖Ψ z / z - 1‖ := by
            rw [norm_neg, ← norm_mul, mul_sub, mul_one, mul_div_cancel₀ _ hz0]
        _ ≤ (√(1 + M ^ 2) * z.im) * ε₁ :=
            mul_le_mul hz_norm hz_ball.le (norm_nonneg _)
              (mul_nonneg (Real.sqrt_nonneg _) hz_sec.1.le)
        _ = (1 / 2) * (δ_M * z.im) := by
            dsimp only [ε₁]
            have hsq_pos : 0 < √(1 + M ^ 2) := Real.sqrt_pos.mpr (by positivity)
            field_simp [hsq_pos.ne']
    have hzw : ‖w - z‖ ≤ δ_M * z.im := mem_closedBall_iff_norm.mp hw
    rw [mem_closedBall_iff_norm,
      show (z + w - Ψ w) - z = -((Ψ w - w) - (Ψ z - z)) + (z - Ψ z) by ring]
    calc ‖-((Ψ w - w) - (Ψ z - z)) + (z - Ψ z)‖
        ≤ ‖(Ψ w - w) - (Ψ z - z)‖ + ‖z - Ψ z‖ := (norm_add_le _ _).trans_eq (by rw [norm_neg])
      _ ≤ (1 / 4) * ‖w - z‖ + (1 / 2) * (δ_M * z.im) := add_le_add h1 h2
      _ ≤ δ_M * z.im := by nlinarith [hzw, hz_sec.1]
  have hex_inv : ∀ z ∈ V'_M, ∃ w ∈ closedBall z (δ_M * z.im), Ψ w = z := fun z hz ↦ by
    let T : ℂ → ℂ := fun w ↦ z + w - Ψ w
    let K_z : Set ℂ := closedBall z (δ_M * z.im)
    have hmaps := hball_maps z hz
    have hcontr : ContractingWith (1 / 4 : ℝ≥0) (hmaps.restrict T K_z K_z) := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
      change dist (T u.val) (T v.val) ≤ ((1 / 4 : ℝ≥0) : ℝ) * dist u.val v.val
      rw [Complex.dist_eq, Complex.dist_eq]
      have h1 := hmvt u.val (hball_U z hz u.property) v.val (hball_U z hz v.property)
      rwa [show T u.val - T v.val =
          -((Ψ u.val - u.val) - (Ψ v.val - v.val)) by dsimp only [T]; ring,
        norm_neg, show ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 by norm_num]
    have hz_in : z ∈ K_z :=
      mem_closedBall_self (mul_nonneg hδ_pos.le (mem_uhpSector_iff.mp hz.1).1.le)
    obtain ⟨w, hwK, hfix, -, -⟩ := hcontr.exists_fixedPoint' isClosed_closedBall.isComplete
      hmaps hz_in (edist_ne_top z (T z))
    exact ⟨w, hwK, by dsimp only [Function.IsFixedPt, T] at hfix; linear_combination -hfix⟩
  have hsub_img : V'_M ⊆ Ψ '' U_M := fun z hz ↦ by
    obtain ⟨w, hwK, hw_eq⟩ := hex_inv z hz
    exact ⟨w, hball_U z hz hwK, hw_eq⟩
  refine ⟨hsub_img, (hΨ_diff.mono hU_uhp).invFunOn hU_open hU_inj |>.mono hsub_img, fun z hz ↦ ?_⟩
  set w : ℂ := Function.invFunOn Ψ U_M z
  obtain ⟨w', hw'K, hw'_eq⟩ := hex_inv z hz
  have hww' : w = w' := by
    dsimp only [w]; rw [← hw'_eq]; exact hU_inj.leftInvOn_invFunOn (hball_U z hz hw'K)
  have hwK : w ∈ closedBall z (δ_M * z.im) := hww' ▸ hw'K
  have hw_U : w ∈ U_M := hball_U z hz hwK
  have hw_ball14 : w ∈ closedBall z ((1 / 4) * z.im) :=
    closedBall_subset_closedBall (mul_le_mul_of_nonneg_right hδ_le14
      (mem_uhpSector_iff.mp hz.1).1.le) hwK
  have hzw : ‖w - z‖ ≤ δ_M * z.im := mem_closedBall_iff_norm.mp hwK
  have him_diff : |w.im - z.im| ≤ δ_M * z.im :=
    (by simpa using Complex.abs_im_le_norm (w - z) : |w.im - z.im| ≤ ‖w - z‖).trans hzw
  have hw_im_ge : (1 - δ_M) * z.im ≤ w.im := by linarith [(abs_le.mp him_diff).1]
  have hw_sec32 : w ∈ uhpSector (3 / 2 * M) := by
    have hz_sec := mem_uhpSector_iff.mp hz.1
    have hre_diff : |w.re - z.re| ≤ δ_M * z.im :=
      (by simpa using Complex.abs_re_le_norm (w - z) : |w.re - z.re| ≤ ‖w - z‖).trans hzw
    have hre : |w.re| ≤ |z.re| + |w.re - z.re| := by
      simpa [sub_add_cancel] using abs_add_le z.re (w.re - z.re)
    rw [mem_uhpSector_iff]
    refine ⟨hU_uhp hw_U, (by linarith [hz_sec.2] : |w.re| < (M + δ_M) * z.im).trans_le
      ((mul_le_mul_of_nonneg_right hδ_ratio hz_sec.1.le).trans (by nlinarith [hw_im_ge]))⟩
  have hw_im_gt : R₂ ≤ w.im := by
    have hw_im_ge' : (3 / 4) * z.im ≤ w.im := by
      nlinarith [hw_im_ge, hδ_le14, (mem_uhpSector_iff.mp hz.1).1]
    have hz_gt : 2 * R₂ < z.im := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_right R_M R₂)
      zero_le_two |>.trans (le_max_right R₁ _ |>.trans (le_max_right _ _))) hz.2
    linarith [show 0 < w.im from hU_uhp hw_U]
  have hfw_U : f w ∈ U_M := by
    have hfw_ball : ‖f w / w - (lam : ℂ)‖ < ε₂ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hf_bd w hw_sec32 hw_im_gt
    have hw_sec := mem_uhpSector_iff.mp hw_sec32
    have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw_sec
    set η : ℂ := f w / w - (lam : ℂ)
    have hfw_eq : f w = ((lam : ℂ) + η) * w := by dsimp only [η]; field_simp [hw0]; ring
    have hfw_im_ge : R_M < (f w).im := by
      have h1 : lam * w.im ≤ (f w).im := hf_step w hw_sec.1
      have h3 : (1 / 2 : ℝ) * z.im ≤ w.im := by nlinarith [hw_im_ge, hδ_le14]
      have hz_gt : 2 * R_M < z.im := lt_of_le_of_lt ((le_max_left _ _).trans hR'_ge) hz.2
      nlinarith [hw_sec.1]
    have hfw_re_lt : |(f w).re| < 2 * M * (f w).im := by
      have hη_re : |η.re| ≤ ‖η‖ := Complex.abs_re_le_norm η
      have hη_im : |η.im| ≤ ‖η‖ := Complex.abs_im_le_norm η
      have him_lb : (lam - ‖η‖ * (1 + 3 / 2 * M)) * w.im ≤ (f w).im := by
        have h1 : -‖η‖ * w.im ≤ η.re * w.im := by nlinarith [(abs_le.mp hη_re).1, hw_sec.1]
        have h2 : -(‖η‖ * (3 / 2 * M * w.im)) ≤ η.im * w.re := by
          have hle : |η.im * w.re| ≤ ‖η‖ * (3 / 2 * M * w.im) := by
            rw [abs_mul]; exact mul_le_mul hη_im hw_sec.2.le (abs_nonneg _) (norm_nonneg _)
          linarith [(abs_le.mp hle).1]
        rw [hfw_eq, Complex.mul_im, Complex.add_im, Complex.ofReal_im, zero_add, Complex.add_re,
          Complex.ofReal_re]
        linarith
      have hre_ub : |(f w).re| ≤ ((lam + ‖η‖) * (3 / 2 * M) + ‖η‖) * w.im := by
        have h1 : |(lam + η.re) * w.re| ≤ (lam + ‖η‖) * (3 / 2 * M * w.im) := by
          rw [abs_mul]; refine mul_le_mul ?_ hw_sec.2.le (abs_nonneg _) (by positivity)
          exact (abs_add_le _ _).trans (by rw [abs_of_pos (by linarith)]; linarith [hη_re])
        have h2 : |η.im * w.im| ≤ ‖η‖ * w.im := by
          rw [abs_mul, abs_of_pos hw_sec.1]; exact mul_le_mul_of_nonneg_right hη_im hw_sec.1.le
        rw [hfw_eq, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.add_im,
          Complex.ofReal_im, zero_add]
        exact (abs_sub _ _).trans (by linarith)
      have hcoef : (3 / 2 * M + 1 + 2 * M * (1 + 3 / 2 * M)) * ‖η‖ < 1 / 2 * M * lam := by
        have hpoly : 3 / 2 * M + 1 + 2 * M * (1 + 3 / 2 * M) ≤ 5 * (1 + M) ^ 2 := by
          nlinarith [sq_nonneg M]
        have hmul := mul_lt_mul_of_pos_left hfw_ball (by positivity : 0 < 5 * (1 + M) ^ 2)
        have hstep := mul_le_mul_of_nonneg_right hpoly (norm_nonneg η)
        have hsimp : 5 * (1 + M) ^ 2 * ε₂ = 1 / 2 * M * lam := by
          dsimp only [ε₂]; field_simp [(by positivity : 0 < (1 + M) ^ 2).ne']; ring
        linarith
      nlinarith [hw_sec.1]
    exact ⟨mem_uhpSector_iff.mpr ⟨lt_trans hR_M hfw_im_ge, hfw_re_lt⟩, hfw_im_ge⟩
  refine ⟨⟨hw_ball14, hw_U⟩, hfw_U, ?_⟩
  have hΨ_fw : Ψ (f w) = (lam : ℂ) * z := by
    rw [hΨ_eq w (hU_uhp hw_U), show Ψ w = z by rw [hww', hw'_eq]]
  change Function.invFunOn Ψ U_M ((lam : ℂ) * z) = f w
  rw [← hΨ_fw]
  exact hU_inj.leftInvOn_invFunOn hfw_U

end LocalInversion

end Complex

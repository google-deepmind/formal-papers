/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.Schwarzian.Basic
public import PaperLib.Analysis.Nevanlinna.Counting

import Mathlib.Analysis.Complex.ValueDistribution.Cartan
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.RCLike
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import PaperLib.Analysis.Complex.NevanlinnaLogDeriv
import PaperLib.Analysis.Nevanlinna.PoissonJensen
import PaperLib.Analysis.Nevanlinna.Schwarzian
import TauCeti.Analysis.Complex.Conformal.Schwarzian

/-!
# Borel's Growth Lemma, Gol'dberg–Grinshtein Bound, and the Logarithmic Derivative Lemma

This module establishes the classical Nevanlinna lemma on the logarithmic derivative and its
applications to higher derivatives and the Schwarzian derivative, proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Borel's monotonic growth lemma** (`volume_borel_growth_le`,
   `hasZeroUpperDensity_borel_growth`): for any monotone `T : ℝ → ℝ` on `[r₀, ∞)` with `T ≥ 1`,
   the exceptional set `{r ≥ r₀ | 2 * T r < T (r + 1 / T r)}` has Lebesgue measure at most `2`,
   hence zero upper density.
2. **Gol'dberg–Grinshtein quantitative estimate** (`proximity_deriv_div_le`): for any meromorphic
   `f : ℂ → ℂ`, there exists `C ≥ 0` such that for all `1 ≤ r < ρ`,
   `m(r, f' / f) ≤ C + 2 log⁺ (ρ / (ρ - r)) + 2 log⁺ T(ρ, f)`.
3. **Logarithmic derivative lemma and higher derivatives** (`logCounting_iteratedDeriv_top_le`,
   `characteristic_deriv_le_two_mul_add_proximity`,
   `exists_volume_lt_top_proximity_deriv_div_le`, `proximity_deriv_div_isSmallError`,
   `characteristic_deriv_le_two_mul_add`, `proximity_iteratedDeriv_div_isSmallError`,
   `characteristic_iteratedDeriv_le_add_one_mul`): pointwise pole-counting and derivative
   characteristic bounds, the finite-measure `O(log⁺ T(r, f) + log r)` bound for `m(r, f' / f)`,
   and for any transcendental meromorphic `f` and `k : ℕ`, `m(r, f⁽ᵏ⁾ / f) = S(r, f)` and
   `T(r, f⁽ᵏ⁾) ≤ (k + 1) T(r, f) + S(r, f)`.
4. **Schwarzian Nevanlinna bounds** (`proximity_schwarzian_isSmallError`,
   `characteristic_schwarzian_le_five_mul`): for any transcendental meromorphic `f`,
   `m(r, S(f)) = S(r, f)` and `T(r, S(f)) ≤ 5 T(r, f) + S(r, f)`.

## Main declarations

* `PaperLib.ValueDistribution.volume_borel_growth_le`,
  `PaperLib.ValueDistribution.hasZeroUpperDensity_borel_growth`
* `PaperLib.ValueDistribution.proximity_deriv_div_le`
* `PaperLib.ValueDistribution.logCounting_iteratedDeriv_top_le`,
  `PaperLib.ValueDistribution.characteristic_deriv_le_two_mul_add_proximity`,
  `PaperLib.ValueDistribution.exists_volume_lt_top_proximity_deriv_div_le`,
  `PaperLib.ValueDistribution.proximity_deriv_div_isSmallError`,
  `PaperLib.ValueDistribution.characteristic_deriv_le_two_mul_add`,
  `PaperLib.ValueDistribution.proximity_iteratedDeriv_div_isSmallError`,
  `PaperLib.ValueDistribution.characteristic_iteratedDeriv_le_add_one_mul`
* `PaperLib.ValueDistribution.proximity_schwarzian_isSmallError`,
  `PaperLib.ValueDistribution.characteristic_schwarzian_le_five_mul`

## References

* William Cherry and Zhuan Ye, *Nevanlinna's Theory of Value Distribution*, Springer Monographs
  in Mathematics, Springer, Berlin (2001), `doi:10.1007/978-3-662-12590-8`.
* Gary G. Gundersen, *Estimates for the Logarithmic Derivative of a Meromorphic Function, Plus
  Similar Estimates*, J. London Math. Soc. (1988), `doi:10.1112/jlms/s2-37.121.88`.
* Ilpo Laine, *Nevanlinna Theory and Complex Differential Equations*, De Gruyter Studies in
  Mathematics **15**, De Gruyter, Berlin (1993), `doi:10.1515/9783110863147`.
* Rolf Nevanlinna, *Zur Theorie der Meromorphen Funktionen*, Acta Math. (1925),
  `doi:10.1007/bf02543858`.
* Rui-Chun Chen, Zhi-Tao Wen, *Difference "abc" theorem for entire functions and Difference
  analogue of truncated version of Nevanlinna second main theorem*, arXiv:2405.06317 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped ENNReal

namespace PaperLib.ValueDistribution

open _root_.ValueDistribution

/-! ### Section 1: Borel's Monotonic Growth Lemma -/

section BorelGrowth

private lemma volume_borel_growth_le_add {T : ℝ → ℝ} {r₀ δ : ℝ}
    (hT_mono : MonotoneOn T (Ici r₀)) (hT1 : ∀ r ≥ r₀, 1 ≤ T r) (hδ : 0 < δ) :
    volume {r : ℝ | r₀ ≤ r ∧ 2 * T r < T (r + 1 / T r)} ≤ ENNReal.ofReal (2 + δ) := by
  classical
  set E : Set ℝ := {r : ℝ | r₀ ≤ r ∧ 2 * T r < T (r + 1 / T r)}
  have hstep : ∀ (k : ℕ) (tk : ℝ), (E ∩ Ici tk).Nonempty →
      ∃ x ∈ E ∩ Ici tk, x < sInf (E ∩ Ici tk) + δ * (1 / 2 : ℝ) ^ (k + 1) :=
    fun _ _ hne ↦ Real.lt_sInf_add_pos hne (by positivity)
  let xStep (k : ℕ) (tk : ℝ) (hne : (E ∩ Ici tk).Nonempty) : ℝ := (hstep k tk hne).choose
  have hxStep_mem (k tk hne) : xStep k tk hne ∈ E ∩ Ici tk := (hstep k tk hne).choose_spec.1
  have hxStep_lt (k tk hne) : xStep k tk hne < sInf (E ∩ Ici tk) + δ * (1 / 2 : ℝ) ^ (k + 1) :=
    (hstep k tk hne).choose_spec.2
  let t : ℕ → ℝ := Nat.rec r₀ fun k tk ↦
    if hne : (E ∩ Ici tk).Nonempty then xStep k tk hne + 1 / T (xStep k tk hne) else tk
  have ht_step : ∀ k, t k ≤ t (k + 1) := fun k ↦ by
    change t k ≤ if hne : (E ∩ Ici (t k)).Nonempty then
      xStep k (t k) hne + 1 / T (xStep k (t k) hne) else t k
    split_ifs with hne
    · have hx := hxStep_mem k (t k) hne
      linarith [mem_Ici.mp hx.2, one_div_pos.mpr (zero_lt_one.trans_le (hT1 _ hx.1.1))]
    · exact le_rfl
  have ht_mono : Monotone t := monotone_nat_of_le_succ ht_step
  have ht_ge : ∀ k, r₀ ≤ t k := fun k ↦ ht_mono (Nat.zero_le k)
  have hT_pow : ∀ k, (E ∩ Ici (t k)).Nonempty → (2 : ℝ) ^ k ≤ T (t k) := fun k ↦ by
    induction k with
    | zero =>
      intro _; have ht0 : t 0 = r₀ := rfl
      rw [ht0, pow_zero]; exact hT1 r₀ le_rfl
    | succ k ih =>
      intro hne_succ
      have hne_k : (E ∩ Ici (t k)).Nonempty :=
        hne_succ.mono (inter_subset_inter_right E (Ici_subset_Ici.mpr (ht_step k)))
      have hx := hxStep_mem k (t k) hne_k
      have ht_eq : t (k + 1) = xStep k (t k) hne_k + 1 / T (xStep k (t k) hne_k) := by
        change (if h : (E ∩ Ici (t k)).Nonempty then _ else _) = _; rw [dite_eq_left hne_k]
      rw [ht_eq, pow_succ']
      linarith [ih hne_k, hT_mono (ht_ge k) hx.1.1 hx.2, hx.1.2]
  let I (k : ℕ) : Set ℝ :=
    if (E ∩ Ici (t k)).Nonempty then Icc (sInf (E ∩ Ici (t k))) (t (k + 1)) else ∅
  have hcov : E ⊆ ⋃ k : ℕ, I k := fun r hr ↦ by
    have hex : ∃ k : ℕ, r < t k := by
      by_contra! hall
      obtain ⟨k, hk⟩ := exists_nat_gt (T r)
      have hpow : (2 : ℝ) ^ k ≤ T r :=
        (hT_pow k ⟨r, hr, hall k⟩).trans (hT_mono (ht_ge k) hr.1 (hall k))
      have hlt : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
      linarith
    obtain ⟨m, hm_gt⟩ := hex
    have hex_k : ∃ k < m, t k ≤ r ∧ r < t (k + 1) := by
      induction m with
      | zero =>
        have ht0 : t 0 = r₀ := rfl; rw [ht0] at hm_gt; exact absurd hm_gt (not_lt_of_ge hr.1)
      | succ m ih =>
        rcases lt_or_ge r (t m) with hlt | hge
        · obtain ⟨k, hkm, hk1, hk2⟩ := ih hlt; exact ⟨k, Nat.lt_succ_of_lt hkm, hk1, hk2⟩
        · exact ⟨m, Nat.lt_succ_self m, hge, hm_gt⟩
    obtain ⟨k, _, hk_le, hk_gt⟩ := hex_k
    have hne_k : (E ∩ Ici (t k)).Nonempty := ⟨r, hr, hk_le⟩
    refine mem_iUnion.mpr ⟨k, ?_⟩
    simp only [I, ite_eq_left hne_k, mem_Icc]
    exact ⟨csInf_le ⟨t k, fun _ hx ↦ hx.2⟩ ⟨hr, hk_le⟩, hk_gt.le⟩
  have hvol_I (k : ℕ) : volume (I k) ≤ ENNReal.ofReal ((1 + δ / 2) * (1 / 2 : ℝ) ^ k) := by
    dsimp only [I]; split_ifs with hne
    · rw [Real.volume_Icc]; refine ENNReal.ofReal_le_ofReal ?_
      have ht_eq : t (k + 1) = xStep k (t k) hne + 1 / T (xStep k (t k) hne) := by
        change (if h : (E ∩ Ici (t k)).Nonempty then _ else _) = _; rw [dite_eq_left hne]
      have hx_mem := hxStep_mem k (t k) hne
      have hT_ge : (2 : ℝ) ^ k ≤ T (xStep k (t k) hne) :=
        (hT_pow k hne).trans (hT_mono (ht_ge k) hx_mem.1.1 hx_mem.2)
      have hinv : 1 / T (xStep k (t k) hne) ≤ (1 / 2 : ℝ) ^ k := by
        rw [one_div_pow]; exact one_div_le_one_div_of_le (by positivity) hT_ge
      have hpow_succ : δ * (1 / 2 : ℝ) ^ (k + 1) = (δ / 2) * (1 / 2 : ℝ) ^ k := by
        rw [pow_succ]; ring
      rw [ht_eq]; linarith [hxStep_lt k (t k) hne]
    · simp
  have hsum : ∑' k : ℕ, ENNReal.ofReal ((1 + δ / 2) * (1 / 2 : ℝ) ^ k) =
      ENNReal.ofReal (2 + δ) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      (summable_geometric_two.mul_left (1 + δ / 2)), tsum_mul_left, tsum_geometric_two]
    congr 1; ring
  exact ((measure_mono hcov).trans (measure_iUnion_le I)).trans
    ((tsum_le_tsum hvol_I).trans_eq hsum)

/-- **Borel's monotonic growth lemma**: if `T : ℝ → ℝ` is monotone on `[r₀, ∞)` and satisfies
`1 ≤ T r` for all `r ≥ r₀`, then `{r ≥ r₀ | 2 * T r < T (r + 1 / T r)}` has Lebesgue measure at
most `2`. -/
theorem volume_borel_growth_le {T : ℝ → ℝ} {r₀ : ℝ}
    (hT_mono : MonotoneOn T (Ici r₀)) (hT1 : ∀ r ≥ r₀, 1 ≤ T r) :
    volume {r : ℝ | r₀ ≤ r ∧ 2 * T r < T (r + 1 / T r)} ≤ ENNReal.ofReal 2 := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  calc volume {r : ℝ | r₀ ≤ r ∧ 2 * T r < T (r + 1 / T r)}
      ≤ ENNReal.ofReal (2 + (ε : ℝ)) := volume_borel_growth_le_add hT_mono hT1 hε_pos
    _ = ENNReal.ofReal 2 + ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_add zero_le_two hε_pos.le
    _ = ENNReal.ofReal 2 + (ε : ℝ≥0∞) := by rw [ENNReal.ofReal_coe_nnreal]

/-- **Borel's growth lemma (zero upper density form)**: for any monotone `T : ℝ → ℝ` on `[r₀, ∞)`
with `1 ≤ T r`, `{r ≥ r₀ | 2 * T r < T (r + 1 / T r)}` has zero upper density. -/
theorem hasZeroUpperDensity_borel_growth {T : ℝ → ℝ} {r₀ : ℝ}
    (hT_mono : MonotoneOn T (Ici r₀)) (hT1 : ∀ r ≥ r₀, 1 ≤ T r) :
    HasZeroUpperDensity {r : ℝ | r₀ ≤ r ∧ 2 * T r < T (r + 1 / T r)} :=
  hasZeroUpperDensity_of_measure_ne_top
    ((volume_borel_growth_le hT_mono hT1).trans_lt ENNReal.ofReal_lt_top).ne

end BorelGrowth

/-! ### Section 2: Gol'dberg–Grinshtein Quantitative Logarithmic Derivative Bound -/

section GoldbergGrinshtein

private lemma sqrt_add_le_add_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  have hsq : (Real.sqrt (x + y)) ^ 2 ≤ (Real.sqrt x + Real.sqrt y) ^ 2 := by
    rw [Real.sq_sqrt (add_nonneg hx hy), add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
    linarith [mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]
  exact (abs_le_of_sq_le_sq' hsq (add_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y))).2

private lemma sqrt_sum_le_sum_sqrt {ι : Type*} (s : Finset ι) {g : ι → ℝ}
    (hg : ∀ i ∈ s, 0 ≤ g i) :
    Real.sqrt (∑ i ∈ s, g i) ≤ ∑ i ∈ s, Real.sqrt (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 := hg a (Finset.mem_insert_self a s)
    have hs0 := Finset.sum_nonneg fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    linarith [sqrt_add_le_add_sqrt ha0 hs0, ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private lemma posLog_le_two_mul_log_one_add_sqrt {u : ℝ} (hu : 0 ≤ u) :
    posLog u ≤ 2 * log (1 + Real.sqrt u) := by
  have h1 : posLog u = 2 * posLog (Real.sqrt u) := by
    conv_lhs => rw [← Real.sq_sqrt hu]
    rw [posLog_pow, Nat.cast_ofNat]
  rw [h1]
  exact mul_le_mul_of_nonneg_left (posLog_le_log_one_add (Real.sqrt_nonneg u)) zero_le_two

private lemma log_one_add_le_tangent {x M : ℝ} (hx : 0 ≤ x) (hM : 0 ≤ M) :
    log (1 + x) ≤ log (1 + M) + (x - M) / (1 + M) := by
  have h1x : 0 < 1 + x := by linarith
  have h1M : 0 < 1 + M := by linarith
  have h1 := log_le_sub_one_of_pos (div_pos h1x h1M)
  rw [log_div h1x.ne' h1M.ne'] at h1
  have h2 : (1 + x) / (1 + M) - 1 = (x - M) / (1 + M) := by field_simp [h1M.ne']; ring
  linarith

private lemma circleAverage_le_of_codiscreteWithin_le {r : ℝ} {F₁ F₂ : ℂ → ℝ}
    (hr : r ≠ 0) (hF₁ : CircleIntegrable F₁ 0 r) (hF₂ : CircleIntegrable F₂ 0 r)
    (hle : ∀ᶠ z in codiscreteWithin (sphere (0 : ℂ) |r|), F₁ z ≤ F₂ z) :
    circleAverage F₁ 0 r ≤ circleAverage F₂ 0 r := by
  have heq : F₁ =ᶠ[codiscreteWithin (sphere (0 : ℂ) |r|)] fun z ↦ min (F₁ z) (F₂ z) :=
    hle.mono fun _ hz ↦ (min_eq_left hz).symm
  rw [circleAverage_congr_codiscreteWithin heq hr]
  exact circleAverage_mono (hF₁.congr_codiscreteWithin heq) hF₂ fun _ _ ↦ min_le_right _ _

private lemma sum_abs_divisor_eq_unintegratedCounting {f : ℂ → ℂ} {R : ℝ}
    (hf : Meromorphic f) (S : Finset ℂ)
    (hS : ∀ a, a ∈ S ↔ a ∈ (MeromorphicOn.divisor f (closedBall (0 : ℂ) R)).support) :
    ∑ a ∈ S, (|MeromorphicOn.divisor f (closedBall (0 : ℂ) R) a| : ℝ) =
      unintegratedCounting f R + unintegratedCounting f⁻¹ R := by
  classical
  let D := MeromorphicOn.divisor f (closedBall (0 : ℂ) R)
  have hD_eq (z) (hz : z ∈ closedBall (0 : ℂ) R) : D z = MeromorphicOn.divisor f univ z := by
    rw [MeromorphicOn.divisor_apply hf.meromorphicOn hz,
      MeromorphicOn.divisor_apply hf.meromorphicOn (mem_univ z)]
  have hS_cb (a) (ha : a ∈ S) : a ∈ closedBall (0 : ℂ) R := D.supportWithinDomain ((hS a).mp ha)
  have hsum_f : unintegratedCounting f R = ∑ a ∈ S, (poleMultiplicity f a : ℝ) := by
    rw [unintegratedCounting_def]
    refine finsum_mem_eq_sum_of_subset _ (fun z hz ↦ (hS z).mpr ?_) hS_cb
    simp only [mem_inter_iff, Function.mem_support, Nat.cast_ne_zero] at hz
    rw [Function.mem_support, hD_eq z hz.1]
    exact fun h0 ↦ hz.2 (by simp [poleMultiplicity_def, h0])
  have hsum_inv : unintegratedCounting f⁻¹ R = ∑ a ∈ S, (poleMultiplicity f⁻¹ a : ℝ) := by
    rw [unintegratedCounting_def]
    refine finsum_mem_eq_sum_of_subset _ (fun z hz ↦ (hS z).mpr ?_) hS_cb
    simp only [mem_inter_iff, Function.mem_support, Nat.cast_ne_zero] at hz
    rw [Function.mem_support, hD_eq z hz.1]
    exact fun h0 ↦ hz.2 (by simp [zeroMultiplicity_def, h0])
  rw [hsum_f, hsum_inv, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [poleMultiplicity_inv_eq_zeroMultiplicity, poleMultiplicity_def, zeroMultiplicity_def,
    ← hD_eq a (hS_cb a ha)]
  have h_int : |D a| = (-(D a)).toNat + (D a).toNat := by
    rcases le_or_gt 0 (D a) with h | h <;> [rw [abs_of_nonneg h]; rw [abs_of_neg h]] <;> omega
  exact_mod_cast h_int

private lemma norm_herglotz_circleAverage_le {f : ℂ → ℂ} {r R : ℝ} {z : ℂ}
    (hf : Meromorphic f) (hr : 0 < r) (hrR : r < R) (hz : ‖z‖ = r) :
    ‖circleAverage (fun ζ ↦ (2 * ζ / (ζ - z) ^ 2) * (log ‖f ζ‖ : ℂ)) 0 R‖ ≤
      (2 * R / (R - r) ^ 2) * (proximity f ⊤ R + proximity f 0 R) := by
  have hR : 0 < R := hr.trans hrR
  have hdiff_pos : 0 < R - r := sub_pos.mpr hrR
  have hker_bound : ∀ ζ ∈ sphere (0 : ℂ) |R|,
      ‖(2 * ζ / (ζ - z) ^ 2) * (log ‖f ζ‖ : ℂ)‖ ≤ (2 * R / (R - r) ^ 2) * |log ‖f ζ‖| := by
    intro ζ hζ
    have hζ_norm : ‖ζ‖ = R := by simpa [mem_sphere, dist_zero_right, abs_of_pos hR] using hζ
    have hsub_ge : R - r ≤ ‖ζ - z‖ := by linarith [norm_sub_norm_le ζ z, hζ_norm, hz]
    rw [norm_mul, norm_div, norm_mul, Complex.norm_ofNat, hζ_norm, norm_pow,
      Complex.norm_real, Real.norm_eq_abs]
    gcongr
  have hnorm_int : CircleIntegrable
      (fun ζ ↦ ‖(2 * ζ / (ζ - z) ^ 2) * (log ‖f ζ‖ : ℂ)‖) 0 R := by
    have hcont : ContinuousOn (fun θ : ℝ ↦ ‖2 * circleMap 0 R θ / (circleMap 0 R θ - z) ^ 2‖)
        (uIcc 0 (2 * π)) := by
      refine (((continuous_const.mul (continuous_circleMap 0 R)).div
        (((continuous_circleMap 0 R).sub continuous_const).pow 2) fun θ ↦ ?_).norm).continuousOn
      have hcm : ‖circleMap 0 R θ‖ = R := by simp [abs_of_pos hR]
      have hne : ‖circleMap 0 R θ - z‖ ≠ 0 :=
        by linarith [norm_sub_norm_le (circleMap 0 R θ) z, hcm, hz]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mp hne)
    have hlog : IntervalIntegrable (fun θ ↦ |log ‖f (circleMap 0 R θ)‖|) volume 0 (2 * π) :=
      hf.meromorphicOn.circleIntegrable_log_norm.abs
    exact (hlog.continuousOn_mul hcont).congr fun _ _ ↦ by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hrhs_int : CircleIntegrable (fun ζ ↦ (2 * R / (R - r) ^ 2) • |log ‖f ζ‖|) 0 R :=
    hf.meromorphicOn.circleIntegrable_log_norm.abs.const_fun_smul
  calc ‖circleAverage (fun ζ ↦ (2 * ζ / (ζ - z) ^ 2) * (log ‖f ζ‖ : ℂ)) 0 R‖
      ≤ circleAverage (fun ζ ↦ ‖(2 * ζ / (ζ - z) ^ 2) * (log ‖f ζ‖ : ℂ)‖) 0 R :=
        norm_circleAverage_le_circleAverage_norm
    _ ≤ circleAverage (fun ζ ↦ (2 * R / (R - r) ^ 2) • |log ‖f ζ‖|) 0 R :=
        circleAverage_mono hnorm_int hrhs_int fun ζ hζ ↦ by
          simpa only [smul_eq_mul] using hker_bound ζ hζ
    _ = (2 * R / (R - r) ^ 2) * (proximity f ⊤ R + proximity f 0 R) := by
        rw [circleAverage_fun_smul, smul_eq_mul, circleAverage_abs_log_norm_eq hf]

private lemma proximity_deriv_div_le_of_ne_top {f : ℂ → ℂ} (hf : Meromorphic f)
    (hntop : ∀ z, meromorphicOrderAt f z ≠ ⊤) :
    let C₀ := max |log ‖f 0‖| |log ‖meromorphicTrailingCoeffAt f 0‖|
    ∀ ⦃r ρ : ℝ⦄, 1 ≤ r → r < ρ →
      proximity (fun z ↦ deriv f z / f z) ⊤ r ≤
        2 * log (66 * (C₀ + 1)) + 2 * posLog (ρ / (ρ - r)) + 2 * posLog (characteristic f ⊤ ρ) := by
  classical
  intro C₀ r ρ hr1 hrρ
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hρ_pos : 0 < ρ := hr_pos.trans hrρ
  have hρ1 : 1 ≤ ρ := hr1.trans hrρ.le
  have hC₀_nn : 0 ≤ C₀ := (abs_nonneg _).trans (le_max_left _ _)
  have hT_nn : 0 ≤ characteristic f ⊤ ρ := characteristic_nonneg hρ1
  have hinv_le (t : ℝ) : characteristic f⁻¹ ⊤ t ≤ characteristic f ⊤ t + C₀ := by
    linarith [(abs_le.mp (characteristic_sub_characteristic_inv_le hf (R := t))).1]
  obtain ⟨R, hR_Ioo, hR_sph_univ⟩ := exists_radius_no_divisor_on_sphere hf
    (r₁ := (2 * r + ρ) / 3) (r₂ := (r + 2 * ρ) / 3) (by linarith) (by linarith)
  have hrR : r < R := by linarith [hR_Ioo.1]
  have hRρ : R < ρ := by linarith [hR_Ioo.2]
  have hR_pos : 0 < R := hr_pos.trans hrR
  have hR1 : 1 ≤ R := hr1.trans hrR.le
  have hRr_ge : (ρ - r) / 3 ≤ R - r := by linarith [hR_Ioo.1]
  have hρR_ge : (ρ - r) / 3 ≤ ρ - R := by linarith [hR_Ioo.2]
  have hρr_pos : 0 < ρ - r := sub_pos.mpr hrρ
  have hsph : ∀ ζ ∈ sphere (0 : ℂ) R, MeromorphicOn.divisor f (closedBall 0 R) ζ = 0 := by
    intro ζ hζ
    rw [MeromorphicOn.divisor_apply hf.meromorphicOn (sphere_subset_closedBall hζ)]
    have h := hR_sph_univ ζ hζ
    rwa [MeromorphicOn.divisor_apply hf.meromorphicOn (mem_univ ζ)] at h
  let D := MeromorphicOn.divisor f (closedBall (0 : ℂ) R)
  have hD_fin : D.support.Finite := D.finiteSupport (isCompact_closedBall 0 R)
  set S : Finset ℂ := hD_fin.toFinset
  have hS_iff : ∀ a, a ∈ S ↔ a ∈ D.support := fun a ↦ hD_fin.mem_toFinset
  have hS_ball : ∀ a ∈ S, ‖a‖ < R := fun a ha ↦ by
    have ha_supp : a ∈ D.support := (hS_iff a).mp ha
    have ha_le : ‖a‖ ≤ R := by
      simpa [mem_closedBall, dist_zero_right] using D.supportWithinDomain ha_supp
    refine lt_of_le_of_ne ha_le fun heq ↦ ha_supp (hsph a ?_)
    simpa [mem_sphere, dist_zero_right] using heq
  set U : ℝ := ρ / (ρ - r)
  set T : ℝ := characteristic f ⊤ ρ
  set V : ℝ := T + C₀ + 1
  have hU_ge1 : 1 ≤ U := (one_le_div hρr_pos).mpr (by linarith)
  have hU_pos : 0 < U := zero_lt_one.trans_le hU_ge1
  have hV_ge1 : 1 ≤ V := by dsimp [V]; linarith
  have hV_pos : 0 < V := zero_lt_one.trans_le hV_ge1
  have hsumD_le : ∑ a ∈ S, (|D a| : ℝ) ≤ 6 * U * (T + C₀) := by
    rw [sum_abs_divisor_eq_unintegratedCounting hf S hS_iff]
    have hρR_le : ρ / (ρ - R) ≤ 3 * U := by
      dsimp [U]
      have h3 : ρ / ((ρ - r) / 3) = 3 * (ρ / (ρ - r)) := by field_simp [hρr_pos.ne']
      rw [← h3]; exact div_le_div_of_nonneg_left hρ_pos.le (by positivity) hρR_ge
    have hn_f : unintegratedCounting f R ≤ 3 * U * T := by
      have h1 := unintegratedCounting_le_mul_logCounting_sub f hR_pos hRρ
      have h2 : logCounting f ⊤ ρ - logCounting f ⊤ R ≤ T := by
        have hN_nn : 0 ≤ logCounting f ⊤ R := logCounting_nonneg hR1
        have hm_nn : 0 ≤ proximity f ⊤ ρ := proximity_nonneg ρ
        change logCounting f ⊤ ρ - logCounting f ⊤ R ≤ proximity f ⊤ ρ + logCounting f ⊤ ρ; linarith
      exact h1.trans (mul_le_mul hρR_le h2
        (sub_nonneg.mpr (logCounting_monotoneOn hR_pos hρ_pos hRρ.le)) (by positivity))
    have hn_inv : unintegratedCounting f⁻¹ R ≤ 3 * U * (T + C₀) := by
      have h1 := unintegratedCounting_le_mul_logCounting_sub f⁻¹ hR_pos hRρ
      have h2 : logCounting f⁻¹ ⊤ ρ - logCounting f⁻¹ ⊤ R ≤ T + C₀ := by
        have hN_nn : 0 ≤ logCounting f⁻¹ ⊤ R := logCounting_nonneg hR1
        have hm_nn : 0 ≤ proximity f⁻¹ ⊤ ρ := proximity_nonneg ρ
        have hc : proximity f⁻¹ ⊤ ρ + logCounting f⁻¹ ⊤ ρ ≤ T + C₀ := hinv_le ρ
        linarith
      exact h1.trans (mul_le_mul hρR_le h2
        (sub_nonneg.mpr (logCounting_monotoneOn hR_pos hρ_pos hRρ.le)) (by positivity))
    nlinarith
  let A : ℝ := 54 * U ^ 2 * (T + C₀)
  let term : ℂ → ℂ → ℝ := fun a z ↦ (|D a| : ℝ) • ‖z - a‖ ^ (-(1 / 2 : ℝ))
  let G : ℂ → ℝ := fun z ↦ Real.sqrt A + ∑ a ∈ S, term a z
  have hA_nn : 0 ≤ A := by positivity
  have hterm_int : ∀ a ∈ S, CircleIntegrable (term a) 0 r := fun a _ ↦
    (circleIntegrable_norm_sub_rpow_neg_half hr_pos a).const_fun_smul
  have hsum_int : CircleIntegrable (fun z ↦ ∑ a ∈ S, term a z) 0 r := by
    have h := CircleIntegrable.sum S hterm_int
    rwa [show (∑ a ∈ S, term a) = fun z ↦ ∑ a ∈ S, term a z by ext z; simp] at h
  have hG_int : CircleIntegrable G 0 r := (circleIntegrable_const _ _ _).add hsum_int
  have hG_nn (z : ℂ) : 0 ≤ G z :=
    add_nonneg (Real.sqrt_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ smul_nonneg (by positivity) (rpow_nonneg (norm_nonneg _) _))
  have hpt : ∀ᶠ z in codiscreteWithin (sphere (0 : ℂ) |r|),
      Real.sqrt ‖deriv f z / f z‖ ≤ G z := by
    have hAn : ∀ᶠ z in codiscreteWithin (sphere (0 : ℂ) |r|), AnalyticAt ℂ f z :=
      hf.meromorphicOn.analyticAt_mem_codiscreteWithin
    have hNe : ∀ᶠ z in codiscreteWithin (sphere (0 : ℂ) |r|), f z ≠ 0 :=
      hf.meromorphicOn.codiscreteWithin_setOfPred_ne_zero fun u _ ↦ hntop u
    filter_upwards [self_mem_codiscreteWithin (sphere (0 : ℂ) |r|), hAn, hNe] with z hz_sph hfz hfz0
    have hz_norm : ‖z‖ = r := by simpa [mem_sphere, dist_zero_right, abs_of_pos hr_pos] using hz_sph
    have hz_ball : z ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff, hz_norm]; exact hrR
    have hpj := deriv_div_eq_poisson_jensen hR_pos hf.meromorphicOn
      (fun u _ ↦ hntop u) hsph hz_ball hfz hfz0
    have hfinsum_eq :
        ∑ᶠ a ∈ ball (0 : ℂ) R, (D a : ℂ) *
          ((z - a)⁻¹ + starRingEnd ℂ a / ((R : ℂ) ^ 2 - starRingEnd ℂ a * z)) =
        ∑ a ∈ S, (D a : ℂ) *
          ((z - a)⁻¹ + starRingEnd ℂ a / ((R : ℂ) ^ 2 - starRingEnd ℂ a * z)) := by
      refine finsum_mem_eq_sum_of_subset _ (fun a ha ↦ ?_)
        (fun a ha ↦ mem_ball_zero_iff.mpr (hS_ball a ha))
      simp only [mem_inter_iff, Function.mem_support, mul_ne_zero_iff, Int.cast_ne_zero] at ha
      exact (hS_iff a).mpr ha.2.1
    have hI_le : ‖circleAverage (fun ζ ↦ (2 * ζ / (ζ - z) ^ 2) * (log ‖f ζ‖ : ℂ)) 0 R‖ ≤
        36 * U ^ 2 * (T + C₀) := by
      have h1 := norm_herglotz_circleAverage_le hf hr_pos hrR hz_norm
      have hprox : proximity f ⊤ R + proximity f 0 R ≤ 2 * (T + C₀) := by
        have hTR : proximity f ⊤ R + logCounting f ⊤ R ≤ T :=
          characteristic_monotoneOn hf hR_pos hρ_pos hRρ.le
        have hm1 : proximity f ⊤ R ≤ T := by
          have hN : 0 ≤ logCounting f ⊤ R := logCounting_nonneg hR1
          linarith
        have hm2 : proximity f 0 R ≤ T + C₀ := by
          rw [← proximity_inv]
          have hN : 0 ≤ logCounting f⁻¹ ⊤ R := logCounting_nonneg hR1
          have hc : proximity f⁻¹ ⊤ R + logCounting f⁻¹ ⊤ R ≤ characteristic f ⊤ R + C₀ := hinv_le R
          change proximity f⁻¹ ⊤ R ≤ T + C₀; change characteristic f ⊤ R ≤ T at hTR; linarith
        linarith
      have hfrac : 2 * R / (R - r) ^ 2 ≤ 18 * U ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hRr_ge 2
        calc 2 * R / (R - r) ^ 2
            ≤ 2 * ρ / ((ρ - r) / 3) ^ 2 := by gcongr
          _ = 18 * U ^ 2 / ρ := by dsimp [U]; field_simp [hρr_pos.ne', hρ_pos.ne']; ring
          _ ≤ 18 * U ^ 2 := div_le_self (by positivity) hρ1
      exact h1.trans ((mul_le_mul hfrac hprox
        (add_nonneg (proximity_nonneg R) (proximity_nonneg R))
        (by positivity)).trans_eq (by ring))
    have hB_le : ‖∑ a ∈ S, (D a : ℂ) *
        ((z - a)⁻¹ + starRingEnd ℂ a / ((R : ℂ) ^ 2 - starRingEnd ℂ a * z))‖ ≤
        18 * U ^ 2 * (T + C₀) + ∑ a ∈ S, (|D a| : ℝ) * ‖z - a‖⁻¹ := by
      have htri : ‖∑ a ∈ S, (D a : ℂ) *
          ((z - a)⁻¹ + starRingEnd ℂ a / ((R : ℂ) ^ 2 - starRingEnd ℂ a * z))‖ ≤
          ∑ a ∈ S, (|D a| : ℝ) * (‖z - a‖⁻¹ + 3 / (ρ - r)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha ↦ ?_)
        rw [norm_mul, Complex.norm_intCast]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (norm_add_le _ _).trans (add_le_add (by rw [norm_inv]) ?_)
        have ha_lt := hS_ball a ha
        have hden_ge : R * (R - r) ≤ ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * z‖ := by
          have h1 := norm_sub_norm_le ((R : ℂ) ^ 2) (starRingEnd ℂ a * z)
          rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
            norm_mul, Complex.norm_conj, hz_norm] at h1
          nlinarith
        rw [norm_div, Complex.norm_conj]
        calc ‖a‖ / ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * z‖
            ≤ R / (R * (R - r)) := div_le_div₀ hR_pos.le ha_lt.le
              (mul_pos hR_pos (sub_pos.mpr hrR)) hden_ge
          _ = 1 / (R - r) := by field_simp [hR_pos.ne', (sub_pos.mpr hrR).ne']
          _ ≤ 1 / ((ρ - r) / 3) := one_div_le_one_div_of_le (by positivity) hRr_ge
          _ = 3 / (ρ - r) := by field_simp [hρr_pos.ne']
      have hsplit : ∑ a ∈ S, (|D a| : ℝ) * (‖z - a‖⁻¹ + 3 / (ρ - r)) =
          (3 / (ρ - r)) * (∑ a ∈ S, (|D a| : ℝ)) + ∑ a ∈ S, (|D a| : ℝ) * ‖z - a‖⁻¹ := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]; ring
      have hconst : (3 / (ρ - r)) * (∑ a ∈ S, (|D a| : ℝ)) ≤ 18 * U ^ 2 * (T + C₀) := by
        have h1 := mul_le_mul_of_nonneg_left hsumD_le (by positivity : (0 : ℝ) ≤ 3 / (ρ - r))
        have h2 : (3 / (ρ - r)) * (6 * U * (T + C₀)) = 18 * U ^ 2 / ρ * (T + C₀) := by
          dsimp [U]; field_simp [hρr_pos.ne', hρ_pos.ne']; ring
        rw [h2] at h1
        exact h1.trans
          (mul_le_mul_of_nonneg_right (div_le_self (by positivity) hρ1) (by positivity))
      linarith
    have hnorm_le : ‖deriv f z / f z‖ ≤ A + ∑ a ∈ S, (|D a| : ℝ) * ‖z - a‖⁻¹ := by
      rw [hpj, hfinsum_eq]; refine (norm_add_le _ _).trans ?_; dsimp [A]; linarith
    have hsum_nn : 0 ≤ ∑ a ∈ S, (|D a| : ℝ) * ‖z - a‖⁻¹ :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (by positivity)
    calc Real.sqrt ‖deriv f z / f z‖
        ≤ Real.sqrt (A + ∑ a ∈ S, (|D a| : ℝ) * ‖z - a‖⁻¹) := Real.sqrt_le_sqrt hnorm_le
      _ ≤ Real.sqrt A + Real.sqrt (∑ a ∈ S, (|D a| : ℝ) * ‖z - a‖⁻¹) :=
          sqrt_add_le_add_sqrt hA_nn hsum_nn
      _ ≤ Real.sqrt A + ∑ a ∈ S, Real.sqrt ((|D a| : ℝ) * ‖z - a‖⁻¹) := by
          gcongr; exact sqrt_sum_le_sum_sqrt S fun _ _ ↦ mul_nonneg (by positivity) (by positivity)
      _ ≤ Real.sqrt A + ∑ a ∈ S, term a z := by
          gcongr with a ha
          dsimp only [term]; rw [smul_eq_mul, Real.sqrt_mul (by positivity)]
          have hDa1 : (1 : ℝ) ≤ (|D a| : ℝ) := mod_cast Int.one_le_abs ((hS_iff a).mp ha)
          have hsqDa : Real.sqrt (|D a| : ℝ) ≤ (|D a| : ℝ) :=
            (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by linarith))
          have hinv_sq : Real.sqrt ‖z - a‖⁻¹ = ‖z - a‖ ^ (-(1 / 2 : ℝ)) := by
            rw [Real.sqrt_eq_rpow, Real.inv_rpow (norm_nonneg _), ← Real.rpow_neg (norm_nonneg _)]
          rw [hinv_sq]
          exact mul_le_mul_of_nonneg_right hsqDa (rpow_nonneg (norm_nonneg _) _)
  set M := circleAverage G 0 r
  have hM_nn : 0 ≤ M := circleAverage_nonneg_of_nonneg fun z _ ↦ hG_nn z
  have hM_le : M ≤ 32 * U * V := by
    have hM_eq : M = Real.sqrt A +
        ∑ a ∈ S, (|D a| : ℝ) * circleAverage (fun z ↦ ‖z - a‖ ^ (-(1 / 2 : ℝ))) 0 r := by
      dsimp only [M, G]
      rw [circleAverage_fun_add (circleIntegrable_const _ _ _) hsum_int,
        circleAverage_const, circleAverage_fun_sum hterm_int]
      congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp only [term]; rw [circleAverage_fun_smul, smul_eq_mul]
    have hsqA : Real.sqrt A ≤ 8 * U * V := by
      have hA_le : A ≤ (8 * U * V) ^ 2 := by dsimp [A, V]; nlinarith [sq_nonneg U, hT_nn, hC₀_nn]
      exact (Real.sqrt_le_sqrt hA_le).trans_eq (Real.sqrt_sq (by positivity))
    have hsum_avg : ∑ a ∈ S, (|D a| : ℝ) *
        circleAverage (fun z ↦ ‖z - a‖ ^ (-(1 / 2 : ℝ))) 0 r ≤ 24 * U * V := by
      calc ∑ a ∈ S, (|D a| : ℝ) * circleAverage (fun z ↦ ‖z - a‖ ^ (-(1 / 2 : ℝ))) 0 r
          ≤ ∑ a ∈ S, (|D a| : ℝ) * (4 / Real.sqrt r) := Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left (circleAverage_norm_sub_rpow_neg_half_le hr_pos a)
              (by positivity)
        _ = (4 / Real.sqrt r) * ∑ a ∈ S, (|D a| : ℝ) := by rw [← Finset.sum_mul, mul_comm]
        _ ≤ 4 * (6 * U * (T + C₀)) := mul_le_mul
            (div_le_self (by norm_num) (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hr1))
            hsumD_le (Finset.sum_nonneg fun _ _ ↦ by positivity) (by norm_num)
        _ ≤ 24 * U * V := by dsimp [V]; nlinarith
    linarith
  have hprox_le_log : proximity (fun z ↦ deriv f z / f z) ⊤ r ≤ 2 * log (1 + M) := by
    rw [proximity_top]
    let H : ℂ → ℝ := fun z ↦ (2 / (1 + M)) • (G z - M)
    let F₂ : ℂ → ℝ := fun z ↦ 2 * log (1 + M) + H z
    have hF₁_int : CircleIntegrable (fun z ↦ posLog ‖deriv f z / f z‖) 0 r :=
      (hf.deriv.div hf).meromorphicOn.circleIntegrable_posLog_norm
    have hH_int : CircleIntegrable H 0 r :=
      (hG_int.sub (circleIntegrable_const M 0 r)).const_fun_smul
    have hF₂_int : CircleIntegrable F₂ 0 r := (circleIntegrable_const _ _ _).add hH_int
    have hle_cod : ∀ᶠ z in codiscreteWithin (sphere (0 : ℂ) |r|),
        posLog ‖deriv f z / f z‖ ≤ F₂ z := by
      filter_upwards [hpt] with z hz
      calc posLog ‖deriv f z / f z‖
          ≤ 2 * log (1 + Real.sqrt ‖deriv f z / f z‖) :=
            posLog_le_two_mul_log_one_add_sqrt (norm_nonneg _)
        _ ≤ 2 * log (1 + G z) := mul_le_mul_of_nonneg_left
            (log_le_log (by linarith [Real.sqrt_nonneg ‖deriv f z / f z‖]) (by linarith))
            zero_le_two
        _ ≤ 2 * (log (1 + M) + (G z - M) / (1 + M)) :=
            mul_le_mul_of_nonneg_left (log_one_add_le_tangent (hG_nn z) hM_nn) zero_le_two
        _ = F₂ z := by dsimp [F₂, H]; ring
    have havg := circleAverage_le_of_codiscreteWithin_le hr_pos.ne' hF₁_int hF₂_int hle_cod
    have hF₂_avg : circleAverage F₂ 0 r = 2 * log (1 + M) := by
      dsimp only [F₂]
      rw [circleAverage_fun_add (circleIntegrable_const _ _ _) hH_int, circleAverage_const]
      have hH_avg : circleAverage H 0 r = 0 := by
        dsimp only [H]
        rw [circleAverage_fun_smul, circleAverage_fun_sub hG_int (circleIntegrable_const M 0 r),
          circleAverage_const]
        simp [M]
      rw [hH_avg, add_zero]
    linarith
  have h1M_le : 1 + M ≤ 33 * U * V := by nlinarith
  have hV_le : V ≤ (C₀ + 1) * (1 + T) := by dsimp [V]; nlinarith
  calc proximity (fun z ↦ deriv f z / f z) ⊤ r
      ≤ 2 * log (1 + M) := hprox_le_log
    _ ≤ 2 * log (33 * U * V) :=
        mul_le_mul_of_nonneg_left (log_le_log (by linarith) h1M_le) zero_le_two
    _ ≤ 2 * log (33 * U * ((C₀ + 1) * (1 + T))) :=
        mul_le_mul_of_nonneg_left
          (log_le_log (by positivity) (mul_le_mul_of_nonneg_left hV_le (by positivity))) zero_le_two
    _ = 2 * log (33 * (C₀ + 1)) + 2 * log U + 2 * log (1 + T) := by
        rw [show 33 * U * ((C₀ + 1) * (1 + T)) = (33 * (C₀ + 1)) * U * (1 + T) by ring,
          log_mul (by positivity) (by positivity), log_mul (by positivity) hU_pos.ne']
        ring
    _ ≤ 2 * log (33 * (C₀ + 1)) + 2 * posLog U + 2 * (posLog T + log 2) := by
        have hlogU : log U = posLog U :=
          (posLog_eq_log (by rw [abs_of_nonneg hU_pos.le]; exact hU_ge1)).symm
        rw [hlogU]; linarith [log_one_add_le_posLog (x := T)]
    _ = 2 * log (66 * (C₀ + 1)) + 2 * posLog U + 2 * posLog T := by
        rw [show 66 * (C₀ + 1) = 2 * (33 * (C₀ + 1)) by ring, log_mul two_ne_zero (by positivity)]
        ring

/-- **Gol'dberg–Grinshtein quantitative logarithmic derivative bound**: for any meromorphic
`f : ℂ → ℂ`, there exists `C ≥ 0` (depending only on `f`) such that for all `1 ≤ r < ρ`,
`proximity (deriv f / f) ⊤ r ≤ C + 2 * posLog (ρ / (ρ - r)) + 2 * posLog (characteristic f ⊤ ρ)`. -/
theorem proximity_deriv_div_le {f : ℂ → ℂ} (hf : Meromorphic f) :
    ∃ C ≥ 0, ∀ ⦃r ρ : ℝ⦄, 1 ≤ r → r < ρ →
      proximity (fun z ↦ deriv f z / f z) ⊤ r ≤
        C + 2 * posLog (ρ / (ρ - r)) + 2 * posLog (characteristic f ⊤ ρ) := by
  by_cases hntop : ∀ z, meromorphicOrderAt f z ≠ ⊤
  · set C₀ := max |log ‖f 0‖| |log ‖meromorphicTrailingCoeffAt f 0‖|
    have hC₀ : 0 ≤ C₀ := (abs_nonneg _).trans (le_max_left _ _)
    refine ⟨2 * log (66 * (C₀ + 1)), mul_nonneg zero_le_two (log_nonneg (by linarith)),
      proximity_deriv_div_le_of_ne_top hf hntop⟩
  · push Not at hntop
    have hzero : f =ᶠ[codiscrete ℂ] 0 :=
      (Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero hf).mp hntop
    refine ⟨0, le_rfl, fun r ρ hr1 _ ↦ ?_⟩
    have hdiv0 : (fun z ↦ deriv f z / f z) =ᶠ[codiscrete ℂ] fun _ ↦ (0 : ℂ) :=
      hzero.mono fun _ hz ↦ by simp [hz]
    rw [proximity_congr_codiscrete hdiv0 (by linarith), proximity_const]
    simp only [norm_zero, posLog_zero]
    linarith [posLog_nonneg (x := ρ / (ρ - r)), posLog_nonneg (x := characteristic f ⊤ ρ)]

end GoldbergGrinshtein

/-! ### Section 3: Classical Nevanlinna Lemma on the Logarithmic Derivative -/

section LogDerivLemma

private lemma deriv_eventuallyEq_zero_codiscrete {g : ℂ → ℂ} (hg : Meromorphic g)
    (hzero : g =ᶠ[codiscrete ℂ] 0) : deriv g =ᶠ[codiscrete ℂ] 0 :=
  (hg.meromorphicOn.deriv_eventuallyEq_codiscreteWithin
    (Meromorphic.const (0 : ℂ)).meromorphicOn hzero).mono fun _ hz ↦ by simpa [deriv_const] using hz

private lemma divisor_negPart_deriv_le_add_one {g : ℂ → ℂ} (hg : Meromorphic g) (z : ℂ) :
    (MeromorphicOn.divisor (deriv g) univ)⁻ z ≤
      if 0 < (MeromorphicOn.divisor g univ)⁻ z then
        (MeromorphicOn.divisor g univ)⁻ z + 1 else 0 := by
  rcases lt_or_ge (meromorphicOrderAt g z) 0 with hneg | hnonneg
  · cases hord : meromorphicOrderAt g z with
    | top => simp [hord] at hneg
    | coe n =>
      have hn : n < 0 := WithTop.coe_lt_coe.mp (hord ▸ hneg)
      have hdord := meromorphicOrderAt_deriv_eq_sub_one (Int.cast_ne_zero.mpr (by omega)) hord
      have hg_val : (MeromorphicOn.divisor g univ)⁻ z = -n := by
        change max (-(MeromorphicOn.divisor g univ z)) 0 = -n
        rw [hg.meromorphicOn.divisor_apply (mem_univ z), hord]
        simp only [WithTop.untop₀_coe]; omega
      have hdg_val : (MeromorphicOn.divisor (deriv g) univ)⁻ z = -n + 1 := by
        change max (-(MeromorphicOn.divisor (deriv g) univ z)) 0 = -n + 1
        rw [hg.deriv.meromorphicOn.divisor_apply (mem_univ z), hdord]
        simp only [WithTop.untop₀_coe]; omega
      rw [hg_val, hdg_val, ite_eq_left (by omega)]
  · obtain ⟨G, hGa, hGeq⟩ := (hg z).meromorphicOrderAt_nonneg_iff.mp hnonneg
    have hdf_nn : 0 ≤ MeromorphicOn.divisor (deriv g) univ z := by
      rw [hg.deriv.meromorphicOn.divisor_apply (mem_univ z),
        meromorphicOrderAt_congr hGeq.nhdsNE_deriv]
      exact WithTop.untop₀_nonneg.mpr hGa.deriv.meromorphicOrderAt_nonneg
    have hzero : (MeromorphicOn.divisor (deriv g) univ)⁻ z = 0 := negPart_eq_zero.mpr hdf_nn
    rw [hzero]; split_ifs <;> omega

private lemma divisor_negPart_iteratedDeriv_le {f : ℂ → ℂ} (hf : Meromorphic f) (k : ℕ) :
    (MeromorphicOn.divisor (iteratedDeriv k f) univ)⁻ ≤
      (k + 1) • (MeromorphicOn.divisor f univ)⁻ := fun z ↦ by
  induction k with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    have hstep := divisor_negPart_deriv_le_add_one (meromorphic_iteratedDeriv hf k) z
    rw [← iteratedDeriv_succ] at hstep
    have hf_nn := negPart_nonneg (MeromorphicOn.divisor f univ) z
    change (MeromorphicOn.divisor (iteratedDeriv (k + 1) f) univ)⁻ z ≤
      ((k + 1 : ℤ) + 1) * (MeromorphicOn.divisor f univ)⁻ z
    change (MeromorphicOn.divisor (iteratedDeriv k f) univ)⁻ z ≤
      (k + 1 : ℤ) * (MeromorphicOn.divisor f univ)⁻ z at ih
    split_ifs at hstep with hpos
    · have hf_pos : 1 ≤ (MeromorphicOn.divisor f univ)⁻ z := by
        have hk_nn : (0 : ℤ) < k + 1 := by omega
        nlinarith
      linarith
    · exact hstep.trans (mul_nonneg (by omega) hf_nn)

/-- Pole-counting bound for higher derivatives: for any meromorphic `f : ℂ → ℂ`, `k : ℕ`, and
`1 ≤ r`, `logCounting (iteratedDeriv k f) ⊤ r ≤ (k + 1) * logCounting f ⊤ r`. -/
theorem logCounting_iteratedDeriv_top_le {f : ℂ → ℂ} (hf : Meromorphic f) (k : ℕ)
    {r : ℝ} (hr : 1 ≤ r) :
    logCounting (iteratedDeriv k f) ⊤ r ≤ (k + 1 : ℝ) * logCounting f ⊤ r := by
  have hle :=
    Function.locallyFinsuppWithin.logCounting_le (divisor_negPart_iteratedDeriv_le hf k) hr
  rw [map_nsmul] at hle
  simp only [nsmul_eq_mul, Pi.mul_apply, Nat.cast_add, Nat.cast_one, Pi.add_apply,
    Pi.natCast_apply, Pi.one_apply] at hle
  simpa only [logCounting_top] using hle

/-- Pointwise characteristic bound for higher derivatives: for any meromorphic `f : ℂ → ℂ`,
`k : ℕ`, and `1 ≤ r`,
`characteristic (iteratedDeriv k f) ⊤ r ≤ (k + 1) * characteristic f ⊤ r + m(r, f⁽ᵏ⁾ / f)`. -/
private lemma characteristic_iteratedDeriv_le_add_proximity {f : ℂ → ℂ} (hf : Meromorphic f)
    (k : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    characteristic (iteratedDeriv k f) ⊤ r ≤
      (k + 1 : ℝ) * characteristic f ⊤ r +
        proximity (fun z ↦ iteratedDeriv k f z / f z) ⊤ r := by
  by_cases hntop : ∀ z, meromorphicOrderAt f z ≠ ⊤
  · have hgk := meromorphic_iteratedDeriv hf k
    have hfac : iteratedDeriv k f =ᶠ[codiscrete ℂ]
        (fun z ↦ iteratedDeriv k f z / f z) * f :=
      (hf.meromorphicOn.codiscreteWithin_setOfPred_ne_zero fun u _ ↦ hntop u).mono
        fun _ hz ↦ by simp [Pi.mul_apply, div_mul_cancel₀ _ hz]
    have hprox : proximity (iteratedDeriv k f) ⊤ r ≤
        proximity (fun z ↦ iteratedDeriv k f z / f z) ⊤ r + proximity f ⊤ r := by
      rw [proximity_congr_codiscrete hfac (by linarith)]
      exact proximity_mul_top_le (hgk.div hf) hf r
    have hN := logCounting_iteratedDeriv_top_le hf k hr
    have hm_nn : 0 ≤ proximity f ⊤ r := proximity_nonneg r
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    change proximity (iteratedDeriv k f) ⊤ r + logCounting (iteratedDeriv k f) ⊤ r ≤
      (k + 1 : ℝ) * (proximity f ⊤ r + logCounting f ⊤ r) +
        proximity (fun z ↦ iteratedDeriv k f z / f z) ⊤ r
    nlinarith
  · push Not at hntop
    have hzero := (Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero hf).mp hntop
    have hzero_k : iteratedDeriv k f =ᶠ[codiscrete ℂ] 0 := by
      induction k with
      | zero => simpa [iteratedDeriv_zero] using hzero
      | succ k ih =>
        rw [iteratedDeriv_succ]
        exact deriv_eventuallyEq_zero_codiscrete (meromorphic_iteratedDeriv hf k) ih
    rw [characteristic_congr_codiscrete hzero_k (by linarith)]
    simp only [characteristic_zero]
    have hT_nn : 0 ≤ characteristic f ⊤ r := characteristic_nonneg hr
    have hm_nn : 0 ≤ proximity (fun z ↦ iteratedDeriv k f z / f z) ⊤ r := proximity_nonneg r
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith

/-- Pointwise characteristic bound for the derivative: for any meromorphic `f : ℂ → ℂ` and `1 ≤ r`,
`characteristic (deriv f) ⊤ r ≤ 2 * characteristic f ⊤ r + proximity (deriv f / f) ⊤ r`. -/
theorem characteristic_deriv_le_two_mul_add_proximity {f : ℂ → ℂ} (hf : Meromorphic f)
    {r : ℝ} (hr : 1 ≤ r) :
    characteristic (deriv f) ⊤ r ≤
      2 * characteristic f ⊤ r + proximity (fun z ↦ deriv f z / f z) ⊤ r := by
  simpa [iteratedDeriv_one, one_add_one_eq_two] using
    characteristic_iteratedDeriv_le_add_proximity hf 1 hr

private lemma posLog_midpoint_left_le {r ρ : ℝ} (hr1 : 1 ≤ r) (hrρ : r < ρ) :
    posLog (((r + ρ) / 2) / ((r + ρ) / 2 - r)) ≤ log 2 + posLog (ρ / (ρ - r)) := by
  set m := (r + ρ) / 2
  have hrm : r < m := by dsimp [m]; linarith
  have hρr_pos : 0 < ρ - r := sub_pos.mpr hrρ
  have hle : m / (m - r) ≤ 2 * (ρ / (ρ - r)) := by
    have hm_sub : m - r = (ρ - r) / 2 := by dsimp [m]; ring
    have hdiv : m / ((ρ - r) / 2) = 2 * (m / (ρ - r)) := by field_simp [hρr_pos.ne']
    rw [hm_sub, hdiv]; gcongr; dsimp [m]; linarith
  have hm_pos : 0 < m := zero_lt_one.trans_le (hr1.trans hrm.le)
  have hnn : -1 ≤ m / (m - r) := neg_one_lt_zero.le.trans (div_pos hm_pos (sub_pos.mpr hrm)).le
  exact ((posLog_le_posLog hnn hle).trans posLog_mul).trans_eq
    (by rw [posLog_eq_log (by rw [abs_of_nonneg zero_le_two]; exact one_le_two)])

private lemma posLog_midpoint_right_le {r ρ : ℝ} (hrρ : r < ρ) :
    posLog (ρ / (ρ - (r + ρ) / 2)) ≤ log 2 + posLog (ρ / (ρ - r)) := by
  have hρr_pos : 0 < ρ - r := sub_pos.mpr hrρ
  have heq : ρ / (ρ - (r + ρ) / 2) = 2 * (ρ / (ρ - r)) := by
    rw [show ρ - (r + ρ) / 2 = (ρ - r) / 2 by ring]; field_simp [hρr_pos.ne']
  rw [heq]
  exact posLog_mul.trans_eq
    (by rw [posLog_eq_log (by rw [abs_of_nonneg zero_le_two]; exact one_le_two)])

private lemma characteristic_iteratedDeriv_le_shift {f : ℂ → ℂ} (hf : Meromorphic f) (k : ℕ) :
    ∃ A ≥ (1 : ℝ), ∃ B ≥ (0 : ℝ), ∀ ⦃r ρ : ℝ⦄, 1 ≤ r → r < ρ →
      characteristic (iteratedDeriv k f) ⊤ r ≤
        A * characteristic f ⊤ ρ + B * (1 + posLog (ρ / (ρ - r))) := by
  induction k with
  | zero =>
    refine ⟨1, le_rfl, 0, le_rfl, fun r ρ hr1 hrρ ↦ ?_⟩
    simpa [iteratedDeriv_zero] using characteristic_monotoneOn hf
      (mem_Ioi.mpr (zero_lt_one.trans_le hr1)) (mem_Ioi.mpr (by linarith)) hrρ.le
  | succ k ih =>
    obtain ⟨A, hA1, B, hB0, hIH⟩ := ih
    have hgk := meromorphic_iteratedDeriv hf k
    obtain ⟨C, hC0, hgg⟩ := proximity_deriv_div_le hgk
    refine ⟨4 * A, by linarith, 4 * B + C + 2 + (4 * B + 2) * log 2, by positivity,
      fun r ρ hr1 hrρ ↦ ?_⟩
    set m : ℝ := (r + ρ) / 2
    have hrm : r < m := by dsimp [m]; linarith
    have hmρ : m < ρ := by dsimp [m]; linarith
    have hm1 : 1 ≤ m := hr1.trans hrm.le
    have hlog_rm : posLog (m / (m - r)) ≤ log 2 + posLog (ρ / (ρ - r)) :=
      posLog_midpoint_left_le hr1 hrρ
    have hlog_mρ : posLog (ρ / (ρ - m)) ≤ log 2 + posLog (ρ / (ρ - r)) :=
      posLog_midpoint_right_le hrρ
    have h1 : characteristic (iteratedDeriv (k + 1) f) ⊤ r ≤
        2 * characteristic (iteratedDeriv k f) ⊤ r +
          proximity (fun z ↦ deriv (iteratedDeriv k f) z / iteratedDeriv k f z) ⊤ r := by
      rw [iteratedDeriv_succ]; exact characteristic_deriv_le_two_mul_add_proximity hgk hr1
    have h2 := hgg hr1 hrm
    have hmono := characteristic_monotoneOn hgk (mem_Ioi.mpr (zero_lt_one.trans_le hr1))
      (mem_Ioi.mpr (zero_lt_one.trans_le hm1)) hrm.le
    have hpl_le := (posLog_le_abs (characteristic (iteratedDeriv k f) ⊤ m)).trans_eq
      (abs_of_nonneg (characteristic_nonneg hm1))
    have h3 := hIH hm1 hmρ
    have hB_mρ := mul_le_mul_of_nonneg_left (by linarith : 1 + posLog (ρ / (ρ - m)) ≤
      1 + log 2 + posLog (ρ / (ρ - r))) hB0
    have hpl_nn : 0 ≤ posLog (ρ / (ρ - r)) := posLog_nonneg
    have hlog2_nn : 0 ≤ log 2 := log_nonneg one_le_two
    have hexp : 4 * (B * (1 + log 2 + posLog (ρ / (ρ - r)))) + C +
        2 * (log 2 + posLog (ρ / (ρ - r))) + 2 +
        (C + (4 * B + 2) * log 2) * posLog (ρ / (ρ - r)) =
        (4 * B + C + 2 + (4 * B + 2) * log 2) * (1 + posLog (ρ / (ρ - r))) := by ring
    linarith [mul_nonneg (by positivity : 0 ≤ C + (4 * B + 2) * log 2) hpl_nn]

private lemma exists_volume_le_two_proximity_deriv_iteratedDeriv_div_le
    {f : ℂ → ℂ} (hf : IsTranscendental f) (k : ℕ) :
    ∃ E : Set ℝ, volume E ≤ ENNReal.ofReal 2 ∧ volume E < ⊤ ∧ HasZeroUpperDensity E ∧
      ∃ C > 0, ∀ᶠ r in atTop, r ∉ E →
        proximity (fun z ↦ deriv (iteratedDeriv k f) z / iteratedDeriv k f z) ⊤ r ≤
          C * (posLog (characteristic f ⊤ r) + Real.log r) := by
  obtain ⟨C, hC0, hgg⟩ := proximity_deriv_div_le (meromorphic_iteratedDeriv hf.meromorphic k)
  obtain ⟨A, hA1, B, hB0, hshift⟩ := characteristic_iteratedDeriv_le_shift hf.meromorphic k
  obtain ⟨r₁, hr₁⟩ :=
    eventually_atTop.mp (hf.tendsto_characteristic_top_atTop.eventually_ge_atTop 1)
  set r₀ := max r₁ 1
  have hr₀_ge1 : 1 ≤ r₀ := le_max_right r₁ 1
  have hT1 (r) (hr : r₀ ≤ r) : 1 ≤ characteristic f ⊤ r := hr₁ r ((le_max_left r₁ 1).trans hr)
  have hT_mono : MonotoneOn (characteristic f ⊤) (Ici r₀) :=
    (characteristic_monotoneOn hf.meromorphic).mono fun _ hr ↦
      zero_lt_one.trans_le (hr₀_ge1.trans hr)
  set E : Set ℝ := {r : ℝ | r₀ ≤ r ∧
    2 * characteristic f ⊤ r < characteristic f ⊤ (r + 1 / characteristic f ⊤ r)}
  set D : ℝ := 2 * A + B * (5 + 2 * log 2)
  set K : ℝ := C + 4 * log 2 + 2 * posLog D
  have hE_vol : volume E ≤ ENNReal.ofReal 2 := volume_borel_growth_le hT_mono hT1
  refine ⟨E, hE_vol, hE_vol.trans_lt ENNReal.ofReal_lt_top,
    hasZeroUpperDensity_borel_growth hT_mono hT1, K + 4, ?_, ?_⟩
  · have hlog2 : 0 ≤ log 2 := log_nonneg one_le_two
    have hplD : 0 ≤ posLog D := posLog_nonneg
    dsimp [K]; linarith
  · filter_upwards [eventually_ge_atTop (max r₀ (Real.exp 1))] with r hr hrE
    have hr_r₀ : r₀ ≤ r := (le_max_left r₀ (Real.exp 1)).trans hr
    have hr_exp : Real.exp 1 ≤ r := (le_max_right r₀ (Real.exp 1)).trans hr
    have hr1 : 1 ≤ r := hr₀_ge1.trans hr_r₀
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    set T : ℝ := characteristic f ⊤ r
    have hT_ge1 : 1 ≤ T := hT1 r hr_r₀
    have hT_pos : 0 < T := zero_lt_one.trans_le hT_ge1
    set ρ : ℝ := r + 1 / T
    have hrρ : r < ρ := by dsimp [ρ]; linarith [one_div_pos.mpr hT_pos]
    have hTρ : characteristic f ⊤ ρ ≤ 2 * T := by by_contra! hgt; exact hrE ⟨hr_r₀, hgt⟩
    set m : ℝ := (r + ρ) / 2
    have hrm : r < m := by dsimp [m]; linarith
    have hmρ : m < ρ := by dsimp [m]; linarith
    have hm1 : 1 ≤ m := hr1.trans hrm.le
    have hρr_eq : ρ / (ρ - r) = r * T + 1 := by
      rw [show ρ - r = 1 / T by dsimp [ρ]; ring]; dsimp [ρ]; field_simp [hT_pos.ne']
    have hlog_ρr : posLog (ρ / (ρ - r)) ≤ log 2 + log r + log T := by
      have h1 := posLog_le_posLog (neg_one_lt_zero.le.trans (by rw [hρr_eq]; positivity))
        (by rw [hρr_eq]; nlinarith : ρ / (ρ - r) ≤ 2 * r * T)
      have h2 : posLog (2 * r * T) = log 2 + log r + log T := by
        rw [posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; nlinarith),
          log_mul (mul_pos two_pos hr_pos).ne' hT_pos.ne', log_mul two_ne_zero hr_pos.ne']
      linarith
    have hlog_rm : posLog (m / (m - r)) ≤ 2 * log 2 + log r + log T := by
      linarith [posLog_midpoint_left_le hr1 hrρ]
    have hlog_mρ : posLog (ρ / (ρ - m)) ≤ 2 * log 2 + log r + log T := by
      linarith [posLog_midpoint_right_le hrρ]
    have hTm_le : characteristic (iteratedDeriv k f) ⊤ m ≤ D * (r * T) := by
      have h1 := hshift hm1 hmρ
      have hr_le := le_mul_of_one_le_right hr_pos.le hT_ge1
      have hT_le := le_mul_of_one_le_left hT_pos.le hr1
      have hsum_pl : 1 + posLog (ρ / (ρ - m)) ≤ (5 + 2 * log 2) * (r * T) := by
        nlinarith [hlog_mρ, log_le_sub_one_of_pos hr_pos, log_le_sub_one_of_pos hT_pos,
          hr_le, hT_le, log_nonneg one_le_two]
      have hB_mul := mul_le_mul_of_nonneg_left hsum_pl hB0
      have hA_mul : A * characteristic f ⊤ ρ ≤ 2 * A * (r * T) := by nlinarith [hA1, hTρ, hT_le]
      dsimp [D]; linarith
    have hpl_Tm : posLog (characteristic (iteratedDeriv k f) ⊤ m) ≤ posLog D + log r + log T := by
      have hnn : 0 ≤ characteristic (iteratedDeriv k f) ⊤ m := characteristic_nonneg hm1
      have h1 := (posLog_le_posLog (by linarith) hTm_le).trans posLog_mul
      have h2 : posLog (r * T) = log r + log T := by
        rw [posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; nlinarith),
          log_mul hr_pos.ne' hT_pos.ne']
      linarith
    have hprox_le : proximity (fun z ↦ deriv (iteratedDeriv k f) z / iteratedDeriv k f z) ⊤ r ≤
        K + 4 * log r + 4 * log T := by
      have h1 := hgg hr1 hrm; dsimp [K]; linarith [log_nonneg one_le_two]
    have hposLog_T : posLog T = log T :=
      posLog_eq_log (by rw [abs_of_nonneg hT_pos.le]; exact hT_ge1)
    have hlog_r_ge1 : 1 ≤ Real.log r := by
      simpa using Real.log_le_log (Real.exp_pos 1) hr_exp
    have hlog_T_nn : 0 ≤ log T := log_nonneg hT_ge1
    have hK_nn : 0 ≤ K := by
      have hlog2 : 0 ≤ log 2 := log_nonneg one_le_two
      have hplD : 0 ≤ posLog D := posLog_nonneg
      dsimp [K]; linarith
    have hsum_ge1 : 1 ≤ posLog T + Real.log r := by linarith
    have hK_le : K ≤ K * (posLog T + Real.log r) := le_mul_of_one_le_right hK_nn hsum_ge1
    rw [hposLog_T] at hsum_ge1 hK_le ⊢
    linarith

private lemma proximity_deriv_iteratedDeriv_div_isSmallError {f : ℂ → ℂ} (hf : IsTranscendental f)
    (k : ℕ) :
    IsSmallError f (fun r ↦
      proximity (fun z ↦ deriv (iteratedDeriv k f) z / iteratedDeriv k f z) ⊤ r) := by
  obtain ⟨E, _, _, hE_dens, C, _, hbd⟩ :=
    exists_volume_le_two_proximity_deriv_iteratedDeriv_div_le hf k
  have hposLog_eq : ∀ᶠ r : ℝ in atTop,
      posLog (characteristic f ⊤ r) = Real.log (characteristic f ⊤ r) :=
    (hf.tendsto_characteristic_top_atTop.eventually_ge_atTop 1).mono fun r hr ↦
      posLog_eq_log (by rw [abs_of_nonneg (zero_le_one.trans hr)]; exact hr)
  have hlim : Tendsto (fun r : ℝ ↦
      C * (posLog (characteristic f ⊤ r) + Real.log r) / characteristic f ⊤ r) atTop (𝓝 0) := by
    have hlogT : Tendsto (fun r : ℝ ↦ Real.log (characteristic f ⊤ r) / characteristic f ⊤ r)
        atTop (𝓝 0) :=
      ((by simpa [rpow_one] using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero :
        Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0))).comp
          hf.tendsto_characteristic_top_atTop
    have hposLogT : Tendsto (fun r : ℝ ↦ posLog (characteristic f ⊤ r) / characteristic f ⊤ r)
        atTop (𝓝 0) :=
      hlogT.congr' (hposLog_eq.mono fun _ hr ↦ by dsimp only; rw [hr])
    have hsum : Tendsto (fun r : ℝ ↦ C * (posLog (characteristic f ⊤ r) / characteristic f ⊤ r +
        Real.log r / characteristic f ⊤ r)) atTop (𝓝 (C * (0 + 0))) :=
      (hposLogT.add hf.2.2).const_mul C
    simpa [mul_zero, add_zero] using hsum.congr fun r ↦ by ring
  refine ⟨E, hE_dens, fun ε hε ↦ ?_⟩
  obtain ⟨R₂, hR₂⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
  filter_upwards [hbd, eventually_ge_atTop R₂, hf.2.1] with r hbd_r hrR₂ hTpos hrE
  have hprox_nn : 0 ≤ proximity (fun z ↦ deriv (iteratedDeriv k f) z / iteratedDeriv k f z) ⊤ r :=
    proximity_nonneg r
  have hdist := hR₂ r hrR₂
  rw [Real.dist_eq, sub_zero] at hdist
  rw [abs_of_nonneg hprox_nn]
  exact (hbd_r hrE).trans ((div_lt_iff₀ hTpos).mp ((le_abs_self _).trans_lt hdist)).le

private lemma proximity_mul_ratio_isSmallError {f g h k : ℂ → ℂ}
    (hh : Meromorphic h) (hk : Meromorphic k) (hgh_eq : g = deriv h)
    (hS1 : IsSmallError f (fun r ↦ proximity (fun z ↦ deriv h z / h z) ⊤ r))
    (hS2 : IsSmallError f (fun r ↦ proximity (fun z ↦ h z / k z) ⊤ r)) :
    IsSmallError f (fun r ↦ proximity (fun z ↦ g z / k z) ⊤ r) := by
  by_cases hntop : ∀ z, meromorphicOrderAt h z ≠ ⊤
  · have hfac : (fun z ↦ g z / k z) =ᶠ[codiscrete ℂ]
        (fun z ↦ deriv h z / h z) * (fun z ↦ h z / k z) :=
      (hh.meromorphicOn.codiscreteWithin_setOfPred_ne_zero fun u _ ↦ hntop u).mono fun z hz ↦ by
        simp only [hgh_eq, Pi.mul_apply]; field_simp [hz]
    refine IsSmallError.of_abs_le ?_ (hS1.add hS2)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hnn : 0 ≤ proximity (fun z ↦ g z / k z) ⊤ r := proximity_nonneg r
    have hle : proximity (fun z ↦ g z / k z) ⊤ r ≤
        proximity (fun z ↦ deriv h z / h z) ⊤ r + proximity (fun z ↦ h z / k z) ⊤ r := by
      rw [proximity_congr_codiscrete hfac (by linarith)]
      exact proximity_mul_top_le (hh.deriv.div hh) (hh.div hk) r
    rw [abs_of_nonneg hnn]
    exact hle.trans (le_abs_self _)
  · push Not at hntop
    have hzero := (Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero hh).mp hntop
    have hdzero : g =ᶠ[codiscrete ℂ] 0 := by
      rw [hgh_eq]; exact deriv_eventuallyEq_zero_codiscrete hh hzero
    have hdiv0 : (fun z ↦ g z / k z) =ᶠ[codiscrete ℂ] fun _ ↦ (0 : ℂ) :=
      hdzero.mono fun _ hz ↦ by simp [hz]
    refine IsSmallError.congr_eventually ?_ (IsSmallError.zero f)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    rw [proximity_congr_codiscrete hdiv0 (by linarith), proximity_const]; simp

/-- **Finite-measure logarithmic derivative estimate**: for any transcendental meromorphic
function `f : ℂ → ℂ`, there exist a set `E ⊆ ℝ` of Lebesgue measure at most `2` (hence finite
measure and zero upper density) and a constant `C > 0` such that
`m(r, f' / f) ≤ C * (posLog (T(r, f)) + log r)` for all sufficiently large `r ∉ E`. -/
theorem exists_volume_lt_top_proximity_deriv_div_le {f : ℂ → ℂ} (hf : IsTranscendental f) :
    ∃ E : Set ℝ, volume E ≤ ENNReal.ofReal 2 ∧ volume E < ⊤ ∧ HasZeroUpperDensity E ∧
      ∃ C > 0, ∀ᶠ r in atTop, r ∉ E →
        proximity (fun z ↦ deriv f z / f z) ⊤ r ≤
          C * (posLog (characteristic f ⊤ r) + Real.log r) := by
  simpa [iteratedDeriv_zero] using exists_volume_le_two_proximity_deriv_iteratedDeriv_div_le hf 0

/-- **Classical Nevanlinna lemma on the logarithmic derivative**: for any transcendental
meromorphic function `f : ℂ → ℂ`, `m(r, f' / f) = S(r, f)`. -/
theorem proximity_deriv_div_isSmallError {f : ℂ → ℂ} (hf : IsTranscendental f) :
    IsSmallError f (fun r ↦ proximity (fun z ↦ deriv f z / f z) ⊤ r) := by
  simpa [iteratedDeriv_zero] using proximity_deriv_iteratedDeriv_div_isSmallError hf 0

/-- **Characteristic bound for the derivative**: for any transcendental meromorphic `f : ℂ → ℂ`,
`characteristic (deriv f) ⊤ r ≤ 2 * characteristic f ⊤ r + S(r, f)`. -/
theorem characteristic_deriv_le_two_mul_add {f : ℂ → ℂ} (hf : IsTranscendental f) :
    ∃ S : ℝ → ℝ, IsSmallError f S ∧
      ∀ᶠ r in atTop, characteristic (deriv f) ⊤ r ≤ 2 * characteristic f ⊤ r + S r :=
  ⟨fun r ↦ proximity (fun z ↦ deriv f z / f z) ⊤ r,
    proximity_deriv_div_isSmallError hf,
    (eventually_ge_atTop (1 : ℝ)).mono fun _ hr ↦
      characteristic_deriv_le_two_mul_add_proximity hf.meromorphic hr⟩

/-- **Higher-order logarithmic derivative lemma**: for any transcendental meromorphic `f : ℂ → ℂ`
and every `k : ℕ`, `m(r, f⁽ᵏ⁾ / f) = S(r, f)`. -/
theorem proximity_iteratedDeriv_div_isSmallError {f : ℂ → ℂ} (hf : IsTranscendental f) (k : ℕ) :
    IsSmallError f (fun r ↦ proximity (fun z ↦ iteratedDeriv k f z / f z) ⊤ r) := by
  induction k with
  | zero =>
    have hntop : ∀ z, meromorphicOrderAt f z ≠ ⊤ := fun z htop ↦
      hf.not_eventuallyEq_codiscrete_const
        ⟨0, (Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero
          hf.meromorphic).mp ⟨z, htop⟩⟩
    have h1 : (fun z ↦ iteratedDeriv 0 f z / f z) =ᶠ[codiscrete ℂ] fun _ ↦ (1 : ℂ) :=
      (hf.meromorphic.meromorphicOn.codiscreteWithin_setOfPred_ne_zero fun u _ ↦ hntop u).mono
        fun _ hz ↦ by simp [iteratedDeriv_zero, div_self hz]
    refine IsSmallError.congr_eventually ?_ (IsSmallError.zero f)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    rw [proximity_congr_codiscrete h1 (by linarith), proximity_const]; simp
  | succ k ih =>
    exact proximity_mul_ratio_isSmallError
      (meromorphic_iteratedDeriv hf.meromorphic k) hf.meromorphic
      (iteratedDeriv_succ (n := k))
      (proximity_deriv_iteratedDeriv_div_isSmallError hf k) ih

/-- **Characteristic bound for higher derivatives**: for any transcendental meromorphic `f : ℂ → ℂ`
and every `k : ℕ`,
`characteristic (iteratedDeriv k f) ⊤ r ≤ (k + 1) * characteristic f ⊤ r + S(r, f)`. -/
theorem characteristic_iteratedDeriv_le_add_one_mul {f : ℂ → ℂ} (hf : IsTranscendental f) (k : ℕ) :
    ∃ S : ℝ → ℝ, IsSmallError f S ∧
      ∀ᶠ r in atTop,
        characteristic (iteratedDeriv k f) ⊤ r ≤ (k + 1 : ℝ) * characteristic f ⊤ r + S r :=
  ⟨fun r ↦ proximity (fun z ↦ iteratedDeriv k f z / f z) ⊤ r,
    proximity_iteratedDeriv_div_isSmallError hf k,
    (eventually_ge_atTop (1 : ℝ)).mono fun _ hr ↦
      characteristic_iteratedDeriv_le_add_proximity hf.meromorphic k hr⟩

end LogDerivLemma

/-! ### Section 4: Schwarzian Nevanlinna Bounds -/

section SchwarzianNevanlinna

private lemma schwarzian_eq_tauCeti (f : ℂ → ℂ) :
    PaperLib.Complex.schwarzian f = TauCeti.schwarzian f :=
  funext fun z ↦ by rw [PaperLib.Complex.schwarzian_apply, TauCeti.schwarzian_def]

/-- **Proximity bound for the Schwarzian derivative**: for any transcendental meromorphic
`f : ℂ → ℂ`, `m(r, S(f)) = S(r, f)`. -/
theorem proximity_schwarzian_isSmallError {f : ℂ → ℂ} (hf : IsTranscendental f) :
    IsSmallError f (fun r ↦ proximity (PaperLib.Complex.schwarzian f) ⊤ r) := by
  have hm := hf.meromorphic
  have h2 := meromorphic_iteratedDeriv hm 2
  have h3 := meromorphic_iteratedDeriv hm 3
  have hS1 : IsSmallError f (fun r ↦ proximity (fun z ↦ iteratedDeriv 2 f z / deriv f z) ⊤ r) := by
    rw [show (fun z ↦ iteratedDeriv 2 f z / deriv f z) =
        fun z ↦ deriv (iteratedDeriv 1 f) z / iteratedDeriv 1 f z by
      ext z; rw [iteratedDeriv_succ, iteratedDeriv_one]]
    exact proximity_deriv_iteratedDeriv_div_isSmallError hf 1
  have hS2 : IsSmallError f (fun r ↦ proximity (fun z ↦ iteratedDeriv 3 f z / deriv f z) ⊤ r) :=
    proximity_mul_ratio_isSmallError h2 hm.deriv (iteratedDeriv_succ (n := 2))
      (proximity_deriv_iteratedDeriv_div_isSmallError hf 2) hS1
  let q : ℂ → ℂ := fun z ↦ iteratedDeriv 2 f z / deriv f z
  have hq_sq : Meromorphic (q ^ 2) := fun z ↦ ((h2.div hm.deriv) z).pow 2
  let g₁ : ℂ → ℂ := fun z ↦ iteratedDeriv 3 f z / deriv f z
  let g₂ : ℂ → ℂ := (fun _ ↦ -(3 / 2 : ℂ)) * (q ^ 2)
  have hS_eq : PaperLib.Complex.schwarzian f = g₁ + g₂ := by
    ext z; rw [PaperLib.Complex.schwarzian_eq_div_sub_sq]
    simp only [g₁, g₂, q, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]; ring
  refine IsSmallError.of_abs_le ?_
    ((hS2.add ((IsSmallError.of_const hf (posLog ‖-(3 / 2 : ℂ)‖)).add (hS1.const_mul 2))).add
      (IsSmallError.of_const hf (log 2)))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r _
  have hnn : 0 ≤ proximity (PaperLib.Complex.schwarzian f) ⊤ r := proximity_nonneg r
  have hadd : proximity (PaperLib.Complex.schwarzian f) ⊤ r ≤
      proximity g₁ ⊤ r + proximity g₂ ⊤ r + log 2 := by
    rw [hS_eq]; exact proximity_add_top_le (h3.div hm.deriv) ((Meromorphic.const _).mul hq_sq) r
  have hmul : proximity g₂ ⊤ r ≤ posLog ‖-(3 / 2 : ℂ)‖ + 2 * proximity q ⊤ r := by
    have h1 := proximity_mul_top_le (Meromorphic.const (-(3 / 2 : ℂ))) hq_sq r
    have hpow : proximity (q ^ 2) ⊤ r = 2 * proximity q ⊤ r := by
      rw [proximity_pow_top]; simp [nsmul_eq_mul]
    simpa [g₂, proximity_const, hpow] using h1
  rw [abs_of_nonneg hnn]
  exact (by linarith : proximity (PaperLib.Complex.schwarzian f) ⊤ r ≤
    proximity g₁ ⊤ r + (posLog ‖-(3 / 2 : ℂ)‖ + 2 * proximity q ⊤ r) + log 2).trans (le_abs_self _)

/-- **Characteristic bound for the Schwarzian derivative**: for any transcendental meromorphic
`f : ℂ → ℂ`, `T(r, S(f)) ≤ 5 * T(r, f) + S(r, f)`. -/
theorem characteristic_schwarzian_le_five_mul {f : ℂ → ℂ} (hf : IsTranscendental f) :
    ∃ S : ℝ → ℝ, IsSmallError f S ∧
      ∀ᶠ r in atTop,
        characteristic (PaperLib.Complex.schwarzian f) ⊤ r ≤ 5 * characteristic f ⊤ r + S r := by
  set C₁ := max |log ‖deriv f 0‖| |log ‖meromorphicTrailingCoeffAt (deriv f) 0‖|
  let S (r : ℝ) : ℝ :=
    proximity (PaperLib.Complex.schwarzian f) ⊤ r +
      2 * proximity (fun z ↦ deriv f z / f z) ⊤ r + 2 * C₁
  refine ⟨S, ((proximity_schwarzian_isSmallError hf).add
      ((proximity_deriv_div_isSmallError hf).const_mul 2)).add
      (IsSmallError.of_const hf (2 * C₁)), (eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ ?_⟩
  have hN_S : logCounting (PaperLib.Complex.schwarzian f) ⊤ r ≤
      2 * logCounting (deriv f) 0 r + logCounting f ⊤ r := by
    rw [schwarzian_eq_tauCeti f]
    exact logCounting_schwarzian_top_le hf.meromorphic hr
  have hN_df0 : logCounting (deriv f) 0 r ≤ characteristic (deriv f) ⊤ r + C₁ := by
    have hinv : characteristic (deriv f)⁻¹ ⊤ r ≤ characteristic (deriv f) ⊤ r + C₁ := by
      linarith [(abs_le.mp (characteristic_sub_characteristic_inv_le hf.meromorphic.deriv
        (R := r))).1]
    rw [← logCounting_inv]
    change proximity (deriv f)⁻¹ ⊤ r + logCounting (deriv f)⁻¹ ⊤ r ≤ _ at hinv
    linarith [show 0 ≤ proximity (deriv f)⁻¹ ⊤ r from proximity_nonneg r]
  have hT_df := characteristic_deriv_le_two_mul_add_proximity hf.meromorphic hr
  have hN_f : logCounting f ⊤ r ≤ characteristic f ⊤ r :=
    le_add_of_nonneg_left (proximity_nonneg r)
  change proximity (PaperLib.Complex.schwarzian f) ⊤ r +
      logCounting (PaperLib.Complex.schwarzian f) ⊤ r ≤
    5 * characteristic f ⊤ r + S r
  dsimp only [S]; linarith

end SchwarzianNevanlinna

/-! ### Joint-Hypothesis Non-Vacuity Checks -/

example :
    volume {r : ℝ | (1 : ℝ) ≤ r ∧ 2 * max 1 r < max 1 (r + 1 / max 1 r)} ≤ ENNReal.ofReal 2 :=
  volume_borel_growth_le
    (fun _ _ _ _ h ↦ max_le_max le_rfl h) (fun _ _ ↦ le_max_left _ _)

example :
    ∃ C ≥ 0, ∀ ⦃r ρ : ℝ⦄, 1 ≤ r → r < ρ →
      proximity (fun z ↦ deriv Complex.exp z / Complex.exp z) ⊤ r ≤
        C + 2 * posLog (ρ / (ρ - r)) + 2 * posLog (characteristic Complex.exp ⊤ ρ) :=
  proximity_deriv_div_le isTranscendental_exp.meromorphic

example :
    ∃ E : Set ℝ, volume E ≤ ENNReal.ofReal 2 ∧ volume E < ⊤ ∧ HasZeroUpperDensity E ∧
      ∃ C > 0, ∀ᶠ r in atTop, r ∉ E →
        proximity (fun z ↦ deriv Complex.exp z / Complex.exp z) ⊤ r ≤
          C * (posLog (characteristic Complex.exp ⊤ r) + Real.log r) :=
  exists_volume_lt_top_proximity_deriv_div_le isTranscendental_exp

example :
    IsSmallError Complex.exp
      (fun r ↦ proximity (PaperLib.Complex.schwarzian Complex.exp) ⊤ r) :=
  proximity_schwarzian_isSmallError isTranscendental_exp

example :
    ∃ S : ℝ → ℝ, IsSmallError Complex.exp S ∧
      ∀ᶠ r in atTop,
        characteristic (PaperLib.Complex.schwarzian Complex.exp) ⊤ r ≤
          5 * characteristic Complex.exp ⊤ r + S r :=
  characteristic_schwarzian_le_five_mul isTranscendental_exp

end PaperLib.ValueDistribution

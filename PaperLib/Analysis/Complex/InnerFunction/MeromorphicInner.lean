/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.InnerFunction.Conservativity
public import PaperLib.Analysis.Complex.WolffDenjoy

import PaperLib.Analysis.Complex.Fuchsian.FunnelAnnulus
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Meromorphic Herglotz Inner Function with Non-Conservative Doubly Parabolic Dynamics

Constructs an explicit discrete meromorphic Herglotz inner function on `Metric.ball (0 : ℂ) 1`
realizing non-conservative doubly parabolic boundary dynamics (sharpness of the analytic extension
and slow hyperbolic-step criteria in `PaperLib.Analysis.Complex.InnerFunction.Conservativity`):

1. **Symmetric Herglotz series on `ℍ`**:
   `bfjkUhpMap w = w + ∑' k : ℕ, 2 * 8^(k+1) * w / (16^(k+1) - w^2)` is holomorphic on
   `ℂ \ {± 4^(k+1)}`, satisfies `w.im < (bfjkUhpMap w).im` on `{0 < w.im}`, and maps
   `ℝ \ {± 4^(k+1)}` into `ℝ`.
2. **Disk conjugate `Complex.bfjkDiskInner`**:
   Conjugation via the Cayley map produces a holomorphic self-map of `Metric.ball (0 : ℂ) 1`
   extending continuously to `unitCircleSet` away from a countable pole preimage set, hence an
   inner function (`Complex.isInnerFunction_bfjkDiskInner`).
3. **Imaginary-axis orbit asymptotics**:
   Along `I * y_n`, `y_{n+1} - y_n` is comparable to `√(y_n)`, yielding both
   `TauCeti.hyperbolicDist (bfjkDiskInner^[n + 1] 0) (bfjkDiskInner^[n] 0) → 0` (which rules out
   elliptic, hyperbolic, and simply parabolic Cowen types) and `y_n ≥ c * n^2`, making
   `∑ (1 - ‖bfjkDiskInner^[n] 0‖)` converge and hence `¬ Conservative`.

## Main declarations

* `Complex.bfjkDiskInner`, `Complex.bfjkDiskInner_def`
* `Complex.isInnerFunction_bfjkDiskInner`
* `Complex.not_conservative_innerRadialMap_bfjkDiskInner`
* `Complex.not_hasCowenType_nonDoublyParabolic_bfjkDiskInner`
* `Complex.hasCowenType_doublyParabolic_bfjkDiskInner_of_exists`
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real UpperHalfPlane

namespace Complex

private noncomputable def bfjkSeriesTerm (k : ℕ) (w : ℂ) : ℂ :=
  2 * (8 : ℂ) ^ (k + 1) * w / ((16 : ℂ) ^ (k + 1) - w ^ 2)

private noncomputable def bfjkUhpMap (w : ℂ) : ℂ :=
  w + ∑' k : ℕ, bfjkSeriesTerm k w

private def bfjkPole (k : ℕ) : Set ℂ :=
  {(4 : ℂ) ^ (k + 1), -((4 : ℂ) ^ (k + 1))}

private def bfjkPoleSet : Set ℂ :=
  ⋃ k : ℕ, bfjkPole k

private lemma mem_bfjkPole_iff {k : ℕ} {w : ℂ} :
    w ∈ bfjkPole k ↔ w = (4 : ℂ) ^ (k + 1) ∨ w = -((4 : ℂ) ^ (k + 1)) := by
  simp [bfjkPole]

private lemma four_pow_im_zero (k : ℕ) : ((4 : ℂ) ^ (k + 1)).im = 0 := by
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_pow, Complex.ofReal_im]

private lemma four_pow_re_eq (k : ℕ) : ((4 : ℂ) ^ (k + 1)).re = (4 : ℝ) ^ (k + 1) := by
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma sixteen_sub_sq_ne_zero {k : ℕ} {w : ℂ} (hw : w ∉ bfjkPole k) :
    (16 : ℂ) ^ (k + 1) - w ^ 2 ≠ 0 := by
  intro h0
  have hsq : w ^ 2 = ((4 : ℂ) ^ (k + 1)) ^ 2 := by
    have h16 : (16 : ℂ) ^ (k + 1) = ((4 : ℂ) ^ (k + 1)) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [← h16]
    exact (sub_eq_zero.mp h0).symm
  exact hw (mem_bfjkPole_iff.mpr (sq_eq_sq_iff_eq_or_eq_neg.mp hsq))

private lemma notMem_bfjkPoleSet_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    w ∉ bfjkPoleSet := by
  simp only [bfjkPoleSet, mem_iUnion, mem_bfjkPole_iff]
  rintro ⟨k, rfl | rfl⟩
  · linarith [four_pow_im_zero k]
  · have h0 : (-((4 : ℂ) ^ (k + 1))).im = 0 := by
      rw [Complex.neg_im, four_pow_im_zero, neg_zero]
    linarith

private lemma differentiableAt_bfjkSeriesTerm {k : ℕ} {w : ℂ} (hw : w ∉ bfjkPole k) :
    DifferentiableAt ℂ (bfjkSeriesTerm k) w := by
  change DifferentiableAt ℂ (fun u ↦ 2 * (8 : ℂ) ^ (k + 1) * u / ((16 : ℂ) ^ (k + 1) - u ^ 2)) w
  exact ((differentiableAt_const _).mul differentiableAt_id).div
    ((differentiableAt_const _).sub (differentiableAt_id.pow 2)) (sixteen_sub_sq_ne_zero hw)

private lemma summable_half_pow_shift (c : ℝ) (K : ℕ) :
    Summable (fun j : ℕ ↦ c * (1 / 2 : ℝ) ^ (K + j + 1)) := by
  have heq : (fun j : ℕ ↦ c * (1 / 2 : ℝ) ^ (K + j + 1)) =
      fun j : ℕ ↦ (c * (1 / 2 : ℝ) ^ (K + 1)) * (1 / 2 : ℝ) ^ j := by
    funext j
    rw [show K + j + 1 = (K + 1) + j by omega, pow_add]
    ring
  rw [heq]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

private lemma norm_bfjkSeriesTerm_tail_le {R : ℝ} (hR : 0 < R) {K : ℕ}
    (hK : 2 * R ≤ (4 : ℝ) ^ (K + 1)) {j : ℕ} {w : ℂ} (hw : ‖w‖ < R) :
    ‖bfjkSeriesTerm (K + j) w‖ ≤ (8 * R / 3) * (1 / 2 : ℝ) ^ (K + j + 1) := by
  set m : ℕ := K + j + 1
  have hm_ge : (4 : ℝ) ^ (K + 1) ≤ (4 : ℝ) ^ m := by
    refine pow_le_pow_right₀ (by norm_num) ?_
    omega
  have h2R_le : 2 * R ≤ (4 : ℝ) ^ m := hK.trans hm_ge
  have hR_le : R ≤ (4 : ℝ) ^ m / 2 := by linarith
  have h16_eq : ((16 : ℂ) ^ m) = (((4 : ℝ) ^ m : ℝ) : ℂ) ^ 2 := by
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hw2_le : ‖w ^ 2‖ ≤ (4 : ℝ) ^ (2 * m) / 4 := by
    rw [norm_pow]
    have h1 : ‖w‖ ^ 2 ≤ ((4 : ℝ) ^ m / 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg w) (hw.le.trans hR_le) 2
    have h2 : ((4 : ℝ) ^ m / 2) ^ 2 = (4 : ℝ) ^ (2 * m) / 4 := by
      rw [div_pow, ← pow_mul, mul_comm m 2]; norm_num
    exact h1.trans_eq h2
  have h16_norm : ‖(16 : ℂ) ^ m‖ = (4 : ℝ) ^ (2 * m) := by
    rw [h16_eq, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← pow_mul,
      mul_comm m 2]
  have hden_ge : (3 / 4 : ℝ) * (4 : ℝ) ^ (2 * m) ≤ ‖(16 : ℂ) ^ m - w ^ 2‖ := by
    have htri := norm_sub_norm_le ((16 : ℂ) ^ m) (w ^ 2)
    rw [h16_norm] at htri
    linarith
  have hden_pos : 0 < (3 / 4 : ℝ) * (4 : ℝ) ^ (2 * m) := by positivity
  have hnum_le : ‖2 * (8 : ℂ) ^ m * w‖ ≤ 2 * (8 : ℝ) ^ m * R := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_pow,
      show ‖(8 : ℂ)‖ = (8 : ℝ) by norm_num]
    exact mul_le_mul_of_nonneg_left hw.le (by positivity)
  have hdiv : ‖2 * (8 : ℂ) ^ m * w‖ / ‖(16 : ℂ) ^ m - w ^ 2‖ ≤
      (2 * (8 : ℝ) ^ m * R) / ((3 / 4 : ℝ) * (4 : ℝ) ^ (2 * m)) :=
    div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
  have hsimp : (2 * (8 : ℝ) ^ m * R) / ((3 / 4 : ℝ) * (4 : ℝ) ^ (2 * m)) =
      (8 * R / 3) * (1 / 2 : ℝ) ^ m := by
    have h4 : (4 : ℝ) ^ (2 * m) = (16 : ℝ) ^ m := by
      rw [pow_mul]; norm_num
    rw [h4]
    have hne : (16 : ℝ) ^ m ≠ 0 := by positivity
    have h816 : (8 : ℝ) ^ m / (16 : ℝ) ^ m = (1 / 2 : ℝ) ^ m := by
      rw [← div_pow]; norm_num
    calc (2 * (8 : ℝ) ^ m * R) / ((3 / 4 : ℝ) * (16 : ℝ) ^ m)
        = (8 * R / 3) * ((8 : ℝ) ^ m / (16 : ℝ) ^ m) := by field_simp [hne]; ring
      _ = (8 * R / 3) * (1 / 2 : ℝ) ^ m := by rw [h816]
  rw [bfjkSeriesTerm]
  rw [show K + j + 1 = m from rfl, norm_div]
  exact hdiv.trans_eq hsimp

private lemma summable_bfjkSeriesTerm (w : ℂ) :
    Summable (fun k : ℕ ↦ bfjkSeriesTerm k w) := by
  set R : ℝ := ‖w‖ + 1
  have hR : 0 < R := by positivity
  have hpow : Tendsto (fun n : ℕ ↦ (4 : ℝ) ^ (n + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)).comp
      (tendsto_add_atTop_nat 1)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (tendsto_atTop.mp hpow (2 * R))
  rw [← summable_nat_add_iff K]
  have htail : Summable (fun j : ℕ ↦ bfjkSeriesTerm (K + j) w) :=
    Summable.of_norm_bounded (summable_half_pow_shift (8 * R / 3) K) fun j ↦
      norm_bfjkSeriesTerm_tail_le hR (hK K le_rfl) (by dsimp [R]; linarith)
  simpa only [add_comm K] using htail

private lemma differentiableAt_bfjkUhpMap {w : ℂ} (hw : w ∉ bfjkPoleSet) :
    DifferentiableAt ℂ bfjkUhpMap w := by
  set R : ℝ := ‖w‖ + 1
  have hR : 0 < R := by positivity
  have hpow : Tendsto (fun n : ℕ ↦ (4 : ℝ) ^ (n + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)).comp
      (tendsto_add_atTop_nat 1)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (tendsto_atTop.mp hpow (2 * R))
  have hsum_all : ∀ z ∈ ball (0 : ℂ) R,
      bfjkUhpMap z = z + (∑ k ∈ Finset.range K, bfjkSeriesTerm k z) +
        (∑' j : ℕ, bfjkSeriesTerm (K + j) z) := by
    intro z hz
    have htail_sum : Summable (fun j : ℕ ↦ bfjkSeriesTerm (K + j) z) :=
      Summable.of_norm_bounded (summable_half_pow_shift (8 * R / 3) K) fun j ↦
        norm_bfjkSeriesTerm_tail_le hR (hK K le_rfl) (mem_ball_zero_iff.mp hz)
    have htail_comm : Summable (fun n : ℕ ↦ bfjkSeriesTerm (n + K) z) := by
      simpa only [add_comm K] using htail_sum
    have hfull := (summable_nat_add_iff (f := fun n : ℕ ↦ bfjkSeriesTerm n z) K).mp htail_comm
    dsimp only [bfjkUhpMap]
    rw [← hfull.sum_add_tsum_nat_add K, add_assoc]
    congr 2
    exact tsum_congr fun j ↦ by rw [add_comm j K]
  have htail_diff : DifferentiableOn ℂ (fun z ↦ ∑' j : ℕ, bfjkSeriesTerm (K + j) z)
      (ball (0 : ℂ) R) := by
    refine Complex.differentiableOn_tsum_of_summable_norm (summable_half_pow_shift (8 * R / 3) K)
      (fun j z hz ↦ ?_) isOpen_ball
      (fun j z hz ↦ norm_bfjkSeriesTerm_tail_le hR (hK K le_rfl) (mem_ball_zero_iff.mp hz))
    have hnot : z ∉ bfjkPole (K + j) := fun hmem ↦ by
      have hzR : ‖z‖ < R := mem_ball_zero_iff.mp hz
      have hm : 2 * R ≤ (4 : ℝ) ^ (K + j + 1) :=
        (hK K le_rfl).trans (pow_le_pow_right₀ (by norm_num) (by omega))
      rcases mem_bfjkPole_iff.mp hmem with h1 | h1
      · have hn := congrArg norm h1; rw [norm_pow, Complex.norm_ofNat] at hn; linarith
      · have hn := congrArg norm h1; rw [norm_neg, norm_pow, Complex.norm_ofNat] at hn; linarith
    exact (differentiableAt_bfjkSeriesTerm hnot).differentiableWithinAt
  have hfin_diff : DifferentiableAt ℂ (fun z ↦ z + ∑ k ∈ Finset.range K, bfjkSeriesTerm k z) w :=
    differentiableAt_id.add (DifferentiableAt.fun_sum fun k _ ↦
      differentiableAt_bfjkSeriesTerm fun hmem ↦ hw (mem_iUnion.mpr ⟨k, hmem⟩))
  have hw_ball : w ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff]; dsimp [R]; linarith
  have hsum_at : DifferentiableAt ℂ
      (fun z ↦ z + (∑ k ∈ Finset.range K, bfjkSeriesTerm k z) +
        ∑' j : ℕ, bfjkSeriesTerm (K + j) z) w :=
    hfin_diff.add (htail_diff.differentiableAt (isOpen_ball.mem_nhds hw_ball))
  exact hsum_at.congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds hw_ball) hsum_all)

private lemma bfjkSeriesTerm_im_pos {k : ℕ} {w : ℂ} (hw : 0 < w.im) :
    0 < (bfjkSeriesTerm k w).im := by
  have hnot := notMem_bfjkPoleSet_of_im_pos hw
  have hnot_k : w ∉ bfjkPole k := fun hmem ↦ hnot (mem_iUnion.mpr ⟨k, hmem⟩)
  set a : ℂ := (4 : ℂ) ^ (k + 1)
  have hsub1 : a - w ≠ 0 := fun h0 ↦
    hnot_k (mem_bfjkPole_iff.mpr (Or.inl (sub_eq_zero.mp h0).symm))
  have hsub2 : -a - w ≠ 0 := fun h0 ↦
    hnot_k (mem_bfjkPole_iff.mpr (Or.inr (sub_eq_zero.mp h0).symm))
  have ha2 : a ^ 2 = (16 : ℂ) ^ (k + 1) := by
    dsimp only [a]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hden : a ^ 2 - w ^ 2 ≠ 0 := ha2 ▸ sixteen_sub_sq_ne_zero hnot_k
  have hsplit : bfjkSeriesTerm k w =
      (((8 : ℝ) ^ (k + 1) : ℝ) : ℂ) * (1 / (a - w) + 1 / (-a - w)) := by
    dsimp only [bfjkSeriesTerm]
    rw [← ha2, show (((8 : ℝ) ^ (k + 1) : ℝ) : ℂ) = (8 : ℂ) ^ (k + 1) by push_cast; rfl]
    field_simp [hsub1, hsub2, hden]
    ring
  have him_inv : ∀ b : ℝ, (b : ℂ) - w ≠ 0 → 0 < (1 / ((b : ℂ) - w)).im := fun b hb ↦ by
    rw [one_div, Complex.inv_im, Complex.sub_im, Complex.ofReal_im, zero_sub, neg_neg]
    exact div_pos hw (Complex.normSq_pos.mpr hb)
  have ha_real : a = (((4 : ℝ) ^ (k + 1) : ℝ) : ℂ) := by dsimp [a]; push_cast; rfl
  have hna_real : -a = ((-((4 : ℝ) ^ (k + 1)) : ℝ) : ℂ) := by dsimp [a]; push_cast; rfl
  have hsub1' : (((4 : ℝ) ^ (k + 1) : ℝ) : ℂ) - w ≠ 0 := by rwa [← ha_real]
  have hsub2' : ((-((4 : ℝ) ^ (k + 1)) : ℝ) : ℂ) - w ≠ 0 := by rwa [← hna_real]
  rw [hsplit, Complex.im_ofReal_mul, Complex.add_im, ha_real, ← Complex.ofReal_neg]
  exact mul_pos (by positivity) (add_pos (him_inv _ hsub1') (him_inv _ hsub2'))

private lemma im_lt_bfjkUhpMap_im {w : ℂ} (hw : 0 < w.im) : w.im < (bfjkUhpMap w).im := by
  have hs := summable_bfjkSeriesTerm w
  have him_sum := (Complex.imCLM.hasSum hs.hasSum).tsum_eq
  have him_summable : Summable (fun k : ℕ ↦ (bfjkSeriesTerm k w).im) :=
    (Complex.imCLM.hasSum hs.hasSum).summable
  have hpos : 0 < ∑' k : ℕ, (bfjkSeriesTerm k w).im :=
    him_summable.tsum_pos (fun k ↦ (bfjkSeriesTerm_im_pos hw).le) 0
      (bfjkSeriesTerm_im_pos hw)
  have hsum_im : (∑' k : ℕ, bfjkSeriesTerm k w).im = ∑' k : ℕ, (bfjkSeriesTerm k w).im := by
    change Complex.imCLM (∑' k : ℕ, bfjkSeriesTerm k w) = _
    rw [← him_sum]
    rfl
  rw [bfjkUhpMap, Complex.add_im, hsum_im]
  linarith

private lemma bfjkUhpMap_im_eq_zero_of_real (x : ℝ) :
    (bfjkUhpMap (x : ℂ)).im = 0 := by
  have hs := summable_bfjkSeriesTerm (x : ℂ)
  have him_sum := (Complex.imCLM.hasSum hs.hasSum).tsum_eq
  have hterm : ∀ k : ℕ, (bfjkSeriesTerm k (x : ℂ)).im = 0 := fun k ↦ by
    have heq : bfjkSeriesTerm k (x : ℂ) =
        ((2 * (8 : ℝ) ^ (k + 1) * x / ((16 : ℝ) ^ (k + 1) - x ^ 2) : ℝ) : ℂ) := by
      dsimp only [bfjkSeriesTerm]
      push_cast
      rfl
    rw [heq, Complex.ofReal_im]
  rw [bfjkUhpMap, Complex.add_im, Complex.ofReal_im, zero_add]
  change Complex.imCLM (∑' k : ℕ, bfjkSeriesTerm k (x : ℂ)) = 0
  rw [← him_sum]
  simp [hterm]

/-- Explicit BFJK-style non-conservative doubly parabolic inner function on `Metric.ball (0 : ℂ) 1`,
obtained by Cayley conjugation of the discrete symmetric Herglotz map
`w ↦ w + ∑' k, 2 * 8^(k+1) * w / (16^(k+1) - w^2)` on the upper half-plane. -/
noncomputable def bfjkDiskInner (z : ℂ) : ℂ :=
  (bfjkUhpMap (I * (1 + z) / (1 - z)) - I) / (bfjkUhpMap (I * (1 + z) / (1 - z)) + I)

/-- Definitional unfolding of `Complex.bfjkDiskInner`. -/
theorem bfjkDiskInner_def (z : ℂ) :
    bfjkDiskInner z =
      ((I * (1 + z) / (1 - z) +
          ∑' k : ℕ, 2 * (8 : ℂ) ^ (k + 1) * (I * (1 + z) / (1 - z)) /
            ((16 : ℂ) ^ (k + 1) - (I * (1 + z) / (1 - z)) ^ 2)) - I) /
        ((I * (1 + z) / (1 - z) +
          ∑' k : ℕ, 2 * (8 : ℂ) ^ (k + 1) * (I * (1 + z) / (1 - z)) /
            ((16 : ℂ) ^ (k + 1) - (I * (1 + z) / (1 - z)) ^ 2)) + I) := by
  simp only [bfjkDiskInner, bfjkUhpMap, bfjkSeriesTerm]

private lemma nullSingletonClass_unitCircleMeasure : NullSingletonClass unitCircleMeasure := by
  refine ⟨fun a ↦ ?_⟩
  rw [unitCircleMeasure_def, smul_apply, smul_eq_mul,
    Measure.map_apply measurable_unitCircleParam (measurableSet_singleton a),
    Measure.restrict_apply (measurable_unitCircleParam (measurableSet_singleton a))]
  refine mul_eq_zero_of_right _ (Set.Subsingleton.measure_zero (fun x hx y hy ↦ ?_) _)
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hx.1.trans hy.1.symm)
  have hre : x = y + 2 * (k : ℝ) * π := by
    have hmul : (x : ℂ) = (y : ℂ) + 2 * (k : ℂ) * π :=
      mul_left_cancel₀ Complex.I_ne_zero (by linear_combination hk)
    simpa using congrArg Complex.re hmul
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith [hx.2.1, hy.2.2, Real.pi_pos]
  have hk_lt : (k : ℝ) < 1 := by nlinarith [hx.2.2, hy.2.1, Real.pi_pos]
  have hk0 : k = 0 := by
    have h1 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
    have h2 : k < (1 : ℤ) := by exact_mod_cast hk_lt
    omega
  simp [hre, hk0]

private lemma countable_bfjkBadBoundary :
    ({1} ∪ ((fun w : ℂ ↦ (w - I) / (w + I)) '' bfjkPoleSet)).Countable := by
  refine (Set.countable_singleton 1).union (Set.Countable.image ?_ _)
  exact Set.countable_iUnion fun k ↦ (Set.countable_singleton _).insert _

private lemma cayley_unitCircle_real {ξ : ℂ} (hξ : ξ ∈ unitCircleSet) (hξ1 : ξ ≠ 1) :
    (I * (1 + ξ) / (1 - ξ)).im = 0 := by
  have hξ1_norm : ‖ξ‖ = 1 := mem_unitCircleSet_iff.mp hξ
  have hξ0 : ξ ≠ 0 := fun h0 ↦ by simp [h0] at hξ1_norm
  have hξc : starRingEnd ℂ ξ = ξ⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [Complex.mul_conj', hξ1_norm]; norm_num)
  have hden : (1 : ℂ) - ξ ≠ 0 := sub_ne_zero.mpr hξ1.symm
  have hconj : starRingEnd ℂ (I * (1 + ξ) / (1 - ξ)) = I * (1 + ξ) / (1 - ξ) := by
    simp only [map_div₀, map_mul, Complex.conj_I, map_add, map_sub, map_one, hξc]
    field_simp [hξ0, hden, sub_ne_zero.mpr hξ1]
    ring
  have him := congrArg Complex.im hconj
  simp only [Complex.conj_im] at him
  linarith

private lemma bfjkDiskInner_differentiableOn :
    DifferentiableOn ℂ bfjkDiskInner (ball (0 : ℂ) 1) := by
  intro z hz
  have h1z : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hz
  have hcay_im : 0 < (I * (1 + z) / (1 - z)).im :=
    TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hz
  have hcay_at : DifferentiableAt ℂ (fun u : ℂ ↦ I * (1 + u) / (1 - u)) z :=
    TauCeti.hasDerivAt_I_mul_one_add_div_one_sub (sub_ne_zero.mp h1z).symm |>.differentiableAt
  have hh_at : DifferentiableAt ℂ bfjkUhpMap (I * (1 + z) / (1 - z)) :=
    differentiableAt_bfjkUhpMap (notMem_bfjkPoleSet_of_im_pos hcay_im)
  have hcomp := hh_at.comp z hcay_at
  have hden : bfjkUhpMap (I * (1 + z) / (1 - z)) + I ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at him
    linarith [im_lt_bfjkUhpMap_im hcay_im]
  exact ((hcomp.sub_const I).div (hcomp.add_const I) hden).differentiableWithinAt

private lemma bfjkDiskInner_mapsTo :
    MapsTo bfjkDiskInner (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
  have hcay_im : 0 < (I * (1 + z) / (1 - z)).im :=
    TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hz
  have him : 0 < (bfjkUhpMap (I * (1 + z) / (1 - z))).im :=
    hcay_im.trans (im_lt_bfjkUhpMap_im hcay_im)
  exact TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo him

/-- `Complex.bfjkDiskInner` is an inner function on `Metric.ball (0 : ℂ) 1`. -/
theorem isInnerFunction_bfjkDiskInner : IsInnerFunction bfjkDiskInner := by
  refine ⟨bfjkDiskInner_differentiableOn, bfjkDiskInner_mapsTo, ?_⟩
  let Bad : Set ℂ := {1} ∪ ((fun w : ℂ ↦ (w - I) / (w + I)) '' bfjkPoleSet)
  have : NullSingletonClass unitCircleMeasure := nullSingletonClass_unitCircleMeasure
  have hBad0 : unitCircleMeasure Bad = 0 :=
    countable_bfjkBadBoundary.measure_zero unitCircleMeasure
  have hae_notBad : ∀ᵐ ξ ∂unitCircleMeasure, ξ ∉ Bad := by
    rw [ae_iff]
    simpa [not_not] using hBad0
  filter_upwards [ae_mem_unitCircleSet, hae_notBad] with ξ hξU hξBad
  have hξ1 : ξ ≠ 1 := fun h1 ↦ hξBad (Or.inl h1)
  have h1ξ : (1 : ℂ) - ξ ≠ 0 := sub_ne_zero.mpr hξ1.symm
  set x : ℂ := I * (1 + ξ) / (1 - ξ)
  have hx_im : x.im = 0 := cayley_unitCircle_real hξU hξ1
  have hx_notPole : x ∉ bfjkPoleSet := fun hmem ↦ by
    refine hξBad (Or.inr ⟨x, hmem, ?_⟩)
    have hxI : x + I ≠ 0 := fun h0 ↦ by
      have him := congrArg Complex.im h0
      simp only [Complex.add_im, hx_im, Complex.I_im, zero_add, Complex.zero_im] at him
      norm_num at him
    dsimp only [x]
    field_simp [h1ξ, hxI]
    ring
  have hx_real_im : (bfjkUhpMap x).im = 0 := by
    have hre : x = ((x.re : ℝ) : ℂ) := Complex.ext rfl (by simp [hx_im])
    rw [hre]
    exact bfjkUhpMap_im_eq_zero_of_real x.re
  have hden : bfjkUhpMap x + I ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0
    simp only [Complex.add_im, hx_real_im, Complex.I_im, zero_add, Complex.zero_im] at him
    norm_num at him
  have hnorm_b : ‖bfjkDiskInner ξ‖ = 1 := by
    dsimp only [bfjkDiskInner]
    change ‖(bfjkUhpMap x - I) / (bfjkUhpMap x + I)‖ = 1
    rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden),
      ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp [hx_real_im]
  have hcont : ContinuousAt bfjkDiskInner ξ := by
    have hcay_at : ContinuousAt (fun z : ℂ ↦ I * (1 + z) / (1 - z)) ξ :=
      ((continuousAt_const.mul (continuousAt_const.add continuousAt_id)).div
        (continuousAt_const.sub continuousAt_id) h1ξ)
    have hh_at : ContinuousAt bfjkUhpMap x :=
      (differentiableAt_bfjkUhpMap hx_notPole).continuousAt
    have hcomp : ContinuousAt (fun z : ℂ ↦ bfjkUhpMap (I * (1 + z) / (1 - z))) ξ :=
      hh_at.comp_of_eq hcay_at rfl
    exact (hcomp.sub continuousAt_const).div (hcomp.add continuousAt_const) hden
  refine ⟨bfjkDiskInner ξ, mem_unitCircleSet_iff.mpr hnorm_b, ?_⟩
  have hpath : Tendsto (fun r : ℝ ↦ (r : ℂ) * ξ) (𝓝[<] (1 : ℝ)) (𝓝 ξ) := by
    have hc : Continuous fun r : ℝ ↦ (r : ℂ) * ξ := by fun_prop
    exact (hc.tendsto' 1 ξ (by simp)).mono_left nhdsWithin_le_nhds
  exact hcont.tendsto.comp hpath

private lemma bfjkSeriesTerm_mul_I (k : ℕ) (y : ℝ) :
    bfjkSeriesTerm k ((y : ℂ) * I) =
      (((2 * (8 : ℝ) ^ (k + 1) * y / ((16 : ℝ) ^ (k + 1) + y ^ 2) : ℝ) : ℂ) * I) := by
  dsimp only [bfjkSeriesTerm]
  have hpow16 : (16 : ℂ) ^ (k + 1) - ((y : ℂ) * I) ^ 2 =
      (((16 : ℝ) ^ (k + 1) + y ^ 2 : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq, mul_neg_one, sub_neg_eq_add]
    push_cast
    rfl
  rw [hpow16]
  push_cast
  ring

private noncomputable def bfjkStep (y : ℝ) : ℝ :=
  ∑' k : ℕ, 2 * (8 : ℝ) ^ (k + 1) * y / ((16 : ℝ) ^ (k + 1) + y ^ 2)

private lemma summable_bfjkStep (y : ℝ) :
    Summable (fun k : ℕ ↦ 2 * (8 : ℝ) ^ (k + 1) * y / ((16 : ℝ) ^ (k + 1) + y ^ 2)) := by
  have hy_nn : ∀ k : ℕ, (16 : ℝ) ^ (k + 1) / 2 ≤ |(16 : ℝ) ^ (k + 1) + y ^ 2| := fun k ↦ by
    have hpos : 0 < (16 : ℝ) ^ (k + 1) + y ^ 2 := by positivity
    rw [abs_of_pos hpos]
    nlinarith [sq_nonneg y]
  have hmaj : Summable (fun k : ℕ ↦ (4 * |y|) * (1 / 2 : ℝ) ^ (k + 1)) := by
    have heq : (fun k : ℕ ↦ (4 * |y|) * (1 / 2 : ℝ) ^ (k + 1)) =
        fun k : ℕ ↦ (4 * |y| * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ k := by
      funext k; rw [pow_succ]; ring
    rw [heq]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_norm_bounded hmaj fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos two_pos,
    abs_of_pos (by positivity : 0 < (8 : ℝ) ^ (k + 1))]
  have hden_pos : 0 < (16 : ℝ) ^ (k + 1) := by positivity
  calc 2 * (8 : ℝ) ^ (k + 1) * |y| / |(16 : ℝ) ^ (k + 1) + y ^ 2|
      ≤ 2 * (8 : ℝ) ^ (k + 1) * |y| / ((16 : ℝ) ^ (k + 1) / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (hy_nn k)
    _ = 4 * |y| * ((8 : ℝ) / 16) ^ (k + 1) := by
        rw [div_pow]; field_simp [hden_pos.ne']; ring
    _ = 4 * |y| * (1 / 2 : ℝ) ^ (k + 1) := by norm_num

private lemma bfjkUhpMap_mul_I (y : ℝ) :
    bfjkUhpMap ((y : ℂ) * I) = (((y + bfjkStep y : ℝ) : ℂ) * I) := by
  have hnot : (y : ℂ) * I ∉ bfjkPoleSet := by
    simp only [bfjkPoleSet, mem_iUnion, mem_bfjkPole_iff]
    rintro ⟨k, h1 | h1⟩
    · have hre := congrArg Complex.re h1
      have hre_lhs : ((y : ℂ) * I).re = 0 := by simp
      rw [hre_lhs, four_pow_re_eq] at hre
      have hpow : (0 : ℝ) < 4 ^ (k + 1) := by positivity
      linarith
    · have hre := congrArg Complex.re h1
      have hre_lhs : ((y : ℂ) * I).re = 0 := by simp
      rw [hre_lhs, Complex.neg_re, four_pow_re_eq] at hre
      have hpow : (0 : ℝ) < 4 ^ (k + 1) := by positivity
      linarith
  have hsum_I : ∑' k : ℕ, bfjkSeriesTerm k ((y : ℂ) * I) = ((bfjkStep y : ℂ) * I) := by
    simp_rw [bfjkSeriesTerm_mul_I]
    have hreal : HasSum
        (fun k : ℕ ↦ ((2 * (8 : ℝ) ^ (k + 1) * y / ((16 : ℝ) ^ (k + 1) + y ^ 2) : ℝ) : ℂ))
        (bfjkStep y : ℂ) :=
      Complex.ofRealCLM.hasSum (summable_bfjkStep y).hasSum
    exact (hreal.mul_right I).tsum_eq
  rw [bfjkUhpMap, hsum_I]
  push_cast
  ring

private lemma one_eighth_sqrt_le_bfjkStep {y : ℝ} (hy : 1 ≤ y) :
    (1 / 8 : ℝ) * √y ≤ bfjkStep y := by
  have hy_pos : 0 < y := zero_lt_one.trans_le hy
  by_cases hy4 : y < 4
  · have hk0 : 2 * (8 : ℝ) ^ (0 + 1) * y / ((16 : ℝ) ^ (0 + 1) + y ^ 2) ≤ bfjkStep y :=
      (summable_bfjkStep y).le_tsum 0 fun _ _ ↦ by positivity
    have hsqrt : √y ≤ 2 := by
      have h4 : (2 : ℝ) = √4 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      rw [h4]
      exact Real.sqrt_le_sqrt hy4.le
    have hlow : (1 / 8 : ℝ) * √y ≤ 2 * (8 : ℝ) ^ (0 + 1) * y / ((16 : ℝ) ^ (0 + 1) + y ^ 2) := by
      have hden_le : (16 : ℝ) ^ (0 + 1) + y ^ 2 ≤ 32 := by norm_num; nlinarith
      have hden_pos : 0 < (16 : ℝ) ^ (0 + 1) + y ^ 2 := by positivity
      have hnum_ge : 16 ≤ 2 * (8 : ℝ) ^ (0 + 1) * y := by norm_num; linarith
      have hstep1 : (1 / 8 : ℝ) * √y ≤ 16 / 32 := by linarith
      have hstep2 : (16 : ℝ) / 32 ≤ 2 * (8 : ℝ) ^ (0 + 1) * y / ((16 : ℝ) ^ (0 + 1) + y ^ 2) :=
        div_le_div₀ (by positivity) hnum_ge hden_pos hden_le
      exact hstep1.trans hstep2
    exact hlow.trans hk0
  · push Not at hy4
    have hpow : Tendsto (fun k : ℕ ↦ (4 : ℝ) ^ (k + 1)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)).comp
        (tendsto_add_atTop_nat 1)
    obtain ⟨K, hK⟩ := (tendsto_atTop.mp hpow (y + 1)).exists
    have hex : ∃ m : ℕ, (4 : ℝ) ^ (m + 1) ≤ y ∧ y < (4 : ℝ) ^ (m + 2) := by
      have hex' : ∃ n : ℕ, y < (4 : ℝ) ^ (n + 1) := ⟨K, by linarith⟩
      classical
      let m₁ := Nat.find hex'
      have hm₁ : y < (4 : ℝ) ^ (m₁ + 1) := Nat.find_spec hex'
      have hm₁_pos : 0 < m₁ := Nat.pos_of_ne_zero fun h0 ↦ by
        simp only [h0, zero_add, pow_one] at hm₁; linarith
      refine ⟨m₁ - 1, ?_, by rwa [show m₁ - 1 + 2 = m₁ + 1 by omega]⟩
      have hnot : ¬ y < (4 : ℝ) ^ ((m₁ - 1) + 1) :=
        Nat.find_min hex' (Nat.sub_lt hm₁_pos one_pos)
      exact not_lt.mp hnot
    obtain ⟨m, hm_le, hm_lt⟩ := hex
    have hkm : 2 * (8 : ℝ) ^ (m + 1) * y / ((16 : ℝ) ^ (m + 1) + y ^ 2) ≤ bfjkStep y :=
      (summable_bfjkStep y).le_tsum m fun _ _ ↦ by positivity
    have hsq_le : (16 : ℝ) ^ (m + 1) ≤ y ^ 2 := by
      have h16 : (16 : ℝ) ^ (m + 1) = ((4 : ℝ) ^ (m + 1)) ^ 2 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
      rw [h16]
      exact pow_le_pow_left₀ (by positivity) hm_le 2
    have hden_le : (16 : ℝ) ^ (m + 1) + y ^ 2 ≤ 2 * y ^ 2 := by linarith
    have h48 : (8 : ℝ) ^ (m + 1) = (4 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1) := by
      rw [← mul_pow]; norm_num
    have h4_gt : y / 4 < (4 : ℝ) ^ (m + 1) := by
      have : (4 : ℝ) ^ (m + 2) = 4 * (4 : ℝ) ^ (m + 1) := by ring
      linarith
    have h2_gt : √y / 2 < (2 : ℝ) ^ (m + 1) := by
      have h4_sq : (2 * (2 : ℝ) ^ (m + 1)) ^ 2 = (4 : ℝ) ^ (m + 2) := by
        rw [mul_pow, ← pow_mul, mul_comm (m + 1) 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num,
          pow_succ]
        ring
      have hsq : y < (2 * (2 : ℝ) ^ (m + 1)) ^ 2 := h4_sq ▸ hm_lt
      have hrt : √y < 2 * (2 : ℝ) ^ (m + 1) :=
        Real.sqrt_lt' (by positivity) |>.mpr hsq
      linarith
    have hterm_ge : (1 / 8 : ℝ) * √y ≤
        2 * (8 : ℝ) ^ (m + 1) * y / ((16 : ℝ) ^ (m + 1) + y ^ 2) := by
      have hstep1 : (1 / 8 : ℝ) * √y ≤ (4 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1) / y := by
        have hmul : (y / 4) * (√y / 2) ≤ (4 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1) :=
          mul_le_mul h4_gt.le h2_gt.le (by positivity) (by positivity)
        rw [le_div_iff₀ hy_pos]
        linarith
      have hstep2 : (4 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1) / y =
          2 * (8 : ℝ) ^ (m + 1) * y / (2 * y ^ 2) := by
        rw [h48]; field_simp [hy_pos.ne']
      have hstep3 : 2 * (8 : ℝ) ^ (m + 1) * y / (2 * y ^ 2) ≤
          2 * (8 : ℝ) ^ (m + 1) * y / ((16 : ℝ) ^ (m + 1) + y ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
      exact hstep1.trans (hstep2.trans_le hstep3)
    exact hterm_ge.trans hkm

private lemma bfjkStep_le_seven_sqrt {y : ℝ} (hy : 1 ≤ y) :
    bfjkStep y ≤ 7 * √y := by
  have hy_pos : 0 < y := zero_lt_one.trans_le hy
  have hpow : Tendsto (fun k : ℕ ↦ (4 : ℝ) ^ (k + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)).comp
      (tendsto_add_atTop_nat 1)
  obtain ⟨K0, hK0⟩ := (tendsto_atTop.mp hpow (y + 1)).exists
  have hex : ∃ n : ℕ, y < (4 : ℝ) ^ (n + 1) := ⟨K0, by linarith⟩
  classical
  let K := Nat.find hex
  have hK_lt : y < (4 : ℝ) ^ (K + 1) := Nat.find_spec hex
  have hK_le : (4 : ℝ) ^ K ≤ y := by
    by_cases hK0' : K = 0
    · simpa [hK0'] using hy
    · have hk : ¬ y < (4 : ℝ) ^ ((K - 1) + 1) :=
        Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hK0') one_pos)
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hK0')] at hk
      exact not_lt.mp hk
  have hs := summable_bfjkStep y
  rw [bfjkStep, ← hs.sum_add_tsum_nat_add K]
  have hhead_le : ∑ k ∈ Finset.range K,
      2 * (8 : ℝ) ^ (k + 1) * y / ((16 : ℝ) ^ (k + 1) + y ^ 2) ≤ (16 / 7 : ℝ) * √y := by
    calc ∑ k ∈ Finset.range K, 2 * (8 : ℝ) ^ (k + 1) * y / ((16 : ℝ) ^ (k + 1) + y ^ 2)
        ≤ ∑ k ∈ Finset.range K, (2 / y) * (8 : ℝ) ^ (k + 1) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hden : y ^ 2 ≤ (16 : ℝ) ^ (k + 1) + y ^ 2 :=
            by linarith [show (0 : ℝ) ≤ (16 : ℝ) ^ (k + 1) by positivity]
          have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * (8 : ℝ) ^ (k + 1) * y)
            (sq_pos_of_pos hy_pos) hden
          refine h1.trans_eq ?_
          field_simp [hy_pos.ne']
      _ = (2 / y) * ∑ k ∈ Finset.range K, (8 : ℝ) ^ (k + 1) := by rw [← Finset.mul_sum]
      _ ≤ (2 / y) * ((8 / 7 : ℝ) * (8 : ℝ) ^ K) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hgeom : ∑ k ∈ Finset.range K, (8 : ℝ) ^ (k + 1) =
              8 * (((8 : ℝ) ^ K - 1) / (8 - 1)) := by
            simp_rw [pow_succ', ← Finset.mul_sum, geom_sum_eq (by norm_num : (8 : ℝ) ≠ 1) K]
          rw [hgeom]
          have h8pos : (0 : ℝ) ≤ (8 : ℝ) ^ K := by positivity
          linarith
      _ ≤ (16 / 7 : ℝ) * √y := by
          have h2_le : (2 : ℝ) ^ K ≤ √y := Real.le_sqrt_of_sq_le (by
            rwa [← pow_mul, mul_comm, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num])
          have h8_le : (8 : ℝ) ^ K ≤ y * √y := by
            calc (8 : ℝ) ^ K = (4 : ℝ) ^ K * (2 : ℝ) ^ K := by rw [← mul_pow]; norm_num
              _ ≤ y * √y := mul_le_mul hK_le h2_le (by positivity) hy_pos.le
          have h16 : (2 / y) * ((8 / 7 : ℝ) * (8 : ℝ) ^ K) ≤ (2 / y) * ((8 / 7 : ℝ) * (y * √y)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h8_le (by positivity))
              (by positivity)
          exact h16.trans_eq (by field_simp [hy_pos.ne']; ring)
  have htail_le : ∑' k : ℕ, 2 * (8 : ℝ) ^ (k + K + 1) * y /
      ((16 : ℝ) ^ (k + K + 1) + y ^ 2) ≤ 4 * √y := by
    have hmaj : Summable (fun k : ℕ ↦ (2 * y) * (1 / 2 : ℝ) ^ (K + k + 1)) :=
      summable_half_pow_shift (2 * y) K
    have hsum_tail : Summable (fun k : ℕ ↦
        2 * (8 : ℝ) ^ (k + K + 1) * y / ((16 : ℝ) ^ (k + K + 1) + y ^ 2)) :=
      (summable_nat_add_iff K).mpr hs
    calc ∑' k : ℕ, 2 * (8 : ℝ) ^ (k + K + 1) * y / ((16 : ℝ) ^ (k + K + 1) + y ^ 2)
        ≤ ∑' k : ℕ, (2 * y) * (1 / 2 : ℝ) ^ (K + k + 1) := by
          refine hsum_tail.tsum_le_tsum (fun k ↦ ?_) hmaj
          have hden : (16 : ℝ) ^ (k + K + 1) ≤ (16 : ℝ) ^ (k + K + 1) + y ^ 2 :=
            le_add_of_nonneg_right (sq_nonneg y)
          have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * (8 : ℝ) ^ (k + K + 1) * y)
            (by positivity : (0 : ℝ) < (16 : ℝ) ^ (k + K + 1)) hden
          refine h1.trans_eq ?_
          have h816 : (8 : ℝ) ^ (k + K + 1) / (16 : ℝ) ^ (k + K + 1) =
              (1 / 2 : ℝ) ^ (K + k + 1) := by
            rw [← div_pow, show k + K + 1 = K + k + 1 by omega]; norm_num
          rw [← h816]; ring
      _ = (2 * y * (1 / 2 : ℝ) ^ (K + 1)) * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := by
          rw [← tsum_mul_left]
          congr 1; funext k; rw [show K + k + 1 = K + 1 + k by omega, pow_add]; ring
      _ = 4 * y / (2 : ℝ) ^ (K + 1) := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          norm_num; rw [one_div, inv_pow]; ring
      _ ≤ 4 * √y := by
          have hsqrt_lt : √y < (2 : ℝ) ^ (K + 1) :=
            Real.sqrt_lt' (by positivity) |>.mpr (by
              rwa [← pow_mul, mul_comm, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num])
          rw [div_le_iff₀ (by positivity)]
          have hsq_eq : y = √y * √y := (Real.mul_self_sqrt hy_pos.le).symm
          calc 4 * y = (4 * √y) * √y := by
                rw [show 4 * y = 4 * (√y * √y) from congrArg (4 * ·) hsq_eq]; ring
            _ ≤ (4 * √y) * (2 : ℝ) ^ (K + 1) :=
                mul_le_mul_of_nonneg_left hsqrt_lt.le (by positivity)
  linarith [Real.sqrt_nonneg y]

private noncomputable def bfjkY : ℕ → ℝ
  | 0 => 1
  | n + 1 => bfjkY n + bfjkStep (bfjkY n)

private lemma bfjkY_ge_one (n : ℕ) : 1 ≤ bfjkY n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [bfjkY]
    have hnn : 0 ≤ bfjkStep (bfjkY n) :=
      tsum_nonneg fun k ↦ div_nonneg (by positivity) (by positivity)
    linarith

private lemma bfjkUhpMap_iterate_I (n : ℕ) :
    bfjkUhpMap^[n] I = ((bfjkY n : ℂ) * I) := by
  induction n with
  | zero => simp [bfjkY]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, bfjkUhpMap_mul_I, bfjkY]

private lemma bfjkDiskInner_iterate_zero (n : ℕ) :
    bfjkDiskInner^[n] 0 = (((bfjkY n : ℂ) * I - I) / ((bfjkY n : ℂ) * I + I)) := by
  have hconj : ∀ m : ℕ, bfjkDiskInner^[m] 0 =
      (bfjkUhpMap^[m] I - I) / (bfjkUhpMap^[m] I + I) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      dsimp only [bfjkDiskInner]
      have hden : bfjkUhpMap^[m] I + I ≠ 0 := by
        rw [bfjkUhpMap_iterate_I]
        exact TauCeti.add_I_ne_zero_of_im_nonneg
          (by simpa using (zero_lt_one.trans_le (bfjkY_ge_one m)).le)
      rw [TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub hden]
  rw [hconj n, bfjkUhpMap_iterate_I]

private lemma bfjkY_sqrt_growth (n : ℕ) :
    1 + (n : ℝ) / (8 * (√8 + 1)) ≤ √(bfjkY n) := by
  induction n with
  | zero => simp [bfjkY]
  | succ n ih =>
    have hy : 1 ≤ bfjkY n := bfjkY_ge_one n
    have hlo := one_eighth_sqrt_le_bfjkStep hy
    have hhi := bfjkStep_le_seven_sqrt hy
    have hy_next_le : bfjkY (n + 1) ≤ 8 * bfjkY n := by
      have hle_sqrt : √(bfjkY n) ≤ bfjkY n := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
      change bfjkY n + bfjkStep (bfjkY n) ≤ 8 * bfjkY n
      linarith
    have hsqrt_next : √(bfjkY (n + 1)) ≤ √8 * √(bfjkY n) := by
      calc √(bfjkY (n + 1)) ≤ √(8 * bfjkY n) := Real.sqrt_le_sqrt hy_next_le
        _ = √8 * √(bfjkY n) := Real.sqrt_mul (by norm_num) _
    have hdiff_sq : (√(bfjkY (n + 1)) - √(bfjkY n)) * (√(bfjkY (n + 1)) + √(bfjkY n)) =
        bfjkStep (bfjkY n) := by
      have hy1 : 1 ≤ bfjkY (n + 1) := bfjkY_ge_one (n + 1)
      have h1 : √(bfjkY (n + 1)) ^ 2 = bfjkY (n + 1) := Real.sq_sqrt (by linarith)
      have h2 : √(bfjkY n) ^ 2 = bfjkY n := Real.sq_sqrt (by linarith)
      calc (√(bfjkY (n + 1)) - √(bfjkY n)) * (√(bfjkY (n + 1)) + √(bfjkY n))
          = √(bfjkY (n + 1)) ^ 2 - √(bfjkY n) ^ 2 := by ring
        _ = bfjkY (n + 1) - bfjkY n := by rw [h1, h2]
        _ = bfjkStep (bfjkY n) := by rw [bfjkY]; ring
    have hsum_pos : 0 < √(bfjkY (n + 1)) + √(bfjkY n) := by positivity
    have hsum_le : √(bfjkY (n + 1)) + √(bfjkY n) ≤ (√8 + 1) * √(bfjkY n) := by linarith
    have hstep_sqrt : 1 / (8 * (√8 + 1)) ≤ √(bfjkY (n + 1)) - √(bfjkY n) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * (√8 + 1))]
      have h1 : √(bfjkY (n + 1)) + √(bfjkY n) ≤ (√8 + 1) * (8 * bfjkStep (bfjkY n)) := by
        calc √(bfjkY (n + 1)) + √(bfjkY n) ≤ (√8 + 1) * √(bfjkY n) := hsum_le
          _ ≤ (√8 + 1) * (8 * bfjkStep (bfjkY n)) := by gcongr; linarith
      have h2 : (√(bfjkY (n + 1)) - √(bfjkY n)) * (√(bfjkY (n + 1)) + √(bfjkY n)) *
          (8 * (√8 + 1)) = bfjkStep (bfjkY n) * (8 * (√8 + 1)) := by rw [hdiff_sq]
      nlinarith
    push_cast
    have hadd : (1 + ((n : ℝ) + 1) / (8 * (√8 + 1))) =
        (1 + (n : ℝ) / (8 * (√8 + 1))) + 1 / (8 * (√8 + 1)) := by ring
    linarith

/-- The radial boundary map of `Complex.bfjkDiskInner` is NOT conservative with respect to
`Complex.unitCircleMeasure`. -/
theorem not_conservative_innerRadialMap_bfjkDiskInner :
    ¬ Conservative (innerRadialMap bfjkDiskInner) unitCircleMeasure := by
  intro hC
  have hns := isInnerFunction_bfjkDiskInner.not_summable_one_sub_norm_iterate_of_conservative hC
    (mem_ball_self one_pos)
  apply hns
  set c : ℝ := 1 / (8 * (√8 + 1))
  have hc_pos : 0 < c := by positivity
  have hbound : ∀ n : ℕ, 1 - ‖bfjkDiskInner^[n] 0‖ ≤ 2 / ((1 + c * (n : ℝ)) ^ 2) := fun n ↦ by
    have hy : 1 ≤ bfjkY n := bfjkY_ge_one n
    have hy_pos : 0 < bfjkY n := zero_lt_one.trans_le hy
    have hnorm_eq : ‖bfjkDiskInner^[n] 0‖ = (bfjkY n - 1) / (bfjkY n + 1) := by
      rw [bfjkDiskInner_iterate_zero n,
        show ((bfjkY n : ℂ) * I - I) = (((bfjkY n - 1 : ℝ) : ℂ) * I) by push_cast; ring,
        show ((bfjkY n : ℂ) * I + I) = (((bfjkY n + 1 : ℝ) : ℂ) * I) by push_cast; ring,
        norm_div, norm_mul, norm_mul, Complex.norm_I, mul_one, mul_one, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
    have h1sub : 1 - ‖bfjkDiskInner^[n] 0‖ = 2 / (bfjkY n + 1) := by
      rw [hnorm_eq]; field_simp [show bfjkY n + 1 ≠ 0 by linarith]; ring
    have hsq_ge : (1 + c * (n : ℝ)) ^ 2 ≤ bfjkY n := by
      have h1 := bfjkY_sqrt_growth n
      have h2 : (1 + c * (n : ℝ)) ^ 2 ≤ (√(bfjkY n)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by simpa [c, div_eq_mul_inv, mul_comm] using h1) 2
      rwa [Real.sq_sqrt hy_pos.le] at h2
    rw [h1sub]
    exact div_le_div_of_nonneg_left zero_le_two (by positivity) (by linarith)
  have hsum_rhs : Summable (fun n : ℕ ↦ 2 / ((1 + c * (n : ℝ)) ^ 2)) := by
    have hnat : Summable (fun n : ℕ ↦ (2 / c ^ 2) * (1 / ((n : ℝ) ^ 2))) :=
      (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (hnat.add (summable_of_ne_finset_zero (f := fun n : ℕ ↦ if n = 0 then (2 : ℝ) else 0)
        (s := {0}) fun n hn ↦ by simp at hn; simp [hn]))
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp only [hn0, ↓reduceIte, add_zero]
      have hc_le : (c * (n : ℝ)) ^ 2 ≤ (1 + c * (n : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have hdiv := div_le_div_of_nonneg_left zero_le_two
        (sq_pos_of_pos (mul_pos hc_pos (by exact_mod_cast Nat.pos_of_ne_zero hn0))) hc_le
      refine hdiv.trans_eq ?_
      rw [mul_pow]; ring
  exact Summable.of_nonneg_of_le
    (fun n ↦ sub_nonneg.mpr (mem_ball_zero_iff.mp (bfjkDiskInner_mapsTo.iterate n
      (mem_ball_self one_pos))).le)
    hbound hsum_rhs

private lemma tendsto_hyperbolicDist_bfjkDiskInner :
    Tendsto (fun n : ℕ ↦ TauCeti.hyperbolicDist (bfjkDiskInner^[n + 1] 0) (bfjkDiskInner^[n] 0))
      atTop (𝓝 0) := by
  have hdist_eq : ∀ n : ℕ, 2 * TauCeti.hyperbolicDist (bfjkDiskInner^[n + 1] 0)
      (bfjkDiskInner^[n] 0) = Real.log (bfjkY (n + 1) / bfjkY n) := fun n ↦ by
    have hy : 1 ≤ bfjkY n := bfjkY_ge_one n
    have hy1 : 1 ≤ bfjkY (n + 1) := bfjkY_ge_one (n + 1)
    let w₀ : ℍ := ⟨(bfjkY n : ℂ) * I, by simpa using zero_lt_one.trans_le hy⟩
    let w₁ : ℍ := ⟨(bfjkY (n + 1) : ℂ) * I, by simpa using zero_lt_one.trans_le hy1⟩
    have hfd := Fuchsian.dist_upperHalfPlane_eq_two_mul_hyperbolicDist_cayley w₁ w₀
    have hc0 : (((w₀ : ℂ) - I) / ((w₀ : ℂ) + I)) = bfjkDiskInner^[n] 0 :=
      (bfjkDiskInner_iterate_zero n).symm
    have hc1 : (((w₁ : ℂ) - I) / ((w₁ : ℂ) + I)) = bfjkDiskInner^[n + 1] 0 :=
      (bfjkDiskInner_iterate_zero (n + 1)).symm
    rw [hc1, hc0] at hfd
    rw [← hfd, UpperHalfPlane.dist_of_re_eq (by simp [w₀, w₁]), Real.dist_eq,
      show w₁.im = bfjkY (n + 1) by simp [w₁], show w₀.im = bfjkY n by simp [w₀],
      ← Real.log_div (by positivity) (by positivity), abs_of_nonneg]
    refine Real.log_nonneg ((one_le_div (by positivity)).mpr ?_)
    rw [bfjkY]
    have hnn : 0 ≤ bfjkStep (bfjkY n) :=
      tsum_nonneg fun k ↦ div_nonneg (by positivity) (by positivity)
    linarith
  have hratio : Tendsto (fun n : ℕ ↦ bfjkY (n + 1) / bfjkY n) atTop (𝓝 1) := by
    have hle : ∀ n : ℕ, |bfjkY (n + 1) / bfjkY n - 1| ≤ 7 / √(bfjkY n) := fun n ↦ by
      have hy : 1 ≤ bfjkY n := bfjkY_ge_one n
      have hy_pos : 0 < bfjkY n := zero_lt_one.trans_le hy
      have hdiff : bfjkY (n + 1) / bfjkY n - 1 = bfjkStep (bfjkY n) / bfjkY n := by
        rw [bfjkY]; field_simp [hy_pos.ne']; ring
      have hnn : 0 ≤ bfjkStep (bfjkY n) / bfjkY n :=
        div_nonneg (tsum_nonneg fun k ↦ div_nonneg (by positivity) (by positivity)) hy_pos.le
      rw [hdiff, abs_of_nonneg hnn]
      calc bfjkStep (bfjkY n) / bfjkY n
          ≤ 7 * √(bfjkY n) / bfjkY n := div_le_div_of_nonneg_right (bfjkStep_le_seven_sqrt hy)
            hy_pos.le
        _ = 7 / √(bfjkY n) := by
            have hne : √(bfjkY n) ≠ 0 := (Real.sqrt_pos.mpr hy_pos).ne'
            rw [div_eq_div_iff hy_pos.ne' hne]
            nlinarith [Real.mul_self_sqrt hy_pos.le]
    have hsqrt_top : Tendsto (fun n : ℕ ↦ √(bfjkY n)) atTop atTop := by
      refine tendsto_atTop_mono bfjkY_sqrt_growth ?_
      have hlin : Tendsto (fun n : ℕ ↦ (n : ℝ) / (8 * (√8 + 1))) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_div_const (by positivity)
      simpa using tendsto_const_nhds.add_atTop hlin
    have h7_zero : Tendsto (fun n : ℕ ↦ 7 / √(bfjkY n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt_top
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) ?_ h7_zero)
    intro n
    simpa [Real.norm_eq_abs] using hle n
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (bfjkY (n + 1) / bfjkY n)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
  have h2 := hlog.congr fun n ↦ (hdist_eq n).symm
  simpa using (h2.const_mul (1 / 2 : ℝ))

/-- `Complex.bfjkDiskInner` cannot have elliptic, hyperbolic, or simply parabolic Cowen type. -/
theorem not_hasCowenType_nonDoublyParabolic_bfjkDiskInner :
    ¬ HasCowenType bfjkDiskInner .elliptic ∧
      ¬ HasCowenType bfjkDiskInner .hyperbolic ∧
      ¬ HasCowenType bfjkDiskInner .simplyParabolic := by
  refine ⟨?_, ?_, ?_⟩
  · intro hell
    obtain ⟨_, _, z₀, hz₀, hfix⟩ := hasCowenType_elliptic_iff.mp hell
    have hcay_im : 0 < (I * (1 + z₀) / (1 - z₀)).im :=
      TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hz₀
    have hden : bfjkUhpMap (I * (1 + z₀) / (1 - z₀)) + I ≠ 0 := fun h0 ↦ by
      have him := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at him
      linarith [im_lt_bfjkUhpMap_im hcay_im]
    have heq : bfjkUhpMap (I * (1 + z₀) / (1 - z₀)) = I * (1 + z₀) / (1 - z₀) := by
      have h1 : (bfjkDiskInner z₀) = z₀ := hfix
      dsimp only [bfjkDiskInner] at h1
      have h2 := congrArg (fun u : ℂ ↦ I * (1 + u) / (1 - u)) h1
      rwa [TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub hden] at h2
    linarith [im_lt_bfjkUhpMap_im hcay_im, congrArg Complex.im heq]
  · intro hhyp
    obtain ⟨l, hl, hm⟩ := hasCowenType_hyperbolic_iff.mp hhyp
    have hbd : ∀ n : ℕ, Real.log l ≤
        2 * TauCeti.hyperbolicDist (bfjkDiskInner^[n + 1] 0) (bfjkDiskInner^[n] 0) := fun n ↦ by
      rw [Function.iterate_succ_apply']
      exact log_le_two_mul_hyperbolicDist_of_hasCowenModel_hyperbolic hl hm
        (bfjkDiskInner_mapsTo.iterate n (mem_ball_self one_pos))
        (bfjkDiskInner_mapsTo (bfjkDiskInner_mapsTo.iterate n (mem_ball_self one_pos)))
    have h0 := ge_of_tendsto (tendsto_hyperbolicDist_bfjkDiskInner.const_mul 2)
      (Eventually.of_forall hbd)
    linarith [Real.log_pos hl]
  · intro hsp
    obtain ⟨s, hs, hm⟩ := hasCowenType_simplyParabolic_iff.mp hsp
    obtain ⟨V, hmV⟩ := hasCowenModel_iff.mp hm
    obtain ⟨_, ψ, hψ_diff, hψ_maps, _, _, hsemi⟩ := hasCowenModelFor_iff.mp hmV
    have hcay_maps :
        MapsTo (fun w : ℂ ↦ (w - I) / (w + I)) UpperHalfPlane.upperHalfPlaneSet (ball 0 1) :=
      TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo
    have hcay_diff : DifferentiableOn ℂ (fun w : ℂ ↦ (w - I) / (w + I))
        UpperHalfPlane.upperHalfPlaneSet :=
      TauCeti.differentiableOn_sub_I_div_add_I_im_nonneg.mono fun _ (hw : 0 < _) ↦ hw.le
    have hcomp_diff : DifferentiableOn ℂ (fun z ↦ (ψ z - I) / (ψ z + I)) (ball 0 1) :=
      hcay_diff.comp hψ_diff hψ_maps
    have hcomp_maps : MapsTo (fun z ↦ (ψ z - I) / (ψ z + I)) (ball 0 1) (ball 0 1) :=
      hcay_maps.comp hψ_maps
    let w₀ : ℍ := ⟨ψ 0, hψ_maps (mem_ball_self one_pos)⟩
    let w₁ : ℍ := ⟨ψ 0 + (s : ℂ), by
      have him := hψ_maps (mem_ball_self one_pos)
      simpa using him⟩
    have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    have hdist_pos : 0 < dist w₁ w₀ := dist_pos.mpr fun h ↦ by
      have hcoe := congrArg (fun u : ℍ ↦ (u : ℂ)) h
      simp only [w₁, w₀, add_eq_left] at hcoe
      exact hs_ne (by exact_mod_cast hcoe)
    have hsemi_n : ∀ n : ℕ, ψ (bfjkDiskInner^[n] 0) = ψ 0 + (n : ℂ) * (s : ℂ) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply',
          hsemi _ (bfjkDiskInner_mapsTo.iterate n (mem_ball_self one_pos)), ih]
        push_cast; ring
    have hlb : ∀ n : ℕ, dist w₁ w₀ ≤
        2 * TauCeti.hyperbolicDist (bfjkDiskInner^[n + 1] 0) (bfjkDiskInner^[n] 0) := fun n ↦ by
      let uₙ : ℍ := ⟨ψ (bfjkDiskInner^[n] 0), hψ_maps (bfjkDiskInner_mapsTo.iterate n
        (mem_ball_self one_pos))⟩
      let uₙ₁ : ℍ := ⟨ψ (bfjkDiskInner^[n + 1] 0), hψ_maps (bfjkDiskInner_mapsTo.iterate (n + 1)
        (mem_ball_self one_pos))⟩
      have h1 : dist uₙ₁ uₙ ≤ 2 * TauCeti.hyperbolicDist (bfjkDiskInner^[n + 1] 0)
          (bfjkDiskInner^[n] 0) := by
        rw [Fuchsian.dist_upperHalfPlane_eq_two_mul_hyperbolicDist_cayley]
        exact mul_le_mul_of_nonneg_left (TauCeti.hyperbolicDist_map_le hcomp_diff hcomp_maps
          (bfjkDiskInner_mapsTo.iterate (n + 1) (mem_ball_self one_pos))
          (bfjkDiskInner_mapsTo.iterate n (mem_ball_self one_pos))) zero_le_two
      have hu_eq : dist uₙ₁ uₙ = dist w₁ w₀ := by
        have htrans1 : uₙ = ((n : ℝ) * s) +ᵥ w₀ := UpperHalfPlane.ext <| by
          change ψ (bfjkDiskInner^[n] 0) = (((n : ℝ) * s : ℝ) : ℂ) + ψ 0
          rw [hsemi_n n]; push_cast; ring
        have htrans2 : uₙ₁ = ((n : ℝ) * s) +ᵥ w₁ := UpperHalfPlane.ext <| by
          change ψ (bfjkDiskInner^[n + 1] 0) = (((n : ℝ) * s : ℝ) : ℂ) + (ψ 0 + (s : ℂ))
          rw [hsemi_n (n + 1)]; push_cast; ring
        rw [htrans1, htrans2]
        exact (UpperHalfPlane.isometry_real_vadd ((n : ℝ) * s)).dist_eq w₁ w₀
      rwa [← hu_eq]
    have h0 := ge_of_tendsto (tendsto_hyperbolicDist_bfjkDiskInner.const_mul 2)
      (Eventually.of_forall hlb)
    linarith

/-- Whenever `Complex.bfjkDiskInner` admits a Cowen dynamical type, it must be `.doublyParabolic`,
yielding an inner function that is doubly parabolic yet non-conservative. -/
theorem hasCowenType_doublyParabolic_bfjkDiskInner_of_exists
    (hex : ∃ t : CowenType, HasCowenType bfjkDiskInner t) :
    IsInnerFunction bfjkDiskInner ∧ HasCowenType bfjkDiskInner .doublyParabolic ∧
      ¬ Conservative (innerRadialMap bfjkDiskInner) unitCircleMeasure := by
  obtain ⟨t, ht⟩ := hex
  have hdp : HasCowenType bfjkDiskInner .doublyParabolic := by
    cases t with
    | elliptic => exact (not_hasCowenType_nonDoublyParabolic_bfjkDiskInner.1 ht).elim
    | doublyParabolic => exact ht
    | hyperbolic => exact (not_hasCowenType_nonDoublyParabolic_bfjkDiskInner.2.1 ht).elim
    | simplyParabolic => exact (not_hasCowenType_nonDoublyParabolic_bfjkDiskInner.2.2 ht).elim
  exact ⟨isInnerFunction_bfjkDiskInner, hdp, not_conservative_innerRadialMap_bfjkDiskInner⟩

end Complex

module

public import PaperLib.Probability.Martingale.Transform.Basic

import PaperLib.Probability.Martingale.Transform.Isometry
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Probability.Martingale.MaximalInequality.Basic

/-!
# Burkholder's Sharp Weak-Type $(1, 1)$ and Fractional Moment Inequalities for Martingale Transforms

This module establishes Burkholder's sharp weak-type $(1, 1)$ maximal inequality with best constant
`2` for discrete-time real martingale transforms with predictable multipliers bounded by `1`, its
unconditional fractional $L^p$ ($0 < p < 1$) maximal moment bound via Cavalieri's layer-cake
formula, its conditional post-time-$s$ fractional $L^p$ maximal bound on arbitrary filtrations
(without any atomic or finite-partition assumption), and explicit finite-state sharpness witnesses:

1. **Burkholder's Bellman function and elementary four-case concavity inequality**
   (`MeasureTheory.burkholderBellman`, `MeasureTheory.burkholderBellmanSlope`,
   `MeasureTheory.burkholderBellman_add_le`): the explicit piecewise quadratic/linear Bellman
   function $U(x, y) = y^2 - x^2$ on $\{|x| + |y| \le 1\}$ and $U(x, y) = 1 - 2|x|$ outside,
   majorizing $\mathbf{1}_{\{|y| \ge 1\}} - 2|x|$ with $U(x, 0) \le 0$ and slope bounded by $2$.
2. **Sharp weak-type $(1, 1)$ maximal inequality**
   (`MeasureTheory.Martingale.mul_measureReal_partialSups_martingaleTransform_gt_le`,
   `MeasureTheory.Martingale.mul_measure_partialSups_martingaleTransform_gt_le`):
   $t \, \mu(\{(H \bullet X)^*_m > t\}) \le 2 \int_\Omega |X_m| \, d\mu$ on any filtered finite
   measure space via previsible clamping and running-maximum stopping.
3. **Unconditional and conditional fractional $L^p$ ($0 < p < 1$) maximal bounds**
   (`MeasureTheory.burkholderWeakMomentConst`,
   `MeasureTheory.Martingale.integrable_partialSups_martingaleTransform_rpow`,
   `MeasureTheory.Martingale.integral_partialSups_martingaleTransform_rpow_le`,
   `MeasureTheory.Martingale.integral_partialSups_martingaleTransform_rpow_le_prob`,
   `MeasureTheory.Filtration.shiftFrom`,
   `MeasureTheory.Martingale.setIntegral_partialSups_sub_martingaleTransform_rpow_le`,
   `MeasureTheory.Martingale.condExp_partialSups_sub_martingaleTransform_rpow_le`,
   `MeasureTheory.Martingale.condExp_partialSups_sub_martingaleTransform_rpow_le_two_mul`):
   layer-cake moment constant $K_p = 2^p / (1 - p)$, restricted shifted-increment martingales, and
   countable rational level-slice transfer to $\mathbb{E}_\mu[\,\cdot \mid \mathcal{F}_s]$.
4. **Non-vacuity and sharpness witnesses**
   (`MeasureTheory.exists_martingale_partialSups_martingaleTransform_gt_pos`,
   `MeasureTheory.exists_martingale_mul_measureReal_martingaleTransform_gt`,
   `MeasureTheory.exists_adapted_not_martingale_martingaleTransform_not_le`): non-vacuity on `Bool`,
   strict optimality of Burkholder's constant `2` on `Bool × Bool` for every $C < 2$, and necessity
   of the martingale hypothesis.

## Main declarations

* `MeasureTheory.burkholderBellman`, `MeasureTheory.burkholderBellmanSlope`,
  `MeasureTheory.burkholderBellman_zero_right`,
  `MeasureTheory.abs_burkholderBellmanSlope_le_two`,
  `MeasureTheory.neg_two_mul_abs_le_burkholderBellman`,
  `MeasureTheory.ite_one_le_abs_sub_two_mul_abs_le_burkholderBellman`,
  `MeasureTheory.burkholderBellman_add_le`.
* `MeasureTheory.Martingale.mul_measureReal_partialSups_martingaleTransform_gt_le`,
  `MeasureTheory.Martingale.mul_measure_partialSups_martingaleTransform_gt_le`.
* `MeasureTheory.burkholderWeakMomentConst`, `MeasureTheory.burkholderWeakMomentConst_pos`,
  `MeasureTheory.Martingale.integrable_partialSups_martingaleTransform_rpow`,
  `MeasureTheory.Martingale.integral_partialSups_martingaleTransform_rpow_le`,
  `MeasureTheory.Martingale.integral_partialSups_martingaleTransform_rpow_le_prob`.
* `MeasureTheory.Filtration.shiftFrom`, `MeasureTheory.martingaleTransform_add_sub`,
  `MeasureTheory.Martingale.shifted_sub_restrict`,
  `MeasureTheory.Martingale.integrable_partialSups_sub_martingaleTransform_rpow`,
  `MeasureTheory.Martingale.setIntegral_partialSups_sub_martingaleTransform_rpow_le`,
  `MeasureTheory.Martingale.condExp_partialSups_sub_martingaleTransform_rpow_le`,
  `MeasureTheory.Martingale.condExp_partialSups_sub_martingaleTransform_rpow_le_two_mul`.
* `MeasureTheory.exists_martingale_partialSups_martingaleTransform_gt_pos`,
  `MeasureTheory.exists_martingale_mul_measureReal_martingaleTransform_gt`,
  `MeasureTheory.exists_adapted_not_martingale_martingaleTransform_not_le`.

## References

* Stephen Dilworth, Denka Kutzarova, Mikhail Ostrovskii, Thomas Speckhofer, *Quotients of $L_1$
  by subsequences of the Haar system have cotype 2*, arXiv:2609.31542 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory Topology

namespace MeasureTheory

/-! ### Burkholder's Bellman function and elementary four-case inequality -/

section BellmanFunction

/-- Burkholder's Bellman function on $\mathbb{R}^2$ for the sharp weak-type $(1, 1)$ martingale
transform inequality: $U(x, y) = y^2 - x^2$ on the unit diamond $\{|x| + |y| \le 1\}$ and
$U(x, y) = 1 - 2|x|$ outside. -/
noncomputable def burkholderBellman (x y : ℝ) : ℝ :=
  if |x| + |y| ≤ 1 then y ^ 2 - x ^ 2 else 1 - 2 * |x|

/-- Definitional equation for `burkholderBellman`. -/
theorem burkholderBellman_def (x y : ℝ) :
    burkholderBellman x y = if |x| + |y| ≤ 1 then y ^ 2 - x ^ 2 else 1 - 2 * |x| :=
  (rfl)

/-- The horizontal support slope $p(x, y, a)$ associated with Burkholder's Bellman function:
$2ay - 2x$ on $\{|x| + |y| \le 1\}$ and $-2$ times the sign of $x$ (with $+1$ at $0$) outside. -/
noncomputable def burkholderBellmanSlope (x y a : ℝ) : ℝ :=
  if |x| + |y| ≤ 1 then 2 * a * y - 2 * x else -2 * (if 0 ≤ x then 1 else -1)

/-- Definitional equation for `burkholderBellmanSlope`. -/
theorem burkholderBellmanSlope_def (x y a : ℝ) :
    burkholderBellmanSlope x y a =
      if |x| + |y| ≤ 1 then 2 * a * y - 2 * x else -2 * (if 0 ≤ x then 1 else -1) :=
  (rfl)

/-- Initial-slice nonpositivity of Burkholder's Bellman function: $U(x, 0) \le 0$ for every
$x \in \mathbb{R}$. -/
theorem burkholderBellman_zero_right (x : ℝ) : burkholderBellman x 0 ≤ 0 := by
  rw [burkholderBellman_def, abs_zero, add_zero]
  split_ifs with hx <;> linarith [sq_nonneg x]

/-- Uniform bound $|p(x, y, a)| \le 2$ on Burkholder's Bellman slope whenever $|a| \le 1$. -/
theorem abs_burkholderBellmanSlope_le_two (x y : ℝ) {a : ℝ} (ha : |a| ≤ 1) :
    |burkholderBellmanSlope x y a| ≤ 2 := by
  rw [burkholderBellmanSlope_def]
  split_ifs with hxy hx
  · calc |2 * a * y - 2 * x|
        ≤ |2 * a * y| + |2 * x| := abs_sub _ _
      _ = 2 * (|a| * |y|) + 2 * |x| := by simp [abs_mul, mul_assoc]
      _ ≤ 2 * (1 * |y|) + 2 * |x| := by gcongr
      _ ≤ 2 := by linarith
  · norm_num
  · norm_num

/-- Global linear lower bound $-2|x| \le U(x, y)$ on $\mathbb{R}^2$. -/
theorem neg_two_mul_abs_le_burkholderBellman (x y : ℝ) : -2 * |x| ≤ burkholderBellman x y := by
  rw [burkholderBellman_def]
  split_ifs with hxy
  · have hxsq : x ^ 2 ≤ |x| := by rw [← sq_abs]; nlinarith [abs_nonneg x, abs_nonneg y]
    linarith [sq_nonneg y, abs_nonneg x]
  · linarith

/-- Obstacle lower bound $\mathbf{1}_{\{|y| \ge 1\}} - 2|x| \le U(x, y)$ on $\mathbb{R}^2$. -/
theorem ite_one_le_abs_sub_two_mul_abs_le_burkholderBellman (x y : ℝ) :
    (if 1 ≤ |y| then (1 : ℝ) else 0) - 2 * |x| ≤ burkholderBellman x y := by
  split_ifs with hy
  · rw [burkholderBellman_def]
    split_ifs with hxy
    · have hx0 : |x| = 0 := by linarith [abs_nonneg x]
      have hysq : y ^ 2 = 1 := by rw [← sq_abs, show |y| = 1 by linarith, one_pow]
      rw [hx0, abs_eq_zero.mp hx0, hysq]; norm_num
    · exact le_rfl
  · linarith [neg_two_mul_abs_le_burkholderBellman x y]

private lemma sq_sub_sq_le_one_sub_two_mul_abs_of_diamond {u v : ℝ} (huv : |u| + |v| ≤ 1) :
    v ^ 2 - u ^ 2 ≤ 1 - 2 * |u| := by
  have hsq : |v| ^ 2 ≤ (1 - |u|) ^ 2 := by nlinarith [abs_nonneg v]
  rw [sq_abs] at hsq
  nlinarith [sq_abs u]

private lemma one_sub_two_mul_abs_add_le_exterior (x d : ℝ) :
    1 - 2 * |x + d| ≤ (1 - 2 * |x|) + (-2 * if 0 ≤ x then (1 : ℝ) else -1) * d := by
  split_ifs with hx
  · rw [abs_of_nonneg hx]; linarith [le_abs_self (x + d)]
  · push Not at hx; rw [abs_of_neg hx]; linarith [neg_le_abs (x + d)]

/-- Four-case elementary Bellman concavity inequality: for all $x, y, d, a \in \mathbb{R}$ with
$|a| \le 1$, $U(x + d, y + ad) \le U(x, y) + p(x, y, a) \, d$. -/
theorem burkholderBellman_add_le (x y d : ℝ) {a : ℝ} (ha : |a| ≤ 1) :
    burkholderBellman (x + d) (y + a * d) ≤
      burkholderBellman x y + burkholderBellmanSlope x y a * d := by
  have ha2 : a ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg a]
  rw [burkholderBellman_def, burkholderBellman_def, burkholderBellmanSlope_def]
  by_cases hcur : |x| + |y| ≤ 1 <;> by_cases hnext : |x + d| + |y + a * d| ≤ 1
  · rw [ite_eq_left hnext, ite_eq_left hcur, ite_eq_left hcur]
    nlinarith [sq_nonneg d]
  · rw [ite_eq_right hnext, ite_eq_left hcur, ite_eq_left hcur]
    have hnext' : 1 < |x + d| + |y + a * d| := lt_of_not_ge hnext
    by_cases hxd1 : |x + d| ≤ 1
    · have hsq : (1 - |x + d|) ^ 2 ≤ |y + a * d| ^ 2 := by nlinarith
      rw [sq_abs] at hsq
      nlinarith [sq_abs (x + d), sq_nonneg d]
    · have hxd1' : 1 < |x + d| := lt_of_not_ge hxd1
      have hay_le : |a * y| ≤ |y| := by rw [abs_mul]; nlinarith [abs_nonneg y]
      rcases abs_cases (x + d) with ⟨hpos, _⟩ | ⟨hneg, _⟩
      · rw [hpos] at hxd1' ⊢
        have hd_ge : 0 ≤ d - (1 - x) := by linarith
        have hlin_ge : 0 ≤ 1 - x + a * y := by linarith [le_abs_self x, neg_le_abs (a * y)]
        have hid : (y ^ 2 - x ^ 2 + (2 * a * y - 2 * x) * d) - (1 - 2 * (x + d)) =
            (y + a * (1 - x)) ^ 2 + (1 - a ^ 2) * (1 - x) ^ 2 +
              2 * (d - (1 - x)) * (1 - x + a * y) := by ring
        nlinarith [sq_nonneg (y + a * (1 - x)), sq_nonneg (1 - x), mul_nonneg hd_ge hlin_ge]
      · rw [hneg] at hxd1' ⊢
        have hd_ge : 0 ≤ -d - (1 + x) := by linarith
        have hlin_ge : 0 ≤ 1 + x - a * y := by linarith [neg_le_abs x, le_abs_self (a * y)]
        have hid : (y ^ 2 - x ^ 2 + (2 * a * y - 2 * x) * d) - (1 - 2 * -(x + d)) =
            (y - a * (1 + x)) ^ 2 + (1 - a ^ 2) * (1 + x) ^ 2 +
              2 * (-d - (1 + x)) * (1 + x - a * y) := by ring
        nlinarith [sq_nonneg (y - a * (1 + x)), sq_nonneg (1 + x), mul_nonneg hd_ge hlin_ge]
  · rw [ite_eq_left hnext, ite_eq_right hcur, ite_eq_right hcur]
    exact (sq_sub_sq_le_one_sub_two_mul_abs_of_diamond hnext).trans
      (one_sub_two_mul_abs_add_le_exterior x d)
  · rw [ite_eq_right hnext, ite_eq_right hcur, ite_eq_right hcur]
    exact one_sub_two_mul_abs_add_le_exterior x d

end BellmanFunction

/-! ### Sharp weak-type $(1, 1)$ maximal inequality for martingale transforms -/

section WeakTypeInequality

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

private lemma partialSups_pi_apply {β : Type*} [SemilatticeSup β] (g : ℕ → Ω → β) (k : ℕ) (ω : Ω) :
    partialSups g k ω = partialSups (fun j ↦ g j ω) k := by
  induction k with
  | zero => simp only [partialSups_zero]
  | succ k ih =>
    have h1 : partialSups g (k + 1) = partialSups g k ⊔ g (k + 1) := by
      simpa only [Order.succ_eq_add_one] using partialSups_succ g k
    have h2 : partialSups (fun j ↦ g j ω) (k + 1) =
        partialSups (fun j ↦ g j ω) k ⊔ g (k + 1) ω := by
      simpa only [Order.succ_eq_add_one] using partialSups_succ (fun j ↦ g j ω) k
    rw [h1, h2, Pi.sup_apply, ih]

private def clampUnit (H : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | k + 1, ω => max (-1) (min 1 (H (k + 1) ω))

private lemma abs_clampUnit_le_one (H : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    |clampUnit H (k + 1) ω| ≤ 1 :=
  abs_le.mpr ⟨le_max_left (-1) _, max_le (by norm_num) (min_le_left 1 _)⟩

private lemma stronglyMeasurable_clampUnit {H : ℕ → Ω → ℝ}
    (hH : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1))) (k : ℕ) :
    StronglyMeasurable[ℱ k] (clampUnit H (k + 1)) := by
  change StronglyMeasurable[ℱ k] ((fun x : ℝ ↦ max (-1) (min 1 x)) ∘ H (k + 1))
  exact (continuous_const.max (continuous_const.min continuous_id)).comp_stronglyMeasurable (hH k)

private lemma clampUnit_ae_eq {H : ℕ → Ω → ℝ}
    (hbdd : ∀ k, ∀ᵐ ω ∂μ, |H (k + 1) ω| ≤ 1) (k : ℕ) :
    clampUnit H (k + 1) =ᵐ[μ] H (k + 1) := by
  filter_upwards [hbdd k] with ω hω
  dsimp only [clampUnit]; rw [abs_le] at hω; rw [min_eq_right hω.2, max_eq_right hω.1]

private lemma partialSups_abs_martingaleTransform_clampUnit_ae_eq
    (X : ℕ → Ω → ℝ) {H : ℕ → Ω → ℝ} (hbdd : ∀ k, ∀ᵐ ω ∂μ, |H (k + 1) ω| ≤ 1) (m : ℕ) :
    partialSups (fun k ω ↦ |MeasureTheory.martingaleTransform (clampUnit H) X k ω|) m =ᵐ[μ]
      partialSups (fun k ω ↦ |MeasureTheory.martingaleTransform H X k ω|) m := by
  filter_upwards [ae_all_iff.mpr (clampUnit_ae_eq hbdd)] with ω hω
  rw [partialSups_pi_apply, partialSups_pi_apply]
  have hfn : (fun k ↦ |MeasureTheory.martingaleTransform (clampUnit H) X k ω|) =
      fun k ↦ |MeasureTheory.martingaleTransform H X k ω| := by
    ext k; rw [martingaleTransform_def, martingaleTransform_def]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hω j]
  rw [hfn]

private lemma stronglyAdapted_partialSups_abs {V : ℕ → Ω → ℝ} (hV : StronglyAdapted ℱ V) :
    StronglyAdapted ℱ (partialSups (fun j ω' ↦ |V j ω'|)) := by
  intro k
  induction k with
  | zero => rw [partialSups_zero]; exact (hV 0).norm
  | succ k ih =>
    have hsucc : partialSups (fun j ω' ↦ |V j ω'|) (k + 1) =
        partialSups (fun j ω' ↦ |V j ω'|) k ⊔ fun ω' ↦ |V (k + 1) ω'| := by
      simpa only [Order.succ_eq_add_one] using partialSups_succ (fun j ω' ↦ |V j ω'|) k
    rw [hsucc]
    exact (continuous_fst.max continuous_snd).comp_stronglyMeasurable
      ((ih.mono (ℱ.mono (Nat.le_succ k))).prodMk (hV (k + 1)).norm)

private noncomputable def stopAtThreshold (V₁ H₁ : ℕ → Ω → ℝ) (t : ℝ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | k + 1, ω => if partialSups (fun j ω' ↦ |V₁ j ω'|) k ω ≤ t then H₁ (k + 1) ω else 0

private lemma stopAtThreshold_spec (X H₁ : ℕ → Ω → ℝ) {t : ℝ} (ht : 0 < t) (k : ℕ) (ω : Ω) :
    let V₁ := MeasureTheory.martingaleTransform H₁ X
    let V₂ := MeasureTheory.martingaleTransform (stopAtThreshold V₁ H₁ t) X
    (partialSups (fun j ω' ↦ |V₁ j ω'|) k ω ≤ t → V₂ k ω = V₁ k ω) ∧
      (t < partialSups (fun j ω' ↦ |V₁ j ω'|) k ω → t < |V₂ k ω|) := by
  dsimp only
  induction k with
  | zero =>
    have hm0 : partialSups (fun j ω' ↦ |MeasureTheory.martingaleTransform H₁ X j ω'|) 0 ω = 0 := by
      rw [partialSups_zero, martingaleTransform_zero, abs_zero]
    rw [hm0]; refine ⟨fun _ ↦ by simp, fun hlt ↦ by linarith⟩
  | succ k ih =>
    obtain ⟨ih_le, ih_gt⟩ := ih
    have hmsucc : partialSups
          (fun j ω' ↦ |MeasureTheory.martingaleTransform H₁ X j ω'|) (k + 1) ω =
        max (partialSups (fun j ω' ↦ |MeasureTheory.martingaleTransform H₁ X j ω'|) k ω)
          |MeasureTheory.martingaleTransform H₁ X (k + 1) ω| := by
      rw [partialSups_pi_apply, partialSups_pi_apply]
      simpa only [Order.succ_eq_add_one] using
        partialSups_succ (fun j ↦ |MeasureTheory.martingaleTransform H₁ X j ω|) k
    by_cases hmk : partialSups (fun j ω' ↦ |MeasureTheory.martingaleTransform H₁ X j ω'|) k ω ≤ t
    · have hstep : MeasureTheory.martingaleTransform
          (stopAtThreshold (MeasureTheory.martingaleTransform H₁ X) H₁ t) X (k + 1) ω =
          MeasureTheory.martingaleTransform H₁ X (k + 1) ω := by
        rw [martingaleTransform_succ, martingaleTransform_succ, ih_le hmk]
        dsimp only [stopAtThreshold]; rw [ite_eq_left hmk]
      rw [hstep, hmsucc]; refine ⟨fun _ ↦ rfl, fun hgt ↦ ?_⟩
      exact (lt_max_iff.mp hgt).resolve_left (not_lt_of_ge hmk)
    · have hmk' := lt_of_not_ge hmk
      have hstep : MeasureTheory.martingaleTransform
          (stopAtThreshold (MeasureTheory.martingaleTransform H₁ X) H₁ t) X (k + 1) ω =
          MeasureTheory.martingaleTransform
            (stopAtThreshold (MeasureTheory.martingaleTransform H₁ X) H₁ t) X k ω := by
        rw [martingaleTransform_succ]; dsimp only [stopAtThreshold]
        rw [ite_eq_right hmk, zero_smul, add_zero]
      rw [hstep, hmsucc]
      exact ⟨fun hle ↦ (hmk (le_trans (le_max_left _ _) hle)).elim, fun _ ↦ ih_gt hmk'⟩

private noncomputable def bellmanSlopeProcess (X Y H : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | k + 1, ω => burkholderBellmanSlope (X k ω) (Y k ω) (H (k + 1) ω)

private lemma stronglyMeasurable_bellmanSlopeProcess {X Y H : ℕ → Ω → ℝ} {k : ℕ}
    (hX : StronglyMeasurable[ℱ k] (X k)) (hY : StronglyMeasurable[ℱ k] (Y k))
    (hH : StronglyMeasurable[ℱ k] (H (k + 1))) :
    StronglyMeasurable[ℱ k] (bellmanSlopeProcess X Y H (k + 1)) := by
  change StronglyMeasurable[ℱ k]
    (fun ω ↦ if |X k ω| + |Y k ω| ≤ 1 then 2 * H (k + 1) ω * Y k ω - 2 * X k ω
      else -2 * (if 0 ≤ X k ω then 1 else -1))
  exact StronglyMeasurable.ite (measurableSet_le (hX.norm.add hY.norm).measurable measurable_const)
    (((stronglyMeasurable_const.mul hH).mul hY).sub (stronglyMeasurable_const.mul hX))
    (stronglyMeasurable_const.mul (StronglyMeasurable.ite
      (measurableSet_le measurable_const hX.measurable)
      stronglyMeasurable_const stronglyMeasurable_const))

section FiniteMeasureWeakType

variable [IsFiniteMeasure μ]

/-- **Burkholder's sharp weak-type $(1, 1)$ maximal inequality** (real-valued measure form): on any
finite measure space, for every real-valued martingale $X$, every predictable multiplier $H$
satisfying $|H_{k+1}| \le 1$ $\mu$-almost everywhere, every horizon $m \in \mathbb{N}$, and every
threshold $t > 0$,
$t \, \mu(\{\max_{0 \le k \le m} |(H \bullet X)_k| > t\}) \le 2 \int_\Omega |X_m| \, d\mu$. -/
theorem Martingale.mul_measureReal_partialSups_martingaleTransform_gt_le
    {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ μ) {H : ℕ → Ω → ℝ}
    (hH : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1)))
    (hbdd : ∀ k, ∀ᵐ ω ∂μ, |H (k + 1) ω| ≤ 1) (m : ℕ) {t : ℝ} (ht : 0 < t) :
    t * μ.real {ω | t <
        partialSups (fun k ω ↦ |MeasureTheory.martingaleTransform H X k ω|) m ω} ≤
      2 * ∫ ω, |X m ω| ∂μ := by
  let H₁ := clampUnit H
  have hH₁ : ∀ k, StronglyMeasurable[ℱ k] (H₁ (k + 1)) := stronglyMeasurable_clampUnit hH
  let V₁ := MeasureTheory.martingaleTransform H₁ X
  have hM₁_adp : StronglyAdapted ℱ (partialSups (fun j ω' ↦ |V₁ j ω'|)) :=
    stronglyAdapted_partialSups_abs (hX.stronglyAdapted.martingaleTransform hH₁)
  have hmeas_eq :
      μ.real {ω | t < partialSups (fun k ω ↦ |MeasureTheory.martingaleTransform H X k ω|) m ω} =
        μ.real {ω | t < partialSups (fun k ω ↦ |V₁ k ω|) m ω} := by
    simp only [Measure.real_def]; congr 1; refine measure_congr ?_
    filter_upwards [partialSups_abs_martingaleTransform_clampUnit_ae_eq X hbdd m] with ω hω
    simp only [V₁, H₁, hω]
  rw [hmeas_eq]
  let H₂ := stopAtThreshold V₁ H₁ t
  have hH₂_meas : ∀ k, StronglyMeasurable[ℱ k] (H₂ (k + 1)) := fun k ↦
    StronglyMeasurable.ite (measurableSet_le (hM₁_adp k).measurable measurable_const)
      (hH₁ k) stronglyMeasurable_zero
  have hH₂_bdd : ∀ k ω, |H₂ (k + 1) ω| ≤ 1 := fun k ω ↦ by
    dsimp only [H₂, stopAtThreshold]; split_ifs
    · exact abs_clampUnit_le_one H k ω
    · simp
  let X' : ℕ → Ω → ℝ := t⁻¹ • X
  have hX' : Martingale X' ℱ μ := hX.smul t⁻¹
  let Y' := MeasureTheory.martingaleTransform H₂ X'
  have hY'_adp : StronglyAdapted ℱ Y' := hX'.stronglyAdapted.martingaleTransform hH₂_meas
  let P := bellmanSlopeProcess X' Y' H₂
  have hP_meas : ∀ k, StronglyMeasurable[ℱ k] (P (k + 1)) := fun k ↦
    stronglyMeasurable_bellmanSlopeProcess (hX'.stronglyAdapted k) (hY'_adp k) (hH₂_meas k)
  have hP_bdd : ∀ k ω, |P (k + 1) ω| ≤ 2 := fun k ω ↦
    abs_burkholderBellmanSlope_le_two _ _ (hH₂_bdd k ω)
  have hP_int : ∀ k, Integrable (fun ω ↦ P (k + 1) ω • (X' (k + 1) ω - X' k ω)) μ := fun k ↦
    ((hX'.integrable (k + 1)).sub (hX'.integrable k)).bdd_smul 2
      ((hP_meas k).mono (ℱ.le k)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hP_bdd k ω)
  have hP_tf_int : Integrable (MeasureTheory.martingaleTransform P X' m) μ :=
    (hX'.martingaleTransform hP_meas hP_int).integrable m
  have hP_zero : ∫ ω, MeasureTheory.martingaleTransform P X' m ω ∂μ = 0 :=
    hX'.integral_martingaleTransform_eq_zero hP_meas hP_int m
  let E : Set Ω := {ω | t < partialSups (fun k ω' ↦ |V₁ k ω'|) m ω}
  have hE_meas : MeasurableSet E :=
    ℱ.le m _ (measurableSet_lt measurable_const (hM₁_adp m).measurable)
  have hpt : ∀ ω, E.indicator 1 ω - 2 * |X' m ω| ≤
      MeasureTheory.martingaleTransform P X' m ω := by
    intro ω
    have htele : burkholderBellman (X' m ω) (Y' m ω) - burkholderBellman (X' 0 ω) (Y' 0 ω) ≤
        MeasureTheory.martingaleTransform P X' m ω := by
      rw [← Finset.sum_range_sub (fun k ↦ burkholderBellman (X' k ω) (Y' k ω)) m,
        martingaleTransform_def]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hx_eq : X' (k + 1) ω = X' k ω + (X' (k + 1) ω - X' k ω) := by ring
      have hy_eq : Y' (k + 1) ω = Y' k ω + H₂ (k + 1) ω * (X' (k + 1) ω - X' k ω) := by
        simpa only [Y', smul_eq_mul] using martingaleTransform_succ H₂ X' k ω
      have hstep := burkholderBellman_add_le (X' k ω) (Y' k ω) (X' (k + 1) ω - X' k ω)
        (hH₂_bdd k ω)
      rw [← hx_eq, ← hy_eq] at hstep
      dsimp only [P, bellmanSlopeProcess, smul_eq_mul]; linarith
    have hu0 : burkholderBellman (X' 0 ω) (Y' 0 ω) ≤ 0 :=
      (martingaleTransform_zero H₂ X' ω) ▸ burkholderBellman_zero_right (X' 0 ω)
    have hobs := ite_one_le_abs_sub_two_mul_abs_le_burkholderBellman (X' m ω) (Y' m ω)
    have hind : E.indicator (1 : Ω → ℝ) ω ≤ if 1 ≤ |Y' m ω| then (1 : ℝ) else 0 := by
      by_cases hω : ω ∈ E
      · rw [Set.indicator_of_mem hω, Pi.one_apply]
        have hgt := (stopAtThreshold_spec X H₁ ht m ω).2 hω
        have hy_abs : 1 ≤ |Y' m ω| := by
          dsimp only [Y', X']
          rw [martingaleTransform_smul_right, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr ht)]
          exact (one_le_inv_mul₀ ht).mpr hgt.le
        rw [ite_eq_left hy_abs]
      · rw [Set.indicator_of_notMem hω]; split_ifs <;> norm_num
    linarith
  have hE_int : Integrable (E.indicator (1 : Ω → ℝ)) μ :=
    (integrableOn_const (hs := measure_ne_top μ E)).integrable_indicator hE_meas
  have hX'_int : Integrable (fun ω ↦ 2 * |X' m ω|) μ := (hX'.integrable m).norm.const_mul 2
  have hint_le : ∫ ω, (E.indicator (1 : Ω → ℝ) ω - 2 * |X' m ω|) ∂μ ≤
      ∫ ω, MeasureTheory.martingaleTransform P X' m ω ∂μ :=
    integral_mono (hE_int.sub hX'_int) hP_tf_int hpt
  rw [hP_zero, integral_sub hE_int hX'_int, integral_indicator_one hE_meas] at hint_le
  have hscale : ∫ ω, 2 * |X' m ω| ∂μ = 2 * t⁻¹ * ∫ ω, |X m ω| ∂μ := by
    have hfn : (fun ω ↦ 2 * |X' m ω|) = fun ω ↦ (2 * t⁻¹) * |X m ω| := by
      ext ω; dsimp only [X', Pi.smul_apply, smul_eq_mul]
      rw [abs_mul, abs_of_pos (inv_pos.mpr ht)]; ring
    rw [hfn, integral_const_mul]
  rw [hscale] at hint_le
  have hmul := mul_nonpos_of_nonneg_of_nonpos ht.le hint_le
  have hcancel : t * (2 * t⁻¹ * ∫ ω, |X m ω| ∂μ) = 2 * ∫ ω, |X m ω| ∂μ := by field_simp [ht.ne']
  linarith

/-- **Burkholder's sharp weak-type $(1, 1)$ maximal inequality** (`ℝ≥0∞` measure form): on any
finite measure space, for every real-valued martingale $X$, every predictable multiplier $H$
satisfying $|H_{k+1}| \le 1$ $\mu$-almost everywhere, every horizon $m \in \mathbb{N}$, and every
threshold $t > 0$,
$\mathrm{ofReal}(t) \cdot \mu(\{\max_{0 \le k \le m} |(H \bullet X)_k| > t\}) \le
\mathrm{ofReal}(2 \int_\Omega |X_m| \, d\mu)$. -/
theorem Martingale.mul_measure_partialSups_martingaleTransform_gt_le
    {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ μ) {H : ℕ → Ω → ℝ}
    (hH : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1)))
    (hbdd : ∀ k, ∀ᵐ ω ∂μ, |H (k + 1) ω| ≤ 1) (m : ℕ) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t *
        μ {ω | t <
          partialSups (fun k ω ↦ |MeasureTheory.martingaleTransform H X k ω|) m ω} ≤
      ENNReal.ofReal (2 * ∫ ω, |X m ω| ∂μ) := by
  let S : Set Ω := {ω | t <
    partialSups (fun k ω ↦ |MeasureTheory.martingaleTransform H X k ω|) m ω}
  have hreal := hX.mul_measureReal_partialSups_martingaleTransform_gt_le hH hbdd m ht
  have hμS : μ S = ENNReal.ofReal (μ.real S) := (ENNReal.ofReal_toReal (measure_ne_top μ S)).symm
  rw [show {ω | t < partialSups (fun k ω ↦ |MeasureTheory.martingaleTransform H X k ω|) m ω} = S
      from rfl, hμS, ← ENNReal.ofReal_mul ht.le]
  exact ENNReal.ofReal_le_ofReal hreal

end FiniteMeasureWeakType

end WeakTypeInequality

/-! ### Unconditional fractional $L^p$ ($0 < p < 1$) maximal moment bound -/

section FractionalMoment

/-- The universal constant $K_p = 2^p / (1 - p)$ in Burkholder's fractional $L^p$ ($0 < p < 1$)
maximal inequality for discrete martingale transforms with multipliers bounded by $1$. -/
noncomputable def burkholderWeakMomentConst (p : ℝ) : ℝ :=
  2 ^ p / (1 - p)

/-- Definitional equation for `burkholderWeakMomentConst`. -/
theorem burkholderWeakMomentConst_def (p : ℝ) :
    burkholderWeakMomentConst p = 2 ^ p / (1 - p) :=
  (rfl)

/-- Strict positivity of `burkholderWeakMomentConst p` whenever $p < 1$. -/
theorem burkholderWeakMomentConst_pos {p : ℝ} (hp1 : p < 1) :
    0 < burkholderWeakMomentConst p := by
  rw [burkholderWeakMomentConst_def]
  exact div_pos (Real.rpow_pos_of_pos zero_lt_two p) (sub_pos.mpr hp1)

private lemma rpow_le_one_add_of_zero_lt_lt_one {z p : ℝ} (hz : 0 ≤ z) (hp0 : 0 < p)
    (hp1 : p < 1) : z ^ p ≤ 1 + z := by
  by_cases hz1 : z ≤ 1
  · exact (Real.rpow_le_rpow hz hz1 hp0.le).trans (by rw [Real.one_rpow]; linarith)
  · push Not at hz1
    exact (Real.rpow_le_rpow_of_exponent_le hz1.le hp1.le).trans (by rw [Real.rpow_one]; linarith)

section FiniteMeasureMoment

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℕ m0}

/-- Integrability of the $p$-th power ($0 < p < 1$) of the running maximum of a discrete
martingale transform with predictable multipliers bounded by $1$ on a finite measure space. -/
theorem Martingale.integrable_partialSups_martingaleTransform_rpow
    {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ μ) {H : ℕ → Ω → ℝ}
    (hH : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1)))
    (hbdd : ∀ k, ∀ᵐ ω ∂μ, |H (k + 1) ω| ≤ 1)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) :
    Integrable (fun ω ↦
      (partialSups (fun k ω ↦ |MeasureTheory.martingaleTransform H X k ω|) m ω) ^ p) μ := by
  let H₁ := clampUnit H
  let V₁ := MeasureTheory.martingaleTransform H₁ X
  have hM₁_meas : StronglyMeasurable (partialSups (fun k ω' ↦ |V₁ k ω'|) m) :=
    (stronglyAdapted_partialSups_abs
      (hX.stronglyAdapted.martingaleTransform (stronglyMeasurable_clampUnit hH)) m).mono (ℱ.le m)
  have hM₁_rpow_meas : StronglyMeasurable
      (fun ω ↦ (partialSups (fun k ω' ↦ |V₁ k ω'|) m ω) ^ p) :=
    (Real.continuous_rpow_const hp0.le).comp_stronglyMeasurable hM₁_meas
  let S : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range m, (|X (j + 1) ω| + |X j ω|)
  have hS_int : Integrable (fun ω ↦ 1 + S ω) μ :=
    (integrable_const 1).add (integrable_finsetSum (Finset.range m) fun j _ ↦
      (hX.integrable (j + 1)).abs.add (hX.integrable j).abs)
  have hdom : ∀ ω, ‖(partialSups (fun k ω' ↦ |V₁ k ω'|) m ω) ^ p‖ ≤ 1 + S ω := by
    intro ω
    have hV_le : ∀ k ≤ m, |V₁ k ω| ≤ S ω := fun k hkm ↦
      calc |V₁ k ω|
          = |∑ j ∈ Finset.range k, H₁ (j + 1) ω * (X (j + 1) ω - X j ω)| := by
            simp only [V₁, martingaleTransform_def, smul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range k, |H₁ (j + 1) ω * (X (j + 1) ω - X j ω)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range k, (|X (j + 1) ω| + |X j ω|) :=
            Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul]
              exact (mul_le_mul_of_nonneg_right (abs_clampUnit_le_one H j ω) (abs_nonneg _)).trans
                (by rw [one_mul]; exact abs_sub _ _)
        _ ≤ S ω := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkm)
            fun _ _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hM_nn : 0 ≤ partialSups (fun k ω' ↦ |V₁ k ω'|) m ω := by
      rw [partialSups_pi_apply]
      exact le_trans (abs_nonneg (V₁ 0 ω))
        (le_partialSups_of_le (fun k ↦ |V₁ k ω|) (Nat.zero_le m))
    have hM_le : partialSups (fun k ω' ↦ |V₁ k ω'|) m ω ≤ S ω := by
      rw [partialSups_pi_apply]; exact partialSups_le (fun k ↦ |V₁ k ω|) m (S ω) hV_le
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hM_nn p)]
    exact (rpow_le_one_add_of_zero_lt_lt_one hM_nn hp0 hp1).trans (by linarith)
  refine (hS_int.mono' hM₁_rpow_meas.aestronglyMeasurable (ae_of_all _ hdom)).congr ?_
  filter_upwards [partialSups_abs_martingaleTransform_clampUnit_ae_eq X hbdd m] with ω hω
  dsimp only [V₁, H₁] at hω ⊢; rw [hω]

/-- **Unconditional fractional $L^p$ ($0 < p < 1$) maximal inequality** for discrete martingale
transforms on any finite measure space:
$\int_\Omega ((H \bullet X)^*_m)^p \, d\mu \le
\frac{2^p}{1 - p} \, \mu(\Omega)^{1 - p} \, (\int_\Omega |X_m| \, d\mu)^p$. -/
theorem Martingale.integral_partialSups_martingaleTransform_rpow_le
    {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ μ) {H : ℕ → Ω → ℝ}
    (hH : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1)))
    (hbdd : ∀ k, ∀ᵐ ω ∂μ, |H (k + 1) ω| ≤ 1)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) :
    ∫ ω, (partialSups
        (fun k ω ↦ |MeasureTheory.martingaleTransform H X k ω|) m ω) ^ p ∂μ ≤
      burkholderWeakMomentConst p * (μ.real Set.univ) ^ (1 - p) *
        (∫ ω, |X m ω| ∂μ) ^ p := by
  let Z : Ω → ℝ := partialSups (fun k ω' ↦ |MeasureTheory.martingaleTransform H X k ω'|) m
  have hZ_nn : ∀ ω, 0 ≤ Z ω := fun ω ↦ by
    dsimp only [Z]; rw [partialSups_pi_apply]
    exact le_trans (abs_nonneg _)
      (le_partialSups_of_le (fun k ↦ |MeasureTheory.martingaleTransform H X k ω|) (Nat.zero_le m))
  have hZ_mble : AEMeasurable Z μ :=
    ((stronglyAdapted_partialSups_abs
      (hX.stronglyAdapted.martingaleTransform (stronglyMeasurable_clampUnit hH)) m).mono
      (ℱ.le m)).aemeasurable.congr
      (partialSups_abs_martingaleTransform_clampUnit_ae_eq X hbdd m)
  have hZrpow_int : Integrable (fun ω ↦ Z ω ^ p) μ :=
    hX.integrable_partialSups_martingaleTransform_rpow hH hbdd hp0 hp1 m
  set M := μ.real Set.univ
  set I := ∫ ω, |X m ω| ∂μ
  have hM_nn : 0 ≤ M := measureReal_nonneg
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ abs_nonneg _
  by_cases hM0 : M = 0
  · have huniv : μ Set.univ = 0 := by
      have h : ENNReal.ofReal M = μ Set.univ := ENNReal.ofReal_toReal (measure_ne_top μ Set.univ)
      rw [hM0, ENNReal.ofReal_zero] at h; exact h.symm
    have hμ0 : μ = 0 := Measure.measure_univ_eq_zero.mp huniv
    subst hμ0
    simp [M, Real.zero_rpow (sub_pos.mpr hp1).ne']
  have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
  by_cases hI0 : I = 0
  · have htail0 : ∀ t > 0, μ {ω | t < Z ω} = 0 := fun t ht ↦ by
      have hw := hX.mul_measure_partialSups_martingaleTransform_gt_le hH hbdd m ht
      rw [show (∫ ω, |X m ω| ∂μ) = I from rfl, hI0, mul_zero, ENNReal.ofReal_zero,
        nonpos_iff_eq_zero, mul_eq_zero] at hw
      exact hw.resolve_left (ENNReal.ofReal_pos.mpr ht).ne'
    have hlint0 : ∫⁻ ω, ENNReal.ofReal (Z ω ^ p) ∂μ = 0 := by
      rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ (ae_of_all _ hZ_nn) hZ_mble hp0]
      have hae0 : (fun t : ℝ ↦ μ {ω | t < Z ω} * ENNReal.ofReal (t ^ (p - 1))) =ᵐ[
          volume.restrict (Ioi 0)] 0 := by
        filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
        rw [Pi.zero_apply, htail0 t ht, zero_mul]
      rw [lintegral_congr_ae hae0]; simp
    have hof := ofReal_integral_eq_lintegral_ofReal hZrpow_int
      (ae_of_all _ fun ω ↦ Real.rpow_nonneg (hZ_nn ω) p)
    rw [hlint0] at hof
    have hint0 : ∫ ω, Z ω ^ p ∂μ = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp hof)
      (integral_nonneg fun ω ↦ Real.rpow_nonneg (hZ_nn ω) p)
    rw [show (∫ ω, (partialSups
        (fun k ω ↦ |MeasureTheory.martingaleTransform H X k ω|) m ω) ^ p ∂μ) =
        ∫ ω, Z ω ^ p ∂μ from rfl, hint0, hI0, Real.zero_rpow hp0.ne', mul_zero]
  have hI_pos : 0 < I := lt_of_le_of_ne hI_nn (Ne.symm hI0)
  let T : ℝ := 2 * I / M
  have hT_pos : 0 < T := div_pos (mul_pos zero_lt_two hI_pos) hM_pos
  have hMT : M * T = 2 * I := mul_div_cancel₀ (2 * I) hM_pos.ne'
  have hpart1 : ∫⁻ t in Ioc 0 T, μ {ω | t < Z ω} * ENNReal.ofReal (t ^ (p - 1)) ≤
      ENNReal.ofReal (M * (T ^ p / p)) := by
    have hμ_le : ∀ t, μ {ω | t < Z ω} ≤ ENNReal.ofReal M := fun t ↦ by
      rw [show ENNReal.ofReal M = μ Set.univ from ENNReal.ofReal_toReal (measure_ne_top μ Set.univ)]
      exact measure_mono (subset_univ _)
    have hint_Ioc : IntegrableOn (fun t : ℝ ↦ t ^ (p - 1)) (Ioc 0 T) volume :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 1)).1
    have hval_Ioc : ∫ t : ℝ in Ioc 0 T, t ^ (p - 1) = T ^ p / p := by
      rw [← intervalIntegral.integral_of_le hT_pos.le, integral_rpow (Or.inl (by linarith))]
      simp [Real.zero_rpow hp0.ne']
    calc ∫⁻ t in Ioc 0 T, μ {ω | t < Z ω} * ENNReal.ofReal (t ^ (p - 1))
        ≤ ∫⁻ t in Ioc 0 T, ENNReal.ofReal M * ENNReal.ofReal (t ^ (p - 1)) :=
          lintegral_mono fun t ↦ by have := hμ_le t; gcongr
      _ = ENNReal.ofReal M * ∫⁻ t in Ioc 0 T, ENNReal.ofReal (t ^ (p - 1)) :=
          lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (measurable_id.pow_const (p - 1)))
      _ = ENNReal.ofReal (M * (T ^ p / p)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioc, hval_Ioc, ← ENNReal.ofReal_mul hM_nn]
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact Real.rpow_nonneg ht.1.le (p - 1)
  have hpart2 : ∫⁻ t in Ioi T, μ {ω | t < Z ω} * ENNReal.ofReal (t ^ (p - 1)) ≤
      ENNReal.ofReal (2 * I * (T ^ (p - 1) / (1 - p))) := by
    have hint_Ioi : IntegrableOn (fun t : ℝ ↦ t ^ (p - 2)) (Ioi T) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hT_pos
    have hval_Ioi : ∫ t : ℝ in Ioi T, t ^ (p - 2) = T ^ (p - 1) / (1 - p) := by
      have h := integral_Ioi_rpow_of_lt (a := p - 2) (by linarith) hT_pos
      rw [show p - 2 + 1 = p - 1 by ring] at h
      rw [h, ← neg_div_neg_eq, neg_neg, neg_sub]
    calc ∫⁻ t in Ioi T, μ {ω | t < Z ω} * ENNReal.ofReal (t ^ (p - 1))
        ≤ ∫⁻ t in Ioi T, ENNReal.ofReal (2 * I) * ENNReal.ofReal (t ^ (p - 2)) := by
          refine setLIntegral_mono
            ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const (p - 2))).const_mul _)
            fun t ht ↦ ?_
          have ht_pos : 0 < t := hT_pos.trans ht
          have hrpow_split : t ^ (p - 1) = t * t ^ (p - 2) := by
            rw [show p - 1 = 1 + (p - 2) by ring, Real.rpow_add ht_pos 1 (p - 2), Real.rpow_one]
          rw [hrpow_split, ENNReal.ofReal_mul ht_pos.le, ← mul_assoc,
            mul_comm (μ {ω | t < Z ω}) (ENNReal.ofReal t)]
          have hw := hX.mul_measure_partialSups_martingaleTransform_gt_le hH hbdd m ht_pos
          gcongr
      _ = ENNReal.ofReal (2 * I) * ∫⁻ t in Ioi T, ENNReal.ofReal (t ^ (p - 2)) :=
          lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (measurable_id.pow_const (p - 2)))
      _ = ENNReal.ofReal (2 * I * (T ^ (p - 1) / (1 - p))) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioi, hval_Ioi,
            ← ENNReal.ofReal_mul (by positivity)]
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact Real.rpow_nonneg (hT_pos.trans ht).le (p - 2)
  have hlayer : ENNReal.ofReal (∫ ω, Z ω ^ p ∂μ) ≤
      ENNReal.ofReal (burkholderWeakMomentConst p * M ^ (1 - p) * I ^ p) := by
    rw [ofReal_integral_eq_lintegral_ofReal hZrpow_int
      (ae_of_all _ fun ω ↦ Real.rpow_nonneg (hZ_nn ω) p),
      lintegral_rpow_eq_lintegral_meas_lt_mul μ (ae_of_all _ hZ_nn) hZ_mble hp0,
      ← Ioc_union_Ioi_eq_Ioi hT_pos.le, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
      mul_add]
    have h1_nn : 0 ≤ M * (T ^ p / p) := by positivity
    have h2_nn : 0 ≤ 2 * I * (T ^ (p - 1) / (1 - p)) := by
      have : 0 < 1 - p := sub_pos.mpr hp1; positivity
    calc (ENNReal.ofReal p * ∫⁻ t in Ioc 0 T, μ {ω | t < Z ω} * ENNReal.ofReal (t ^ (p - 1))) +
          (ENNReal.ofReal p * ∫⁻ t in Ioi T, μ {ω | t < Z ω} * ENNReal.ofReal (t ^ (p - 1)))
        ≤ ENNReal.ofReal p * ENNReal.ofReal (M * (T ^ p / p)) +
            ENNReal.ofReal p * ENNReal.ofReal (2 * I * (T ^ (p - 1) / (1 - p))) := by gcongr
      _ = ENNReal.ofReal (p * (M * (T ^ p / p)) + p * (2 * I * (T ^ (p - 1) / (1 - p)))) := by
          rw [← ENNReal.ofReal_mul hp0.le, ← ENNReal.ofReal_mul hp0.le,
            ← ENNReal.ofReal_add (mul_nonneg hp0.le h1_nn) (mul_nonneg hp0.le h2_nn)]
      _ = ENNReal.ofReal (burkholderWeakMomentConst p * M ^ (1 - p) * I ^ p) := by
          congr 1
          have hT_pow1 : T * T ^ (p - 1) = T ^ p :=
            calc T * T ^ (p - 1) = T ^ (1 : ℝ) * T ^ (p - 1) := by rw [Real.rpow_one]
              _ = T ^ p := by rw [← Real.rpow_add hT_pos 1 (p - 1)]; ring_nf
          have hTp_eq : M * T ^ p = 2 ^ p * M ^ (1 - p) * I ^ p := by
            dsimp only [T]
            rw [Real.div_rpow (by positivity) hM_nn, Real.mul_rpow zero_le_two hI_nn]
            have hM_comb : M * (2 ^ p * I ^ p / M ^ p) = 2 ^ p * (M * M ^ (-p)) * I ^ p := by
              rw [Real.rpow_neg hM_nn]; ring
            have hM_exp : M * M ^ (-p) = M ^ (1 - p) :=
              calc M * M ^ (-p) = M ^ (1 : ℝ) * M ^ (-p) := by rw [Real.rpow_one]
                _ = M ^ (1 - p) := by rw [← Real.rpow_add hM_pos 1 (-p)]; ring_nf
            rw [hM_comb, hM_exp]
          have hp_ne : p ≠ 0 := hp0.ne'
          have h1p_ne : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
          rw [burkholderWeakMomentConst_def, ← hMT]
          calc p * (M * (T ^ p / p)) + p * (M * T * (T ^ (p - 1) / (1 - p)))
              = M * T ^ p + p * M * (T * T ^ (p - 1)) / (1 - p) := by field_simp [hp_ne, h1p_ne]
            _ = M * T ^ p + p * (M * T ^ p) / (1 - p) := by rw [hT_pow1]; ring
            _ = (M * T ^ p) / (1 - p) := by field_simp [h1p_ne]; ring
            _ = 2 ^ p / (1 - p) * M ^ (1 - p) * I ^ p := by rw [hTp_eq]; ring
  have hrhs_nn : 0 ≤ burkholderWeakMomentConst p * M ^ (1 - p) * I ^ p := by
    have := burkholderWeakMomentConst_pos hp1; positivity
  exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hlayer

end FiniteMeasureMoment

section ProbabilityMoment

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m0}

/-- Probability-space form of `Martingale.integral_partialSups_martingaleTransform_rpow_le`:
for $0 < p < 1$, $\mathbb{E}[((H \bullet X)^*_m)^p] \le \frac{2^p}{1 - p} (\mathbb{E}|X_m|)^p$. -/
theorem Martingale.integral_partialSups_martingaleTransform_rpow_le_prob
    {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ μ) {H : ℕ → Ω → ℝ}
    (hH : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1)))
    (hbdd : ∀ k, ∀ᵐ ω ∂μ, |H (k + 1) ω| ≤ 1)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) :
    ∫ ω, (partialSups
        (fun k ω ↦ |MeasureTheory.martingaleTransform H X k ω|) m ω) ^ p ∂μ ≤
      burkholderWeakMomentConst p * (∫ ω, |X m ω| ∂μ) ^ p := by
  simpa only [probReal_univ, Real.one_rpow, mul_one] using
    hX.integral_partialSups_martingaleTransform_rpow_le hH hbdd hp0 hp1 m

end ProbabilityMoment

end FractionalMoment

/-! ### Conditional fractional $L^p$ post-time-$s$ maximal estimate -/

section ConditionalFractionalMoment

/-- Time-shifted discrete filtration $(\mathcal{F}_{s+l})_{l \in \mathbb{N}}$ starting at a
deterministic base time $s \in \mathbb{N}$. -/
def Filtration.shiftFrom {Ω : Type*} {m0 : MeasurableSpace Ω} (ℱ : Filtration ℕ m0) (s : ℕ) :
    Filtration ℕ m0 where
  seq l := ℱ (s + l)
  mono' _ _ hij := ℱ.mono (Nat.add_le_add_left hij s)
  le' l := ℱ.le (s + l)

/-- Definitional equation for the sequence of $\sigma$-algebras in `Filtration.shiftFrom`. -/
theorem Filtration.shiftFrom_def {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) (s : ℕ) :
    (ℱ.shiftFrom s).seq = fun l ↦ ℱ (s + l) :=
  (rfl)

/-- Evaluation of `Filtration.shiftFrom` at index `l`. -/
@[simp, grind =]
theorem Filtration.shiftFrom_apply {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) (s l : ℕ) :
    ℱ.shiftFrom s l = ℱ (s + l) :=
  (rfl)

/-- Exact pathwise post-time-$s$ increment identity for discrete martingale transforms:
transforming $Y_l = X_{s+l} - X_s$ by the shifted multiplier $H'_{l+1} = H_{s+l+1}$ equals
$(H \bullet X)_{s+l} - (H \bullet X)_s$. -/
theorem martingaleTransform_add_sub {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    (H : ℕ → Ω → ℝ) (X : ℕ → Ω → E) (s l : ℕ) (ω : Ω) :
    MeasureTheory.martingaleTransform (fun k ω' ↦ if k = 0 then 0 else H (s + k) ω')
        (fun k ω' ↦ X (s + k) ω' - X s ω') l ω =
      MeasureTheory.martingaleTransform H X (s + l) ω -
        MeasureTheory.martingaleTransform H X s ω := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [martingaleTransform_succ, ih, show s + (l + 1) = (s + l) + 1 by omega,
      martingaleTransform_succ]
    simp only [Nat.succ_ne_zero, ↓reduceIte, sub_sub_sub_cancel_right]; abel

section ShiftedConditional

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℕ m0}

/-- Restricting a real-valued $(\mathcal{F}_k)$-martingale $X$ on a finite measure space to an
$\mathcal{F}_s$-measurable event $A$ and shifting by time $s$ produces an
$(\mathcal{F}_{s+l})$-martingale $Y_l = X_{s+l} - X_s$ under $\mu|_A$. -/
theorem Martingale.shifted_sub_restrict {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ μ)
    (s : ℕ) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    Martingale (fun l ω ↦ X (s + l) ω - X s ω) (ℱ.shiftFrom s) (μ.restrict A) := by
  let 𝒢 : Filtration ℕ m0 := ℱ.shiftFrom s
  let Y : ℕ → Ω → ℝ := fun l ω ↦ X (s + l) ω - X s ω
  have hadp : StronglyAdapted 𝒢 Y := fun l ↦
    (hX.stronglyAdapted (s + l)).sub ((hX.stronglyAdapted s).mono (ℱ.mono (Nat.le_add_right s l)))
  have hint : ∀ l, Integrable (Y l) (μ.restrict A) := fun l ↦
    ((hX.integrable (s + l)).sub (hX.integrable s)).integrableOn
  have hset_eq : ∀ i j, i ≤ j → ∀ B : Set Ω, MeasurableSet[𝒢 i] B →
      ∫ ω in B, Y i ω ∂(μ.restrict A) = ∫ ω in B, Y j ω ∂(μ.restrict A) := by
    intro i j hij B hB
    have hBA : MeasurableSet[ℱ (s + i)] (B ∩ A) := hB.inter (ℱ.mono (Nat.le_add_right s i) A hA)
    rw [Measure.restrict_restrict (ℱ.le (s + i) B hB),
      integral_sub (hX.integrable (s + i)).integrableOn (hX.integrable s).integrableOn,
      integral_sub (hX.integrable (s + j)).integrableOn (hX.integrable s).integrableOn,
      hX.setIntegral_eq (Nat.add_le_add_left hij s) hBA]
  have hsub := submartingale_of_setIntegral_le hadp hint fun i j hij B hB ↦
    (hset_eq i j hij B hB).le
  have hneg : Submartingale (-Y) 𝒢 (μ.restrict A) :=
    submartingale_of_setIntegral_le hadp.neg (fun l ↦ (hint l).neg) fun i j hij B hB ↦ by
      simp only [Pi.neg_apply, integral_neg, neg_le_neg_iff]; exact (hset_eq i j hij B hB).symm.le
  exact martingale_iff.mpr ⟨by simpa only [neg_neg] using hneg.neg, hsub⟩

private lemma partialSups_shifted_transform_eq (H X : ℕ → Ω → ℝ) (s k : ℕ) (ω : Ω) :
    partialSups (fun l ω' ↦ |MeasureTheory.martingaleTransform
        (fun j ω'' ↦ if j = 0 then 0 else H (s + j) ω'')
        (fun j ω'' ↦ X (s + j) ω'' - X s ω'') l ω'|) k ω =
      partialSups (fun l ω' ↦ |MeasureTheory.martingaleTransform H X (s + l) ω' -
        MeasureTheory.martingaleTransform H X s ω'|) k ω := by
  rw [partialSups_pi_apply, partialSups_pi_apply]
  have hfn : (fun l ↦ |MeasureTheory.martingaleTransform
        (fun j ω'' ↦ if j = 0 then 0 else H (s + j) ω'')
        (fun j ω'' ↦ X (s + j) ω'' - X s ω'') l ω|) =
      fun l ↦ |MeasureTheory.martingaleTransform H X (s + l) ω -
        MeasureTheory.martingaleTransform H X s ω| := by
    ext l; exact congr_arg abs (martingaleTransform_add_sub H X s l ω)
  rw [hfn]

/-- Integrability of the $p$-th power ($0 < p < 1$) of the post-time-$s$ running maximum
$\max_{0 \le l \le m - s} |(H \bullet X)_{s+l} - (H \bullet X)_s|$ on any finite measure space. -/
theorem Martingale.integrable_partialSups_sub_martingaleTransform_rpow
    {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ μ) {H : ℕ → Ω → ℝ}
    (hH : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1)))
    (hbdd : ∀ k, ∀ᵐ ω ∂μ, |H (k + 1) ω| ≤ 1)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (s m : ℕ) :
    Integrable (fun ω ↦ (partialSups (fun l ω ↦
      |MeasureTheory.martingaleTransform H X (s + l) ω -
        MeasureTheory.martingaleTransform H X s ω|)
      (m - s) ω) ^ p) μ := by
  let H' : ℕ → Ω → ℝ := fun k ω ↦ if k = 0 then 0 else H (s + k) ω
  have hY : Martingale (fun l ω ↦ X (s + l) ω - X s ω) (ℱ.shiftFrom s) μ := by
    simpa only [Measure.restrict_univ] using hX.shifted_sub_restrict s MeasurableSet.univ
  have hH' : ∀ l, StronglyMeasurable[(ℱ.shiftFrom s) l] (H' (l + 1)) := fun l ↦ by
    change StronglyMeasurable[ℱ (s + l)] (H (s + (l + 1)))
    rw [show s + (l + 1) = (s + l) + 1 by omega]; exact hH (s + l)
  have hbdd' : ∀ l, ∀ᵐ ω ∂μ, |H' (l + 1) ω| ≤ 1 := fun l ↦ by
    simpa only [H', Nat.succ_ne_zero, ↓reduceIte, show s + (l + 1) = (s + l) + 1 by omega] using
      hbdd (s + l)
  have hint := hY.integrable_partialSups_martingaleTransform_rpow hH' hbdd' hp0 hp1 (m - s)
  simpa only [H', partialSups_shifted_transform_eq] using hint

/-- Set-integral post-time-$s$ fractional $L^p$ ($0 < p < 1$) maximal inequality on any
$\mathcal{F}_s$-measurable event $A$:
$\int_A (\max_{0 \le l \le m - s} |V_{s+l} - V_s|)^p \, d\mu \le
K_p \, \mu(A)^{1 - p} (\int_A |X_m - X_s| \, d\mu)^p$. -/
theorem Martingale.setIntegral_partialSups_sub_martingaleTransform_rpow_le
    {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ μ) {H : ℕ → Ω → ℝ}
    (hH : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1)))
    (hbdd : ∀ k, ∀ᵐ ω ∂μ, |H (k + 1) ω| ≤ 1)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {s m : ℕ} (hst : s ≤ m)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫ ω in A, (partialSups (fun l ω ↦
        |MeasureTheory.martingaleTransform H X (s + l) ω -
          MeasureTheory.martingaleTransform H X s ω|)
        (m - s) ω) ^ p ∂μ ≤
      burkholderWeakMomentConst p * (μ.real A) ^ (1 - p) *
        (∫ ω in A, |X m ω - X s ω| ∂μ) ^ p := by
  let H' : ℕ → Ω → ℝ := fun k ω ↦ if k = 0 then 0 else H (s + k) ω
  have hY := hX.shifted_sub_restrict s hA
  have hH' : ∀ l, StronglyMeasurable[(ℱ.shiftFrom s) l] (H' (l + 1)) := fun l ↦ by
    change StronglyMeasurable[ℱ (s + l)] (H (s + (l + 1)))
    rw [show s + (l + 1) = (s + l) + 1 by omega]; exact hH (s + l)
  have hbdd' : ∀ l, ∀ᵐ ω ∂(μ.restrict A), |H' (l + 1) ω| ≤ 1 := fun l ↦
    ae_restrict_of_ae (by
      simpa only [H', Nat.succ_ne_zero, ↓reduceIte, show s + (l + 1) = (s + l) + 1 by omega] using
        hbdd (s + l))
  have hbound := hY.integral_partialSups_martingaleTransform_rpow_le hH' hbdd' hp0 hp1 (m - s)
  have hmeas_univ : (μ.restrict A).real Set.univ = μ.real A := by simp [Measure.real_def]
  simpa only [H', partialSups_shifted_transform_eq, hmeas_univ, Nat.add_sub_of_le hst] using hbound

/-- **Conditional fractional $L^p$ ($0 < p < 1$) post-time-$s$ maximal inequality** on arbitrary
filtrations (without any atomic or finite-partition assumption):
$\mathbb{E}_\mu[(\max_{0 \le l \le m - s} |V_{s+l} - V_s|)^p \mid \mathcal{F}_s] \le
\frac{2^p}{1 - p} (\mathbb{E}_\mu[|X_m - X_s| \mid \mathcal{F}_s])^p$ $\mu$-almost everywhere. -/
theorem Martingale.condExp_partialSups_sub_martingaleTransform_rpow_le
    {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ μ) {H : ℕ → Ω → ℝ}
    (hH : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1)))
    (hbdd : ∀ k, ∀ᵐ ω ∂μ, |H (k + 1) ω| ≤ 1)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {s m : ℕ} (hst : s ≤ m) :
    μ[fun ω ↦ (partialSups (fun l ω ↦
        |MeasureTheory.martingaleTransform H X (s + l) ω -
          MeasureTheory.martingaleTransform H X s ω|)
        (m - s) ω) ^ p | ℱ s] ≤ᵐ[μ]
      fun ω ↦ burkholderWeakMomentConst p *
        (μ[fun ω' ↦ |X m ω' - X s ω'| | ℱ s] ω) ^ p := by
  let W : Ω → ℝ := fun ω ↦ (partialSups (fun l ω' ↦
    |MeasureTheory.martingaleTransform H X (s + l) ω' -
      MeasureTheory.martingaleTransform H X s ω'|)
    (m - s) ω) ^ p
  let D : Ω → ℝ := fun ω ↦ |X m ω - X s ω|
  let g : Ω → ℝ := μ[D | ℱ s]
  let h : Ω → ℝ := μ[W | ℱ s]
  let C : ℝ := burkholderWeakMomentConst p
  have hC_pos : 0 < C := burkholderWeakMomentConst_pos hp1
  have hW_int : Integrable W μ :=
    hX.integrable_partialSups_sub_martingaleTransform_rpow hH hbdd hp0 hp1 s m
  have hD_int : Integrable D μ := ((hX.integrable m).sub (hX.integrable s)).norm
  have hg_nn : 0 ≤ᵐ[μ] g := condExp_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
  have hslice_null : ∀ q : ℚ × ℚ,
      ∀ᵐ ω ∂μ, (0 ≤ (q.1 : ℝ) ∧ C * (q.1 : ℝ) ^ p < (q.2 : ℝ)) →
        ¬ (g ω ≤ (q.1 : ℝ) ∧ (q.2 : ℝ) ≤ h ω) := by
    rintro ⟨b, c⟩
    by_cases hbc : 0 ≤ (b : ℝ) ∧ C * (b : ℝ) ^ p < (c : ℝ)
    · obtain ⟨hb_nn, hcb⟩ := hbc
      let A : Set Ω := {ω | g ω ≤ (b : ℝ)} ∩ {ω | (c : ℝ) ≤ h ω}
      have hA_Fs : MeasurableSet[ℱ s] A :=
        (measurableSet_le stronglyMeasurable_condExp.measurable measurable_const).inter
          (measurableSet_le measurable_const stronglyMeasurable_condExp.measurable)
      have hA_m0 : MeasurableSet A := ℱ.le s A hA_Fs
      have hμA_zero : μ A = 0 := by
        by_contra hμA_ne
        have hμA_pos : 0 < μ.real A := ENNReal.toReal_pos hμA_ne (measure_ne_top μ A)
        have hc_le : (c : ℝ) * μ.real A ≤ ∫ ω in A, W ω ∂μ := by
          rw [← setIntegral_condExp (ℱ.le s) hW_int hA_Fs]
          calc (c : ℝ) * μ.real A = ∫ _ in A, (c : ℝ) ∂μ := by
                rw [setIntegral_const, smul_eq_mul, mul_comm]
            _ ≤ ∫ ω in A, h ω ∂μ := setIntegral_mono_on
                (integrableOn_const (hs := measure_ne_top μ A))
                integrable_condExp.integrableOn hA_m0 fun ω hω ↦ hω.2
        have hD_nn : 0 ≤ ∫ ω in A, D ω ∂μ := setIntegral_nonneg hA_m0 fun _ _ ↦ abs_nonneg _
        have hD_le : ∫ ω in A, D ω ∂μ ≤ (b : ℝ) * μ.real A := by
          rw [← setIntegral_condExp (ℱ.le s) hD_int hA_Fs]
          calc ∫ ω in A, g ω ∂μ ≤ ∫ _ in A, (b : ℝ) ∂μ := setIntegral_mono_on
                integrable_condExp.integrableOn
                (integrableOn_const (hs := measure_ne_top μ A)) hA_m0 fun ω hω ↦ hω.1
            _ = (b : ℝ) * μ.real A := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        have hset := hX.setIntegral_partialSups_sub_martingaleTransform_rpow_le hH hbdd
          hp0 hp1 hst hA_Fs
        have hrhs_le : C * (μ.real A) ^ (1 - p) * (∫ ω in A, D ω ∂μ) ^ p ≤
            C * (b : ℝ) ^ p * μ.real A := by
          calc C * (μ.real A) ^ (1 - p) * (∫ ω in A, D ω ∂μ) ^ p
              ≤ C * (μ.real A) ^ (1 - p) * ((b : ℝ) * μ.real A) ^ p := by gcongr
            _ = C * (b : ℝ) ^ p * ((μ.real A) ^ (1 - p) * (μ.real A) ^ p) := by
                rw [Real.mul_rpow hb_nn hμA_pos.le]; ring
            _ = C * (b : ℝ) ^ p * μ.real A := by
                rw [← Real.rpow_add hμA_pos, show (1 - p) + p = (1 : ℝ) by ring, Real.rpow_one]
        exact not_lt_of_ge (hc_le.trans (hset.trans hrhs_le)) (mul_lt_mul_of_pos_right hcb hμA_pos)
      filter_upwards [compl_mem_ae_iff.mpr hμA_zero] with ω hω _ hmem using hω hmem
    · exact ae_of_all _ fun _ h ↦ (hbc h).elim
  filter_upwards [hg_nn, ae_all_iff.mpr hslice_null] with ω hgω hq
  change h ω ≤ C * (g ω) ^ p
  by_contra hgt; push Not at hgt
  obtain ⟨c, hc_lo, hc_hi⟩ := exists_rat_btwn hgt
  have hopen : IsOpen {x : ℝ | C * x ^ p < (c : ℝ)} :=
    isOpen_lt (continuous_const.mul (Real.continuous_rpow_const hp0.le)) continuous_const
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen (g ω) hc_lo
  obtain ⟨b, hb_lo, hb_hi⟩ := exists_rat_btwn (lt_add_of_pos_right (g ω) hδ_pos)
  have hb_dist : dist (b : ℝ) (g ω) < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hb_lo)]; linarith
  exact hq (b, c) ⟨le_trans hgω hb_lo.le, hball hb_dist⟩ ⟨hb_lo.le, hc_hi.le⟩

/-- Consequence of `Martingale.condExp_partialSups_sub_martingaleTransform_rpow_le` absorbing the
initial term $|X_s| \le \mathbb{E}_\mu[|X_m| \mid \mathcal{F}_s]$ via submartingale monotonicity:
$\mathbb{E}_\mu[(\max_{0 \le l \le m - s} |V_{s+l} - V_s|)^p \mid \mathcal{F}_s] \le
2^p K_p (\mathbb{E}_\mu[|X_m| \mid \mathcal{F}_s])^p$ $\mu$-almost everywhere. -/
theorem Martingale.condExp_partialSups_sub_martingaleTransform_rpow_le_two_mul
    {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ μ) {H : ℕ → Ω → ℝ}
    (hH : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1)))
    (hbdd : ∀ k, ∀ᵐ ω ∂μ, |H (k + 1) ω| ≤ 1)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {s m : ℕ} (hst : s ≤ m) :
    μ[fun ω ↦ (partialSups (fun l ω ↦
        |MeasureTheory.martingaleTransform H X (s + l) ω -
          MeasureTheory.martingaleTransform H X s ω|)
        (m - s) ω) ^ p | ℱ s] ≤ᵐ[μ]
      fun ω ↦ 2 ^ p * burkholderWeakMomentConst p *
        (μ[fun ω' ↦ |X m ω'| | ℱ s] ω) ^ p := by
  have h1 := hX.condExp_partialSups_sub_martingaleTransform_rpow_le hH hbdd hp0 hp1 hst
  have hsub : (fun ω ↦ |X s ω|) ≤ᵐ[μ] μ[fun ω' ↦ |X m ω'| | ℱ s] := by
    simpa only [Real.norm_eq_abs] using hX.submartingale_norm.condExp_ae_ge hst
  have hxs_ce : μ[fun ω' ↦ |X s ω'| | ℱ s] =ᵐ[μ] fun ω ↦ |X s ω| :=
    (condExp_of_stronglyMeasurable (ℱ.le s) (hX.stronglyAdapted s).norm
      (hX.integrable s).norm).eventuallyEq
  have htri : μ[fun ω' ↦ |X m ω' - X s ω'| | ℱ s] ≤ᵐ[μ]
      μ[(fun ω' ↦ |X m ω'|) + (fun ω' ↦ |X s ω'|) | ℱ s] :=
    condExp_mono ((hX.integrable m).sub (hX.integrable s)).abs
      ((hX.integrable m).abs.add (hX.integrable s).abs) (ae_of_all _ fun _ ↦ abs_sub _ _)
  have hadd := condExp_add (hX.integrable m).abs (hX.integrable s).abs (ℱ s)
  have hg_nn : 0 ≤ᵐ[μ] μ[fun ω' ↦ |X m ω' - X s ω'| | ℱ s] :=
    condExp_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
  have hm_nn : 0 ≤ᵐ[μ] μ[fun ω' ↦ |X m ω'| | ℱ s] :=
    condExp_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
  have hC_pos := burkholderWeakMomentConst_pos hp1
  filter_upwards [h1, hsub, hxs_ce, htri, hadd, hg_nn, hm_nn] with ω h1ω hsubω hxsω htriω haddω
    hgω hmω
  have h2le : μ[fun ω' ↦ |X m ω' - X s ω'| | ℱ s] ω ≤ 2 * μ[fun ω' ↦ |X m ω'| | ℱ s] ω := by
    simp only [Pi.add_apply] at haddω; linarith
  calc μ[fun ω ↦ (partialSups (fun l ω ↦
          |MeasureTheory.martingaleTransform H X (s + l) ω -
            MeasureTheory.martingaleTransform H X s ω|)
          (m - s) ω) ^ p | ℱ s] ω
      ≤ burkholderWeakMomentConst p * (μ[fun ω' ↦ |X m ω' - X s ω'| | ℱ s] ω) ^ p := h1ω
    _ ≤ burkholderWeakMomentConst p * (2 * μ[fun ω' ↦ |X m ω'| | ℱ s] ω) ^ p := by gcongr
    _ = 2 ^ p * burkholderWeakMomentConst p * (μ[fun ω' ↦ |X m ω'| | ℱ s] ω) ^ p := by
        rw [Real.mul_rpow zero_le_two hmω]; ring

end ShiftedConditional

end ConditionalFractionalMoment

/-! ### Non-vacuity and sharpness witnesses on finite probability spaces -/

section Witnesses

/-- Non-vacuity witness on `Bool`: the one-step fair-coin walk with unit predictable multiplier
achieves strictly positive superlevel measure while satisfying Burkholder's weak-type $(1, 1)$
maximal bound. -/
theorem exists_martingale_partialSups_martingaleTransform_gt_pos :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (X H : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧
      Martingale X ℱ μ ∧
      (∀ k, StronglyMeasurable[ℱ k] (H (k + 1))) ∧
      (∀ k, ∀ᵐ ω ∂μ, |H (k + 1) ω| ≤ 1) ∧
      0 < μ.real {ω | (1 / 2 : ℝ) <
        partialSups (fun k ω ↦ |martingaleTransform H X k ω|) 1 ω} ∧
      (1 / 2 : ℝ) * μ.real {ω | (1 / 2 : ℝ) <
          partialSups (fun k ω ↦ |martingaleTransform H X k ω|) 1 ω} ≤
        2 * ∫ ω, |X 1 ω| ∂μ := by
  let μ := ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let H : ℕ → Bool → ℝ := fun _ _ ↦ 1
  have hmg : Martingale fairCoinWalk fairCoinFiltration μ := martingale_fairCoinWalk
  refine ⟨μ, fairCoinFiltration, fairCoinWalk, H, inferInstance, hmg,
    fun _ ↦ stronglyMeasurable_const, fun _ ↦ ae_of_all _ fun _ ↦ by simp [H], ?_,
    Martingale.mul_measureReal_partialSups_martingaleTransform_gt_le hmg
      (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ ae_of_all _ fun _ ↦ by simp [H]) 1
      (by norm_num)⟩
  have hval : ∀ b : Bool,
      partialSups (fun k ω ↦ |martingaleTransform H fairCoinWalk k ω|) 1 b = 1 := by
    intro b; rw [partialSups_pi_apply]
    have hs1 : partialSups (fun k ↦ |martingaleTransform H fairCoinWalk k b|) 1 =
        max (partialSups (fun k ↦ |martingaleTransform H fairCoinWalk k b|) 0)
          |martingaleTransform H fairCoinWalk 1 b| := by
      simpa only [Order.succ_eq_add_one, Nat.reduceAdd] using
        partialSups_succ (fun k ↦ |martingaleTransform H fairCoinWalk k b|) 0
    rw [hs1, partialSups_zero]
    cases b <;>
      simp only [H, martingaleTransform_succ, martingaleTransform_zero, fairCoinWalk_succ,
        fairCoinWalk_zero] <;> norm_num
  have hset : {b : Bool | (1 / 2 : ℝ) <
      partialSups (fun k ω ↦ |martingaleTransform H fairCoinWalk k ω|) 1 b} = Set.univ := by
    ext b; simp [hval b]; norm_num
  rw [hset, probReal_univ]; exact zero_lt_one

private def twoStepFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (Bool × Bool)) where
  seq
    | 0 => ⊥
    | 1 => MeasurableSpace.comap Prod.fst ⊤
    | _ + 2 => ⊤
  mono' := by
    intro i j hij
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;>
      first | exact le_rfl | exact bot_le | exact fun _ _ ↦ trivial | omega
  le' := fun _ _ _ ↦ MeasurableSet.of_discrete

/-- Strict optimality of Burkholder's constant `2`: for every real constant $C < 2$, there exist a
probability space on `Bool × Bool`, a filtration, a centered real martingale $X$ ($X_0 \equiv 0$),
a deterministic $\{-1, 1\}$-valued predictable multiplier $H$, and a threshold $t > 0$ such that
$C \int_\Omega |X_2| \, d\mu < t \, \mu(\{(H \bullet X)^*_2 > t\})$. -/
theorem exists_martingale_mul_measureReal_martingaleTransform_gt (C : ℝ) (hC : C < 2) :
    ∃ (μ : Measure (Bool × Bool))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Bool × Bool)))
      (X H : ℕ → Bool × Bool → ℝ) (t : ℝ),
      IsProbabilityMeasure μ ∧
      Martingale X ℱ μ ∧
      (∀ ω, X 0 ω = 0) ∧
      (∀ k, StronglyMeasurable[ℱ k] (H (k + 1))) ∧
      (∀ k ω₁ ω₂, H (k + 1) ω₁ = H (k + 1) ω₂) ∧
      (∀ k ω, |H (k + 1) ω| = 1) ∧
      0 < t ∧
      C * ∫ ω, |X 2 ω| ∂μ <
        t * μ.real {ω | t < partialSups (fun k ω ↦ |martingaleTransform H X k ω|) 2 ω} := by
  let η : ℝ := max (C / 2) 0
  have hη0 : 0 ≤ η := le_max_right _ _
  have hη1 : η < 1 := max_lt (by linarith) zero_lt_one
  let t : ℝ := (1 + η) / 2
  let δ : ℝ := (1 - η) / 4
  have ht_pos : 0 < t := by positivity
  have ht_lt_one : t < 1 := by dsimp only [t]; linarith
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have h1δ_pos : 0 < 1 - δ := by dsimp only [δ]; linarith
  let μ₁ := ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let μ₂ := ProbabilityTheory.bernoulliMeasure true false ⟨1 - δ, h1δ_pos.le, by linarith⟩
  let μ : Measure (Bool × Bool) := μ₁.prod μ₂
  let X : ℕ → Bool × Bool → ℝ
    | 0, _ => 0
    | 1, (b₁, _) => if b₁ then 1 / 2 else -(1 / 2)
    | _ + 2, (b₁, b₂) => (if b₁ then (1 : ℝ) else -1) * (if b₂ then 0 else (2 * δ)⁻¹)
  let H : ℕ → Bool × Bool → ℝ
    | 0, _ => 0
    | 1, _ => 1
    | _ + 2, _ => -1
  have hadp : StronglyAdapted twoStepFiltration X := by
    rintro (_ | _ | n)
    · exact stronglyMeasurable_const
    · change StronglyMeasurable[MeasurableSpace.comap Prod.fst ⊤]
        ((fun b₁ : Bool ↦ if b₁ then (1 / 2 : ℝ) else -(1 / 2)) ∘ Prod.fst)
      exact Measurable.stronglyMeasurable fun S _ ↦
        ⟨(fun b₁ : Bool ↦ if b₁ then (1 / 2 : ℝ) else -(1 / 2)) ⁻¹' S, trivial, rfl⟩
    · let : MeasurableSpace (Bool × Bool) := ⊤
      exact Measurable.stronglyMeasurable fun _ _ ↦ trivial
  have hint_all : ∀ n, Integrable (X n) μ := fun _ ↦ Integrable.of_finite
  have hsum_prod : ∀ f : Bool × Bool → ℝ, ∫ ω, f ω ∂μ =
      (1 / 2) * ((1 - δ) * f (true, true) + δ * f (true, false)) +
        (1 / 2) * ((1 - δ) * f (false, true) + δ * f (false, false)) := fun f ↦ by
    rw [show μ = μ₁.prod μ₂ from rfl, integral_prod _ Integrable.of_finite]
    simp only [μ₁, μ₂, ProbabilityTheory.integral_bernoulliMeasure]; ring
  have hmg : Martingale X twoStepFiltration μ := by
    have hset_eq : ∀ i j, i ≤ j → ∀ A : Set (Bool × Bool),
        MeasurableSet[twoStepFiltration i] A → ∫ ω in A, X i ω ∂μ = ∫ ω in A, X j ω ∂μ := by
      intro i j hij A hA
      rcases i with _ | _ | i
      · change MeasurableSet[(⊥ : MeasurableSpace (Bool × Bool))] A at hA
        rcases MeasurableSpace.measurableSet_bot_iff.mp hA with rfl | rfl
        · simp
        · simp only [Measure.restrict_univ, hsum_prod]
          rcases j with _ | _ | j
          · rfl
          · simp only [X, ↓reduceIte, Bool.false_eq_true]; ring
          · simp only [X, ↓reduceIte, Bool.false_eq_true]; field_simp [hδ_pos.ne']; ring
      · rcases j with _ | _ | j
        · omega
        · rfl
        · obtain ⟨B, _, rfl⟩ := hA
          rw [← integral_indicator MeasurableSet.of_discrete,
            ← integral_indicator MeasurableSet.of_discrete, hsum_prod, hsum_prod]
          by_cases hbt : true ∈ B <;> by_cases hbf : false ∈ B <;>
            simp [X, hbt, hbf] <;> field_simp [hδ_pos.ne'] <;> ring
      · rcases j with _ | _ | j <;> first | omega | rfl
    have hsub := submartingale_of_setIntegral_le hadp hint_all fun i j hij A hA ↦
      (hset_eq i j hij A hA).le
    have hneg : Submartingale (-X) twoStepFiltration μ :=
      submartingale_of_setIntegral_le hadp.neg (fun n ↦ (hint_all n).neg) fun i j hij A hA ↦ by
        simp only [Pi.neg_apply, integral_neg, neg_le_neg_iff]; exact (hset_eq i j hij A hA).symm.le
    exact martingale_iff.mpr ⟨by simpa only [neg_neg] using hneg.neg, hsub⟩
  refine ⟨μ, twoStepFiltration, X, H, t, inferInstance, hmg, fun _ ↦ rfl,
    by rintro (_ | k) <;> exact stronglyMeasurable_const,
    by rintro (_ | k) _ _ <;> rfl,
    by rintro (_ | k) ω <;> simp [H], ht_pos, ?_⟩
  have hint_X2 : ∫ ω, |X 2 ω| ∂μ = 1 / 2 := by
    rw [hsum_prod]
    have h2δ_pos : 0 < (2 * δ)⁻¹ := inv_pos.mpr (by positivity)
    simp only [X, ↓reduceIte, Bool.false_eq_true, mul_zero, abs_zero, one_mul, neg_one_mul,
      abs_neg, abs_of_pos h2δ_pos]
    field_simp [hδ_pos.ne']; ring
  have hsub_event : Set.univ ×ˢ ({true} : Set Bool) ⊆
      {ω | t < partialSups (fun k ω ↦ |martingaleTransform H X k ω|) 2 ω} := by
    rintro ⟨b₁, b₂⟩ ⟨_, hb₂⟩
    rw [Set.mem_singleton_iff] at hb₂; subst hb₂
    have hv2 : |martingaleTransform H X 2 (b₁, true)| = 1 := by
      cases b₁ <;> simp only [martingaleTransform_succ, martingaleTransform_zero, H, X] <;> norm_num
    have hle_sup : |martingaleTransform H X 2 (b₁, true)| ≤
        partialSups (fun k ω ↦ |martingaleTransform H X k ω|) 2 (b₁, true) := by
      rw [partialSups_pi_apply]
      exact le_partialSups (fun k ↦ |martingaleTransform H X k (b₁, true)|) 2
    exact ht_lt_one.trans_le (hv2 ▸ hle_sup)
  have hmeas_prod : μ.real (Set.univ ×ˢ ({true} : Set Bool)) = 1 - δ := by
    rw [← integral_indicator_one MeasurableSet.of_discrete, hsum_prod]
    simp only [Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, Bool.false_eq_true, and_true,
      and_false, not_false_eq_true, Set.indicator_of_mem, Set.indicator_of_notMem, Pi.one_apply]
    ring
  have hmeas_ge : 1 - δ ≤
      μ.real {ω | t < partialSups (fun k ω ↦ |martingaleTransform H X k ω|) 2 ω} :=
    hmeas_prod ▸ measureReal_mono hsub_event (measure_ne_top μ _)
  have hstrict : C * (1 / 2) < t * (1 - δ) := by
    have hC_le : C * (1 / 2) ≤ η := by
      rw [show C * (1 / 2) = C / 2 by ring]; exact le_max_left _ _
    have hid : t * (1 - δ) - η = (1 - η) * (3 - η) / 8 := by dsimp only [t, δ]; ring
    have hpos : 0 < (1 - η) * (3 - η) / 8 := by nlinarith
    linarith
  rw [hint_X2]
  exact hstrict.trans_le (mul_le_mul_of_nonneg_left hmeas_ge ht_pos.le)

/-- Necessity of the martingale property: on `Bool`, the adapted integrable non-martingale
$X_0 = X_2 = 0$, $X_1 = 1$ with unit multiplier $H \equiv 1$ satisfies $\int |X_2| \, d\mu = 0$
while $(H \bullet X)^*_2 = 1$, refuting Burkholder's weak-type $(1, 1)$ bound for every $C$. -/
theorem exists_adapted_not_martingale_martingaleTransform_not_le :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (X H : ℕ → Bool → ℝ) (t : ℝ),
      IsProbabilityMeasure μ ∧
      StronglyAdapted ℱ X ∧
      (∀ n, Integrable (X n) μ) ∧
      (∀ ω, X 0 ω = 0) ∧
      ¬ Martingale X ℱ μ ∧
      (∀ n ω, H n ω = 1) ∧
      (∀ k, StronglyMeasurable[ℱ k] (H (k + 1))) ∧
      (∀ k ω, |H (k + 1) ω| ≤ 1) ∧
      0 < t ∧
      ∀ C : ℝ, C * ∫ ω, |X 2 ω| ∂μ <
        t * μ.real {ω | t < partialSups (fun k ω ↦ |martingaleTransform H X k ω|) 2 ω} := by
  let μ := ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let X : ℕ → Bool → ℝ := fun n _ ↦ if n = 1 then 1 else 0
  let H : ℕ → Bool → ℝ := fun _ _ ↦ 1
  refine ⟨μ, fairCoinFiltration, X, H, 1 / 2, inferInstance, fun _ ↦ stronglyMeasurable_const,
    fun _ ↦ Integrable.of_finite, fun _ ↦ rfl, ?_, fun _ _ ↦ rfl,
    fun _ ↦ stronglyMeasurable_const, fun _ _ ↦ by simp [H], by norm_num, ?_⟩
  · intro hmg
    have heq := hmg.setIntegral_eq (Nat.zero_le 1) (s := Set.univ) MeasurableSet.univ
    have h1 : ∫ b, X 1 b ∂μ = 1 := by
      rw [ProbabilityTheory.integral_bernoulliMeasure]; norm_num [X]
    rw [Measure.restrict_univ, show ∫ b, X 0 b ∂μ = 0 by simp [X], h1] at heq
    exact one_ne_zero heq.symm
  · intro C
    have hsup : ∀ b : Bool,
        partialSups (fun k ω ↦ |martingaleTransform H X k ω|) 2 b = 1 := by
      intro b; rw [partialSups_pi_apply]
      have hs2 : partialSups (fun k ↦ |martingaleTransform H X k b|) 2 =
          max (partialSups (fun k ↦ |martingaleTransform H X k b|) 1)
            |martingaleTransform H X 2 b| := by
        simpa only [Order.succ_eq_add_one, Nat.reduceAdd] using
          partialSups_succ (fun k ↦ |martingaleTransform H X k b|) 1
      have hs1 : partialSups (fun k ↦ |martingaleTransform H X k b|) 1 =
          max (partialSups (fun k ↦ |martingaleTransform H X k b|) 0)
            |martingaleTransform H X 1 b| := by
        simpa only [Order.succ_eq_add_one, Nat.reduceAdd] using
          partialSups_succ (fun k ↦ |martingaleTransform H X k b|) 0
      rw [hs2, hs1, partialSups_zero]
      simp only [H, X, martingaleTransform_succ, martingaleTransform_zero]; norm_num
    have hset : {b : Bool | (1 / 2 : ℝ) <
        partialSups (fun k ω ↦ |martingaleTransform H X k ω|) 2 b} = Set.univ := by
      ext b; simp [hsup b]; norm_num
    rw [show ∫ ω, |X 2 ω| ∂μ = 0 by simp [X], mul_zero, hset, probReal_univ]; norm_num

end Witnesses

end MeasureTheory

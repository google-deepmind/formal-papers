module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Ziggurat Partitions of the Standard Normal Density

This module formalizes $Z$-layer Ziggurat partitions of the unnormalized standard normal envelope
$\phi_0(x) = \exp(-x^2 / 2)$ on $[0, \infty)$ and establishes their constructive existence for all
layer counts $Z \ge 2$:

* `ProbabilityTheory.ZigguratPartition Z`: structure encoding horizontal abscissas
  $0 = x_0 < x_1 < \dots < x_Z$, ordinates $1 = y_0 > y_1 > \dots > y_{Z-1} > y_Z = 0$ with
  $y_z = \exp(-x_z^2 / 2)$ for $z < Z$, equal upper strip areas $x_{z+1}(y_z - y_{z+1}) = A$,
  base rectangle area $x_Z y_{Z-1} = A$, and tail integral
  $\int_{x_{Z-1}}^\infty e^{-x^2/2}\,\mathrm{d}x = (x_Z - x_{Z-1}) y_{Z-1}$.
* `ProbabilityTheory.ZigguratPartition.strictAnti_yGrid`,
  `ProbabilityTheory.ZigguratPartition.layerArea_eq_base`,
  `ProbabilityTheory.ZigguratPartition.tail_integral_eq`, and
  `ProbabilityTheory.ZigguratPartition.strip_area_eq`: monotonicity and equal-area laws.
* `ProbabilityTheory.exists_zigguratPartition`: constructive analytic existence of a
  `ProbabilityTheory.ZigguratPartition Z` for every integer $Z \ge 2$ via backward recurrence and
  the Intermediate Value Theorem.

## Main declarations

* `ProbabilityTheory.ZigguratPartition`
* `ProbabilityTheory.ZigguratPartition.xGrid_nonneg`,
  `ProbabilityTheory.ZigguratPartition.xGrid_pos_of_pos`,
  `ProbabilityTheory.ZigguratPartition.xGrid_succ_pos`,
  `ProbabilityTheory.ZigguratPartition.yGrid_zero`,
  `ProbabilityTheory.ZigguratPartition.yGrid_pos`,
  `ProbabilityTheory.ZigguratPartition.strictAnti_yGrid`,
  `ProbabilityTheory.ZigguratPartition.antitoneOn_yGrid`,
  `ProbabilityTheory.ZigguratPartition.layerArea_eq_base`,
  `ProbabilityTheory.ZigguratPartition.tail_integral_eq`,
  `ProbabilityTheory.ZigguratPartition.strip_area_eq`
* `ProbabilityTheory.exists_zigguratPartition`

## References

* Emil Løvbak, Frédéric Blondeel, Adam Lee, Lander Vanroye, Andreas Van Barel, et al.,
  *Reversible random number generation for adjoint Monte Carlo simulation of the heat equation*,
  arXiv:2302.02778 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace ProbabilityTheory

section ZigguratPartitionSection

/-- A $Z$-layer Ziggurat partition of the standard normal density envelope $\phi_0(x) =
\exp(-x^2 / 2)$ on $[0, \infty)$, consisting of horizontal grid abscissas
$0 = x_0 < x_1 < \dots < x_Z$, ordinates $1 = y_0 > y_1 > \dots > y_{Z-1} > y_Z = 0$ with
$y_z = \exp(-x_z^2 / 2)$ for $z < Z$, and equal layer area $A > 0$. -/
@[ext]
structure ZigguratPartition (Z : ℕ) where
  /-- Layer count lower bound $Z \ge 2$. -/
  two_le : 2 ≤ Z
  /-- Strictly increasing horizontal grid abscissas $0 = x_0 < x_1 < \dots < x_Z$. -/
  xGrid : Fin (Z + 1) → ℝ
  /-- Strictly decreasing vertical grid ordinates $1 = y_0 > y_1 > \dots > y_Z = 0$. -/
  yGrid : Fin (Z + 1) → ℝ
  /-- Common area $A > 0$ of each horizontal strip and base rectangle + tail region. -/
  layerArea : ℝ
  layerArea_pos : 0 < layerArea
  xGrid_zero : xGrid 0 = 0
  strictMono_xGrid : StrictMono xGrid
  yGrid_eq_exp : ∀ z : Fin Z, yGrid z.castSucc = Real.exp (-(xGrid z.castSucc) ^ 2 / 2)
  yGrid_last : yGrid (Fin.last Z) = 0
  upper_area_eq : ∀ z : Fin (Z - 1),
    xGrid ⟨z.val + 1, by omega⟩ * (yGrid ⟨z.val, by omega⟩ - yGrid ⟨z.val + 1, by omega⟩) =
      layerArea
  base_area_eq :
    xGrid (Fin.last Z) * yGrid ⟨Z - 1, by omega⟩ = layerArea
  tail_area_eq :
    ∫ x in Set.Ioi (xGrid ⟨Z - 1, by omega⟩), Real.exp (-x ^ 2 / 2) =
      (xGrid (Fin.last Z) - xGrid ⟨Z - 1, by omega⟩) * yGrid ⟨Z - 1, by omega⟩

namespace ZigguratPartition

/-- All Ziggurat grid abscissas are nonnegative: $0 \le x_i$ for all $i \in \mathrm{Fin}(Z + 1)$. -/
theorem xGrid_nonneg {Z : ℕ} (P : ZigguratPartition Z) (i : Fin (Z + 1)) :
    0 ≤ P.xGrid i := by
  simpa only [P.xGrid_zero] using P.strictMono_xGrid.monotone (Fin.zero_le i)

/-- Every positive-index Ziggurat grid abscissa is strictly positive: $0 < x_i$ for $i > 0$. -/
theorem xGrid_pos_of_pos {Z : ℕ} (P : ZigguratPartition Z) {i : Fin (Z + 1)} (hi : 0 < i) :
    0 < P.xGrid i := by
  simpa only [P.xGrid_zero] using P.strictMono_xGrid hi

/-- Every successor Ziggurat grid abscissa $x_{z+1}$ ($z \in \mathrm{Fin}\,Z$) is strictly
positive. -/
theorem xGrid_succ_pos {Z : ℕ} (P : ZigguratPartition Z) (z : Fin Z) :
    0 < P.xGrid z.succ :=
  P.xGrid_pos_of_pos (Fin.succ_pos z)

/-- The top Ziggurat ordinate equals $1$: $y_0 = \exp(-0^2 / 2) = 1$. -/
@[simp, grind =]
theorem yGrid_zero {Z : ℕ} (P : ZigguratPartition Z) : P.yGrid 0 = 1 := by
  have hZ : 0 < Z := Nat.zero_lt_of_lt P.two_le
  have h0 : (0 : Fin (Z + 1)) = (⟨0, hZ⟩ : Fin Z).castSucc := rfl
  rw [h0, P.yGrid_eq_exp ⟨0, hZ⟩,
    show P.xGrid (⟨0, hZ⟩ : Fin Z).castSucc = 0 from P.xGrid_zero]
  norm_num

/-- Every Ziggurat ordinate $y_z$ ($z \in \mathrm{Fin}\,Z$) is strictly positive. -/
theorem yGrid_pos {Z : ℕ} (P : ZigguratPartition Z) (z : Fin Z) :
    0 < P.yGrid z.castSucc := by
  rw [P.yGrid_eq_exp z]; exact Real.exp_pos _

/-- The Ziggurat ordinates $y_0 > y_1 > \dots > y_Z = 0$ are strictly decreasing on
$\mathrm{Fin}(Z + 1)$. -/
theorem strictAnti_yGrid {Z : ℕ} (P : ZigguratPartition Z) : StrictAnti P.yGrid := by
  intro i j hij
  have hiZ : i.val < Z := Nat.lt_of_lt_of_le hij (Fin.is_le j)
  have hxij : P.xGrid i < P.xGrid j := P.strictMono_xGrid hij
  rw [show i = (⟨i.val, hiZ⟩ : Fin Z).castSucc from rfl, P.yGrid_eq_exp ⟨i.val, hiZ⟩]
  by_cases hjZ : j.val < Z
  · rw [show j = (⟨j.val, hjZ⟩ : Fin Z).castSucc from rfl, P.yGrid_eq_exp ⟨j.val, hjZ⟩,
      Real.exp_lt_exp]
    have hsq : (P.xGrid (⟨i.val, hiZ⟩ : Fin Z).castSucc) ^ 2 <
        (P.xGrid (⟨j.val, hjZ⟩ : Fin Z).castSucc) ^ 2 := by
      rw [sq_lt_sq, abs_of_nonneg (P.xGrid_nonneg _), abs_of_nonneg (P.xGrid_nonneg _)]
      exact hxij
    exact div_lt_div_of_pos_right (neg_lt_neg hsq) two_pos
  · have hjle : j.val ≤ Z := Fin.is_le j
    rw [show j = Fin.last Z from Fin.ext (by simp [Fin.last]; omega), P.yGrid_last]
    exact Real.exp_pos _

/-- The Ziggurat ordinates are antitone on `Set.univ`. -/
theorem antitoneOn_yGrid {Z : ℕ} (P : ZigguratPartition Z) :
    AntitoneOn P.yGrid Set.univ :=
  P.strictAnti_yGrid.antitone.antitoneOn Set.univ

/-- The common layer area equals the base rectangle area $x_Z y_{Z-1}$. -/
theorem layerArea_eq_base {Z : ℕ} (P : ZigguratPartition Z) :
    P.layerArea =
      P.xGrid (Fin.last Z) *
        P.yGrid ⟨Z - 1, Nat.lt_succ_of_lt (Nat.sub_lt (Nat.zero_lt_of_lt P.two_le) zero_lt_one)⟩ :=
  P.base_area_eq.symm

/-- Tail integral identity $\int_{x_{Z-1}}^\infty e^{-x^2/2}\,\mathrm{d}x =
A - x_{Z-1} y_{Z-1}$. -/
theorem tail_integral_eq {Z : ℕ} (P : ZigguratPartition Z) :
    ∫ x in Set.Ioi
        (P.xGrid ⟨Z - 1, Nat.lt_succ_of_lt (Nat.sub_lt (Nat.zero_lt_of_lt P.two_le) zero_lt_one)⟩),
      Real.exp (-x ^ 2 / 2) =
      P.layerArea -
        P.xGrid ⟨Z - 1, Nat.lt_succ_of_lt (Nat.sub_lt (Nat.zero_lt_of_lt P.two_le) zero_lt_one)⟩ *
          P.yGrid
            ⟨Z - 1, Nat.lt_succ_of_lt (Nat.sub_lt (Nat.zero_lt_of_lt P.two_le) zero_lt_one)⟩ := by
  rw [P.tail_area_eq, sub_mul, P.base_area_eq]

/-- Unified strip area identity $x_{z+1}(y_z - y_{z+1}) = A$ for every $z \in \mathrm{Fin}\,Z$. -/
theorem strip_area_eq {Z : ℕ} (P : ZigguratPartition Z) (z : Fin Z) :
    P.xGrid z.succ * (P.yGrid z.castSucc - P.yGrid z.succ) = P.layerArea := by
  by_cases hz : z.val + 1 < Z
  · exact P.upper_area_eq ⟨z.val, Nat.lt_sub_of_add_lt hz⟩
  · have hz_last : z.val = Z - 1 := by omega
    rw [show z.succ = Fin.last Z from Fin.ext (by simp [Fin.succ, Fin.last, hz_last]; omega),
      show z.castSucc =
        ⟨Z - 1, Nat.lt_succ_of_lt (Nat.sub_lt (Nat.zero_lt_of_lt P.two_le) zero_lt_one)⟩
        from Fin.ext (by simp [hz_last]),
      P.yGrid_last, sub_zero, P.base_area_eq]

end ZigguratPartition

private noncomputable def zigguratTailArea (r : ℝ) : ℝ :=
  r * Real.exp (-r ^ 2 / 2) + ∫ x in Set.Ioi r, Real.exp (-x ^ 2 / 2)

private lemma zigguratTailArea_eq_gaussianQ (r : ℝ) :
    zigguratTailArea r =
      r * Real.exp (-r ^ 2 / 2) + Real.sqrt (2 * Real.pi) * gaussianQ r := by
  rw [zigguratTailArea, gaussianQ_def]
  have hne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hne]

private lemma continuous_zigguratTailArea : Continuous zigguratTailArea := by
  rw [funext zigguratTailArea_eq_gaussianQ]
  exact (continuous_id.mul (by fun_prop)).add (continuous_const.mul continuous_gaussianQ)

private lemma zigguratTailArea_pos {r : ℝ} (hr : 0 ≤ r) : 0 < zigguratTailArea r := by
  rw [zigguratTailArea_eq_gaussianQ]
  exact add_pos_of_nonneg_of_pos (mul_nonneg hr (Real.exp_nonneg _))
    (mul_pos (Real.sqrt_pos.mpr (by positivity)) (gaussianQ_pos r))

private lemma zigguratTailArea_zero_gt_one : 1 < zigguratTailArea 0 := by
  rw [zigguratTailArea_eq_gaussianQ, zero_mul, zero_add, gaussianQ_zero]
  have hsqrt : 2 < Real.sqrt (2 * Real.pi) :=
    (Real.lt_sqrt (by norm_num)).mpr (by linarith [Real.pi_gt_three])
  linarith

private lemma zigguratTailArea_le_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    zigguratTailArea r ≤ (r + 2) * Real.exp (-r ^ 2 / 2) := by
  rw [zigguratTailArea_eq_gaussianQ]
  have hq := gaussianQ_le_half_mul_exp_neg_sq_div_two hr
  have hsqrt : Real.sqrt (2 * Real.pi) < 4 :=
    (Real.sqrt_lt' (by positivity)).mpr (by linarith [Real.pi_lt_four])
  have hmul : Real.sqrt (2 * Real.pi) * gaussianQ r ≤ 4 * (1 / 2 * Real.exp (-r ^ 2 / 2)) :=
    mul_le_mul hsqrt.le hq (gaussianQ_nonneg r) (by norm_num)
  linarith

private lemma strictAntiOn_zigguratTailArea :
    StrictAntiOn zigguratTailArea (Set.Ici (0 : ℝ)) := by
  intro a ha b hb hab
  rw [zigguratTailArea_eq_gaussianQ, zigguratTailArea_eq_gaussianQ]
  have hne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hdiff_q : Real.sqrt (2 * Real.pi) * gaussianQ a - Real.sqrt (2 * Real.pi) * gaussianQ b =
      (∫ u in (0 : ℝ)..b, Real.exp (-u ^ 2 / 2)) -
        (∫ u in (0 : ℝ)..a, Real.exp (-u ^ 2 / 2)) := by
    rw [gaussianQ_eq_half_sub_intervalIntegral a, gaussianQ_eq_half_sub_intervalIntegral b]
    field_simp [hne]; ring
  have hint_cont : Continuous fun u : ℝ ↦ Real.exp (-u ^ 2 / 2) := by fun_prop
  have hint_sub : (∫ u in (0 : ℝ)..b, Real.exp (-u ^ 2 / 2)) -
      (∫ u in (0 : ℝ)..a, Real.exp (-u ^ 2 / 2)) =
      ∫ u in a..b, Real.exp (-u ^ 2 / 2) :=
    intervalIntegral.integral_interval_sub_left
      (hint_cont.intervalIntegrable 0 b) (hint_cont.intervalIntegrable 0 a)
  have ha0 : 0 ≤ a := ha
  have hint_pos : 0 < ∫ u in a..b, (Real.exp (-u ^ 2 / 2) - Real.exp (-b ^ 2 / 2)) := by
    refine intervalIntegral.integral_pos hab (by fun_prop) (fun u hu ↦ ?_) ⟨a, ⟨le_rfl, hab.le⟩, ?_⟩
    · have hsq : u ^ 2 ≤ b ^ 2 := sq_le_sq' (by linarith [hu.1]) hu.2
      linarith [Real.exp_le_exp.mpr (by linarith : -b ^ 2 / 2 ≤ -u ^ 2 / 2)]
    · have hsq : a ^ 2 < b ^ 2 := by gcongr
      linarith [Real.exp_lt_exp.mpr (by linarith : -b ^ 2 / 2 < -a ^ 2 / 2)]
  have hint_eq : ∫ u in a..b, (Real.exp (-u ^ 2 / 2) - Real.exp (-b ^ 2 / 2)) =
      (∫ u in a..b, Real.exp (-u ^ 2 / 2)) - (b - a) * Real.exp (-b ^ 2 / 2) := by
    rw [intervalIntegral.integral_sub (hint_cont.intervalIntegrable a b)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
  have hsq_ab : a ^ 2 ≤ b ^ 2 := sq_le_sq' (by linarith) hab.le
  have hterm1 : 0 ≤ a * (Real.exp (-a ^ 2 / 2) - Real.exp (-b ^ 2 / 2)) :=
    mul_nonneg ha0 (by linarith [Real.exp_le_exp.mpr (by linarith : -b ^ 2 / 2 ≤ -a ^ 2 / 2)])
  linarith

private noncomputable def zigguratUV : ℕ → ℝ → ℝ × ℝ
  | 0, r => (r, Real.exp (-r ^ 2 / 2))
  | j + 1, r =>
    let prev := zigguratUV j r
    let v' := prev.2 + zigguratTailArea r / prev.1
    (Real.sqrt (-2 * Real.log v'), v')

private noncomputable def zigguratU (j : ℕ) (r : ℝ) : ℝ := (zigguratUV j r).1

private noncomputable def zigguratV (j : ℕ) (r : ℝ) : ℝ := (zigguratUV j r).2

private lemma zigguratU_zero (r : ℝ) : zigguratU 0 r = r := rfl

private lemma zigguratV_zero (r : ℝ) : zigguratV 0 r = Real.exp (-r ^ 2 / 2) := rfl

private lemma zigguratV_succ (j : ℕ) (r : ℝ) :
    zigguratV (j + 1) r = zigguratV j r + zigguratTailArea r / zigguratU j r := rfl

private lemma zigguratU_succ (j : ℕ) (r : ℝ) :
    zigguratU (j + 1) r = Real.sqrt (-2 * Real.log (zigguratV (j + 1) r)) := rfl

private lemma large_r_bound {Z : ℕ} (hZ : 2 ≤ Z) {r : ℝ} (hr : (2 * Z + 4 : ℝ) ≤ r) :
    (1 + (Z : ℝ) * (r + 2)) * Real.exp (-r ^ 2 / 2) < Real.exp (-1 / 2) := by
  have hZ2 : (2 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hmul : (Z + 2 : ℝ) * r ≤ (r / 2) * r :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hpoly : 1 + (Z : ℝ) * (r + 2) < r ^ 2 / 2 - 1 / 2 := by
    have h1 : (Z : ℝ) * (r + 2) = (Z + 2 : ℝ) * r + 2 * (Z : ℝ) - 2 * r := by ring
    have h2 : (r / 2) * r = r ^ 2 / 2 := by ring
    linarith
  have hexp_lt : 1 + (Z : ℝ) * (r + 2) < Real.exp (r ^ 2 / 2 - 1 / 2) :=
    lt_of_lt_of_le hpoly (by linarith [Real.add_one_le_exp (r ^ 2 / 2 - 1 / 2)])
  calc (1 + (Z : ℝ) * (r + 2)) * Real.exp (-r ^ 2 / 2)
      < Real.exp (r ^ 2 / 2 - 1 / 2) * Real.exp (-r ^ 2 / 2) :=
        mul_lt_mul_of_pos_right hexp_lt (Real.exp_pos _)
    _ = Real.exp (-1 / 2) := by rw [← Real.exp_add]; congr 1; ring

private lemma exists_zigguratUV_root (Z : ℕ) (hZ : 2 ≤ Z) :
    ∀ j : ℕ, j ≤ Z - 1 →
      ∃ r_j : ℝ, 0 ≤ r_j ∧ r_j < (2 * Z + 4 : ℝ) ∧
        (∀ r > r_j, 0 < zigguratU j r ∧ zigguratU j r ≤ r ∧
          zigguratV j r ∈ Set.Ioo (0 : ℝ) 1 ∧
          zigguratV j r = Real.exp (-(zigguratU j r) ^ 2 / 2)) ∧
        (∀ k ≤ j, ∀ r > r_j, 0 < zigguratU k r ∧
          zigguratV k r = Real.exp (-(zigguratU k r) ^ 2 / 2) ∧
          (k < j → zigguratU (k + 1) r < zigguratU k r ∧
            zigguratV (k + 1) r = zigguratV k r + zigguratTailArea r / zigguratU k r)) ∧
        ContinuousOn (zigguratU j) (Set.Ioi r_j) ∧ ContinuousOn (zigguratV j) (Set.Ioi r_j) ∧
        StrictMonoOn (zigguratU j) (Set.Ioi r_j) ∧ StrictAntiOn (zigguratV j) (Set.Ioi r_j) ∧
        (∀ r ≥ (2 * Z + 4 : ℝ), 1 ≤ zigguratU j r ∧
          zigguratV j r ≤ (1 + (j : ℝ) * (r + 2)) * Real.exp (-r ^ 2 / 2)) ∧
        (j = 0 → r_j = 0) ∧
        (∀ j', j = j' + 1 → 0 < r_j ∧ zigguratV j r_j = 1 ∧
          ContinuousAt (zigguratV j) r_j ∧ ContinuousAt (zigguratU j) r_j ∧
          ∀ k < j, 0 < zigguratU k r_j ∧
            zigguratV k r_j = Real.exp (-(zigguratU k r_j) ^ 2 / 2) ∧
            zigguratV (k + 1) r_j =
              zigguratV k r_j + zigguratTailArea r_j / zigguratU k r_j ∧
            (k + 1 < j → zigguratU (k + 1) r_j < zigguratU k r_j)) := by
  set R_big : ℝ := (2 * Z + 4 : ℝ)
  have hR_pos : 0 < R_big := by positivity
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨0, le_rfl, hR_pos,
      (fun r hr ↦ ⟨hr, le_rfl,
        ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith [sq_pos_of_pos hr])⟩, rfl⟩),
      (fun k hk r hr ↦ by
        obtain rfl := Nat.le_zero.mp hk; exact ⟨hr, rfl, fun h ↦ absurd h (by omega)⟩),
      continuous_id.continuousOn,
      (by fun_prop : Continuous fun r : ℝ ↦ Real.exp (-r ^ 2 / 2)).continuousOn,
      strictMono_id.strictMonoOn _, ?_, ?_, fun _ ↦ rfl, fun _ h ↦ by cases h⟩
    · intro a ha b hb hab
      have ha0 : 0 < a := ha
      rw [zigguratV_zero, zigguratV_zero, Real.exp_lt_exp]
      have hsq : a ^ 2 < b ^ 2 := by gcongr
      linarith
    · intro r hr
      have hZ2 : (2 : ℝ) ≤ Z := by exact_mod_cast hZ
      dsimp [R_big] at hr
      refine ⟨show 1 ≤ r by linarith, ?_⟩
      rw [zigguratV_zero, Nat.cast_zero, zero_mul, add_zero, one_mul]
  | succ j' ih =>
    intro hj
    obtain ⟨r_p, hrp0, hrpR, hgood_p, hprefix_p, hcu_p, hcv_p, hmu_p, hav_p,
      hbig_p, h0_p, hsucc_p⟩ := ih (Nat.le_of_succ_le hj)
    have hcv_next : ContinuousOn (zigguratV (j' + 1)) (Set.Ioi r_p) :=
      hcv_p.add (continuous_zigguratTailArea.continuousOn.div hcu_p
        fun r hr ↦ (hgood_p r hr).1.ne')
    have hav_next : StrictAntiOn (zigguratV (j' + 1)) (Set.Ioi r_p) := by
      intro a ha b hb hab
      have ha0 : 0 ≤ a := le_trans hrp0 (le_of_lt ha)
      have hb0 : 0 ≤ b := le_trans hrp0 (le_of_lt hb)
      have hdiv_lt : zigguratTailArea b / zigguratU j' b < zigguratTailArea a / zigguratU j' a :=
        (div_lt_div_of_pos_left (zigguratTailArea_pos hb0) (hgood_p a ha).1
          (hmu_p ha hb hab)).trans
          (div_lt_div_of_pos_right (strictAntiOn_zigguratTailArea ha0 hb0 hab) (hgood_p a ha).1)
      rw [zigguratV_succ, zigguratV_succ]; linarith [hav_p ha hb hab]
    have hbig_next : ∀ r ≥ R_big, 1 ≤ zigguratU (j' + 1) r ∧
        zigguratV (j' + 1) r ≤ (1 + ((j' + 1 : ℕ) : ℝ) * (r + 2)) * Real.exp (-r ^ 2 / 2) := by
      intro r hr
      have hrp : r_p < r := lt_of_lt_of_le hrpR hr
      have hr0 : 0 ≤ r := le_trans hrp0 hrp.le
      obtain ⟨hu1, _⟩ := hbig_p r hr
      have hdiv_le : zigguratTailArea r / zigguratU j' r ≤ (r + 2) * Real.exp (-r ^ 2 / 2) :=
        (div_le_div_of_nonneg_left (zigguratTailArea_pos hr0).le zero_lt_one hu1).trans
          ((div_one _).le.trans (zigguratTailArea_le_of_nonneg hr0))
      have hv_bound : zigguratV (j' + 1) r ≤
          (1 + ((j' + 1 : ℕ) : ℝ) * (r + 2)) * Real.exp (-r ^ 2 / 2) := by
        rw [zigguratV_succ, Nat.cast_succ, add_mul, one_mul]; linarith
      have hjZ : ((j' + 1 : ℕ) : ℝ) ≤ Z := by exact_mod_cast (Nat.le_trans hj (Nat.sub_le Z 1))
      have hv_lt_exp : zigguratV (j' + 1) r < Real.exp (-1 / 2) :=
        hv_bound.trans_lt ((mul_le_mul_of_nonneg_right
          (add_le_add_right (mul_le_mul_of_nonneg_right hjZ (by linarith)) 1)
          (Real.exp_nonneg _)).trans_lt (large_r_bound hZ hr))
      have hv_pos : 0 < zigguratV (j' + 1) r :=
        add_pos (hgood_p r hrp).2.2.1.1 (div_pos (zigguratTailArea_pos hr0) (hgood_p r hrp).1)
      have hlog_le : Real.log (zigguratV (j' + 1) r) ≤ -1 / 2 := by
        simpa using Real.log_le_log hv_pos hv_lt_exp.le
      rw [zigguratU_succ]
      exact ⟨Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith)), hv_bound⟩
    have hlow : ∃ r_low ∈ Set.Ioo r_p R_big, 1 < zigguratV (j' + 1) r_low := by
      cases j' with
      | zero =>
        obtain rfl : r_p = 0 := h0_p rfl
        obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
          (continuous_zigguratTailArea.continuousAt.eventually
            (Ioi_mem_nhds zigguratTailArea_zero_gt_one))
        let r_low : ℝ := min (δ / 2) (min (R_big / 2) 1)
        have hr_pos : 0 < r_low := lt_min (half_pos hδ) (lt_min (half_pos hR_pos) zero_lt_one)
        have hr_lt_R : r_low < R_big :=
          (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hR_pos))
        have hA_gt : 1 < zigguratTailArea r_low := hball (by
          rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
          exact (min_le_left _ _).trans_lt (half_lt_self hδ))
        refine ⟨r_low, ⟨hr_pos, hr_lt_R⟩, ?_⟩
        rw [zigguratV_succ, zigguratU_zero, zigguratV_zero]
        have hdiv_gt : 1 < zigguratTailArea r_low / r_low :=
          (one_lt_div hr_pos).mpr (((min_le_right _ _).trans (min_le_right _ _)).trans_lt hA_gt)
        linarith [Real.exp_pos (-r_low ^ 2 / 2)]
      | succ k =>
        obtain ⟨_, hv1, hcv_at, hcu_at, _⟩ := hsucc_p k rfl
        have hu0 : zigguratU (k + 1) r_p = 0 := by
          have hv1' : zigguratV (k + 1) r_p = 1 := hv1
          rw [zigguratU_succ, hv1', Real.log_one, mul_zero, Real.sqrt_zero]
        have hA_pos : 0 < zigguratTailArea R_big := zigguratTailArea_pos hR_pos.le
        have hmem1 : Set.Ioi (1 / 2 : ℝ) ∈ 𝓝 (zigguratV (k + 1) r_p) := by
          rw [hv1]; exact Ioi_mem_nhds (by norm_num)
        have hmem2 : Set.Iio (zigguratTailArea R_big) ∈ 𝓝 (zigguratU (k + 1) r_p) := by
          rw [hu0]; exact Iio_mem_nhds hA_pos
        obtain ⟨δ₁, hδ₁, hball1⟩ := Metric.eventually_nhds_iff.mp (hcv_at.eventually hmem1)
        obtain ⟨δ₂, hδ₂, hball2⟩ := Metric.eventually_nhds_iff.mp (hcu_at.eventually hmem2)
        let r_low : ℝ := r_p + min (δ₁ / 2) (min (δ₂ / 2) ((R_big - r_p) / 2))
        have hr_gt : r_p < r_low := by
          have : 0 < min (δ₁ / 2) (min (δ₂ / 2) ((R_big - r_p) / 2)) :=
            lt_min (half_pos hδ₁) (lt_min (half_pos hδ₂) (half_pos (sub_pos.mpr hrpR)))
          linarith
        have hr_lt_R : r_low < R_big := by
          have : min (δ₁ / 2) (min (δ₂ / 2) ((R_big - r_p) / 2)) ≤ (R_big - r_p) / 2 :=
            (min_le_right _ _).trans (min_le_right _ _)
          linarith
        have hv_half : 1 / 2 < zigguratV (k + 1) r_low := hball1 (by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr_gt)]; dsimp [r_low]
          rw [add_sub_cancel_left]; exact (min_le_left _ _).trans_lt (half_lt_self hδ₁))
        have hu_small : zigguratU (k + 1) r_low < zigguratTailArea R_big := hball2 (by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr_gt)]; dsimp [r_low]
          rw [add_sub_cancel_left]
          calc min (δ₁ / 2) (min (δ₂ / 2) ((R_big - r_p) / 2))
              ≤ min (δ₂ / 2) ((R_big - r_p) / 2) := min_le_right _ _
            _ ≤ δ₂ / 2 := min_le_left _ _
            _ < δ₂ := half_lt_self hδ₂)
        have hdiv_gt : 1 < zigguratTailArea r_low / zigguratU (k + 1) r_low :=
          (one_lt_div (hgood_p r_low hr_gt).1).mpr
            (hu_small.trans
              (strictAntiOn_zigguratTailArea (le_trans hrp0 hr_gt.le) hR_pos.le hr_lt_R))
        refine ⟨r_low, ⟨hr_gt, hr_lt_R⟩, ?_⟩
        rw [zigguratV_succ]; linarith
    obtain ⟨r_low, ⟨hrp_low, hlow_R⟩, hv_low⟩ := hlow
    have hv_R_lt : zigguratV (j' + 1) R_big < 1 := by
      have hjZ : ((j' + 1 : ℕ) : ℝ) ≤ Z := by exact_mod_cast (Nat.le_trans hj (Nat.sub_le Z 1))
      have h2 : (1 + ((j' + 1 : ℕ) : ℝ) * (R_big + 2)) * Real.exp (-R_big ^ 2 / 2) ≤
          (1 + (Z : ℝ) * (R_big + 2)) * Real.exp (-R_big ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right
          (add_le_add_right (mul_le_mul_of_nonneg_right hjZ (by linarith)) 1) (Real.exp_nonneg _)
      have h4 : Real.exp (-1 / 2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      linarith [(hbig_next R_big le_rfl).2, large_r_bound hZ (le_rfl : R_big ≤ R_big)]
    obtain ⟨r_next, hr_mem, hr_eq⟩ := intermediate_value_Icc' hlow_R.le
      (hcv_next.mono fun r hr ↦ lt_of_lt_of_le hrp_low hr.1) ⟨hv_R_lt.le, hv_low.le⟩
    have hrp_next : r_p < r_next :=
      lt_trans hrp_low (lt_of_le_of_ne hr_mem.1 (by rintro rfl; linarith))
    have hr_next_lt_R : r_next < R_big := lt_of_le_of_ne hr_mem.2 (by rintro rfl; linarith)
    have hr_next_nonneg : 0 ≤ r_next := le_trans hrp0 hrp_next.le
    have hgood_next : ∀ r > r_next, 0 < zigguratU (j' + 1) r ∧ zigguratU (j' + 1) r ≤ r ∧
        zigguratV (j' + 1) r ∈ Set.Ioo (0 : ℝ) 1 ∧
        zigguratV (j' + 1) r = Real.exp (-(zigguratU (j' + 1) r) ^ 2 / 2) := by
      intro r hr
      have hrp_r : r_p < r := lt_trans hrp_next hr
      obtain ⟨hu_p, hur_p, ⟨hv0_p, _⟩, hvexp_p⟩ := hgood_p r hrp_r
      have hA_pos : 0 < zigguratTailArea r := zigguratTailArea_pos (le_trans hr_next_nonneg hr.le)
      have hv_gt_p : zigguratV j' r < zigguratV (j' + 1) r := by
        rw [zigguratV_succ]; linarith [div_pos hA_pos hu_p]
      have hv_pos : 0 < zigguratV (j' + 1) r := lt_trans hv0_p hv_gt_p
      have hv_lt_one : zigguratV (j' + 1) r < 1 := by
        rw [← hr_eq]; exact hav_next hrp_next hrp_r hr
      have hlog_neg : Real.log (zigguratV (j' + 1) r) < 0 := Real.log_neg hv_pos hv_lt_one
      have hu_pos : 0 < zigguratU (j' + 1) r := by
        rw [zigguratU_succ]; exact Real.sqrt_pos.mpr (by linarith)
      have hv_exp : zigguratV (j' + 1) r = Real.exp (-(zigguratU (j' + 1) r) ^ 2 / 2) := by
        rw [zigguratU_succ, Real.sq_sqrt (by linarith),
          show -(-2 * Real.log (zigguratV (j' + 1) r)) / 2 =
            Real.log (zigguratV (j' + 1) r) by ring, Real.exp_log hv_pos]
      have hexp_lt : Real.exp (-(zigguratU j' r) ^ 2 / 2) <
          Real.exp (-(zigguratU (j' + 1) r) ^ 2 / 2) := by
        rw [← hvexp_p, ← hv_exp]; exact hv_gt_p
      have hsq_lt : (zigguratU (j' + 1) r) ^ 2 < (zigguratU j' r) ^ 2 := by
        linarith [Real.exp_lt_exp.mp hexp_lt]
      exact ⟨hu_pos, (lt_of_pow_lt_pow_left₀ 2 hu_p.le hsq_lt).le.trans hur_p,
        ⟨hv_pos, hv_lt_one⟩, hv_exp⟩
    have hprefix_next : ∀ k ≤ j' + 1, ∀ r > r_next, 0 < zigguratU k r ∧
        zigguratV k r = Real.exp (-(zigguratU k r) ^ 2 / 2) ∧
        (k < j' + 1 → zigguratU (k + 1) r < zigguratU k r ∧
          zigguratV (k + 1) r = zigguratV k r + zigguratTailArea r / zigguratU k r) := by
      intro k hk r hr
      have hrp_r : r_p < r := lt_trans hrp_next hr
      rcases Nat.lt_or_eq_of_le hk with hlt | hkeq
      · have hk_le : k ≤ j' := Nat.lt_succ_iff.mp hlt
        obtain ⟨huk, hvk, hstep⟩ := hprefix_p k hk_le r hrp_r
        refine ⟨huk, hvk, fun _ ↦ ?_⟩
        rcases Nat.lt_or_eq_of_le hk_le with hkj | hkj_eq
        · exact hstep hkj
        · subst hkj_eq
          obtain ⟨hu_p, _, _, hvexp_p⟩ := hgood_p r hrp_r
          obtain ⟨_, _, _, hvexp_n⟩ := hgood_next r hr
          have hv_gt : zigguratV k r < zigguratV (k + 1) r := by
            rw [zigguratV_succ]
            linarith [div_pos (zigguratTailArea_pos (le_trans hr_next_nonneg hr.le)) hu_p]
          have hexp_lt : Real.exp (-(zigguratU k r) ^ 2 / 2) <
              Real.exp (-(zigguratU (k + 1) r) ^ 2 / 2) := by
            rw [← hvexp_p, ← hvexp_n]; exact hv_gt
          have hsq : (zigguratU (k + 1) r) ^ 2 < (zigguratU k r) ^ 2 := by
            linarith [Real.exp_lt_exp.mp hexp_lt]
          exact ⟨lt_of_pow_lt_pow_left₀ 2 hu_p.le hsq, rfl⟩
      · subst hkeq
        obtain ⟨hun, _, _, hvn⟩ := hgood_next r hr
        exact ⟨hun, hvn, fun hfalse ↦ absurd hfalse (Nat.lt_irrefl _)⟩
    have hprev_next : ∀ k < j' + 1, 0 < zigguratU k r_next ∧
        zigguratV k r_next = Real.exp (-(zigguratU k r_next) ^ 2 / 2) ∧
        zigguratV (k + 1) r_next =
          zigguratV k r_next + zigguratTailArea r_next / zigguratU k r_next ∧
        (k + 1 < j' + 1 → zigguratU (k + 1) r_next < zigguratU k r_next) := by
      intro k hk
      have hk_le : k ≤ j' := Nat.lt_succ_iff.mp hk
      obtain ⟨huk, hvk, hstep⟩ := hprefix_p k hk_le r_next hrp_next
      rcases Nat.lt_or_eq_of_le hk_le with hkj | hkj_eq
      · obtain ⟨hult, hvsucc⟩ := hstep hkj; exact ⟨huk, hvk, hvsucc, fun _ ↦ hult⟩
      · subst hkj_eq; exact ⟨huk, hvk, rfl, fun hfalse ↦ absurd hfalse (Nat.lt_irrefl _)⟩
    have hcv_on : ContinuousOn (zigguratV (j' + 1)) (Set.Ioi r_next) :=
      hcv_next.mono fun r hr ↦ lt_trans hrp_next hr
    have hav_on : StrictAntiOn (zigguratV (j' + 1)) (Set.Ioi r_next) :=
      hav_next.mono fun r hr ↦ lt_trans hrp_next hr
    have hcu_on : ContinuousOn (zigguratU (j' + 1)) (Set.Ioi r_next) :=
      ContinuousOn.sqrt (ContinuousOn.mul continuousOn_const
        (ContinuousOn.log hcv_on fun r hr ↦ (hgood_next r hr).2.2.1.1.ne'))
    have hmu_on : StrictMonoOn (zigguratU (j' + 1)) (Set.Ioi r_next) := by
      intro a ha b hb hab
      have hexp_lt : Real.exp (-(zigguratU (j' + 1) b) ^ 2 / 2) <
          Real.exp (-(zigguratU (j' + 1) a) ^ 2 / 2) := by
        rw [← (hgood_next a ha).2.2.2, ← (hgood_next b hb).2.2.2]; exact hav_on ha hb hab
      have hsq : (zigguratU (j' + 1) a) ^ 2 < (zigguratU (j' + 1) b) ^ 2 := by
        linarith [Real.exp_lt_exp.mp hexp_lt]
      exact lt_of_pow_lt_pow_left₀ 2 (hgood_next b hb).1.le hsq
    have hcv_at : ContinuousAt (zigguratV (j' + 1)) r_next :=
      hcv_next.continuousAt (isOpen_Ioi.mem_nhds hrp_next)
    have hne_one : zigguratV (j' + 1) r_next ≠ 0 := by rw [hr_eq]; exact one_ne_zero
    have hcu_at : ContinuousAt (zigguratU (j' + 1)) r_next :=
      ContinuousAt.sqrt (ContinuousAt.mul continuousAt_const (ContinuousAt.log hcv_at hne_one))
    refine ⟨r_next, hr_next_nonneg, hr_next_lt_R, hgood_next, hprefix_next,
      hcu_on, hcv_on, hmu_on, hav_on, hbig_next, fun h ↦ absurd h (Nat.succ_ne_zero j'),
      fun j'' hj'' ↦ ?_⟩
    cases hj''
    exact ⟨lt_of_le_of_lt hrp0 hrp_next, hr_eq, hcv_at, hcu_at, hprev_next⟩

/-- Constructive analytic existence of a $Z$-layer `ProbabilityTheory.ZigguratPartition` for every
layer count $Z \ge 2$, proved via the Intermediate Value Theorem. -/
theorem exists_zigguratPartition {Z : ℕ} (hZ : 2 ≤ Z) :
    Nonempty (ZigguratPartition Z) := by
  have hm1_succ : Z - 1 = (Z - 2) + 1 := by omega
  obtain ⟨r_star, hr_nonneg, _, _, _, _, _, _, _, _, _, hsucc⟩ :=
    exists_zigguratUV_root Z hZ (Z - 1) le_rfl
  obtain ⟨_, hv_top, _, _, hprev⟩ := hsucc (Z - 2) hm1_succ
  let xGrid : Fin (Z + 1) → ℝ := fun i ↦
    if i.val = 0 then 0
    else if i.val < Z then zigguratU (Z - 1 - i.val) r_star
    else zigguratTailArea r_star / Real.exp (-r_star ^ 2 / 2)
  let yGrid : Fin (Z + 1) → ℝ := fun i ↦
    if i.val = 0 then 1
    else if i.val < Z then zigguratV (Z - 1 - i.val) r_star
    else 0
  have hx_mid : ∀ {i : Fin (Z + 1)}, i.val ≠ 0 → i.val < Z →
      xGrid i = zigguratU (Z - 1 - i.val) r_star := fun {i} h0 hZ' ↦ by
    dsimp [xGrid]; rw [ite_eq_right h0, ite_eq_left hZ']
  have hy_mid : ∀ {i : Fin (Z + 1)}, i.val ≠ 0 → i.val < Z →
      yGrid i = zigguratV (Z - 1 - i.val) r_star := fun {i} h0 hZ' ↦ by
    dsimp [yGrid]; rw [ite_eq_right h0, ite_eq_left hZ']
  have hx0 : xGrid 0 = 0 := ite_eq_left rfl
  have hy0 : yGrid 0 = 1 := ite_eq_left rfl
  have hx_last : xGrid (Fin.last Z) = zigguratTailArea r_star / Real.exp (-r_star ^ 2 / 2) := by
    dsimp [xGrid, Fin.last]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hylast : yGrid (Fin.last Z) = 0 := by
    dsimp [yGrid, Fin.last]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hx_lt_succ : ∀ i : Fin Z, xGrid i.castSucc < xGrid i.succ := by
    intro i
    by_cases hi0 : i.val = 0
    · have hk : Z - 1 - 1 < Z - 1 := by omega
      have h1_eq : xGrid i.succ = zigguratU (Z - 1 - 1) r_star := by
        rw [hx_mid (by simp) (by simp; omega)]; simp [hi0]
      rw [show i.castSucc = 0 from Fin.ext hi0, hx0, h1_eq]
      exact (hprev (Z - 1 - 1) hk).1
    · by_cases hi_last : i.val + 1 < Z
      · rw [hx_mid hi0 i.isLt, hx_mid (by simp) hi_last]
        set k : ℕ := Z - 1 - (i.val + 1)
        rw [show Z - 1 - (i.castSucc : Fin (Z + 1)).val = k + 1 from by simp [k]; omega,
          show Z - 1 - (i.succ : Fin (Z + 1)).val = k from by simp [k]]
        exact (hprev k (by omega)).2.2.2 (by omega)
      · have hi_eq : i.val = Z - 1 := by omega
        have h0_eq : xGrid i.castSucc = r_star := by
          rw [hx_mid hi0 i.isLt]; simp [hi_eq, zigguratU_zero]
        have h1_eq : xGrid i.succ = zigguratTailArea r_star / Real.exp (-r_star ^ 2 / 2) := by
          rw [show i.succ = Fin.last Z from Fin.ext (by simp [hi_eq]; omega), hx_last]
        rw [h0_eq, h1_eq, lt_div_iff₀ (Real.exp_pos _), zigguratTailArea_eq_gaussianQ]
        exact lt_add_of_pos_right _
          (mul_pos (Real.sqrt_pos.mpr (by positivity)) (gaussianQ_pos r_star))
  have hy_exp : ∀ z : Fin Z, yGrid z.castSucc = Real.exp (-(xGrid z.castSucc) ^ 2 / 2) := by
    intro z
    by_cases hz0 : z.val = 0
    · rw [show z.castSucc = 0 from Fin.ext hz0, hx0, hy0]; norm_num
    · rw [hx_mid hz0 z.isLt, hy_mid hz0 z.isLt]
      exact (hprev (Z - 1 - (z.castSucc : Fin (Z + 1)).val) (by simp; omega)).2.1
  have hupper : ∀ z : Fin (Z - 1),
      xGrid ⟨z.val + 1, by omega⟩ * (yGrid ⟨z.val, by omega⟩ - yGrid ⟨z.val + 1, by omega⟩) =
        zigguratTailArea r_star := by
    intro z
    set k : ℕ := Z - 1 - (z.val + 1)
    have hk : k < Z - 1 := by omega
    have hy0' : yGrid ⟨z.val, by omega⟩ = zigguratV (k + 1) r_star := by
      by_cases hz0 : z.val = 0
      · rw [show (⟨z.val, by omega⟩ : Fin (Z + 1)) = 0 from Fin.ext hz0, hy0,
          show k + 1 = Z - 1 from by omega, ← hv_top]
      · rw [hy_mid hz0 (by simp; omega),
          show Z - 1 - (⟨z.val, by omega⟩ : Fin (Z + 1)).val = k + 1 from by simp [k]; omega]
    rw [hx_mid (by simp) (by simp; omega), hy0', hy_mid (by simp) (by simp; omega),
      (hprev k hk).2.2.1]
    field_simp [(hprev k hk).1.ne']; ring
  have hbase : xGrid (Fin.last Z) * yGrid ⟨Z - 1, by omega⟩ = zigguratTailArea r_star := by
    have hy_m1 : yGrid ⟨Z - 1, by omega⟩ = Real.exp (-r_star ^ 2 / 2) := by
      rw [hy_mid (by simp; omega) (by simp; omega)]; simp [zigguratV_zero]
    rw [hx_last, hy_m1, div_mul_cancel₀ _ (Real.exp_pos _).ne']
  have htail :
      ∫ x in Set.Ioi (xGrid ⟨Z - 1, by omega⟩), Real.exp (-x ^ 2 / 2) =
        (xGrid (Fin.last Z) - xGrid ⟨Z - 1, by omega⟩) * yGrid ⟨Z - 1, by omega⟩ := by
    have hx_m1 : xGrid ⟨Z - 1, by omega⟩ = r_star := by
      rw [hx_mid (by simp; omega) (by simp; omega)]; simp [zigguratU_zero]
    have hy_m1 : yGrid ⟨Z - 1, by omega⟩ = Real.exp (-r_star ^ 2 / 2) := by
      rw [hy_mid (by simp; omega) (by simp; omega)]; simp [zigguratV_zero]
    rw [sub_mul, hbase, hx_m1, hy_m1]; dsimp [zigguratTailArea]; ring
  exact ⟨{
    two_le := hZ, xGrid := xGrid, yGrid := yGrid, layerArea := zigguratTailArea r_star,
    layerArea_pos := zigguratTailArea_pos hr_nonneg, xGrid_zero := hx0,
    strictMono_xGrid := Fin.strictMono_iff_lt_succ.mpr hx_lt_succ, yGrid_eq_exp := hy_exp,
    yGrid_last := hylast, upper_area_eq := hupper, base_area_eq := hbase, tail_area_eq := htail
  }⟩

end ZigguratPartitionSection

end ProbabilityTheory

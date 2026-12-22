module

public import PaperLib.Analysis.QuantitativeRectifiability.DorronsoroFourier
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Euclidean Empirical $W_1$ Rate Schedule and Dyadic-Shell Partition

Foundational rate schedule, dyadic $\ell_\infty$-shells and nested sub-cubes, pointwise
Kantorovich--Rubinstein dyadic-shell bound, and product-measure Cauchy--Schwarz/variance helpers
on `EuclideanSpace ℝ (Fin d)`, under standard Lean axioms.

## Main declarations (in `MeasureTheory`)
* Rate schedule: `euclideanWassersteinRate` (plus `_def`, `_zero_left/right`, `_one`, `_two`,
  `_of_three_le`, `_nonneg`, `_pos`, `inv_sqrt_le_euclideanWassersteinRate`,
  `tendsto_euclideanWassersteinRate_zero`).
* Dyadic shells & sub-cubes (reusing `closedBox`): `isClosed_closedBox`,
  `measurableSet_closedBox`, `closedBox_mono`, `dyadicBoxShell`, `dyadicBoxInterval`,
  `dyadicSubCube`, `wassersteinEDist_one_le_tsum_dyadicBoxShell`.
* Product variance helpers: `integral_mul_sq_le_of_integrable`, `integral_pi_sum_sq_eq`.

## References

* Benjamin Bobbia, Matthias Picard, *Active Learning for Regression based on Wasserstein
  distance and GroupSort Neural Networks*, arXiv:2403.15108 (2024) (source licensed under CC0
  1.0).
-/

public section
noncomputable section
open Filter Function Set Topology
open scoped ENNReal NNReal
namespace MeasureTheory

/-! ### 1. Euclidean empirical $W_1$ rate schedule -/
section RateSchedule

/-- Dimension-dependent Euclidean empirical $1$-Wasserstein rate schedule. -/
def euclideanWassersteinRate (d n : ℕ) : ℝ :=
  if n = 0 ∨ d = 0 then 0 else if d = 1 then (n : ℝ) ^ (-(1 / 2 : ℝ))
  else if d = 2 then Real.log ((n : ℝ) + 2) / Real.sqrt n else (n : ℝ) ^ (-(1 / (d : ℝ)))

/-- Definitional equation for `MeasureTheory.euclideanWassersteinRate`. -/
theorem euclideanWassersteinRate_def (d n : ℕ) : euclideanWassersteinRate d n =
    if n = 0 ∨ d = 0 then 0 else if d = 1 then (n : ℝ) ^ (-(1 / 2 : ℝ))
    else if d = 2 then Real.log ((n : ℝ) + 2) / Real.sqrt n
    else (n : ℝ) ^ (-(1 / (d : ℝ))) := by rfl

@[simp] theorem euclideanWassersteinRate_zero_left (n : ℕ) :
    euclideanWassersteinRate 0 n = 0 := by simp [euclideanWassersteinRate_def]

@[simp] theorem euclideanWassersteinRate_zero_right (d : ℕ) :
    euclideanWassersteinRate d 0 = 0 := by simp [euclideanWassersteinRate_def]

@[simp] theorem euclideanWassersteinRate_one {n : ℕ} (hn : n ≠ 0) :
    euclideanWassersteinRate 1 n = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  simp [euclideanWassersteinRate_def, hn]

@[simp] theorem euclideanWassersteinRate_two {n : ℕ} (hn : n ≠ 0) :
    euclideanWassersteinRate 2 n = Real.log ((n : ℝ) + 2) / Real.sqrt n := by
  simp [euclideanWassersteinRate_def, hn]

/-- Formula for `MeasureTheory.euclideanWassersteinRate d n` when `3 ≤ d` and `n ≠ 0`. -/
theorem euclideanWassersteinRate_of_three_le {d n : ℕ} (hd : 3 ≤ d) (hn : n ≠ 0) :
    euclideanWassersteinRate d n = (n : ℝ) ^ (-(1 / (d : ℝ))) := by
  rw [euclideanWassersteinRate_def, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]

/-- `MeasureTheory.euclideanWassersteinRate d n` is nonnegative for all `d, n : ℕ`. -/
theorem euclideanWassersteinRate_nonneg (d n : ℕ) : 0 ≤ euclideanWassersteinRate d n := by
  rw [euclideanWassersteinRate_def]; split_ifs
  · exact le_rfl
  · positivity
  · exact div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))
      (Real.sqrt_nonneg _)
  · positivity

/-- For `1 ≤ d` and `1 ≤ n`, `MeasureTheory.euclideanWassersteinRate d n` is strictly positive. -/
theorem euclideanWassersteinRate_pos {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    0 < euclideanWassersteinRate d n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [euclideanWassersteinRate_def, ite_eq_right (by omega)]; split_ifs
  · exact Real.rpow_pos_of_pos hn_pos _
  · exact div_pos (Real.log_pos (by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]))
      (Real.sqrt_pos.2 hn_pos)
  · exact Real.rpow_pos_of_pos hn_pos _

private lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three

/-- The Euclidean empirical rate schedule dominates `(Real.sqrt n)⁻¹` for `1 ≤ d` and `1 ≤ n`. -/
theorem inv_sqrt_le_euclideanWassersteinRate {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    (Real.sqrt n)⁻¹ ≤ euclideanWassersteinRate d n := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hinv : (Real.sqrt n)⁻¹ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
  rcases eq_or_lt_of_le hd with rfl | hd2
  · rw [euclideanWassersteinRate_one hn0, hinv]
  rcases eq_or_lt_of_le (show 2 ≤ d from hd2) with rfl | hd3
  · rw [euclideanWassersteinRate_two hn0, inv_eq_one_div]
    exact div_le_div_of_nonneg_right
      (one_lt_log_three.le.trans (Real.log_le_log (by positivity) (by linarith)))
      (Real.sqrt_nonneg _)
  · rw [euclideanWassersteinRate_of_three_le hd3 hn0, hinv]
    refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
    linarith [div_le_div_of_nonneg_left zero_le_one (by norm_num : (0 : ℝ) < 2)
      (by exact_mod_cast (by omega : 2 ≤ d) : (2 : ℝ) ≤ d)]

/-- For every fixed dimension `d : ℕ`, `euclideanWassersteinRate d n → 0` as `n → ∞`. -/
theorem tendsto_euclideanWassersteinRate_zero (d : ℕ) :
    Tendsto (fun n : ℕ ↦ euclideanWassersteinRate d n) atTop (𝓝 0) := by
  rcases eq_or_ne d 0 with rfl | hd0; · simp
  rcases eq_or_ne d 1 with rfl | hd1
  · exact ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop).congr'
      (eventually_atTop.2 ⟨1, fun n hn ↦ (euclideanWassersteinRate_one (by omega)).symm⟩)
  rcases eq_or_ne d 2 with rfl | hd2
  · have hbound : ∀ n : ℕ, 1 ≤ n → ‖Real.log ((n : ℝ) + 2) / Real.sqrt n‖ ≤
        4 * (3 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := fun n hn ↦ by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hn_pos : (0 : ℝ) < n := by positivity
      have hnp2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hlog_le : Real.log ((n : ℝ) + 2) ≤ 4 * ((n : ℝ) + 2) ^ (1 / 4 : ℝ) := by
        have hq := (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hnp2_pos (1 / 4 : ℝ))).trans
          (by linarith : ((n : ℝ) + 2) ^ (1 / 4 : ℝ) - 1 ≤ ((n : ℝ) + 2) ^ (1 / 4 : ℝ))
        rw [Real.log_rpow hnp2_pos] at hq; linarith
      rw [Real.norm_of_nonneg (div_nonneg (Real.log_nonneg (by linarith)) (Real.sqrt_nonneg _))]
      refine (div_le_div_of_nonneg_right (hlog_le.trans (mul_le_mul_of_nonneg_left
        (by simpa using Real.rpow_le_rpow hnp2_pos.le (by linarith) (by positivity) :
          ((n : ℝ) + 2) ^ (1 / 4 : ℝ) ≤ (3 * (n : ℝ)) ^ (1 / 4 : ℝ)) (by norm_num)))
        (Real.sqrt_nonneg _)).trans_eq ?_
      rw [Real.mul_rpow (by norm_num) hn_pos.le, Real.sqrt_eq_rpow,
        show (4 * ((3 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ))) / (n : ℝ) ^ (1 / 2 : ℝ) =
          4 * (3 : ℝ) ^ (1 / 4 : ℝ) * ((n : ℝ) ^ (1 / 4 : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) by ring,
        ← Real.rpow_sub hn_pos]; norm_num
    exact (squeeze_zero_norm' (eventually_atTop.2 ⟨1, hbound⟩) (by
      simpa only [Function.comp_apply, mul_zero] using ((tendsto_rpow_neg_atTop
        (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop).const_mul
        (4 * (3 : ℝ) ^ (1 / 4 : ℝ)))).congr'
      (eventually_atTop.2 ⟨1, fun n hn ↦ (euclideanWassersteinRate_two (by omega)).symm⟩)
  · exact ((tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 1 / (d : ℝ))).comp
      tendsto_natCast_atTop_atTop).congr' (eventually_atTop.2 ⟨1, fun n hn ↦
        (euclideanWassersteinRate_of_three_le (by omega) (by omega)).symm⟩)

end RateSchedule
/-! ### 2. Dyadic $\ell_\infty$-shells and nested sub-cubes -/
section DyadicShells

/-- `MeasureTheory.closedBox (n := d) R` is closed. -/
theorem isClosed_closedBox (d : ℕ) (R : ℝ) : IsClosed (closedBox (n := d) R) :=
  (isCompact_closedBox R).isClosed

/-- `MeasureTheory.closedBox (n := d) R` is Borel measurable. -/
theorem measurableSet_closedBox (d : ℕ) (R : ℝ) : MeasurableSet (closedBox (n := d) R) :=
  (isCompact_closedBox R).measurableSet

/-- Monotonicity of `MeasureTheory.closedBox (n := d) R` in `R`. -/
theorem closedBox_mono (d : ℕ) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    closedBox (n := d) R₁ ⊆ closedBox (n := d) R₂ :=
  fun _ hx j ↦ (hx j).trans hR

/-- Dyadic $\ell_\infty$-shell `B_m` around the origin in `EuclideanSpace ℝ (Fin d)`. -/
def dyadicBoxShell (d m : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  if m = 0 then closedBox (n := d) 1
  else closedBox (n := d) ((2 : ℝ) ^ m) \ closedBox (n := d) ((2 : ℝ) ^ (m - 1))

@[simp] theorem dyadicBoxShell_zero (d : ℕ) : dyadicBoxShell d 0 = closedBox (n := d) 1 := by
  rw [dyadicBoxShell]; simp

@[simp] theorem dyadicBoxShell_succ (d m : ℕ) :
    dyadicBoxShell d (m + 1) =
      closedBox (n := d) ((2 : ℝ) ^ (m + 1)) \ closedBox (n := d) ((2 : ℝ) ^ m) := by
  rw [dyadicBoxShell]; simp

/-- Every dyadic shell `MeasureTheory.dyadicBoxShell d m` is Borel measurable. -/
theorem measurableSet_dyadicBoxShell (d m : ℕ) : MeasurableSet (dyadicBoxShell d m) := by
  cases m <;> [exact measurableSet_closedBox d 1;
    exact (measurableSet_closedBox d _).diff (measurableSet_closedBox d _)]

/-- Every `MeasureTheory.dyadicBoxShell d m` is contained in `closedBox (n := d) (2 ^ m)`. -/
theorem dyadicBoxShell_subset_closedBox (d m : ℕ) :
    dyadicBoxShell d m ⊆ closedBox (n := d) ((2 : ℝ) ^ m) := by
  cases m <;> [simp [dyadicBoxShell_zero]; exact sdiff_subset]

/-- The dyadic shells `MeasureTheory.dyadicBoxShell d m` are pairwise disjoint. -/
theorem pairwise_disjoint_dyadicBoxShell (d : ℕ) : Pairwise (Disjoint on dyadicBoxShell d) := by
  intro m₁ m₂ hne; wlog hlt : m₁ < m₂ generalizing m₁ m₂
  · exact (this hne.symm (lt_of_le_of_ne (not_lt.1 hlt) hne.symm)).symm
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m₂ ≠ 0) with ⟨k, rfl⟩
  dsimp only [onFun]; rw [show k.succ = k + 1 from rfl, dyadicBoxShell_succ]
  exact disjoint_sdiff_self_right.mono_left ((dyadicBoxShell_subset_closedBox d m₁).trans
    (closedBox_mono d (pow_le_pow_right₀ (by norm_num) (by omega : m₁ ≤ k))))

/-- The dyadic shells `MeasureTheory.dyadicBoxShell d m` cover `EuclideanSpace ℝ (Fin d)`. -/
theorem iUnion_dyadicBoxShell (d : ℕ) : (⋃ m : ℕ, dyadicBoxShell d m) = Set.univ := by
  classical
  ext x; simp only [mem_iUnion, mem_univ, iff_true]
  have hex : ∃ m : ℕ, x ∈ closedBox (n := d) ((2 : ℝ) ^ m) := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ‖x‖ (by norm_num : (1 : ℝ) < 2)
    refine ⟨m, mem_closedBox_iff.2 fun j ↦ le_trans ?_ hm.le⟩
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j
  let m₀ := Nat.find hex
  have hm₀ : x ∈ closedBox (n := d) ((2 : ℝ) ^ m₀) := Nat.find_spec hex
  cases hm_eq : m₀ with
  | zero => exact ⟨0, by simpa [dyadicBoxShell_zero, hm_eq] using hm₀⟩
  | succ k => exact ⟨k + 1, by simpa [hm_eq] using hm₀, Nat.find_min hex (by omega)⟩

/-- On `MeasureTheory.dyadicBoxShell d m`, `‖x‖ ≤ Real.sqrt d * 2 ^ m`. -/
theorem norm_le_of_mem_dyadicBoxShell {d m : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ dyadicBoxShell d m) : ‖x‖ ≤ Real.sqrt d * (2 : ℝ) ^ m :=
  norm_le_of_mem_closedBox (pow_nonneg (by norm_num) m) (dyadicBoxShell_subset_closedBox d m hx)

/-- On `MeasureTheory.dyadicBoxShell d (m + 1)`, `(2 : ℝ) ^ m < ‖x‖`. -/
theorem pow_lt_norm_of_mem_dyadicBoxShell_succ {d m : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ dyadicBoxShell d (m + 1)) : (2 : ℝ) ^ m < ‖x‖ := by
  rw [dyadicBoxShell_succ] at hx
  have hnot : ¬ ∀ j : Fin d, |x j| ≤ (2 : ℝ) ^ m := hx.2
  push Not at hnot; obtain ⟨j, hj⟩ := hnot
  exact hj.trans_le (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j)

/-- Half-open/closed `k`-th dyadic subinterval of `[-(2 : ℝ)^m, (2 : ℝ)^m]` at depth `l`. -/
def dyadicBoxInterval (m l : ℕ) (k : Fin (2 ^ l)) : Set ℝ :=
  let R : ℝ := (2 : ℝ) ^ m; let h : ℝ := (2 : ℝ) ^ (m + 1) / (2 ^ l : ℝ)
  if (k : ℕ) + 1 < 2 ^ l then Set.Ico (-R + (k : ℝ) * h) (-R + ((k : ℕ) + 1 : ℝ) * h)
  else Set.Icc (-R + (k : ℝ) * h) (-R + ((k : ℕ) + 1 : ℝ) * h)

/-- Definitional equation for `MeasureTheory.dyadicBoxInterval`. -/
theorem dyadicBoxInterval_def (m l : ℕ) (k : Fin (2 ^ l)) : dyadicBoxInterval m l k =
    let R : ℝ := (2 : ℝ) ^ m; let h : ℝ := (2 : ℝ) ^ (m + 1) / (2 ^ l : ℝ)
    if (k : ℕ) + 1 < 2 ^ l then Set.Ico (-R + (k : ℝ) * h) (-R + ((k : ℕ) + 1 : ℝ) * h)
    else Set.Icc (-R + (k : ℝ) * h) (-R + ((k : ℕ) + 1 : ℝ) * h) := by rfl

/-- Every `MeasureTheory.dyadicBoxInterval m l k` is Borel measurable. -/
theorem measurableSet_dyadicBoxInterval (m l : ℕ) (k : Fin (2 ^ l)) :
    MeasurableSet (dyadicBoxInterval m l k) := by
  rw [dyadicBoxInterval_def]; split_ifs <;> [exact measurableSet_Ico; exact measurableSet_Icc]

/-- The intervals `MeasureTheory.dyadicBoxInterval m l k` are pairwise disjoint in `k`. -/
theorem pairwise_disjoint_dyadicBoxInterval (m l : ℕ) :
    Pairwise (Disjoint on dyadicBoxInterval m l) := by
  intro k₁ k₂ hne; wlog hlt : (k₁ : ℕ) < (k₂ : ℕ) generalizing k₁ k₂
  · exact (this hne.symm (lt_of_le_of_ne (not_lt.1 hlt) (fun h ↦ hne (Fin.ext h.symm)))).symm
  rw [onFun, Set.disjoint_left]; intro t ht₁ ht₂
  rw [dyadicBoxInterval_def, ite_eq_left (by have := k₂.isLt; omega)] at ht₁
  rw [dyadicBoxInterval_def] at ht₂
  have ht₂_lo : -((2 : ℝ) ^ m) + (k₂ : ℝ) * ((2 : ℝ) ^ (m + 1) / (2 ^ l : ℝ)) ≤ t := by
    split_ifs at ht₂ <;> exact ht₂.1
  have hle : ((k₁ : ℕ) + 1 : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast (hlt : (k₁ : ℕ) + 1 ≤ k₂)
  nlinarith [ht₁.2, ht₂_lo, (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1) / (2 ^ l : ℝ))]

/-- Every `MeasureTheory.dyadicBoxInterval m l k` is a subset of `[-(2 : ℝ)^m, (2 : ℝ)^m]`. -/
theorem dyadicBoxInterval_subset_Icc (m l : ℕ) (k : Fin (2 ^ l)) :
    dyadicBoxInterval m l k ⊆ Set.Icc (-((2 : ℝ) ^ m)) ((2 : ℝ) ^ m) := by
  intro t ht; rw [dyadicBoxInterval_def] at ht
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1) / (2 ^ l : ℝ) := by positivity
  have hlo : -((2 : ℝ) ^ m) ≤ -((2 : ℝ) ^ m) + (k : ℝ) * ((2 : ℝ) ^ (m + 1) / (2 ^ l : ℝ)) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (k : ℕ)]
  have hhi : -((2 : ℝ) ^ m) + ((k : ℕ) + 1 : ℝ) * ((2 : ℝ) ^ (m + 1) / (2 ^ l : ℝ)) ≤
      (2 : ℝ) ^ m := by
    have hmul := (mul_le_mul_of_nonneg_right (by exact_mod_cast (k.isLt : (k : ℕ) + 1 ≤ 2 ^ l) :
      ((k : ℕ) + 1 : ℝ) ≤ ((2 ^ l : ℕ) : ℝ)) hpos).trans_eq
      (by push_cast; exact mul_div_cancel₀ _ (by positivity) :
        ((2 ^ l : ℕ) : ℝ) * ((2 : ℝ) ^ (m + 1) / (2 ^ l : ℝ)) = (2 : ℝ) ^ (m + 1))
    rw [pow_succ] at hmul ⊢; linarith
  split_ifs at ht <;>
    [exact ⟨hlo.trans ht.1, ht.2.le.trans hhi⟩; exact ⟨hlo.trans ht.1, ht.2.trans hhi⟩]

/-- The intervals `MeasureTheory.dyadicBoxInterval m l k` cover `[-(2 : ℝ)^m, (2 : ℝ)^m]`. -/
theorem iUnion_dyadicBoxInterval (m l : ℕ) :
    (⋃ k : Fin (2 ^ l), dyadicBoxInterval m l k) = Set.Icc (-((2 : ℝ) ^ m)) ((2 : ℝ) ^ m) := by
  refine subset_antisymm (iUnion_subset fun k ↦ dyadicBoxInterval_subset_Icc m l k) fun t ht ↦ ?_
  rw [mem_iUnion]; let R : ℝ := (2 : ℝ) ^ m; let h : ℝ := (2 : ℝ) ^ (m + 1) / (2 ^ l : ℝ)
  have hpos : 0 < h := by positivity
  have hlen : ((2 ^ l : ℕ) : ℝ) * h = 2 * R := by
    dsimp only [h, R]; push_cast; rw [mul_div_cancel₀ _ (by positivity), pow_succ']
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · have hp : 1 ≤ 2 ^ l := Nat.one_le_pow l 2 (by omega)
    refine ⟨⟨2 ^ l - 1, Nat.sub_lt hp Nat.one_pos⟩, ?_⟩
    rw [dyadicBoxInterval_def, ite_eq_right (by dsimp only; omega)]
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (2 ^ l) 1 :
      ((2 ^ l - 1 : ℕ) : ℝ) ≤ ((2 ^ l : ℕ) : ℝ)) hpos.le], by
      rw [show ((2 ^ l - 1 : ℕ) + 1 : ℝ) = (2 ^ l : ℕ) by exact_mod_cast Nat.sub_add_cancel hp,
        hlen]; linarith⟩
  · have hq_nn : 0 ≤ (t + R) / h := div_nonneg (by linarith [ht.1]) hpos.le
    have hq_lt : (t + R) / h < (2 ^ l : ℕ) := by rw [div_lt_iff₀ hpos, hlen]; linarith
    let k0 : ℕ := Nat.floor ((t + R) / h)
    refine ⟨⟨k0, (Nat.floor_lt hq_nn).2 (by simpa using hq_lt)⟩, ?_⟩
    rw [dyadicBoxInterval_def]; split_ifs <;>
      [exact ⟨by linarith [(le_div_iff₀ hpos).1 (Nat.floor_le hq_nn)],
        by linarith [(div_lt_iff₀ hpos).1 (Nat.lt_floor_add_one ((t + R) / h))]⟩;
       exact ⟨by linarith [(le_div_iff₀ hpos).1 (Nat.floor_le hq_nn)],
        by linarith [(div_lt_iff₀ hpos).1 (Nat.lt_floor_add_one ((t + R) / h))]⟩]

/-- Two points in the same `dyadicBoxInterval m l k` differ by at most `2^(m+1) / 2^l`. -/
theorem abs_sub_le_of_mem_dyadicBoxInterval {m l : ℕ} {k : Fin (2 ^ l)} {u v : ℝ}
    (hu : u ∈ dyadicBoxInterval m l k) (hv : v ∈ dyadicBoxInterval m l k) :
    |u - v| ≤ (2 : ℝ) ^ ((m : ℝ) + 1 - (l : ℝ)) := by
  let R : ℝ := (2 : ℝ) ^ m; let h : ℝ := (2 : ℝ) ^ (m + 1) / (2 ^ l : ℝ)
  have mem_ab : ∀ w ∈ dyadicBoxInterval m l k,
      -R + (k : ℝ) * h ≤ w ∧ w ≤ -R + ((k : ℕ) + 1 : ℝ) * h := fun w hw ↦ by
    rw [dyadicBoxInterval_def] at hw; split_ifs at hw <;> [exact ⟨hw.1, hw.2.le⟩; exact hw]
  obtain ⟨hau, hub⟩ := mem_ab u hu; obtain ⟨hav, hvb⟩ := mem_ab v hv
  have heq : h = (2 : ℝ) ^ ((m : ℝ) + 1 - (l : ℝ)) := by
    dsimp only [h]; rw [show (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ ((m : ℝ) + 1) by
      rw [← Real.rpow_natCast (2 : ℝ) (m + 1)]; push_cast; rfl,
      show (2 ^ l : ℝ) = (2 : ℝ) ^ (l : ℝ) by rw [← Real.rpow_natCast (2 : ℝ) l]]
    exact (Real.rpow_sub (by norm_num) _ _).symm
  rw [← heq, ← show (-R + ((k : ℕ) + 1 : ℝ) * h) - (-R + (k : ℝ) * h) = h by ring, abs_le]
  constructor <;> linarith

/-- Nestedness of `MeasureTheory.dyadicBoxInterval`: level `l + 1` refines level `l`. -/
theorem dyadicBoxInterval_succ_subset (m l : ℕ) (k : Fin (2 ^ (l + 1))) :
    dyadicBoxInterval m (l + 1) k ⊆ dyadicBoxInterval m l ⟨(k : ℕ) / 2,
      Nat.div_lt_of_lt_mul (by simpa [pow_succ', mul_comm] using k.isLt)⟩ := by
  intro t ht; let p : Fin (2 ^ l) := ⟨(k : ℕ) / 2,
    Nat.div_lt_of_lt_mul (by simpa [pow_succ', mul_comm] using k.isLt)⟩
  let R : ℝ := (2 : ℝ) ^ m; let h1 : ℝ := (2 : ℝ) ^ (m + 1) / (2 ^ (l + 1) : ℝ)
  let h0 : ℝ := (2 : ℝ) ^ (m + 1) / (2 ^ l : ℝ)
  have hh : h0 = 2 * h1 := by dsimp only [h0, h1]; rw [pow_succ']; ring
  have hk_lo : (2 * (p : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.mul_div_le (k : ℕ) 2
  have hk_hi : ((k : ℕ) + 1 : ℝ) ≤ 2 * ((p : ℕ) + 1 : ℝ) := by
    exact_mod_cast (by omega : (k : ℕ) + 1 ≤ 2 * ((k : ℕ) / 2 + 1))
  have ha : -R + (p : ℝ) * h0 ≤ -R + (k : ℝ) * h1 := by
    rw [hh]; nlinarith [(by positivity : 0 ≤ h1)]
  have hb : -R + ((k : ℕ) + 1 : ℝ) * h1 ≤ -R + ((p : ℕ) + 1 : ℝ) * h0 := by
    rw [hh]; nlinarith [(by positivity : 0 ≤ h1)]
  rw [dyadicBoxInterval_def] at ht ⊢; by_cases hp : (p : ℕ) + 1 < 2 ^ l
  · have hk_lt : (k : ℕ) + 1 < 2 ^ (l + 1) := by
      have hp_eq : (p : ℕ) = (k : ℕ) / 2 := rfl
      have hpow : 2 ^ (l + 1) = 2 * 2 ^ l := by rw [pow_succ'];
      omega
    rw [ite_eq_left hk_lt] at ht; rw [ite_eq_left hp]; exact ⟨ha.trans ht.1, ht.2.trans_le hb⟩
  · rw [ite_eq_right hp]; split_ifs at ht <;>
      [exact ⟨ha.trans ht.1, ht.2.le.trans hb⟩; exact ⟨ha.trans ht.1, ht.2.trans hb⟩]

/-- Axis-aligned sub-cube of `MeasureTheory.dyadicBoxShell d m` at refinement level `l`. -/
def dyadicSubCube (d m l : ℕ) (i : Fin d → Fin (2 ^ l)) : Set (EuclideanSpace ℝ (Fin d)) :=
  dyadicBoxShell d m ∩ {x | ∀ j : Fin d, x j ∈ dyadicBoxInterval m l (i j)}

/-- Definitional equation for `MeasureTheory.dyadicSubCube`. -/
theorem dyadicSubCube_def (d m l : ℕ) (i : Fin d → Fin (2 ^ l)) : dyadicSubCube d m l i =
    dyadicBoxShell d m ∩
      {x : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, x j ∈ dyadicBoxInterval m l (i j)} := by rfl

/-- Every `MeasureTheory.dyadicSubCube` lies inside its ambient `dyadicBoxShell d m`. -/
theorem dyadicSubCube_subset_dyadicBoxShell (d m l : ℕ) (i : Fin d → Fin (2 ^ l)) :
    dyadicSubCube d m l i ⊆ dyadicBoxShell d m := inter_subset_left

/-- Every `MeasureTheory.dyadicSubCube` is Borel measurable. -/
theorem measurableSet_dyadicSubCube (d m l : ℕ) (i : Fin d → Fin (2 ^ l)) :
    MeasurableSet (dyadicSubCube d m l i) := by
  rw [dyadicSubCube_def, show {x : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d,
    x j ∈ dyadicBoxInterval m l (i j)} =
      ⋂ j : Fin d, (EuclideanSpace.proj j) ⁻¹' dyadicBoxInterval m l (i j) by ext x; simp]
  exact (measurableSet_dyadicBoxShell d m).inter (MeasurableSet.iInter fun j ↦
    (measurableSet_dyadicBoxInterval m l (i j)).preimage
      (EuclideanSpace.proj j).continuous.measurable)

/-- At fixed `(d, m, l)`, the sub-cubes `MeasureTheory.dyadicSubCube d m l i` are pairwise
disjoint. -/
theorem pairwise_disjoint_dyadicSubCube (d m l : ℕ) :
    Pairwise (Disjoint on dyadicSubCube d m l) := by
  intro i₁ i₂ hne; rw [onFun, Set.disjoint_left]; intro x hx₁ hx₂
  obtain ⟨j, hj⟩ := (by by_contra h; push Not at h; exact hne (funext h) : ∃ j, i₁ j ≠ i₂ j)
  exact (pairwise_disjoint_dyadicBoxInterval m l hj).notMem_of_mem_left (hx₁.2 j) (hx₂.2 j)

/-- At fixed `(d, m, l)`, the sub-cubes `MeasureTheory.dyadicSubCube d m l i` partition
`dyadicBoxShell d m`. -/
theorem iUnion_dyadicSubCube (d m l : ℕ) :
    (⋃ i : Fin d → Fin (2 ^ l), dyadicSubCube d m l i) = dyadicBoxShell d m := by
  refine subset_antisymm (iUnion_subset fun i ↦ dyadicSubCube_subset_dyadicBoxShell d m l i) ?_
  intro x hx
  have hcoord : ∀ j : Fin d, ∃ k : Fin (2 ^ l), x j ∈ dyadicBoxInterval m l k := fun j ↦ by
    have hmem : x j ∈ Set.Icc (-((2 : ℝ) ^ m)) ((2 : ℝ) ^ m) :=
      mem_Icc.2 (abs_le.1 (mem_closedBox_iff.1 (dyadicBoxShell_subset_closedBox d m hx) j))
    rwa [← iUnion_dyadicBoxInterval m l, mem_iUnion] at hmem
  choose i hi using hcoord; exact mem_iUnion.2 ⟨i, hx, hi⟩

/-- Nestedness of `MeasureTheory.dyadicSubCube`: level `l + 1` refines level `l`. -/
theorem dyadicSubCube_succ_subset (d m l : ℕ) (i : Fin d → Fin (2 ^ (l + 1))) :
    dyadicSubCube d m (l + 1) i ⊆ dyadicSubCube d m l (fun j ↦ ⟨(i j : ℕ) / 2,
      Nat.div_lt_of_lt_mul (by simpa [pow_succ', mul_comm] using (i j).isLt)⟩) :=
  fun _ ⟨hxs, hxi⟩ ↦ ⟨hxs, fun j ↦ dyadicBoxInterval_succ_subset m l (i j) (hxi j)⟩

/-- Euclidean diameter bound on `MeasureTheory.dyadicSubCube`. -/
theorem dist_le_of_mem_dyadicSubCube {d m l : ℕ} {i : Fin d → Fin (2 ^ l)}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ dyadicSubCube d m l i)
    (hy : y ∈ dyadicSubCube d m l i) :
    dist x y ≤ Real.sqrt d * (2 : ℝ) ^ ((m : ℝ) + 1 - (l : ℝ)) := by
  rw [EuclideanSpace.dist_eq]
  refine (Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ sq_le_sq'
    (by linarith [dist_nonneg (x := x j) (y := y j),
      Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((m : ℝ) + 1 - (l : ℝ))])
    (by rw [Real.dist_eq]; exact abs_sub_le_of_mem_dyadicBoxInterval (hx.2 j) (hy.2 j)) :
    ∑ j : Fin d, dist (x j) (y j) ^ 2 ≤
      ∑ _j : Fin d, ((2 : ℝ) ^ ((m : ℝ) + 1 - (l : ℝ))) ^ 2)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg d),
    Real.sqrt_sq (Real.rpow_nonneg (by norm_num) _)]

end DyadicShells

/-! ### 3. Pointwise Kantorovich--Rubinstein dyadic-shell bound -/

section PointwiseDyadicKR

private noncomputable def cellCenter (d m l : ℕ) (i : Fin d → Fin (2 ^ l)) :
    EuclideanSpace ℝ (Fin d) := by
  classical exact if l = 0 then 0
    else if h : (dyadicSubCube d m l i).Nonempty then Classical.choose h else 0

private lemma cellCenter_mem {d m l : ℕ} (hl : 1 ≤ l) {i : Fin d → Fin (2 ^ l)}
    (h : (dyadicSubCube d m l i).Nonempty) : cellCenter d m l i ∈ dyadicSubCube d m l i := by
  classical
  dsimp only [cellCenter]; rw [ite_eq_right (by omega : l ≠ 0)]; split_ifs
  exact Classical.choose_spec h

private noncomputable def parentCellIdx {d k : ℕ}
    (i : Fin d → Fin (2 ^ (k + 1))) : Fin d → Fin (2 ^ k) := fun j ↦
  ⟨(i j : ℕ) / 2, Nat.div_lt_of_lt_mul (by simpa [pow_succ', mul_comm] using (i j).isLt)⟩

private lemma setIntegral_sub_setIntegral_le_of_bound {E : Type*} [MeasurableSpace E]
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {S : Set E} (hS : MeasurableSet S)
    {g : E → ℝ} {B : ℝ} (hgμ : IntegrableOn g S μ) (hgν : IntegrableOn g S ν)
    (hg_le : ∀ x ∈ S, |g x| ≤ B) :
    ∫ x in S, g x ∂μ - ∫ x in S, g x ∂ν ≤ B * (μ.real S + ν.real S) := by
  have hb : ∀ (ρ : Measure E) [IsFiniteMeasure ρ], IntegrableOn g S ρ →
      |∫ x in S, g x ∂ρ| ≤ B * ρ.real S := fun ρ _ hρ ↦
    (by simpa only [Real.norm_eq_abs] using abs_integral_le_integral_abs :
      |∫ x in S, g x ∂ρ| ≤ ∫ x in S, |g x| ∂ρ).trans
      ((setIntegral_mono_on hρ.abs (integrableOn_const (hs := measure_ne_top ρ S)) hS
        hg_le).trans_eq (by rw [setIntegral_const, smul_eq_mul, mul_comm]))
  linarith [(abs_le.1 (hb μ hgμ)).2, (abs_le.1 (hb ν hgν)).1]

private noncomputable def dyadicFBar (d m : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (l : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if l = 0 then 0 else ∑ i : Fin d → Fin (2 ^ l),
    (dyadicSubCube d m l i).indicator (fun _ ↦ f (cellCenter d m l i)) x

private lemma integrable_dyadicFBar (d m : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ρ] (l : ℕ) :
    Integrable (dyadicFBar d m f l) ρ := by
  unfold dyadicFBar; split_ifs
  · exact integrable_const 0
  · exact integrable_finsetSum _ fun i _ ↦ (integrableOn_const
      (hs := measure_ne_top ρ _)).integrable_indicator (measurableSet_dyadicSubCube d m l i)

private lemma dyadicFBar_eval {d m : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) {l : ℕ} (hl : 1 ≤ l)
    {i : Fin d → Fin (2 ^ l)} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ dyadicSubCube d m l i) :
    dyadicFBar d m f l x = f (cellCenter d m l i) := by
  unfold dyadicFBar; rw [ite_eq_right (by omega : l ≠ 0), Finset.sum_eq_single i]
  · simp [hx]
  · intro j _ hji
    exact indicator_of_notMem ((pairwise_disjoint_dyadicSubCube d m l hji).notMem_of_mem_right hx) _
  · intro hi; exact absurd (Finset.mem_univ i) hi


private lemma dyadicBoxShell_kr_step (d L m : ℕ)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LipschitzWith 1 f) (hf0 : f 0 = 0)
    (hfμ : Integrable f μ) (hfν : Integrable f ν) :
    ∫ x in dyadicBoxShell d m, f x ∂μ - ∫ x in dyadicBoxShell d m, f x ∂ν ≤ Real.sqrt d *
      (2 : ℝ) ^ (m + 1) * ((2 : ℝ) ^ (-(L : ℝ)) * (μ.real (dyadicBoxShell d m) +
        ν.real (dyadicBoxShell d m)) + ∑ l ∈ Finset.Icc 1 L, (2 : ℝ) ^ (-((l : ℝ) - 1)) *
        ∑ i : Fin d → Fin (2 ^ l),
          |μ.real (dyadicSubCube d m l i) - ν.real (dyadicSubCube d m l i)|) := by
  let fBar := dyadicFBar d m f
  have hsplit_int : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ρ],
      Integrable f ρ → ∫ x in dyadicBoxShell d m, f x ∂ρ = ∫ x in dyadicBoxShell d m,
        (f x - fBar L x) ∂ρ + ∑ l ∈ Finset.Icc 1 L, ∫ x in dyadicBoxShell d m,
          (fBar l x - fBar (l - 1) x) ∂ρ := fun ρ _ hfρ ↦ by
    have hsum : ∀ x, ∑ l ∈ Finset.Icc 1 L, (fBar l x - fBar (l - 1) x) = fBar L x := fun x ↦ by
      induction L with
      | zero => simp [fBar, dyadicFBar]
      | succ k ih =>
          rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
            ext a; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
            Finset.sum_insert (by simp)]; simp only [Nat.add_sub_cancel] at ih ⊢; rw [ih]; ring
    have h2 : ∀ l ∈ Finset.Icc 1 L, IntegrableOn (fun x ↦ fBar l x - fBar (l - 1) x)
        (dyadicBoxShell d m) ρ := fun l _ ↦
      ((integrable_dyadicFBar d m f ρ l).sub (integrable_dyadicFBar d m f ρ (l - 1))).integrableOn
    rw [setIntegral_congr_fun (measurableSet_dyadicBoxShell d m) fun x _ ↦
        (by rw [hsum x]; ring : f x = (f x - fBar L x) + ∑ l ∈ Finset.Icc 1 L,
          (fBar l x - fBar (l - 1) x)),
      integral_add (f := fun x ↦ f x - fBar L x) (hfρ.sub
        (integrable_dyadicFBar d m f ρ L)).integrableOn (integrable_finsetSum _ h2),
      integral_finsetSum _ h2]
  have hres := setIntegral_sub_setIntegral_le_of_bound μ ν (measurableSet_dyadicBoxShell d m)
    (g := fun x ↦ f x - fBar L x) (B := Real.sqrt d * (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (-(L : ℝ)))
    (hfμ.sub (integrable_dyadicFBar d m f μ L)).integrableOn
    (hfν.sub (integrable_dyadicFBar d m f ν L)).integrableOn fun x hx ↦ by
      rcases eq_or_ne L 0 with rfl | hL0
      · simp only [fBar, dyadicFBar, ↓reduceIte, sub_zero, Nat.cast_zero, neg_zero, Real.rpow_zero,
          mul_one]
        exact (by simpa [Real.dist_eq, hf0, dist_zero_right] using hf.dist_le_mul x 0 :
          |f x| ≤ ‖x‖).trans ((norm_le_of_mem_dyadicBoxShell hx).trans (mul_le_mul_of_nonneg_left
            (by rw [pow_succ]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m])
            (Real.sqrt_nonneg _)))
      · have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.2 hL0
        obtain ⟨i, hxi⟩ := mem_iUnion.1 (by rwa [iUnion_dyadicSubCube] :
          x ∈ ⋃ i : Fin d → Fin (2 ^ L), dyadicSubCube d m L i)
        rw [show fBar L x = f (cellCenter d m L i) from dyadicFBar_eval f hL1 hxi]
        refine (by simpa [Real.dist_eq] using hf.dist_le_mul x (cellCenter d m L i) :
          |f x - f (cellCenter d m L i)| ≤ dist x (cellCenter d m L i)).trans
          ((dist_le_of_mem_dyadicSubCube hxi (cellCenter_mem hL1 ⟨x, hxi⟩)).trans_eq ?_)
        rw [mul_assoc, ← Real.rpow_natCast (2 : ℝ) (m + 1), ← Real.rpow_add (by norm_num)]
        push_cast; ring_nf
  have hlevel : ∀ l ∈ Finset.Icc 1 L,
      ∫ x in dyadicBoxShell d m, (fBar l x - fBar (l - 1) x) ∂μ -
        ∫ x in dyadicBoxShell d m, (fBar l x - fBar (l - 1) x) ∂ν ≤ Real.sqrt d *
        (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (-((l : ℝ) - 1)) * ∑ i : Fin d → Fin (2 ^ l),
          |μ.real (dyadicSubCube d m l i) - ν.real (dyadicSubCube d m l i)| := fun l hl ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.1 hl).1)
    have hdecomp : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ρ],
        ∫ x in dyadicBoxShell d m, (fBar (k + 1) x - fBar k x) ∂ρ =
          ∑ i : Fin d → Fin (2 ^ (k + 1)),
            ∫ x in dyadicSubCube d m (k + 1) i, (fBar (k + 1) x - fBar k x) ∂ρ := fun ρ _ ↦ by
      rw [← iUnion_dyadicSubCube d m (k + 1)]
      exact integral_iUnion_fintype (fun i ↦ measurableSet_dyadicSubCube d m (k + 1) i)
        (pairwise_disjoint_dyadicSubCube d m (k + 1)) fun _ ↦ ((integrable_dyadicFBar d m f ρ
          (k + 1)).sub (integrable_dyadicFBar d m f ρ k)).integrableOn
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    rw [hdecomp μ, hdecomp ν, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rcases Set.eq_empty_or_nonempty (dyadicSubCube d m (k + 1) i) with hempty | hne
    · rw [hempty]; simp
    · let c_diff : ℝ := match k with
        | 0 => f (cellCenter d m 1 i)
        | k' + 1 => f (cellCenter d m (k' + 2) i) - f (cellCenter d m (k' + 1) (parentCellIdx i))
      have hbound_c : |c_diff| ≤ Real.sqrt d * (2 : ℝ) ^ (m + 1) *
          (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) - 1)) := by
        cases k with
        | zero =>
            refine (by simpa [c_diff, Real.dist_eq, hf0, dist_zero_right] using
              hf.dist_le_mul (cellCenter d m 1 i) 0 : |c_diff| ≤ ‖cellCenter d m 1 i‖).trans
              ((norm_le_of_mem_dyadicBoxShell (dyadicSubCube_subset_dyadicBoxShell d m 1 i
                (cellCenter_mem le_rfl hne))).trans ?_)
            simp only [zero_add, Nat.cast_one, sub_self, neg_zero, Real.rpow_zero, mul_one]
            exact mul_le_mul_of_nonneg_left (by
              rw [pow_succ]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m])
              (Real.sqrt_nonneg _)
        | succ k' =>
            have hci_p := dyadicSubCube_succ_subset d m (k' + 1) i (cellCenter_mem (by omega) hne)
            refine (by simpa [c_diff, Real.dist_eq] using hf.dist_le_mul _ _ :
              |c_diff| ≤ dist (cellCenter d m (k' + 2) i) (cellCenter d m (k' + 1)
                (parentCellIdx i))).trans ((dist_le_of_mem_dyadicSubCube hci_p
                (cellCenter_mem (by omega : 1 ≤ k' + 1) ⟨_, hci_p⟩)).trans_eq ?_)
            rw [mul_assoc, ← Real.rpow_natCast (2 : ℝ) (m + 1), ← Real.rpow_add (by norm_num)]
            push_cast; ring_nf
      have hint_eq : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ρ],
          ∫ x in dyadicSubCube d m (k + 1) i, (fBar (k + 1) x - fBar k x) ∂ρ =
            c_diff * ρ.real (dyadicSubCube d m (k + 1) i) := fun ρ _ ↦ by
        rw [setIntegral_congr_fun (measurableSet_dyadicSubCube d m (k + 1) i)
          (g := fun _ ↦ c_diff) fun x hx ↦ by
            cases k with
            | zero =>
                dsimp only [fBar]; rw [dyadicFBar_eval f le_rfl hx]
                dsimp only [dyadicFBar, c_diff]; rw [ite_eq_left rfl, sub_zero]
            | succ k' =>
                dsimp only [fBar]; rw [dyadicFBar_eval f (by omega) hx,
                  dyadicFBar_eval f (by omega) (dyadicSubCube_succ_subset d m (k' + 1) i hx)]; rfl,
          setIntegral_const, smul_eq_mul, mul_comm]
      rw [hint_eq μ, hint_eq ν, ← mul_sub]
      exact (le_abs_self _).trans (le_of_eq_of_le (abs_mul _ _)
        (mul_le_mul_of_nonneg_right hbound_c (abs_nonneg _)))
  rw [hsplit_int μ hfμ, hsplit_int ν hfν]
  have hsum_bd := (Finset.sum_sub_distrib _ _).symm.trans_le (Finset.sum_le_sum hlevel)
  have hring : Real.sqrt d * (2 : ℝ) ^ (m + 1) * ((2 : ℝ) ^ (-(L : ℝ)) *
        (μ.real (dyadicBoxShell d m) + ν.real (dyadicBoxShell d m)) + ∑ l ∈ Finset.Icc 1 L,
          (2 : ℝ) ^ (-((l : ℝ) - 1)) * ∑ i : Fin d → Fin (2 ^ l),
            |μ.real (dyadicSubCube d m l i) - ν.real (dyadicSubCube d m l i)|) =
      Real.sqrt d * (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (-(L : ℝ)) * (μ.real (dyadicBoxShell d m) +
        ν.real (dyadicBoxShell d m)) + ∑ l ∈ Finset.Icc 1 L, Real.sqrt d * (2 : ℝ) ^ (m + 1) *
          (2 : ℝ) ^ (-((l : ℝ) - 1)) * ∑ i : Fin d → Fin (2 ^ l),
            |μ.real (dyadicSubCube d m l i) - ν.real (dyadicSubCube d m l i)| := by
    rw [mul_add, Finset.mul_sum, ← mul_assoc]; congr 1
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  linarith [hres, hsum_bd, hring]

/-- **Pointwise deterministic dyadic-shell Kantorovich--Rubinstein bound.** -/
theorem wassersteinEDist_one_le_tsum_dyadicBoxShell (d L : ℕ)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    TauCeti.wassersteinEDist 1 μ ν ≤ ∑' m : ℕ, ENNReal.ofReal (Real.sqrt d * (2 : ℝ) ^ (m + 1) *
      ((2 : ℝ) ^ (-(L : ℝ)) * (μ.real (dyadicBoxShell d m) + ν.real (dyadicBoxShell d m)) +
        ∑ l ∈ Finset.Icc 1 L, (2 : ℝ) ^ (-((l : ℝ) - 1)) * ∑ i : Fin d → Fin (2 ^ l),
          |μ.real (dyadicSubCube d m l i) - ν.real (dyadicSubCube d m l i)|)) := by
  rw [TauCeti.wassersteinEDist_one_eq_iSup_apply_eq_zero hμ hν 0]
  refine iSup₂_le fun f hf ↦ iSup_le fun hf0 ↦ ?_
  have hfμ := hμ.integrable_of_lipschitzWith hf; have hfν := hν.integrable_of_lipschitzWith hf
  have hsum : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d))), Integrable f ρ →
      HasSum (fun m : ℕ ↦ ∫ x in dyadicBoxShell d m, f x ∂ρ) (∫ x, f x ∂ρ) := fun ρ hρ ↦ by
    simpa only [iUnion_dyadicBoxShell, Measure.restrict_univ] using hasSum_integral_iUnion
      (measurableSet_dyadicBoxShell d) (pairwise_disjoint_dyadicBoxShell d)
      (by simpa only [iUnion_dyadicBoxShell] using hρ.integrableOn)
  let b : ℕ → ℝ := fun m ↦ Real.sqrt d * (2 : ℝ) ^ (m + 1) *
    ((2 : ℝ) ^ (-(L : ℝ)) * (μ.real (dyadicBoxShell d m) + ν.real (dyadicBoxShell d m)) +
      ∑ l ∈ Finset.Icc 1 L, (2 : ℝ) ^ (-((l : ℝ) - 1)) * ∑ i : Fin d → Fin (2 ^ l),
        |μ.real (dyadicSubCube d m l i) - ν.real (dyadicSubCube d m l i)|)
  refine le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp
    ((hsum μ hfμ).sub (hsum ν hfν))) (Eventually.of_forall fun s ↦ ?_)
  refine (ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun m _ ↦
    dyadicBoxShell_kr_step d L m μ ν hf hf0 hfμ hfν)).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun m _ ↦ mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (by positivity)) (add_nonneg (mul_nonneg (by positivity)
      (add_nonneg measureReal_nonneg measureReal_nonneg)) (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))), tsum_eq_iSup_sum]
  exact le_iSup (fun t : Finset ℕ ↦ ∑ m ∈ t, ENNReal.ofReal (b m)) s

end PointwiseDyadicKR

/-! ### 4. Product-measure Cauchy--Schwarz and variance orthogonality -/

section ProductVariance

/-- Integral Cauchy--Schwarz inequality `(∫ u * v)^2 ≤ (∫ u^2) * (∫ v^2)` for square-integrable
functions. -/
theorem integral_mul_sq_le_of_integrable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {u v : Ω → ℝ} (hu2 : Integrable (fun ω ↦ u ω ^ 2) P)
    (hv2 : Integrable (fun ω ↦ v ω ^ 2) P) (huv : Integrable (fun ω ↦ u ω * v ω) P) :
    (∫ ω, u ω * v ω ∂P) ^ 2 ≤ (∫ ω, u ω ^ 2 ∂P) * (∫ ω, v ω ^ 2 ∂P) := by
  let a : ℝ := ∫ ω, u ω ^ 2 ∂P; let b : ℝ := ∫ ω, u ω * v ω ∂P; let c : ℝ := ∫ ω, v ω ^ 2 ∂P
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * a - 2 * t * b + c := fun t ↦ by
    have h0 : 0 ≤ ∫ ω, ((t ^ 2 * u ω ^ 2 - 2 * t * (u ω * v ω)) + v ω ^ 2) ∂P := integral_nonneg
      fun ω ↦ by rw [show (t ^ 2 * u ω ^ 2 - 2 * t * (u ω * v ω)) + v ω ^ 2 =
        (t * u ω - v ω) ^ 2 by ring]; exact sq_nonneg _
    rwa [integral_add (f := fun ω ↦ t ^ 2 * u ω ^ 2 - 2 * t * (u ω * v ω))
        ((hu2.const_mul (t ^ 2)).sub (huv.const_mul (2 * t))) hv2,
      integral_sub (f := fun ω ↦ t ^ 2 * u ω ^ 2) (hu2.const_mul (t ^ 2)) (huv.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at h0
  rcases eq_or_lt_of_le (integral_nonneg fun _ ↦ sq_nonneg _ : 0 ≤ a) with ha0 | ha_pos
  · have hb0 : b = 0 := by
      by_contra hb
      have h1 := hquad ((c + 1) / (2 * b)); have ha0' : a = 0 := ha0.symm; rw [ha0'] at h1
      linarith [show ((c + 1) / (2 * b)) ^ 2 * 0 - 2 * ((c + 1) / (2 * b)) * b + c = -1 by
        field_simp; ring]
    change b ^ 2 ≤ a * c; dsimp only [a]; rw [hb0, ← ha0]; norm_num
  · have h1 := hquad (b / a)
    rw [show (b / a) ^ 2 * a - 2 * (b / a) * b + c = c - b ^ 2 / a by field_simp; ring] at h1
    change b ^ 2 ≤ a * c; rw [mul_comm]; exact (div_le_iff₀ ha_pos).1 (by linarith)

private lemma integral_pi_mul_eq_zero_of_ne {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] {f : X → ℝ}
    (hf0 : ∫ y, f y ∂μ = 0) {j k : ι} (hjk : j ≠ k) :
    ∫ x : ι → X, f (x j) * f (x k) ∂(Measure.pi fun _ : ι ↦ μ) = 0 := by
  classical
  let h : ι → X → ℝ := fun i y ↦ if i = j then f y else if i = k then f y else 1
  have hpt : ∀ x : ι → X, f (x j) * f (x k) = ∏ i : ι, h i (x i) := fun x ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), ← Finset.mul_prod_erase
      (Finset.univ.erase j) _ (Finset.mem_erase.2 ⟨hjk.symm, Finset.mem_univ k⟩)]
    have hrest : ∏ i ∈ (Finset.univ.erase j).erase k, h i (x i) = 1 := Finset.prod_eq_one
      fun i hi ↦ by
        simp [h, (Finset.mem_erase.1 hi).1, (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1]
    simp [h, hjk.symm, hrest]
  simp_rw [hpt, integral_fintype_prod_eq_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h, hf0])

/-- Variance of a sum of i.i.d. zero-mean square-integrable coordinates under product measure. -/
theorem integral_pi_sum_sq_eq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] {f : X → ℝ}
    (hf2 : Integrable (fun y ↦ f y ^ 2) μ) (hf0 : ∫ y, f y ∂μ = 0)
    (hprod : ∀ j k : ι, Integrable (fun x : ι → X ↦ f (x j) * f (x k))
      (Measure.pi fun _ : ι ↦ μ)) :
    ∫ x : ι → X, (∑ j : ι, f (x j)) ^ 2 ∂(Measure.pi fun _ : ι ↦ μ) =
      (Fintype.card ι : ℝ) * ∫ y, f y ^ 2 ∂μ := by
  have hsq : ∀ x : ι → X, (∑ j : ι, f (x j)) ^ 2 = ∑ j : ι, ∑ k : ι, f (x j) * f (x k) :=
    fun x ↦ by rw [sq, Finset.sum_mul]; simp only [Finset.mul_sum]
  simp_rw [hsq]; rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hprod j k]
  have hsum : ∑ j : ι, ∫ x : ι → X, ∑ k : ι, f (x j) * f (x k) ∂(Measure.pi fun _ : ι ↦ μ) =
      ∑ _j : ι, ∫ y, f y ^ 2 ∂μ := Finset.sum_congr rfl fun j _ ↦ by
    rw [integral_finsetSum _ fun k _ ↦ hprod j k, Finset.sum_eq_single j
      (fun k _ hkj ↦ integral_pi_mul_eq_zero_of_ne μ hf0 hkj.symm) (by simp)]
    simp_rw [← sq]; exact integral_comp_eval (μ := fun _ : ι ↦ μ) hf2.aestronglyMeasurable
  rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]


end ProductVariance

end MeasureTheory

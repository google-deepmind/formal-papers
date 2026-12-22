/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.Data.Fin.Tuple.OrderStatistic

/-!
# Univariate Trimmed Mean: Estimators, Equivariance, and Deterministic Robustness

This module defines the sample-splitting univariate Lugosi–Mendelson trimmed mean estimator on
finite samples `Fin M → ℝ`, establishing interval clipping and empirical quantile APIs,
measurability and equivariance laws, good-inlier sets, and deterministic adversarial invariance
under strong and Huber contamination.

## Main declarations

* `ProbabilityTheory.clipInterval`, `ProbabilityTheory.firstHalfSample`,
  `ProbabilityTheory.secondHalfSample`, `ProbabilityTheory.trimLowerIdx`,
  `ProbabilityTheory.trimUpperIdx`, `ProbabilityTheory.trimLowerQuantile`,
  `ProbabilityTheory.trimUpperQuantile`: interval truncation, sample splitting, and empirical
  quantile endpoints.
* `ProbabilityTheory.trimmedMeanSC`, `ProbabilityTheory.huberTrimLevel`,
  `ProbabilityTheory.trimmedMeanHuber`, `ProbabilityTheory.trimmedMeanSCConst`,
  `ProbabilityTheory.trimmedMeanHuberConst`: strong-contamination and Huber-contamination trimmed
  mean estimators, measurability, shift equivariance, positive homogeneity, and negation symmetry.
* `ProbabilityTheory.trimSCGoodSet`, `ProbabilityTheory.trimHuberGoodSet`,
  `ProbabilityTheory.abs_trimmedMeanSC_sub_le_of_mem_trimSCGoodSet`,
  `ProbabilityTheory.abs_trimmedMeanHuber_sub_le_of_mem_trimHuberGoodSet`: measurable good-inlier
  sets and deterministic adversarial robustness guarantees.

## References

* Sreejeet Maity, Aritra Mitra, *Corruption-Tolerant Asynchronous Q-Learning with Near-Optimal
  Rates*, arXiv:2509.08933 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Interval clipping, sample splitting, and empirical quantile endpoints -/

section ClipAndQuantiles

/-- Truncation of `x : ℝ` onto `[a, b]`, defined by `max a (min b x)`. -/
def clipInterval (a b x : ℝ) : ℝ := max a (min b x)

/-- Definitional unfolding of `ProbabilityTheory.clipInterval`. -/
theorem clipInterval_def (a b x : ℝ) : clipInterval a b x = max a (min b x) := (rfl)

/-- Clipping a point inside `[a, b]` leaves it unchanged. -/
theorem clipInterval_eq_self {a b x : ℝ} (hax : a ≤ x) (hxb : x ≤ b) :
    clipInterval a b x = x := by
  rw [clipInterval_def, min_eq_right hxb, max_eq_right hax]

/-- Clipping a point below `a` returns `a`. -/
theorem clipInterval_eq_left {a b x : ℝ} (hxa : x ≤ a) : clipInterval a b x = a := by
  rw [clipInterval_def, max_eq_left ((min_le_right b x).trans hxa)]

/-- Clipping a point above `b` when `a ≤ b` returns `b`. -/
theorem clipInterval_eq_right {a b x : ℝ} (hab : a ≤ b) (hbx : b ≤ x) :
    clipInterval a b x = b := by
  rw [clipInterval_def, min_eq_left hbx, max_eq_right hab]

/-- Every clipped value is at least the lower endpoint `a`. -/
theorem le_clipInterval (a b x : ℝ) : a ≤ clipInterval a b x := le_max_left a (min b x)

/-- When `a ≤ b`, every clipped value is at most the upper endpoint `b`. -/
theorem clipInterval_le {a b : ℝ} (hab : a ≤ b) (x : ℝ) : clipInterval a b x ≤ b :=
  max_le hab (min_le_left b x)

/-- When `a ≤ b`, `|clipInterval a b x| ≤ max |a| |b|`. -/
theorem abs_clipInterval_le {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    |clipInterval a b x| ≤ max |a| |b| :=
  abs_le.mpr
    ⟨(neg_le_neg (le_max_left |a| |b|)).trans ((neg_abs_le a).trans (le_clipInterval a b x)),
     (clipInterval_le hab x).trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩

/-- When `a ≤ b`, `|clipInterval a b x - c| ≤ max |a - c| |b - c|`. -/
theorem abs_clipInterval_sub_le {a b : ℝ} (hab : a ≤ b) (c x : ℝ) :
    |clipInterval a b x - c| ≤ max |a - c| |b - c| :=
  abs_le.mpr
    ⟨(neg_le_neg (le_max_left |a - c| |b - c|)).trans
      ((neg_abs_le (a - c)).trans (sub_le_sub_right (le_clipInterval a b x) c)),
     (sub_le_sub_right (clipInterval_le hab x) c).trans
      ((le_abs_self (b - c)).trans (le_max_right |a - c| |b - c|))⟩

/-- Joint monotonicity of `ProbabilityTheory.clipInterval` in endpoints and argument. -/
theorem clipInterval_mono {a₁ a₂ b₁ b₂ x₁ x₂ : ℝ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂)
    (hx : x₁ ≤ x₂) :
    clipInterval a₁ b₁ x₁ ≤ clipInterval a₂ b₂ x₂ := max_le_max ha (min_le_min hb hx)

/-- Monotonicity of `ProbabilityTheory.clipInterval a b` in its third argument. -/
theorem monotone_clipInterval (a b : ℝ) : Monotone (clipInterval a b) :=
  fun _ _ hx ↦ clipInterval_mono le_rfl le_rfl hx

/-- Translation equivariance of `ProbabilityTheory.clipInterval`. -/
theorem clipInterval_add_const (a b x c : ℝ) :
    clipInterval (a + c) (b + c) (x + c) = clipInterval a b x + c := by
  simp only [clipInterval_def, min_add_add_right, max_add_add_right]

/-- Positive homogeneity of `ProbabilityTheory.clipInterval`. -/
theorem clipInterval_const_mul {c : ℝ} (hc : 0 ≤ c) (a b x : ℝ) :
    clipInterval (c * a) (c * b) (c * x) = c * clipInterval a b x := by
  simp only [clipInterval_def, mul_min_of_nonneg _ _ hc, mul_max_of_nonneg _ _ hc]

/-- Reflection symmetry of `ProbabilityTheory.clipInterval` when `a ≤ b`. -/
theorem clipInterval_neg {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    clipInterval (-b) (-a) (-x) = -clipInterval a b x := by
  rcases le_total x a with hxa | hax
  · rw [clipInterval_eq_left hxa, clipInterval_eq_right (neg_le_neg hab) (neg_le_neg hxa)]
  · rcases le_total x b with hxb | hbx
    · rw [clipInterval_eq_self hax hxb, clipInterval_eq_self (neg_le_neg hxb) (neg_le_neg hax)]
    · rw [clipInterval_eq_right hab hbx, clipInterval_eq_left (neg_le_neg hbx)]

/-- Joint Borel measurability of `ProbabilityTheory.clipInterval`. -/
@[fun_prop]
theorem measurable_clipInterval :
    Measurable (fun p : ℝ × ℝ × ℝ ↦ clipInterval p.1 p.2.1 p.2.2) := by
  unfold clipInterval; fun_prop

/-- Composition measurability of `ProbabilityTheory.clipInterval`. -/
@[fun_prop]
theorem Measurable.clipInterval {Ω : Type*} [MeasurableSpace Ω] {a b x : Ω → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hx : Measurable x) :
    Measurable (fun ω ↦ clipInterval (a ω) (b ω) (x ω)) :=
  measurable_clipInterval.comp (ha.prodMk (hb.prodMk hx))

/-- First half of a finite sample `x : Fin M → ℝ`. -/
def firstHalfSample {M : ℕ} (x : Fin M → ℝ) : Fin (M / 2) → ℝ :=
  fun i ↦ x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.div_le_self M 2)⟩

/-- Definitional unfolding of `ProbabilityTheory.firstHalfSample`. -/
theorem firstHalfSample_def {M : ℕ} (x : Fin M → ℝ) :
    firstHalfSample x = fun i ↦ x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.div_le_self M 2)⟩ := (rfl)

/-- Coordinate evaluation of `ProbabilityTheory.firstHalfSample`. -/
@[simp, grind =]
theorem firstHalfSample_apply {M : ℕ} (x : Fin M → ℝ) (i : Fin (M / 2)) :
    firstHalfSample x i = x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.div_le_self M 2)⟩ := (rfl)

/-- Second half of a finite sample `x : Fin M → ℝ`. -/
def secondHalfSample {M : ℕ} (x : Fin M → ℝ) : Fin (M - M / 2) → ℝ :=
  fun j ↦ x ⟨M / 2 + j.val, by omega⟩

/-- Definitional unfolding of `ProbabilityTheory.secondHalfSample`. -/
theorem secondHalfSample_def {M : ℕ} (x : Fin M → ℝ) :
    secondHalfSample x = fun j ↦ x ⟨M / 2 + j.val, by omega⟩ := (rfl)

/-- Coordinate evaluation of `ProbabilityTheory.secondHalfSample`. -/
@[simp, grind =]
theorem secondHalfSample_apply {M : ℕ} (x : Fin M → ℝ) (j : Fin (M - M / 2)) :
    secondHalfSample x j = x ⟨M / 2 + j.val, by omega⟩ := (rfl)

/-- Measurability of `ProbabilityTheory.firstHalfSample`. -/
@[fun_prop]
theorem measurable_firstHalfSample (M : ℕ) :
    Measurable (firstHalfSample : (Fin M → ℝ) → Fin (M / 2) → ℝ) :=
  measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _

/-- Measurability of `ProbabilityTheory.secondHalfSample`. -/
@[fun_prop]
theorem measurable_secondHalfSample (M : ℕ) :
    Measurable (secondHalfSample : (Fin M → ℝ) → Fin (M - M / 2) → ℝ) :=
  measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _

/-- Lower order-statistic index for trimming fraction `ζ` on `K₁ > 0` samples. -/
noncomputable def trimLowerIdx (K₁ : ℕ) (hK : 0 < K₁) (ζ : ℝ) : Fin K₁ :=
  ⟨min (Nat.floor (max ζ 0 * K₁)) ((K₁ - 1) / 2), by omega⟩

/-- Definitional unfolding of `ProbabilityTheory.trimLowerIdx`. -/
theorem trimLowerIdx_def (K₁ : ℕ) (hK : 0 < K₁) (ζ : ℝ) :
    trimLowerIdx K₁ hK ζ = ⟨min (Nat.floor (max ζ 0 * K₁)) ((K₁ - 1) / 2), by omega⟩ := (rfl)

/-- Complementary upper order-statistic index `K₁ - 1 - trimLowerIdx K₁ hK ζ`. -/
noncomputable def trimUpperIdx (K₁ : ℕ) (hK : 0 < K₁) (ζ : ℝ) : Fin K₁ :=
  ⟨K₁ - 1 - (trimLowerIdx K₁ hK ζ).val, by omega⟩

/-- Definitional unfolding of `ProbabilityTheory.trimUpperIdx`. -/
theorem trimUpperIdx_def (K₁ : ℕ) (hK : 0 < K₁) (ζ : ℝ) :
    trimUpperIdx K₁ hK ζ = ⟨K₁ - 1 - (trimLowerIdx K₁ hK ζ).val, by omega⟩ := (rfl)

/-- Natural-number value of `ProbabilityTheory.trimUpperIdx`. -/
theorem trimUpperIdx_val (K₁ : ℕ) (hK : 0 < K₁) (ζ : ℝ) :
    (trimUpperIdx K₁ hK ζ).val = K₁ - 1 - (trimLowerIdx K₁ hK ζ).val := (rfl)

/-- The lower trimming index is always at most the upper trimming index. -/
theorem trimLowerIdx_le_trimUpperIdx (K₁ : ℕ) (hK : 0 < K₁) (ζ : ℝ) :
    trimLowerIdx K₁ hK ζ ≤ trimUpperIdx K₁ hK ζ := by
  rw [Fin.le_iff_val_le_val, trimUpperIdx_val, trimLowerIdx_def]
  dsimp only
  omega

/-- When `0 ≤ ζ < 1 / 2`, the lower trimming index equals `Nat.floor (ζ * K₁)`. -/
theorem trimLowerIdx_val_eq_floor {K₁ : ℕ} (hK : 0 < K₁) {ζ : ℝ} (h0 : 0 ≤ ζ)
    (h1 : ζ < 1 / 2) :
    (trimLowerIdx K₁ hK ζ).val = Nat.floor (ζ * K₁) := by
  rw [trimLowerIdx_def]
  dsimp only
  rw [max_eq_left h0]
  refine min_eq_left ?_
  have hK_le : (K₁ : ℝ) ≤ 2 * (((K₁ - 1) / 2 + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : K₁ ≤ 2 * ((K₁ - 1) / 2 + 1))
  have hlt : ζ * (K₁ : ℝ) < (((K₁ - 1) / 2 + 1 : ℕ) : ℝ) := by
    calc ζ * (K₁ : ℝ) < (1 / 2 : ℝ) * (K₁ : ℝ) :=
          mul_lt_mul_of_pos_right h1 (Nat.cast_pos.mpr hK)
      _ ≤ (1 / 2 : ℝ) * (2 * (((K₁ - 1) / 2 + 1 : ℕ) : ℝ)) := by linarith
      _ = (((K₁ - 1) / 2 + 1 : ℕ) : ℝ) := by ring
  exact Nat.lt_succ_iff.mp ((Nat.floor_lt (mul_nonneg h0 (Nat.cast_nonneg K₁))).mpr hlt)

/-- Ordering and slack bounds for trimming indices and adversarial corruption counts. -/
theorem trimLowerIdx_margin_bounds {M : ℕ} (hM : 2 ≤ M) {η ζ : ℝ}
    (hη : 0 ≤ η) (h12η : 12 * η ≤ ζ) (hζ : ζ ≤ 1 / 4) :
    let K₁ := M / 2
    let hK₁ : 0 < K₁ := Nat.div_pos hM (by norm_num)
    let m := (trimLowerIdx K₁ hK₁ ζ).val
    let k := Nat.floor (η * M)
    k ≤ m ∧ m + k ≤ K₁ - 1 ∧ m + k ≤ K₁ - 1 - m - k ∧ K₁ - 1 - m + k ≤ K₁ - 1 := by
  intro K₁ hK₁ m k
  have hM_le : (M : ℝ) ≤ 3 * (K₁ : ℝ) := by exact_mod_cast (by omega : M ≤ 3 * K₁)
  have hζ0 : 0 ≤ ζ := (mul_nonneg (by norm_num) hη).trans h12η
  have hm_eq : m = Nat.floor (ζ * K₁) :=
    trimLowerIdx_val_eq_floor hK₁ hζ0 (hζ.trans_lt (by norm_num))
  have hk_real : (k : ℝ) ≤ (1 / 4 : ℝ) * (ζ * K₁) := by
    calc (k : ℝ) ≤ η * M := Nat.floor_le (mul_nonneg hη (Nat.cast_nonneg M))
      _ ≤ η * (3 * K₁) := mul_le_mul_of_nonneg_left hM_le hη
      _ = (1 / 4 : ℝ) * ((12 * η) * K₁) := by ring
      _ ≤ (1 / 4 : ℝ) * (ζ * K₁) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h12η (Nat.cast_nonneg K₁)) (by norm_num)
  have hkm : k ≤ m := by
    rw [hm_eq]
    exact Nat.floor_mono (by nlinarith [mul_nonneg hζ0 (Nat.cast_nonneg K₁)])
  have hmk_real : (m + k : ℝ) ≤ (5 / 16 : ℝ) * (K₁ : ℝ) := by
    have hm_le : (m : ℝ) ≤ ζ * K₁ := by
      rw [hm_eq]
      exact Nat.floor_le (mul_nonneg hζ0 (Nat.cast_nonneg K₁))
    have hζK : ζ * (K₁ : ℝ) ≤ (1 / 4 : ℝ) * (K₁ : ℝ) :=
      mul_le_mul_of_nonneg_right hζ (Nat.cast_nonneg K₁)
    linarith
  have h2mk : 2 * (m + k) ≤ K₁ - 1 := by
    rcases le_or_gt K₁ 2 with hK_small | hK_big
    · have hlt : ((m + k : ℕ) : ℝ) < ((1 : ℕ) : ℝ) := by
        have : (K₁ : ℝ) ≤ 2 := by exact_mod_cast hK_small
        push_cast; linarith
      have hmk0 : m + k < 1 := by exact_mod_cast hlt
      omega
    · have hK3 : (3 : ℝ) ≤ K₁ := by exact_mod_cast hK_big
      have hlt : ((2 * (m + k) : ℕ) : ℝ) < (K₁ : ℝ) := by push_cast; linarith
      have hnat : 2 * (m + k) < K₁ := by exact_mod_cast hlt
      omega
  omega

/-- Lower empirical quantile threshold computed on `firstHalfSample x` at level `ζ`. -/
noncomputable def trimLowerQuantile {M : ℕ} (ζ : ℝ) (x : Fin M → ℝ) : ℝ :=
  if hM : 0 < M / 2 then
    TauCeti.orderStatistic (trimLowerIdx (M / 2) hM ζ) (firstHalfSample x)
  else 0

/-- Definitional unfolding of `ProbabilityTheory.trimLowerQuantile`. -/
theorem trimLowerQuantile_def {M : ℕ} (ζ : ℝ) (x : Fin M → ℝ) :
    trimLowerQuantile ζ x = if hM : 0 < M / 2 then
      TauCeti.orderStatistic (trimLowerIdx (M / 2) hM ζ) (firstHalfSample x) else 0 := (rfl)

/-- Evaluation of `ProbabilityTheory.trimLowerQuantile` when `0 < M / 2`. -/
theorem trimLowerQuantile_of_pos {M : ℕ} (hM : 0 < M / 2) (ζ : ℝ) (x : Fin M → ℝ) :
    trimLowerQuantile ζ x =
      TauCeti.orderStatistic (trimLowerIdx (M / 2) hM ζ) (firstHalfSample x) := by
  rw [trimLowerQuantile_def, dite_eq_left_of_eq_true (eq_true hM)]

/-- Upper empirical quantile threshold computed on `firstHalfSample x` at level `ζ`. -/
noncomputable def trimUpperQuantile {M : ℕ} (ζ : ℝ) (x : Fin M → ℝ) : ℝ :=
  if hM : 0 < M / 2 then
    TauCeti.orderStatistic (trimUpperIdx (M / 2) hM ζ) (firstHalfSample x)
  else 0

/-- Definitional unfolding of `ProbabilityTheory.trimUpperQuantile`. -/
theorem trimUpperQuantile_def {M : ℕ} (ζ : ℝ) (x : Fin M → ℝ) :
    trimUpperQuantile ζ x = if hM : 0 < M / 2 then
      TauCeti.orderStatistic (trimUpperIdx (M / 2) hM ζ) (firstHalfSample x) else 0 := (rfl)

/-- Evaluation of `ProbabilityTheory.trimUpperQuantile` when `0 < M / 2`. -/
theorem trimUpperQuantile_of_pos {M : ℕ} (hM : 0 < M / 2) (ζ : ℝ) (x : Fin M → ℝ) :
    trimUpperQuantile ζ x =
      TauCeti.orderStatistic (trimUpperIdx (M / 2) hM ζ) (firstHalfSample x) := by
  rw [trimUpperQuantile_def, dite_eq_left_of_eq_true (eq_true hM)]

/-- Unconditional ordering `trimLowerQuantile ζ x ≤ trimUpperQuantile ζ x`. -/
theorem trimLowerQuantile_le_trimUpperQuantile {M : ℕ} (ζ : ℝ) (x : Fin M → ℝ) :
    trimLowerQuantile ζ x ≤ trimUpperQuantile ζ x := by
  simp only [trimLowerQuantile_def, trimUpperQuantile_def]
  split_ifs with hM
  · simp only [TauCeti.orderStatistic_def]
    exact Tuple.monotone_sort (firstHalfSample x)
      (trimLowerIdx_le_trimUpperIdx (M / 2) hM ζ)
  · exact le_rfl

/-- Borel measurability of `ProbabilityTheory.trimLowerQuantile ζ`. -/
@[fun_prop]
theorem measurable_trimLowerQuantile {M : ℕ} (ζ : ℝ) :
    Measurable (trimLowerQuantile (M := M) ζ) := by
  by_cases hM : 0 < M / 2
  · have heq : (trimLowerQuantile (M := M) ζ) = fun x ↦
        TauCeti.orderStatistic (trimLowerIdx (M / 2) hM ζ) (firstHalfSample x) := by
      ext x; simp [trimLowerQuantile_def, hM]
    rw [heq]; exact (TauCeti.measurable_orderStatistic _).comp (measurable_firstHalfSample M)
  · have heq : (trimLowerQuantile (M := M) ζ) = fun _ ↦ 0 := by
      ext x; simp [trimLowerQuantile_def, hM]
    rw [heq]; exact measurable_const

/-- Borel measurability of `ProbabilityTheory.trimUpperQuantile ζ`. -/
@[fun_prop]
theorem measurable_trimUpperQuantile {M : ℕ} (ζ : ℝ) :
    Measurable (trimUpperQuantile (M := M) ζ) := by
  by_cases hM : 0 < M / 2
  · have heq : (trimUpperQuantile (M := M) ζ) = fun x ↦
        TauCeti.orderStatistic (trimUpperIdx (M / 2) hM ζ) (firstHalfSample x) := by
      ext x; simp [trimUpperQuantile_def, hM]
    rw [heq]; exact (TauCeti.measurable_orderStatistic _).comp (measurable_firstHalfSample M)
  · have heq : (trimUpperQuantile (M := M) ζ) = fun _ ↦ 0 := by
      ext x; simp [trimUpperQuantile_def, hM]
    rw [heq]; exact measurable_const

private lemma orderStatistic_neg {K₁ : ℕ} (y : Fin K₁ → ℝ) (k : Fin K₁) :
    TauCeti.orderStatistic k (-y) =
      -TauCeti.orderStatistic ⟨K₁ - 1 - k.val, by omega⟩ y := by
  refine eq_of_forall_ge_iff fun t ↦ ?_
  rw [TauCeti.orderStatistic_le_iff, neg_le, ← not_lt, TauCeti.orderStatistic_lt_iff]
  dsimp only
  have hcard : (Finset.univ.filter fun i : Fin K₁ ↦ (-y) i ≤ t).card =
      (Finset.univ.filter fun i : Fin K₁ ↦ ¬ (y i < -t)).card := by
    congr 1; ext i; simp only [Pi.neg_apply, neg_le, not_lt]
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin K₁)))
    (p := fun i ↦ y i < -t)
  rw [Finset.card_univ, Fintype.card_fin] at hsum; omega

private lemma trimLowerQuantile_add_const {M : ℕ} (hM : 2 ≤ M) (ζ : ℝ) (x : Fin M → ℝ)
    (c : ℝ) :
    trimLowerQuantile ζ (fun i ↦ x i + c) = trimLowerQuantile ζ x + c := by
  have hK : 0 < M / 2 := Nat.div_pos hM (by norm_num)
  rw [trimLowerQuantile_of_pos hK, trimLowerQuantile_of_pos hK]
  exact TauCeti.orderStatistic_comp_of_monotone (fun t ↦ t + c) (monotone_id.add_const c) _ _

private lemma trimUpperQuantile_add_const {M : ℕ} (hM : 2 ≤ M) (ζ : ℝ) (x : Fin M → ℝ)
    (c : ℝ) :
    trimUpperQuantile ζ (fun i ↦ x i + c) = trimUpperQuantile ζ x + c := by
  have hK : 0 < M / 2 := Nat.div_pos hM (by norm_num)
  rw [trimUpperQuantile_of_pos hK, trimUpperQuantile_of_pos hK]
  exact TauCeti.orderStatistic_comp_of_monotone (fun t ↦ t + c) (monotone_id.add_const c) _ _

private lemma trimLowerQuantile_const_mul {M : ℕ} (ζ : ℝ) {c : ℝ} (hc : 0 ≤ c)
    (x : Fin M → ℝ) :
    trimLowerQuantile ζ (fun i ↦ c * x i) = c * trimLowerQuantile ζ x := by
  simp only [trimLowerQuantile_def]
  split_ifs
  · exact TauCeti.orderStatistic_comp_of_monotone (fun t ↦ c * t) (monotone_id.const_mul hc) _ _
  · simp

private lemma trimUpperQuantile_const_mul {M : ℕ} (ζ : ℝ) {c : ℝ} (hc : 0 ≤ c)
    (x : Fin M → ℝ) :
    trimUpperQuantile ζ (fun i ↦ c * x i) = c * trimUpperQuantile ζ x := by
  simp only [trimUpperQuantile_def]
  split_ifs
  · exact TauCeti.orderStatistic_comp_of_monotone (fun t ↦ c * t) (monotone_id.const_mul hc) _ _
  · simp

private lemma trimLowerQuantile_neg {M : ℕ} (ζ : ℝ) (x : Fin M → ℝ) :
    trimLowerQuantile ζ (-x) = -trimUpperQuantile ζ x := by
  simp only [trimLowerQuantile_def, trimUpperQuantile_def]
  split_ifs
  · have hneg : firstHalfSample (-x) = -firstHalfSample x := rfl
    rw [hneg, orderStatistic_neg]; rfl
  · simp

private lemma trimUpperQuantile_neg {M : ℕ} (ζ : ℝ) (x : Fin M → ℝ) :
    trimUpperQuantile ζ (-x) = -trimLowerQuantile ζ x := by
  have h := trimLowerQuantile_neg ζ (-x)
  rw [neg_neg] at h
  linarith

end ClipAndQuantiles

/-! ### Univariate trimmed mean estimators, equivariance, and constants -/

section Estimators

/-- Univariate sample-splitting Lugosi–Mendelson trimmed mean at trimming level `ζ`. -/
noncomputable def trimmedMeanSC {M : ℕ} (ζ : ℝ) (x : Fin M → ℝ) : ℝ :=
  if M < 2 then 0 else (1 / ((M - M / 2 : ℕ) : ℝ)) *
    ∑ j : Fin (M - M / 2),
      clipInterval (trimLowerQuantile ζ x) (trimUpperQuantile ζ x) (secondHalfSample x j)

/-- Definitional unfolding of `ProbabilityTheory.trimmedMeanSC`. -/
theorem trimmedMeanSC_def {M : ℕ} (ζ : ℝ) (x : Fin M → ℝ) :
    trimmedMeanSC ζ x = if M < 2 then 0 else (1 / ((M - M / 2 : ℕ) : ℝ)) *
      ∑ j : Fin (M - M / 2),
        clipInterval (trimLowerQuantile ζ x) (trimUpperQuantile ζ x)
          (secondHalfSample x j) := (rfl)

/-- Evaluation of `ProbabilityTheory.trimmedMeanSC` for `M < 2`. -/
theorem trimmedMeanSC_of_lt {M : ℕ} (hM : M < 2) (ζ : ℝ) (x : Fin M → ℝ) :
    trimmedMeanSC ζ x = 0 := by
  rw [trimmedMeanSC_def]; split_ifs; rfl

/-- Evaluation of `ProbabilityTheory.trimmedMeanSC` for `M ≥ 2`. -/
theorem trimmedMeanSC_of_ge {M : ℕ} (hM : 2 ≤ M) (ζ : ℝ) (x : Fin M → ℝ) :
    trimmedMeanSC ζ x = (1 / ((M - M / 2 : ℕ) : ℝ)) *
      ∑ j : Fin (M - M / 2),
        clipInterval (trimLowerQuantile ζ x) (trimUpperQuantile ζ x) (secondHalfSample x j) := by
  rw [trimmedMeanSC_def]; split_ifs <;> [omega; rfl]

/-- Adaptive trimming level for Huber contamination at rate `ε`, sample size `M`, and `δ`. -/
noncomputable def huberTrimLevel (M : ℕ) (ε δ : ℝ) : ℝ :=
  let εbar := (3 / 2 : ℝ) * ε + 16 * Real.log (4 / δ) / M
  12 * εbar + 128 * Real.log (8 / δ) / M

/-- Definitional unfolding of `ProbabilityTheory.huberTrimLevel`. -/
theorem huberTrimLevel_def (M : ℕ) (ε δ : ℝ) :
    huberTrimLevel M ε δ =
      let εbar := (3 / 2 : ℝ) * ε + 16 * Real.log (4 / δ) / M
      12 * εbar + 128 * Real.log (8 / δ) / M := (rfl)

/-- Univariate Lugosi–Mendelson trimmed mean under Huber contamination. -/
noncomputable def trimmedMeanHuber {M : ℕ} (ε δ : ℝ) (x : Fin M → ℝ) : ℝ :=
  trimmedMeanSC (huberTrimLevel M ε δ) x

/-- Definitional unfolding of `ProbabilityTheory.trimmedMeanHuber`. -/
theorem trimmedMeanHuber_def {M : ℕ} (ε δ : ℝ) (x : Fin M → ℝ) :
    trimmedMeanHuber ε δ x = trimmedMeanSC (huberTrimLevel M ε δ) x := (rfl)

/-- Borel measurability of `ProbabilityTheory.trimmedMeanSC ζ`. -/
@[fun_prop]
theorem measurable_trimmedMeanSC {M : ℕ} (ζ : ℝ) :
    Measurable (trimmedMeanSC (M := M) ζ) := by
  by_cases hM : M < 2
  · have heq : (trimmedMeanSC (M := M) ζ) = fun _ ↦ 0 := by
      ext x; simp [trimmedMeanSC_def, hM]
    rw [heq]; exact measurable_const
  · have heq : (trimmedMeanSC (M := M) ζ) = fun x ↦ (1 / ((M - M / 2 : ℕ) : ℝ)) *
        ∑ j : Fin (M - M / 2),
          clipInterval (trimLowerQuantile ζ x) (trimUpperQuantile ζ x)
            (secondHalfSample x j) := by
      ext x; simp [trimmedMeanSC_def, hM]
    rw [heq]
    refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun j _ ↦ ?_) _
    have hj : Measurable (fun x : Fin M → ℝ ↦ secondHalfSample x j) :=
      (measurable_pi_apply j).comp (measurable_secondHalfSample M)
    exact Measurable.clipInterval (measurable_trimLowerQuantile ζ)
      (measurable_trimUpperQuantile ζ) hj

/-- Borel measurability of `ProbabilityTheory.trimmedMeanHuber ε δ`. -/
@[fun_prop]
theorem measurable_trimmedMeanHuber {M : ℕ} (ε δ : ℝ) :
    Measurable (trimmedMeanHuber (M := M) ε δ) :=
  measurable_trimmedMeanSC (huberTrimLevel M ε δ)

/-- Shift equivariance of `ProbabilityTheory.trimmedMeanSC` for sample size `M ≥ 2`. -/
theorem trimmedMeanSC_add_const {M : ℕ} (hM : 2 ≤ M) (ζ : ℝ) (x : Fin M → ℝ) (c : ℝ) :
    trimmedMeanSC ζ (fun i ↦ x i + c) = trimmedMeanSC ζ x + c := by
  rw [trimmedMeanSC_of_ge hM, trimmedMeanSC_of_ge hM,
    trimLowerQuantile_add_const hM, trimUpperQuantile_add_const hM]
  have hK₂ : (0 : ℝ) < (M - M / 2 : ℕ) := Nat.cast_pos.mpr (by omega)
  simp only [secondHalfSample_apply, clipInterval_add_const, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
  congr 1; field_simp

/-- Shift equivariance of `ProbabilityTheory.trimmedMeanHuber` for sample size `M ≥ 2`. -/
theorem trimmedMeanHuber_add_const {M : ℕ} (hM : 2 ≤ M) (ε δ : ℝ) (x : Fin M → ℝ) (c : ℝ) :
    trimmedMeanHuber ε δ (fun i ↦ x i + c) = trimmedMeanHuber ε δ x + c :=
  trimmedMeanSC_add_const hM (huberTrimLevel M ε δ) x c

/-- Positive homogeneity of `ProbabilityTheory.trimmedMeanSC` for `0 ≤ c`. -/
theorem trimmedMeanSC_const_mul {M : ℕ} (ζ : ℝ) {c : ℝ} (hc : 0 ≤ c) (x : Fin M → ℝ) :
    trimmedMeanSC ζ (fun i ↦ c * x i) = c * trimmedMeanSC ζ x := by
  by_cases hM : M < 2
  · simp only [trimmedMeanSC_of_lt hM, mul_zero]
  · have hM2 : 2 ≤ M := not_lt.mp hM
    rw [trimmedMeanSC_of_ge hM2, trimmedMeanSC_of_ge hM2,
      trimLowerQuantile_const_mul ζ hc, trimUpperQuantile_const_mul ζ hc]
    simp only [secondHalfSample_apply, clipInterval_const_mul hc, ← Finset.mul_sum]; ring

/-- Positive homogeneity of `ProbabilityTheory.trimmedMeanHuber` for `0 ≤ c`. -/
theorem trimmedMeanHuber_const_mul {M : ℕ} (ε δ : ℝ) {c : ℝ} (hc : 0 ≤ c) (x : Fin M → ℝ) :
    trimmedMeanHuber ε δ (fun i ↦ c * x i) = c * trimmedMeanHuber ε δ x :=
  trimmedMeanSC_const_mul (huberTrimLevel M ε δ) hc x

/-- Reflection symmetry of `ProbabilityTheory.trimmedMeanSC`. -/
theorem trimmedMeanSC_neg {M : ℕ} (ζ : ℝ) (x : Fin M → ℝ) :
    trimmedMeanSC ζ (-x) = -trimmedMeanSC ζ x := by
  by_cases hM : M < 2
  · simp only [trimmedMeanSC_of_lt hM, neg_zero]
  · have hM2 : 2 ≤ M := not_lt.mp hM
    rw [trimmedMeanSC_of_ge hM2, trimmedMeanSC_of_ge hM2,
      trimLowerQuantile_neg, trimUpperQuantile_neg]
    have hle := trimLowerQuantile_le_trimUpperQuantile ζ x
    simp only [secondHalfSample_apply, Pi.neg_apply, clipInterval_neg hle,
      Finset.sum_neg_distrib, mul_neg]

/-- Reflection symmetry of `ProbabilityTheory.trimmedMeanHuber`. -/
theorem trimmedMeanHuber_neg {M : ℕ} (ε δ : ℝ) (x : Fin M → ℝ) :
    trimmedMeanHuber ε δ (-x) = -trimmedMeanHuber ε δ x :=
  trimmedMeanSC_neg (huberTrimLevel M ε δ) x

/-- Constructive universal constant in the strong-contamination trimmed mean bound. -/
def trimmedMeanSCConst : ℝ := 100

/-- Definitional unfolding of `ProbabilityTheory.trimmedMeanSCConst`. -/
theorem trimmedMeanSCConst_def : trimmedMeanSCConst = 100 := (rfl)

/-- Positivity bound `1 ≤ trimmedMeanSCConst`. -/
theorem one_le_trimmedMeanSCConst : 1 ≤ trimmedMeanSCConst := by
  norm_num [trimmedMeanSCConst_def]

/-- Constructive universal constant in the Huber-contamination trimmed mean bound. -/
def trimmedMeanHuberConst : ℝ := 600

/-- Definitional unfolding of `ProbabilityTheory.trimmedMeanHuberConst`. -/
theorem trimmedMeanHuberConst_def : trimmedMeanHuberConst = 600 := (rfl)

/-- Positivity bound `1 ≤ trimmedMeanHuberConst`. -/
theorem one_le_trimmedMeanHuberConst : 1 ≤ trimmedMeanHuberConst := by
  norm_num [trimmedMeanHuberConst_def]

end Estimators

/-! ### Good-inlier sets and deterministic adversarial invariance -/

section DeterministicInvariance

/-- Explicit measurable good-inlier set in `Fin M → ℝ` for strong contamination. -/
noncomputable def trimSCGoodSet (M : ℕ) (η δ μ σ : ℝ) : Set (Fin M → ℝ) :=
  {x | ∃ (hM : 2 ≤ M),
    0 ≤ η ∧ 0 ≤ σ ∧ 0 < δ ∧ δ < 1 ∧ 12 * η + 128 * Real.log (4 / δ) / M ≤ 1 / 4 ∧
    let ζ := 12 * η + 128 * Real.log (4 / δ) / M
    let K₁ := M / 2; let K₂ := M - M / 2; let hK₁ : 0 < K₁ := Nat.div_pos hM (by norm_num)
    let y := firstHalfSample x; let z := secondHalfSample x
    let m := (trimLowerIdx K₁ hK₁ ζ).val; let k := Nat.floor (η * M)
    let aL := TauCeti.orderStatistic ⟨m - k, by omega⟩ y
    let aU := TauCeti.orderStatistic ⟨min (m + k) (K₁ - 1), by omega⟩ y
    let bL := TauCeti.orderStatistic ⟨K₁ - 1 - m - k, by omega⟩ y
    let bU := TauCeti.orderStatistic ⟨min (K₁ - 1 - m + k) (K₁ - 1), by omega⟩ y
    bU - aL ≤ 5 * σ / Real.sqrt ζ ∧
    |((1 : ℝ) / K₂) * ∑ j : Fin K₂, clipInterval aL bL (z j) - μ| ≤
      (4 * Real.sqrt 2 + 3 / 2) * σ * Real.sqrt ζ ∧
    |((1 : ℝ) / K₂) * ∑ j : Fin K₂, clipInterval aU bU (z j) - μ| ≤
      (4 * Real.sqrt 2 + 3 / 2) * σ * Real.sqrt ζ}

/-- Definitional unfolding of `ProbabilityTheory.trimSCGoodSet`. -/
theorem trimSCGoodSet_def (M : ℕ) (η δ μ σ : ℝ) :
    trimSCGoodSet M η δ μ σ =
      {x | ∃ (hM : 2 ≤ M),
        0 ≤ η ∧ 0 ≤ σ ∧ 0 < δ ∧ δ < 1 ∧ 12 * η + 128 * Real.log (4 / δ) / M ≤ 1 / 4 ∧
        let ζ := 12 * η + 128 * Real.log (4 / δ) / M
        let K₁ := M / 2; let K₂ := M - M / 2; let hK₁ : 0 < K₁ := Nat.div_pos hM (by norm_num)
        let y := firstHalfSample x; let z := secondHalfSample x
        let m := (trimLowerIdx K₁ hK₁ ζ).val; let k := Nat.floor (η * M)
        let aL := TauCeti.orderStatistic ⟨m - k, by omega⟩ y
        let aU := TauCeti.orderStatistic ⟨min (m + k) (K₁ - 1), by omega⟩ y
        let bL := TauCeti.orderStatistic ⟨K₁ - 1 - m - k, by omega⟩ y
        let bU := TauCeti.orderStatistic ⟨min (K₁ - 1 - m + k) (K₁ - 1), by omega⟩ y
        bU - aL ≤ 5 * σ / Real.sqrt ζ ∧
        |((1 : ℝ) / K₂) * ∑ j : Fin K₂, clipInterval aL bL (z j) - μ| ≤
          (4 * Real.sqrt 2 + 3 / 2) * σ * Real.sqrt ζ ∧
        |((1 : ℝ) / K₂) * ∑ j : Fin K₂, clipInterval aU bU (z j) - μ| ≤
          (4 * Real.sqrt 2 + 3 / 2) * σ * Real.sqrt ζ} := (rfl)

/-- Membership characterization for `ProbabilityTheory.trimSCGoodSet`. -/
@[simp, grind =]
theorem mem_trimSCGoodSet_iff {M : ℕ} {η δ μ σ : ℝ} {x : Fin M → ℝ} :
    x ∈ trimSCGoodSet M η δ μ σ ↔
      ∃ (hM : 2 ≤ M),
        0 ≤ η ∧ 0 ≤ σ ∧ 0 < δ ∧ δ < 1 ∧ 12 * η + 128 * Real.log (4 / δ) / M ≤ 1 / 4 ∧
        let ζ := 12 * η + 128 * Real.log (4 / δ) / M
        let K₁ := M / 2; let K₂ := M - M / 2; let hK₁ : 0 < K₁ := Nat.div_pos hM (by norm_num)
        let y := firstHalfSample x; let z := secondHalfSample x
        let m := (trimLowerIdx K₁ hK₁ ζ).val; let k := Nat.floor (η * M)
        let aL := TauCeti.orderStatistic ⟨m - k, by omega⟩ y
        let aU := TauCeti.orderStatistic ⟨min (m + k) (K₁ - 1), by omega⟩ y
        let bL := TauCeti.orderStatistic ⟨K₁ - 1 - m - k, by omega⟩ y
        let bU := TauCeti.orderStatistic ⟨min (K₁ - 1 - m + k) (K₁ - 1), by omega⟩ y
        bU - aL ≤ 5 * σ / Real.sqrt ζ ∧
        |((1 : ℝ) / K₂) * ∑ j : Fin K₂, clipInterval aL bL (z j) - μ| ≤
          (4 * Real.sqrt 2 + 3 / 2) * σ * Real.sqrt ζ ∧
        |((1 : ℝ) / K₂) * ∑ j : Fin K₂, clipInterval aU bU (z j) - μ| ≤
          (4 * Real.sqrt 2 + 3 / 2) * σ * Real.sqrt ζ := Iff.rfl

/-- Borel measurability of `ProbabilityTheory.trimSCGoodSet M η δ μ σ`. -/
theorem measurableSet_trimSCGoodSet (M : ℕ) (η δ μ σ : ℝ) :
    MeasurableSet (trimSCGoodSet M η δ μ σ) := by
  by_cases hM : 2 ≤ M
  · have hK₁ : 0 < M / 2 := Nat.div_pos hM (by norm_num)
    set ζ := 12 * η + 128 * Real.log (4 / δ) / M
    set K₁ := M / 2; set K₂ := M - M / 2
    set m := (trimLowerIdx K₁ hK₁ ζ).val; set k := Nat.floor (η * M)
    let aL : (Fin M → ℝ) → ℝ :=
      fun x ↦ TauCeti.orderStatistic ⟨m - k, by omega⟩ (firstHalfSample x)
    let aU : (Fin M → ℝ) → ℝ :=
      fun x ↦ TauCeti.orderStatistic ⟨min (m + k) (K₁ - 1), by omega⟩ (firstHalfSample x)
    let bL : (Fin M → ℝ) → ℝ :=
      fun x ↦ TauCeti.orderStatistic ⟨K₁ - 1 - m - k, by omega⟩ (firstHalfSample x)
    let bU : (Fin M → ℝ) → ℝ :=
      fun x ↦ TauCeti.orderStatistic ⟨min (K₁ - 1 - m + k) (K₁ - 1), by omega⟩
        (firstHalfSample x)
    have haL : Measurable aL :=
      (TauCeti.measurable_orderStatistic _).comp (measurable_firstHalfSample M)
    have haU : Measurable aU :=
      (TauCeti.measurable_orderStatistic _).comp (measurable_firstHalfSample M)
    have hbL : Measurable bL :=
      (TauCeti.measurable_orderStatistic _).comp (measurable_firstHalfSample M)
    have hbU : Measurable bU :=
      (TauCeti.measurable_orderStatistic _).comp (measurable_firstHalfSample M)
    let avgL : (Fin M → ℝ) → ℝ := fun x ↦
      ((1 : ℝ) / K₂) * ∑ j : Fin K₂, clipInterval (aL x) (bL x) (secondHalfSample x j)
    let avgU : (Fin M → ℝ) → ℝ := fun x ↦
      ((1 : ℝ) / K₂) * ∑ j : Fin K₂, clipInterval (aU x) (bU x) (secondHalfSample x j)
    have havgL : Measurable avgL := Measurable.const_mul
      (Finset.measurable_sum Finset.univ fun j _ ↦
        Measurable.clipInterval haL hbL
          ((measurable_pi_apply j).comp (measurable_secondHalfSample M))) _
    have havgU : Measurable avgU := Measurable.const_mul
      (Finset.measurable_sum Finset.univ fun j _ ↦
        Measurable.clipInterval haU hbU
          ((measurable_pi_apply j).comp (measurable_secondHalfSample M))) _
    have hset : trimSCGoodSet M η δ μ σ =
        {x | 0 ≤ η ∧ 0 ≤ σ ∧ 0 < δ ∧ δ < 1 ∧ ζ ≤ 1 / 4} ∩
        {x | bU x - aL x ≤ 5 * σ / Real.sqrt ζ} ∩
        {x | |avgL x - μ| ≤ (4 * Real.sqrt 2 + 3 / 2) * σ * Real.sqrt ζ} ∩
        {x | |avgU x - μ| ≤ (4 * Real.sqrt 2 + 3 / 2) * σ * Real.sqrt ζ} := by
      ext x
      simp only [mem_trimSCGoodSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨⟨⟨⟨h1, h2, h3, h4, h5⟩, h6⟩, h7⟩, h8⟩,
        fun ⟨⟨⟨⟨h1, h2, h3, h4, h5⟩, h6⟩, h7⟩, h8⟩ ↦ ⟨hM, h1, h2, h3, h4, h5, h6, h7, h8⟩⟩
    have hP : MeasurableSet {x : Fin M → ℝ | 0 ≤ η ∧ 0 ≤ σ ∧ 0 < δ ∧ δ < 1 ∧ ζ ≤ 1 / 4} := by
      by_cases hp : 0 ≤ η ∧ 0 ≤ σ ∧ 0 < δ ∧ δ < 1 ∧ ζ ≤ 1 / 4 <;> simp [hp]
    rw [hset]
    exact ((hP.inter (measurableSet_le (hbU.sub haL) measurable_const)).inter
      (measurableSet_le (continuous_abs.measurable.comp (havgL.sub_const μ))
        measurable_const)).inter
      (measurableSet_le (continuous_abs.measurable.comp (havgU.sub_const μ)) measurable_const)
  · have hempty : trimSCGoodSet M η δ μ σ = ∅ := by ext x; simp [mem_trimSCGoodSet_iff, hM]
    rw [hempty]; exact MeasurableSet.empty

/-- Explicit measurable good-inlier set in `(Fin M → ℝ) × (Fin M → Bool)` for Huber
contamination. -/
noncomputable def trimHuberGoodSet (M : ℕ) (ε δ μ σ : ℝ) :
    Set ((Fin M → ℝ) × (Fin M → Bool)) :=
  {p | 0 ≤ ε ∧ let εbar := (3 / 2 : ℝ) * ε + 16 * Real.log (4 / δ) / M
    p.1 ∈ trimSCGoodSet M εbar (δ / 2) μ σ ∧
    ((Finset.univ.filter fun i ↦ p.2 i = true).card : ℝ) ≤ εbar * M}

/-- Definitional unfolding of `ProbabilityTheory.trimHuberGoodSet`. -/
theorem trimHuberGoodSet_def (M : ℕ) (ε δ μ σ : ℝ) :
    trimHuberGoodSet M ε δ μ σ =
      {p | 0 ≤ ε ∧ let εbar := (3 / 2 : ℝ) * ε + 16 * Real.log (4 / δ) / M
        p.1 ∈ trimSCGoodSet M εbar (δ / 2) μ σ ∧
        ((Finset.univ.filter fun i ↦ p.2 i = true).card : ℝ) ≤ εbar * M} := (rfl)

/-- Membership characterization for `ProbabilityTheory.trimHuberGoodSet`. -/
@[simp, grind =]
theorem mem_trimHuberGoodSet_iff {M : ℕ} {ε δ μ σ : ℝ} {p : (Fin M → ℝ) × (Fin M → Bool)} :
    p ∈ trimHuberGoodSet M ε δ μ σ ↔
      0 ≤ ε ∧ let εbar := (3 / 2 : ℝ) * ε + 16 * Real.log (4 / δ) / M
        p.1 ∈ trimSCGoodSet M εbar (δ / 2) μ σ ∧
        ((Finset.univ.filter fun i ↦ p.2 i = true).card : ℝ) ≤ εbar * M := Iff.rfl

/-- Borel measurability of `ProbabilityTheory.trimHuberGoodSet M ε δ μ σ`. -/
theorem measurableSet_trimHuberGoodSet (M : ℕ) (ε δ μ σ : ℝ) :
    MeasurableSet (trimHuberGoodSet M ε δ μ σ) := by
  let εbar := (3 / 2 : ℝ) * ε + 16 * Real.log (4 / δ) / M
  let cnt : (Fin M → ℝ) × (Fin M → Bool) → ℝ :=
    fun p ↦ ∑ i : Fin M, if p.2 i then (1 : ℝ) else 0
  have hs : ∀ i : Fin M, MeasurableSet {p : (Fin M → ℝ) × (Fin M → Bool) | p.2 i = true} :=
    fun i ↦ (measurableSet_singleton true).preimage ((measurable_pi_apply i).comp measurable_snd)
  have hcnt : Measurable cnt := Finset.measurable_sum Finset.univ fun i _ ↦
    Measurable.ite (hs i) measurable_const measurable_const
  have hset : trimHuberGoodSet M ε δ μ σ =
      {p | 0 ≤ ε} ∩ (Prod.fst ⁻¹' trimSCGoodSet M εbar (δ / 2) μ σ) ∩
      {p | cnt p ≤ εbar * M} := by
    ext p
    simp only [mem_trimHuberGoodSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_preimage, cnt, Finset.sum_boole, εbar]
    tauto
  have hP : MeasurableSet {p : (Fin M → ℝ) × (Fin M → Bool) | 0 ≤ ε} := by
    by_cases hp : 0 ≤ ε <;> simp [hp]
  rw [hset]
  exact (hP.inter
    ((measurableSet_trimSCGoodSet M εbar (δ / 2) μ σ).preimage measurable_fst)).inter
    (measurableSet_le hcnt measurable_const)

private lemma card_filter_firstHalfSample_ne_le {M : ℕ} (x xTilde : Fin M → ℝ) :
    (Finset.univ.filter fun i : Fin (M / 2) ↦
      firstHalfSample xTilde i ≠ firstHalfSample x i).card ≤
    (Finset.univ.filter fun k : Fin M ↦ xTilde k ≠ x k).card :=
  Finset.card_le_card_of_injOn
    (fun i ↦ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.div_le_self M 2)⟩)
    (fun _ hi ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))

private lemma card_filter_secondHalfSample_ne_le {M : ℕ} (x xTilde : Fin M → ℝ) :
    (Finset.univ.filter fun j : Fin (M - M / 2) ↦
      secondHalfSample xTilde j ≠ secondHalfSample x j).card ≤
    (Finset.univ.filter fun k : Fin M ↦ xTilde k ≠ x k).card :=
  Finset.card_le_card_of_injOn (fun j ↦ ⟨M / 2 + j.val, by omega⟩)
    (fun _ hj ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj)
    (fun _ _ _ _ h ↦ Fin.ext (by have h1 := congrArg Fin.val h; dsimp only at h1; omega))

private lemma orderStatistic_sub_le_of_card_ne_le {n : ℕ} {x y : Fin n → ℝ} {k : ℕ}
    (hk : (Finset.univ.filter fun i ↦ y i ≠ x i).card ≤ k) (r : Fin n) (hkr : k ≤ r.val) :
    TauCeti.orderStatistic ⟨r.val - k, by omega⟩ x ≤ TauCeti.orderStatistic r y := by
  set t := TauCeti.orderStatistic r y
  rw [TauCeti.orderStatistic_le_iff]; dsimp only
  have hry := (TauCeti.orderStatistic_le_iff r y t).mp le_rfl
  have hsub : (Finset.univ.filter fun i ↦ y i ≤ t) ⊆
      (Finset.univ.filter fun i ↦ x i ≤ t) ∪ (Finset.univ.filter fun i ↦ y i ≠ x i) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
    by_cases hxy : y i = x i <;> [exact Or.inl (hxy ▸ hi); exact Or.inr hxy]
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _); omega

private lemma orderStatistic_le_add_of_card_ne_le {n : ℕ} {x y : Fin n → ℝ} {k : ℕ}
    (hk : (Finset.univ.filter fun i ↦ y i ≠ x i).card ≤ k) (r : Fin n) (hrk : r.val + k < n) :
    TauCeti.orderStatistic r y ≤ TauCeti.orderStatistic ⟨r.val + k, hrk⟩ x := by
  set t := TauCeti.orderStatistic ⟨r.val + k, hrk⟩ x
  rw [TauCeti.orderStatistic_le_iff]
  have hrx := (TauCeti.orderStatistic_le_iff ⟨r.val + k, hrk⟩ x t).mp le_rfl
  dsimp only at hrx
  have hsub : (Finset.univ.filter fun i ↦ x i ≤ t) ⊆
      (Finset.univ.filter fun i ↦ y i ≤ t) ∪ (Finset.univ.filter fun i ↦ y i ≠ x i) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
    by_cases hxy : y i = x i <;> [exact Or.inl (hxy.symm ▸ hi); exact Or.inr hxy]
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _); omega

private lemma sqrt_add_le_add_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity,
    by nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sqrt_nonneg x, Real.sqrt_nonneg y]⟩

/-- Deterministic adversarial invariance of `ProbabilityTheory.trimmedMeanSC` on
`ProbabilityTheory.trimSCGoodSet`. -/
theorem abs_trimmedMeanSC_sub_le_of_mem_trimSCGoodSet
    {M : ℕ} {η δ μ σ : ℝ} {x xTilde : Fin M → ℝ}
    (hx : x ∈ trimSCGoodSet M η δ μ σ)
    (hdiff : ((Finset.univ.filter fun i ↦ xTilde i ≠ x i).card : ℝ) ≤ η * M) :
    |trimmedMeanSC (12 * η + 128 * Real.log (4 / δ) / M) xTilde - μ| ≤
      trimmedMeanSCConst * σ * (Real.sqrt η + Real.sqrt (Real.log (4 / δ) / M)) := by
  rcases (mem_trimSCGoodSet_iff.mp hx) with ⟨hM, hη, hσ, hδ0, hδ1, hζ, hwidth, havgL, havgU⟩
  set ζ := 12 * η + 128 * Real.log (4 / δ) / M
  have hK₁ : 0 < M / 2 := Nat.div_pos hM (by norm_num)
  have hK₂ : 0 < M - M / 2 := by omega
  set y := firstHalfSample x; set z := secondHalfSample x
  set yTilde := firstHalfSample xTilde; set zTilde := secondHalfSample xTilde
  set m := (trimLowerIdx (M / 2) hK₁ ζ).val; set k := Nat.floor (η * M)
  have hk_card : (Finset.univ.filter fun i ↦ xTilde i ≠ x i).card ≤ k := Nat.le_floor hdiff
  have hk_y : (Finset.univ.filter fun i ↦ yTilde i ≠ y i).card ≤ k :=
    (card_filter_firstHalfSample_ne_le x xTilde).trans hk_card
  have hk_z : (Finset.univ.filter fun j ↦ zTilde j ≠ z j).card ≤ k :=
    (card_filter_secondHalfSample_ne_le x xTilde).trans hk_card
  have hlog_pos : 0 < Real.log (4 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have h12η : 12 * η ≤ ζ := by
    have h0 : 0 ≤ 128 * Real.log (4 / δ) / M := by positivity
    dsimp [ζ]; linarith
  have hζ_pos : 0 < ζ := by have : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega); positivity
  obtain ⟨hkm, hmk_lt, hmk_mid, hmk_top⟩ := trimLowerIdx_margin_bounds hM hη h12η hζ
  have hmin1 : min (m + k) (M / 2 - 1) = m + k := min_eq_left hmk_lt
  have hmin2 : min (M / 2 - 1 - m + k) (M / 2 - 1) = M / 2 - 1 - m + k := min_eq_left hmk_top
  set aL := TauCeti.orderStatistic ⟨m - k, by omega⟩ y
  set aU := TauCeti.orderStatistic ⟨min (m + k) (M / 2 - 1), by omega⟩ y
  set bL := TauCeti.orderStatistic ⟨M / 2 - 1 - m - k, by omega⟩ y
  set bU := TauCeti.orderStatistic ⟨min (M / 2 - 1 - m + k) (M / 2 - 1), by omega⟩ y
  set aHat := trimLowerQuantile ζ xTilde; set bHat := trimUpperQuantile ζ xTilde
  have haHat_eq : aHat = TauCeti.orderStatistic ⟨m, by omega⟩ yTilde := by
    dsimp [aHat, trimLowerQuantile]; split_ifs; rfl
  have hbHat_eq : bHat = TauCeti.orderStatistic ⟨M / 2 - 1 - m, by omega⟩ yTilde := by
    dsimp [bHat, trimUpperQuantile]; split_ifs; rfl
  have haL_le : aL ≤ aHat := by
    rw [haHat_eq]; exact orderStatistic_sub_le_of_card_ne_le hk_y ⟨m, by omega⟩ hkm
  have haHat_le : aHat ≤ aU := by
    rw [haHat_eq]
    have hrk1 : (⟨m, by omega⟩ : Fin (M / 2)).val + k < M / 2 := by dsimp only; omega
    have haU_eq : TauCeti.orderStatistic ⟨(⟨m, by omega⟩ : Fin (M / 2)).val + k, hrk1⟩ y = aU := by
      congr 1; ext; dsimp only; rw [hmin1]
    exact (orderStatistic_le_add_of_card_ne_le hk_y ⟨m, by omega⟩ hrk1).trans_eq haU_eq
  have hbL_le : bL ≤ bHat := by
    rw [hbHat_eq]
    have hkr2 : k ≤ (⟨M / 2 - 1 - m, by omega⟩ : Fin (M / 2)).val := by dsimp only; omega
    exact orderStatistic_sub_le_of_card_ne_le hk_y ⟨M / 2 - 1 - m, by omega⟩ hkr2
  have hbHat_le : bHat ≤ bU := by
    rw [hbHat_eq]
    have hrk2 : (⟨M / 2 - 1 - m, by omega⟩ : Fin (M / 2)).val + k < M / 2 := by
      dsimp only; omega
    have hbU_eq :
        TauCeti.orderStatistic ⟨(⟨M / 2 - 1 - m, by omega⟩ : Fin (M / 2)).val + k, hrk2⟩ y =
          bU := by
      congr 1; ext; dsimp only; rw [hmin2]
    exact (orderStatistic_le_add_of_card_ne_le hk_y ⟨M / 2 - 1 - m, by omega⟩ hrk2).trans_eq hbU_eq
  have haHat_le_bHat : aHat ≤ bHat := trimLowerQuantile_le_trimUpperQuantile ζ xTilde
  let avg : ℝ → ℝ → (Fin (M - M / 2) → ℝ) → ℝ := fun a b w ↦
    ((1 : ℝ) / ((M - M / 2 : ℕ) : ℝ)) * ∑ j : Fin (M - M / 2), clipInterval a b (w j)
  have hK₂_nonneg : (0 : ℝ) ≤ (1 : ℝ) / ((M - M / 2 : ℕ) : ℝ) := by positivity
  have havg_mono1 : avg aL bL z ≤ avg aHat bHat z := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ ↦ clipInterval_mono haL_le hbL_le le_rfl) hK₂_nonneg
  have havg_mono2 : avg aHat bHat z ≤ avg aU bU z := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ ↦ clipInterval_mono haHat_le hbHat_le le_rfl) hK₂_nonneg
  have havg_clean : |avg aHat bHat z - μ| ≤ (4 * Real.sqrt 2 + 3 / 2) * σ * Real.sqrt ζ := by
    rw [abs_le] at havgL havgU ⊢; exact ⟨by linarith, by linarith⟩
  have hterm_diff : ∀ j : Fin (M - M / 2),
      |clipInterval aHat bHat (zTilde j) - clipInterval aHat bHat (z j)| ≤ bU - aL := fun j ↦ by
    have h1 := haL_le.trans (le_clipInterval aHat bHat (zTilde j))
    have h2 := (clipInterval_le haHat_le_bHat (zTilde j)).trans hbHat_le
    have h3 := haL_le.trans (le_clipInterval aHat bHat (z j))
    have h4 := (clipInterval_le haHat_le_bHat (z j)).trans hbHat_le
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hsum_diff :
      |avg aHat bHat zTilde - avg aHat bHat z| ≤ (k : ℝ) / ((M - M / 2 : ℕ) : ℝ) * (bU - aL) := by
    dsimp only [avg]; rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hK₂_nonneg]
    let S := Finset.univ.filter fun j : Fin (M - M / 2) ↦ zTilde j ≠ z j
    have hsum_eq :
        ∑ j : Fin (M - M / 2),
            (clipInterval aHat bHat (zTilde j) - clipInterval aHat bHat (z j)) =
          ∑ j ∈ S, (clipInterval aHat bHat (zTilde j) - clipInterval aHat bHat (z j)) := by
      dsimp only [S]; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs with hj <;> [rfl; simp [not_not.mp hj]]
    have habs_sum : |∑ j : Fin (M - M / 2), (clipInterval aHat bHat (zTilde j) -
        clipInterval aHat bHat (z j))| ≤ (k : ℝ) * (bU - aL) := by
      rw [hsum_eq]
      calc |∑ j ∈ S, (clipInterval aHat bHat (zTilde j) - clipInterval aHat bHat (z j))|
          ≤ ∑ j ∈ S, |clipInterval aHat bHat (zTilde j) - clipInterval aHat bHat (z j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ S, (bU - aL) := Finset.sum_le_sum fun j _ ↦ hterm_diff j
        _ = (S.card : ℝ) * (bU - aL) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (k : ℝ) * (bU - aL) := mul_le_mul_of_nonneg_right (by exact_mod_cast hk_z)
            (by linarith [haL_le.trans (haHat_le_bHat.trans hbHat_le)])
    calc ((1 : ℝ) / ((M - M / 2 : ℕ) : ℝ)) * |∑ j : Fin (M - M / 2),
            (clipInterval aHat bHat (zTilde j) - clipInterval aHat bHat (z j))|
        ≤ ((1 : ℝ) / ((M - M / 2 : ℕ) : ℝ)) * ((k : ℝ) * (bU - aL)) :=
            mul_le_mul_of_nonneg_left habs_sum hK₂_nonneg
      _ = (k : ℝ) / ((M - M / 2 : ℕ) : ℝ) * (bU - aL) := by ring
  have hcorrupt_bound :
      (k : ℝ) / ((M - M / 2 : ℕ) : ℝ) * (bU - aL) ≤ (5 / 6 : ℝ) * σ * Real.sqrt ζ := by
    have hk_le : (k : ℝ) ≤ η * M := Nat.floor_le (mul_nonneg hη (Nat.cast_nonneg M))
    have hM_le_2K₂ : (M : ℝ) ≤ 2 * ((M - M / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : M ≤ 2 * (M - M / 2))
    have hK₂_pos : (0 : ℝ) < ((M - M / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr hK₂
    have hk_div : (k : ℝ) / ((M - M / 2 : ℕ) : ℝ) ≤ 2 * η := by
      rw [div_le_iff₀ hK₂_pos]; nlinarith
    have hbU_sub_nonneg : 0 ≤ bU - aL := by
      linarith [haL_le.trans (haHat_le_bHat.trans hbHat_le)]
    have hsqrt_pos : 0 < Real.sqrt ζ := Real.sqrt_pos.mpr hζ_pos
    have hsqrt_ne : Real.sqrt ζ ≠ 0 := hsqrt_pos.ne'
    have hζ_ne : ζ ≠ 0 := hζ_pos.ne'
    have hmul_sqrt : (2 * η) * (5 * σ / Real.sqrt ζ) = (10 * η / ζ) * σ * Real.sqrt ζ := by
      have hsq : Real.sqrt ζ ^ 2 = ζ := Real.sq_sqrt hζ_pos.le
      field_simp; rw [hsq]; ring
    calc (k : ℝ) / ((M - M / 2 : ℕ) : ℝ) * (bU - aL)
        ≤ (2 * η) * (5 * σ / Real.sqrt ζ) :=
            mul_le_mul hk_div hwidth hbU_sub_nonneg (by positivity)
      _ = (10 * η / ζ) * σ * Real.sqrt ζ := hmul_sqrt
      _ ≤ (5 / 6 : ℝ) * σ * Real.sqrt ζ := by
          have h10 : 10 * η / ζ ≤ 5 / 6 := by rw [div_le_iff₀ hζ_pos]; linarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h10 hσ) hsqrt_pos.le
  have htotal_ζ : |avg aHat bHat zTilde - μ| ≤ (4 * Real.sqrt 2 + 7 / 3) * σ * Real.sqrt ζ := by
    calc |avg aHat bHat zTilde - μ|
        = |(avg aHat bHat zTilde - avg aHat bHat z) + (avg aHat bHat z - μ)| := by ring_nf
      _ ≤ |avg aHat bHat zTilde - avg aHat bHat z| + |avg aHat bHat z - μ| := abs_add_le _ _
      _ ≤ (5 / 6 : ℝ) * σ * Real.sqrt ζ + (4 * Real.sqrt 2 + 3 / 2) * σ * Real.sqrt ζ :=
          add_le_add (hsum_diff.trans hcorrupt_bound) havg_clean
      _ = (4 * Real.sqrt 2 + 7 / 3) * σ * Real.sqrt ζ := by ring
  have hcoeff8 : (4 * Real.sqrt 2 + 7 / 3 : ℝ) ≤ 8 := by
    have hsq2 : Real.sqrt 2 < 17 / 12 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hsqrt_12 : 8 * Real.sqrt (12 * η) ≤ 100 * Real.sqrt η := by
    rw [Real.sqrt_mul (by norm_num)]
    have h12 : Real.sqrt 12 ≤ 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hmul : (8 : ℝ) * Real.sqrt 12 ≤ 100 := by linarith
    calc 8 * (Real.sqrt 12 * Real.sqrt η)
        = (8 * Real.sqrt 12) * Real.sqrt η := by ring
      _ ≤ 100 * Real.sqrt η := mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg η)
  have hsqrt_128 :
      8 * Real.sqrt (128 * Real.log (4 / δ) / M) ≤ 100 * Real.sqrt (Real.log (4 / δ) / M) := by
    rw [mul_div_assoc, Real.sqrt_mul (by norm_num)]
    have h128 : Real.sqrt 128 ≤ 12 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hmul : (8 : ℝ) * Real.sqrt 128 ≤ 100 := by linarith
    calc 8 * (Real.sqrt 128 * Real.sqrt (Real.log (4 / δ) / M))
        = (8 * Real.sqrt 128) * Real.sqrt (Real.log (4 / δ) / M) := by ring
      _ ≤ 100 * Real.sqrt (Real.log (4 / δ) / M) :=
          mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg _)
  have h8_le : 8 * Real.sqrt ζ ≤ 100 * Real.sqrt η + 100 * Real.sqrt (Real.log (4 / δ) / M) := by
    calc 8 * Real.sqrt ζ
        ≤ 8 * (Real.sqrt (12 * η) + Real.sqrt (128 * Real.log (4 / δ) / M)) :=
          mul_le_mul_of_nonneg_left
            (sqrt_add_le_add_sqrt (by positivity) (by positivity)) (by norm_num)
      _ = 8 * Real.sqrt (12 * η) + 8 * Real.sqrt (128 * Real.log (4 / δ) / M) := by ring
      _ ≤ 100 * Real.sqrt η + 100 * Real.sqrt (Real.log (4 / δ) / M) :=
          add_le_add hsqrt_12 hsqrt_128
  have hmul_8 : (4 * Real.sqrt 2 + 7 / 3) * σ * Real.sqrt ζ ≤ 8 * σ * Real.sqrt ζ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff8 hσ) (Real.sqrt_nonneg ζ)
  have hmul_σ : σ * (8 * Real.sqrt ζ) ≤
      σ * (100 * Real.sqrt η + 100 * Real.sqrt (Real.log (4 / δ) / M)) :=
    mul_le_mul_of_nonneg_left h8_le hσ
  have havg_final : |avg aHat bHat zTilde - μ| ≤
      trimmedMeanSCConst * σ * (Real.sqrt η + Real.sqrt (Real.log (4 / δ) / M)) := by
    calc |avg aHat bHat zTilde - μ|
        ≤ (4 * Real.sqrt 2 + 7 / 3) * σ * Real.sqrt ζ := htotal_ζ
      _ ≤ 8 * σ * Real.sqrt ζ := hmul_8
      _ = σ * (8 * Real.sqrt ζ) := by ring
      _ ≤ σ * (100 * Real.sqrt η + 100 * Real.sqrt (Real.log (4 / δ) / M)) := hmul_σ
      _ = trimmedMeanSCConst * σ * (Real.sqrt η + Real.sqrt (Real.log (4 / δ) / M)) := by
          rw [trimmedMeanSCConst_def]; ring
  rw [trimmedMeanSC_of_ge hM ζ xTilde]
  exact havg_final

/-- Deterministic adversarial invariance of `ProbabilityTheory.trimmedMeanHuber` on
`ProbabilityTheory.trimHuberGoodSet`. -/
theorem abs_trimmedMeanHuber_sub_le_of_mem_trimHuberGoodSet
    {M : ℕ} {ε δ μ σ : ℝ} {x : Fin M → ℝ} {b : Fin M → Bool}
    (hxb : (x, b) ∈ trimHuberGoodSet M ε δ μ σ) (z : Fin M → ℝ) :
    |trimmedMeanHuber ε δ (fun i ↦ if b i then z i else x i) - μ| ≤
      trimmedMeanHuberConst * σ * (Real.sqrt ε + Real.sqrt (Real.log (8 / δ) / M)) := by
  rcases (mem_trimHuberGoodSet_iff.mp hxb) with ⟨hε, hx_sc, hb_card⟩
  dsimp only at hx_sc hb_card
  set εbar := (3 / 2 : ℝ) * ε + 16 * Real.log (4 / δ) / M
  set xTilde : Fin M → ℝ := fun i ↦ if b i then z i else x i
  have hdiff : ((Finset.univ.filter fun i ↦ xTilde i ≠ x i).card : ℝ) ≤ εbar * M := by
    have hsub :
        (Finset.univ.filter fun i ↦ xTilde i ≠ x i) ⊆ Finset.univ.filter fun i ↦ b i = true := by
      intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, xTilde] at hi ⊢
      by_contra hb; simp [Bool.eq_false_iff.mpr hb] at hi
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hb_card
  have hsc := abs_trimmedMeanSC_sub_le_of_mem_trimSCGoodSet hx_sc hdiff
  rw [show (4 : ℝ) / (δ / 2) = 8 / δ by ring] at hsc
  rw [trimmedMeanHuber_def, huberTrimLevel_def]
  rcases (mem_trimSCGoodSet_iff.mp hx_sc) with ⟨hM, _, hσ, hδ2_pos, hδ2_lt, _⟩
  have hδ0 : 0 < δ := by linarith
  have hlog48 : Real.log (4 / δ) ≤ Real.log (8 / δ) :=
    Real.log_le_log (div_pos (by norm_num) hδ0) (by gcongr; norm_num)
  have hlog4_pos : 0 < Real.log (4 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hlog8_nonneg : 0 ≤ Real.log (8 / δ) / M :=
    div_nonneg (Real.log_nonneg (by rw [one_le_div hδ0]; linarith)) (Nat.cast_nonneg M)
  have hsqrt_εbar : Real.sqrt εbar ≤ 2 * Real.sqrt ε + 4 * Real.sqrt (Real.log (8 / δ) / M) := by
    have h1 : Real.sqrt εbar ≤
        Real.sqrt ((3 / 2 : ℝ) * ε) + Real.sqrt (16 * Real.log (4 / δ) / M) :=
      sqrt_add_le_add_sqrt (by positivity) (by positivity)
    have h2 : Real.sqrt ((3 / 2 : ℝ) * ε) ≤ 2 * Real.sqrt ε := by
      rw [Real.sqrt_mul (by norm_num)]
      have h32 : Real.sqrt (3 / 2 : ℝ) ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
      nlinarith [Real.sqrt_nonneg ε]
    have h3 : Real.sqrt (16 * Real.log (4 / δ) / M) ≤ 4 * Real.sqrt (Real.log (8 / δ) / M) := by
      rw [mul_div_assoc, Real.sqrt_mul (by norm_num),
        show Real.sqrt 16 = 4 by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hlog48 (Nat.cast_nonneg M))) (by norm_num)
    linarith
  have hsum_le : Real.sqrt εbar + Real.sqrt (Real.log (8 / δ) / M) ≤
      5 * (Real.sqrt ε + Real.sqrt (Real.log (8 / δ) / M)) := by linarith [Real.sqrt_nonneg ε]
  calc |trimmedMeanSC (12 * εbar + 128 * Real.log (8 / δ) / M) xTilde - μ|
      ≤ trimmedMeanSCConst * σ * (Real.sqrt εbar + Real.sqrt (Real.log (8 / δ) / M)) := hsc
    _ ≤ trimmedMeanSCConst * σ * (5 * (Real.sqrt ε + Real.sqrt (Real.log (8 / δ) / M))) := by
        rw [trimmedMeanSCConst_def]; exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ ≤ trimmedMeanHuberConst * σ * (Real.sqrt ε + Real.sqrt (Real.log (8 / δ) / M)) := by
        rw [trimmedMeanSCConst_def, trimmedMeanHuberConst_def]
        have hsqε : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
        have hsql : 0 ≤ Real.sqrt (Real.log (8 / δ) / M) := Real.sqrt_nonneg _
        nlinarith

end DeterministicInvariance

end ProbabilityTheory

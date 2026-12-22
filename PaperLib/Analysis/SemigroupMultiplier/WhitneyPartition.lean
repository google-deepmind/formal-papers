/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SemigroupMultiplier.GrandMaximalOp

/-!
# Whitney Covering and Lipschitz Partition of Unity on Doubling Spaces

This module constructs a Whitney covering and associated Lipschitz partition of unity on any
proper nonempty open subset `Ω` of a metric measure space `(Y, dist, μ)` satisfying polynomial
doubling `(D)` and positive finite ball measures. It also establishes the cross-level geometric
and Lipschitz product estimates for nested open sets `Ω' ⊆ Ω`, used in Stein's atomic
decomposition of `H¹` from the grand maximal function.

## Main definitions and results

* `MeasureTheory.WhitneyPartition`: bundled Whitney covering and Lipschitz partition of unity on
  an open set `Ω`.
* `MeasureTheory.exists_whitneyPartition`: existence of a `WhitneyPartition Ω` for every proper
  nonempty open set `Ω` with uniform overlap constant depending only on `(d, C_d)`.
* `MeasureTheory.isHolderBump_of_lipschitz`: Lipschitz functions supported in a ball rescale into
  `IsHolderBump μ α z₀ R` test functions for every `α ∈ (0, 1]`.
* `MeasureTheory.WhitneyPartition.integral_φ_ge`: lower bound on `∫ φ_i ∂μ` in terms of
  `μ (ball x_i (15 * r_i))`.
* `MeasureTheory.WhitneyPartition.tsum_measure_fifteen_ball_le`: volume packing bound
  `∑' i, μ (ball x_i (15 * r_i)) ≤ ENNReal.ofReal (C_d * 30 ^ d) * μ Ω`.
* `MeasureTheory.WhitneyPartition.cross_ball_subset`,
  `MeasureTheory.WhitneyPartition.mul_φ_lipschitz`,
  `MeasureTheory.WhitneyPartition.cross_overlap_finite`: cross-level inclusion, Lipschitz product,
  and uniform finite overlap estimates for nested open sets `Ω' ⊆ Ω`.

## Source correspondence

Standard Whitney decomposition on spaces of homogeneous type (Coifman–Weiss 1971 Ch. III;
Stein 1993 Ch. III §2.2; Dziubański–Preisner 2017 §5).
-/

@[expose] public section

open MeasureTheory Metric Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal

namespace MeasureTheory

section WhitneyHelpers

variable {Y : Type*} [PseudoMetricSpace Y]

/-- A real-valued Lipschitz function supported in `ball z₀ R` rescales to an `α`-Hölder bump
`IsHolderBump μ α z₀ R` for every `0 < α ≤ 1`. -/
theorem isHolderBump_of_lipschitz [MeasurableSpace Y]
    {μ : Measure Y} {α R B L M : ℝ} {z₀ : Y} {f : Y → ℝ}
    (hα_pos : 0 < α) (hα_le1 : α ≤ 1) (hR : 0 < R)
    (hBall_pos : 0 < μ (ball z₀ R)) (hBall_lt : μ (ball z₀ R) < ⊤)
    (hM : 0 < M) (hB : 2 * B ≤ M) (hLR : L * R ≤ M)
    (hsupp : ∀ y, y ∉ ball z₀ R → f y = 0)
    (hbdd : ∀ y, |f y| ≤ B)
    (hlip : ∀ y z, |f y - f z| ≤ L * dist y z) :
    IsHolderBump μ α z₀ R (fun y ↦ ((μ (ball z₀ R)).toReal * M)⁻¹ * f y) := by
  have hv_pos : 0 < (μ (ball z₀ R)).toReal := ENNReal.toReal_pos hBall_pos.ne' hBall_lt.ne
  have hc_pos : 0 < ((μ (ball z₀ R)).toReal * M)⁻¹ := inv_pos.mpr (mul_pos hv_pos hM)
  have hB_nn : 0 ≤ B := (abs_nonneg (f z₀)).trans (hbdd z₀)
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    simp only [hsupp y hy, mul_zero]
  · intro y
    rw [abs_mul, abs_of_pos hc_pos, mul_inv]
    calc (μ (ball z₀ R)).toReal⁻¹ * M⁻¹ * |f y|
      _ ≤ (μ (ball z₀ R)).toReal⁻¹ * M⁻¹ * M := by
        gcongr; exact (hbdd y).trans (by linarith)
      _ = (μ (ball z₀ R)).toReal⁻¹ := by
        rw [mul_assoc, inv_mul_cancel₀ hM.ne', mul_one]
  · intro y z
    rw [← mul_sub, abs_mul, abs_of_pos hc_pos, mul_inv]
    have hdiff : |f y - f z| ≤ M * (dist y z / R) ^ α := by
      by_cases hdist : dist y z ≤ R
      · have hq_nn : 0 ≤ dist y z / R := div_nonneg dist_nonneg hR.le
        have hq_le1 : dist y z / R ≤ 1 := (div_le_one hR).mpr hdist
        have hrpow : dist y z / R ≤ (dist y z / R) ^ α := by
          conv_lhs => rw [← Real.rpow_one (dist y z / R)]
          exact Real.rpow_le_rpow_of_exponent_ge' hq_nn hq_le1 hα_pos.le hα_le1
        calc |f y - f z| ≤ L * dist y z := hlip y z
          _ = L * R * (dist y z / R) := by field_simp [hR.ne']
          _ ≤ M * (dist y z / R) ^ α :=
            mul_le_mul hLR hrpow hq_nn hM.le
      · push Not at hdist
        have h1 : 1 ≤ dist y z / R := (one_le_div hR).mpr hdist.le
        have hrpow : 1 ≤ (dist y z / R) ^ α := Real.one_le_rpow h1 hα_pos.le
        calc |f y - f z| ≤ |f y| + |f z| := abs_sub _ _
          _ ≤ B + B := add_le_add (hbdd y) (hbdd z)
          _ ≤ M := by linarith
          _ = M * 1 := (mul_one M).symm
          _ ≤ M * (dist y z / R) ^ α := mul_le_mul_of_nonneg_left hrpow hM.le
    calc (μ (ball z₀ R)).toReal⁻¹ * M⁻¹ * |f y - f z|
      _ ≤ (μ (ball z₀ R)).toReal⁻¹ * M⁻¹ * (M * (dist y z / R) ^ α) := by gcongr
      _ = (μ (ball z₀ R)).toReal⁻¹ * (dist y z / R) ^ α := by
        rw [← mul_assoc, mul_assoc (μ (ball z₀ R)).toReal⁻¹, inv_mul_cancel₀ hM.ne', mul_one]

/-- Packing bound: if a set `I` of centers in `Y` has pairwise disjoint balls `ball x (r x / 2)`
all contained in `ball y R` with `ball y R ⊆ ball x (κ * (r x / 2))` for each `x ∈ I`, then `I`
is finite with `I.ncard ≤ ⌈C_d * κ ^ d⌉₊`. -/
private lemma finite_ncard_le_of_ball_packing [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure Y} {d C_d R κ : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    {I : Set Y} {r : Y → ℝ} {y : Y}
    (hR : 0 < R) (hκ : 1 ≤ κ)
    (hr_pos : ∀ x ∈ I, 0 < r x)
    (hdisj : I.Pairwise fun x x' ↦ Disjoint (ball x (r x / 2)) (ball x' (r x' / 2)))
    (hin : ∀ x ∈ I, ball x (r x / 2) ⊆ ball y R)
    (hout : ∀ x ∈ I, ball y R ⊆ ball x (κ * (r x / 2))) :
    I.Finite ∧ I.ncard ≤ Nat.ceil (C_d * κ ^ d) := by
  have hd_pos : 0 < d := hD.dim_pos
  have hC_pos : 0 < C_d := hD.const_pos
  have hK_pos : 0 < C_d * κ ^ d := mul_pos hC_pos (Real.rpow_pos_of_pos (by linarith) d)
  set N : ℕ := Nat.ceil (C_d * κ ^ d)
  have hfin_card : ∀ F : Finset Y, (F : Set Y) ⊆ I → F.card ≤ N := fun F hFI ↦ by
    have hdisjF : (F : Set Y).PairwiseDisjoint (fun x ↦ ball x (r x / 2)) :=
      fun x hx x' hx' hne ↦ hdisj (hFI hx) (hFI hx') hne
    have hsum_le : ∑ x ∈ F, μ (ball x (r x / 2)) ≤ μ (ball y R) := by
      rw [← measure_biUnion_finset hdisjF (fun _ _ ↦ measurableSet_ball)]
      exact measure_mono (iUnion₂_subset fun x hx ↦ hin x (hFI hx))
    have hterm : ∀ x ∈ F, μ (ball y R) ≤ ENNReal.ofReal (C_d * κ ^ d) * μ (ball x (r x / 2)) :=
      fun x hx ↦ (measure_mono (hout x (hFI hx))).trans
        (hD.measure_ball_mul_le x (half_pos (hr_pos x (hFI hx))) hκ)
    have hmul : (F.card : ℝ≥0∞) * μ (ball y R) ≤ ENNReal.ofReal (C_d * κ ^ d) * μ (ball y R) := by
      calc (F.card : ℝ≥0∞) * μ (ball y R)
        _ = ∑ _ ∈ F, μ (ball y R) := by simp
        _ ≤ ∑ x ∈ F, ENNReal.ofReal (C_d * κ ^ d) * μ (ball x (r x / 2)) :=
          Finset.sum_le_sum hterm
        _ = ENNReal.ofReal (C_d * κ ^ d) * ∑ x ∈ F, μ (ball x (r x / 2)) :=
          (Finset.mul_sum _ _ _).symm
        _ ≤ ENNReal.ofReal (C_d * κ ^ d) * μ (ball y R) :=
          mul_le_mul_right hsum_le _
    have hcard_le : (F.card : ℝ≥0∞) ≤ ENNReal.ofReal (C_d * κ ^ d) :=
      (ENNReal.mul_le_mul_iff_left (hBall y R hR).1.ne' (hBall y R hR).2.ne).mp hmul
    have hreal : (F.card : ℝ) ≤ C_d * κ ^ d := by
      rw [← ENNReal.ofReal_natCast] at hcard_le
      exact (ENNReal.ofReal_le_ofReal_iff hK_pos.le).mp hcard_le
    exact Nat.le_ceil _ |>.trans' (by exact_mod_cast (Nat.le_ceil (C_d * κ ^ d) |> fun _ ↦
      Nat.le_of_lt_succ (by
        have hceil := Nat.le_ceil (C_d * κ ^ d)
        have : (F.card : ℝ) < ((N + 1 : ℕ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast this)))
  have hIfin : I.Finite := by
    by_contra hinf
    obtain ⟨F, hFI, hFcard⟩ := (Set.Infinite.exists_subset_card_eq hinf (N + 1))
    have := hfin_card F hFI
    omega
  refine ⟨hIfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card I hIfin]
  exact hfin_card hIfin.toFinset (by simp)

/-- 1-Lipschitz cutoff `t ↦ max 0 (min 1 t)`. -/
private lemma abs_clamp_sub_clamp_le (a b : ℝ) :
    |max (0 : ℝ) (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := by
  have h1 : |max (0 : ℝ) (min 1 a) - max 0 (min 1 b)| ≤ |min 1 a - min 1 b| := by
    rcases le_total 0 (min 1 a) with ha | ha <;> rcases le_total 0 (min 1 b) with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha]
      exact (by linarith : min 1 a ≤ min 1 a - min 1 b).trans (le_abs_self _)
    · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb]
      exact (by linarith : min 1 b ≤ -(min 1 a - min 1 b)).trans (neg_le_abs _)
    · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
  have h2 : |min (1 : ℝ) a - min 1 b| ≤ |a - b| := by
    rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb
    · rw [min_eq_right ha, min_eq_right hb]
    · rw [min_eq_right ha, min_eq_left hb]
      rw [abs_of_nonpos (by linarith)]
      exact (by linarith : -(a - 1) ≤ -(a - b)).trans (neg_le_abs _)
    · rw [min_eq_left ha, min_eq_right hb]
      rw [abs_of_nonneg (by linarith)]
      exact (by linarith : 1 - b ≤ a - b).trans (le_abs_self _)
    · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
  exact h1.trans h2

end WhitneyHelpers

section WhitneyStructure

variable {Y : Type*} [PseudoMetricSpace Y]

/-- A Whitney covering and Lipschitz partition of unity on a proper open set `Ω ⊆ Y`. -/
structure WhitneyPartition (Ω : Set Y) where
  /-- The complement `Ωᶜ` is nonempty. -/
  compl_nonempty : Ωᶜ.Nonempty
  /-- Countable set of Whitney ball centers inside `Ω`. -/
  S : Set Y
  /-- Countability of `S`. -/
  countable : S.Countable
  /-- Every center lies in `Ω`. -/
  subset : S ⊆ Ω
  /-- Radius function `r x = Metric.infDist x Ωᶜ / 10`. -/
  r : Y → ℝ
  /-- Exact radius formula. -/
  r_eq : ∀ x, r x = Metric.infDist x Ωᶜ / 10
  /-- Positivity of `r` on `Ω`. -/
  r_pos : ∀ x ∈ Ω, 0 < r x
  /-- Pairwise disjointness of the core balls `ball x (r x / 2)`. -/
  disjoint_half : S.Pairwise fun x y ↦ Disjoint (ball x (r x / 2)) (ball y (r y / 2))
  /-- The doubled balls `ball i (2 * r i)` cover `Ω`. -/
  cover : Ω ⊆ ⋃ i : S, ball i.val (2 * r i.val)
  /-- The `4`-dilated balls remain inside `Ω`. -/
  four_ball_subset : ∀ i : S, ball i.val (4 * r i.val) ⊆ Ω
  /-- The `15`-dilated balls intersect `Ωᶜ`. -/
  fifteen_ball_meets_compl : ∀ i : S, (ball i.val (15 * r i.val) ∩ Ωᶜ).Nonempty
  /-- Uniform bounded overlap multiplicity `N_ov ≥ 1`. -/
  overlap : ℕ
  /-- Positivity of the overlap bound. -/
  overlap_pos : 0 < overlap
  /-- Every point lies in only finitely many `4`-dilated Whitney balls. -/
  finite_four_ball : ∀ y : Y, {i : S | y ∈ ball i.val (4 * r i.val)}.Finite
  /-- Uniform bound on the number of `4`-dilated Whitney balls containing `y`. -/
  ncard_four_ball_le : ∀ y : Y, {i : S | y ∈ ball i.val (4 * r i.val)}.ncard ≤ overlap
  /-- Subordinate Lipschitz partition of unity. -/
  φ : S → Y → ℝ
  /-- Nonnegativity of `φ_i`. -/
  φ_nonneg : ∀ i y, 0 ≤ φ i y
  /-- Upper bound `φ_i ≤ 1`. -/
  φ_le_one : ∀ i y, φ i y ≤ 1
  /-- Support of `φ_i` is contained in `ball i (3 * r i)`. -/
  φ_eq_zero_of_notMem : ∀ i y, y ∉ ball i.val (3 * r i.val) → φ i y = 0
  /-- Lower bound on the `2`-dilated ball. -/
  φ_ge_on_two_ball : ∀ i y, y ∈ ball i.val (2 * r i.val) → (overlap : ℝ)⁻¹ ≤ φ i y
  /-- Partition of unity sums to `1` on `Ω`. -/
  tsum_φ_of_mem : ∀ y ∈ Ω, ∑' i : S, φ i y = 1
  /-- Partition of unity vanishes outside `Ω`. -/
  tsum_φ_of_notMem : ∀ y ∉ Ω, ∑' i : S, φ i y = 0
  /-- Global Lipschitz bound on `φ_i`. -/
  φ_lipschitz : ∀ i y z, |φ i y - φ i z| ≤ (1 + 6 * (overlap : ℝ)) * (r i.val)⁻¹ * dist y z

/-- Existence of a `WhitneyPartition Ω` for any proper nonempty open set `Ω` in a polynomial
doubling space, with uniform overlap constant `Nat.ceil (C_d * 50 ^ d) + 1`. -/
theorem exists_whitneyPartition [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure Y} {d C_d : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    {Ω : Set Y} (hΩ_open : IsOpen Ω) (hΩc_ne : Ωᶜ.Nonempty) :
    ∃ W : WhitneyPartition Ω, W.overlap = Nat.ceil (C_d * (50 : ℝ) ^ d) + 1 := by
  classical
  have hD_mm := isDoublingMetricMeasure_of_isPolyDoubling hD hBall
  have hSep : SeparableSpace Y := hD_mm.toSeparableSpace
  set r : Y → ℝ := fun x ↦ Metric.infDist x Ωᶜ / 10
  have hr_pos : ∀ x ∈ Ω, 0 < r x := fun x hx ↦ by
    have hne : Metric.infDist x Ωᶜ ≠ 0 := by
      intro h0
      have hx' : x ∈ Ωᶜ := (hΩ_open.isClosed_compl.mem_iff_infDist_zero hΩc_ne).mpr h0
      exact hx' hx
    exact div_pos (lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hne)) (by norm_num)
  have hr_lip : ∀ x y, 10 * r x ≤ 10 * r y + dist x y := fun x y ↦ by
    dsimp only [r]
    have h := Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := Ωᶜ)
    linarith
  have hfour_sub : ∀ x ∈ Ω, ball x (4 * r x) ⊆ Ω := fun x hx y hy ↦ by
    by_contra hyc
    have hinf : Metric.infDist x Ωᶜ ≤ dist x y := Metric.infDist_le_dist_of_mem hyc
    have hdy : dist x y < 4 * r x := by rw [dist_comm]; exact mem_ball.mp hy
    have hrx : 0 < r x := hr_pos x hx
    dsimp only [r] at hdy hrx
    linarith
  have hfifteen_compl : ∀ x ∈ Ω, (ball x (15 * r x) ∩ Ωᶜ).Nonempty := fun x hx ↦ by
    have hlt : Metric.infDist x Ωᶜ < 15 * r x := by
      have hrx := hr_pos x hx
      dsimp only [r] at hrx ⊢; linarith
    obtain ⟨z, hzΩc, hdz⟩ := (Metric.infDist_lt_iff hΩc_ne).mp hlt
    exact ⟨z, by rw [mem_ball, dist_comm]; exact hdz, hzΩc⟩
  -- Construct maximal disjoint net `S ⊆ Ω` via Zorn's lemma
  set F : Set (Set Y) :=
    {T : Set Y | T ⊆ Ω ∧ T.Pairwise fun x y ↦ Disjoint (ball x (r x / 2)) (ball y (r y / 2))}
  have hchain : ∀ c ⊆ F, IsChain (· ⊆ ·) c → ∃ ub ∈ F, ∀ s ∈ c, s ⊆ ub := by
    intro c hcF hc
    refine ⟨⋃₀ c, ⟨sUnion_subset fun T hT ↦ (hcF hT).1, ?_⟩, fun s hs ↦ subset_sUnion_of_mem hs⟩
    intro x hx y hy hne
    obtain ⟨Tx, hTx, hxTx⟩ := mem_sUnion.mp hx
    obtain ⟨Ty, hTy, hyTy⟩ := mem_sUnion.mp hy
    rcases hc.total hTx hTy with hsub | hsub
    · exact (hcF hTy).2 (hsub hxTx) hyTy hne
    · exact (hcF hTx).2 hxTx (hsub hyTy) hne
  obtain ⟨S, hSF, hSmax⟩ := zorn_subset F hchain
  have hS_sub : S ⊆ Ω := hSF.1
  have hS_disj : S.Pairwise fun x y ↦ Disjoint (ball x (r x / 2)) (ball y (r y / 2)) := hSF.2
  have hS_count : S.Countable := by
    obtain ⟨D, hDc, hDd⟩ := exists_countable_dense Y
    have hpick : ∀ x : S, ∃ d ∈ D, d ∈ ball x.val (r x.val / 2) := fun x ↦ by
      obtain ⟨d, hdb, hdD⟩ := hDd.inter_open_nonempty _ isOpen_ball
        ⟨x.val, mem_ball_self (half_pos (hr_pos x.val (hS_sub x.property)))⟩
      exact ⟨d, hdD, hdb⟩
    choose f hfD hfb using hpick
    let f' : S → D := fun x ↦ ⟨f x, hfD x⟩
    have hinj : Function.Injective f' := fun x y hxy ↦ by
      by_contra hne
      have hd := hS_disj x.property y.property (Subtype.coe_ne_coe.mpr hne)
      have h1 := hfb x
      have hfxy : f x = f y := congrArg Subtype.val hxy
      rw [hfxy] at h1
      exact Set.disjoint_left.mp hd h1 (hfb y)
    have : Countable D := hDc.to_subtype
    exact countable_coe_iff.mp (Function.Injective.countable hinj)
  have hcover : Ω ⊆ ⋃ i : S, ball i.val (2 * r i.val) := fun y hy ↦ by
    by_contra hnot
    simp only [mem_iUnion, not_exists] at hnot
    have hdisj_y : ∀ x ∈ S, Disjoint (ball y (r y / 2)) (ball x (r x / 2)) := fun x hx ↦ by
      rw [Set.disjoint_left]
      intro z hzy hzx
      have hd1 : dist y x < r y / 2 + r x / 2 := by
        have h1 : dist y z < r y / 2 := by rw [dist_comm]; exact mem_ball.mp hzy
        have h2 : dist z x < r x / 2 := mem_ball.mp hzx
        linarith [dist_triangle y z x]
      have hd2 : 10 * r y ≤ 10 * r x + dist y x := hr_lip y x
      have hge : 2 * r x ≤ dist y x := not_lt.mp (by simpa [mem_ball] using hnot ⟨x, hx⟩)
      linarith [hr_pos x (hS_sub hx)]
    have hmemF : S ∪ {y} ∈ F := by
      refine ⟨union_subset hS_sub (singleton_subset_iff.mpr hy), ?_⟩
      intro u hu v hv huv
      rcases hu with hu | rfl <;> rcases hv with hv | rfl
      · exact hS_disj hu hv huv
      · exact (hdisj_y u hu).symm
      · exact hdisj_y v hv
      · exact absurd rfl huv
    have hyS : y ∈ S := (hSmax hmemF subset_union_left) (mem_union_right S (mem_singleton y))
    exact hnot ⟨y, hyS⟩ (mem_ball_self (by linarith [hr_pos y hy]))
  -- Bounded overlap of 4-dilated balls
  set N_ov : ℕ := Nat.ceil (C_d * (50 : ℝ) ^ d) + 1
  have hN_ov_pos : 0 < N_ov := Nat.succ_pos _
  have hfour_ov : ∀ y : Y,
      {i : S | y ∈ ball i.val (4 * r i.val)}.Finite ∧
        {i : S | y ∈ ball i.val (4 * r i.val)}.ncard ≤ N_ov := fun y ↦ by
    by_cases hyΩ : y ∈ Ω
    · set I : Set Y := {x ∈ S | y ∈ ball x (4 * r x)}
      have hry_pos : 0 < r y := hr_pos y hyΩ
      have hr_comp : ∀ x ∈ I, r y < (7 / 5 : ℝ) * r x ∧ r x < (5 / 3 : ℝ) * r y := fun x hx ↦ by
        have hd : dist y x < 4 * r x := mem_ball.mp hx.2
        have h1 : 10 * r y ≤ 10 * r x + dist y x := hr_lip y x
        have h2 : 10 * r x ≤ 10 * r y + dist x y := hr_lip x y
        rw [dist_comm] at h2
        constructor <;> linarith
      have hpack := finite_ncard_le_of_ball_packing hD hBall (I := I) (r := r) (y := y)
        (R := 9 * r y) (κ := 50) (by positivity) (by norm_num)
        (fun x hx ↦ hr_pos x (hS_sub hx.1))
        (hS_disj.mono fun x hx ↦ hx.1)
        (fun x hx z hz ↦ by
          rw [mem_ball] at hz ⊢
          have h1 : dist z x < r x / 2 := hz
          have h2 : dist x y < 4 * r x := by rw [dist_comm]; exact mem_ball.mp hx.2
          have h3 := (hr_comp x hx).2
          linarith [dist_triangle z x y])
        (fun x hx z hz ↦ by
          rw [mem_ball] at hz ⊢
          have h1 : dist z y < 9 * r y := hz
          have h2 : dist y x < 4 * r x := mem_ball.mp hx.2
          have h3 := (hr_comp x hx).1
          linarith [dist_triangle z y x])
      have himg : Subtype.val '' {i : S | y ∈ ball i.val (4 * r i.val)} = I := by
        ext x; constructor
        · rintro ⟨⟨x, hxS⟩, hx, rfl⟩; exact ⟨hxS, hx⟩
        · rintro ⟨hxS, hx⟩; exact ⟨⟨x, hxS⟩, hx, rfl⟩
      have hfin : {i : S | y ∈ ball i.val (4 * r i.val)}.Finite :=
        Set.Finite.of_finite_image (by rw [himg]; exact hpack.1) Subtype.val_injective.injOn
      have hnc : {i : S | y ∈ ball i.val (4 * r i.val)}.ncard ≤ N_ov := by
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
        exact hpack.2.trans (Nat.le_succ _)
      exact ⟨hfin, hnc⟩
    · have hempty : {i : S | y ∈ ball i.val (4 * r i.val)} = ∅ := by
        ext i; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro hy; exact hyΩ (hfour_sub i.val (hS_sub i.property) hy)
      rw [hempty]
      exact ⟨finite_empty, by simp⟩
  -- Construct Lipschitz cutoff `ψ_i` and partition of unity `φ_i`
  set ψ : S → Y → ℝ := fun i y ↦ max 0 (min 1 (3 - dist y i.val / r i.val))
  have hψ_nn : ∀ i y, 0 ≤ ψ i y := fun _ _ ↦ le_max_left _ _
  have hψ_le1 : ∀ i y, ψ i y ≤ 1 := fun _ _ ↦ max_le zero_le_one (min_le_left _ _)
  have hψ_one : ∀ i y, y ∈ ball i.val (2 * r i.val) → ψ i y = 1 := fun i y hy ↦ by
    have hri := hr_pos i.val (hS_sub i.property)
    have hd : dist y i.val / r i.val < 2 :=
      (div_lt_iff₀ hri).mpr (by simpa [mem_ball, mul_comm] using hy)
    dsimp only [ψ]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hψ_zero : ∀ i y, y ∉ ball i.val (3 * r i.val) → ψ i y = 0 := fun i y hy ↦ by
    have hri := hr_pos i.val (hS_sub i.property)
    have hd : 3 ≤ dist y i.val / r i.val := (le_div_iff₀ hri).mpr (by
      have := not_lt.mp (by simpa [mem_ball] using hy); linarith)
    dsimp only [ψ]
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  have hψ_lip : ∀ i y z, |ψ i y - ψ i z| ≤ (r i.val)⁻¹ * dist y z := fun i y z ↦ by
    have hri := hr_pos i.val (hS_sub i.property)
    calc |ψ i y - ψ i z|
      _ ≤ |(3 - dist y i.val / r i.val) - (3 - dist z i.val / r i.val)| :=
          abs_clamp_sub_clamp_le _ _
      _ = |dist z i.val - dist y i.val| / r i.val := by
        rw [show (3 - dist y i.val / r i.val) - (3 - dist z i.val / r i.val) =
            (dist z i.val - dist y i.val) / r i.val by ring, abs_div, abs_of_pos hri]
      _ ≤ dist z y / r i.val := div_le_div_of_nonneg_right (abs_dist_sub_le z y i.val) hri.le
      _ = (r i.val)⁻¹ * dist y z := by rw [dist_comm, div_eq_inv_mul]
  have hψ_supp_fin : ∀ y : Y, (Function.support fun i : S ↦ ψ i y).Finite := fun y ↦
    (hfour_ov y).1.subset fun i hi ↦ by
      by_contra hnot
      have hnot3 : y ∉ ball i.val (3 * r i.val) :=
          fun h3 ↦ hnot (show y ∈ ball i.val (4 * r i.val) from by
        rw [mem_ball] at h3 ⊢; linarith [hr_pos i.val (hS_sub i.property)])
      exact hi (hψ_zero i y hnot3)
  set Ψ : Y → ℝ := fun y ↦ ∑' i : S, ψ i y
  have hΨ_ge1 : ∀ y ∈ Ω, 1 ≤ Ψ y := fun y hy ↦ by
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hcover hy)
    have hfin := hψ_supp_fin y
    have hsum : (∑' i : S, ψ i y) = ∑ i ∈ hfin.toFinset, ψ i y :=
      tsum_eq_sum fun i hi ↦ by
        simp only [Finite.mem_toFinset, Function.mem_support, not_not] at hi; exact hi
    have hmem : i₀ ∈ hfin.toFinset := by
      simp only [Finite.mem_toFinset, Function.mem_support, hψ_one i₀ y hi₀]
      exact one_ne_zero
    calc (1 : ℝ) = ψ i₀ y := (hψ_one i₀ y hi₀).symm
      _ ≤ ∑ i ∈ hfin.toFinset, ψ i y :=
        Finset.single_le_sum (fun i _ ↦ hψ_nn i y) hmem
      _ = ∑' i : S, ψ i y := hsum.symm
      _ = Ψ y := rfl
  have hΨ_le_Nov : ∀ y : Y, Ψ y ≤ N_ov := fun y ↦ by
    have hF := (hfour_ov y).1
    have hsum : Ψ y = ∑ i ∈ hF.toFinset, ψ i y := tsum_eq_sum fun i hi ↦ by
      simp only [Finite.mem_toFinset, mem_ofPred_eq] at hi
      exact hψ_zero i y fun h3 ↦ hi (by
        rw [mem_ball] at h3 ⊢; linarith [hr_pos i.val (hS_sub i.property)])
    calc Ψ y = ∑ i ∈ hF.toFinset, ψ i y := hsum
      _ ≤ ∑ _ ∈ hF.toFinset, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hψ_le1 i y
      _ = (hF.toFinset.card : ℝ) := by simp
      _ ≤ (N_ov : ℝ) := by
        exact_mod_cast (Set.ncard_eq_toFinset_card _ hF ▸ (hfour_ov y).2)
  set φ : S → Y → ℝ := fun i y ↦ if y ∈ Ω then ψ i y / Ψ y else 0
  have hφ_nn : ∀ i y, 0 ≤ φ i y := fun i y ↦ by
    dsimp only [φ]; split_ifs with hy
    · exact div_nonneg (hψ_nn i y) (by linarith [hΨ_ge1 y hy])
    · exact le_rfl
  have hφ_le1 : ∀ i y, φ i y ≤ 1 := fun i y ↦ by
    dsimp only [φ]; split_ifs with hy
    · exact (div_le_one (by linarith [hΨ_ge1 y hy])).mpr ((hψ_le1 i y).trans (hΨ_ge1 y hy))
    · exact zero_le_one
  have hφ_zero : ∀ i y, y ∉ ball i.val (3 * r i.val) → φ i y = 0 := fun i y hy ↦ by
    dsimp only [φ]; split_ifs
    · rw [hψ_zero i y hy, zero_div]
    · rfl
  have hφ_ge : ∀ i y, y ∈ ball i.val (2 * r i.val) → (N_ov : ℝ)⁻¹ ≤ φ i y := fun i y hy ↦ by
    have hyΩ : y ∈ Ω := hfour_sub i.val (hS_sub i.property) (by
      rw [mem_ball] at hy ⊢; linarith [hr_pos i.val (hS_sub i.property)])
    dsimp only [φ]
    simp only [hyΩ, ↓reduceIte, hψ_one i y hy, one_div]
    exact inv_anti₀ (by linarith [hΨ_ge1 y hyΩ]) (hΨ_le_Nov y)
  have htsum_mem : ∀ y ∈ Ω, ∑' i : S, φ i y = 1 := fun y hy ↦ by
    have hΨ_pos : 0 < Ψ y := by linarith [hΨ_ge1 y hy]
    have hfin := hψ_supp_fin y
    have hsum_ψ : ∑ i ∈ hfin.toFinset, ψ i y = Ψ y := (tsum_eq_sum fun i hi ↦ by
      simp only [Finite.mem_toFinset, Function.mem_support, not_not] at hi; exact hi).symm
    have hsum_φ : ∑' i : S, φ i y = ∑ i ∈ hfin.toFinset, (ψ i y / Ψ y) := by
      rw [tsum_eq_sum (s := hfin.toFinset)]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [φ]; simp only [hy, ↓reduceIte]
      · intro i hi
        simp only [Finite.mem_toFinset, Function.mem_support, not_not] at hi
        dsimp only [φ]; simp only [hy, ↓reduceIte, hi, zero_div]
    rw [hsum_φ, ← Finset.sum_div, hsum_ψ, div_self hΨ_pos.ne']
  have htsum_notMem : ∀ y ∉ Ω, ∑' i : S, φ i y = 0 := fun y hy ↦ by
    have h0 : ∀ i : S, φ i y = 0 := fun i ↦ by dsimp only [φ]; simp only [hy, ↓reduceIte]
    simp [h0]
  have hφ_lip : ∀ i y z, |φ i y - φ i z| ≤ (1 + 6 * (N_ov : ℝ)) * (r i.val)⁻¹ * dist y z := by
    intro i y z
    have hri := hr_pos i.val (hS_sub i.property)
    by_cases hfar : r i.val ≤ dist y z
    · calc |φ i y - φ i z|
        _ ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith [hφ_le1 i y, hφ_nn i z],
            by linarith [hφ_le1 i z, hφ_nn i y]⟩
        _ ≤ (r i.val)⁻¹ * dist y z := by
          rw [inv_mul_eq_div]; exact (one_le_div hri).mpr hfar
        _ ≤ (1 + 6 * (N_ov : ℝ)) * ((r i.val)⁻¹ * dist y z) :=
          le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) N_ov])
        _ = (1 + 6 * (N_ov : ℝ)) * (r i.val)⁻¹ * dist y z := by ring
    · push Not at hfar
      by_cases hyz : y ∉ ball i.val (3 * r i.val) ∧ z ∉ ball i.val (3 * r i.val)
      · rw [hφ_zero i y hyz.1, hφ_zero i z hyz.2, sub_self, abs_zero]; positivity
      · have h4 : y ∈ ball i.val (4 * r i.val) ∧ z ∈ ball i.val (4 * r i.val) := by
          rw [not_and_or, not_not, not_not] at hyz
          rcases hyz with hy3 | hz3
          · refine ⟨by rw [mem_ball] at hy3 ⊢; linarith, ?_⟩
            rw [mem_ball] at hy3 ⊢
            linarith [dist_triangle z y i.val, dist_comm y z]
          · refine ⟨?_, by rw [mem_ball] at hz3 ⊢; linarith⟩
            rw [mem_ball] at hz3 ⊢
            linarith [dist_triangle y z i.val]
        have hyΩ : y ∈ Ω := hfour_sub i.val (hS_sub i.property) h4.1
        have hzΩ : z ∈ Ω := hfour_sub i.val (hS_sub i.property) h4.2
        have hΨy : 1 ≤ Ψ y := hΨ_ge1 y hyΩ
        have hΨz : 1 ≤ Ψ z := hΨ_ge1 z hzΩ
        have hΨ_diff : |Ψ z - Ψ y| ≤ 6 * (N_ov : ℝ) * (r i.val)⁻¹ * dist y z := by
          set Fy := (hfour_ov y).1.toFinset
          set Fz := (hfour_ov z).1.toFinset
          set U := Fy ∪ Fz
          have hsum_y : Ψ y = ∑ j ∈ U, ψ j y := tsum_eq_sum fun j hj ↦ by
            have hjy : j ∉ Fy := fun h ↦ hj (Finset.mem_union_left _ h)
            simp only [Fy, Finite.mem_toFinset, mem_ofPred_eq] at hjy
            exact hψ_zero j y fun h3 ↦ hjy (by
              rw [mem_ball] at h3 ⊢; linarith [hr_pos j.val (hS_sub j.property)])
          have hsum_z : Ψ z = ∑ j ∈ U, ψ j z := tsum_eq_sum fun j hj ↦ by
            have hjz : j ∉ Fz := fun h ↦ hj (Finset.mem_union_right _ h)
            simp only [Fz, Finite.mem_toFinset, mem_ofPred_eq] at hjz
            exact hψ_zero j z fun h3 ↦ hjz (by
              rw [mem_ball] at h3 ⊢; linarith [hr_pos j.val (hS_sub j.property)])
          have hrj_ge : ∀ j ∈ U, r i.val ≤ 3 * r j.val := fun j hj ↦ by
            have hdist_ij : dist i.val j.val < 4 * r i.val + 4 * r j.val := by
              rcases Finset.mem_union.mp hj with hjy | hjz
              · simp only [Fy, Finite.mem_toFinset, mem_ofPred_eq, mem_ball] at hjy
                have hiy : dist i.val y < 4 * r i.val := by rw [dist_comm]; exact mem_ball.mp h4.1
                linarith [dist_triangle i.val y j.val]
              · simp only [Fz, Finite.mem_toFinset, mem_ofPred_eq, mem_ball] at hjz
                have hiz : dist i.val z < 4 * r i.val := by rw [dist_comm]; exact mem_ball.mp h4.2
                linarith [dist_triangle i.val z j.val]
            have hlip := hr_lip i.val j.val
            linarith [hr_pos j.val (hS_sub j.property)]
          have hU_card : (U.card : ℝ) ≤ 2 * (N_ov : ℝ) := by
            have h1 : Fy.card ≤ N_ov := Set.ncard_eq_toFinset_card _ (hfour_ov y).1 ▸ (hfour_ov y).2
            have h2 : Fz.card ≤ N_ov := Set.ncard_eq_toFinset_card _ (hfour_ov z).1 ▸ (hfour_ov z).2
            have h3 : U.card ≤ Fy.card + Fz.card := Finset.card_union_le Fy Fz
            exact_mod_cast (h3.trans (by omega : Fy.card + Fz.card ≤ 2 * N_ov))
          rw [hsum_z, hsum_y, ← Finset.sum_sub_distrib]
          calc |∑ j ∈ U, (ψ j z - ψ j y)|
            _ ≤ ∑ j ∈ U, |ψ j z - ψ j y| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _ ∈ U, (3 * (r i.val)⁻¹ * dist y z) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hrj_pos := hr_pos j.val (hS_sub j.property)
              have hinv : (r j.val)⁻¹ ≤ 3 * (r i.val)⁻¹ := by
                rw [inv_le_iff_one_le_mul₀ hrj_pos]
                have := hrj_ge j hj
                calc (1 : ℝ) = (r i.val)⁻¹ * r i.val := (inv_mul_cancel₀ hri.ne').symm
                  _ ≤ (r i.val)⁻¹ * (3 * r j.val) :=
                    mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hri.le)
                  _ = 3 * (r i.val)⁻¹ * r j.val := by ring
              calc |ψ j z - ψ j y| ≤ (r j.val)⁻¹ * dist z y := hψ_lip j z y
                _ = (r j.val)⁻¹ * dist y z := by rw [dist_comm]
                _ ≤ 3 * (r i.val)⁻¹ * dist y z := mul_le_mul_of_nonneg_right hinv dist_nonneg
            _ = (U.card : ℝ) * (3 * (r i.val)⁻¹ * dist y z) := by simp
            _ ≤ (2 * (N_ov : ℝ)) * (3 * (r i.val)⁻¹ * dist y z) :=
              mul_le_mul_of_nonneg_right hU_card (by positivity)
            _ = 6 * (N_ov : ℝ) * (r i.val)⁻¹ * dist y z := by ring
        dsimp only [φ]
        simp only [hyΩ, hzΩ, ↓reduceIte]
        have hid : ψ i y / Ψ y - ψ i z / Ψ z =
            (ψ i y - ψ i z) / Ψ y + ψ i z * (Ψ z - Ψ y) / (Ψ y * Ψ z) := by
          field_simp [(by linarith : Ψ y ≠ 0), (by linarith : Ψ z ≠ 0)]; ring
        rw [hid]
        calc |(ψ i y - ψ i z) / Ψ y + ψ i z * (Ψ z - Ψ y) / (Ψ y * Ψ z)|
          _ ≤ |(ψ i y - ψ i z) / Ψ y| + |ψ i z * (Ψ z - Ψ y) / (Ψ y * Ψ z)| := abs_add_le _ _
          _ ≤ |ψ i y - ψ i z| + |Ψ z - Ψ y| := by
            refine add_le_add ?_ ?_
            · rw [abs_div, abs_of_pos (show 0 < Ψ y by linarith)]
              exact div_le_self (abs_nonneg _) hΨy
            · rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < Ψ y * Ψ z),
                abs_of_nonneg (hψ_nn i z)]
              calc ψ i z * |Ψ z - Ψ y| / (Ψ y * Ψ z)
                _ ≤ 1 * |Ψ z - Ψ y| / (1 * 1) := by
                  refine div_le_div₀ (by positivity)
                    (mul_le_mul_of_nonneg_right (hψ_le1 i z) (abs_nonneg _))
                    (by norm_num) (mul_le_mul hΨy hΨz zero_le_one (by linarith))
                _ = |Ψ z - Ψ y| := by ring
          _ ≤ (r i.val)⁻¹ * dist y z + 6 * (N_ov : ℝ) * (r i.val)⁻¹ * dist y z :=
            add_le_add (hψ_lip i y z) hΨ_diff
          _ = (1 + 6 * (N_ov : ℝ)) * (r i.val)⁻¹ * dist y z := by ring
  exact ⟨{
    compl_nonempty := hΩc_ne
    S := S
    countable := hS_count
    subset := hS_sub
    r := r
    r_eq := fun _ ↦ rfl
    r_pos := hr_pos
    disjoint_half := hS_disj
    cover := hcover
    four_ball_subset := fun i ↦ hfour_sub i.val (hS_sub i.property)
    fifteen_ball_meets_compl := fun i ↦ hfifteen_compl i.val (hS_sub i.property)
    overlap := N_ov
    overlap_pos := hN_ov_pos
    finite_four_ball := fun y ↦ (hfour_ov y).1
    ncard_four_ball_le := fun y ↦ (hfour_ov y).2
    φ := φ
    φ_nonneg := hφ_nn
    φ_le_one := hφ_le1
    φ_eq_zero_of_notMem := hφ_zero
    φ_ge_on_two_ball := hφ_ge
    tsum_φ_of_mem := htsum_mem
    tsum_φ_of_notMem := htsum_notMem
    φ_lipschitz := hφ_lip
  }, rfl⟩

namespace WhitneyPartition

variable {Ω : Set Y} (W : WhitneyPartition Ω)

/-- Every partition function `W.φ i` is continuous. -/
theorem continuous_φ (i : W.S) : Continuous (W.φ i) := by
  rw [Metric.continuous_iff]
  intro y ε hε
  set L := (1 + 6 * (W.overlap : ℝ)) * (W.r i.val)⁻¹
  have hri : 0 < W.r i.val := W.r_pos i.val (W.subset i.property)
  have hL : 0 < L := by positivity
  refine ⟨ε / L, div_pos hε hL, fun z hz ↦ ?_⟩
  rw [Real.dist_eq]
  calc |W.φ i z - W.φ i y| ≤ L * dist z y := W.φ_lipschitz i z y
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hz hL
    _ = ε := mul_div_cancel₀ ε hL.ne'

/-- Every partition function `W.φ i` is measurable. -/
theorem measurable_φ [MeasurableSpace Y] [OpensMeasurableSpace Y] (i : W.S) :
    Measurable (W.φ i) :=
  (W.continuous_φ i).measurable

/-- Every partition function `W.φ i` is integrable when balls have finite measure. -/
theorem integrable_φ [MeasurableSpace Y] [OpensMeasurableSpace Y] {μ : Measure Y}
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤) (i : W.S) :
    Integrable (W.φ i) μ := by
  have hri : 0 < W.r i.val := W.r_pos i.val (W.subset i.property)
  refine ⟨(W.measurable_φ i).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  calc ∫⁻ y, ‖W.φ i y‖ₑ ∂μ
    _ ≤ ∫⁻ y, (ball i.val (3 * W.r i.val)).indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂μ := by
      refine lintegral_mono fun y ↦ ?_
      by_cases hy : y ∈ ball i.val (3 * W.r i.val)
      · rw [indicator_of_mem hy, ← ofReal_norm, Real.norm_eq_abs,
          abs_of_nonneg (W.φ_nonneg i y)]
        exact ENNReal.ofReal_le_one.mpr (W.φ_le_one i y)
      · rw [indicator_of_notMem hy, W.φ_eq_zero_of_notMem i y hy, eNorm_zero]
    _ = μ (ball i.val (3 * W.r i.val)) := by
      rw [lintegral_indicator measurableSet_ball, setLIntegral_one]
    _ < ⊤ := (hBall i.val (3 * W.r i.val) (by positivity)).2

/-- Lower bound on `∫ W.φ i ∂μ` in terms of `μ (ball i (15 * W.r i))`. -/
theorem integral_φ_ge [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure Y} {d C_d : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤) (i : W.S) :
    (W.overlap : ℝ)⁻¹ * (C_d * (15 / 2 : ℝ) ^ d)⁻¹ *
      (μ (ball i.val (15 * W.r i.val))).toReal ≤ ∫ y, W.φ i y ∂μ := by
  have hri : 0 < W.r i.val := W.r_pos i.val (W.subset i.property)
  have hNov : (0 : ℝ) < W.overlap := Nat.cast_pos.mpr W.overlap_pos
  have hK : 0 < C_d * (15 / 2 : ℝ) ^ d :=
    mul_pos hD.const_pos (Real.rpow_pos_of_pos (by norm_num) d)
  have hdoub : μ (ball i.val (15 * W.r i.val)) ≤
      ENNReal.ofReal (C_d * (15 / 2 : ℝ) ^ d) * μ (ball i.val (2 * W.r i.val)) := by
    have h := hD.measure_ball_mul_le i.val (by positivity : 0 < 2 * W.r i.val)
      (show (1 : ℝ) ≤ 15 / 2 by norm_num)
    rwa [show (15 / 2 : ℝ) * (2 * W.r i.val) = 15 * W.r i.val by ring] at h
  have hreal_doub : (μ (ball i.val (15 * W.r i.val))).toReal ≤
      C_d * (15 / 2 : ℝ) ^ d * (μ (ball i.val (2 * W.r i.val))).toReal := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hBall i.val (2 * W.r i.val) (by positivity)).2.ne)
      hdoub
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK.le] at h1
  have hint_ind : Integrable
      ((ball i.val (2 * W.r i.val)).indicator (fun _ ↦ (W.overlap : ℝ)⁻¹)) μ :=
    (integrableOn_const (hBall i.val (2 * W.r i.val) (by positivity)).2.ne).integrable_indicator
      measurableSet_ball
  have hle : ∫ y, (ball i.val (2 * W.r i.val)).indicator (fun _ ↦ (W.overlap : ℝ)⁻¹) y ∂μ ≤
      ∫ y, W.φ i y ∂μ := by
    refine integral_mono hint_ind (W.integrable_φ hBall i) fun y ↦ ?_
    by_cases hy : y ∈ ball i.val (2 * W.r i.val)
    · rw [indicator_of_mem hy]; exact W.φ_ge_on_two_ball i y hy
    · rw [indicator_of_notMem hy]; exact W.φ_nonneg i y
  rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul, mul_comm,
    Measure.real_def] at hle
  calc (W.overlap : ℝ)⁻¹ * (C_d * (15 / 2 : ℝ) ^ d)⁻¹ * (μ (ball i.val (15 * W.r i.val))).toReal
    _ ≤ (W.overlap : ℝ)⁻¹ * (C_d * (15 / 2 : ℝ) ^ d)⁻¹ *
          (C_d * (15 / 2 : ℝ) ^ d * (μ (ball i.val (2 * W.r i.val))).toReal) := by
      gcongr
    _ = (W.overlap : ℝ)⁻¹ * (μ (ball i.val (2 * W.r i.val))).toReal := by
      rw [← mul_assoc, mul_assoc (W.overlap : ℝ)⁻¹, inv_mul_cancel₀ hK.ne', mul_one]
    _ ≤ ∫ y, W.φ i y ∂μ := hle

/-- Strict positivity of `∫ W.φ i ∂μ`. -/
theorem integral_φ_pos [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure Y} {d C_d : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤) (i : W.S) :
    0 < ∫ y, W.φ i y ∂μ := by
  have hri : 0 < W.r i.val := W.r_pos i.val (W.subset i.property)
  have hNov : (0 : ℝ) < W.overlap := Nat.cast_pos.mpr W.overlap_pos
  have hK : 0 < C_d * (15 / 2 : ℝ) ^ d :=
    mul_pos hD.const_pos (Real.rpow_pos_of_pos (by norm_num) d)
  have hvol : 0 < (μ (ball i.val (15 * W.r i.val))).toReal :=
    ENNReal.toReal_pos (hBall i.val (15 * W.r i.val) (by positivity)).1.ne'
      (hBall i.val (15 * W.r i.val) (by positivity)).2.ne
  exact lt_of_lt_of_le (by positivity) (W.integral_φ_ge hD hBall i)

/-- Volume packing bound: the `15`-dilated Whitney balls have total measure controlled by `μ Ω`. -/
theorem tsum_measure_fifteen_ball_le [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure Y} {d C_d : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) :
    ∑' i : W.S, μ (ball i.val (15 * W.r i.val)) ≤ ENNReal.ofReal (C_d * (30 : ℝ) ^ d) * μ Ω := by
  have : Countable W.S := W.countable.to_subtype
  have hterm : ∀ i : W.S,
      μ (ball i.val (15 * W.r i.val)) ≤
        ENNReal.ofReal (C_d * (30 : ℝ) ^ d) * μ (ball i.val (W.r i.val / 2)) := fun i ↦ by
    have h := hD.measure_ball_mul_le i.val (half_pos (W.r_pos i.val (W.subset i.property)))
      (show (1 : ℝ) ≤ 30 by norm_num)
    rwa [show (30 : ℝ) * (W.r i.val / 2) = 15 * W.r i.val by ring] at h
  have hdisj : Pairwise fun i j : W.S ↦
      Disjoint (ball i.val (W.r i.val / 2)) (ball j.val (W.r j.val / 2)) := fun i j hij ↦
    W.disjoint_half i.property j.property (Subtype.coe_ne_coe.mpr hij)
  have hsub : (⋃ i : W.S, ball i.val (W.r i.val / 2)) ⊆ Ω := iUnion_subset fun i y hy ↦
    W.four_ball_subset i (by
      rw [mem_ball] at hy ⊢; linarith [W.r_pos i.val (W.subset i.property)])
  calc ∑' i : W.S, μ (ball i.val (15 * W.r i.val))
    _ ≤ ∑' i : W.S, ENNReal.ofReal (C_d * (30 : ℝ) ^ d) * μ (ball i.val (W.r i.val / 2)) :=
      tsum_le_tsum hterm
    _ = ENNReal.ofReal (C_d * (30 : ℝ) ^ d) * ∑' i : W.S, μ (ball i.val (W.r i.val / 2)) :=
      ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (C_d * (30 : ℝ) ^ d) * μ (⋃ i : W.S, ball i.val (W.r i.val / 2)) := by
      rw [measure_iUnion hdisj (fun _ ↦ measurableSet_ball)]
    _ ≤ ENNReal.ofReal (C_d * (30 : ℝ) ^ d) * μ Ω :=
      mul_le_mul_right (measure_mono hsub) _

/-- Rescaled `W.φ i` is an `IsHolderBump` on `ball i (15 * W.r i)` for every `0 < α ≤ 1`. -/
theorem isHolderBump_φ [MeasurableSpace Y]
    {μ : Measure Y} {α : ℝ} (hα_pos : 0 < α) (hα_le1 : α ≤ 1)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤) (i : W.S) :
    IsHolderBump μ α i.val (15 * W.r i.val)
      (fun y ↦ ((μ (ball i.val (15 * W.r i.val))).toReal *
        (15 * (1 + 6 * (W.overlap : ℝ))))⁻¹ * W.φ i y) := by
  have hri := W.r_pos i.val (W.subset i.property)
  have hNov : (0 : ℝ) < W.overlap := Nat.cast_pos.mpr W.overlap_pos
  refine isHolderBump_of_lipschitz (B := 1) hα_pos hα_le1 (by positivity)
    (hBall i.val (15 * W.r i.val) (by positivity)).1
    (hBall i.val (15 * W.r i.val) (by positivity)).2
    (by positivity) (by linarith)
    (by field_simp [hri.ne']; exact le_rfl)
    (fun y hy ↦ W.φ_eq_zero_of_notMem i y fun h3 ↦ hy (by
      rw [mem_ball] at h3 ⊢; linarith))
    (fun y ↦ by rw [abs_of_nonneg (W.φ_nonneg i y)]; exact W.φ_le_one i y)
    (W.φ_lipschitz i)

section CrossLevel

variable {Ω' : Set Y} (W' : WhitneyPartition Ω')

/-- For nested open sets `Ω' ⊆ Ω`, whenever `ball j (3 * W'.r j)` meets `ball i (3 * W.r i)`,
the child radius satisfies `W'.r j ≤ 2 * W.r i` and `ball j (3 * W'.r j) ⊆ ball i (15 * W.r i)`. -/
theorem cross_ball_subset (hsub : Ω' ⊆ Ω) (j : W'.S) (i : W.S)
    (hinter : (ball j.val (3 * W'.r j.val) ∩ ball i.val (3 * W.r i.val)).Nonempty) :
    W'.r j.val ≤ 2 * W.r i.val ∧ ball j.val (3 * W'.r j.val) ⊆ ball i.val (15 * W.r i.val) := by
  obtain ⟨z, hzj, hzi⟩ := hinter
  have hdist : dist j.val i.val < 3 * W'.r j.val + 3 * W.r i.val := by
    have h1 : dist j.val z < 3 * W'.r j.val := by rw [dist_comm]; exact mem_ball.mp hzj
    have h2 : dist z i.val < 3 * W.r i.val := mem_ball.mp hzi
    linarith [dist_triangle j.val z i.val]
  have hinf_le : Metric.infDist j.val Ω'ᶜ ≤ Metric.infDist j.val Ωᶜ :=
    Metric.infDist_le_infDist_of_subset (compl_subset_compl.mpr hsub) W.compl_nonempty
  have htri : Metric.infDist j.val Ωᶜ ≤ Metric.infDist i.val Ωᶜ + dist j.val i.val :=
    Metric.infDist_le_infDist_add_dist
  have hrj_le : W'.r j.val ≤ 2 * W.r i.val := by
    have h1 := W'.r_eq j.val
    have h2 := W.r_eq i.val
    have hri := W.r_pos i.val (W.subset i.property)
    linarith
  refine ⟨hrj_le, fun y hy ↦ ?_⟩
  rw [mem_ball] at hy ⊢
  linarith [dist_triangle y j.val i.val]

/-- Global Lipschitz estimate for the cross-level product `W'.φ j * W.φ i` when `Ω' ⊆ Ω`. -/
theorem mul_φ_lipschitz (hsub : Ω' ⊆ Ω) (j : W'.S) (i : W.S) (y z : Y) :
    |W'.φ j y * W.φ i y - W'.φ j z * W.φ i z| ≤
      3 * (1 + 6 * (max W'.overlap W.overlap : ℝ)) * (W'.r j.val)⁻¹ * dist y z := by
  have hrj := W'.r_pos j.val (W'.subset j.property)
  have hri := W.r_pos i.val (W.subset i.property)
  set M_ov : ℝ := max (W'.overlap : ℝ) (W.overlap : ℝ)
  change |W'.φ j y * W.φ i y - W'.φ j z * W.φ i z| ≤
    3 * (1 + 6 * M_ov) * (W'.r j.val)⁻¹ * dist y z
  by_cases hinter : (ball j.val (3 * W'.r j.val) ∩ ball i.val (3 * W.r i.val)).Nonempty
  · have hr_le : W'.r j.val ≤ 2 * W.r i.val := (W.cross_ball_subset W' hsub j i hinter).1
    have hinv_le : (W.r i.val)⁻¹ ≤ 2 * (W'.r j.val)⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ hri]
      calc (1 : ℝ) = (W'.r j.val)⁻¹ * W'.r j.val := (inv_mul_cancel₀ hrj.ne').symm
        _ ≤ (W'.r j.val)⁻¹ * (2 * W.r i.val) :=
          mul_le_mul_of_nonneg_left hr_le (inv_nonneg.mpr hrj.le)
        _ = 2 * (W'.r j.val)⁻¹ * W.r i.val := by ring
    have h1 : W'.φ j y * W.φ i y - W'.φ j z * W.φ i z =
        (W'.φ j y - W'.φ j z) * W.φ i y + W'.φ j z * (W.φ i y - W.φ i z) := by ring
    rw [h1]
    have hlip1 : |W'.φ j y - W'.φ j z| ≤ (1 + 6 * M_ov) * (W'.r j.val)⁻¹ * dist y z :=
      (W'.φ_lipschitz j y z).trans (by
        have : (W'.overlap : ℝ) ≤ M_ov := le_max_left _ _
        gcongr)
    have hlip2 : |W.φ i y - W.φ i z| ≤ (1 + 6 * M_ov) * (2 * (W'.r j.val)⁻¹) * dist y z :=
      (W.φ_lipschitz i y z).trans (by
        have : (W.overlap : ℝ) ≤ M_ov := le_max_right _ _
        have hM_nn : 0 ≤ M_ov := le_trans (Nat.cast_nonneg _) this
        gcongr)
    calc |(W'.φ j y - W'.φ j z) * W.φ i y + W'.φ j z * (W.φ i y - W.φ i z)|
      _ ≤ |(W'.φ j y - W'.φ j z) * W.φ i y| + |W'.φ j z * (W.φ i y - W.φ i z)| := abs_add_le _ _
      _ = |W'.φ j y - W'.φ j z| * W.φ i y + W'.φ j z * |W.φ i y - W.φ i z| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (W.φ_nonneg i y), abs_of_nonneg (W'.φ_nonneg j z)]
      _ ≤ |W'.φ j y - W'.φ j z| * 1 + 1 * |W.φ i y - W.φ i z| := by
        gcongr
        · exact W.φ_le_one i y
        · exact W'.φ_le_one j z
      _ = |W'.φ j y - W'.φ j z| + |W.φ i y - W.φ i z| := by ring
      _ ≤ (1 + 6 * M_ov) * (W'.r j.val)⁻¹ * dist y z +
            (1 + 6 * M_ov) * (2 * (W'.r j.val)⁻¹) * dist y z := add_le_add hlip1 hlip2
      _ = 3 * (1 + 6 * M_ov) * (W'.r j.val)⁻¹ * dist y z := by ring
  · have hzero : ∀ u, W'.φ j u * W.φ i u = 0 := fun u ↦ by
      by_cases hu : u ∈ ball j.val (3 * W'.r j.val)
      · have hu' : u ∉ ball i.val (3 * W.r i.val) := fun h ↦ hinter ⟨u, hu, h⟩
        rw [W.φ_eq_zero_of_notMem i u hu', mul_zero]
      · rw [W'.φ_eq_zero_of_notMem j u hu, zero_mul]
    rw [hzero y, hzero z, sub_self, abs_zero]
    have hM_nn : 0 ≤ M_ov := le_trans (Nat.cast_nonneg _) (le_max_left _ _)
    positivity

/-- Rescaled cross-level product `W'.φ j * W.φ i` is an `IsHolderBump` on `ball j (15 * W'.r j)`. -/
theorem isHolderBump_mul_φ [MeasurableSpace Y]
    {μ : Measure Y} {α : ℝ} (hα_pos : 0 < α) (hα_le1 : α ≤ 1)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    (hsub : Ω' ⊆ Ω) (j : W'.S) (i : W.S) :
    IsHolderBump μ α j.val (15 * W'.r j.val)
      (fun y ↦ ((μ (ball j.val (15 * W'.r j.val))).toReal *
        (45 * (1 + 6 * (max W'.overlap W.overlap : ℝ))))⁻¹ * (W'.φ j y * W.φ i y)) := by
  have hrj := W'.r_pos j.val (W'.subset j.property)
  have hM_pos : 0 < (max W'.overlap W.overlap : ℝ) := by
    have : 0 < max W'.overlap W.overlap := lt_of_lt_of_le W'.overlap_pos (le_max_left _ _)
    exact_mod_cast this
  refine isHolderBump_of_lipschitz (B := 1) hα_pos hα_le1 (by positivity)
    (hBall j.val (15 * W'.r j.val) (by positivity)).1
    (hBall j.val (15 * W'.r j.val) (by positivity)).2
    (by positivity) (by linarith)
    (by field_simp [hrj.ne']; linarith)
    (fun y hy ↦ by
      rw [W'.φ_eq_zero_of_notMem j y fun h3 ↦ hy (by rw [mem_ball] at h3 ⊢; linarith), zero_mul])
    (fun y ↦ by
      rw [abs_of_nonneg (mul_nonneg (W'.φ_nonneg j y) (W.φ_nonneg i y))]
      exact (mul_le_mul (W'.φ_le_one j y) (W.φ_le_one i y)
        (W.φ_nonneg i y) zero_le_one).trans_eq (one_mul 1))
    (W.mul_φ_lipschitz W' hsub j i)

/-- Uniform finite cross-level overlap: for each `j : W'.S`, at most `⌈C_d * 76 ^ d⌉₊` indices
`i : W.S` have `ball i (3 * W.r i)` intersecting `ball j (3 * W'.r j)`. -/
theorem cross_overlap_finite [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure Y} {d C_d : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    (hsub : Ω' ⊆ Ω) (j : W'.S) :
    {i : W.S | (ball j.val (3 * W'.r j.val) ∩ ball i.val (3 * W.r i.val)).Nonempty}.Finite ∧
      {i : W.S | (ball j.val (3 * W'.r j.val) ∩ ball i.val (3 * W.r i.val)).Nonempty}.ncard ≤
        Nat.ceil (C_d * (76 : ℝ) ^ d) := by
  set ρ : ℝ := W.r j.val
  have hρ_pos : 0 < ρ := W.r_pos j.val (hsub (W'.subset j.property))
  have hr'_le_ρ : W'.r j.val ≤ ρ := by
    dsimp only [ρ]
    rw [W'.r_eq, W.r_eq]
    exact div_le_div_of_nonneg_right
      (Metric.infDist_le_infDist_of_subset (compl_subset_compl.mpr hsub) W.compl_nonempty)
      (by norm_num)
  set I : Set Y := {x ∈ W.S | (ball j.val (3 * W'.r j.val) ∩ ball x (3 * W.r x)).Nonempty}
  have hcomp : ∀ x ∈ I, dist j.val x < 9 * ρ ∧ W.r x < 2 * ρ ∧ ρ < 2 * W.r x := fun x hx ↦ by
    obtain ⟨z, hzj, hzx⟩ := hx.2
    have hdist : dist j.val x < 3 * ρ + 3 * W.r x := by
      have h1 : dist j.val z < 3 * W'.r j.val := by rw [dist_comm]; exact mem_ball.mp hzj
      have h2 : dist z x < 3 * W.r x := mem_ball.mp hzx
      linarith [dist_triangle j.val z x]
    have htri1 : 10 * W.r x ≤ 10 * ρ + dist x j.val := by
      dsimp only [ρ]; rw [W.r_eq x, W.r_eq j.val]
      linarith [Metric.infDist_le_infDist_add_dist (x := x) (y := j.val) (s := Ωᶜ)]
    have htri2 : 10 * ρ ≤ 10 * W.r x + dist j.val x := by
      dsimp only [ρ]; rw [W.r_eq x, W.r_eq j.val]
      linarith [Metric.infDist_le_infDist_add_dist (x := j.val) (y := x) (s := Ωᶜ)]
    rw [dist_comm] at htri1
    have hrx_lt : W.r x < 2 * ρ := by linarith
    have hρ_lt : ρ < 2 * W.r x := by linarith
    exact ⟨by linarith, hrx_lt, hρ_lt⟩
  have hpack := finite_ncard_le_of_ball_packing hD hBall (I := I) (r := W.r) (y := j.val)
    (R := 10 * ρ) (κ := 76) (by positivity) (by norm_num)
    (fun x hx ↦ W.r_pos x (W.subset hx.1))
    (W.disjoint_half.mono fun x hx ↦ hx.1)
    (fun x hx z hz ↦ by
      rw [mem_ball] at hz ⊢
      have ⟨hdist, hrx, _⟩ := hcomp x hx
      rw [dist_comm] at hdist
      linarith [dist_triangle z x j.val])
    (fun x hx z hz ↦ by
      rw [mem_ball] at hz ⊢
      have ⟨hdist, _, hρ_lt⟩ := hcomp x hx
      linarith [dist_triangle z j.val x])
  have himg : Subtype.val ''
      {i : W.S | (ball j.val (3 * W'.r j.val) ∩ ball i.val (3 * W.r i.val)).Nonempty} = I := by
    ext x; constructor
    · rintro ⟨⟨x, hxS⟩, hx, rfl⟩; exact ⟨hxS, hx⟩
    · rintro ⟨hxS, hx⟩; exact ⟨⟨x, hxS⟩, hx, rfl⟩
  have hfin : {i : W.S | (ball j.val (3 * W'.r j.val) ∩ ball i.val
      (3 * W.r i.val)).Nonempty}.Finite :=
    Set.Finite.of_finite_image (by rw [himg]; exact hpack.1) Subtype.val_injective.injOn
  refine ⟨hfin, ?_⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
  exact hpack.2

end CrossLevel

end WhitneyPartition

end WhitneyStructure

end MeasureTheory

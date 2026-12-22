module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.CoveringNumbers

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Bronshtein–Dryanov $L_2([0, 1])$ Metric Entropy of Bounded Concave Functions

This module formalizes the canonical $L_2([0, 1])$ carrier of uniformly bounded concave functions
on `[0, 1]` (`MeasureTheory.boundedConcaveL2`), interior Lipschitz regularity, multiscale dyadic
Schauder tent quantization, boundary dyadic shell assembly, and the Bronshtein–Dryanov $L_2([0, 1])$
metric entropy bound (`MeasureTheory.exists_log_coveringNumber_boundedConcaveL2_le`).

## Main declarations

- `MeasureTheory.memLp_two_restrict_Icc_of_concaveOn`: bounded concave functions on $[0, 1]$ lie
  in $L_2([0, 1])$.
- `MeasureTheory.boundedConcaveL2`: $L_2([0, 1])$ equivalence classes with a concave representative
  bounded in absolute value by $B$ on $[0, 1]$.
- `MeasureTheory.dist_toLp_sq_eq_setIntegral`: $\mathrm{dist}(f, g)^2 = \int_{[0, 1]} (f - g)^2$.
- `MeasureTheory.abs_sub_le_of_concaveOn_Icc`: interior Lipschitz bound on
  $[a, b] \subseteq (0, 1)$.
- `MeasureTheory.exists_log_coveringNumber_boundedConcaveL2_le`: Bronshtein–Dryanov metric entropy
  bound $\log N(\varepsilon, \mathcal{F}_{\mathrm{conc}}(B), L_2([0, 1])) \le
  C \sqrt{B / \varepsilon}$.
- `MeasureTheory.exists_boundedConcaveL2_separation`: positive and negative quadratic witnesses.

## References

* Sabyasachi Chatterjee, *An Improved Global Risk Bound in Concave Regression*, arXiv:1512.04658
  (2015) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Set
open scoped ENNReal NNReal InnerProductSpace

namespace MeasureTheory

/-! ### Canonical $L_2([0, 1])$ Carrier and Uniformly Bounded Concave Class -/

section Carrier

private lemma isFiniteMeasure_restrict_unitIcc :
    IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩

/-- Every function `f : ℝ → ℝ` concave on `[0, 1]` with `|f x| ≤ B` on `[0, 1]` belongs to
`MemLp f 2 (volume.restrict (Set.Icc (0 : ℝ) 1))`. -/
theorem memLp_two_restrict_Icc_of_concaveOn {f : ℝ → ℝ} {B : ℝ}
    (hf : ConcaveOn ℝ (Icc (0 : ℝ) 1) f) (hB : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ B) :
    MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1)) := by
  have hcont : ContinuousOn f (Ioo (0 : ℝ) 1) := by
    simpa only [interior_Icc] using hf.continuousOn_interior
  have haesm : AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  have _ := isFiniteMeasure_restrict_unitIcc
  refine MemLp.of_bound haesm B ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  simpa only [Real.norm_eq_abs] using hB x hx

/-- The canonical class of $L_2([0, 1])$ equivalence classes represented by functions `f : ℝ → ℝ`
that are concave on `[0, 1]` and satisfy `|f x| ≤ B` for all `x ∈ [0, 1]`. -/
def boundedConcaveL2 (B : ℝ) : Set (Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) :=
  {F | ∃ f : ℝ → ℝ, ConcaveOn ℝ (Icc (0 : ℝ) 1) f ∧ (∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ B) ∧
    ∃ hf : MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1)), F = hf.toLp f}

/-- Unfolding lemma for `boundedConcaveL2`. -/
theorem boundedConcaveL2_def (B : ℝ) :
    boundedConcaveL2 B =
      {F | ∃ f : ℝ → ℝ, ConcaveOn ℝ (Icc (0 : ℝ) 1) f ∧ (∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ B) ∧
        ∃ hf : MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1)), F = hf.toLp f} := rfl

/-- Membership characterization for `boundedConcaveL2`. -/
@[simp, grind =]
theorem mem_boundedConcaveL2_iff {B : ℝ} {F : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))} :
    F ∈ boundedConcaveL2 B ↔
      ∃ f : ℝ → ℝ, ConcaveOn ℝ (Icc (0 : ℝ) 1) f ∧ (∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ B) ∧
        ∃ hf : MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1)), F = hf.toLp f := Iff.rfl

/-- Constructor placing `hf.toLp f` inside `boundedConcaveL2 B`. -/
theorem toLp_mem_boundedConcaveL2 {f : ℝ → ℝ} {B : ℝ}
    (hf_conc : ConcaveOn ℝ (Icc (0 : ℝ) 1) f) (hf_bdd : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ B)
    (hf : MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    hf.toLp f ∈ boundedConcaveL2 B := ⟨f, hf_conc, hf_bdd, hf, rfl⟩

/-- The zero element of $L_2([0, 1])$ belongs to `boundedConcaveL2 B` whenever `0 ≤ B`. -/
theorem zero_mem_boundedConcaveL2 {B : ℝ} (hB : 0 ≤ B) :
    (0 : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) ∈ boundedConcaveL2 B :=
  ⟨0, concaveOn_const 0 (convex_Icc 0 1), fun _ _ ↦ by simpa using hB, MemLp.zero, by simp⟩

/-- Monotonicity of `boundedConcaveL2 B` in the uniform bound `B`. -/
theorem boundedConcaveL2_mono {B₁ B₂ : ℝ} (hB : B₁ ≤ B₂) :
    boundedConcaveL2 B₁ ⊆ boundedConcaveL2 B₂ := by
  rintro _ ⟨f, hc, hb, hf, rfl⟩; exact ⟨f, hc, fun x hx ↦ (hb x hx).trans hB, hf, rfl⟩

/-- Squared $L_2([0, 1])$ distance between two `toLp` representatives equals the set integral of
their squared pointwise difference over `[0, 1]`. -/
theorem dist_toLp_sq_eq_setIntegral {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1)))
    (hg : MemLp g 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    dist (hf.toLp f) (hg.toLp g) ^ 2 = ∫ x in Icc (0 : ℝ) 1, (f x - g x) ^ 2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (hf.toLp f) (hg.toLp g), hf.coeFn_toLp, hg.coeFn_toLp] with
    x hx hfx hgx
  simp only [hx, Pi.sub_apply, hfx, hgx, RCLike.inner_apply, conj_trivial]; ring

end Carrier

/-! ### Interior Lipschitz Regularity of Bounded Concave Functions -/

section InteriorLipschitz

private lemma sub_le_of_concaveOn_Icc_lt {f : ℝ → ℝ} {B a b x y : ℝ}
    (hf : ConcaveOn ℝ (Icc (0 : ℝ) 1) f) (hB : ∀ z ∈ Icc (0 : ℝ) 1, |f z| ≤ B)
    (ha : 0 < a) (hb : b < 1) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x < y) :
    |f y - f x| ≤ (2 * B / min a (1 - b)) * (y - x) := by
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hx_mem : x ∈ Icc (0 : ℝ) 1 := ⟨ha.le.trans hx.1, hx.2.trans hb.le⟩
  have hy_mem : y ∈ Icc (0 : ℝ) 1 := ⟨ha.le.trans hy.1, hy.2.trans hb.le⟩
  have hB0 : 0 ≤ B := (abs_nonneg (f 0)).trans (hB 0 h0_mem)
  have hδ : 0 < min a (1 - b) := lt_min ha (sub_pos.mpr hb)
  have hx0 : 0 < x := ha.trans_le hx.1
  have hy1 : y < 1 := hy.2.trans_lt hb
  have h_upper : (f y - f x) / (y - x) ≤ 2 * B / min a (1 - b) := by
    have hnum : f x - f 0 ≤ 2 * B := by
      linarith [(le_abs_self (f x)).trans (hB x hx_mem), (neg_le_abs (f 0)).trans (hB 0 h0_mem)]
    calc (f y - f x) / (y - x)
        ≤ (f x - f 0) / x := by
          simpa only [sub_zero] using hf.slope_anti_adjacent h0_mem hy_mem hx0 hxy
      _ ≤ (2 * B) / x := by gcongr
      _ ≤ 2 * B / min a (1 - b) := by gcongr; exact (min_le_left a (1 - b)).trans hx.1
  have h_lower : -(2 * B / min a (1 - b)) ≤ (f y - f x) / (y - x) := by
    have hnum : -(2 * B) ≤ f 1 - f y := by
      linarith [(neg_le_abs (f 1)).trans (hB 1 h1_mem), (le_abs_self (f y)).trans (hB y hy_mem)]
    calc -(2 * B / min a (1 - b))
        ≤ -(2 * B / (1 - y)) := by
          rw [neg_le_neg_iff]; gcongr; exact (min_le_right a (1 - b)).trans (sub_le_sub_left hy.2 1)
      _ = -(2 * B) / (1 - y) := by ring
      _ ≤ (f 1 - f y) / (1 - y) := div_le_div_of_nonneg_right hnum (sub_pos.mpr hy1).le
      _ ≤ (f y - f x) / (y - x) := hf.slope_anti_adjacent hx_mem h1_mem hxy hy1
  have hyx_pos : 0 < y - x := sub_pos.mpr hxy
  have habs_div : |(f y - f x) / (y - x)| ≤ 2 * B / min a (1 - b) := abs_le.mpr ⟨h_lower, h_upper⟩
  rwa [abs_div, abs_of_pos hyx_pos, div_le_iff₀ hyx_pos] at habs_div

/-- **Interior Lipschitz bound for bounded concave functions.**
If `f : ℝ → ℝ` is concave on `[0, 1]` and satisfies `|f z| ≤ B` on `[0, 1]`, then on `[a, b]` with
`0 < a` and `b < 1`, `f` is Lipschitz with constant `2 * B / min a (1 - b)`. -/
theorem abs_sub_le_of_concaveOn_Icc {f : ℝ → ℝ} {B a b x y : ℝ}
    (hf : ConcaveOn ℝ (Icc (0 : ℝ) 1) f) (hB : ∀ z ∈ Icc (0 : ℝ) 1, |f z| ≤ B)
    (ha : 0 < a) (hb : b < 1) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |f x - f y| ≤ (2 * B / min a (1 - b)) * |x - y| := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · rw [abs_sub_comm (f x) (f y), abs_sub_comm x y, abs_of_pos (sub_pos.mpr hxy)]
    exact sub_le_of_concaveOn_Icc_lt hf hB ha hb hx hy hxy
  · simp
  · rw [abs_of_pos (sub_pos.mpr hyx)]; exact sub_le_of_concaveOn_Icc_lt hf hB ha hb hy hx hyx

end InteriorLipschitz

/-! ### Stars-and-Bars Tuple Enumeration and Binomial Entropy Bounds -/

section StarsAndBars

private lemma sum_choose_add_eq (N : ℕ) :
    ∀ S : ℕ, ∑ s ∈ Finset.range (S + 1), (N + s).choose N = (N + 1 + S).choose (N + 1)
  | 0 => by simp
  | S + 1 => by
    rw [Finset.sum_range_succ, sum_choose_add_eq N S,
      show N + 1 + (S + 1) = (N + 1 + S) + 1 by omega, Nat.choose_succ_succ (N + 1 + S) N,
      add_comm ((N + 1 + S).choose N), show N + 1 + S = N + (S + 1) by omega]

private def boundedNatLists : ℕ → ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | N + 1, S => (Finset.range (S + 1)).biUnion fun c ↦ (boundedNatLists N (S - c)).image (c :: ·)

private def toRangeList {α : Type*} : (ℕ → α) → ℕ → List α
  | _, 0 => []
  | f, n + 1 => f 0 :: toRangeList (fun k ↦ f (k + 1)) n

private lemma getD_toRangeList {α : Type*} (d : α) :
    ∀ (n : ℕ) (f : ℕ → α) (k : ℕ), k < n → (toRangeList f n).getD k d = f k
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _ + 1, _, 0, _ => rfl
  | n + 1, f, k + 1, hk => getD_toRangeList d n (fun i ↦ f (i + 1)) k (Nat.lt_of_succ_lt_succ hk)

private lemma toRangeList_mem_boundedNatLists :
    ∀ (N S : ℕ) (m : ℕ → ℕ), (∑ k ∈ Finset.range N, m k ≤ S) →
      toRangeList m N ∈ boundedNatLists N S
  | 0, _, _, _ => by simp [toRangeList, boundedNatLists]
  | N + 1, S, m, hsum => by
    rw [Finset.sum_range_succ'] at hsum
    simp only [boundedNatLists, toRangeList, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    exact ⟨m 0, by omega, _, toRangeList_mem_boundedNatLists N (S - m 0) _ (by omega), rfl⟩

private lemma boundedNatLists_nonempty (N S : ℕ) : (boundedNatLists N S).Nonempty :=
  ⟨toRangeList (fun _ ↦ 0) N, toRangeList_mem_boundedNatLists N S (fun _ ↦ 0) (by simp)⟩

private lemma card_boundedNatLists_le :
    ∀ (N S : ℕ), (boundedNatLists N S).card ≤ (N + S).choose N
  | 0, _ => by simp [boundedNatLists]
  | N + 1, S =>
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun c _ ↦
      Finset.card_image_le.trans (card_boundedNatLists_le N (S - c)))).trans_eq <| by
      rw [← sum_choose_add_eq N S]
      simpa only [Nat.add_sub_cancel_right] using
        Finset.sum_range_reflect (fun s ↦ (N + s).choose N) (S + 1)

private def listProdRange {α : Type*} [DecidableEq α] : (ℕ → Finset α) → ℕ → Finset (List α)
  | _, 0 => {[]}
  | F, n + 1 => (F 0).biUnion fun a ↦ (listProdRange (fun i ↦ F (i + 1)) n).image (a :: ·)

private lemma toRangeList_mem_listProdRange {α : Type*} [DecidableEq α] :
    ∀ (n : ℕ) (F : ℕ → Finset α) (f : ℕ → α), (∀ k < n, f k ∈ F k) →
      toRangeList f n ∈ listProdRange F n
  | 0, _, _, _ => by simp [toRangeList, listProdRange]
  | n + 1, _, f, hf => Finset.mem_biUnion.mpr ⟨f 0, hf 0 (Nat.zero_lt_succ n),
      Finset.mem_image.mpr ⟨_, toRangeList_mem_listProdRange n _ _
        (fun k hk ↦ hf (k + 1) (Nat.succ_lt_succ hk)), rfl⟩⟩

private lemma listProdRange_nonempty {α : Type*} [DecidableEq α] :
    ∀ (n : ℕ) (F : ℕ → Finset α), (∀ k < n, (F k).Nonempty) → (listProdRange F n).Nonempty
  | 0, _, _ => by simp [listProdRange]
  | n + 1, _, hne =>
    let ⟨a, ha⟩ := hne 0 (Nat.zero_lt_succ n)
    let ⟨l, hl⟩ := listProdRange_nonempty n _ fun k hk ↦ hne (k + 1) (Nat.succ_lt_succ hk)
    ⟨a :: l, Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image_of_mem _ hl⟩⟩

private lemma card_listProdRange_le {α : Type*} [DecidableEq α] :
    ∀ (n : ℕ) (F : ℕ → Finset α), (listProdRange F n).card ≤ ∏ k ∈ Finset.range n, (F k).card
  | 0, _ => by simp [listProdRange]
  | n + 1, F =>
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le.trans
      (card_listProdRange_le n (fun i ↦ F (i + 1))))).trans_eq
      (by simp [Finset.prod_range_succ', mul_comm])

private lemma log_choose_add_le_div (N S : ℕ) {t : ℝ} (ht : 0 < t) :
    Real.log ((N + S).choose N : ℝ) ≤ (N : ℝ) * Real.log (1 + t) + (S : ℝ) / t := by
  set p := 1 / (1 + t)
  have hp0 : 0 < p := by positivity
  have hq0 : 0 < 1 - p := sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have hsum : (p + (1 - p)) ^ (N + S) = 1 := by ring_nf
  rw [add_pow] at hsum
  have hterm := Finset.single_le_sum
    (f := fun m ↦ p ^ m * (1 - p) ^ (N + S - m) * ((N + S).choose m : ℝ))
    (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by omega : N < N + S + 1))
  rw [Nat.add_sub_cancel_left] at hterm
  have hle : ((N + S).choose N : ℝ) ≤ (p ^ N * (1 - p) ^ S)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity)]; linarith
  have hlog : Real.log ((N + S).choose N : ℝ) ≤
      -(N : ℝ) * Real.log p - (S : ℝ) * Real.log (1 - p) :=
    (Real.log_le_log (by exact_mod_cast Nat.choose_pos (Nat.le_add_right N S)) hle).trans_eq <| by
      rw [Real.log_inv, Real.log_mul (pow_pos hp0 N).ne' (pow_pos hq0 S).ne',
        Real.log_pow, Real.log_pow]; ring
  have hlp : -Real.log p = Real.log (1 + t) := by dsimp [p]; rw [one_div, Real.log_inv, neg_neg]
  have hlq : -Real.log (1 - p) ≤ 1 / t := by
    rw [show 1 - p = ((1 + t) / t)⁻¹ by dsimp [p]; field_simp; ring, Real.log_inv, neg_neg]
    linarith [Real.log_le_sub_one_of_pos (show 0 < (1 + t) / t by positivity),
      show (1 + t) / t - 1 = 1 / t by field_simp; ring]
  have hS := (mul_le_mul_of_nonneg_left hlq (Nat.cast_nonneg S)).trans_eq (by ring : _ = S / t)
  nlinarith

private lemma log_one_add_two_pow_le (m : ℕ) : Real.log (1 + (2 : ℝ) ^ m) ≤ m + 1 := by
  have hle : 1 + (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by
    rw [pow_succ]; linarith [one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) (n := m)]
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (zero_lt_two' ℝ)]
  exact (Real.log_le_log (by positivity) hle).trans
    (by rw [Real.log_pow]; push_cast; nlinarith)

private lemma add_one_le_two_mul_three_halves_pow :
    ∀ j : ℕ, (j + 1 : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ j
  | 0 | 1 => by norm_num
  | j + 2 => by
    have ih := add_one_le_two_mul_three_halves_pow (j + 1); push_cast at ih ⊢
    nlinarith [show (3 / 2 : ℝ) ^ (j + 2) = (3 / 2) * (3 / 2 : ℝ) ^ (j + 1) by ring]

private lemma add_one_div_two_pow_le (j : ℕ) :
    (j + 1 : ℝ) / (2 : ℝ) ^ j ≤ 2 * (3 / 4 : ℝ) ^ j :=
  ((div_le_div_iff_of_pos_right (by positivity)).mpr
    (add_one_le_two_mul_three_halves_pow j)).trans_eq (by rw [mul_div_assoc, ← div_pow]; norm_num)

private lemma sum_mul_pow_le {f : ℕ → ℝ} {C r : ℝ} (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {n : ℕ} (hf : ∀ k ∈ Finset.range n, f k ≤ C * r ^ k) :
    ∑ k ∈ Finset.range n, f k ≤ C * (1 - r)⁻¹ :=
  (Finset.sum_le_sum hf).trans <| by
    rw [← Finset.mul_sum, geom_sum_eq hr1.ne, ← neg_div_neg_eq, neg_sub, neg_sub, ← one_div]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr0 n)) (sub_pos.mpr hr1).le) hC

end StarsAndBars

/-! ### Dyadic Schauder Tent Basis and Concave Piecewise-Linear Interpolation -/

section SchauderBasis

private def hat (t : ℝ) : ℝ := max 0 (min (2 * t) (2 * (1 - t)))

private lemma hat_le_one (t : ℝ) : hat t ≤ 1 := by
  refine max_le zero_le_one ?_
  rcases le_total t (1 / 2) with ht | ht
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

private lemma hat_of_Icc_left {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) : hat t = 2 * t := by
  unfold hat; rw [min_eq_left (by linarith), max_eq_right (by linarith)]

private lemma hat_of_Icc_right {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t ≤ 1) : hat t = 2 * (1 - t) := by
  unfold hat; rw [min_eq_right (by linarith), max_eq_right (by linarith)]

private def schauderTent (r k : ℕ) (u : ℝ) : ℝ := hat ((2 : ℝ) ^ r * u - k)

private lemma continuous_schauderTent (r k : ℕ) : Continuous (schauderTent r k) :=
  (by unfold hat; fun_prop : Continuous hat).comp (by fun_prop)

private lemma schauderTent_eq_zero_of_le {r k : ℕ} {u : ℝ} (hu : u ≤ (k : ℝ) / (2 : ℝ) ^ r) :
    schauderTent r k u = 0 := by
  rw [le_div_iff₀' (by positivity)] at hu
  exact max_eq_left ((min_le_left _ _).trans (by linarith))

private lemma schauderTent_eq_zero_of_ge {r k : ℕ} {u : ℝ}
    (hu : (k + 1 : ℝ) / (2 : ℝ) ^ r ≤ u) : schauderTent r k u = 0 := by
  rw [div_le_iff₀' (by positivity)] at hu
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

private lemma schauderTent_mul_eq_zero {r k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) (u : ℝ) :
    schauderTent r k₁ u * schauderTent r k₂ u = 0 := by
  have hlt_zero : ∀ {a b : ℕ}, a < b → schauderTent r a u * schauderTent r b u = 0 :=
    fun {a} {b} hab ↦ by
      have hsep : (a + 1 : ℝ) / (2 : ℝ) ^ r ≤ (b : ℝ) / (2 : ℝ) ^ r := by
        gcongr; exact_mod_cast hab
      rcases le_total u ((b : ℝ) / (2 : ℝ) ^ r) with hu | hu
      · rw [schauderTent_eq_zero_of_le hu, mul_zero]
      · rw [schauderTent_eq_zero_of_ge (hsep.trans hu), zero_mul]
  rcases lt_or_gt_of_ne hne with h | h
  · exact hlt_zero h
  · rw [mul_comm]; exact hlt_zero h

private lemma sum_mul_schauderTent_sq (r : ℕ) (c : ℕ → ℝ) (u : ℝ) :
    (∑ k ∈ Finset.range (2 ^ r), c k * schauderTent r k u) ^ 2 =
      ∑ k ∈ Finset.range (2 ^ r), c k ^ 2 * schauderTent r k u ^ 2 := by
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
  rw [Finset.sum_eq_single k₁ (fun k₂ _ hne ↦ ?_) (fun h ↦ absurd hk₁ h)]; · ring
  rw [show c k₁ * schauderTent r k₁ u * (c k₂ * schauderTent r k₂ u) =
      (c k₁ * c k₂) * (schauderTent r k₁ u * schauderTent r k₂ u) by ring,
    schauderTent_mul_eq_zero hne.symm u, mul_zero]

private lemma setIntegral_sum_mul_schauderTent_sq_le (r : ℕ) (c : ℕ → ℝ) :
    ∫ u in Icc (0 : ℝ) 1, (∑ k ∈ Finset.range (2 ^ r), c k * schauderTent r k u) ^ 2 ≤
      (1 / (2 : ℝ) ^ r) * ∑ k ∈ Finset.range (2 ^ r), c k ^ 2 := by
  simp_rw [sum_mul_schauderTent_sq]
  have hint : ∀ k ∈ Finset.range (2 ^ r),
      Integrable (fun u ↦ c k ^ 2 * schauderTent r k u ^ 2) (volume.restrict (Icc (0 : ℝ) 1)) :=
    fun k _ ↦ (continuous_const.mul ((continuous_schauderTent r k).pow 2)).integrableOn_Icc
  rw [integral_finsetSum (Finset.range (2 ^ r)) hint, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [integral_const_mul, mul_comm]; gcongr
  set a := (k : ℝ) / (2 : ℝ) ^ r; set b := (k + 1 : ℝ) / (2 : ℝ) ^ r
  have hab : a ≤ b := by dsimp [a, b]; gcongr; linarith
  have hdom : ∀ u : ℝ, schauderTent r k u ^ 2 ≤ (Icc a b).indicator (1 : ℝ → ℝ) u := fun u ↦ by
    by_cases hu : u ∈ Icc a b
    · rw [indicator_of_mem hu, Pi.one_apply]
      have h0 : 0 ≤ schauderTent r k u := le_max_left 0 _
      have h1 : schauderTent r k u ≤ 1 := hat_le_one _
      nlinarith
    · rw [indicator_of_notMem hu]
      rcases not_and_or.mp hu with hlt | hgt
      · rw [schauderTent_eq_zero_of_le (not_le.mp hlt).le]; norm_num
      · rw [schauderTent_eq_zero_of_ge (not_le.mp hgt).le]; norm_num
  have hint_ind : Integrable ((Icc a b).indicator (1 : ℝ → ℝ)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  calc ∫ u in Icc (0 : ℝ) 1, schauderTent r k u ^ 2
      ≤ ∫ u in Icc (0 : ℝ) 1, (Icc a b).indicator (1 : ℝ → ℝ) u :=
        setIntegral_mono ((continuous_schauderTent r k).pow 2).integrableOn_Icc
          hint_ind.integrableOn hdom
    _ ≤ ∫ u, (Icc a b).indicator (1 : ℝ → ℝ) u :=
        setIntegral_le_integral hint_ind
          (Filter.Eventually.of_forall fun u ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) u)
    _ = 1 / (2 : ℝ) ^ r := by
        rw [integral_indicator_one measurableSet_Icc, Real.volume_real_Icc_of_le hab]
        dsimp [a, b]; ring

private def tentCoeff (g : ℝ → ℝ) (r k : ℕ) : ℝ :=
  g ((2 * k + 1 : ℝ) / (2 : ℝ) ^ (r + 1)) -
    (g ((k : ℝ) / (2 : ℝ) ^ r) + g ((k + 1 : ℝ) / (2 : ℝ) ^ r)) / 2

private def dyadicInterp (g : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, u => (1 - u) * g 0 + u * g 1
  | r + 1, u =>
    dyadicInterp g r u + ∑ k ∈ Finset.range (2 ^ r), tentCoeff g r k * schauderTent r k u

private lemma dyadicInterp_eq_sum (g : ℝ → ℝ) :
    ∀ (R : ℕ) (u : ℝ), dyadicInterp g R u = (1 - u) * g 0 + u * g 1 +
      ∑ r ∈ Finset.range R, ∑ k ∈ Finset.range (2 ^ r), tentCoeff g r k * schauderTent r k u
  | 0, _ => by simp [dyadicInterp]
  | R + 1, u => by rw [dyadicInterp, dyadicInterp_eq_sum g R u, Finset.sum_range_succ, add_assoc]

private lemma dyadicInterp_eq_secant (g : ℝ → ℝ) :
    ∀ (r j : ℕ), j < 2 ^ r → ∀ {u : ℝ},
      u ∈ Icc ((j : ℝ) / (2 : ℝ) ^ r) ((j + 1 : ℝ) / (2 : ℝ) ^ r) →
      dyadicInterp g r u = (1 - ((2 : ℝ) ^ r * u - j)) * g ((j : ℝ) / (2 : ℝ) ^ r) +
        ((2 : ℝ) ^ r * u - j) * g ((j + 1 : ℝ) / (2 : ℝ) ^ r)
  | 0, j, hj, _, _ => by
    obtain rfl : j = 0 := by omega
    simp [dyadicInterp]
  | r + 1, j, hj, u, hu => by
    let k := j / 2
    have hpow_nat : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
    have hpow : (2 : ℝ) ^ (r + 1) = 2 * (2 : ℝ) ^ r := by ring
    have hk_lt : k < 2 ^ r := by omega
    have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    have h2r1_pos : (0 : ℝ) < (2 : ℝ) ^ (r + 1) := by positivity
    have hu_k : u ∈ Icc ((k : ℝ) / (2 : ℝ) ^ r) ((k + 1 : ℝ) / (2 : ℝ) ^ r) := by
      refine ⟨((div_le_div_iff₀ h2r_pos h2r1_pos).mpr ?_).trans hu.1,
        hu.2.trans ((div_le_div_iff₀ h2r1_pos h2r_pos).mpr ?_)⟩ <;> rw [hpow]
      · nlinarith [show (2 * k : ℝ) ≤ j by exact_mod_cast Nat.mul_div_le j 2]
      · nlinarith [show (j + 1 : ℝ) ≤ 2 * (k + 1 : ℝ) by
          exact_mod_cast (by omega : j + 1 ≤ 2 * (k + 1))]
    have hsum_single : ∑ m ∈ Finset.range (2 ^ r), tentCoeff g r m * schauderTent r m u =
        tentCoeff g r k * schauderTent r k u := by
      refine Finset.sum_eq_single k (fun m _ hne ↦ ?_)
        (fun h ↦ absurd (Finset.mem_range.mpr hk_lt) h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hs : (m + 1 : ℝ) / (2 : ℝ) ^ r ≤ (k : ℝ) / (2 : ℝ) ^ r := by gcongr; exact_mod_cast hlt
        rw [schauderTent_eq_zero_of_ge (hs.trans hu_k.1), mul_zero]
      · have hs : (k + 1 : ℝ) / (2 : ℝ) ^ r ≤ (m : ℝ) / (2 : ℝ) ^ r := by gcongr; exact_mod_cast hgt
        rw [schauderTent_eq_zero_of_le (hu_k.2.trans hs), mul_zero]
    rw [dyadicInterp, dyadicInterp_eq_secant g r k hk_lt hu_k, hsum_single]
    rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
    · have hkm : k = m := Nat.mul_div_right m (by positivity)
      rw [hkm] at hu_k ⊢
      have ht1 : (2 : ℝ) ^ r * u - m ≤ 1 / 2 := by
        have h2 := (le_div_iff₀' h2r1_pos).mp hu.2; push_cast at h2; rw [hpow] at h2; linarith
      rw [schauderTent, hat_of_Icc_left (by linarith [(div_le_iff₀' h2r_pos).mp hu_k.1]) ht1,
        show ((2 * m : ℕ) : ℝ) / (2 : ℝ) ^ (r + 1) = (m : ℝ) / (2 : ℝ) ^ r by
          push_cast; field_simp; ring,
        show ((2 * m : ℕ) + 1 : ℝ) / (2 : ℝ) ^ (r + 1) = (2 * (m : ℝ) + 1) / (2 : ℝ) ^ (r + 1) by
          push_cast; ring, tentCoeff]
      push_cast; rw [hpow]; ring
    · have hkm : k = m := by dsimp [k]; omega
      rw [hkm] at hu_k ⊢
      have ht0 : 1 / 2 ≤ (2 : ℝ) ^ r * u - m := by
        have h1 := (div_le_iff₀' h2r1_pos).mp hu.1; push_cast at h1; rw [hpow] at h1; linarith
      rw [schauderTent, hat_of_Icc_right ht0 (by linarith [(le_div_iff₀' h2r_pos).mp hu_k.2]),
        show ((2 * m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (r + 1) = (2 * (m : ℝ) + 1) / (2 : ℝ) ^ (r + 1) by
          push_cast; ring,
        show ((2 * m + 1 : ℕ) + 1 : ℝ) / (2 : ℝ) ^ (r + 1) = (m + 1 : ℝ) / (2 : ℝ) ^ r by
          push_cast; field_simp; ring, tentCoeff]
      push_cast; rw [hpow]; ring

private lemma abs_sub_dyadicInterp_le {g : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hgL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |g x - g y| ≤ L * |x - y|)
    (R : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    |g u - dyadicInterp g R u| ≤ L / (2 : ℝ) ^ R := by
  have h2R_pos : (0 : ℝ) < (2 : ℝ) ^ R := by positivity
  have hu0 : 0 ≤ u := hu.1
  obtain ⟨j, hj_lt, hu_j⟩ :
      ∃ j : ℕ, j < 2 ^ R ∧ u ∈ Icc ((j : ℝ) / (2 : ℝ) ^ R) ((j + 1 : ℝ) / (2 : ℝ) ^ R) := by
    rcases eq_or_lt_of_le hu.2 with rfl | hu1
    · refine ⟨2 ^ R - 1, Nat.sub_lt (by positivity) zero_lt_one,
        (div_le_one h2R_pos).mpr (by exact_mod_cast Nat.sub_le (2 ^ R) 1), ?_⟩
      rw [show ((2 ^ R - 1 : ℕ) : ℝ) + 1 = (2 : ℝ) ^ R by
        exact_mod_cast Nat.sub_add_cancel (Nat.one_le_pow R 2 (by positivity)),
        div_self h2R_pos.ne']
    · exact ⟨⌊(2 : ℝ) ^ R * u⌋₊, (Nat.floor_lt (by positivity)).mpr
        (by exact_mod_cast (mul_lt_iff_lt_one_right h2R_pos).mpr hu1),
        (div_le_iff₀' h2R_pos).mpr (Nat.floor_le (by positivity)),
        (le_div_iff₀' h2R_pos).mpr (Nat.lt_floor_add_one _).le⟩
  rw [dyadicInterp_eq_secant g R j hj_lt hu_j]
  set t := (2 : ℝ) ^ R * u - j
  have ht0 : 0 ≤ t := by linarith [(div_le_iff₀' h2R_pos).mp hu_j.1]
  have ht1 : 0 ≤ 1 - t := by linarith [(le_div_iff₀' h2R_pos).mp hu_j.2]
  have hlen : (j + 1 : ℝ) / (2 : ℝ) ^ R - (j : ℝ) / (2 : ℝ) ^ R = 1 / (2 : ℝ) ^ R := by ring
  have h1 : |g u - g ((j : ℝ) / (2 : ℝ) ^ R)| ≤ L / (2 : ℝ) ^ R :=
    (hgL u hu _ ⟨by positivity, (div_le_one h2R_pos).mpr (by exact_mod_cast hj_lt.le)⟩).trans <|
      (mul_le_mul_of_nonneg_left (c := 1 / (2 : ℝ) ^ R)
        (by rw [abs_of_nonneg (sub_nonneg.mpr hu_j.1)]; linarith [hu_j.2]) hL).trans_eq (by ring)
  have h2 : |g u - g ((j + 1 : ℝ) / (2 : ℝ) ^ R)| ≤ L / (2 : ℝ) ^ R :=
    (hgL u hu _ ⟨by positivity, (div_le_one h2R_pos).mpr (by exact_mod_cast hj_lt)⟩).trans <|
      (mul_le_mul_of_nonneg_left (c := 1 / (2 : ℝ) ^ R)
        (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu_j.2)]; linarith [hu_j.1])
        hL).trans_eq (by ring)
  rw [show g u - ((1 - t) * g ((j : ℝ) / (2 : ℝ) ^ R) + t * g ((j + 1 : ℝ) / (2 : ℝ) ^ R)) =
      (1 - t) * (g u - g ((j : ℝ) / (2 : ℝ) ^ R)) +
        t * (g u - g ((j + 1 : ℝ) / (2 : ℝ) ^ R)) by ring]
  calc |(1 - t) * (g u - g ((j : ℝ) / (2 : ℝ) ^ R)) + t * (g u - g ((j + 1 : ℝ) / (2 : ℝ) ^ R))|
      ≤ |(1 - t) * (g u - g ((j : ℝ) / (2 : ℝ) ^ R))| +
          |t * (g u - g ((j + 1 : ℝ) / (2 : ℝ) ^ R))| := abs_add_le _ _
    _ = (1 - t) * |g u - g ((j : ℝ) / (2 : ℝ) ^ R)| +
          t * |g u - g ((j + 1 : ℝ) / (2 : ℝ) ^ R)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ht1, abs_of_nonneg ht0]
    _ ≤ (1 - t) * (L / (2 : ℝ) ^ R) + t * (L / (2 : ℝ) ^ R) := by gcongr
    _ = L / (2 : ℝ) ^ R := by ring

private lemma midpoint_concave_Icc {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Icc (0 : ℝ) 1) g)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    0 ≤ g ((a + b) / 2) - (g a + g b) / 2 := by
  have h := hg.2 ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h; rw [show (1 / 2 : ℝ) * a + 1 / 2 * b = (a + b) / 2 by ring] at h
  linarith

private lemma tentCoeff_nonneg {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Icc (0 : ℝ) 1) g)
    {r k : ℕ} (hk : k < 2 ^ r) : 0 ≤ tentCoeff g r k := by
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  unfold tentCoeff
  rw [← show ((k : ℝ) / (2 : ℝ) ^ r + (k + 1 : ℝ) / (2 : ℝ) ^ r) / 2 =
      (2 * k + 1 : ℝ) / (2 : ℝ) ^ (r + 1) by
    rw [show (2 : ℝ) ^ (r + 1) = 2 * (2 : ℝ) ^ r by ring]; ring]
  exact midpoint_concave_Icc hg ⟨by positivity, (div_le_one h2r_pos).mpr (by exact_mod_cast hk.le)⟩
    ⟨by positivity, (div_le_one h2r_pos).mpr (by exact_mod_cast hk)⟩

private lemma sum_tentCoeff_le {g : ℝ → ℝ} {L : ℝ} (hg : ConcaveOn ℝ (Icc (0 : ℝ) 1) g)
    (hgL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |g x - g y| ≤ L * |x - y|) (r : ℕ) :
    ∑ k ∈ Finset.range (2 ^ r), tentCoeff g r k ≤ L / (2 : ℝ) ^ (r + 1) := by
  set h := (1 : ℝ) / (2 : ℝ) ^ (r + 1)
  have hh_pos : 0 < h := by positivity
  have hge1 : 1 ≤ 2 ^ (r + 1) := Nat.one_le_pow (r + 1) 2 (by positivity)
  have hgrid : ∀ (m : ℕ), m ≤ 2 ^ (r + 1) → (m : ℝ) * h ∈ Icc (0 : ℝ) 1 := fun m hm ↦
    ⟨by positivity, by dsimp [h]; rw [mul_one_div, div_le_one (by positivity)]; exact_mod_cast hm⟩
  set Δ : ℕ → ℝ := fun j ↦ g ((j + 1 : ℝ) * h) - g ((j : ℝ) * h)
  have hΔ_nonneg : ∀ j < 2 ^ (r + 1) - 1, 0 ≤ Δ j - Δ (j + 1) := fun j hj ↦ by
    have hm := midpoint_concave_Icc hg (hgrid j (by omega)) (hgrid (j + 2) (by omega))
    rw [show ((j : ℝ) * h + ((j + 2 : ℕ) : ℝ) * h) / 2 = (j + 1 : ℝ) * h by push_cast; ring,
      show ((j + 2 : ℕ) : ℝ) * h = ((j + 1 : ℕ) + 1 : ℝ) * h by push_cast; ring] at hm
    dsimp [Δ]; rw [show ((j + 1 : ℕ) : ℝ) * h = ((j : ℝ) + 1) * h by push_cast; ring]; linarith
  have hterm : ∀ k : ℕ, tentCoeff g r k = (Δ (2 * k) - Δ (2 * k + 1)) / 2 := fun k ↦ by
    dsimp [tentCoeff, Δ, h]
    have hpow : (2 : ℝ) ^ (r + 1) = 2 * (2 : ℝ) ^ r := by ring
    rw [show ((2 * k : ℕ) + 1 : ℝ) * (1 / (2 : ℝ) ^ (r + 1)) =
          (2 * (k : ℝ) + 1) / (2 : ℝ) ^ (r + 1) by push_cast; ring,
        show ((2 * k : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (r + 1)) =
          (k : ℝ) / (2 : ℝ) ^ r by rw [hpow]; push_cast; field_simp,
        show ((2 * k + 1 : ℕ) + 1 : ℝ) * (1 / (2 : ℝ) ^ (r + 1)) =
          (k + 1 : ℝ) / (2 : ℝ) ^ r by rw [hpow]; push_cast; field_simp; ring,
        show ((2 * k + 1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (r + 1)) =
          (2 * (k : ℝ) + 1) / (2 : ℝ) ^ (r + 1) by push_cast; ring]; ring
  simp_rw [hterm, ← Finset.sum_div]
  have himg_sub : Finset.image (2 * ·) (Finset.range (2 ^ r)) ⊆ Finset.range (2 ^ (r + 1) - 1) := by
    intro j hj; simp only [Finset.mem_image, Finset.mem_range] at hj ⊢
    obtain ⟨k, hk, rfl⟩ := hj; have h2 : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
    omega
  have hinj : Set.InjOn (2 * · : ℕ → ℕ) (Finset.range (2 ^ r)) := fun a _ b _ hab ↦ by
    dsimp at hab; omega
  have hsubsum : ∑ k ∈ Finset.range (2 ^ r), (Δ (2 * k) - Δ (2 * k + 1)) ≤
      Δ 0 - Δ (2 ^ (r + 1) - 1) := by
    rw [← Finset.sum_image (f := fun j ↦ Δ j - Δ (j + 1)) hinj,
      ← Finset.sum_range_sub' Δ (2 ^ (r + 1) - 1)]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun j hj _ ↦
      hΔ_nonneg j (Finset.mem_range.mp hj)
  have hΔ0 : Δ 0 ≤ L * h := by
    have h1 := hgL h (by simpa using hgrid 1 hge1) 0 (by simp)
    dsimp [Δ]; simp only [Nat.cast_zero, zero_add, one_mul, zero_mul, sub_zero,
      abs_of_pos hh_pos] at h1 ⊢; exact (le_abs_self _).trans h1
  have hΔlast : -Δ (2 ^ (r + 1) - 1) ≤ L * h := by
    have hlast1 : ((2 ^ (r + 1) - 1 : ℕ) + 1 : ℝ) * h = 1 := by
      dsimp [h]; rw [show ((2 ^ (r + 1) - 1 : ℕ) : ℝ) + 1 = (2 : ℝ) ^ (r + 1) by
        exact_mod_cast Nat.sub_add_cancel hge1,
        mul_one_div, div_self (pow_pos (zero_lt_two' ℝ) (r + 1)).ne']
    have hlast0 : ((2 ^ (r + 1) - 1 : ℕ) : ℝ) * h = 1 - h := by linarith
    have h1 := hgL (1 - h) (by rw [← hlast0]; exact hgrid _ (Nat.sub_le _ 1)) 1
      ⟨zero_le_one, le_rfl⟩
    rw [show |(1 - h) - 1| = h by
      rw [show (1 - h) - 1 = -h by ring, abs_neg, abs_of_pos hh_pos]] at h1
    dsimp [Δ]; rw [hlast1, hlast0]; linarith [(le_abs_self (g (1 - h) - g 1)).trans h1]
  have hd : L * h = L / (2 : ℝ) ^ (r + 1) := by dsimp [h]; ring
  linarith

end SchauderBasis

/-! ### Multiscale Schauder Quantization for Concave Lipschitz Functions -/

section LipschitzQuantization

private lemma continuous_sum_range {n : ℕ} {f : ℕ → ℝ → ℝ} (hf : ∀ i < n, Continuous (f i)) :
    Continuous (fun u ↦ ∑ i ∈ Finset.range n, f i u) := by
  induction n with
  | zero => simp [continuous_const]
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)).add (hf m (Nat.lt_succ_self m))

private lemma memLp_two_unitIcc_of_continuous {φ : ℝ → ℝ} (hφ : Continuous φ) :
    MemLp φ 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
  (memLp_two_iff_integrable_sq hφ.aestronglyMeasurable).mpr (hφ.pow 2).integrableOn_Icc

private lemma memLp_sum_range {μ : Measure ℝ} :
    ∀ (n : ℕ) {f : ℕ → ℝ → ℝ}, (∀ i < n, MemLp (f i) 2 μ) →
      MemLp (fun u ↦ ∑ i ∈ Finset.range n, f i u) 2 μ
  | 0, _, _ => by simp
  | n + 1, f, hf => by
    simp_rw [Finset.sum_range_succ]
    exact (memLp_sum_range n fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)).add (hf n (Nat.lt_succ_self n))

private lemma toLp_sum_range {μ : Measure ℝ} :
    ∀ (n : ℕ) {f : ℕ → ℝ → ℝ} (hf : ∀ i, MemLp (f i) 2 μ)
      (hsum : MemLp (fun u ↦ ∑ i ∈ Finset.range n, f i u) 2 μ),
      hsum.toLp (fun u ↦ ∑ i ∈ Finset.range n, f i u) = ∑ i ∈ Finset.range n, (hf i).toLp (f i)
  | 0, _, _, hsum => by
    have h0 : hsum.toLp (fun _ ↦ ∑ i ∈ Finset.range 0, _) =
        (MemLp.zero : MemLp (0 : ℝ → ℝ) 2 μ).toLp 0 := by
      rw [MemLp.toLp_eq_toLp_iff]; exact Filter.Eventually.of_forall fun _ ↦ by simp
    rw [h0]; simp
  | n + 1, f, hf, hsum => by
    have hsub := memLp_sum_range n (f := f) fun i _ ↦ hf i
    have h1 : hsum.toLp (fun u ↦ ∑ i ∈ Finset.range (n + 1), f i u) =
        (hsub.add (hf n)).toLp ((fun u ↦ ∑ i ∈ Finset.range n, f i u) + f n) := by
      rw [MemLp.toLp_eq_toLp_iff]
      exact Filter.Eventually.of_forall fun _ ↦ Finset.sum_range_succ _ _
    rw [h1, MemLp.toLp_add hsub (hf n), toLp_sum_range n hf hsub, Finset.sum_range_succ]

private lemma norm_toLp_le_iff_setIntegral_sq_le {h : ℝ → ℝ}
    (hh : MemLp h 2 (volume.restrict (Icc (0 : ℝ) 1))) {C : ℝ} (hC : 0 ≤ C) :
    ‖hh.toLp h‖ ≤ C ↔ ∫ u in Icc (0 : ℝ) 1, h u ^ 2 ≤ C ^ 2 := by
  have hsq : ‖hh.toLp h‖ ^ 2 = ∫ u in Icc (0 : ℝ) 1, h u ^ 2 := by
    simpa using dist_toLp_sq_eq_setIntegral hh MemLp.zero
  rw [← hsq, sq_le_sq₀ (norm_nonneg _) hC]

private lemma norm_toLp_le_of_forall_abs_le {h : ℝ → ℝ}
    (hh : MemLp h 2 (volume.restrict (Icc (0 : ℝ) 1))) {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ u ∈ Icc (0 : ℝ) 1, |h u| ≤ C) : ‖hh.toLp h‖ ≤ C := by
  rw [norm_toLp_le_iff_setIntegral_sq_le hh hC]
  have hint_C : IntegrableOn (fun _ : ℝ ↦ C ^ 2) (Icc (0 : ℝ) 1) :=
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  refine (setIntegral_mono_on hh.integrable_sq hint_C measurableSet_Icc fun u hu ↦ ?_).trans_eq ?_
  · rw [← sq_abs (h u)]; exact pow_le_pow_left₀ (abs_nonneg _) (hbdd u hu) 2
  · rw [setIntegral_const, Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_smul]

private def quantStep (Λ M : ℝ) (r₀ r : ℕ) : ℝ :=
  if r ≤ r₀ then (Λ / M ^ 2) / (64 * (2 : ℝ) ^ (4 * (r₀ - r))) else (Λ / M ^ 2) / 64

private lemma quantStep_pos {Λ M : ℝ} (hΛ : 0 < Λ) (hM : 0 < M) (r₀ r : ℕ) :
    0 < quantStep Λ M r₀ r := by unfold quantStep; split_ifs <;> positivity

private def quantCap (Λ M : ℝ) (r₀ r : ℕ) : ℕ :=
  ⌊Λ / ((2 : ℝ) ^ (r + 1) * quantStep Λ M r₀ r)⌋₊

private def quantDecode (B Λ M δ₀ : ℝ) (r₀ R : ℕ)
    (c : (ℕ × ℕ) × List (List ℕ)) (u : ℝ) : ℝ :=
  (1 - u) * (-B + (c.1.1 : ℝ) * δ₀) + u * (-B + (c.1.2 : ℝ) * δ₀) +
    ∑ r ∈ Finset.range R, ∑ k ∈ Finset.range (2 ^ r),
      quantStep Λ M r₀ r * ((c.2.getD r []).getD k 0 : ℝ) * schauderTent r k u

private lemma continuous_quantDecode (B Λ M δ₀ : ℝ) (r₀ R : ℕ)
    (c : (ℕ × ℕ) × List (List ℕ)) : Continuous (quantDecode B Λ M δ₀ r₀ R c) := by
  unfold quantDecode
  exact (by fun_prop : Continuous fun u ↦
      (1 - u) * (-B + (c.1.1 : ℝ) * δ₀) + u * (-B + (c.1.2 : ℝ) * δ₀)).add
    (continuous_sum_range fun r _ ↦ continuous_sum_range fun k _ ↦
      continuous_const.mul (continuous_schauderTent r k))

private lemma log_card_quantLevel_sum_le {Λ : ℝ} (hΛ : 0 < Λ) (r₀ : ℕ) :
    ∑ r ∈ Finset.range ((r₀ + 1) + (r₀ + 1)),
        Real.log (((boundedNatLists (2 ^ r) (quantCap Λ ((2 : ℝ) ^ r₀) r₀ r)).card : ℝ)) ≤
      700 * (2 : ℝ) ^ r₀ := by
  set M := (2 : ℝ) ^ r₀
  have hM_pos : 0 < M := by positivity
  have hlog_le : ∀ r, Real.log (((boundedNatLists (2 ^ r) (quantCap Λ M r₀ r)).card : ℝ)) ≤
      Real.log (((2 ^ r + quantCap Λ M r₀ r).choose (2 ^ r) : ℝ)) := fun r ↦
    Real.log_le_log (by exact_mod_cast (boundedNatLists_nonempty _ _).card_pos)
      (by exact_mod_cast card_boundedNatLists_le _ _)
  have hcoarse : ∀ j ∈ Finset.range (r₀ + 1),
      Real.log (((boundedNatLists (2 ^ (r₀ - j)) (quantCap Λ M r₀ (r₀ - j))).card : ℝ)) ≤
        (44 * M) * (3 / 4 : ℝ) ^ j := by
    intro j hj
    have hj_le : j ≤ r₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    set r := r₀ - j
    have hr_le : r ≤ r₀ := Nat.sub_le r₀ j
    have hτ_pos := quantStep_pos hΛ hM_pos r₀ r
    have hMr : ((2 ^ r : ℕ) : ℝ) = M / (2 : ℝ) ^ j := by
      dsimp [M]; rw [eq_div_iff (by positivity)]; push_cast
      rw [← pow_add, show r + j = r₀ by omega]
    have hS_le : (quantCap Λ M r₀ r : ℝ) ≤ 32 * M * (2 : ℝ) ^ (5 * j) := by
      refine (Nat.floor_le (by positivity)).trans (le_of_eq ?_)
      simp only [quantStep, hr_le, ↓reduceIte, show r₀ - r = j by omega]
      rw [show (2 : ℝ) ^ (r + 1) = 2 * (2 : ℝ) ^ r by ring,
        show (2 : ℝ) ^ (5 * j) = (2 : ℝ) ^ j * (2 : ℝ) ^ (4 * j) by rw [← pow_add]; congr 1; omega,
        show M = (2 : ℝ) ^ r * (2 : ℝ) ^ j by dsimp [M]; rw [← pow_add, show r + j = r₀ by omega]]
      field_simp; ring
    have hdiv := (hlog_le r).trans (log_choose_add_le_div (2 ^ r) (quantCap Λ M r₀ r)
      (t := (2 : ℝ) ^ (6 * j)) (by positivity))
    have h1 : ((2 ^ r : ℕ) : ℝ) * Real.log (1 + (2 : ℝ) ^ (6 * j)) ≤ 12 * M * (3 / 4 : ℝ) ^ j := by
      have hl : Real.log (1 + (2 : ℝ) ^ (6 * j)) ≤ 6 * (j + 1 : ℝ) := by
        linarith [log_one_add_two_pow_le (6 * j),
          show ((6 * j : ℕ) : ℝ) = 6 * (j : ℝ) by push_cast; ring]
      calc ((2 ^ r : ℕ) : ℝ) * Real.log (1 + (2 : ℝ) ^ (6 * j))
          ≤ (M / (2 : ℝ) ^ j) * (6 * (j + 1 : ℝ)) := by
            rw [hMr]; exact mul_le_mul_of_nonneg_left hl (by positivity)
        _ = 6 * M * ((j + 1 : ℝ) / (2 : ℝ) ^ j) := by ring
        _ ≤ 6 * M * (2 * (3 / 4 : ℝ) ^ j) := by gcongr; exact add_one_div_two_pow_le j
        _ = 12 * M * (3 / 4 : ℝ) ^ j := by ring
    have h2 : (quantCap Λ M r₀ r : ℝ) / (2 : ℝ) ^ (6 * j) ≤ 32 * M * (3 / 4 : ℝ) ^ j := by
      calc (quantCap Λ M r₀ r : ℝ) / (2 : ℝ) ^ (6 * j)
          ≤ (32 * M * (2 : ℝ) ^ (5 * j)) / (2 : ℝ) ^ (6 * j) := by gcongr
        _ = 32 * M * (1 / 2 : ℝ) ^ j := by
            rw [show 6 * j = 5 * j + j by omega, pow_add, one_div_pow]; field_simp
        _ ≤ 32 * M * (3 / 4 : ℝ) ^ j := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by norm_num) (by norm_num) j) (by positivity)
    linarith
  have hfine : ∀ j ∈ Finset.range (r₀ + 1),
      Real.log (((boundedNatLists (2 ^ (r₀ + 1 + j))
        (quantCap Λ M r₀ (r₀ + 1 + j))).card : ℝ)) ≤ (129 * M) * (3 / 4 : ℝ) ^ j := by
    intro j _
    set k := j + 1; set r := r₀ + k
    have hr_gt : ¬r ≤ r₀ := by omega
    have hτ_pos := quantStep_pos hΛ hM_pos r₀ r
    have hMr : ((2 ^ r : ℕ) : ℝ) = M * (2 : ℝ) ^ k := by dsimp [r, M]; push_cast; rw [pow_add]
    have hS_le : (quantCap Λ M r₀ r : ℝ) ≤ 32 * M / (2 : ℝ) ^ k := by
      refine (Nat.floor_le (by positivity)).trans (le_of_eq ?_)
      simp only [quantStep, hr_gt, ↓reduceIte]
      rw [show (2 : ℝ) ^ (r + 1) = 2 * M * (2 : ℝ) ^ k by dsimp [r, M]; rw [pow_add, pow_add]; ring]
      field_simp; ring
    have hsymm : (2 ^ r + quantCap Λ M r₀ r).choose (2 ^ r) =
        (quantCap Λ M r₀ r + 2 ^ r).choose (quantCap Λ M r₀ r) := by
      rw [add_comm, Nat.choose_symm_add]
    have hdiv : Real.log (((boundedNatLists (2 ^ r) (quantCap Λ M r₀ r)).card : ℝ)) ≤
        (quantCap Λ M r₀ r : ℝ) * Real.log (1 + (2 : ℝ) ^ (2 * k)) +
          ((2 ^ r : ℕ) : ℝ) / (2 : ℝ) ^ (2 * k) := by
      refine (hlog_le r).trans ?_; rw [hsymm]
      exact log_choose_add_le_div _ _ (by positivity)
    have h1 : (quantCap Λ M r₀ r : ℝ) * Real.log (1 + (2 : ℝ) ^ (2 * k)) ≤
        128 * M * (3 / 4 : ℝ) ^ k := by
      have hl : Real.log (1 + (2 : ℝ) ^ (2 * k)) ≤ 2 * (k + 1 : ℝ) := by
        linarith [log_one_add_two_pow_le (2 * k),
          show ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) by push_cast; ring]
      have hlp_nn : 0 ≤ Real.log (1 + (2 : ℝ) ^ (2 * k)) :=
        Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (2 * k) by positivity])
      calc (quantCap Λ M r₀ r : ℝ) * Real.log (1 + (2 : ℝ) ^ (2 * k))
          ≤ (32 * M / (2 : ℝ) ^ k) * (2 * (k + 1 : ℝ)) :=
            mul_le_mul hS_le hl hlp_nn (by positivity)
        _ = 64 * M * ((k + 1 : ℝ) / (2 : ℝ) ^ k) := by ring
        _ ≤ 64 * M * (2 * (3 / 4 : ℝ) ^ k) := by gcongr; exact add_one_div_two_pow_le k
        _ = 128 * M * (3 / 4 : ℝ) ^ k := by ring
    have h2 : ((2 ^ r : ℕ) : ℝ) / (2 : ℝ) ^ (2 * k) ≤ M * (3 / 4 : ℝ) ^ k := by
      rw [hMr, show (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ k * (2 : ℝ) ^ k by
        rw [← pow_add, show k + k = 2 * k by omega]]
      calc (M * (2 : ℝ) ^ k) / ((2 : ℝ) ^ k * (2 : ℝ) ^ k)
          = M * (1 / 2 : ℝ) ^ k := by rw [one_div_pow]; field_simp
        _ ≤ M * (3 / 4 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) k) hM_pos.le
    have hk_le : (3 / 4 : ℝ) ^ k ≤ (3 / 4 : ℝ) ^ j :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [show r₀ + 1 + j = r by dsimp [r, k]; omega]
    exact (by linarith : _ ≤ 129 * M * (3 / 4 : ℝ) ^ k).trans
      (mul_le_mul_of_nonneg_left hk_le (by positivity))
  rw [Finset.sum_range_add, ← Finset.sum_range_reflect (fun r ↦
    Real.log (((boundedNatLists (2 ^ r) (quantCap Λ M r₀ r)).card : ℝ)))]
  simp only [Nat.add_sub_cancel_right]
  have hs1 := sum_mul_pow_le (by positivity) (by norm_num) (by norm_num) hcoarse
  have hs2 := sum_mul_pow_le (by positivity) (by norm_num) (by norm_num) hfine
  linarith

private lemma quantError_level_sum_le {g : ℝ → ℝ} {Λ η : ℝ} (hΛ : 0 < Λ) (hη : 0 < η)
    (hg_conc : ConcaveOn ℝ (Icc (0 : ℝ) 1) g)
    (hgΛ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |g x - g y| ≤ Λ * |x - y|)
    (r₀ : ℕ) (hM_sq : Λ / ((2 : ℝ) ^ r₀) ^ 2 ≤ η) :
    let M := (2 : ℝ) ^ r₀
    let R := (r₀ + 1) + (r₀ + 1)
    let m : ℕ → ℕ → ℕ := fun r k ↦ ⌊tentCoeff g r k / quantStep Λ M r₀ r⌋₊
    let c_list := toRangeList (fun r ↦ toRangeList (m r) (2 ^ r)) R
    c_list ∈ listProdRange (fun r ↦ boundedNatLists (2 ^ r) (quantCap Λ M r₀ r)) R ∧
      ∀ hlev : ∀ r, MemLp (fun u ↦ ∑ k ∈ Finset.range (2 ^ r),
          (tentCoeff g r k - quantStep Λ M r₀ r * ((c_list.getD r []).getD k 0 : ℝ)) *
            schauderTent r k u) 2 (volume.restrict (Icc (0 : ℝ) 1)),
        ∑ r ∈ Finset.range R, ‖(hlev r).toLp _‖ ≤ η / 2 := by
  intro M R m c_list
  have hM_pos : 0 < M := by positivity
  have hm_sum : ∀ r < R, ∑ k ∈ Finset.range (2 ^ r), m r k ≤ quantCap Λ M r₀ r := fun r _ ↦ by
    have hτ := quantStep_pos hΛ hM_pos r₀ r
    refine Nat.le_floor ((le_div_iff₀ (by positivity)).mpr ?_)
    have hsum_real : quantStep Λ M r₀ r * (∑ k ∈ Finset.range (2 ^ r), (m r k : ℝ)) ≤
        ∑ k ∈ Finset.range (2 ^ r), tentCoeff g r k := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ (le_div_iff₀' hτ).mp
        (Nat.floor_le (div_nonneg (tentCoeff_nonneg hg_conc (Finset.mem_range.mp hk)) hτ.le))
    have hmul : (2 : ℝ) ^ (r + 1) * (quantStep Λ M r₀ r *
        ∑ k ∈ Finset.range (2 ^ r), (m r k : ℝ)) ≤ Λ := by
      calc (2 : ℝ) ^ (r + 1) * (quantStep Λ M r₀ r * ∑ k ∈ Finset.range (2 ^ r), (m r k : ℝ))
          ≤ (2 : ℝ) ^ (r + 1) * (Λ / (2 : ℝ) ^ (r + 1)) := by
            gcongr; exact hsum_real.trans (sum_tentCoeff_le hg_conc hgΛ r)
        _ = Λ := mul_div_cancel₀ Λ (by positivity)
    push_cast; linarith
  refine ⟨toRangeList_mem_listProdRange R _ _ fun r hr ↦
    toRangeList_mem_boundedNatLists (2 ^ r) (quantCap Λ M r₀ r) (m r) (hm_sum r hr), fun hlev ↦ ?_⟩
  have hlev_bound : ∀ r < R, ‖(hlev r).toLp _‖ ≤ √(Λ * quantStep Λ M r₀ r) / (2 : ℝ) ^ r := by
    intro r hr
    have hτ := quantStep_pos hΛ hM_pos r₀ r
    rw [norm_toLp_le_iff_setIntegral_sq_le (hlev r) (by positivity)]
    have hsq_term : ∀ k ∈ Finset.range (2 ^ r),
        (tentCoeff g r k - quantStep Λ M r₀ r * ((c_list.getD r []).getD k 0 : ℝ)) ^ 2 ≤
          quantStep Λ M r₀ r * tentCoeff g r k := fun k hk ↦ by
      have hk_lt := Finset.mem_range.mp hk
      rw [getD_toRangeList [] R _ r hr, getD_toRangeList 0 (2 ^ r) (m r) k hk_lt]
      have hd_nn := tentCoeff_nonneg hg_conc hk_lt
      have h1 := (le_div_iff₀' hτ).mp (Nat.floor_le (div_nonneg hd_nn hτ.le))
      have h2 := (div_le_iff₀' hτ).mp
        (Nat.lt_floor_add_one (tentCoeff g r k / quantStep Λ M r₀ r)).le
      have h3 : 0 ≤ quantStep Λ M r₀ r * (m r k : ℝ) := by positivity
      nlinarith
    calc ∫ u in Icc (0 : ℝ) 1, (∑ k ∈ Finset.range (2 ^ r),
            (tentCoeff g r k - quantStep Λ M r₀ r * ((c_list.getD r []).getD k 0 : ℝ)) *
              schauderTent r k u) ^ 2
        ≤ (1 / (2 : ℝ) ^ r) * ∑ k ∈ Finset.range (2 ^ r), quantStep Λ M r₀ r * tentCoeff g r k :=
          (setIntegral_sum_mul_schauderTent_sq_le r _).trans
            (by gcongr with k hk; exact hsq_term k hk)
      _ ≤ (quantStep Λ M r₀ r / (2 : ℝ) ^ r) * (Λ / (2 : ℝ) ^ (r + 1)) := by
          rw [← Finset.mul_sum, show (1 / (2 : ℝ) ^ r) * (quantStep Λ M r₀ r *
              ∑ k ∈ Finset.range (2 ^ r), tentCoeff g r k) =
            (quantStep Λ M r₀ r / (2 : ℝ) ^ r) *
              ∑ k ∈ Finset.range (2 ^ r), tentCoeff g r k by ring]
          gcongr; exact sum_tentCoeff_le hg_conc hgΛ r
      _ ≤ (√(Λ * quantStep Λ M r₀ r) / (2 : ℝ) ^ r) ^ 2 := by
          rw [div_pow, Real.sq_sqrt (by positivity), pow_succ]
          have hnn : 0 ≤ (Λ * quantStep Λ M r₀ r) / ((2 : ℝ) ^ r) ^ 2 := by positivity
          linarith [show (quantStep Λ M r₀ r / (2 : ℝ) ^ r) * (Λ / ((2 : ℝ) ^ r * 2)) =
            ((Λ * quantStep Λ M r₀ r) / ((2 : ℝ) ^ r) ^ 2) / 2 by ring]
  have hterm1 : ∀ j ∈ Finset.range (r₀ + 1),
      ‖(hlev (r₀ - j)).toLp _‖ ≤ (η / 8) * (1 / 2 : ℝ) ^ j := fun j hj ↦ by
    have hj_le : j ≤ r₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    refine (hlev_bound (r₀ - j) (by dsimp [R]; omega)).trans ?_
    have hr_le : r₀ - j ≤ r₀ := Nat.sub_le r₀ j
    simp only [quantStep, hr_le, ↓reduceIte, show r₀ - (r₀ - j) = j by omega]
    rw [show Λ * ((Λ / M ^ 2) / (64 * (2 : ℝ) ^ (4 * j))) = (Λ / (8 * M * (2 : ℝ) ^ (2 * j))) ^ 2 by
        rw [show 4 * j = 2 * j + 2 * j by omega, pow_add]; ring,
      Real.sqrt_sq (by positivity)]
    have hM_eq : M = (2 : ℝ) ^ (r₀ - j) * (2 : ℝ) ^ j := by
      dsimp [M]; rw [← pow_add, show r₀ - j + j = r₀ by omega]
    rw [show (Λ / (8 * M * (2 : ℝ) ^ (2 * j))) / (2 : ℝ) ^ (r₀ - j) =
        ((Λ / M ^ 2) / 8) * (1 / 2 : ℝ) ^ j by
      rw [show 2 * j = j + j by omega, pow_add, one_div_pow]; nth_rw 2 [hM_eq]; field_simp
      rw [mul_comm, ← hM_eq]]
    gcongr
  have hterm2 : ∀ j ∈ Finset.range (r₀ + 1),
      ‖(hlev (r₀ + 1 + j)).toLp _‖ ≤ (η / 8) * (1 / 2 : ℝ) ^ j := fun j hj ↦ by
    have hj_lt := Finset.mem_range.mp hj
    refine (hlev_bound (r₀ + 1 + j) (by dsimp [R]; omega)).trans ?_
    have hr_gt : ¬r₀ + 1 + j ≤ r₀ := by omega
    simp only [quantStep, hr_gt, ↓reduceIte]
    rw [show Λ * ((Λ / M ^ 2) / 64) = (Λ / (8 * M)) ^ 2 by ring, Real.sqrt_sq (by positivity),
      show (2 : ℝ) ^ (r₀ + 1 + j) = 2 * M * (2 : ℝ) ^ j by dsimp [M]; rw [pow_add, pow_add]; ring,
      show (Λ / (8 * M)) / (2 * M * (2 : ℝ) ^ j) = ((Λ / M ^ 2) / 16) * (1 / 2 : ℝ) ^ j by
        rw [one_div_pow]; field_simp; ring]
    exact (by gcongr : _ ≤ (η / 16) * (1 / 2 : ℝ) ^ j).trans (by gcongr; linarith)
  rw [Finset.sum_range_add, ← Finset.sum_range_reflect (fun r ↦ ‖(hlev r).toLp _‖)]
  simp only [Nat.add_sub_cancel_right]
  have hs1 := sum_mul_pow_le (by positivity) (by norm_num) (by norm_num) hterm1
  have hs2 := sum_mul_pow_le (by positivity) (by norm_num) (by norm_num) hterm2
  linarith

private lemma exists_dyadicScale_bound {Λ η : ℝ} (hη : 0 < η) (hηΛ : η < Λ) :
    ∃ r₀ : ℕ, 1 < Λ / η ∧ Λ / ((2 : ℝ) ^ r₀) ^ 2 ≤ η ∧ (2 : ℝ) ^ r₀ ≤ 4 * √(Λ / η) := by
  have hratio_gt1 : 1 < Λ / η := (one_lt_div hη).mpr hηΛ
  have hsqrt_gt1 : 1 < √(Λ / η) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hratio_gt1
  set K₀ := ⌈√(Λ / η)⌉₊
  have hK₀_ne : K₀ ≠ 0 := (Nat.ceil_pos.mpr (by linarith : 0 < √(Λ / η))).ne'
  set r₀ := Nat.log 2 K₀ + 1
  have hsqrt_le_M : √(Λ / η) ≤ (2 : ℝ) ^ r₀ := (Nat.le_ceil _).trans
    (by exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num) K₀).le)
  refine ⟨r₀, hratio_gt1, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    have hsq : Λ / η ≤ ((2 : ℝ) ^ r₀) ^ 2 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ Λ / η)]
      exact pow_le_pow_left₀ (by positivity) hsqrt_le_M 2
    exact ((div_le_iff₀ hη).mp hsq).trans_eq (mul_comm _ _)
  · have hp : (2 ^ Nat.log 2 K₀ : ℝ) ≤ K₀ := by exact_mod_cast Nat.pow_log_le_self 2 hK₀_ne
    have hc : (K₀ : ℝ) ≤ 2 * √(Λ / η) := by
      linarith [(Nat.ceil_lt_add_one (by positivity : 0 ≤ √(Λ / η))).le]
    linarith [show (2 : ℝ) ^ r₀ = 2 * (2 ^ Nat.log 2 K₀ : ℝ) by dsimp [r₀]; rw [pow_succ]; ring]

private lemma exists_quantCode_cover_concave_lipschitz {B L η : ℝ}
    (hB : 0 < B) (hL : 0 ≤ L) (hη : 0 < η) :
    ∃ (codes : Finset ((ℕ × ℕ) × List (List ℕ)))
      (decode : ((ℕ × ℕ) × List (List ℕ)) → ℝ → ℝ),
      codes.Nonempty ∧ (∀ c, Continuous (decode c)) ∧
      Real.log (codes.card : ℝ) ≤ 3000 * √((B + L) / η) ∧
      ∀ g : ℝ → ℝ, ConcaveOn ℝ (Icc (0 : ℝ) 1) g → (∀ u ∈ Icc (0 : ℝ) 1, |g u| ≤ B) →
        (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |g x - g y| ≤ L * |x - y|) →
        ∃ c ∈ codes, ∫ u in Icc (0 : ℝ) 1, (g u - decode c u) ^ 2 ≤ η ^ 2 := by
  set Λ := B + L
  have hΛ_pos : 0 < Λ := by linarith
  rcases le_or_gt Λ η with hΛη | hηΛ
  · refine ⟨{((0, 0), [])}, fun _ _ ↦ 0, by simp, fun _ ↦ continuous_const, ?_, ?_⟩
    · simp only [Finset.card_singleton, Nat.cast_one, Real.log_one]; positivity
    · intro g hg_conc hg_bdd _
      have hg_lp := memLp_two_restrict_Icc_of_concaveOn hg_conc hg_bdd
      refine ⟨((0, 0), []), by simp, ?_⟩
      simpa only [sub_zero] using (norm_toLp_le_iff_setIntegral_sq_le hg_lp hη.le).mp
        (norm_toLp_le_of_forall_abs_le hg_lp hη.le fun u hu ↦
          (hg_bdd u hu).trans ((by linarith : B ≤ Λ).trans hΛη))
  · obtain ⟨r₀, hratio_gt1, hM_sq, hM_le⟩ := exists_dyadicScale_bound hη hηΛ
    set M := (2 : ℝ) ^ r₀
    set R := (r₀ + 1) + (r₀ + 1); set δ₀ := η / 4
    have hδ₀_pos : 0 < δ₀ := by positivity
    set Q := ⌊2 * B / δ₀⌋₊ + 1
    set codes : Finset ((ℕ × ℕ) × List (List ℕ)) :=
      (Finset.range Q ×ˢ Finset.range Q) ×ˢ
        listProdRange (fun r ↦ boundedNatLists (2 ^ r) (quantCap Λ M r₀ r)) R
    have hcodes_ne : codes.Nonempty :=
      ((Finset.nonempty_range_iff.mpr (by omega)).product
        (Finset.nonempty_range_iff.mpr (by omega))).product
        (listProdRange_nonempty R _ fun _ _ ↦ boundedNatLists_nonempty _ _)
    refine ⟨codes, quantDecode B Λ M δ₀ r₀ R, hcodes_ne,
      continuous_quantDecode B Λ M δ₀ r₀ R, ?_, ?_⟩
    · have hQ_le : (Q : ℝ) ≤ (3 * √(Λ / η)) ^ 2 := by
        have hfl : (⌊2 * B / δ₀⌋₊ : ℝ) ≤ 8 * (Λ / η) :=
          (Nat.floor_le (by positivity)).trans <| by
            dsimp [δ₀]; rw [show 2 * B / (η / 4) = 8 * (B / η) by ring]; gcongr; linarith
        rw [mul_pow, Real.sq_sqrt (by positivity)]; dsimp [Q]; push_cast; linarith
      have hlogQ : Real.log ((Q * Q : ℕ) : ℝ) ≤ 12 * √(Λ / η) := by
        have hQ_pos : 0 < (Q : ℝ) := by positivity
        have hsqrtQ : √(Q : ℝ) ≤ 3 * √(Λ / η) :=
          (Real.sqrt_le_sqrt hQ_le).trans_eq (Real.sqrt_sq (by positivity))
        have hsq : (Q : ℝ) = (√(Q : ℝ)) ^ 2 := (Real.sq_sqrt hQ_pos.le).symm
        have hl : Real.log (Q : ℝ) ≤ 2 * √(Q : ℝ) := by
          nth_rw 1 [hsq]; rw [Real.log_pow]; push_cast
          linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hQ_pos)]
        push_cast; rw [Real.log_mul hQ_pos.ne' hQ_pos.ne']; linarith
      have hprod_pos : ∀ r ∈ Finset.range R,
          ((boundedNatLists (2 ^ r) (quantCap Λ M r₀ r)).card : ℝ) ≠ 0 := fun r _ ↦ by
        exact_mod_cast (boundedNatLists_nonempty _ _).card_pos.ne'
      have hcard_le : (codes.card : ℝ) ≤ ((Q * Q : ℕ) : ℝ) *
          ∏ r ∈ Finset.range R, ((boundedNatLists (2 ^ r) (quantCap Λ M r₀ r)).card : ℝ) := by
        dsimp [codes]; rw [Finset.card_product, Finset.card_product, Finset.card_range]
        exact_mod_cast Nat.mul_le_mul_left (Q * Q) (card_listProdRange_le R _)
      have hlog_tot : Real.log (codes.card : ℝ) ≤ Real.log ((Q * Q : ℕ) : ℝ) +
          ∑ r ∈ Finset.range R,
            Real.log (((boundedNatLists (2 ^ r) (quantCap Λ M r₀ r)).card : ℝ)) := by
        refine (Real.log_le_log (by exact_mod_cast hcodes_ne.card_pos) hcard_le).trans ?_
        rw [Real.log_mul (by positivity) (Finset.prod_ne_zero_iff.mpr hprod_pos),
          Real.log_prod hprod_pos]
      have hlev : ∑ r ∈ Finset.range R,
          Real.log (((boundedNatLists (2 ^ r) (quantCap Λ M r₀ r)).card : ℝ)) ≤ 700 * M :=
        log_card_quantLevel_sum_le hΛ_pos r₀
      linarith [Real.sqrt_nonneg (Λ / η)]
    · intro g hg_conc hg_bdd hgL
      have hgΛ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |g x - g y| ≤ Λ * |x - y| :=
        fun x hx y hy ↦ (hgL x hx y hy).trans (by gcongr; linarith)
      have hquant_end : ∀ y : ℝ, |y| ≤ B →
          ⌊(y + B) / δ₀⌋₊ < Q ∧ |y - (-B + (⌊(y + B) / δ₀⌋₊ : ℝ) * δ₀)| ≤ δ₀ := fun y hy ↦ by
        have hnn : 0 ≤ (y + B) / δ₀ := div_nonneg (by linarith [abs_le.mp hy]) hδ₀_pos.le
        have h1 := (le_div_iff₀ hδ₀_pos).mp (Nat.floor_le hnn)
        have h2 := (div_le_iff₀ hδ₀_pos).mp (Nat.lt_floor_add_one ((y + B) / δ₀)).le
        exact ⟨Nat.lt_succ_of_le (Nat.floor_mono (by gcongr; linarith [abs_le.mp hy])),
          abs_le.mpr ⟨by linarith, by linarith⟩⟩
      obtain ⟨hm0_lt, herr0⟩ := hquant_end (g 0) (hg_bdd 0 ⟨le_rfl, zero_le_one⟩)
      obtain ⟨hm1_lt, herr1⟩ := hquant_end (g 1) (hg_bdd 1 ⟨zero_le_one, le_rfl⟩)
      obtain ⟨hc_list_mem, hlev_sum⟩ := quantError_level_sum_le hΛ_pos hη hg_conc hgΛ r₀ hM_sq
      set c : (ℕ × ℕ) × List (List ℕ) :=
        ((⌊(g 0 + B) / δ₀⌋₊, ⌊(g 1 + B) / δ₀⌋₊), toRangeList (fun r ↦
          toRangeList (fun k ↦ ⌊tentCoeff g r k / quantStep Λ M r₀ r⌋₊) (2 ^ r)) R)
      refine ⟨c, Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hm0_lt, Finset.mem_range.mpr hm1_lt⟩, hc_list_mem⟩, ?_⟩
      set e_base : ℝ → ℝ := fun u ↦ (g u - dyadicInterp g R u) +
        ((1 - u) * (g 0 - (-B + (c.1.1 : ℝ) * δ₀)) + u * (g 1 - (-B + (c.1.2 : ℝ) * δ₀)))
      set e_lev : ℕ → ℝ → ℝ := fun r u ↦ ∑ k ∈ Finset.range (2 ^ r),
        (tentCoeff g r k - quantStep Λ M r₀ r * ((c.2.getD r []).getD k 0 : ℝ)) * schauderTent r k u
      have hg_lp := memLp_two_restrict_Icc_of_concaveOn hg_conc hg_bdd
      have hdiff_lp : MemLp (fun u ↦ g u - quantDecode B Λ M δ₀ r₀ R c u) 2
          (volume.restrict (Icc (0 : ℝ) 1)) :=
        hg_lp.sub (memLp_two_unitIcc_of_continuous (continuous_quantDecode B Λ M δ₀ r₀ R c))
      have he_lev_lp : ∀ r, MemLp (e_lev r) 2 (volume.restrict (Icc (0 : ℝ) 1)) := fun r ↦
        memLp_two_unitIcc_of_continuous <| continuous_sum_range fun k _ ↦
          continuous_const.mul (continuous_schauderTent r k)
      have hdyad_cont : Continuous (dyadicInterp g R) := by
        rw [funext (dyadicInterp_eq_sum g R)]
        exact (by fun_prop : Continuous fun u ↦ (1 - u) * g 0 + u * g 1).add
          (continuous_sum_range fun r _ ↦ continuous_sum_range fun k _ ↦
            continuous_const.mul (continuous_schauderTent r k))
      have he_base_lp : MemLp e_base 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
        (hg_lp.sub (memLp_two_unitIcc_of_continuous hdyad_cont)).add
          (memLp_two_unitIcc_of_continuous (by fun_prop))
      have hsum_lp := memLp_sum_range R (f := e_lev) fun r _ ↦ he_lev_lp r
      have hLP_eq : hdiff_lp.toLp (fun u ↦ g u - quantDecode B Λ M δ₀ r₀ R c u) =
          he_base_lp.toLp e_base + ∑ r ∈ Finset.range R, (he_lev_lp r).toLp (e_lev r) := by
        have h1 : hdiff_lp.toLp (fun u ↦ g u - quantDecode B Λ M δ₀ r₀ R c u) =
            (he_base_lp.add hsum_lp).toLp (e_base + fun u ↦ ∑ r ∈ Finset.range R, e_lev r u) := by
          rw [MemLp.toLp_eq_toLp_iff]; refine Filter.Eventually.of_forall fun u ↦ ?_
          simp only [Pi.add_apply, e_base, e_lev, quantDecode, dyadicInterp_eq_sum]
          have hsub : (∑ r ∈ Finset.range R, ∑ k ∈ Finset.range (2 ^ r),
                tentCoeff g r k * schauderTent r k u) -
              (∑ r ∈ Finset.range R, ∑ k ∈ Finset.range (2 ^ r),
                quantStep Λ M r₀ r * ((c.2.getD r []).getD k 0 : ℝ) * schauderTent r k u) =
              ∑ r ∈ Finset.range R, ∑ k ∈ Finset.range (2 ^ r),
                (tentCoeff g r k - quantStep Λ M r₀ r * ((c.2.getD r []).getD k 0 : ℝ)) *
                  schauderTent r k u := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
          linarith
        rw [h1, MemLp.toLp_add he_base_lp hsum_lp, toLp_sum_range R he_lev_lp hsum_lp]
      have hnorm_base : ‖he_base_lp.toLp e_base‖ ≤ η / 2 := by
        refine norm_toLp_le_of_forall_abs_le he_base_lp (by positivity) fun u hu ↦ ?_
        have htr : |g u - dyadicInterp g R u| ≤ η / 4 :=
          (abs_sub_dyadicInterp_le hΛ_pos.le hgΛ R hu).trans <| by
            rw [show (2 : ℝ) ^ R = 4 * M ^ 2 by
                dsimp [R, M]; rw [pow_add, pow_succ, pow_succ]; ring,
              show Λ / (4 * M ^ 2) = (Λ / M ^ 2) / 4 by ring]; gcongr
        have hend : |(1 - u) * (g 0 - (-B + (c.1.1 : ℝ) * δ₀)) +
            u * (g 1 - (-B + (c.1.2 : ℝ) * δ₀))| ≤ η / 4 := by
          calc _ ≤ |(1 - u) * (g 0 - (-B + (c.1.1 : ℝ) * δ₀))| +
                |u * (g 1 - (-B + (c.1.2 : ℝ) * δ₀))| := abs_add_le _ _
            _ = (1 - u) * |g 0 - (-B + (c.1.1 : ℝ) * δ₀)| +
                u * |g 1 - (-B + (c.1.2 : ℝ) * δ₀)| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hu.2), abs_of_nonneg hu.1]
            _ ≤ (1 - u) * δ₀ + u * δ₀ :=
                add_le_add (mul_le_mul_of_nonneg_left herr0 (sub_nonneg.mpr hu.2))
                  (mul_le_mul_of_nonneg_left herr1 hu.1)
            _ = η / 4 := by dsimp [δ₀]; ring
        exact (abs_add_le _ _).trans (by linarith)
      have hnorm_tot : ‖hdiff_lp.toLp (fun u ↦ g u - quantDecode B Λ M δ₀ r₀ R c u)‖ ≤ η := by
        rw [hLP_eq]
        exact (norm_add_le _ _).trans ((add_le_add hnorm_base
          ((norm_sum_le _ _).trans (hlev_sum he_lev_lp))).trans_eq (by ring))
      exact (norm_toLp_le_iff_setIntegral_sq_le hdiff_lp hη.le).mp hnorm_tot

end LipschitzQuantization

/-! ### Dyadic Boundary Shell Assembly and Bronshtein–Dryanov Metric Entropy Bound -/

section ShellAssembly

private lemma affinePullback_props {f : ℝ → ℝ} {B a b : ℝ}
    (hf : ConcaveOn ℝ (Icc (0 : ℝ) 1) f) (hB : ∀ z ∈ Icc (0 : ℝ) 1, |f z| ≤ B)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun u ↦ f ((b - a) * u + a)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, |f ((b - a) * u + a)| ≤ B) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        |f ((b - a) * x + a) - f ((b - a) * y + a)| ≤
          ((2 * B / min a (1 - b)) * (b - a)) * |x - y|) := by
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hm_ab : ∀ u ∈ Icc (0 : ℝ) 1, (b - a) * u + a ∈ Icc a b := fun _ hu ↦
    ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hm_01 : ∀ u ∈ Icc (0 : ℝ) 1, (b - a) * u + a ∈ Icc (0 : ℝ) 1 := fun u hu ↦
    ⟨ha.le.trans (hm_ab u hu).1, (hm_ab u hu).2.trans hb.le⟩
  refine ⟨⟨convex_Icc 0 1, fun u hu v hv s t hs ht hst ↦ ?_⟩,
    fun u hu ↦ hB _ (hm_01 u hu), fun x hx y hy ↦ ?_⟩
  · simp only [smul_eq_mul]
    rw [show (b - a) * (s * u + t * v) + a = s * ((b - a) * u + a) + t * ((b - a) * v + a) by
      calc (b - a) * (s * u + t * v) + a = (b - a) * (s * u + t * v) + (s + t) * a := by
            rw [hst, one_mul]
        _ = s * ((b - a) * u + a) + t * ((b - a) * v + a) := by ring]
    exact hf.2 (hm_01 u hu) (hm_01 v hv) hs ht hst
  · exact (abs_sub_le_of_concaveOn_Icc hf hB ha hb (hm_ab x hx) (hm_ab y hy)).trans_eq <| by
      rw [show ((b - a) * x + a) - ((b - a) * y + a) = (b - a) * (x - y) by ring,
        abs_mul, abs_of_nonneg hba, mul_assoc]

private lemma intervalIntegral_shell_sq_le {f ψ : ℝ → ℝ} {a b η : ℝ} (hab : a < b)
    (hψ : ∫ u in Icc (0 : ℝ) 1, (f ((b - a) * u + a) - ψ u) ^ 2 ≤ η ^ 2) :
    ∫ x in a..b, (f x - ψ ((x - a) / (b - a))) ^ 2 ≤ (b - a) * η ^ 2 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hcomp := intervalIntegral.smul_integral_comp_mul_add
    (f := fun x ↦ (f x - ψ ((x - a) / (b - a))) ^ 2) (a := (0 : ℝ)) (b := 1) (c := b - a) (d := a)
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at hcomp
  rw [← hcomp, intervalIntegral.integral_of_le zero_le_one]
  have hcongr : ∫ u in Ioc (0 : ℝ) 1,
      (f ((b - a) * u + a) - ψ (((b - a) * u + a - a) / (b - a))) ^ 2 =
      ∫ u in Icc (0 : ℝ) 1, (f ((b - a) * u + a) - ψ u) ^ 2 := by
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc]
    exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by
      rw [show ((b - a) * u + a - a) / (b - a) = u by field_simp; ring]
  rw [hcongr]
  exact mul_le_mul_of_nonneg_left hψ hba.le

private lemma halfIntegral_split {H : ℝ → ℝ} (hH : IntegrableOn H (Icc (0 : ℝ) 1))
    {K : ℕ} (hK : 1 ≤ K) :
    ∫ x in (0 : ℝ)..(1 / 2), H x = (∫ x in (0 : ℝ)..((1 / 2 : ℝ) ^ (K + 1)), H x) +
      ∑ k ∈ Finset.range K, ∫ x in ((1 / 2 : ℝ) ^ (k + 2))..((1 / 2 : ℝ) ^ (k + 1)), H x := by
  have hint : ∀ {p q : ℝ}, 0 ≤ p → p ≤ q → q ≤ 1 → IntervalIntegrable H volume p q :=
    fun hp0 hpq hq1 ↦
      (hH.mono_set (by rw [uIcc_of_le hpq]; exact Icc_subset_Icc hp0 hq1)).intervalIntegrable
  have hhalf_pow : ∀ m ≥ 1, (1 / 2 : ℝ) ^ m ≤ 1 / 2 := fun m hm ↦ by
    simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hm
  set aL : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) ^ (K + 1 - j)
  have haL_int : ∀ j < K, IntervalIntegrable H volume (aL j) (aL (j + 1)) := fun j hj ↦
    hint (by positivity) (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
      ((hhalf_pow (K + 1 - (j + 1)) (by omega)).trans (by norm_num))
  have hadj := intervalIntegral.sum_integral_adjacent_intervals haL_int
  dsimp [aL] at hadj; rw [Nat.add_sub_cancel_left, pow_one] at hadj
  have hsumL : ∑ k ∈ Finset.range K, ∫ x in ((1 / 2 : ℝ) ^ (k + 2))..((1 / 2 : ℝ) ^ (k + 1)), H x =
      ∫ x in ((1 / 2 : ℝ) ^ (K + 1))..(1 / 2), H x := by
    rw [← hadj, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt := Finset.mem_range.mp hj
    rw [show K - 1 - j + 2 = K + 1 - j by omega, show K - 1 - j + 1 = K + 1 - (j + 1) by omega]
  have hδ_le : (1 / 2 : ℝ) ^ (K + 1) ≤ 1 / 2 := hhalf_pow (K + 1) (by omega)
  rw [hsumL, intervalIntegral.integral_add_adjacent_intervals
    (hint le_rfl (by positivity) (by linarith)) (hint (by positivity) hδ_le (by norm_num))]

private abbrev QuantCode : Type := (ℕ × ℕ) × List (List ℕ)

private def halfDecode (K : ℕ) (dec : ℕ → QuantCode → ℝ → ℝ) (C : List QuantCode) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, (Ioc ((1 / 2 : ℝ) ^ (k + 2)) ((1 / 2 : ℝ) ^ (k + 1))).indicator
    (fun y ↦ dec k (C.getD k ((0, 0), []))
      ((y - (1 / 2 : ℝ) ^ (k + 2)) / (1 / 2 : ℝ) ^ (k + 2))) x

private lemma memLp_halfDecode (K : ℕ) {dec : ℕ → QuantCode → ℝ → ℝ}
    (hdec : ∀ k c, Continuous (dec k c)) (C : List QuantCode) (rev : Bool) :
    MemLp (fun x ↦ halfDecode K dec C (if rev then 1 - x else x)) 2
      (volume.restrict (Icc (0 : ℝ) 1)) := by
  simp only [halfDecode]
  refine memLp_sum_range K fun k _ ↦ ?_
  have hc : Continuous fun y ↦ dec k (C.getD k ((0, 0), []))
      ((y - (1 / 2 : ℝ) ^ (k + 2)) / (1 / 2 : ℝ) ^ (k + 2)) := (hdec k _).comp (by fun_prop)
  cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact (memLp_two_unitIcc_of_continuous hc).indicator measurableSet_Ioc.nullMeasurableSet
  · have hpre : (fun x ↦ (Ioc ((1 / 2 : ℝ) ^ (k + 2)) ((1 / 2 : ℝ) ^ (k + 1))).indicator
        (fun y ↦ dec k (C.getD k ((0, 0), []))
          ((y - (1 / 2 : ℝ) ^ (k + 2)) / (1 / 2 : ℝ) ^ (k + 2))) (1 - x)) =
        ((fun x : ℝ ↦ 1 - x) ⁻¹' Ioc ((1 / 2 : ℝ) ^ (k + 2)) ((1 / 2 : ℝ) ^ (k + 1))).indicator
          (fun x ↦ dec k (C.getD k ((0, 0), []))
            (((1 - x) - (1 / 2 : ℝ) ^ (k + 2)) / (1 / 2 : ℝ) ^ (k + 2))) := rfl
    rw [hpre]
    exact (memLp_two_unitIcc_of_continuous (hc.comp (by fun_prop))).indicator
      (measurableSet_Ioc.preimage (by fun_prop)).nullMeasurableSet

private lemma halfDecode_eval (K : ℕ) (dec : ℕ → QuantCode → ℝ → ℝ) (C : List QuantCode) :
    (∀ x ≤ (1 / 2 : ℝ) ^ (K + 1), halfDecode K dec C x = 0) ∧
      (∀ x > 1 / 2, halfDecode K dec C x = 0) ∧
      (∀ k₀ < K, ∀ x ∈ Ioc ((1 / 2 : ℝ) ^ (k₀ + 2)) ((1 / 2 : ℝ) ^ (k₀ + 1)),
        halfDecode K dec C x = dec k₀ (C.getD k₀ ((0, 0), []))
          ((x - (1 / 2 : ℝ) ^ (k₀ + 2)) / (1 / 2 : ℝ) ^ (k₀ + 2))) := by
  have hpow_le : ∀ {a b : ℕ}, a ≤ b → (1 / 2 : ℝ) ^ b ≤ (1 / 2 : ℝ) ^ a :=
    fun hab ↦ pow_le_pow_of_le_one (by norm_num) (by norm_num) hab
  refine ⟨fun x hx ↦ Finset.sum_eq_zero fun k hk ↦ ?_,
    fun x hx ↦ Finset.sum_eq_zero fun k _ ↦ ?_, fun k₀ hk₀ x hx ↦ ?_⟩
  · have hk_lt := Finset.mem_range.mp hk
    exact indicator_of_notMem (fun h : x ∈ Ioc _ _ ↦
      not_lt_of_ge (hx.trans (hpow_le (by omega))) h.1) _
  · exact indicator_of_notMem (fun h : x ∈ Ioc _ _ ↦
      not_lt_of_ge (h.2.trans ((hpow_le (by omega : 1 ≤ k + 1)).trans_eq (pow_one _))) hx) _
  · unfold halfDecode
    rw [Finset.sum_eq_single k₀ (fun k _ hne ↦ ?_)
      (fun hm ↦ absurd (Finset.mem_range.mpr hk₀) hm), indicator_of_mem hx]
    refine indicator_of_notMem (fun h : x ∈ Ioc _ _ ↦ ?_) _
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hx.2, h.1, hpow_le (by omega : k + 2 ≤ k₀ + 1)]
    · linarith [hx.1, h.2, hpow_le (by omega : k₀ + 2 ≤ k + 1)]

private lemma exists_halfDecode_approx {B ε' : ℝ} {K : ℕ} (hK_ge1 : 1 ≤ K)
    (hcap_bound : B ^ 2 * (1 / 2 : ℝ) ^ (K + 1) ≤ ε' ^ 2 / 4)
    {shellCodes : ℕ → Finset QuantCode} {shellDec : ℕ → QuantCode → ℝ → ℝ}
    (hcont : ∀ k c, Continuous (shellDec k c))
    (hcov_sc : ∀ k (g : ℝ → ℝ), ConcaveOn ℝ (Icc (0 : ℝ) 1) g →
      (∀ u ∈ Icc (0 : ℝ) 1, |g u| ≤ B) →
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |g x - g y| ≤ 2 * B * |x - y|) →
      ∃ c ∈ shellCodes k,
        ∫ u in Icc (0 : ℝ) 1, (g u - shellDec k c u) ^ 2 ≤ ((ε' / 8) * (81 / 64 : ℝ) ^ k) ^ 2)
    {f : ℝ → ℝ} (hf_conc : ConcaveOn ℝ (Icc (0 : ℝ) 1) f)
    (hf_bdd : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ B) :
    ∃ c ∈ listProdRange shellCodes K,
      ∫ x in (0 : ℝ)..(1 / 2), (f x - halfDecode K shellDec c x) ^ 2 ≤ ε' ^ 2 / 2 := by
  set η : ℕ → ℝ := fun k ↦ (ε' / 8) * (81 / 64 : ℝ) ^ k
  have hex : ∀ k, ∃ ck ∈ shellCodes k,
      ∫ x in ((1 / 2 : ℝ) ^ (k + 2))..((1 / 2 : ℝ) ^ (k + 1)),
        (f x - shellDec k ck ((x - (1 / 2 : ℝ) ^ (k + 2)) / (1 / 2 : ℝ) ^ (k + 2))) ^ 2 ≤
          (1 / 2 : ℝ) ^ (k + 2) * η k ^ 2 := fun k ↦ by
    set a := (1 / 2 : ℝ) ^ (k + 2); set b := (1 / 2 : ℝ) ^ (k + 1)
    have hlen : b - a = a := by dsimp [a, b]; rw [pow_succ]; ring
    have hb : b ≤ 1 / 2 :=
      (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        (by omega : 1 ≤ k + 1)).trans_eq (pow_one _)
    have hab : a < b := by linarith [show 0 < a by positivity]
    obtain ⟨hgc, hgb, hgl⟩ :=
      affinePullback_props hf_conc hf_bdd (by positivity) hab.le (by linarith)
    have h2B : (2 * B / min a (1 - b)) * (b - a) = 2 * B := by
      rw [min_eq_left (by linarith), hlen, div_mul_cancel₀ _ (by positivity)]
    rw [h2B] at hgl
    obtain ⟨ck, hck_m, hck_i⟩ := hcov_sc k _ hgc hgb hgl
    exact ⟨ck, hck_m, by simpa only [hlen] using intervalIntegral_shell_sq_le hab hck_i⟩
  choose ck hck_mem hck_err using hex
  set c := toRangeList ck K
  refine ⟨c, toRangeList_mem_listProdRange K _ _ fun k _ ↦ hck_mem k, ?_⟩
  obtain ⟨hz, _, hs⟩ := halfDecode_eval K shellDec c
  have hH_int : IntegrableOn (fun x ↦ (f x - halfDecode K shellDec c x) ^ 2) (Icc (0 : ℝ) 1) :=
    ((memLp_two_restrict_Icc_of_concaveOn hf_conc hf_bdd).sub
      (memLp_halfDecode K hcont c false)).integrable_sq
  have hδ1 : (1 / 2 : ℝ) ^ (K + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hcap : ∫ x in (0 : ℝ)..((1 / 2 : ℝ) ^ (K + 1)),
      (f x - halfDecode K shellDec c x) ^ 2 ≤ B ^ 2 * (1 / 2 : ℝ) ^ (K + 1) := by
    rw [intervalIntegral.integral_of_le (by positivity)]
    have hc_int : IntegrableOn (fun _ : ℝ ↦ B ^ 2) (Ioc 0 ((1 / 2 : ℝ) ^ (K + 1))) :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    refine (setIntegral_mono_on
      (hH_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl hδ1))) hc_int
      measurableSet_Ioc fun x hx ↦ ?_).trans_eq ?_
    · rw [hz x hx.2, sub_zero, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hf_bdd x ⟨hx.1.le, hx.2.trans hδ1⟩) 2
    · rw [setIntegral_const, Real.volume_real_Ioc_of_le (by positivity), sub_zero,
        smul_eq_mul, mul_comm]
  have hshells : ∑ k ∈ Finset.range K,
      ∫ x in ((1 / 2 : ℝ) ^ (k + 2))..((1 / 2 : ℝ) ^ (k + 1)),
        (f x - halfDecode K shellDec c x) ^ 2 ≤ ε' ^ 2 / 4 := by
    have hterm : ∀ k ∈ Finset.range K,
        ∫ x in ((1 / 2 : ℝ) ^ (k + 2))..((1 / 2 : ℝ) ^ (k + 1)),
          (f x - halfDecode K shellDec c x) ^ 2 ≤
          (ε' ^ 2 / 256) * (6561 / 8192 : ℝ) ^ k := fun k hk ↦ by
      have hk_lt := Finset.mem_range.mp hk
      have hab : (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ (k + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have heq : ∫ x in ((1 / 2 : ℝ) ^ (k + 2))..((1 / 2 : ℝ) ^ (k + 1)),
          (f x - halfDecode K shellDec c x) ^ 2 =
          ∫ x in ((1 / 2 : ℝ) ^ (k + 2))..((1 / 2 : ℝ) ^ (k + 1)),
            (f x - shellDec k (ck k)
              ((x - (1 / 2 : ℝ) ^ (k + 2)) / (1 / 2 : ℝ) ^ (k + 2))) ^ 2 := by
        rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
        refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
        rw [hs k hk_lt x hx, getD_toRangeList ((0, 0), []) K ck k hk_lt]
      rw [heq]; refine (hck_err k).trans_eq ?_
      have hp : (1 / 2 : ℝ) ^ k * ((81 / 64 : ℝ) ^ k) ^ 2 = (6561 / 8192 : ℝ) ^ k := by
        rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]; norm_num
      dsimp [η]; rw [show (1 / 2 : ℝ) ^ (k + 2) * ((ε' / 8) * (81 / 64 : ℝ) ^ k) ^ 2 =
        (ε' ^ 2 / 256) * ((1 / 2 : ℝ) ^ k * ((81 / 64 : ℝ) ^ k) ^ 2) by
          rw [pow_succ, pow_succ]; ring, hp]
    exact (sum_mul_pow_le (by positivity) (by norm_num) (by norm_num) hterm).trans
      (by nlinarith [sq_nonneg ε'])
  rw [halfIntegral_split hH_int hK_ge1]; linarith

/-- **Bronshtein–Dryanov $L_2([0, 1])$ metric entropy upper bound for bounded concave functions.**
There exists an absolute constant `C > 0` such that for every uniform bound `B > 0` and every
radius `ε > 0`, the internal $L_2([0, 1])$ covering number of `boundedConcaveL2 B` is finite and
its natural logarithm is bounded by `C * √(B / ε)`. -/
theorem exists_log_coveringNumber_boundedConcaveL2_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (B ε : ℝ), 0 < B → (hε : 0 < ε) →
      ∃ _hfin : Metric.coveringNumber ⟨ε, hε.le⟩ (boundedConcaveL2 B) < ⊤,
        Real.log ((Metric.coveringNumber ⟨ε, hε.le⟩ (boundedConcaveL2 B)).toNat : ℝ) ≤
          C * √(B / ε) := by
  refine ⟨400000, by norm_num, fun B ε hB hε ↦ ?_⟩
  set ε' := ε / 2; have hε'_pos : 0 < ε' := by positivity
  set K := ⌈2 * (B / ε') ^ 2⌉₊
  have hK_ge1 : 1 ≤ K := Nat.ceil_pos.mpr (by positivity)
  have h2K : 2 * (B / ε') ^ 2 ≤ (2 : ℝ) ^ K :=
    (Nat.le_ceil _).trans (by exact_mod_cast K.lt_two_pow_self.le)
  have hcap_bound : B ^ 2 * (1 / 2 : ℝ) ^ (K + 1) ≤ ε' ^ 2 / 4 := by
    rw [show B ^ 2 * (1 / 2 : ℝ) ^ (K + 1) = (2 * (B / ε') ^ 2 / (2 : ℝ) ^ K) * (ε' ^ 2 / 4) by
      rw [pow_succ, one_div_pow]; field_simp; ring]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr h2K)
  set η : ℕ → ℝ := fun k ↦ (ε' / 8) * (81 / 64 : ℝ) ^ k
  choose shellCodes shellDec hne hcont hlog_sc hcov_sc using fun k ↦
    exists_quantCode_cover_concave_lipschitz hB (by positivity : 0 ≤ 2 * B)
      (show 0 < η k by dsimp [η]; positivity)
  set halfCodes := listProdRange shellCodes K
  have hhalf_ne : halfCodes.Nonempty := listProdRange_nonempty K _ fun k _ ↦ hne k
  set allCodes := halfCodes ×ˢ halfCodes
  have hfull_lp : ∀ P : List QuantCode × List QuantCode,
      MemLp (fun x ↦ halfDecode K shellDec P.1 x + halfDecode K shellDec P.2 (1 - x)) 2
        (volume.restrict (Icc (0 : ℝ) 1)) := fun P ↦
    (memLp_halfDecode K hcont P.1 false).add (memLp_halfDecode K hcont P.2 true)
  set decodeLp : List QuantCode × List QuantCode → Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
    fun P ↦ (hfull_lp P).toLp
      (fun x ↦ halfDecode K shellDec P.1 x + halfDecode K shellDec P.2 (1 - x))
  have hcover_ext : ∀ F ∈ boundedConcaveL2 B, ∃ P ∈ allCodes, dist F (decodeLp P) ≤ ε' := by
    rintro _ ⟨f, hf_conc, hf_bdd, hf_lp, rfl⟩
    obtain ⟨cL, hcL_m, hcL_e⟩ :=
      exists_halfDecode_approx hK_ge1 hcap_bound hcont hcov_sc hf_conc hf_bdd
    have hf_rev_conc : ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun y ↦ f (1 - y)) := by
      refine ⟨convex_Icc 0 1, fun u hu v hv s t hs ht hst ↦ ?_⟩
      simp only [smul_eq_mul]
      rw [show 1 - (s * u + t * v) = s * (1 - u) + t * (1 - v) by
        calc 1 - (s * u + t * v) = (s + t) - (s * u + t * v) := by rw [hst]
          _ = s * (1 - u) + t * (1 - v) := by ring]
      exact hf_conc.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩
        ⟨by linarith [hv.2], by linarith [hv.1]⟩ hs ht hst
    obtain ⟨cR, hcR_m, hcR_e⟩ := exists_halfDecode_approx hK_ge1 hcap_bound hcont hcov_sc
      hf_rev_conc (fun y hy ↦ hf_bdd (1 - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩)
    refine ⟨(cL, cR), Finset.mem_product.mpr ⟨hcL_m, hcR_m⟩, ?_⟩
    set G : ℝ → ℝ := fun x ↦ halfDecode K shellDec cL x + halfDecode K shellDec cR (1 - x)
    have hH_int : IntegrableOn (fun x ↦ (f x - G x) ^ 2) (Icc (0 : ℝ) 1) :=
      (hf_lp.sub (hfull_lp (cL, cR))).integrable_sq
    have hleft_eq : ∫ x in (0 : ℝ)..(1 / 2), (f x - G x) ^ 2 =
        ∫ x in (0 : ℝ)..(1 / 2), (f x - halfDecode K shellDec cL x) ^ 2 := by
      rw [intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_of_le (by norm_num),
        ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      dsimp [G]; rw [(halfDecode_eval K shellDec cR).2.1 (1 - x) (by linarith [hx.2]), add_zero]
    have hright_eq : ∫ x in (1 / 2 : ℝ)..1, (f x - G x) ^ 2 =
        ∫ y in (0 : ℝ)..(1 / 2), (f (1 - y) - halfDecode K shellDec cR y) ^ 2 := by
      have h1 : ∫ x in (1 / 2 : ℝ)..1, (f x - G x) ^ 2 =
          ∫ x in (1 / 2 : ℝ)..1, (f (1 - (1 - x)) - halfDecode K shellDec cR (1 - x)) ^ 2 := by
        rw [intervalIntegral.integral_of_le (by norm_num),
          intervalIntegral.integral_of_le (by norm_num)]
        refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
        dsimp [G]; rw [(halfDecode_eval K shellDec cL).2.1 x hx.1, zero_add, sub_sub_cancel]
      rw [h1, intervalIntegral.integral_comp_sub_left
        (fun y ↦ (f (1 - y) - halfDecode K shellDec cR y) ^ 2) 1]; norm_num
    have htot_sq : dist (hf_lp.toLp f) (decodeLp (cL, cR)) ^ 2 ≤ ε' ^ 2 := by
      have hi1 : IntervalIntegrable (fun x ↦ (f x - G x) ^ 2) volume 0 (1 / 2) :=
        (hH_int.mono_set (by
          rw [uIcc_of_le (by norm_num)]
          exact Icc_subset_Icc le_rfl (by norm_num))).intervalIntegrable
      have hi2 : IntervalIntegrable (fun x ↦ (f x - G x) ^ 2) volume (1 / 2) 1 :=
        (hH_int.mono_set (by
          rw [uIcc_of_le (by norm_num)]
          exact Icc_subset_Icc (by norm_num) le_rfl)).intervalIntegrable
      rw [dist_toLp_sq_eq_setIntegral hf_lp (hfull_lp (cL, cR)),
        ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le zero_le_one,
        ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hleft_eq, hright_eq]
      linarith
    exact (sq_le_sq₀ dist_nonneg hε'_pos.le).mp htot_sq
  let r_half : ℝ≥0 := ⟨ε', hε'_pos.le⟩
  have hr2 : 2 * r_half = ⟨ε, hε.le⟩ := by apply Nonneg.ext; change (2 : ℝ) * (ε / 2) = ε; ring
  have his_cov : Metric.IsCover r_half (boundedConcaveL2 B)
      (decodeLp '' (allCodes : Set (List QuantCode × List QuantCode))) := fun F hF ↦ by
    obtain ⟨P, hP, hdist⟩ := hcover_ext F hF
    refine ⟨decodeLp P, ⟨P, hP, rfl⟩, ?_⟩
    change edist F (decodeLp P) ≤ (r_half : ℝ≥0∞)
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hdist
  have hcov_le : Metric.coveringNumber ⟨ε, hε.le⟩ (boundedConcaveL2 B) ≤ (allCodes.card : ℕ∞) :=
    calc Metric.coveringNumber ⟨ε, hε.le⟩ (boundedConcaveL2 B)
        = Metric.coveringNumber (2 * r_half) (boundedConcaveL2 B) := by rw [hr2]
      _ ≤ Metric.externalCoveringNumber r_half (boundedConcaveL2 B) :=
          Metric.coveringNumber_two_mul_le_externalCoveringNumber _ _
      _ ≤ (decodeLp '' (allCodes : Set (List QuantCode × List QuantCode))).encard :=
          his_cov.externalCoveringNumber_le_encard
      _ ≤ (allCodes : Set (List QuantCode × List QuantCode)).encard := Set.encard_image_le _ _
      _ = (allCodes.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard allCodes
  have hfin : Metric.coveringNumber ⟨ε, hε.le⟩ (boundedConcaveL2 B) < ⊤ :=
    hcov_le.trans_lt (ENat.natCast_lt_top _)
  refine ⟨hfin, ?_⟩
  have hpos_cov : 0 < Metric.coveringNumber ⟨ε, hε.le⟩ (boundedConcaveL2 B) :=
    Metric.coveringNumber_pos_iff.mpr ⟨0, zero_mem_boundedConcaveL2 hB.le⟩
  have htonat_pos : 0 < ((Metric.coveringNumber ⟨ε, hε.le⟩ (boundedConcaveL2 B)).toNat : ℝ) := by
    exact_mod_cast ENat.toNat_pos hpos_cov.ne' hfin.ne
  have htonat_le : ((Metric.coveringNumber ⟨ε, hε.le⟩ (boundedConcaveL2 B)).toNat : ℝ) ≤
      (allCodes.card : ℝ) := by exact_mod_cast ENat.toNat_le_of_le_natCast hcov_le
  have hhc_pos : 0 < (halfCodes.card : ℝ) := by exact_mod_cast hhalf_ne.card_pos
  have hsc_ne : ∀ k ∈ Finset.range K, ((shellCodes k).card : ℝ) ≠ 0 := fun k _ ↦ by
    exact_mod_cast (hne k).card_pos.ne'
  have hhc_le : (halfCodes.card : ℝ) ≤ ∏ k ∈ Finset.range K, ((shellCodes k).card : ℝ) := by
    exact_mod_cast card_listProdRange_le K shellCodes
  have hlog_half : Real.log (halfCodes.card : ℝ) ≤ (21000 * √(B / ε)) * (1 - (8 / 9 : ℝ))⁻¹ := by
    refine (Real.log_le_log hhc_pos hhc_le).trans ?_
    rw [Real.log_prod hsc_ne]
    refine sum_mul_pow_le (by positivity) (by norm_num) (by norm_num) fun k _ ↦ (hlog_sc k).trans ?_
    have hratio : (B + 2 * B) / η k = 48 * (B / ε) * ((8 / 9 : ℝ) ^ k) ^ 2 := by
      dsimp [η, ε']
      have hinv : ((81 / 64 : ℝ) ^ k)⁻¹ = ((8 / 9 : ℝ) ^ k) ^ 2 := by
        rw [← inv_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
      rw [div_mul_eq_div_div, div_eq_mul_inv _ ((81 / 64 : ℝ) ^ k), hinv]; ring
    have h48 : √(48 : ℝ) ≤ 7 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7)]; exact Real.sqrt_le_sqrt (by norm_num)
    have hsqrt_le : √((B + 2 * B) / η k) ≤ 7 * √(B / ε) * (8 / 9 : ℝ) ^ k := by
      rw [hratio, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]; gcongr
    linarith
  have hlog_all : Real.log (allCodes.card : ℝ) ≤ 400000 * √(B / ε) := by
    dsimp [allCodes]; rw [Finset.card_product, Nat.cast_mul, Real.log_mul hhc_pos.ne' hhc_pos.ne']
    nlinarith [Real.sqrt_nonneg (B / ε)]
  exact (Real.log_le_log htonat_pos htonat_le).trans hlog_all

end ShellAssembly

/-! ### Concrete Quadratic Separation Witnesses -/

section Separation

private lemma concaveOn_negQuadWitness {B : ℝ} (hB : 0 ≤ B) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun x : ℝ ↦ -B * (2 * x - 1) ^ 2) := by
  refine ⟨convex_Icc 0 1, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have h1 : 2 * (a * x + b * y) - 1 = a * (2 * x - 1) + b * (2 * y - 1) := by linarith
  have h2 : -B * (a * (2 * x - 1) + b * (2 * y - 1)) ^ 2 -
      (a * (-B * (2 * x - 1) ^ 2) + b * (-B * (2 * y - 1) ^ 2)) =
      4 * B * a * b * (x - y) ^ 2 := by
    calc _ = B * (a * 1 * (2 * x - 1) ^ 2 + b * 1 * (2 * y - 1) ^ 2 -
            (a * (2 * x - 1) + b * (2 * y - 1)) ^ 2) := by ring
      _ = B * (a * (a + b) * (2 * x - 1) ^ 2 + b * (a + b) * (2 * y - 1) ^ 2 -
            (a * (2 * x - 1) + b * (2 * y - 1)) ^ 2) := by rw [← hab]
      _ = 4 * B * a * b * (x - y) ^ 2 := by ring
  rw [h1]; linarith [show 0 ≤ 4 * B * a * b * (x - y) ^ 2 by positivity]

private lemma abs_quadWitness_le {B x : ℝ} (hB : 0 ≤ B) (hx : x ∈ Icc (0 : ℝ) 1) :
    |B * (2 * x - 1) ^ 2| ≤ B := by
  have hsq : (2 * x - 1) ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
  rw [abs_of_nonneg (by positivity)]; nlinarith

/-- **Positive and negative quadratic separation witnesses for `boundedConcaveL2`.**
For any `B > 0`, `x ↦ -B * (2 * x - 1) ^ 2` defines a nonzero element of `boundedConcaveL2 B`,
whereas `x ↦ B * (2 * x - 1) ^ 2` is bounded by `B` on `[0, 1]` and belongs to $L_2([0, 1])$ yet
its `toLp` representative does not belong to `boundedConcaveL2 B`. -/
theorem exists_boundedConcaveL2_separation {B : ℝ} (hB : 0 < B) :
    ∃ (hf_conc : MemLp (fun x : ℝ ↦ -B * (2 * x - 1) ^ 2) 2 (volume.restrict (Icc (0 : ℝ) 1)))
      (hf_conv : MemLp (fun x : ℝ ↦ B * (2 * x - 1) ^ 2) 2 (volume.restrict (Icc (0 : ℝ) 1))),
      hf_conc.toLp (fun x : ℝ ↦ -B * (2 * x - 1) ^ 2) ∈ boundedConcaveL2 B ∧
      hf_conc.toLp (fun x : ℝ ↦ -B * (2 * x - 1) ^ 2) ≠ 0 ∧
      (∀ x ∈ Icc (0 : ℝ) 1, |B * (2 * x - 1) ^ 2| ≤ B) ∧
      hf_conv.toLp (fun x : ℝ ↦ B * (2 * x - 1) ^ 2) ∉ boundedConcaveL2 B := by
  have hconc := concaveOn_negQuadWitness hB.le
  have hbdd_conc : ∀ x ∈ Icc (0 : ℝ) 1, |-B * (2 * x - 1) ^ 2| ≤ B := fun x hx ↦ by
    simpa only [neg_mul, abs_neg] using abs_quadWitness_le hB.le hx
  have hbdd_conv : ∀ x ∈ Icc (0 : ℝ) 1, |B * (2 * x - 1) ^ 2| ≤ B :=
    fun _ hx ↦ abs_quadWitness_le hB.le hx
  have hf_conc := memLp_two_restrict_Icc_of_concaveOn hconc hbdd_conc
  have hf_conv := memLp_two_unitIcc_of_continuous
    (by fun_prop : Continuous fun x : ℝ ↦ B * (2 * x - 1) ^ 2)
  refine ⟨hf_conc, hf_conv, toLp_mem_boundedConcaveL2 hconc hbdd_conc hf_conc, ?_, hbdd_conv, ?_⟩
  · intro hzero
    have hae : (fun x : ℝ ↦ -B * (2 * x - 1) ^ 2) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]
      exact (MemLp.toLp_eq_toLp_iff hf_conc MemLp.zero).mp (by simpa using hzero)
    have hval := Measure.eqOn_open_of_ae_eq hae isOpen_Ioo (by fun_prop) continuousOn_const
      (show (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)
    simp only [Pi.zero_apply] at hval; linarith
  · rintro ⟨g, hg_conc, _, hg, hLP⟩
    have hae : (fun x : ℝ ↦ B * (2 * x - 1) ^ 2) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] g := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]
      exact (MemLp.toLp_eq_toLp_iff hf_conv hg).mp hLP
    have heq := Measure.eqOn_open_of_ae_eq hae isOpen_Ioo (by fun_prop)
      (by simpa only [interior_Icc] using hg_conc.continuousOn_interior)
    have hg14 : g (1 / 4) = B / 4 := by
      linarith [(heq (show (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)).symm]
    have hg12 : g (1 / 2) = 0 := by
      linarith [(heq (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)).symm]
    have hg34 : g (3 / 4) = B / 4 := by
      linarith [(heq (show (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)).symm]
    have hmid := midpoint_concave_Icc hg_conc (a := 1 / 4) (b := 3 / 4) (by norm_num) (by norm_num)
    rw [show ((1 / 4 : ℝ) + 3 / 4) / 2 = 1 / 2 by norm_num, hg14, hg34, hg12] at hmid; linarith

end Separation

end MeasureTheory

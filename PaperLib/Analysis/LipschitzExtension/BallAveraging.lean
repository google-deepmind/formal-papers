module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Multiscale Ball-Averaging Kernel on Finite Subsets

This module develops the continuous uniform-ball averaging operator `Metric.ballAvg` on finite
subsets `Sfin` of a pseudometric space `P` with values in a real normed vector space `V` (under
standard Lean axioms):

1. **Finite metric balls and cardinalities**: `Metric.ballFinset` and `Metric.ballCard`, together
   with membership, subset, monotonicity, and triangle-inclusion estimates
   (`Metric.mem_ballFinset`, `Metric.ballFinset_subset`, `Metric.ballFinset_mono`,
   `Metric.ballFinset_sub_subset`, `Metric.ballFinset_subset_add`, `Metric.ballCard_def`,
   `Metric.ballCard_mono`, `Metric.one_le_ballCard_of_mem`, `Metric.ballCard_le_card`).
2. **Interval-averaged ball means**: `Metric.ballAvg`, the local oscillation estimate
   `Metric.norm_ballAvg_sub_le`, and the total-variation kernel telescoping bound
   `Metric.norm_ballAvg_sub_ballAvg_le` bounded by
   `8 * dist x y / (b - a) * log (ballCard Sfin x (b + dist x y) / ballCard Sfin x (a - dist x y))`.

## Main declarations

* `Metric.ballFinset`, `Metric.mem_ballFinset`, `Metric.ballFinset_subset`,
  `Metric.ballFinset_mono`, `Metric.ballFinset_sub_subset`, `Metric.ballFinset_subset_add`.
* `Metric.ballCard`, `Metric.ballCard_def`, `Metric.ballCard_mono`,
  `Metric.one_le_ballCard_of_mem`, `Metric.ballCard_le_card`.
* `Metric.ballAvg`, `Metric.norm_ballAvg_sub_le`, `Metric.norm_ballAvg_sub_ballAvg_le`.

## References

* Konstantin Makarychev, Yury Makarychev, *A Union of Euclidean Metric Spaces is Euclidean*,
  arXiv:1602.08426 (2016) (source licensed under CC BY 4.0).
-/

public section

open Set Finset MeasureTheory intervalIntegral

namespace Metric

/-! ### 1. Private summation and norm helpers -/

section PrivateSumHelpers

private lemma norm_sum_signed_smul_le {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Finset ι} {w : ι → ℝ} {g : ι → V} (B : ℝ)
    (hg : ∀ i ∈ s, w i ≠ 0 → ‖g i‖ ≤ B) :
    ‖∑ i ∈ s, w i • g i‖ ≤ (∑ i ∈ s, |w i|) * B := by
  calc ‖∑ i ∈ s, w i • g i‖
      ≤ ∑ i ∈ s, ‖w i • g i‖ := norm_sum_le _ _
    _ = ∑ i ∈ s, |w i| * ‖g i‖ :=
        Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i ∈ s, |w i| * B := Finset.sum_le_sum fun i hi ↦ by
        by_cases h0 : w i = 0
        · simp [h0]
        · exact mul_le_mul_of_nonneg_left (hg i hi h0) (abs_nonneg _)
    _ = (∑ i ∈ s, |w i|) * B := (Finset.sum_mul _ _ _).symm

private lemma norm_sum_smul_le {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Finset ι} {w : ι → ℝ} {g : ι → V} (B : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hg : ∀ i ∈ s, w i ≠ 0 → ‖g i‖ ≤ B) :
    ‖∑ i ∈ s, w i • g i‖ ≤ (∑ i ∈ s, w i) * B := by
  have heq : ∑ i ∈ s, |w i| = ∑ i ∈ s, w i :=
    Finset.sum_congr rfl fun i hi ↦ abs_of_nonneg (hw i hi)
  exact heq ▸ norm_sum_signed_smul_le B hg

private lemma sum_smul_sub_const {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Finset ι} {a : ι → ℝ} {A : ι → V} (v₀ : V) (ha : ∑ i ∈ s, a i = 1) :
    (∑ i ∈ s, a i • A i) - v₀ = ∑ i ∈ s, a i • (A i - v₀) := by
  have h1 : (∑ i ∈ s, a i) • v₀ = v₀ := by rw [ha, one_smul]
  calc (∑ i ∈ s, a i • A i) - v₀
      = (∑ i ∈ s, a i • A i) - ∑ i ∈ s, a i • v₀ := by rw [← Finset.sum_smul, h1]
    _ = ∑ i ∈ s, a i • (A i - v₀) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm

end PrivateSumHelpers

/-! ### 2. Finite metric balls and cardinalities -/

section BallFinsets

/-- The finite subset of `Sfin` lying within closed ball radius `r` of `x`. -/
noncomputable def ballFinset {P : Type*} [PseudoMetricSpace P]
    (Sfin : Finset P) (x : P) (r : ℝ) : Finset P := by
  classical
  exact Sfin.filter (fun s ↦ dist x s ≤ r)

/-- Membership characterization for `Metric.ballFinset`. -/
@[simp]
theorem mem_ballFinset {P : Type*} [PseudoMetricSpace P]
    {Sfin : Finset P} {x s : P} {r : ℝ} :
    s ∈ ballFinset Sfin x r ↔ s ∈ Sfin ∧ dist x s ≤ r := by
  classical
  simp [ballFinset]

/-- Every ball finset `ballFinset Sfin x r` is a subset of `Sfin`. -/
theorem ballFinset_subset {P : Type*} [PseudoMetricSpace P]
    (Sfin : Finset P) (x : P) (r : ℝ) : ballFinset Sfin x r ⊆ Sfin :=
  fun _ hs ↦ (mem_ballFinset.mp hs).1

/-- Monotonicity of `Metric.ballFinset` in the radius `r`. -/
theorem ballFinset_mono {P : Type*} [PseudoMetricSpace P]
    (Sfin : Finset P) (x : P) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    ballFinset Sfin x r₁ ⊆ ballFinset Sfin x r₂ := fun _ hs ↦
  mem_ballFinset.mpr ⟨(mem_ballFinset.mp hs).1, (mem_ballFinset.mp hs).2.trans h⟩

/-- Triangle inclusion `ballFinset Sfin x (r - δ) ⊆ ballFinset Sfin y r` when `dist x y ≤ δ`. -/
theorem ballFinset_sub_subset {P : Type*} [PseudoMetricSpace P]
    (Sfin : Finset P) {x y : P} {r δ : ℝ} (hxy : dist x y ≤ δ) :
    ballFinset Sfin x (r - δ) ⊆ ballFinset Sfin y r := fun s hs ↦ by
  have hs' := mem_ballFinset.mp hs
  exact mem_ballFinset.mpr ⟨hs'.1, by linarith [dist_triangle y x s, dist_comm y x, hs'.2]⟩

/-- Triangle inclusion `ballFinset Sfin y r ⊆ ballFinset Sfin x (r + δ)` when `dist x y ≤ δ`. -/
theorem ballFinset_subset_add {P : Type*} [PseudoMetricSpace P]
    (Sfin : Finset P) {x y : P} {r δ : ℝ} (hxy : dist x y ≤ δ) :
    ballFinset Sfin y r ⊆ ballFinset Sfin x (r + δ) := fun s hs ↦ by
  have hs' := mem_ballFinset.mp hs
  exact mem_ballFinset.mpr ⟨hs'.1, by linarith [dist_triangle x y s, hs'.2]⟩

/-- The number of points of `Sfin` inside the closed ball of radius `r` around `x`. -/
noncomputable def ballCard {P : Type*} [PseudoMetricSpace P]
    (Sfin : Finset P) (x : P) (r : ℝ) : ℕ :=
  (ballFinset Sfin x r).card

/-- Definitional expansion of `Metric.ballCard`. -/
theorem ballCard_def {P : Type*} [PseudoMetricSpace P]
    (Sfin : Finset P) (x : P) (r : ℝ) :
    ballCard Sfin x r = (ballFinset Sfin x r).card := by rfl

/-- Monotonicity of `Metric.ballCard` in the radius `r`. -/
theorem ballCard_mono {P : Type*} [PseudoMetricSpace P]
    (Sfin : Finset P) (x : P) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    ballCard Sfin x r₁ ≤ ballCard Sfin x r₂ :=
  Finset.card_le_card (ballFinset_mono Sfin x h)

/-- Witnessing a point `s ∈ Sfin` within distance `r` of `x` ensures `1 ≤ ballCard Sfin x r`. -/
theorem one_le_ballCard_of_mem {P : Type*} [PseudoMetricSpace P]
    {Sfin : Finset P} {x s : P} {r : ℝ} (hs : s ∈ Sfin) (hdist : dist x s ≤ r) :
    1 ≤ ballCard Sfin x r :=
  Finset.card_pos.mpr ⟨s, mem_ballFinset.mpr ⟨hs, hdist⟩⟩

/-- Every ball cardinality `ballCard Sfin x r` is bounded above by `Sfin.card`. -/
theorem ballCard_le_card {P : Type*} [PseudoMetricSpace P]
    (Sfin : Finset P) (x : P) (r : ℝ) : ballCard Sfin x r ≤ Sfin.card :=
  Finset.card_le_card (ballFinset_subset Sfin x r)

end BallFinsets

/-! ### 3. Ball-averaging kernels, weights, and telescoping bounds -/

section BallAveragingOperator

private noncomputable def ballKernel {P : Type*} [PseudoMetricSpace P]
    (Sfin : Finset P) (x s : P) (r : ℝ) : ℝ :=
  if dist x s ≤ r then (ballCard Sfin x r : ℝ)⁻¹ else 0

private lemma ballKernel_nonneg {P : Type*} [PseudoMetricSpace P]
    (Sfin : Finset P) (x s : P) (r : ℝ) : 0 ≤ ballKernel Sfin x s r := by
  dsimp only [ballKernel]; split_ifs <;> positivity

private lemma ballKernel_le_one {P : Type*} [PseudoMetricSpace P]
    (Sfin : Finset P) (x s : P) (r : ℝ) : ballKernel Sfin x s r ≤ 1 := by
  dsimp only [ballKernel]; split_ifs
  · rcases Nat.eq_zero_or_pos (ballCard Sfin x r) with h0 | hpos
    · simp [h0]
    · exact inv_le_one_of_one_le₀ (by exact_mod_cast hpos)
  · exact zero_le_one

private lemma measurable_ballKernel {P : Type*} [PseudoMetricSpace P]
    (Sfin : Finset P) (x s : P) : Measurable (ballKernel Sfin x s) :=
  (Monotone.measurable (fun _ _ hr ↦ Nat.cast_le.mpr (ballCard_mono Sfin x hr))).inv.ite
    measurableSet_Ici measurable_const

private lemma intervalIntegrable_ballKernel {P : Type*} [PseudoMetricSpace P]
    (Sfin : Finset P) (x s : P) (a b : ℝ) :
    IntervalIntegrable (ballKernel Sfin x s) volume a b :=
  (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
    (measurable_ballKernel Sfin x s).aestronglyMeasurable
    (Filter.Eventually.of_forall fun r ↦ by
      dsimp only
      rw [Real.norm_of_nonneg (ballKernel_nonneg Sfin x s r)]
      exact ballKernel_le_one Sfin x s r)

private lemma sum_ballKernel_eq_one {P : Type*} [PseudoMetricSpace P]
    {Sfin : Finset P} {x : P} {r : ℝ} (hcard : 1 ≤ ballCard Sfin x r) :
    ∑ s ∈ Sfin, ballKernel Sfin x s r = 1 := by
  classical
  have hpos : (0 : ℝ) < (ballCard Sfin x r : ℝ) := by exact_mod_cast hcard
  have heq : ∀ s ∈ Sfin, ballKernel Sfin x s r =
      if s ∈ ballFinset Sfin x r then (ballCard Sfin x r : ℝ)⁻¹ else 0 := fun s hs ↦ by
    simp [ballKernel, mem_ballFinset, hs]
  rw [Finset.sum_congr rfl heq, Finset.sum_ite_mem,
    Finset.inter_eq_right.mpr (ballFinset_subset Sfin x r), Finset.sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ hpos.ne'

private noncomputable def ballAvgWeight {P : Type*} [PseudoMetricSpace P]
    (Sfin : Finset P) (x : P) (a b : ℝ) (s : P) : ℝ :=
  (b - a)⁻¹ * ∫ r in a..b, ballKernel Sfin x s r

private lemma ballAvgWeight_nonneg {P : Type*} [PseudoMetricSpace P]
    (Sfin : Finset P) (x : P) {a b : ℝ} (hab : a ≤ b) (s : P) :
    0 ≤ ballAvgWeight Sfin x a b s :=
  mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hab))
    (intervalIntegral.integral_nonneg hab fun r _ ↦ ballKernel_nonneg Sfin x s r)

private lemma ballAvgWeight_eq_zero_of_lt {P : Type*} [PseudoMetricSpace P]
    (Sfin : Finset P) (x : P) {a b : ℝ} (hab : a ≤ b) {s : P} (h : b < dist x s) :
    ballAvgWeight Sfin x a b s = 0 := by
  dsimp only [ballAvgWeight]
  have hcongr : ∀ r ∈ Set.uIcc a b, ballKernel Sfin x s r = 0 := fun r hr ↦ by
    rw [Set.uIcc_of_le hab] at hr; simp [ballKernel, (hr.2.trans_lt h).not_ge]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero, mul_zero]

private lemma sum_ballAvgWeight_eq_one {P : Type*} [PseudoMetricSpace P]
    {Sfin : Finset P} {x : P} {a b : ℝ} (hab : a < b) (hcard : 1 ≤ ballCard Sfin x a) :
    ∑ s ∈ Sfin, ballAvgWeight Sfin x a b s = 1 := by
  dsimp only [ballAvgWeight]
  rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum
    (fun s _ ↦ intervalIntegrable_ballKernel Sfin x s a b)]
  have hcongr : ∀ r ∈ Set.uIcc a b, ∑ s ∈ Sfin, ballKernel Sfin x s r = 1 := fun r hr ↦ by
    rw [Set.uIcc_of_le hab.le] at hr
    exact sum_ballKernel_eq_one (hcard.trans (ballCard_mono Sfin x hr.1))
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul,
    mul_one, inv_mul_cancel₀ (sub_pos.mpr hab).ne']

/-- Average of `f : Sfin → V` against uniform ball-averaging weights integrated over `[a, b]`. -/
noncomputable def ballAvg {P V : Type*} [PseudoMetricSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Sfin : Finset P) (f : Sfin → V) (x : P) (a b : ℝ) : V :=
  ∑ s ∈ Sfin.attach, ballAvgWeight Sfin x a b s.val • f s

/-- Pointwise deviation of `Metric.ballAvg` from a reference vector `v₀` when `f` stays within
distance `B` of `v₀` on the ball of radius `b` around `x`. -/
theorem norm_ballAvg_sub_le {P V : Type*} [PseudoMetricSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Sfin : Finset P) (f : Sfin → V) (x : P) {a b : ℝ} (hab : a < b)
    (hcard : 1 ≤ ballCard Sfin x a) (v₀ : V) {B : ℝ}
    (hB : ∀ s : Sfin, dist x s.val ≤ b → ‖f s - v₀‖ ≤ B) :
    ‖ballAvg Sfin f x a b - v₀‖ ≤ B := by
  have hsum_w : ∑ s ∈ Sfin.attach, ballAvgWeight Sfin x a b s.val = 1 := by
    rw [Finset.sum_attach Sfin (ballAvgWeight Sfin x a b)]
    exact sum_ballAvgWeight_eq_one hab hcard
  dsimp only [ballAvg]
  rw [sum_smul_sub_const v₀ hsum_w]
  refine (norm_sum_smul_le B (fun s _ ↦ ballAvgWeight_nonneg Sfin x hab.le s.val)
    fun s _ h0 ↦ hB s ?_).trans_eq (by rw [hsum_w, one_mul])
  by_contra hlt
  exact h0 (ballAvgWeight_eq_zero_of_lt Sfin x hab.le (lt_of_not_ge hlt))

private lemma sum_abs_ballKernel_sub_subset {P : Type*} [DecidableEq P]
    {A U B Sfin : Finset P} (hAU : A ⊆ U) (hUB : U ⊆ B) (hBS : B ⊆ Sfin) (hAne : A.Nonempty) :
    ∑ s ∈ Sfin, |(if s ∈ U then (U.card : ℝ)⁻¹ else 0) -
        (if s ∈ A then (A.card : ℝ)⁻¹ else 0)| ≤
      2 * (Real.log (B.card : ℝ) - Real.log (A.card : ℝ)) := by
  have ha_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hAne.card_pos
  have hAU_card : (A.card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast Finset.card_le_card hAU
  have hUB_card : (U.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast Finset.card_le_card hUB
  have hu_pos : (0 : ℝ) < (U.card : ℝ) := lt_of_lt_of_le ha_pos hAU_card
  have hb_pos : (0 : ℝ) < (B.card : ℝ) := lt_of_lt_of_le hu_pos hUB_card
  let g : P → ℝ := fun s ↦
    |(if s ∈ U then (U.card : ℝ)⁻¹ else 0) - (if s ∈ A then (A.card : ℝ)⁻¹ else 0)|
  have hg_sub : ∑ s ∈ Sfin, g s = ∑ s ∈ U, g s := by
    symm; refine Finset.sum_subset (hUB.trans hBS) fun s _ hsU ↦ ?_
    have hsA : s ∉ A := fun hs ↦ hsU (hAU hs)
    simp [g, hsU, hsA]
  have hsumA : ∑ s ∈ A, g s = 1 - (A.card : ℝ) / (U.card : ℝ) := by
    have hcongr : ∀ s ∈ A, g s = (A.card : ℝ)⁻¹ - (U.card : ℝ)⁻¹ := fun s hsA ↦ by
      simp only [g, hAU hsA, hsA, ↓reduceIte]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (inv_anti₀ ha_pos hAU_card))]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_sub,
      mul_inv_cancel₀ ha_pos.ne', div_eq_mul_inv]
  have hsumUA : ∑ s ∈ U \ A, g s = 1 - (A.card : ℝ) / (U.card : ℝ) := by
    have hcongr : ∀ s ∈ U \ A, g s = (U.card : ℝ)⁻¹ := fun s hs ↦ by
      rw [Finset.mem_sdiff] at hs; simp [g, hs.1, hs.2, abs_of_nonneg]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul,
      Finset.card_sdiff_of_subset hAU, Nat.cast_sub (Finset.card_le_card hAU), sub_mul,
      mul_inv_cancel₀ hu_pos.ne', div_eq_mul_inv]
  have htot : ∑ s ∈ Sfin, g s = 2 * (1 - (A.card : ℝ) / (U.card : ℝ)) := by
    rw [hg_sub, ← Finset.sum_sdiff hAU, hsumUA, hsumA]; ring
  have hmono : 1 - (A.card : ℝ) / (U.card : ℝ) ≤ 1 - (A.card : ℝ) / (B.card : ℝ) := by
    linarith [div_le_div_of_nonneg_left ha_pos.le hu_pos hUB_card]
  have hlog :
      1 - (A.card : ℝ) / (B.card : ℝ) ≤ Real.log (B.card : ℝ) - Real.log (A.card : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos ha_pos hb_pos)
    rw [Real.log_div ha_pos.ne' hb_pos.ne'] at h1; linarith
  linarith

private lemma sum_abs_ballKernel_sub_le {P : Type*} [PseudoMetricSpace P]
    {Sfin : Finset P} {x y : P} {r : ℝ} (hcard : 1 ≤ ballCard Sfin x (r - dist x y)) :
    ∑ s ∈ Sfin, |ballKernel Sfin x s r - ballKernel Sfin y s r| ≤
      4 * (Real.log (ballCard Sfin x (r + dist x y) : ℝ) -
        Real.log (ballCard Sfin x (r - dist x y) : ℝ)) := by
  classical
  set δ : ℝ := dist x y
  set A : Finset P := ballFinset Sfin x (r - δ)
  set B : Finset P := ballFinset Sfin x (r + δ)
  set Ux : Finset P := ballFinset Sfin x r
  set Uy : Finset P := ballFinset Sfin y r
  have hAne : A.Nonempty := Finset.card_pos.mp hcard
  let kA : P → ℝ := fun s ↦ if s ∈ A then (A.card : ℝ)⁻¹ else 0
  have hx_eq : ∀ s ∈ Sfin, ballKernel Sfin x s r = if s ∈ Ux then (Ux.card : ℝ)⁻¹ else 0 :=
    fun s hs ↦ by simp [ballKernel, Ux, ballCard, mem_ballFinset, hs]
  have hy_eq : ∀ s ∈ Sfin, ballKernel Sfin y s r = if s ∈ Uy then (Uy.card : ℝ)⁻¹ else 0 :=
    fun s hs ↦ by simp [ballKernel, Uy, ballCard, mem_ballFinset, hs]
  have hpt : ∀ s ∈ Sfin, |ballKernel Sfin x s r - ballKernel Sfin y s r| ≤
      |(if s ∈ Ux then (Ux.card : ℝ)⁻¹ else 0) - kA s| +
        |(if s ∈ Uy then (Uy.card : ℝ)⁻¹ else 0) - kA s| := fun s hs ↦ by
    rw [hx_eq s hs, hy_eq s hs]
    calc |(if s ∈ Ux then (Ux.card : ℝ)⁻¹ else 0) - (if s ∈ Uy then (Uy.card : ℝ)⁻¹ else 0)|
        = |((if s ∈ Ux then (Ux.card : ℝ)⁻¹ else 0) - kA s) -
            ((if s ∈ Uy then (Uy.card : ℝ)⁻¹ else 0) - kA s)| := by ring_nf
      _ ≤ _ := abs_sub _ _
  have hbx := sum_abs_ballKernel_sub_subset (ballFinset_mono Sfin x (sub_le_self r dist_nonneg))
    (ballFinset_mono Sfin x (le_add_of_nonneg_right dist_nonneg))
    (ballFinset_subset Sfin x (r + δ)) hAne
  have hby := sum_abs_ballKernel_sub_subset (ballFinset_sub_subset Sfin le_rfl)
    (ballFinset_subset_add Sfin le_rfl) (ballFinset_subset Sfin x (r + δ)) hAne
  calc ∑ s ∈ Sfin, |ballKernel Sfin x s r - ballKernel Sfin y s r|
      ≤ ∑ s ∈ Sfin, |(if s ∈ Ux then (Ux.card : ℝ)⁻¹ else 0) - kA s| +
          ∑ s ∈ Sfin, |(if s ∈ Uy then (Uy.card : ℝ)⁻¹ else 0) - kA s| :=
        (Finset.sum_le_sum hpt).trans_eq Finset.sum_add_distrib
    _ ≤ 2 * (Real.log (B.card : ℝ) - Real.log (A.card : ℝ)) +
          2 * (Real.log (B.card : ℝ) - Real.log (A.card : ℝ)) := add_le_add hbx hby
    _ = 4 * (Real.log (ballCard Sfin x (r + δ) : ℝ) -
          Real.log (ballCard Sfin x (r - δ) : ℝ)) := by simp only [B, A, ballCard]; ring

private noncomputable def logBallCard {P : Type*} [PseudoMetricSpace P]
    (Sfin : Finset P) (x : P) (r : ℝ) : ℝ :=
  Real.log (max 1 (ballCard Sfin x r : ℝ))

private lemma monotone_logBallCard {P : Type*} [PseudoMetricSpace P]
    (Sfin : Finset P) (x : P) : Monotone (logBallCard Sfin x) := fun _ _ hr ↦
  Real.log_le_log (by positivity)
    (max_le_max_left 1 (Nat.cast_le.mpr (ballCard_mono Sfin x hr)))

private lemma logBallCard_eq {P : Type*} [PseudoMetricSpace P]
    {Sfin : Finset P} {x : P} {r₀ r : ℝ} (hcard : 1 ≤ ballCard Sfin x r₀) (hr : r₀ ≤ r) :
    logBallCard Sfin x r = Real.log (ballCard Sfin x r : ℝ) := by
  have h1 : (1 : ℝ) ≤ (ballCard Sfin x r : ℝ) := by
    exact_mod_cast hcard.trans (ballCard_mono Sfin x hr)
  simp [logBallCard, max_eq_right h1]

private lemma telescoping_log_integral_le {P : Type*} [PseudoMetricSpace P]
    {Sfin : Finset P} {x : P} {a b δ : ℝ} (hab : a ≤ b) (_hδ : 0 ≤ δ) (_h2δ : 2 * δ ≤ b - a)
    (hcard : 1 ≤ ballCard Sfin x (a - δ)) :
    ∫ r in a..b, (logBallCard Sfin x (r + δ) - logBallCard Sfin x (r - δ)) ≤
      2 * δ * (Real.log (ballCard Sfin x (b + δ) : ℝ) -
        Real.log (ballCard Sfin x (a - δ) : ℝ)) := by
  have hL := monotone_logBallCard Sfin x
  have hi1 : IntervalIntegrable (fun r ↦ logBallCard Sfin x (r + δ)) volume a b :=
    Monotone.intervalIntegrable fun _ _ h ↦ hL (by linarith)
  have hi2 : IntervalIntegrable (fun r ↦ logBallCard Sfin x (r - δ)) volume a b :=
    Monotone.intervalIntegrable fun _ _ h ↦ hL (by linarith)
  rw [intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_comp_add_right (logBallCard Sfin x) δ,
    intervalIntegral.integral_comp_sub_right (logBallCard Sfin x) δ]
  have hsplit1 : ∫ r in (a + δ)..(b + δ), logBallCard Sfin x r =
      (∫ r in (a + δ)..(b - δ), logBallCard Sfin x r) +
        ∫ r in (b - δ)..(b + δ), logBallCard Sfin x r :=
    (intervalIntegral.integral_add_adjacent_intervals
      hL.intervalIntegrable hL.intervalIntegrable).symm
  have hsplit2 : ∫ r in (a - δ)..(b - δ), logBallCard Sfin x r =
      (∫ r in (a - δ)..(a + δ), logBallCard Sfin x r) +
        ∫ r in (a + δ)..(b - δ), logBallCard Sfin x r :=
    (intervalIntegral.integral_add_adjacent_intervals
      hL.intervalIntegrable hL.intervalIntegrable).symm
  have hupper : ∫ r in (b - δ)..(b + δ), logBallCard Sfin x r ≤
      2 * δ * logBallCard Sfin x (b + δ) := by
    refine (intervalIntegral.integral_mono_on (by linarith) hL.intervalIntegrable
      (intervalIntegrable_const (μ := volume)) fun r hr ↦ hL hr.2).trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hlower : 2 * δ * logBallCard Sfin x (a - δ) ≤
      ∫ r in (a - δ)..(a + δ), logBallCard Sfin x r := by
    refine le_of_eq_of_le ?_ (intervalIntegral.integral_mono_on (by linarith)
      (intervalIntegrable_const (μ := volume)) hL.intervalIntegrable fun r hr ↦ hL hr.1)
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [hsplit1, hsplit2, ← logBallCard_eq hcard (by linarith : a - δ ≤ b + δ),
    ← logBallCard_eq hcard le_rfl]
  linarith

private lemma sum_abs_ballAvgWeight_sub_le {P : Type*} [PseudoMetricSpace P]
    {Sfin : Finset P} {x y : P} {a b : ℝ} (hab : a < b) (h2δ : 2 * dist x y ≤ b - a)
    (hcard : 1 ≤ ballCard Sfin x (a - dist x y)) :
    ∑ s ∈ Sfin, |ballAvgWeight Sfin x a b s - ballAvgWeight Sfin y a b s| ≤
      8 * dist x y / (b - a) *
        (Real.log (ballCard Sfin x (b + dist x y) : ℝ) -
          Real.log (ballCard Sfin x (a - dist x y) : ℝ)) := by
  set δ : ℝ := dist x y
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hpt : ∀ s ∈ Sfin, |ballAvgWeight Sfin x a b s - ballAvgWeight Sfin y a b s| ≤
      (b - a)⁻¹ * ∫ r in a..b, |ballKernel Sfin x s r - ballKernel Sfin y s r| := fun s _ ↦ by
    dsimp only [ballAvgWeight]
    rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hba_pos.le),
      ← intervalIntegral.integral_sub (intervalIntegrable_ballKernel Sfin x s a b)
        (intervalIntegrable_ballKernel Sfin y s a b)]
    exact mul_le_mul_of_nonneg_left
      (intervalIntegral.abs_integral_le_integral_abs hab.le) (inv_nonneg.mpr hba_pos.le)
  have hint_sum : ∑ s ∈ Sfin, ∫ r in a..b, |ballKernel Sfin x s r - ballKernel Sfin y s r| =
      ∫ r in a..b, ∑ s ∈ Sfin, |ballKernel Sfin x s r - ballKernel Sfin y s r| :=
    (intervalIntegral.integral_finsetSum fun s _ ↦
      ((intervalIntegrable_ballKernel Sfin x s a b).sub
        (intervalIntegrable_ballKernel Sfin y s a b)).abs).symm
  have hi_sum : IntervalIntegrable
      (fun r ↦ ∑ s ∈ Sfin, |ballKernel Sfin x s r - ballKernel Sfin y s r|) volume a b := by
    have hfun : (fun r ↦ ∑ s ∈ Sfin, |ballKernel Sfin x s r - ballKernel Sfin y s r|) =
        ∑ s ∈ Sfin, fun r ↦ |ballKernel Sfin x s r - ballKernel Sfin y s r| := by ext r; simp
    rw [hfun]
    exact IntervalIntegrable.sum Sfin fun s _ ↦
      ((intervalIntegrable_ballKernel Sfin x s a b).sub
        (intervalIntegrable_ballKernel Sfin y s a b)).abs
  have hL := monotone_logBallCard Sfin x
  have hi_L : IntervalIntegrable
      (fun r ↦ 4 * (logBallCard Sfin x (r + δ) - logBallCard Sfin x (r - δ))) volume a b :=
    ((Monotone.intervalIntegrable fun _ _ h ↦ hL (by linarith)).sub
      (Monotone.intervalIntegrable fun _ _ h ↦ hL (by linarith))).const_mul 4
  have hle_kern : ∫ r in a..b, ∑ s ∈ Sfin, |ballKernel Sfin x s r - ballKernel Sfin y s r| ≤
      ∫ r in a..b, 4 * (logBallCard Sfin x (r + δ) - logBallCard Sfin x (r - δ)) := by
    refine intervalIntegral.integral_mono_on hab.le hi_sum hi_L fun r hr ↦ ?_
    rw [logBallCard_eq hcard (by linarith [hr.1, dist_nonneg (x := x) (y := y)]),
      logBallCard_eq hcard (by linarith [hr.1])]
    exact sum_abs_ballKernel_sub_le (hcard.trans (ballCard_mono Sfin x (by linarith [hr.1])))
  have htele := telescoping_log_integral_le hab.le dist_nonneg h2δ hcard
  calc ∑ s ∈ Sfin, |ballAvgWeight Sfin x a b s - ballAvgWeight Sfin y a b s|
      ≤ (b - a)⁻¹ * ∑ s ∈ Sfin, ∫ r in a..b, |ballKernel Sfin x s r - ballKernel Sfin y s r| := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
    _ = (b - a)⁻¹ * ∫ r in a..b, ∑ s ∈ Sfin, |ballKernel Sfin x s r - ballKernel Sfin y s r| := by
        rw [hint_sum]
    _ ≤ (b - a)⁻¹ *
          ∫ r in a..b, 4 * (logBallCard Sfin x (r + δ) - logBallCard Sfin x (r - δ)) :=
        mul_le_mul_of_nonneg_left hle_kern (inv_nonneg.mpr hba_pos.le)
    _ = (b - a)⁻¹ * (4 * ∫ r in a..b,
          (logBallCard Sfin x (r + δ) - logBallCard Sfin x (r - δ))) := by
        rw [intervalIntegral.integral_const_mul]
    _ ≤ (b - a)⁻¹ * (4 * (2 * δ * (Real.log (ballCard Sfin x (b + δ) : ℝ) -
          Real.log (ballCard Sfin x (a - δ) : ℝ)))) := by gcongr
    _ = 8 * δ / (b - a) * (Real.log (ballCard Sfin x (b + δ) : ℝ) -
          Real.log (ballCard Sfin x (a - δ) : ℝ)) := by ring

/-- Total-variation continuity bound for `Metric.ballAvg x a b - Metric.ballAvg y a b` in terms
of the logarithmic ball-growth ratio between radii `a - dist x y` and `b + dist x y`. -/
theorem norm_ballAvg_sub_ballAvg_le {P V : Type*} [PseudoMetricSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Sfin : Finset P) (f : Sfin → V) (x y : P) {a b : ℝ} (hab : a < b)
    (h2δ : 2 * dist x y ≤ b - a) (hcard : 1 ≤ ballCard Sfin x (a - dist x y))
    (v₀ : V) {B : ℝ} (hB : ∀ s : Sfin, dist x s.val ≤ b + dist x y → ‖f s - v₀‖ ≤ B) :
    ‖ballAvg Sfin f x a b - ballAvg Sfin f y a b‖ ≤
      8 * dist x y / (b - a) *
        (Real.log (ballCard Sfin x (b + dist x y) : ℝ) -
          Real.log (ballCard Sfin x (a - dist x y) : ℝ)) * B := by
  have hwx : ∑ s ∈ Sfin.attach, ballAvgWeight Sfin x a b s.val = 1 := by
    rw [Finset.sum_attach Sfin (ballAvgWeight Sfin x a b)]
    exact sum_ballAvgWeight_eq_one hab
      (hcard.trans (ballCard_mono Sfin x (sub_le_self a dist_nonneg)))
  have hwy : ∑ s ∈ Sfin.attach, ballAvgWeight Sfin y a b s.val = 1 := by
    rw [Finset.sum_attach Sfin (ballAvgWeight Sfin y a b)]
    exact sum_ballAvgWeight_eq_one hab
      (hcard.trans (Finset.card_le_card (ballFinset_sub_subset Sfin le_rfl)))
  have hdiff : ballAvg Sfin f x a b - ballAvg Sfin f y a b =
      ∑ s ∈ Sfin.attach,
        (ballAvgWeight Sfin x a b s.val - ballAvgWeight Sfin y a b s.val) • (f s - v₀) := by
    dsimp only [ballAvg]
    calc (∑ s ∈ Sfin.attach, ballAvgWeight Sfin x a b s.val • f s) -
          ∑ s ∈ Sfin.attach, ballAvgWeight Sfin y a b s.val • f s
        = (∑ s ∈ Sfin.attach, ballAvgWeight Sfin x a b s.val • (f s - v₀)) -
            ∑ s ∈ Sfin.attach, ballAvgWeight Sfin y a b s.val • (f s - v₀) := by
          rw [← sum_smul_sub_const v₀ hwx, ← sum_smul_sub_const v₀ hwy]; abel
      _ = _ := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun s _ ↦ (sub_smul _ _ _).symm
  have hB0 : 0 ≤ B := by
    obtain ⟨s₀, hs₀⟩ := Finset.card_pos.mp hcard
    have hs₀' := mem_ballFinset.mp hs₀
    exact (norm_nonneg _).trans
      (hB ⟨s₀, hs₀'.1⟩ (hs₀'.2.trans (by linarith [hab, dist_nonneg (x := x) (y := y)])))
  have hterm : ‖ballAvg Sfin f x a b - ballAvg Sfin f y a b‖ ≤
      (∑ s ∈ Sfin.attach, |ballAvgWeight Sfin x a b s.val -
        ballAvgWeight Sfin y a b s.val|) * B := by
    rw [hdiff]
    refine norm_sum_signed_smul_le B fun s _ h0 ↦ ?_
    by_cases hdist : dist x s.val ≤ b + dist x y
    · exact hB s hdist
    · exfalso; apply h0
      have hlt : b + dist x y < dist x s.val := lt_of_not_ge hdist
      rw [ballAvgWeight_eq_zero_of_lt Sfin x hab.le (by linarith [dist_nonneg (x := x) (y := y)]),
        ballAvgWeight_eq_zero_of_lt Sfin y hab.le (by linarith [dist_triangle x y s.val]), sub_self]
  have hsum_w : ∑ s ∈ Sfin.attach,
      |ballAvgWeight Sfin x a b s.val - ballAvgWeight Sfin y a b s.val| ≤
      8 * dist x y / (b - a) *
        (Real.log (ballCard Sfin x (b + dist x y) : ℝ) -
          Real.log (ballCard Sfin x (a - dist x y) : ℝ)) := by
    rw [Finset.sum_attach Sfin
      (fun s ↦ |ballAvgWeight Sfin x a b s - ballAvgWeight Sfin y a b s|)]
    exact sum_abs_ballAvgWeight_sub_le hab h2δ hcard
  exact hterm.trans (mul_le_mul_of_nonneg_right hsum_w hB0)

end BallAveragingOperator

end Metric

module

public import PaperLib.MeasureTheory.Geometric.VitaliPacking
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Open-Ball Hausdorff Content, Vitali Liminf Covering Bounds, and Contact-Set Dimension

Open-ball Hausdorff content and measure (`MeasureTheory.openBallHausdorffContent`,
`MeasureTheory.openBallHausdorffMeasure`), two-sided comparability with Mathlib's unnormalized
Hausdorff measure `μH[s]`, separability of $\sigma$-finite open-ball Ahlfors-regular spaces,
Vitali $5r$-subfamily liminf Hausdorff bounds
(`MeasureTheory.exists_vitali_covering_seq_of_isSeparable`,
`MeasureTheory.exists_vitali_covering_seq_hausdorffMeasure_le`), exact open-ball volumes and
Ahlfors regularity of the unit torus (`UnitAddTorus.volume_ball_eq`,
`UnitAddTorus.isOpenBallAhlforsRegularWith_volume`), inverse-distance kernel ball lower bounds,
quantitative Hausdorff measure and dimension upper bounds for contact sets of Hölder maps with
$L^2$-controlled inverse-distance blow-up, specialized $3$-torus and $2$-torus dimension
corollaries, and positive and negative sharpness witnesses.

## Main declarations

- `MeasureTheory.openBallHausdorffContent`, `MeasureTheory.openBallHausdorffContent_def`,
  `MeasureTheory.openBallHausdorffContent_empty`, `MeasureTheory.openBallHausdorffContent_mono`,
  `MeasureTheory.openBallHausdorffContent_anti_radius`,
  `MeasureTheory.openBallHausdorffContent_le_of_countable`,
  `MeasureTheory.openBallHausdorffMeasure`, `MeasureTheory.openBallHausdorffMeasure_def`,
  `MeasureTheory.openBallHausdorffMeasure_empty`, `MeasureTheory.openBallHausdorffMeasure_mono`
- `MeasureTheory.hausdorffMeasure_le_mul_openBallHausdorffMeasure`,
  `MeasureTheory.openBallHausdorffMeasure_le_hausdorffMeasure`
- `MeasureTheory.IsOpenBallAhlforsRegularWith.countable_of_pairwiseDisjoint_ball`,
  `MeasureTheory.IsOpenBallAhlforsRegularWith.separableSpace`,
  `MeasureTheory.exists_vitali_covering_seq_of_isSeparable`,
  `MeasureTheory.exists_vitali_covering_seq_hausdorffMeasure_le`
- `UnitAddTorus.volume_ball_eq`, `UnitAddTorus.isOpenBallAhlforsRegularWith_volume`
- `MeasureTheory.lintegral_inv_dist_rpow_ge_of_isOpenBallAhlforsRegularWith`,
  `MeasureTheory.hausdorffMeasure_contactSet_le_of_holder_invDist`,
  `MeasureTheory.hausdorffMeasure_contactSet_lt_top_of_holder_invDist_L2`,
  `MeasureTheory.dimH_contactSet_le_of_holder_invDist_L2`,
  `MeasureTheory.dimH_contactSet_le_two_torus3`, `MeasureTheory.dimH_contactSet_eq_zero_torus2`
- `MeasureTheory.isOpenBallAhlforsRegularWith_torus2_witness`,
  `MeasureTheory.dimH_torus3_circle_contactSet_le_two`,
  `MeasureTheory.contactSet_witness_zero_measure_necessary`,
  `MeasureTheory.contactSet_witness_L2_necessary`
-/

@[expose] public section

open Filter Function Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology MeasureTheory

namespace MeasureTheory

/-! ### Open-Ball Hausdorff Content and Measure -/

section OpenBallHausdorff

variable {X : Type*} [PseudoMetricSpace X]

/-- The $\delta$-approximating $s$-dimensional open-ball Hausdorff content of a subset
$E \subseteq X$, defined as the infimum of $\sum_{i \in I} r_i^s$ over countable open-ball
coverings $E \subseteq \bigcup_{i \in I} B(x_i, r_i)$ with $0 < r_i < \delta$. -/
noncomputable def openBallHausdorffContent (δ s : ℝ) (E : Set X) : ℝ≥0∞ :=
  ⨅ (I : Set ℕ) (x : I → X) (r : I → ℝ) (_ : ∀ i, 0 < r i) (_ : ∀ i, r i < δ)
    (_ : E ⊆ ⋃ i, Metric.ball (x i) (r i)), ∑' i : I, ENNReal.ofReal (r i ^ s)

/-- Definitional unfolding of `MeasureTheory.openBallHausdorffContent`. -/
theorem openBallHausdorffContent_def (δ s : ℝ) (E : Set X) :
    openBallHausdorffContent δ s E =
      ⨅ (I : Set ℕ) (x : I → X) (r : I → ℝ) (_ : ∀ i, 0 < r i) (_ : ∀ i, r i < δ)
        (_ : E ⊆ ⋃ i, Metric.ball (x i) (r i)), ∑' i : I, ENNReal.ofReal (r i ^ s) := rfl

/-- The open-ball Hausdorff content of the empty set is zero for every scale $\delta$ and
exponent $s$. -/
@[simp, grind =]
theorem openBallHausdorffContent_empty (δ s : ℝ) :
    openBallHausdorffContent δ s (∅ : Set X) = 0 := by
  refine le_antisymm ?_ zero_le
  refine iInf_le_of_le (∅ : Set ℕ) <| iInf_le_of_le (fun i : (∅ : Set ℕ) ↦ i.property.elim) <|
    iInf_le_of_le (fun i : (∅ : Set ℕ) ↦ i.property.elim) <| iInf_le_of_le
        (fun i ↦ i.property.elim) <|
    iInf_le_of_le (fun i ↦ i.property.elim) <| iInf_le_of_le (empty_subset _) (by simp)

/-- Monotonicity of `MeasureTheory.openBallHausdorffContent` with respect to set inclusion. -/
theorem openBallHausdorffContent_mono {δ s : ℝ} {E F : Set X} (hEF : E ⊆ F) :
    openBallHausdorffContent δ s E ≤ openBallHausdorffContent δ s F :=
  le_iInf fun I ↦ le_iInf fun x ↦ le_iInf fun r ↦ le_iInf fun hp ↦ le_iInf fun hl ↦
    le_iInf fun hc ↦ iInf_le_of_le I <| iInf_le_of_le x <| iInf_le_of_le r <| iInf_le_of_le hp <|
      iInf_le_of_le hl <| iInf_le_of_le (hEF.trans hc) le_rfl

/-- Antitonicity of `MeasureTheory.openBallHausdorffContent` in the scale threshold $\delta$. -/
theorem openBallHausdorffContent_anti_radius {δ₁ δ₂ s : ℝ} (hδ : δ₁ ≤ δ₂) (E : Set X) :
    openBallHausdorffContent δ₂ s E ≤ openBallHausdorffContent δ₁ s E :=
  le_iInf fun I ↦ le_iInf fun x ↦ le_iInf fun r ↦ le_iInf fun hp ↦ le_iInf fun hl ↦
    le_iInf fun hc ↦ iInf_le_of_le I <| iInf_le_of_le x <| iInf_le_of_le r <| iInf_le_of_le hp <|
      iInf_le_of_le (fun i ↦ (hl i).trans_le hδ) <| iInf_le_of_le hc le_rfl

/-- Any countable open-ball covering of $E$ with radii in $(0, \delta)$ bounds
`openBallHausdorffContent δ s E` from above. -/
theorem openBallHausdorffContent_le_of_countable {ι : Type*} [Countable ι]
    {δ s : ℝ} {E : Set X} {x : ι → X} {r : ι → ℝ}
    (hr_pos : ∀ i, 0 < r i) (hr_lt : ∀ i, r i < δ) (hcov : E ⊆ ⋃ i, Metric.ball (x i) (r i)) :
    openBallHausdorffContent δ s E ≤ ∑' i, ENNReal.ofReal (r i ^ s) := by
  obtain ⟨f, hf⟩ := exists_injective_nat ι
  let e : ι ≃ range f := Equiv.ofInjective f hf
  refine iInf_le_of_le (range f) <| iInf_le_of_le (fun i : range f ↦ x (e.symm i)) <|
    iInf_le_of_le (fun i : range f ↦ r (e.symm i)) <| iInf_le_of_le (fun i ↦ hr_pos (e.symm i)) <|
    iInf_le_of_le (fun i ↦ hr_lt (e.symm i)) <| iInf_le_of_le ?_ ?_
  · intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov hy)
    exact mem_iUnion.mpr ⟨e j, by simpa using hj⟩
  · exact le_of_eq (e.symm.tsum_eq fun j ↦ ENNReal.ofReal (r j ^ s))

/-- The $s$-dimensional open-ball Hausdorff measure (outer content limit as $\delta \downarrow 0$)
of a subset $E \subseteq X$. -/
noncomputable def openBallHausdorffMeasure (s : ℝ) (E : Set X) : ℝ≥0∞ :=
  ⨆ (δ : ℝ) (_ : 0 < δ), openBallHausdorffContent δ s E

/-- Definitional unfolding of `MeasureTheory.openBallHausdorffMeasure`. -/
theorem openBallHausdorffMeasure_def (s : ℝ) (E : Set X) :
    openBallHausdorffMeasure s E = ⨆ (δ : ℝ) (_ : 0 < δ), openBallHausdorffContent δ s E := rfl

/-- The open-ball Hausdorff measure of the empty set is zero for every exponent $s$. -/
@[simp, grind =]
theorem openBallHausdorffMeasure_empty (s : ℝ) :
    openBallHausdorffMeasure s (∅ : Set X) = 0 := by
  simp [openBallHausdorffMeasure]

/-- Monotonicity of `MeasureTheory.openBallHausdorffMeasure` with respect to set inclusion. -/
theorem openBallHausdorffMeasure_mono {s : ℝ} {E F : Set X} (hEF : E ⊆ F) :
    openBallHausdorffMeasure s E ≤ openBallHausdorffMeasure s F :=
  iSup₂_mono fun _ _ ↦ openBallHausdorffContent_mono hEF

private theorem tendsto_openBallHausdorffContent_seq {δ : ℕ → ℝ} (hδ_pos : ∀ m, 0 < δ m)
    (hδ_anti : Antitone δ) (hδ_zero : Tendsto δ atTop (𝓝 0)) (s : ℝ) (E : Set X) :
    Tendsto (fun m ↦ openBallHausdorffContent (δ m) s E) atTop
      (𝓝 (openBallHausdorffMeasure s E)) := by
  have hmono : Monotone (fun m ↦ openBallHausdorffContent (δ m) s E) :=
    fun _ _ hmn ↦ openBallHausdorffContent_anti_radius (hδ_anti hmn) E
  have hsup : ⨆ m, openBallHausdorffContent (δ m) s E = openBallHausdorffMeasure s E := by
    refine le_antisymm (iSup_le fun m ↦ le_iSup₂_of_le (δ m) (hδ_pos m) le_rfl)
      (iSup₂_le fun ε hε ↦ ?_)
    obtain ⟨m, hm⟩ := (hδ_zero.eventually (gt_mem_nhds hε)).exists
    exact le_iSup_of_le m (openBallHausdorffContent_anti_radius hm.le E)
  rw [← hsup]; exact tendsto_atTop_iSup hmono

end OpenBallHausdorff

/-! ### Comparability with Mathlib's `μH[s]` and Vitali Liminf Covering Lemma -/

private theorem ediam_ball_le_ofReal_two_mul {X : Type*} [PseudoMetricSpace X] (x : X) (r : ℝ) :
    Metric.ediam (Metric.ball x r) ≤ ENNReal.ofReal (2 * r) := by
  rw [← Metric.eball_ofReal]
  exact Metric.ediam_eball_le.trans_eq
    (by rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat])

section ComparabilityAndVitali

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Mathlib's unnormalized $s$-dimensional Hausdorff measure is bounded above by $2^s$ times the
open-ball Hausdorff measure for every $s > 0$. -/
theorem hausdorffMeasure_le_mul_openBallHausdorffMeasure {s : ℝ} (hs : 0 < s) (E : Set X) :
    μH[s] E ≤ ENNReal.ofReal (2 ^ s) * openBallHausdorffMeasure s E := by
  have h2s_pos : 0 < (2 : ℝ) ^ s := Real.rpow_pos_of_pos zero_lt_two s
  rw [Measure.hausdorffMeasure_apply]
  refine iSup₂_le fun r hr ↦ ?_
  obtain ⟨a, -, ha_pos, ha_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hr
  set δ : ℝ := a / 2
  have hδ_pos : 0 < δ := half_pos (ENNReal.ofReal_pos.mp ha_pos)
  have h2δ_le : ENNReal.ofReal (2 * δ) ≤ r := by
    rw [show 2 * δ = a by ring]; exact ha_lt.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_iSup₂_of_le δ hδ_pos le_rfl : openBallHausdorffContent δ s E ≤ _) zero_le)
  rw [openBallHausdorffContent_def]
  simp_rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr h2s_pos).ne' ENNReal.ofReal_ne_top]
  refine le_iInf fun I ↦ le_iInf fun x ↦ le_iInf fun ρ ↦ le_iInf fun hρ_pos ↦ le_iInf fun hρ_lt ↦
    le_iInf fun hcov ↦ ?_
  classical
  let t : ℕ → Set X := fun n ↦ if h : n ∈ I then Metric.ball (x ⟨n, h⟩) (ρ ⟨n, h⟩) else ∅
  have ht_cov : E ⊆ ⋃ n, t n := fun y hy ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hy)
    exact mem_iUnion.mpr ⟨i.val, by simp [t, i.property, hi]⟩
  have ht_diam : ∀ n, Metric.ediam (t n) ≤ r := fun n ↦ by
    by_cases h : n ∈ I
    · simp only [t, dite_eq_left h]
      exact (ediam_ball_le_ofReal_two_mul _ _).trans
        ((ENNReal.ofReal_le_ofReal (by linarith [hρ_lt ⟨n, h⟩])).trans h2δ_le)
    · simp [t, dite_eq_right h]
  refine iInf₂_le_of_le t ht_cov <| iInf_le_of_le ht_diam ?_
  rw [← ENNReal.tsum_mul_left]
  have htsum_eq : ∑' n : ℕ, (⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s) =
      ∑' i : I, (⨆ _ : (Metric.ball (x i) (ρ i)).Nonempty,
        Metric.ediam (Metric.ball (x i) (ρ i)) ^ s) := by
    rw [← tsum_subtype_eq_of_support_subset (s := I)
      (f := fun n ↦ ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s)]
    · exact tsum_congr fun i ↦ by simp [t, i.property]
    · intro n hn; by_contra hnot; exact hn (by simp [t, dite_eq_right hnot])
  rw [htsum_eq]
  refine tsum_le_tsum fun i ↦ iSup_le fun _ ↦ ?_
  calc
    Metric.ediam (Metric.ball (x i) (ρ i)) ^ s
      ≤ ENNReal.ofReal (2 * ρ i) ^ s :=
        ENNReal.rpow_le_rpow (ediam_ball_le_ofReal_two_mul _ _) hs.le
    _ = ENNReal.ofReal ((2 * ρ i) ^ s) :=
        ENNReal.ofReal_rpow_of_pos (mul_pos zero_lt_two (hρ_pos i))
    _ = ENNReal.ofReal (2 ^ s) * ENNReal.ofReal (ρ i ^ s) := by
        rw [Real.mul_rpow zero_le_two (hρ_pos i).le, ENNReal.ofReal_mul h2s_pos.le]

private theorem openBallHausdorffContent_le_of_hausdorffMeasure_ne_top {s δ η ε : ℝ}
    (hs : 0 < s) (hδ : 0 < δ) (hη : 0 < η) (hε : 0 < ε) {E : Set X} (htop : μH[s] E ≠ ⊤) :
    openBallHausdorffContent δ s E ≤
      ENNReal.ofReal ((1 + η) ^ s) * (μH[s] E + ENNReal.ofReal ε) + ENNReal.ofReal ε := by
  have h1η_pos : 0 < 1 + η := by linarith
  have h1ηs_pos : 0 < (1 + η) ^ s := Real.rpow_pos_of_pos h1η_pos s
  set r₀ : ℝ := δ / (2 * (1 + η))
  have hr₀_pos : 0 < r₀ := div_pos hδ (by positivity)
  have hlt : (⨅ (t : ℕ → Set X) (_ : E ⊆ ⋃ n, t n)
      (_ : ∀ n, Metric.ediam (t n) ≤ ENNReal.ofReal r₀),
      ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s) < μH[s] E + ENNReal.ofReal ε :=
    ((Measure.hausdorffMeasure_apply s E ▸
      le_iSup₂_of_le (ENNReal.ofReal r₀) (ENNReal.ofReal_pos.mpr hr₀_pos) le_rfl).trans_lt
      (ENNReal.lt_add_right htop (ENNReal.ofReal_pos.mpr hε).ne'))
  simp only [iInf_lt_iff] at hlt
  obtain ⟨t, ht_cov, ht_diam, ht_sum⟩ := hlt
  classical
  let I : Set ℕ := {n | (t n).Nonempty}
  let σ : ℕ → ℝ := fun n ↦ min (δ / 2) ((ε * (1 / 2 : ℝ) ^ (n + 1)) ^ (1 / s))
  have hσ_pos : ∀ n, 0 < σ n := fun n ↦ lt_min (half_pos hδ) (by positivity)
  have hσ_pow : ∀ n, σ n ^ s ≤ ε * (1 / 2 : ℝ) ^ (n + 1) := fun n ↦
    (Real.rpow_le_rpow (hσ_pos n).le (min_le_right _ _) hs.le).trans_eq <| by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hs.ne', Real.rpow_one]
  let ρ : I → ℝ := fun i ↦
    if 0 < Metric.diam (t i.val) then (1 + η) * Metric.diam (t i.val) else σ i.val
  have hρ_pos : ∀ i, 0 < ρ i := fun i ↦ by
    by_cases hd : 0 < Metric.diam (t i.val)
    · simp only [ρ, ite_eq_left hd]; exact mul_pos h1η_pos hd
    · simp only [ρ, ite_eq_right hd]; exact hσ_pos i.val
  have hρ_lt : ∀ i, ρ i < δ := fun i ↦ by
    by_cases hd : 0 < Metric.diam (t i.val)
    · simp only [ρ, ite_eq_left hd]
      have hd_le : Metric.diam (t i.val) ≤ r₀ := by
        rw [Metric.diam, ← ENNReal.toReal_ofReal hr₀_pos.le]
        exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (ht_diam i.val)
      have hmul : (1 + η) * r₀ = δ / 2 := by dsimp [r₀]; field_simp [h1η_pos.ne']
      linarith [mul_le_mul_of_nonneg_left hd_le h1η_pos.le]
    · simp only [ρ, ite_eq_right hd]; exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hcov_ball : E ⊆ ⋃ i : I, Metric.ball i.property.some (ρ i) := fun y hy ↦ by
    obtain ⟨n, hn⟩ := mem_iUnion.mp (ht_cov hy)
    have hne : (t n).Nonempty := ⟨y, hn⟩
    refine mem_iUnion.mpr ⟨⟨n, hne⟩, Metric.mem_ball.mpr ?_⟩
    have hdist_le : dist y hne.some ≤ Metric.diam (t n) := Metric.dist_le_diam_of_mem
      (Metric.isBounded_iff_ediam_ne_top.mpr ((ht_diam n).trans_lt ENNReal.ofReal_lt_top).ne)
      hn hne.some_mem
    by_cases hd : 0 < Metric.diam (t n)
    · simp only [ρ, ite_eq_left hd]; nlinarith
    · simp only [ρ, ite_eq_right hd]
      linarith [le_antisymm (not_lt.mp hd) Metric.diam_nonneg, hσ_pos n]
  let gterm : ℕ → ℝ≥0∞ := fun n ↦
    ENNReal.ofReal ((1 + η) ^ s) * (⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s) +
      ENNReal.ofReal (ε * (1 / 2 : ℝ) ^ (n + 1))
  have hterm : ∀ i : I, ENNReal.ofReal (ρ i ^ s) ≤ gterm i.val := fun i ↦ by
    by_cases hd : 0 < Metric.diam (t i.val)
    · have hi : (t i.val).Nonempty := i.property
      simp only [ρ, ite_eq_left hd, gterm]; rw [ciSup_pos hi]
      have hdiam_eq := ENNReal.ofReal_toReal ((ht_diam i.val).trans_lt ENNReal.ofReal_lt_top).ne
      exact (show ENNReal.ofReal (((1 + η) * Metric.diam (t i.val)) ^ s) =
        ENNReal.ofReal ((1 + η) ^ s) * Metric.ediam (t i.val) ^ s by
          rw [Real.mul_rpow h1η_pos.le hd.le, ENNReal.ofReal_mul h1ηs_pos.le,
            ← ENNReal.ofReal_rpow_of_pos hd, Metric.diam, hdiam_eq]).le.trans le_self_add
    · simp only [ρ, ite_eq_right hd, gterm]
      exact (ENNReal.ofReal_le_ofReal (hσ_pow i.val)).trans le_add_self
  have hgeom : ∑' n : ℕ, ENNReal.ofReal (ε * (1 / 2 : ℝ) ^ (n + 1)) = ENNReal.ofReal ε := by
    have h1 : ∀ n : ℕ, ENNReal.ofReal (ε * (1 / 2 : ℝ) ^ (n + 1)) =
        ENNReal.ofReal ε * (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ n := fun n ↦ by
      rw [pow_succ', ← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hε.le,
        ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos zero_lt_two,
        ENNReal.ofReal_ofNat]
    simp_rw [h1, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
      mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
  calc
    openBallHausdorffContent δ s E
      ≤ ∑' i : I, ENNReal.ofReal (ρ i ^ s) :=
        openBallHausdorffContent_le_of_countable hρ_pos hρ_lt hcov_ball
    _ ≤ ∑' i : I, gterm i.val := tsum_le_tsum hterm
    _ ≤ ∑' n : ℕ, gterm n := tsum_comp_le_tsum_of_injective Subtype.val_injective gterm
    _ = ENNReal.ofReal ((1 + η) ^ s) *
          (∑' n : ℕ, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s) +
          ∑' n : ℕ, ENNReal.ofReal (ε * (1 / 2 : ℝ) ^ (n + 1)) := by
        dsimp [gterm]; rw [tsum_add, ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal ((1 + η) ^ s) * (μH[s] E + ENNReal.ofReal ε) + ENNReal.ofReal ε := by
        rw [hgeom]; gcongr

/-- Open-ball Hausdorff measure is bounded above by Mathlib's unnormalized $s$-dimensional
Hausdorff measure for every $s > 0$. -/
theorem openBallHausdorffMeasure_le_hausdorffMeasure {s : ℝ} (hs : 0 < s) (E : Set X) :
    openBallHausdorffMeasure s E ≤ μH[s] E := by
  by_cases htop : μH[s] E = ⊤
  · rw [htop]; exact le_top
  refine iSup₂_le fun δ hδ ↦ ?_
  have hη_bound : ∀ η > 0,
      openBallHausdorffContent δ s E ≤ ENNReal.ofReal ((1 + η) ^ s) * μH[s] E := fun η hη ↦ by
    have hε0 : Tendsto ENNReal.ofReal (𝓝[>] 0) (𝓝 0) := by
      simpa [ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun ε : ℝ ↦
        ENNReal.ofReal ((1 + η) ^ s) * (μH[s] E + ENNReal.ofReal ε) + ENNReal.ofReal ε)
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal ((1 + η) ^ s) * (μH[s] E + 0) + 0)) :=
      ((ENNReal.Tendsto.const_mul (tendsto_const_nhds.add hε0)
        (Or.inr ENNReal.ofReal_ne_top)).add hε0)
    simp only [add_zero] at hlim
    exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε ↦
      openBallHausdorffContent_le_of_hausdorffMeasure_ne_top hs hδ hη hε htop)
  have hcont : ContinuousAt (fun η : ℝ ↦ (1 + η) ^ s) 0 :=
    (continuousAt_const.add continuousAt_id).rpow continuousAt_const (Or.inl (by norm_num))
  have hlim_η : Tendsto (fun η : ℝ ↦ ENNReal.ofReal ((1 + η) ^ s) * μH[s] E)
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal ((1 + 0) ^ s) * μH[s] E)) :=
    ENNReal.Tendsto.mul_const
      ((ENNReal.continuous_ofReal.continuousAt.comp hcont).tendsto.mono_left nhdsWithin_le_nhds)
      (Or.inr htop)
  simp only [add_zero, Real.one_rpow, ENNReal.ofReal_one, one_mul] at hlim_η
  exact ge_of_tendsto hlim_η (eventually_nhdsWithin_of_forall hη_bound)

/-- In a $\sigma$-finite open-ball Ahlfors-regular space, any pairwise disjoint family of
positive-radius open balls is countable (without assuming separability). -/
theorem IsOpenBallAhlforsRegularWith.countable_of_pairwiseDisjoint_ball
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure Y} [SigmaFinite μ] {q C r₀ : ℝ}
    (hμ : IsOpenBallAhlforsRegularWith μ q C r₀)
    {ι : Type*} {F : Set ι} {y : ι → Y} {r : ι → ℝ}
    (hr_pos : ∀ a ∈ F, 0 < r a)
    (hdisj : F.PairwiseDisjoint (fun a ↦ Metric.ball (y a) (r a))) : F.Countable := by
  let T : ℕ → Set Y := fun k ↦ toMeasurable μ (spanningSets μ k)
  have hT_meas : ∀ k, MeasurableSet (T k) := fun k ↦ measurableSet_toMeasurable μ _
  have hT_fin : ∀ k, μ (T k) < ⊤ := fun k ↦ by
    rw [measure_toMeasurable]; exact measure_spanningSets_lt_top μ k
  have hT_univ : ⋃ k, T k = Set.univ := eq_univ_iff_forall.mpr fun z ↦ by
    obtain ⟨k, hk⟩ := mem_iUnion.mp (by rw [iUnion_spanningSets μ]; exact mem_univ z)
    exact mem_iUnion.mpr ⟨k, subset_toMeasurable μ _ hk⟩
  let Fk : ℕ → Set ι := fun k ↦ {a ∈ F | 0 < μ (Metric.ball (y a) (r a) ∩ T k)}
  have hF_sub : F ⊆ ⋃ k, Fk k := fun a ha ↦ by
    let ρ : ℝ := min (r a) (r₀ / 2)
    have hpos : 0 < μ (Metric.ball (y a) (r a)) :=
      (hμ.measure_ball_pos (y a) (lt_min (hr_pos a ha) (half_pos hμ.r₀_pos))
        ((min_le_right _ _).trans_lt (half_lt_self hμ.r₀_pos))).trans_le
        (measure_mono (Metric.ball_subset_ball (min_le_left _ _)))
    by_contra hnot
    have hzero : ∀ k, μ (Metric.ball (y a) (r a) ∩ T k) = 0 := fun k ↦ by
      have hmem : a ∉ Fk k := fun hk ↦ hnot (mem_iUnion.mpr ⟨k, hk⟩)
      simp only [Fk, Set.mem_ofPred_eq, not_and, not_lt, nonpos_iff_eq_zero] at hmem
      exact hmem ha
    have hball_eq : Metric.ball (y a) (r a) = ⋃ k, (Metric.ball (y a) (r a) ∩ T k) := by
      rw [← inter_iUnion, hT_univ, inter_univ]
    exact hpos.not_ge ((hball_eq ▸ measure_iUnion_le _).trans_eq (by simp [hzero]))
  have hFk_cnt : ∀ k, (Fk k).Countable := fun k ↦ by
    have htsum_le : ∑' a : Fk k, μ (Metric.ball (y a.val) (r a.val) ∩ T k) ≤ μ (T k) := by
      rw [tsum_eq_iSup_sum]
      refine iSup_le fun G ↦ ?_
      have hG_disj :
          (G : Set (Fk k)).PairwiseDisjoint (fun a : Fk k ↦ Metric.ball (y a.val) (r a.val) ∩ T k)
            :=
        fun a _ b _ hab ↦ (hdisj a.property.1 b.property.1 (Subtype.coe_ne_coe.mpr hab)).mono
          inter_subset_left inter_subset_left
      calc
        ∑ a ∈ G, μ (Metric.ball (y a.val) (r a.val) ∩ T k)
          = μ (⋃ a ∈ G, (Metric.ball (y a.val) (r a.val) ∩ T k)) :=
            (measure_biUnion_finset hG_disj fun _ _ ↦
              Metric.isOpen_ball.measurableSet.inter (hT_meas k)).symm
        _ ≤ μ (T k) := measure_mono (iUnion₂_subset fun _ _ ↦ inter_subset_right)
    have hsupp_cnt := Summable.countable_support_ennreal (htsum_le.trans_lt (hT_fin k)).ne
    have hsupp_univ :
        Function.support (fun a : Fk k ↦ μ (Metric.ball (y a.val) (r a.val) ∩ T k)) = Set.univ :=
      eq_univ_iff_forall.mpr fun a ↦ a.property.2.ne'
    exact countable_univ_iff.mp (hsupp_univ ▸ hsupp_cnt)
  exact (countable_iUnion hFk_cnt).mono hF_sub

/-- Every $\sigma$-finite open-ball Ahlfors-regular pseudometric space is separable. -/
theorem IsOpenBallAhlforsRegularWith.separableSpace
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure Y} [SigmaFinite μ] {q C r₀ : ℝ}
    (hμ : IsOpenBallAhlforsRegularWith μ q C r₀) : SeparableSpace Y := by
  have hex : ∀ n : ℕ, ∃ G : Set Y, G.Countable ∧
      ∀ z : Y, ∃ w ∈ G, dist z w < 1 / (n + 1 : ℝ) := fun n ↦ by
    let ρ : ℝ := 1 / (5 * (n + 1 : ℝ))
    have hρ_pos : 0 < ρ := by positivity
    obtain ⟨G, -, hG_disj, hG_cov⟩ :=
      Vitali.exists_disjoint_subfamily_covering_enlargement_ball (Set.univ : Set Y) id
        (fun _ ↦ ρ) ρ (fun _ _ ↦ le_rfl) 5 (by norm_num)
    refine ⟨G, hμ.countable_of_pairwiseDisjoint_ball (fun _ _ ↦ hρ_pos) hG_disj, fun z ↦ ?_⟩
    obtain ⟨w, hwG, hsub⟩ := hG_cov z (mem_univ z)
    have hz : dist z w < 5 * ρ := Metric.mem_ball.mp (hsub (Metric.mem_ball_self hρ_pos))
    exact ⟨w, hwG, (show 5 * ρ = 1 / (n + 1 : ℝ) by dsimp [ρ]; field_simp) ▸ hz⟩
  choose G hG_cnt hG_dense using hex
  refine ⟨⟨⋃ n, G n, countable_iUnion hG_cnt, Metric.dense_iff.mpr fun z ε hε ↦ ?_⟩⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨w, hwG, hzw⟩ := hG_dense n z
  exact ⟨w, by rw [Metric.mem_ball, dist_comm]; exact hzw.trans hn, mem_iUnion.mpr ⟨n, hwG⟩⟩

omit [MeasurableSpace X] [BorelSpace X] in
private theorem exists_good_openBall_cover_step {E : Set X} (hE : IsSeparable E)
    {s δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ (I : Set ℕ) (x : I → X) (r : I → ℝ),
      (∀ i : I, 0 < r i ∧ r i < δ ∧ (Metric.ball (x i) (r i) ∩ E).Nonempty) ∧
      (E ⊆ ⋃ i : I, Metric.ball (x i) (r i)) ∧
      openBallHausdorffContent δ s E ≤ ∑' i : I, ENNReal.ofReal (r i ^ s) ∧
      ∑' i : I, ENNReal.ofReal (r i ^ s) ≤ openBallHausdorffContent δ s E + ENNReal.ofReal ε := by
  by_cases hfin : openBallHausdorffContent δ s E < ⊤
  · have hlt : openBallHausdorffContent δ s E <
        openBallHausdorffContent δ s E + ENNReal.ofReal ε :=
      ENNReal.lt_add_right hfin.ne (ENNReal.ofReal_pos.mpr hε).ne'
    rw [openBallHausdorffContent_def] at hlt
    simp only [iInf_lt_iff] at hlt
    obtain ⟨I₀, x₀, r₀, hr₀_pos, hr₀_lt, hcov₀, hsum₀⟩ := hlt
    let Im : Set ℕ := {n | ∃ h : n ∈ I₀, (Metric.ball (x₀ ⟨n, h⟩) (r₀ ⟨n, h⟩) ∩ E).Nonempty}
    let xm : Im → X := fun i ↦ x₀ ⟨i.val, i.property.1⟩
    let rm : Im → ℝ := fun i ↦ r₀ ⟨i.val, i.property.1⟩
    have hprop : ∀ i : Im, 0 < rm i ∧ rm i < δ ∧ (Metric.ball (xm i) (rm i) ∩ E).Nonempty :=
      fun i ↦ ⟨hr₀_pos ⟨i.val, i.property.1⟩, hr₀_lt ⟨i.val, i.property.1⟩, i.property.2⟩
    have hcov : E ⊆ ⋃ i : Im, Metric.ball (xm i) (rm i) := fun y hy ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov₀ hy)
      exact mem_iUnion.mpr ⟨⟨i.val, i.property, ⟨y, hi, hy⟩⟩, hi⟩
    let emb : Im → I₀ := fun i ↦ ⟨i.val, i.property.1⟩
    have hemb : Injective emb := fun a b hab ↦
      Subtype.ext (congrArg (Subtype.val : I₀ → ℕ) hab)
    have hsum_le : ∑' i : Im, ENNReal.ofReal (rm i ^ s) ≤ ∑' i : I₀, ENNReal.ofReal (r₀ i ^ s) :=
      tsum_comp_le_tsum_of_injective hemb (fun i : I₀ ↦ ENNReal.ofReal (r₀ i ^ s))
    exact ⟨Im, xm, rm, hprop, hcov,
      openBallHausdorffContent_le_of_countable (fun i ↦ (hprop i).1) (fun i ↦ (hprop i).2.1) hcov,
      hsum_le.trans hsum₀.le⟩
  · have htop : openBallHausdorffContent δ s E = ⊤ := top_unique (not_lt.mp hfin)
    obtain ⟨D, hD_cnt, hED⟩ := hE
    let D' : Set X := {d ∈ D | (Metric.ball d (δ / 2) ∩ E).Nonempty}
    have hD'_sub : D' ⊆ D := fun _ hd ↦ hd.1
    have : Countable D' := (hD_cnt.mono hD'_sub).to_subtype
    obtain ⟨f, hf⟩ := exists_injective_nat D'
    let e : D' ≃ range f := Equiv.ofInjective f hf
    let Im : Set ℕ := range f
    let xm : Im → X := fun i ↦ (e.symm i).val
    let rm : Im → ℝ := fun _ ↦ δ / 2
    have hprop : ∀ i : Im, 0 < rm i ∧ rm i < δ ∧ (Metric.ball (xm i) (rm i) ∩ E).Nonempty :=
      fun i ↦ ⟨half_pos hδ, half_lt_self hδ, (e.symm i).property.2⟩
    have hcov : E ⊆ ⋃ i : Im, Metric.ball (xm i) (rm i) := fun y hy ↦ by
      obtain ⟨d, hdD, hdy⟩ := Metric.mem_closure_iff.mp (hED hy) (δ / 2) (half_pos hδ)
      have hyb : y ∈ Metric.ball d (δ / 2) := Metric.mem_ball.mpr hdy
      refine mem_iUnion.mpr ⟨e ⟨d, hdD, ⟨y, hyb, hy⟩⟩, ?_⟩
      simpa [xm, rm] using hyb
    exact ⟨Im, xm, rm, hprop, hcov,
      openBallHausdorffContent_le_of_countable (fun i ↦ (hprop i).1) (fun i ↦ (hprop i).2.1) hcov,
      by rw [htop, top_add]; exact le_top⟩

/-- Vitali Hausdorff liminf covering lemma for any separable subset $E$ of a Borel metric space:
for every $s > 0$ and $\delta_0 > 0$, there exist a sequence of countable open-ball coverings of $E$
whose $s$-sums converge to `openBallHausdorffMeasure s E` and Vitali pairwise disjoint
subfamilies whose $5r$-enlargements cover $E$ and control both `openBallHausdorffMeasure s E` and
`μH[s] E` in the $\liminf$. -/
theorem exists_vitali_covering_seq_of_isSeparable {E : Set X} (hE : IsSeparable E)
    {s δ₀ : ℝ} (hs : 0 < s) (hδ₀ : 0 < δ₀) :
    ∃ (I : ℕ → Set ℕ) (x : ∀ m, I m → X) (r : ∀ m, I m → ℝ)
      (J : ℕ → Set ℕ) (x' : ∀ m, J m → X) (r' : ∀ m, J m → ℝ),
      (∀ m (i : I m), 0 < r m i ∧ r m i < min δ₀ (1 / (m + 1 : ℝ)) ∧
        (Metric.ball (x m i) (r m i) ∩ E).Nonempty) ∧
      (∀ m, E ⊆ ⋃ i : I m, Metric.ball (x m i) (r m i)) ∧
      (∀ m (j : J m), 0 < r' m j ∧ r' m j < min δ₀ (1 / (m + 1 : ℝ)) ∧
        (Metric.ball (x' m j) (r' m j) ∩ E).Nonempty) ∧
      (∀ m, Pairwise (Disjoint on fun j : J m ↦ Metric.ball (x' m j) (r' m j))) ∧
      (∀ m, E ⊆ ⋃ j : J m, Metric.ball (x' m j) (5 * r' m j)) ∧
      Tendsto (fun m ↦ ∑' i : I m, ENNReal.ofReal (r m i ^ s)) atTop
        (𝓝 (openBallHausdorffMeasure s E)) ∧
      openBallHausdorffMeasure s E ≤
        ENNReal.ofReal (5 ^ s) *
          liminf (fun m ↦ ∑' j : J m, ENNReal.ofReal (r' m j ^ s)) atTop ∧
      μH[s] E ≤
        ENNReal.ofReal (10 ^ s) *
          liminf (fun m ↦ ∑' j : J m, ENNReal.ofReal (r' m j ^ s)) atTop := by
  let δ : ℕ → ℝ := fun m ↦ min δ₀ (1 / (m + 1 : ℝ))
  have hδ_pos : ∀ m, 0 < δ m := fun m ↦ lt_min hδ₀ (by positivity)
  have hδ_anti : Antitone δ := fun _ _ hmn ↦
    min_le_min_left δ₀ (one_div_le_one_div_of_le (by positivity) (by gcongr))
  have hδ_zero : Tendsto δ atTop (𝓝 0) :=
    squeeze_zero (fun m ↦ (hδ_pos m).le) (fun _ ↦ min_le_right _ _)
      tendsto_one_div_add_atTop_nhds_zero_nat
  choose I x r hprop hcov hlow hhigh using fun m ↦
    exists_good_openBall_cover_step hE (s := s) (hδ_pos m)
      (by positivity : (0 : ℝ) < 1 / (m + 1 : ℝ))
  have hvitali : ∀ m : ℕ, ∃ (Jm : Set ℕ) (x'm : Jm → X) (r'm : Jm → ℝ),
      (∀ j : Jm, 0 < r'm j ∧ r'm j < δ m ∧ (Metric.ball (x'm j) (r'm j) ∩ E).Nonempty) ∧
      Pairwise (Disjoint on fun j : Jm ↦ Metric.ball (x'm j) (r'm j)) ∧
      E ⊆ ⋃ j : Jm, Metric.ball (x'm j) (5 * r'm j) := fun m ↦ by
    obtain ⟨G, -, hG_disj, hG_cov⟩ :=
      Vitali.exists_disjoint_subfamily_covering_enlargement_ball (Set.univ : Set (I m))
        (x m) (r m) (δ m) (fun i _ ↦ (hprop m i).2.1.le) 5 (by norm_num)
    let Jm : Set ℕ := {n | ∃ h : n ∈ I m, (⟨n, h⟩ : I m) ∈ G}
    refine ⟨Jm, fun j ↦ x m ⟨j.val, j.property.1⟩, fun j ↦ r m ⟨j.val, j.property.1⟩,
      fun j ↦ hprop m ⟨j.val, j.property.1⟩, ?_, ?_⟩
    · intro a b hab
      exact hG_disj a.property.2 b.property.2 fun heq ↦
        hab (Subtype.ext (congrArg (Subtype.val : I m → ℕ) heq))
    · intro y hy
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov m hy)
      obtain ⟨b, hbG, hsub⟩ := hG_cov i (mem_univ i)
      exact mem_iUnion.mpr ⟨⟨b.val, b.property, hbG⟩, hsub hi⟩
  choose J x' r' hprop' hdisj' hcov' using hvitali
  have hlim_c := tendsto_openBallHausdorffContent_seq hδ_pos hδ_anti hδ_zero s E
  have hlim_sum : Tendsto (fun m ↦ ∑' i : I m, ENNReal.ofReal (r m i ^ s)) atTop
      (𝓝 (openBallHausdorffMeasure s E)) := by
    have hε0 : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (1 / (m + 1 : ℝ))) atTop (𝓝 0) := by
      simpa [ENNReal.ofReal_zero, Function.comp_def] using
        (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_c
      (by simpa [add_zero] using hlim_c.add hε0) hlow hhigh
  have h5s_pos : 0 < (5 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) s
  have h5_lim : openBallHausdorffMeasure s E ≤
      ENNReal.ofReal (5 ^ s) * liminf (fun m ↦ ∑' j : J m, ENNReal.ofReal (r' m j ^ s)) atTop := by
    have h5δ_lim := tendsto_openBallHausdorffContent_seq
      (fun m ↦ mul_pos (by norm_num : (0 : ℝ) < 5) (hδ_pos m))
      (fun _ _ hmn ↦ mul_le_mul_of_nonneg_left (hδ_anti hmn) (by norm_num : (0 : ℝ) ≤ 5))
      (by simpa using hδ_zero.const_mul (5 : ℝ)) s E
    have hbound : ∀ m, openBallHausdorffContent (5 * δ m) s E ≤
        ENNReal.ofReal (5 ^ s) * ∑' j : J m, ENNReal.ofReal (r' m j ^ s) := fun m ↦ by
      calc
        openBallHausdorffContent (5 * δ m) s E
          ≤ ∑' j : J m, ENNReal.ofReal ((5 * r' m j) ^ s) :=
            openBallHausdorffContent_le_of_countable
              (fun j ↦ mul_pos (by norm_num) (hprop' m j).1)
              (fun j ↦ mul_lt_mul_of_pos_left (hprop' m j).2.1 (by norm_num)) (hcov' m)
        _ = ENNReal.ofReal (5 ^ s) * ∑' j : J m, ENNReal.ofReal (r' m j ^ s) := by
            rw [← ENNReal.tsum_mul_left]
            refine tsum_congr fun j ↦ ?_
            rw [Real.mul_rpow (by norm_num) (hprop' m j).1.le, ENNReal.ofReal_mul h5s_pos.le]
    calc
      openBallHausdorffMeasure s E
        = liminf (fun m ↦ openBallHausdorffContent (5 * δ m) s E) atTop := h5δ_lim.liminf_eq.symm
      _ ≤ liminf (fun m ↦ ENNReal.ofReal (5 ^ s) *
            ∑' j : J m, ENNReal.ofReal (r' m j ^ s)) atTop :=
          liminf_le_liminf (Eventually.of_forall hbound) (by isBoundedDefault)
      _ = ENNReal.ofReal (5 ^ s) *
            liminf (fun m ↦ ∑' j : J m, ENNReal.ofReal (r' m j ^ s)) atTop :=
          ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top
  have h10_lim : μH[s] E ≤
      ENNReal.ofReal (10 ^ s) * liminf (fun m ↦ ∑' j : J m, ENNReal.ofReal (r' m j ^ s)) atTop := by
    have h10 : ENNReal.ofReal (2 ^ s) * ENNReal.ofReal (5 ^ s) = ENNReal.ofReal (10 ^ s) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two s),
        ← Real.mul_rpow zero_le_two (by norm_num)]
      norm_num
    calc
      μH[s] E ≤ ENNReal.ofReal (2 ^ s) * openBallHausdorffMeasure s E :=
        hausdorffMeasure_le_mul_openBallHausdorffMeasure hs E
      _ ≤ ENNReal.ofReal (2 ^ s) * (ENNReal.ofReal (5 ^ s) *
            liminf (fun m ↦ ∑' j : J m, ENNReal.ofReal (r' m j ^ s)) atTop) :=
        mul_le_mul_of_nonneg_left h5_lim zero_le
      _ = ENNReal.ofReal (10 ^ s) *
            liminf (fun m ↦ ∑' j : J m, ENNReal.ofReal (r' m j ^ s)) atTop := by
        rw [← mul_assoc, h10]
  exact ⟨I, x, r, J, x', r', hprop, hcov, hprop', hdisj', hcov', hlim_sum, h5_lim, h10_lim⟩

/-- Vitali Hausdorff liminf covering lemma on any $\sigma$-finite open-ball Ahlfors-regular Borel
metric space: separability is deduced automatically from open-ball Ahlfors regularity and
$\sigma$-finiteness. -/
theorem exists_vitali_covering_seq_hausdorffMeasure_le {μ : Measure X} [SigmaFinite μ]
    {q C r₀ : ℝ} (hμ : IsOpenBallAhlforsRegularWith μ q C r₀)
    (E : Set X) {s δ₀ : ℝ} (hs : 0 < s) (hδ₀ : 0 < δ₀) :
    ∃ (I : ℕ → Set ℕ) (x : ∀ m, I m → X) (r : ∀ m, I m → ℝ)
      (J : ℕ → Set ℕ) (x' : ∀ m, J m → X) (r' : ∀ m, J m → ℝ),
      (∀ m (i : I m), 0 < r m i ∧ r m i < min δ₀ (1 / (m + 1 : ℝ)) ∧
        (Metric.ball (x m i) (r m i) ∩ E).Nonempty) ∧
      (∀ m, E ⊆ ⋃ i : I m, Metric.ball (x m i) (r m i)) ∧
      (∀ m (j : J m), 0 < r' m j ∧ r' m j < min δ₀ (1 / (m + 1 : ℝ)) ∧
        (Metric.ball (x' m j) (r' m j) ∩ E).Nonempty) ∧
      (∀ m, Pairwise (Disjoint on fun j : J m ↦ Metric.ball (x' m j) (r' m j))) ∧
      (∀ m, E ⊆ ⋃ j : J m, Metric.ball (x' m j) (5 * r' m j)) ∧
      Tendsto (fun m ↦ ∑' i : I m, ENNReal.ofReal (r m i ^ s)) atTop
        (𝓝 (openBallHausdorffMeasure s E)) ∧
      openBallHausdorffMeasure s E ≤
        ENNReal.ofReal (5 ^ s) *
          liminf (fun m ↦ ∑' j : J m, ENNReal.ofReal (r' m j ^ s)) atTop ∧
      μH[s] E ≤
        ENNReal.ofReal (10 ^ s) *
          liminf (fun m ↦ ∑' j : J m, ENNReal.ofReal (r' m j ^ s)) atTop := by
  have : SeparableSpace X := hμ.separableSpace
  exact exists_vitali_covering_seq_of_isSeparable (IsSeparable.of_separableSpace E) hs hδ₀

end ComparabilityAndVitali

end MeasureTheory

/-! ### Open-Ball Ahlfors Regularity of `UnitAddTorus (Fin d)` -/

namespace UnitAddTorus

open MeasureTheory

/-- Exact volume of an open $\ell^\infty$-ball of radius $0 < r < 1/2$ in the $d$-dimensional unit
torus `UnitAddTorus (Fin d)`. -/
theorem volume_ball_eq {d : ℕ} (x : UnitAddTorus (Fin d)) {r : ℝ} (hr : 0 < r) (hr_lt : r < 1 / 2) :
    volume (Metric.ball x r) = ENNReal.ofReal ((2 * r) ^ d) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [_root_.ball_pi x hr, volume_pi_pi]
  have hcoord : ∀ i : Fin d, volume (Metric.ball (x i) r) = ENNReal.ofReal (2 * r) := fun i ↦ by
    rw [← measure_congr AddCircle.closedBall_ae_eq_ball, AddCircle.volume_closedBall,
      min_eq_right (by linarith)]
  simp_rw [hcoord]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow (mul_nonneg zero_le_two hr.le)]

/-- The standard product Haar measure `volume` on the $d$-dimensional unit torus
`UnitAddTorus (Fin d)` is open-ball Ahlfors $(d, 2^d)$-regular up to scale $1/2$. -/
theorem isOpenBallAhlforsRegularWith_volume (d : ℕ) :
    IsOpenBallAhlforsRegularWith (volume : Measure (UnitAddTorus (Fin d))) d (2 ^ d) (1 / 2) := by
  refine ⟨Nat.cast_nonneg d, one_le_pow₀ (by norm_num), by norm_num, fun x r hr hr_lt ↦ ?_⟩
  rw [volume_ball_eq x hr hr_lt, Real.rpow_natCast, mul_pow]
  have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  have hinv_le : ((2 : ℝ) ^ d)⁻¹ ≤ (2 : ℝ) ^ d := (inv_le_one_of_one_le₀ hpow_ge).trans hpow_ge
  exact ⟨ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hinv_le (pow_nonneg hr.le d)), le_rfl⟩

end UnitAddTorus

/-! ### Inverse-Distance Kernel Ball Lower Bound and Contact-Set Dimension -/

namespace MeasureTheory

section ContactSetDimension

/-- Inverse-distance kernel lower bound on open balls in an open-ball Ahlfors-regular space:
for any $x_0 \in X$, $0 < r < r_0$, $y \in B(x_0, r)$, and $\gamma \ge 0$,
$C^{-1} (2 r)^{-\gamma} r^q \le \int_{B(x_0, r)} d(x, y)^{-\gamma} \, d\mu(x)$. -/
theorem lintegral_inv_dist_rpow_ge_of_isOpenBallAhlforsRegularWith
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {q C r₀ : ℝ} (hμ : IsOpenBallAhlforsRegularWith μ q C r₀)
    {x₀ y : X} {r γ : ℝ} (hr : 0 < r) (hr₀ : r < r₀) (hy : y ∈ Metric.ball x₀ r) (hγ : 0 ≤ γ) :
    ENNReal.ofReal (C⁻¹ * (2 * r) ^ (-γ) * r ^ q) ≤
      ∫⁻ x in Metric.ball x₀ r, (ENNReal.ofReal (dist x y))⁻¹ ^ γ ∂μ := by
  have h2r_pos : 0 < 2 * r := mul_pos zero_lt_two hr
  have hpow_eq : ENNReal.ofReal ((2 * r) ^ (-γ)) = (ENNReal.ofReal (2 * r))⁻¹ ^ γ := by
    rw [Real.rpow_neg h2r_pos.le,
      ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos h2r_pos γ),
      ← ENNReal.ofReal_rpow_of_pos h2r_pos, ENNReal.inv_rpow]
  have hpt : ∀ x ∈ Metric.ball x₀ r,
      ENNReal.ofReal ((2 * r) ^ (-γ)) ≤ (ENNReal.ofReal (dist x y))⁻¹ ^ γ := fun x hx ↦ by
    rw [hpow_eq]
    have hdist : dist x y ≤ 2 * r := by
      linarith [dist_triangle_right x y x₀, Metric.mem_ball.mp hx, Metric.mem_ball.mp hy]
    exact ENNReal.rpow_le_rpow
      (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hdist)) hγ
  calc
    ENNReal.ofReal (C⁻¹ * (2 * r) ^ (-γ) * r ^ q)
      = ENNReal.ofReal ((2 * r) ^ (-γ)) * ENNReal.ofReal (C⁻¹ * r ^ q) := by
        rw [show C⁻¹ * (2 * r) ^ (-γ) * r ^ q = (2 * r) ^ (-γ) * (C⁻¹ * r ^ q) by ring,
          ENNReal.ofReal_mul (Real.rpow_nonneg h2r_pos.le (-γ))]
    _ ≤ ENNReal.ofReal ((2 * r) ^ (-γ)) * μ (Metric.ball x₀ r) :=
        mul_le_mul_of_nonneg_left (hμ.le_measure_ball x₀ hr hr₀) zero_le
    _ = ∫⁻ _ in Metric.ball x₀ r, ENNReal.ofReal ((2 * r) ^ (-γ)) ∂μ :=
        (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ x in Metric.ball x₀ r, (ENNReal.ofReal (dist x y))⁻¹ ^ γ ∂μ :=
        setLIntegral_mono' Metric.isOpen_ball.measurableSet hpt

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [PseudoMetricSpace Y]

private theorem lintegral_sq_ge_of_holder_invDist_ball
    {μ : Measure X} {q C r₀ α C_H c δ₀ : ℝ} {K : Set Y} {u : X → Y} {g : X → ℝ}
    (hμ : IsOpenBallAhlforsRegularWith μ q C r₀) (hK : IsClosed K) (hμS : μ (u ⁻¹' K) = 0)
    (hα : 0 < α) (hCH : 0 < C_H) (hHolder : ∀ x y : X, dist (u x) (u y) ≤ C_H * dist x y ^ α)
    (hc : 0 < c) (hδ₀ : 0 < δ₀)
    (hinv : ∀ᵐ x ∂μ, 0 < Metric.infDist (u x) K → Metric.infDist (u x) K < δ₀ →
      c / Metric.infDist (u x) K ≤ |g x|)
    {x₀ : X} {r : ℝ} (hr : 0 < r) (hr_lt : r < min r₀ ((δ₀ / C_H) ^ (1 / α) / 2))
    (hmeet : (Metric.ball x₀ r ∩ (u ⁻¹' K)).Nonempty) :
    ENNReal.ofReal (c ^ 2 / (C * C_H ^ 2 * 2 ^ (2 * α))) * ENNReal.ofReal (r ^ (q - 2 * α)) ≤
      ∫⁻ x in Metric.ball x₀ r, ENNReal.ofReal (g x ^ 2) ∂μ := by
  obtain ⟨y, hy_ball, hy_K⟩ := hmeet
  have hr₀ : r < r₀ := hr_lt.trans_le (min_le_left _ _)
  have h2r_lt : C_H * (2 * r) ^ α < δ₀ := by
    have h1 : 2 * r < (δ₀ / C_H) ^ (1 / α) := by linarith [hr_lt.trans_le (min_le_right _ _)]
    have h2 := Real.rpow_lt_rpow (by positivity) h1 hα
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one] at h2
    exact (lt_div_iff₀' hCH).mp h2
  have hnotmem_ae : ∀ᵐ x ∂μ, x ∉ u ⁻¹' K := by
    rw [ae_iff]
    convert hμS using 2
    ext x; simp
  have hae_ball : ∀ᵐ x ∂(μ.restrict (Metric.ball x₀ r)),
      ENNReal.ofReal ((c / C_H) ^ 2) * (ENNReal.ofReal (dist x y))⁻¹ ^ (2 * α) ≤
        ENNReal.ofReal (g x ^ 2) := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
      ae_restrict_of_ae hnotmem_ae, ae_restrict_of_ae hinv] with x hx_ball hx_notK hx_inv
    have hinf_pos : 0 < Metric.infDist (u x) K :=
      (hK.notMem_iff_infDist_pos ⟨u y, hy_K⟩).mp hx_notK
    have hdist_lt : dist x y < 2 * r := by
      linarith [dist_triangle_right x y x₀, Metric.mem_ball.mp hx_ball, Metric.mem_ball.mp hy_ball]
    have hinf_le : Metric.infDist (u x) K ≤ C_H * dist x y ^ α :=
      (Metric.infDist_le_dist_of_mem (show u y ∈ K from hy_K)).trans (hHolder x y)
    have hinf_lt : Metric.infDist (u x) K < δ₀ :=
      hinf_le.trans_lt ((mul_lt_mul_of_pos_left
        (Real.rpow_lt_rpow dist_nonneg hdist_lt hα) hCH).trans h2r_lt)
    have hd_pos : 0 < dist x y := by
      by_contra hd0
      have hd_eq : dist x y = 0 := le_antisymm (not_lt.mp hd0) dist_nonneg
      rw [hd_eq, Real.zero_rpow hα.ne', mul_zero] at hinf_le
      exact hinf_pos.not_ge hinf_le
    have hg_ge : c / (C_H * dist x y ^ α) ≤ |g x| :=
      (div_le_div_of_nonneg_left hc.le hinf_pos hinf_le).trans (hx_inv hinf_pos hinf_lt)
    have hsq : (c / C_H) ^ 2 * (dist x y)⁻¹ ^ (2 * α) ≤ g x ^ 2 := by
      have h1 : (c / (C_H * dist x y ^ α)) ^ 2 ≤ g x ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (by positivity) hg_ge 2
      refine (le_of_eq ?_).trans h1
      have hpow : (dist x y)⁻¹ ^ (2 * α) = ((dist x y ^ α) ^ 2)⁻¹ := by
        rw [mul_comm, Real.rpow_mul (inv_nonneg.mpr hd_pos.le), Real.rpow_two,
          Real.inv_rpow hd_pos.le, inv_pow]
      rw [hpow]
      field_simp [hCH.ne', (Real.rpow_pos_of_pos hd_pos α).ne']
    calc
      ENNReal.ofReal ((c / C_H) ^ 2) * (ENNReal.ofReal (dist x y))⁻¹ ^ (2 * α)
        = ENNReal.ofReal ((c / C_H) ^ 2 * (dist x y)⁻¹ ^ (2 * α)) := by
          rw [← ENNReal.ofReal_inv_of_pos hd_pos,
            ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hd_pos),
            ← ENNReal.ofReal_mul (sq_nonneg _)]
      _ ≤ ENNReal.ofReal (g x ^ 2) := ENNReal.ofReal_le_ofReal hsq
  have hker := lintegral_inv_dist_rpow_ge_of_isOpenBallAhlforsRegularWith hμ hr hr₀ hy_ball
    (by positivity : (0 : ℝ) ≤ 2 * α)
  have hC := hμ.C_pos
  have hκ_pos : 0 < c ^ 2 / (C * C_H ^ 2 * 2 ^ (2 * α)) := by positivity
  have hcoeff : c ^ 2 / (C * C_H ^ 2 * 2 ^ (2 * α)) * r ^ (q - 2 * α) =
      (c / C_H) ^ 2 * (C⁻¹ * (2 * r) ^ (-(2 * α)) * r ^ q) := by
    have h2a_ne : (2 : ℝ) ^ (2 * α) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two (2 * α)).ne'
    have hra_ne : r ^ (2 * α) ≠ 0 := (Real.rpow_pos_of_pos hr (2 * α)).ne'
    rw [Real.rpow_neg (mul_nonneg zero_le_two hr.le), Real.mul_rpow zero_le_two hr.le, mul_inv,
      Real.rpow_sub hr, div_eq_mul_inv]
    field_simp [hC.ne', hCH.ne', h2a_ne, hra_ne]
  calc
    ENNReal.ofReal (c ^ 2 / (C * C_H ^ 2 * 2 ^ (2 * α))) * ENNReal.ofReal (r ^ (q - 2 * α))
      = ENNReal.ofReal ((c / C_H) ^ 2) *
          ENNReal.ofReal (C⁻¹ * (2 * r) ^ (-(2 * α)) * r ^ q) := by
        rw [← ENNReal.ofReal_mul hκ_pos.le, hcoeff, ENNReal.ofReal_mul (sq_nonneg _)]
    _ ≤ ENNReal.ofReal ((c / C_H) ^ 2) *
          ∫⁻ x in Metric.ball x₀ r, (ENNReal.ofReal (dist x y))⁻¹ ^ (2 * α) ∂μ :=
        mul_le_mul_of_nonneg_left hker zero_le
    _ = ∫⁻ x in Metric.ball x₀ r,
          ENNReal.ofReal ((c / C_H) ^ 2) * (ENNReal.ofReal (dist x y))⁻¹ ^ (2 * α) ∂μ :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ x in Metric.ball x₀ r, ENNReal.ofReal (g x ^ 2) ∂μ := lintegral_mono_ae hae_ball

/-- Quantitative $(q - 2\alpha)$-dimensional Hausdorff measure bound for the contact set
$u^{-1}(K)$ of a globally $\alpha$-Hölder map $u : X \to Y$ into a pseudometric space with closed
target $K \subseteq Y$ whenever $\mu(u^{-1}(K)) = 0$ and a function $g : X \to \mathbb{R}$
dominates $c / \mathrm{dist}(u(x), K)$ near $K$. -/
theorem hausdorffMeasure_contactSet_le_of_holder_invDist
    {μ : Measure X} {q C r₀ α C_H c δ₀ : ℝ} {K : Set Y} {u : X → Y} {g : X → ℝ}
    (hμ : IsOpenBallAhlforsRegularWith μ q C r₀) (hK : IsClosed K)
    (hμS : μ (u ⁻¹' K) = 0)
    (hα : 0 < α) (hCH : 0 < C_H) (hHolder : ∀ x y : X, dist (u x) (u y) ≤ C_H * dist x y ^ α)
    (hs : 0 < q - 2 * α) (hc : 0 < c) (hδ₀ : 0 < δ₀)
    (hinv : ∀ᵐ x ∂μ, 0 < Metric.infDist (u x) K → Metric.infDist (u x) K < δ₀ →
      c / Metric.infDist (u x) K ≤ |g x|) :
    μH[q - 2 * α] (u ⁻¹' K) ≤
      ENNReal.ofReal (5 ^ (q - 2 * α) * 2 ^ q * C * C_H ^ 2 / c ^ 2) *
        ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ := by
  set s : ℝ := q - 2 * α
  set A : ℝ := 5 ^ s * 2 ^ q * C * C_H ^ 2 / c ^ 2
  have hC := hμ.C_pos
  have hA_pos : 0 < A := by positivity
  by_cases hgtop : ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ = ⊤
  · rw [hgtop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hA_pos).ne']; exact le_top
  set κ : ℝ := c ^ 2 / (C * C_H ^ 2 * 2 ^ (2 * α))
  have hκ_pos : 0 < κ := by positivity
  set ρ₀ : ℝ := min r₀ ((δ₀ / C_H) ^ (1 / α) / 2)
  have hρ₀_pos : 0 < ρ₀ := lt_min hμ.r₀_pos (by positivity)
  let rm : ℕ → ℝ := fun m ↦ min (ρ₀ / 2) (1 / (10 * (m + 1 : ℝ)))
  have hrm_pos : ∀ m, 0 < rm m := fun m ↦ lt_min (half_pos hρ₀_pos) (by positivity)
  have hrm_lt : ∀ m, rm m < ρ₀ := fun m ↦ (min_le_left _ _).trans_lt (half_lt_self hρ₀_pos)
  have hvitali : ∀ m : ℕ, ∃ G : Set X, G ⊆ u ⁻¹' K ∧ G.Countable ∧
      u ⁻¹' K ⊆ ⋃ z ∈ G, Metric.ball z (5 * rm m) ∧
      ENNReal.ofReal κ * ∑' z : G, ENNReal.ofReal (rm m ^ s) ≤
        ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ := fun m ↦ by
    obtain ⟨G, hG_sub, hG_disj, hG_cov⟩ :=
      Vitali.exists_disjoint_subfamily_covering_enlargement_ball (u ⁻¹' K) id
        (fun _ ↦ rm m) (rm m) (fun _ _ ↦ le_rfl) 5 (by norm_num)
    have hcov_m : u ⁻¹' K ⊆ ⋃ z ∈ G, Metric.ball z (5 * rm m) := fun y hy ↦ by
      obtain ⟨z, hzG, hsub⟩ := hG_cov y hy
      exact mem_biUnion hzG (hsub (Metric.mem_ball_self (hrm_pos m)))
    have htsum_le : ∑' z : G, ENNReal.ofReal κ * ENNReal.ofReal (rm m ^ s) ≤
        ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ := by
      rw [tsum_eq_iSup_sum]
      refine iSup_le fun F ↦ ?_
      have hF_disj : (F : Set G).PairwiseDisjoint (fun z : G ↦ Metric.ball z.val (rm m)) :=
        fun a _ b _ hab ↦ hG_disj a.property b.property (Subtype.coe_ne_coe.mpr hab)
      calc
        ∑ z ∈ F, ENNReal.ofReal κ * ENNReal.ofReal (rm m ^ s)
          ≤ ∑ z ∈ F, ∫⁻ x in Metric.ball z.val (rm m), ENNReal.ofReal (g x ^ 2) ∂μ :=
            Finset.sum_le_sum fun z _ ↦ lintegral_sq_ge_of_holder_invDist_ball hμ hK hμS hα hCH
              hHolder hc hδ₀ hinv (hrm_pos m) (hrm_lt m)
              ⟨z.val, Metric.mem_ball_self (hrm_pos m), hG_sub z.property⟩
        _ = ∫⁻ x in ⋃ z ∈ F, Metric.ball z.val (rm m), ENNReal.ofReal (g x ^ 2) ∂μ :=
            (lintegral_biUnion_finset hF_disj
              (fun _ _ ↦ Metric.isOpen_ball.measurableSet) _).symm
        _ ≤ ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ := setLIntegral_le_lintegral _ _
    have hG_cnt : G.Countable := by
      have hsupp_cnt := Summable.countable_support_ennreal
        (htsum_le.trans_lt (lt_top_iff_ne_top.mpr hgtop)).ne
      have hpos_term : ENNReal.ofReal κ * ENNReal.ofReal (rm m ^ s) ≠ 0 :=
        mul_ne_zero (ENNReal.ofReal_pos.mpr hκ_pos).ne'
          (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (hrm_pos m) s)).ne'
      have hsupp_univ :
          Function.support (fun _ : G ↦ ENNReal.ofReal κ * ENNReal.ofReal (rm m ^ s)) = Set.univ :=
        eq_univ_iff_forall.mpr fun _ ↦ hpos_term
      exact countable_univ_iff.mp (hsupp_univ ▸ hsupp_cnt)
    rw [ENNReal.tsum_mul_left] at htsum_le
    exact ⟨G, hG_sub, hG_cnt, hcov_m, htsum_le⟩
  choose G _ hG_cnt hG_cov hG_sum using hvitali
  have : ∀ m, Countable (G m) := fun m ↦ (hG_cnt m).to_subtype
  have h10r_zero : Tendsto (fun m ↦ ENNReal.ofReal (10 * rm m)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ 10 * rm m) atTop (𝓝 0) :=
      squeeze_zero (fun m ↦ by positivity) (fun m ↦ by
        calc
          10 * rm m ≤ 10 * (1 / (10 * (m + 1 : ℝ))) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
          _ = 1 / (m + 1 : ℝ) := by field_simp)
        tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h1
  have hdiam_le : ∀ m (z : G m),
      Metric.ediam (Metric.ball z.val (5 * rm m)) ≤ ENNReal.ofReal (10 * rm m) := fun m z ↦
    (ediam_ball_le_ofReal_two_mul z.val _).trans_eq (by congr 1; ring)
  have hcov_sub : ∀ m, u ⁻¹' K ⊆ ⋃ z : G m, Metric.ball z.val (5 * rm m) := fun m y hy ↦ by
    obtain ⟨z, hzG, hzb⟩ := mem_iUnion₂.mp (hG_cov m hy)
    exact mem_iUnion.mpr ⟨⟨z, hzG⟩, hzb⟩
  have hconst_eq : ENNReal.ofReal (10 ^ s) * (ENNReal.ofReal κ)⁻¹ = ENNReal.ofReal A := by
    rw [← ENNReal.ofReal_inv_of_pos hκ_pos, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) s)]
    congr 1
    have h2_eq : (10 : ℝ) ^ s * 2 ^ (2 * α) = 5 ^ s * 2 ^ q := by
      rw [show (10 : ℝ) = 5 * 2 by norm_num, Real.mul_rpow (by norm_num) zero_le_two,
        mul_assoc, ← Real.rpow_add zero_lt_two, show s + 2 * α = q by dsimp [s]; ring]
    have h2a_ne : (2 : ℝ) ^ (2 * α) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two (2 * α)).ne'
    dsimp [κ, A]
    calc
      10 ^ s * (c ^ 2 / (C * C_H ^ 2 * 2 ^ (2 * α)))⁻¹
        = (10 ^ s * 2 ^ (2 * α)) * C * C_H ^ 2 / c ^ 2 := by
          field_simp [hC.ne', hCH.ne', h2a_ne, hc.ne']
      _ = 5 ^ s * 2 ^ q * C * C_H ^ 2 / c ^ 2 := by rw [h2_eq]
  have hterm_m : ∀ m, ∑' z : G m, Metric.ediam (Metric.ball z.val (5 * rm m)) ^ s ≤
      ENNReal.ofReal A * ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ := fun m ↦ by
    have hsum_div : ∑' z : G m, ENNReal.ofReal (rm m ^ s) ≤
        (ENNReal.ofReal κ)⁻¹ * ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ := by
      calc
        ∑' z : G m, ENNReal.ofReal (rm m ^ s)
          = (ENNReal.ofReal κ)⁻¹ * (ENNReal.ofReal κ * ∑' z : G m, ENNReal.ofReal (rm m ^ s)) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hκ_pos).ne'
              ENNReal.ofReal_ne_top, one_mul]
        _ ≤ (ENNReal.ofReal κ)⁻¹ * ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ :=
            mul_le_mul_of_nonneg_left (hG_sum m) zero_le
    calc
      ∑' z : G m, Metric.ediam (Metric.ball z.val (5 * rm m)) ^ s
        ≤ ∑' z : G m, ENNReal.ofReal (10 * rm m) ^ s :=
          tsum_le_tsum fun z ↦ ENNReal.rpow_le_rpow (hdiam_le m z) hs.le
      _ = ENNReal.ofReal (10 ^ s) * ∑' z : G m, ENNReal.ofReal (rm m ^ s) := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun _ ↦ ?_
          rw [ENNReal.ofReal_rpow_of_pos (mul_pos (by norm_num) (hrm_pos m)),
            Real.mul_rpow (by norm_num) (hrm_pos m).le,
            ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) s)]
      _ ≤ ENNReal.ofReal (10 ^ s) *
            ((ENNReal.ofReal κ)⁻¹ * ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ) :=
          mul_le_mul_of_nonneg_left hsum_div zero_le
      _ = ENNReal.ofReal A * ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ := by rw [← mul_assoc, hconst_eq]
  calc
    μH[s] (u ⁻¹' K)
      ≤ liminf (fun m ↦ ∑' z : G m, Metric.ediam (Metric.ball z.val (5 * rm m)) ^ s) atTop :=
        Measure.hausdorffMeasure_le_liminf_tsum s (u ⁻¹' K)
          (fun m ↦ ENNReal.ofReal (10 * rm m)) h10r_zero
          (fun m (z : G m) ↦ Metric.ball z.val (5 * rm m))
          (Eventually.of_forall hdiam_le) (Eventually.of_forall hcov_sub)
    _ ≤ ENNReal.ofReal A * ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ :=
        liminf_le_of_frequently_le' (Eventually.of_forall hterm_m).frequently

/-- Finiteness of the $(q - 2\alpha)$-dimensional Hausdorff measure of the contact set $u^{-1}(K)$
under open-ball Ahlfors $q$-regularity, global $\alpha$-Hölder continuity, $\mu(u^{-1}(K)) = 0$,
and an $L^2$-integrable inverse-distance bound near the closed set $K$. -/
theorem hausdorffMeasure_contactSet_lt_top_of_holder_invDist_L2
    {μ : Measure X} {q C r₀ α C_H c δ₀ : ℝ} {K : Set Y} {u : X → Y} {g : X → ℝ}
    (hμ : IsOpenBallAhlforsRegularWith μ q C r₀) (hK : IsClosed K) (hμS : μ (u ⁻¹' K) = 0)
    (hα : 0 < α) (hCH : 0 < C_H) (hHolder : ∀ x y : X, dist (u x) (u y) ≤ C_H * dist x y ^ α)
    (hs : 0 < q - 2 * α) (hc : 0 < c) (hδ₀ : 0 < δ₀)
    (hinv : ∀ᵐ x ∂μ, 0 < Metric.infDist (u x) K → Metric.infDist (u x) K < δ₀ →
      c / Metric.infDist (u x) K ≤ |g x|)
    (hgL2 : ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ < ⊤) :
    μH[q - 2 * α] (u ⁻¹' K) < ⊤ :=
  (hausdorffMeasure_contactSet_le_of_holder_invDist
    hμ hK hμS hα hCH hHolder hs hc hδ₀ hinv).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgL2)

/-- Hausdorff dimension upper bound $\dim_{\mathrm{H}}(u^{-1}(K)) \le q - 2\alpha$ for the contact
set of a globally $\alpha$-Hölder map with $L^2$-controlled inverse-distance blow-up on an
open-ball Ahlfors $q$-regular Borel metric space. -/
theorem dimH_contactSet_le_of_holder_invDist_L2
    {μ : Measure X} {q C r₀ α C_H c δ₀ : ℝ} {K : Set Y} {u : X → Y} {g : X → ℝ}
    (hμ : IsOpenBallAhlforsRegularWith μ q C r₀) (hK : IsClosed K) (hμS : μ (u ⁻¹' K) = 0)
    (hα : 0 < α) (hCH : 0 < C_H) (hHolder : ∀ x y : X, dist (u x) (u y) ≤ C_H * dist x y ^ α)
    (hs : 0 < q - 2 * α) (hc : 0 < c) (hδ₀ : 0 < δ₀)
    (hinv : ∀ᵐ x ∂μ, 0 < Metric.infDist (u x) K → Metric.infDist (u x) K < δ₀ →
      c / Metric.infDist (u x) K ≤ |g x|)
    (hgL2 : ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ < ⊤) :
    dimH (u ⁻¹' K) ≤ ENNReal.ofReal (q - 2 * α) := by
  have hlt := hausdorffMeasure_contactSet_lt_top_of_holder_invDist_L2 hμ hK hμS hα hCH hHolder hs
    hc hδ₀ hinv hgL2
  let s' : ℝ≥0 := ⟨q - 2 * α, hs.le⟩
  rw [show ENNReal.ofReal (q - 2 * α) = (s' : ℝ≥0∞) from ENNReal.ofReal_eq_coe_nnreal hs.le]
  exact dimH_le_of_hausdorffMeasure_ne_top (d := s') hlt.ne

/-- Contact-set Hausdorff dimension bound on the $3$-dimensional unit torus `UnitAddTorus (Fin 3)`:
for a $C^{1/2}$-Hölder map $u$ with null contact set and $L^2$-controlled inverse-distance blow-up
near a closed set $K$, one has $\dim_{\mathrm{H}}(u^{-1}(K)) \le 2$. -/
theorem dimH_contactSet_le_two_torus3
    {C_H c δ₀ : ℝ} {K : Set Y} {u : UnitAddTorus (Fin 3) → Y} {g : UnitAddTorus (Fin 3) → ℝ}
    (hK : IsClosed K) (hμS : volume (u ⁻¹' K) = 0) (hCH : 0 < C_H)
    (hHolder : ∀ x y : UnitAddTorus (Fin 3), dist (u x) (u y) ≤ C_H * dist x y ^ (1 / 2 : ℝ))
    (hc : 0 < c) (hδ₀ : 0 < δ₀)
    (hinv : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin 3))),
      0 < Metric.infDist (u x) K → Metric.infDist (u x) K < δ₀ →
        c / Metric.infDist (u x) K ≤ |g x|)
    (hgL2 : ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂(volume : Measure (UnitAddTorus (Fin 3))) < ⊤) :
    dimH (u ⁻¹' K) ≤ 2 := by
  have hle := dimH_contactSet_le_of_holder_invDist_L2
    (UnitAddTorus.isOpenBallAhlforsRegularWith_volume 3) hK hμS (by norm_num : (0 : ℝ) < 1 / 2)
    hCH hHolder (by norm_num : (0 : ℝ) < (3 : ℕ) - 2 * (1 / 2)) hc hδ₀ hinv hgL2
  exact hle.trans_eq (by norm_num)

/-- Contact-set Hausdorff dimension vanishing on the $2$-dimensional unit torus
`UnitAddTorus (Fin 2)`: if $u$ is $\beta$-Hölder for every $\beta \in (0, 1)$, has null contact
set, and satisfies an $L^2$-controlled inverse-distance blow-up bound near a closed set $K$, then
$\dim_{\mathrm{H}}(u^{-1}(K)) = 0$. -/
theorem dimH_contactSet_eq_zero_torus2
    {c δ₀ : ℝ} {K : Set Y} {u : UnitAddTorus (Fin 2) → Y} {g : UnitAddTorus (Fin 2) → ℝ}
    (hK : IsClosed K) (hμS : volume (u ⁻¹' K) = 0)
    (hHolder : ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∃ C_β > 0,
      ∀ x y : UnitAddTorus (Fin 2), dist (u x) (u y) ≤ C_β * dist x y ^ β)
    (hc : 0 < c) (hδ₀ : 0 < δ₀)
    (hinv : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin 2))),
      0 < Metric.infDist (u x) K → Metric.infDist (u x) K < δ₀ →
        c / Metric.infDist (u x) K ≤ |g x|)
    (hgL2 : ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂(volume : Measure (UnitAddTorus (Fin 2))) < ⊤) :
    dimH (u ⁻¹' K) = 0 := by
  refine le_antisymm ?_ zero_le
  by_contra hnot
  have hpos : 0 < dimH (u ⁻¹' K) := pos_iff_ne_zero.mpr (not_le.mp hnot).ne'
  obtain ⟨a, -, ha_pos, ha_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hpos
  set ε : ℝ := min a 1
  have hε_pos : 0 < ε := lt_min (ENNReal.ofReal_pos.mp ha_pos) zero_lt_one
  have hε_le1 : ε ≤ 1 := min_le_right _ _
  have hε_lt : ENNReal.ofReal ε < dimH (u ⁻¹' K) :=
    (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_lt ha_lt
  set β : ℝ := 1 - ε / 2
  have hβ_mem : β ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [β]; linarith, by dsimp [β]; linarith⟩
  obtain ⟨C_β, hCβ_pos, hβ_hold⟩ := hHolder β hβ_mem
  have hle := dimH_contactSet_le_of_holder_invDist_L2
    (UnitAddTorus.isOpenBallAhlforsRegularWith_volume 2) hK hμS hβ_mem.1 hCβ_pos hβ_hold
    (by dsimp [β]; norm_num; linarith) hc hδ₀ hinv hgL2
  rw [show ((2 : ℕ) : ℝ) - 2 * β = ε by dsimp [β]; ring] at hle
  exact hε_lt.not_ge hle

end ContactSetDimension

/-! ### Nontrivial Positive and Negative Sharpness Witnesses -/

section Witnesses

private theorem volume_unitAddCircle_singleton_zero :
    (volume : Measure UnitAddCircle) ({0} : Set UnitAddCircle) = 0 := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [← Metric.closedBall_zero, AddCircle.volume_closedBall]
  simp

private theorem volume_unitAddTorus_univ (d : ℕ) :
    (volume : Measure (UnitAddTorus (Fin d))) Set.univ = 1 := by
  rw [volume_pi, Measure.pi_univ]
  simp

private theorem volume_unitAddTorus_coord_eq_zero {d : ℕ} (j : Fin d) :
    (volume : Measure (UnitAddTorus (Fin d))) {x | x j = 0} = 0 := by
  classical
  have hset : {x : UnitAddTorus (Fin d) | x j = 0} =
      Set.univ.pi (fun i : Fin d ↦ if i = j then ({0} : Set UnitAddCircle) else Set.univ) := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_univ_pi]
    constructor
    · intro hx i; by_cases hi : i = j <;> simp [hi, hx]
    · intro hx; simpa using hx j
  rw [hset, volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

private theorem le_dimH_univ_unitAddTorus (d : ℕ) :
    (d : ℝ≥0∞) ≤ dimH (Set.univ : Set (UnitAddTorus (Fin d))) := by
  have hreg := (UnitAddTorus.isOpenBallAhlforsRegularWith_volume d).isAhlforsRegularUpTo
  have hle := hreg.measure_le_hausdorffMeasure (A := (Set.univ : Set (UnitAddTorus (Fin d))))
    subset_rfl
  rw [volume_unitAddTorus_univ] at hle
  have hne0 : (μH[(d : ℝ≥0)] : Measure (UnitAddTorus (Fin d))) Set.univ ≠ 0 := by
    intro h0
    rw [NNReal.coe_natCast] at h0
    rw [h0, mul_zero] at hle
    exact one_ne_zero (le_antisymm hle zero_le)
  simpa using le_dimH_of_hausdorffMeasure_ne_zero hne0

/-- Concrete Ahlfors regularity witness on `UnitAddTorus (Fin 2)`: `volume` is open-ball Ahlfors
$(2, 4)$-regular up to scale $1/2$ and assigns exact mass $1/4$ to the open ball $B(0, 1/4)$. -/
theorem isOpenBallAhlforsRegularWith_torus2_witness :
    IsOpenBallAhlforsRegularWith (volume : Measure (UnitAddTorus (Fin 2))) 2 4 (1 / 2) ∧
      volume (Metric.ball (0 : UnitAddTorus (Fin 2)) (1 / 4)) = ENNReal.ofReal (1 / 4) := by
  refine ⟨?_, by rw [UnitAddTorus.volume_ball_eq 0 (by norm_num) (by norm_num)]; norm_num⟩
  convert UnitAddTorus.isOpenBallAhlforsRegularWith_volume 2 using 1; norm_num

private theorem integrable_inv_sqrt_norm_unitAddCircle :
    Integrable (fun t : UnitAddCircle ↦ ‖t‖ ^ (-(1 / 2 : ℝ))) (volume : Measure UnitAddCircle) := by
  refine ⟨(continuous_norm.measurable.pow_const _).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hnn : ∀ t : UnitAddCircle,
      ‖‖t‖ ^ (-(1 / 2 : ℝ))‖ₑ = ENNReal.ofReal (‖t‖ ^ (-(1 / 2 : ℝ))) := fun t ↦
    Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg t) _)
  simp_rw [hnn]
  rw [← UnitAddCircle.lintegral_preimage (-(1 / 2 : ℝ)),
    show -(1 / 2 : ℝ) + 1 = 1 / 2 by ring]
  have hcongr : ∀ x ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2 : ℝ),
      ENNReal.ofReal (‖(x : UnitAddCircle)‖ ^ (-(1 / 2 : ℝ))) =
        ENNReal.ofReal (|x| ^ (-(1 / 2 : ℝ))) := fun x hx ↦ by
    rw [(AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr
      (by rw [abs_one, abs_le]; exact ⟨hx.1.le, hx.2⟩)]
  rw [setLIntegral_congr_fun measurableSet_Ioc hcongr,
    ← Ioc_union_Ioc_eq_Ioc (by norm_num : -(1 / 2 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hi_pos : IntervalIntegrable (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) volume 0 (1 / 2 : ℝ) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hpos_fin : ∫⁻ x in Ioc (0 : ℝ) (1 / 2 : ℝ), ENNReal.ofReal (|x| ^ (-(1 / 2 : ℝ))) ∂volume <
      ⊤ := by
    have hcp : ∀ x ∈ Ioc (0 : ℝ) (1 / 2 : ℝ),
        ENNReal.ofReal (|x| ^ (-(1 / 2 : ℝ))) = ‖x ^ (-(1 / 2 : ℝ))‖ₑ := fun x hx ↦ by
      rw [abs_of_pos hx.1, Real.eNorm_eq_ofReal (Real.rpow_nonneg hx.1.le _)]
    rw [setLIntegral_congr_fun measurableSet_Ioc hcp]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
      hi_pos).hasFiniteIntegral
  have hneg_fin : ∫⁻ x in Ioc (-(1 / 2 : ℝ)) 0, ENNReal.ofReal (|x| ^ (-(1 / 2 : ℝ))) ∂volume <
      ⊤ := by
    have hi_neg :
        IntervalIntegrable (fun x : ℝ ↦ (-x) ^ (-(1 / 2 : ℝ))) volume (-(1 / 2 : ℝ)) 0 := by
      simpa using
        ((IntervalIntegrable.iff_comp_neg (a := (0 : ℝ)) (b := (1 / 2 : ℝ))).mp hi_pos).symm
    have hcn : ∀ x ∈ Ioc (-(1 / 2 : ℝ)) 0,
        ENNReal.ofReal (|x| ^ (-(1 / 2 : ℝ))) = ‖(-x) ^ (-(1 / 2 : ℝ))‖ₑ := fun x hx ↦ by
      rw [abs_of_nonpos hx.2, Real.eNorm_eq_ofReal (Real.rpow_nonneg (neg_nonneg.mpr hx.2) _)]
    rw [setLIntegral_congr_fun measurableSet_Ioc hcn]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
      hi_neg).hasFiniteIntegral
  exact (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hneg_fin, hpos_fin⟩)

/-- Nontrivial positive contact-set witness on `UnitAddTorus (Fin 3)`: for the $C^{1/2}$-Hölder
map $u(x) = \max(d(x_0, 0), d(x_1, 0))^{1/2}$ with closed target $K = \{0\}$, the contact set is
the uncountable circle $\{x \in \mathbb{T}^3 : x_0 = 0 \land x_1 = 0\}$, satisfies all hypotheses
of `dimH_contactSet_le_two_torus3` with an explicit $L^2$ inverse-distance majorant, and hence has
Hausdorff dimension at most $2$. -/
theorem dimH_torus3_circle_contactSet_le_two :
    dimH {x : UnitAddTorus (Fin 3) | x 0 = 0 ∧ x 1 = 0} ≤ 2 := by
  let u : UnitAddTorus (Fin 3) → ℝ := fun x ↦ (max (dist (x 0) 0) (dist (x 1) 0)) ^ (1 / 2 : ℝ)
  let g : UnitAddTorus (Fin 3) → ℝ := fun x ↦ if u x = 0 then 0 else (u x)⁻¹
  have hpre : u ⁻¹' {(0 : ℝ)} = {x : UnitAddTorus (Fin 3) | x 0 = 0 ∧ x 1 = 0} := by
    ext x
    simp only [u, mem_preimage, mem_singleton_iff, Set.mem_ofPred_eq]
    rw [Real.rpow_eq_zero (le_max_of_le_left dist_nonneg) (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    exact ⟨fun h ↦ ⟨dist_le_zero.mp ((le_max_left _ _).trans_eq h),
      dist_le_zero.mp ((le_max_right _ _).trans_eq h)⟩, fun ⟨h0, h1⟩ ↦ by simp [h0, h1]⟩
  rw [← hpre]
  have hvol0 : volume (u ⁻¹' {(0 : ℝ)}) = 0 :=
    le_antisymm ((measure_mono (show u ⁻¹' {(0 : ℝ)} ⊆ {x | x 0 = 0} by
      rw [hpre]; exact fun _ hx ↦ hx.1)).trans_eq (volume_unitAddTorus_coord_eq_zero 0)) zero_le
  have hHolder : ∀ x y : UnitAddTorus (Fin 3),
      dist (u x) (u y) ≤ 1 * dist x y ^ (1 / 2 : ℝ) := fun x y ↦ by
    rw [one_mul, Real.dist_eq]
    set a : ℝ := max (dist (x 0) 0) (dist (x 1) 0)
    set b : ℝ := max (dist (y 0) 0) (dist (y 1) 0)
    have ha : 0 ≤ a := le_max_of_le_left dist_nonneg
    have hb : 0 ≤ b := le_max_of_le_left dist_nonneg
    have hab : |a - b| ≤ dist x y :=
      (abs_max_sub_max_le_max _ _ _ _).trans (max_le
        ((abs_dist_sub_le (x 0) (y 0) 0).trans (dist_le_pi_dist x y 0))
        ((abs_dist_sub_le (x 1) (y 1) 0).trans (dist_le_pi_dist x y 1)))
    have hsqrt_le : |a ^ (1 / 2 : ℝ) - b ^ (1 / 2 : ℝ)| ≤ |a - b| ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      have hsq : |Real.sqrt a - Real.sqrt b| ^ 2 ≤ |a - b| := by
        rw [sq_abs]
        rcases le_total a b with hle | hle
        · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
          nlinarith [Real.sqrt_le_sqrt hle, Real.sq_sqrt ha, Real.sq_sqrt hb,
            Real.sqrt_nonneg a, Real.sqrt_nonneg b]
        · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
          nlinarith [Real.sqrt_le_sqrt hle, Real.sq_sqrt ha, Real.sq_sqrt hb,
            Real.sqrt_nonneg a, Real.sqrt_nonneg b]
      exact (Real.sqrt_sq (abs_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt hsq)
    exact hsqrt_le.trans (Real.rpow_le_rpow (abs_nonneg _) hab (by norm_num))
  have hinv : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin 3))),
      0 < Metric.infDist (u x) {(0 : ℝ)} → Metric.infDist (u x) {(0 : ℝ)} < 1 →
        1 / Metric.infDist (u x) {(0 : ℝ)} ≤ |g x| := Eventually.of_forall fun x hpos _ ↦ by
    have hinf : Metric.infDist (u x) {(0 : ℝ)} = u x := by
      rw [Metric.infDist_singleton, Real.dist_eq, sub_zero,
        abs_of_nonneg (Real.rpow_nonneg (le_max_of_le_left dist_nonneg) _)]
    rw [hinf] at hpos ⊢
    simp only [g, ite_eq_right hpos.ne', abs_inv, abs_of_pos hpos, one_div, le_rfl]
  have hgL2 : ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂(volume : Measure (UnitAddTorus (Fin 3))) < ⊤ := by
    let F : Fin 3 → UnitAddCircle → ℝ := fun i t ↦ if i = 2 then 1 else ‖t‖ ^ (-(1 / 2 : ℝ))
    have hprod_int : Integrable (fun x : UnitAddTorus (Fin 3) ↦ ∏ i : Fin 3, F i (x i))
        (volume : Measure (UnitAddTorus (Fin 3))) :=
      Integrable.fintype_prod fun i ↦ by
        fin_cases i
        · simpa [F] using integrable_inv_sqrt_norm_unitAddCircle
        · simpa [F] using integrable_inv_sqrt_norm_unitAddCircle
        · simp [F]
    have hae0 : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin 3))), x 0 ≠ 0 := by
      rw [ae_iff]; simpa using volume_unitAddTorus_coord_eq_zero (d := 3) 0
    have hae1 : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin 3))), x 1 ≠ 0 := by
      rw [ae_iff]; simpa using volume_unitAddTorus_coord_eq_zero (d := 3) 1
    have hdom : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin 3))),
        ENNReal.ofReal (g x ^ 2) ≤ ‖∏ i : Fin 3, F i (x i)‖ₑ := by
      filter_upwards [hae0, hae1] with x hx0 hx1
      have hprod_nn : 0 ≤ ∏ i : Fin 3, F i (x i) := Finset.prod_nonneg fun i _ ↦ by
        fin_cases i
        · exact Real.rpow_nonneg (norm_nonneg _) _
        · exact Real.rpow_nonneg (norm_nonneg _) _
        · simp [F]
      rw [Real.eNorm_eq_ofReal hprod_nn]
      refine ENNReal.ofReal_le_ofReal ?_
      have hn0 : 0 < ‖x 0‖ := norm_pos_iff.mpr hx0
      have hn1 : 0 < ‖x 1‖ := norm_pos_iff.mpr hx1
      have hmax_pos : 0 < max (dist (x 0) 0) (dist (x 1) 0) := by
        rw [dist_zero_right]; exact lt_max_of_lt_left hn0
      have hu_ne : u x ≠ 0 := (Real.rpow_pos_of_pos hmax_pos _).ne'
      simp only [g, ite_eq_right hu_ne]
      have hsq_eq : (u x)⁻¹ ^ 2 = (max (dist (x 0) 0) (dist (x 1) 0))⁻¹ := by
        dsimp [u]
        rw [inv_pow, ← Real.rpow_mul_natCast hmax_pos.le,
          show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
      rw [hsq_eq, Fin.prod_univ_three]
      simp only [F, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, dist_zero_right]
      have hgm : (‖x 0‖ * ‖x 1‖) ^ (1 / 2 : ℝ) ≤ max ‖x 0‖ ‖x 1‖ := by
        rw [← Real.sqrt_eq_rpow]
        exact (Real.sqrt_le_sqrt (mul_le_mul (le_max_left _ _) (le_max_right _ _) hn1.le
          (le_max_of_le_left hn0.le))).trans_eq (Real.sqrt_mul_self (le_max_of_le_left hn0.le))
      refine (inv_anti₀ (Real.rpow_pos_of_pos (mul_pos hn0 hn1) _) hgm).trans_eq ?_
      rw [Real.mul_rpow hn0.le hn1.le, mul_inv, ← Real.rpow_neg hn0.le, ← Real.rpow_neg hn1.le]
    exact (lintegral_mono_ae hdom).trans_lt hprod_int.hasFiniteIntegral
  exact dimH_contactSet_le_two_torus3 isClosed_singleton hvol0 zero_lt_one hHolder zero_lt_one
    zero_lt_one hinv hgL2

/-- Negative sharpness witness: dropping the null contact-set hypothesis $\mu(u^{-1}(K)) = 0$
invalidates both the finite Hausdorff measure and dimension conclusions on `UnitAddTorus (Fin 3)`,
even for a constant map $u \equiv 0$ with $g \equiv 0$. -/
theorem contactSet_witness_zero_measure_necessary :
    let u : UnitAddTorus (Fin 3) → ℝ := fun _ ↦ 0
    let g : UnitAddTorus (Fin 3) → ℝ := fun _ ↦ 0
    IsClosed ({(0 : ℝ)} : Set ℝ) ∧
      (∀ x y : UnitAddTorus (Fin 3), dist (u x) (u y) ≤ 1 * dist x y ^ (1 / 2 : ℝ)) ∧
      (∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin 3))),
        0 < Metric.infDist (u x) {(0 : ℝ)} → Metric.infDist (u x) {(0 : ℝ)} < 1 →
          1 / Metric.infDist (u x) {(0 : ℝ)} ≤ |g x|) ∧
      (∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂(volume : Measure (UnitAddTorus (Fin 3))) < ⊤) ∧
      volume (u ⁻¹' {(0 : ℝ)}) ≠ 0 ∧
      2 < dimH (u ⁻¹' {(0 : ℝ)}) ∧
      μH[2] (u ⁻¹' {(0 : ℝ)}) = ⊤ := by
  have hpre : ((fun _ : UnitAddTorus (Fin 3) ↦ (0 : ℝ)) ⁻¹' {(0 : ℝ)}) = Set.univ := by ext; simp
  have h2lt : ((2 : ℝ≥0) : ℝ≥0∞) < dimH (Set.univ : Set (UnitAddTorus (Fin 3))) :=
    lt_of_lt_of_le (by norm_num : ((2 : ℝ≥0) : ℝ≥0∞) < (3 : ℕ)) (le_dimH_univ_unitAddTorus 3)
  have h2top : μH[(2 : ℝ)] (Set.univ : Set (UnitAddTorus (Fin 3))) = ⊤ := by
    have h := hausdorffMeasure_of_lt_dimH h2lt
    simpa only [NNReal.coe_ofNat] using h
  refine ⟨isClosed_singleton, fun _ _ ↦ by simp only [dist_self, one_mul]; positivity,
    Eventually.of_forall fun _ hpos _ ↦ by simp at hpos, by simp, ?_, ?_, ?_⟩
  · rw [hpre, volume_unitAddTorus_univ]; exact one_ne_zero
  · rw [hpre]; simpa using h2lt
  · rw [hpre]; exact h2top

/-- Negative sharpness witness: dropping the $L^2$ finiteness hypothesis in
`dimH_contactSet_eq_zero_torus2` fails on `UnitAddTorus (Fin 2)` for $u(x) = d(x_0, 0)$,
$K = \{0\}$, and $g(x) = d(x_0, 0)^{-1}$ off $\{x_0 = 0\}$: all other hypotheses hold, yet the
contact set $\{x_0 = 0\}$ is isometric to `UnitAddCircle` so $\dim_{\mathrm{H}}(u^{-1}(K)) \ge 1$
and $\int |g|^2 \, d\mathrm{vol} = \infty$. -/
theorem contactSet_witness_L2_necessary :
    let u : UnitAddTorus (Fin 2) → ℝ := fun x ↦ dist (x 0) 0
    let g : UnitAddTorus (Fin 2) → ℝ := fun x ↦ if x 0 = 0 then 0 else (dist (x 0) 0)⁻¹
    IsClosed ({(0 : ℝ)} : Set ℝ) ∧
      volume (u ⁻¹' {(0 : ℝ)}) = 0 ∧
      (∀ β ∈ Set.Ioo (0 : ℝ) 1, ∃ C_β > 0,
        ∀ x y : UnitAddTorus (Fin 2), dist (u x) (u y) ≤ C_β * dist x y ^ β) ∧
      (∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin 2))),
        0 < Metric.infDist (u x) {(0 : ℝ)} → Metric.infDist (u x) {(0 : ℝ)} < 1 →
          1 / Metric.infDist (u x) {(0 : ℝ)} ≤ |g x|) ∧
      1 ≤ dimH (u ⁻¹' {(0 : ℝ)}) ∧
      dimH (u ⁻¹' {(0 : ℝ)}) ≠ 0 ∧
      ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂(volume : Measure (UnitAddTorus (Fin 2))) = ⊤ := by
  let u : UnitAddTorus (Fin 2) → ℝ := fun x ↦ dist (x 0) 0
  let g : UnitAddTorus (Fin 2) → ℝ := fun x ↦ if x 0 = 0 then 0 else (dist (x 0) 0)⁻¹
  have hpre : u ⁻¹' {(0 : ℝ)} = {x : UnitAddTorus (Fin 2) | x 0 = 0} := by ext x; simp [u]
  have hvol0 : volume (u ⁻¹' {(0 : ℝ)}) = 0 := hpre ▸ volume_unitAddTorus_coord_eq_zero 0
  have hHolder : ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∃ C_β > 0,
      ∀ x y : UnitAddTorus (Fin 2), dist (u x) (u y) ≤ C_β * dist x y ^ β := fun β hβ ↦ by
    refine ⟨1, zero_lt_one, fun x y ↦ ?_⟩
    rw [one_mul, Real.dist_eq]
    have hle1 : dist x y ≤ 1 := (dist_pi_le_iff zero_le_one).mpr fun i ↦ by
      rw [dist_eq_norm]; exact (AddCircle.norm_le_half_period 1 one_ne_zero).trans (by norm_num)
    have h1 : |dist (x 0) 0 - dist (y 0) 0| ≤ dist x y :=
      (abs_dist_sub_le (x 0) (y 0) 0).trans (dist_le_pi_dist x y 0)
    have h2 : dist x y ≤ dist x y ^ β := by
      by_cases h0 : dist x y = 0
      · rw [h0, Real.zero_rpow hβ.1.ne']
      · simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
          (lt_of_le_of_ne dist_nonneg (Ne.symm h0)) hle1 hβ.2.le
    exact h1.trans h2
  have hinv : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin 2))),
      0 < Metric.infDist (u x) {(0 : ℝ)} → Metric.infDist (u x) {(0 : ℝ)} < 1 →
        1 / Metric.infDist (u x) {(0 : ℝ)} ≤ |g x| := Eventually.of_forall fun x hpos _ ↦ by
    have hinf : Metric.infDist (u x) {(0 : ℝ)} = dist (x 0) 0 := by
      rw [Metric.infDist_singleton, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    rw [hinf] at hpos ⊢
    simp only [g, ite_eq_right (dist_pos.mp hpos), abs_inv, abs_of_pos hpos, one_div, le_rfl]
  have hdim_ge : 1 ≤ dimH (u ⁻¹' {(0 : ℝ)}) := by
    let ι : UnitAddTorus (Fin 1) → UnitAddTorus (Fin 2) := fun t i ↦ if i = 0 then 0 else t 0
    have hiso : Isometry ι := isometry_iff_dist_eq.mpr fun a b ↦ le_antisymm
      ((dist_pi_le_iff dist_nonneg).mpr fun i ↦ by
        fin_cases i
        · simp [ι]
        · simpa [ι] using dist_le_pi_dist a b 0)
      ((dist_pi_le_iff dist_nonneg).mpr fun i ↦ by
        fin_cases i
        simpa [ι] using dist_le_pi_dist (ι a) (ι b) 1)
    have hrange : range ι = u ⁻¹' {(0 : ℝ)} := by
      rw [hpre]; ext x; constructor
      · rintro ⟨t, rfl⟩; simp [ι]
      · intro hx
        refine ⟨fun _ ↦ x 1, ?_⟩
        ext i
        fin_cases i
        · exact hx.symm
        · rfl
    rw [← hrange, ← image_univ, hiso.dimH_image]
    simpa using le_dimH_univ_unitAddTorus 1
  have hdim_ne0 : dimH (u ⁻¹' {(0 : ℝ)}) ≠ 0 := (zero_lt_one.trans_le hdim_ge).ne'
  have hL2_top : ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂(volume : Measure (UnitAddTorus (Fin 2))) = ⊤ := by
    by_contra hne
    exact hdim_ne0 (dimH_contactSet_eq_zero_torus2 isClosed_singleton hvol0 hHolder zero_lt_one
      zero_lt_one hinv (lt_top_iff_ne_top.mpr hne))
  exact ⟨isClosed_singleton, hvol0, hHolder, hinv, hdim_ge, hdim_ne0, hL2_top⟩

end Witnesses

end MeasureTheory


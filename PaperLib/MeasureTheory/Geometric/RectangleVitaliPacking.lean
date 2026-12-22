module

public import PaperLib.MeasureTheory.Covering.RectangleUbiquity
public import PaperLib.MeasureTheory.Geometric.WeightedJarnikDim

import PaperLib.MeasureTheory.Covering.LocalDoublingDensity
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Rectangular Vitali Packing and Cantor-Round Infrastructure

Closed axis-aligned rectangle volume (`MeasureTheory.volume_closedAxisRect`), Lebesgue
full-measure density extraction (`MeasureTheory.volume_ball_sdiff_rectLimsup_eq_zero`), Vitali
rectangle packing (`MeasureTheory.exists_rect_vitali_pack`), grid-child construction
(`MeasureTheory.rectRound_children_props`), and multi-round disjoint Cantor-round hierarchies
(`MeasureTheory.RectRound`, `MeasureTheory.RectRoundOk`, `MeasureTheory.exists_rect_rounds`) for
the Wang--Wu rectangle-to-rectangle mass transference principle.

## Main declarations

- `MeasureTheory.volume_closedAxisRect`
- `MeasureTheory.volume_ball_sdiff_rectLimsup_eq_zero`
- `MeasureTheory.rectGridPt`, `MeasureTheory.rectGridPt_def`, `MeasureTheory.rectGridPt_apply`
- `MeasureTheory.RectRound`, `MeasureTheory.RectRoundOk`
- `MeasureTheory.exists_rect_vitali_pack`, `MeasureTheory.rectRound_children_props`,
  `MeasureTheory.exists_rect_rounds`

## References

* Gerardo González Robert, Mumtaz Hussain, Nikita Shulga, Benjamin Ward, *Approximation by
  uniformly distributed sequences*, arXiv:2507.06583 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Closed Axis-Aligned Rectangle Volume and Full-Measure Density Extraction -/

section Rectangles

/-- Full-dimension (`t = 0`) case: local ubiquity implies `volume (B \ W) = 0` for every open ball
`B ⊆ [0, 1]^d` via `measure_diff_eq_zero_of_forall_pos_density`. -/
theorem volume_ball_sdiff_rectLimsup_eq_zero {d : ℕ} {a : Fin d → ℝ}
    {J : ℕ → Set (Fin d → ℝ)} {ρ : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hubiq : ∀ x₀ ∈ Set.Icc (0 : Fin d → ℝ) 1, ∀ r > 0,
      Metric.ball x₀ r ⊆ Set.Icc (0 : Fin d → ℝ) 1 → ∀ᶠ k in Filter.atTop,
        ENNReal.ofReal c * volume (Metric.ball x₀ r) ≤
          volume (Metric.ball x₀ r ∩ ⋃ y ∈ J k, openAxisRect y (fun i ↦ (ρ k) ^ (a i))))
    {x₀ : Fin d → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hB_sub : Metric.ball x₀ r₀ ⊆ Set.Icc (0 : Fin d → ℝ) 1) :
    volume (Metric.ball x₀ r₀ \ Filter.limsup
      (fun k ↦ ⋃ y ∈ J k, openAxisRect y (fun i ↦ (ρ k) ^ (a i))) Filter.atTop) = 0 := by
  let B₀ := Metric.ball x₀ r₀
  let W := rectLimsup J (fun k i ↦ (ρ k) ^ (a i))
  let μ : Measure (Fin d → ℝ) := volume.restrict B₀
  have hB₀_fin : volume B₀ < ⊤ := by
    rw [Real.volume_pi_ball x₀ hr₀]; exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hB₀_fin⟩
  have hD : IsLocallyDoublingOn μ B₀ := by
    obtain ⟨C, hC, hdoub⟩ :=
      IsUnifLocDoublingMeasure.isLocallyDoublingOn (volume : Measure (Fin d → ℝ)) B₀
    refine ⟨C, hC, fun x hx ↦ ?_⟩
    obtain ⟨r₁, hr₁, hball⟩ := hdoub x hx
    obtain ⟨δ, hδ, hδB⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball x hx
    refine ⟨min r₁ (δ / 2), lt_min hr₁ (half_pos hδ), fun r hr hle ↦ ?_⟩
    have h2r : Metric.ball x (2 * r) ⊆ B₀ :=
      (Metric.ball_subset_ball (by linarith [(min_le_right r₁ (δ / 2)).trans' hle])).trans hδB
    rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
      Measure.restrict_apply Metric.isOpen_ball.measurableSet, inter_eq_self_of_subset_left h2r,
      inter_eq_self_of_subset_left ((Metric.ball_subset_ball (by linarith)).trans h2r)]
    exact hball r hr (hle.trans (min_le_left _ _))
  have hW_meas : NullMeasurableSet W μ :=
    (measurableSet_rectLimsup J _).nullMeasurableSet.mono Measure.restrict_le_self
  have hdens : ∀ x ∈ B₀, ∃ r₁ > 0, ∀ r : ℝ, 0 < r → r ≤ r₁ →
      ENNReal.ofReal c * μ (Metric.ball x r) ≤ μ (W ∩ Metric.ball x r) := fun x hx ↦ by
    obtain ⟨δ, hδ, hδB⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball x hx
    refine ⟨δ, hδ, fun r hr hle ↦ ?_⟩
    have hr_sub : Metric.ball x r ⊆ B₀ := (Metric.ball_subset_ball hle).trans hδB
    rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
      inter_eq_self_of_subset_left hr_sub,
      Measure.restrict_apply₀ (hW_meas.inter Metric.isOpen_ball.measurableSet.nullMeasurableSet),
      inter_assoc, inter_eq_self_of_subset_left hr_sub]
    let S : ℕ → Set (Fin d → ℝ) := fun m ↦
      (⋃ k ≥ m, ⋃ y ∈ J k, openAxisRect y (fun i ↦ (ρ k) ^ (a i))) ∩ Metric.ball x r
    have hS_eq : (⋂ m : ℕ, S m) = W ∩ Metric.ball x r := by
      ext z; simp only [S, W, rectLimsup_def, Filter.limsup_eq_iInf_iSup_of_nat, Set.iInf_eq_iInter,
        Set.iSup_eq_iUnion, mem_inter_iff, mem_iInter, mem_iUnion]
      exact ⟨fun h ↦ ⟨fun m ↦ (h m).1, (h 0).2⟩, fun ⟨h1, h2⟩ m ↦ ⟨h1 m, h2⟩⟩
    obtain ⟨m₀, hm₀⟩ :=
      Filter.eventually_atTop.mp (hubiq x (hB_sub hx) r hr (hr_sub.trans hB_sub))
    have htend := tendsto_measure_iInter_atTop (s := S) (fun m ↦
        ((isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦ isOpen_biUnion fun y _ ↦
          isOpen_openAxisRect y _).measurableSet.inter
            Metric.isOpen_ball.measurableSet).nullMeasurableSet)
      (fun _ _ hm ↦ inter_subset_inter_left _
        (iUnion₂_subset fun k hk ↦ subset_iUnion₂_of_subset k (hm.trans hk) Subset.rfl))
      ⟨0, ((measure_mono inter_subset_right).trans_lt
        ((measure_mono hr_sub).trans_lt hB₀_fin)).ne⟩
    rw [hS_eq] at htend
    refine ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨m₀, fun m hm ↦ (hm₀ m hm).trans ?_⟩)
    rw [inter_comm]; exact measure_mono (inter_subset_inter_left _
      (subset_iUnion₂_of_subset m le_rfl Subset.rfl))
  have hzero := measure_diff_eq_zero_of_forall_pos_density hD hW_meas hc hdens
  rwa [Measure.restrict_apply₀ ((Metric.isOpen_ball.measurableSet.nullMeasurableSet.diff
    (measurableSet_rectLimsup J _).nullMeasurableSet).mono Measure.restrict_le_self),
    inter_eq_left.mpr sdiff_subset] at hzero

/-- Lebesgue volume of a closed axis-aligned rectangle with nonnegative half-side lengths. -/
theorem volume_closedAxisRect {d : ℕ} (y : Fin d → ℝ) {R : Fin d → ℝ} (hR : ∀ i, 0 ≤ R i) :
    volume (closedAxisRect y R) = ENNReal.ofReal ((2 : ℝ) ^ d * ∏ i : Fin d, R i) := by
  have heq : closedAxisRect y R = Set.pi Set.univ fun i ↦ Set.Icc (y i - R i) (y i + R i) := by
    rw [closedAxisRect_eq_Icc]; ext x
    simp only [Set.mem_Icc, Set.mem_pi, Set.mem_univ, true_implies, Pi.le_def, Pi.sub_apply,
      Pi.add_apply]
    exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
  rw [heq, volume_pi_pi]
  simp_rw [Real.volume_Icc, show ∀ i, y i + R i - (y i - R i) = 2 * R i from fun _ ↦ by ring]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ mul_nonneg zero_le_two (hR i)),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma volume_biUnion_closedAxisRect_smul_le {d : ℕ} (F : Finset (Fin d → ℝ)) {c : ℝ}
    (hc : 0 ≤ c) {R : Fin d → ℝ} (hR : ∀ i, 0 ≤ R i) :
    volume (⋃ z ∈ F, closedAxisRect z (c • R)) ≤
      ENNReal.ofReal ((F.card : ℝ) * ((2 * c) ^ d * ∏ i : Fin d, R i)) :=
  (measure_biUnion_finset_le _ _).trans_eq <| by
    have hvol : ∀ z, volume (closedAxisRect z (c • R)) =
        ENNReal.ofReal ((2 * c) ^ d * ∏ i : Fin d, R i) := fun z ↦ by
      rw [volume_closedAxisRect z (R := c • R) fun i ↦ mul_nonneg hc (hR i)]
      congr 1; simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, ← mul_assoc, ← mul_pow]
    rw [Finset.sum_congr rfl fun z _ ↦ hvol z, Finset.sum_const, nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

private lemma volume_biUnion_closedAxisRect_eq {d : ℕ} (F : Finset (Fin d → ℝ)) (R : Fin d → ℝ)
    (hR : ∀ i, 0 ≤ R i)
    (hdisj : (F : Set (Fin d → ℝ)).PairwiseDisjoint (fun z ↦ closedAxisRect z R)) :
    volume (⋃ z ∈ F, closedAxisRect z R) =
      ENNReal.ofReal ((F.card : ℝ) * ((2 : ℝ) ^ d * ∏ i : Fin d, R i)) := by
  rw [measure_biUnion_finset hdisj fun z _ ↦ measurableSet_closedAxisRect z R,
    Finset.sum_congr rfl fun z _ ↦ volume_closedAxisRect z hR, Finset.sum_const, nsmul_eq_mul,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

private lemma rectFamily_meet_card_le {d : ℕ} (Gm : Finset (Fin d → ℝ)) (R : Fin d → ℝ)
    (hR : ∀ i, 0 < R i)
    (hdisj : (Gm : Set (Fin d → ℝ)).PairwiseDisjoint (fun z ↦ closedAxisRect z R))
    (y : Fin d → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hmeet : ∀ z ∈ Gm, (closedAxisRect z R ∩ Metric.ball y ρ).Nonempty) :
    (Gm.card : ℝ) ≤ 3 ^ d * ∏ i : Fin d, max 1 (ρ / R i) := by
  let Rbox : Fin d → ℝ := fun i ↦ 3 * max (R i) ρ
  have hRbox : ∀ i, 0 ≤ Rbox i := fun i ↦ by dsimp only [Rbox]; positivity
  have hsub : ∀ z ∈ Gm, closedAxisRect z R ⊆ closedAxisRect y Rbox := fun z hz w hw i ↦ by
    obtain ⟨v, hvR, hvB⟩ := hmeet z hz
    have hvi : |v i - y i| < ρ := by
      simpa [Real.dist_eq] using (dist_pi_lt_iff hρ).mp (Metric.mem_ball.mp hvB) i
    rw [abs_lt] at hvi; have := abs_le.mp (hw i); have := abs_le.mp (hvR i)
    have := le_max_left (R i) ρ; have := le_max_right (R i) ρ
    exact abs_le.mpr ⟨by dsimp only [Rbox]; linarith, by dsimp only [Rbox]; linarith⟩
  have hvol_le : ENNReal.ofReal ((Gm.card : ℝ) * ((2 : ℝ) ^ d * ∏ i : Fin d, R i)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ d * ∏ i : Fin d, Rbox i) := by
    rw [← volume_biUnion_closedAxisRect_eq Gm R (fun i ↦ (hR i).le) hdisj,
      ← volume_closedAxisRect y hRbox]
    exact measure_mono (iUnion₂_subset hsub)
  have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
    (Finset.prod_nonneg fun i _ ↦ hRbox i))).mp hvol_le
  have hrhs : (2 : ℝ) ^ d * ∏ i : Fin d, Rbox i =
      (3 ^ d * ∏ i : Fin d, max 1 (ρ / R i)) * ((2 : ℝ) ^ d * ∏ i : Fin d, R i) := by
    have hprod : ∏ i : Fin d, Rbox i =
        3 ^ d * (∏ i : Fin d, max 1 (ρ / R i)) * ∏ i : Fin d, R i := by
      simp only [Rbox, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      rw [mul_assoc, ← Finset.prod_mul_distrib]; congr 1
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [max_mul_of_nonneg _ _ (hR i).le, one_mul, div_mul_cancel₀ _ (hR i).ne']
    rw [hprod]; ring
  rw [hrhs] at hreal
  exact le_of_mul_le_mul_right hreal (mul_pos (by positivity) (Finset.prod_pos fun i _ ↦ hR i))

end Rectangles

/-! ### Grid Subdivision, Vitali Packing, and Multi-Round Cantor Hierarchy -/

section VitaliCantorRounds

/-- Center of the `q`-th `2δ`-mesh cube inside the axis-aligned rectangle centered at `z` with
half-side lengths `R'`. -/
noncomputable def rectGridPt {d : ℕ} (z R' : Fin d → ℝ) (δ : ℝ)
    (q : ∀ i : Fin d, Fin (Nat.floor (R' i / δ))) (i : Fin d) : ℝ :=
  z i - R' i + (2 * (q i : ℝ) + 1) * δ

/-- Definitional unfolding of `MeasureTheory.rectGridPt`. -/
theorem rectGridPt_def {d : ℕ} (z R' : Fin d → ℝ) (δ : ℝ)
    (q : ∀ i : Fin d, Fin (Nat.floor (R' i / δ))) :
    rectGridPt z R' δ q = fun i ↦ z i - R' i + (2 * (q i : ℝ) + 1) * δ := rfl

@[simp, grind =]
theorem rectGridPt_apply {d : ℕ} (z R' : Fin d → ℝ) (δ : ℝ)
    (q : ∀ i : Fin d, Fin (Nat.floor (R' i / δ))) (i : Fin d) :
    rectGridPt z R' δ q i = z i - R' i + (2 * (q i : ℝ) + 1) * δ := rfl

private lemma rectGrid_props {d : ℕ} (z R' : Fin d → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hR' : ∀ i, δ ≤ R' i) :
    (∀ i, (1 / 2 : ℝ) * (R' i / δ) ≤ (Nat.floor (R' i / δ) : ℝ)) ∧
    (∀ q, Metric.closedBall (rectGridPt z R' δ q) (3 * (δ / 4)) ⊆ openAxisRect z R') ∧
    (∀ q₁ q₂, q₁ ≠ q₂ →
      Disjoint (Metric.closedBall (rectGridPt z R' δ q₁) (3 * (δ / 4)))
        (Metric.closedBall (rectGridPt z R' δ q₂) (3 * (δ / 4)))) := by
  refine ⟨fun i ↦ ?_, fun q x hx i ↦ ?_, fun q₁ q₂ hne ↦ ?_⟩
  · by_cases hlt2 : R' i / δ < 2
    · exact (by linarith : (1 / 2 : ℝ) * (R' i / δ) ≤ 1).trans
        (by exact_mod_cast Nat.floor_pos.mpr ((one_le_div hδ).mpr (hR' i)))
    · push Not at hlt2; linarith [Nat.lt_floor_add_one (R' i / δ)]
  · have hxi : |x i - rectGridPt z R' δ q i| ≤ 3 * (δ / 4) := by
      simpa [Real.dist_eq] using (dist_pi_le_iff (by positivity)).mp (Metric.mem_closedBall.mp hx) i
    rw [abs_le] at hxi
    have hq_mul : ((q i : ℝ) + 1) * δ ≤ R' i := (le_div_iff₀ hδ).mp
      ((show (q i : ℝ) + 1 ≤ (Nat.floor (R' i / δ) : ℝ) from by
        exact_mod_cast (q i).isLt).trans
        (Nat.floor_le (div_nonneg (hδ.le.trans (hR' i)) hδ.le)))
    rw [abs_lt]; dsimp only [rectGridPt] at hxi
    constructor <;> nlinarith [show (0 : ℝ) ≤ (q i : ℝ) from Nat.cast_nonneg _]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hne; rw [Set.disjoint_left]; intro x hx₁ hx₂
    have h1 : |x i - rectGridPt z R' δ q₁ i| ≤ 3 * (δ / 4) := by
      simpa [Real.dist_eq] using
        (dist_pi_le_iff (by positivity)).mp (Metric.mem_closedBall.mp hx₁) i
    have h2 : |x i - rectGridPt z R' δ q₂ i| ≤ 3 * (δ / 4) := by
      simpa [Real.dist_eq] using
        (dist_pi_le_iff (by positivity)).mp (Metric.mem_closedBall.mp hx₂) i
    have hdiff : 1 ≤ |(q₁ i : ℝ) - (q₂ i : ℝ)| := by
      rcases Nat.lt_or_gt_of_ne (fun h ↦ hi (Fin.ext h)) with hlt | hgt
      · have : ((q₁ i : ℕ) + 1 : ℝ) ≤ (q₂ i : ℕ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have : ((q₂ i : ℕ) + 1 : ℝ) ≤ (q₁ i : ℕ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    have hsep : 2 * δ ≤ |rectGridPt z R' δ q₁ i - rectGridPt z R' δ q₂ i| := by
      dsimp only [rectGridPt]
      rw [show z i - R' i + (2 * (q₁ i : ℝ) + 1) * δ -
          (z i - R' i + (2 * (q₂ i : ℝ) + 1) * δ) =
        (2 * δ) * ((q₁ i : ℝ) - (q₂ i : ℝ)) by ring, abs_mul, abs_of_pos (by positivity)]
      nlinarith
    have htri := abs_sub_le (rectGridPt z R' δ q₁ i) (x i) (rectGridPt z R' δ q₂ i)
    rw [abs_sub_comm (rectGridPt z R' δ q₁ i) (x i)] at htri; linarith

private lemma rectGrid_meet_card_le {d : ℕ} (z R' : Fin d → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hR' : ∀ i, δ ≤ R' i) (y : Fin d → ℝ) {ρ : ℝ} (hρ : δ / 4 ≤ ρ)
    (Qm : Finset (∀ i : Fin d, Fin (Nat.floor (R' i / δ))))
    (hmeet : ∀ q ∈ Qm,
      (Metric.closedBall (rectGridPt z R' δ q) (δ / 4) ∩ Metric.ball y ρ).Nonempty) :
    (Qm.card : ℝ) ≤ 6 ^ d * ∏ i : Fin d, (min (R' i) ρ / δ) := by
  classical
  have hρ_pos : 0 < ρ := (by positivity : 0 < δ / 4).trans_le hρ
  let Si : ∀ i : Fin d, Finset (Fin (Nat.floor (R' i / δ))) := fun i ↦
    Finset.univ.filter fun q ↦ |z i - R' i + (2 * (q : ℝ) + 1) * δ - y i| < ρ + δ / 4
  have hsub : Qm ⊆ Fintype.piFinset Si := fun q hq ↦ by
    obtain ⟨w, hwB, hwV⟩ := hmeet q hq
    refine Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h1 : |w i - rectGridPt z R' δ q i| ≤ δ / 4 := by
      simpa [Real.dist_eq] using
        (dist_pi_le_iff (by positivity)).mp (Metric.mem_closedBall.mp hwB) i
    have h2 : |w i - y i| < ρ := by
      simpa [Real.dist_eq] using (dist_pi_lt_iff hρ_pos).mp (Metric.mem_ball.mp hwV) i
    rw [abs_le] at h1; rw [abs_lt] at h2 ⊢
    dsimp only [rectGridPt] at h1; constructor <;> linarith
  have hcoord : ∀ i : Fin d, ((Si i).card : ℝ) ≤ 6 * (min (R' i) ρ / δ) := fun i ↦ by
    have h1 : ((Si i).card : ℝ) ≤ R' i / δ := (Nat.cast_le.mpr (Si i).card_le_univ).trans
      (by simp only [Fintype.card_fin]
          exact Nat.floor_le (div_nonneg (hδ.le.trans (hR' i)) hδ.le))
    have h2 : ((Si i).card : ℝ) ≤ 6 * (ρ / δ) := by
      rcases (Si i).eq_empty_or_nonempty with hemp | hne
      · rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
      · let a_min := (Si i).min' hne; let a_max := (Si i).max' hne
        have hmin_mem := abs_lt.mp (Finset.mem_filter.mp ((Si i).min'_mem hne)).2
        have hmax_mem := abs_lt.mp (Finset.mem_filter.mp ((Si i).max'_mem hne)).2
        have hmin_le : a_min.val ≤ a_max.val := (Si i).min'_le a_max ((Si i).max'_mem hne)
        have hcard_le : (Si i).card ≤ a_max.val - a_min.val + 1 := by
          have hsub_ico : (Si i).image Fin.val ⊆ Finset.Icc a_min.val a_max.val := fun n hn ↦ by
            rcases Finset.mem_image.mp hn with ⟨q, hq, rfl⟩
            exact Finset.mem_Icc.mpr ⟨(Si i).min'_le q hq, (Si i).le_max' q hq⟩
          calc (Si i).card = ((Si i).image Fin.val).card :=
                (Finset.card_image_of_injective _ Fin.val_injective).symm
            _ ≤ (Finset.Icc a_min.val a_max.val).card := Finset.card_le_card hsub_ico
            _ = a_max.val - a_min.val + 1 := by rw [Nat.card_Icc]; omega
        have hdiff_lt : 2 * ((a_max.val : ℝ) - (a_min.val : ℝ)) * δ < 4 * ρ := by linarith
        have h1_le : (1 : ℝ) ≤ 4 * (ρ / δ) := by
          rw [← mul_div_assoc, one_le_div hδ]; linarith
        have hdiff_div : ((a_max.val - a_min.val : ℕ) : ℝ) < 2 * (ρ / δ) := by
          rw [← mul_div_assoc, Nat.cast_sub hmin_le, lt_div_iff₀ hδ]; linarith
        have : ((Si i).card : ℝ) ≤ (a_max.val - a_min.val : ℕ) + 1 := by exact_mod_cast hcard_le
        linarith
    rcases le_total (R' i) ρ with hle | hle
    · rw [min_eq_left hle]; linarith [div_nonneg (hδ.le.trans (hR' i)) hδ.le]
    · rw [min_eq_right hle]; exact h2
  calc (Qm.card : ℝ) ≤ ((Fintype.piFinset Si).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ = ∏ i : Fin d, ((Si i).card : ℝ) := by simp [Fintype.card_piFinset]
    _ ≤ ∏ i : Fin d, (6 * (min (R' i) ρ / δ)) := by gcongr with i; exact hcoord i
    _ = 6 ^ d * ∏ i : Fin d, (min (R' i) ρ / δ) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma wangWu_u_le_rpow {d : ℕ} (hd : 1 ≤ d) {a t : Fin d → ℝ}
    (ha : ∀ i, 0 < a i) (ht : ∀ i, 0 ≤ t i) {rk : ℝ} (hrk0 : 0 < rk) (hrk1 : rk < 1) :
    let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    let A_max : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ a i + t i)
    (4 : ℝ)⁻¹ ^ d * (rk ^ A_max) ^ d * (∏ i : Fin d, rk ^ a i) /
      (∏ i : Fin d, rk ^ (a i + t i)) ≤ (rk ^ A_max / 4) ^ wangWuDim a t := by
  intro _ A_max
  have hA_pos : 0 < A_max :=
    (by linarith [ha ⟨0, hd⟩, ht ⟨0, hd⟩] : 0 < a ⟨0, hd⟩ + t ⟨0, hd⟩).trans_le
      (Finset.le_sup' (fun i ↦ a i + t i) (Finset.mem_univ ⟨0, hd⟩))
  let s : ℝ := wangWuDim a t
  have h4 : (4 : ℝ)⁻¹ ^ d ≤ (4 : ℝ)⁻¹ ^ s := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      (wangWuDim_pos_and_le_dim hd ha ht).2
  have hcand : wangWuCandidate a t A_max = d - (∑ i : Fin d, t i) / A_max := by
    rw [wangWuCandidate_eq_sum_min_max hA_pos ht]
    have hterm : ∀ j : Fin d, min 1 (max (a j / A_max) (1 - t j / A_max)) = 1 - t j / A_max :=
      fun j ↦ by
        rw [max_eq_right (by rw [le_sub_iff_add_le, ← add_div, div_le_one hA_pos]
                             exact Finset.le_sup' (fun i ↦ a i + t i) (Finset.mem_univ j)),
          min_eq_right (sub_le_self 1 (div_nonneg (ht j) hA_pos.le))]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.sum_div]
  have hexp : s * A_max ≤ (d : ℝ) * A_max - ∑ i : Fin d, t i := by
    have h2 := mul_le_mul_of_nonneg_right
      ((wangWuDim_le_candidate ha ht hA_pos).trans_eq hcand) hA_pos.le
    rwa [sub_mul, div_mul_cancel₀ _ hA_pos.ne'] at h2
  have hpow : (rk ^ A_max) ^ d * (∏ i : Fin d, rk ^ a i) / (∏ i : Fin d, rk ^ (a i + t i)) ≤
      (rk ^ A_max) ^ s := by
    rw [← Real.rpow_natCast (rk ^ A_max) d, ← Real.rpow_mul hrk0.le, mul_comm A_max d,
      ← Real.rpow_sum_of_pos hrk0 a Finset.univ,
      ← Real.rpow_sum_of_pos hrk0 (fun i ↦ a i + t i) Finset.univ,
      ← Real.rpow_add hrk0, ← Real.rpow_sub hrk0,
      show (d : ℝ) * A_max + ∑ x, a x - ∑ x, (a x + t x) = (d : ℝ) * A_max - ∑ i, t i by
        rw [Finset.sum_add_distrib]; ring]
    exact (Real.rpow_le_rpow_of_exponent_ge hrk0 hrk1.le hexp).trans_eq
      (by rw [← Real.rpow_mul hrk0.le, mul_comm])
  rw [mul_assoc (4⁻¹ ^ d), mul_div_assoc (4⁻¹ ^ d)]
  exact ((mul_le_mul h4 hpow (by positivity) (by positivity)).trans_eq
    (by rw [div_eq_mul_inv, mul_comm, Real.mul_rpow (by positivity) (by positivity)]))

/-- Single Cantor round in the Wang--Wu rectangle-to-rectangle branching construction, recording
level `k`, ambient and shrunk half-side lengths `R, R'`, grid mesh `δ`, Vitali centers `Gm`,
per-child weight `u`, and child balls `(center, radius, weight)`. -/
@[ext]
structure RectRound (d : ℕ) where
  /-- Index `k` in the `limsup` sequence. -/
  k : ℕ
  /-- Ambient rectangle half-side lengths `R i = (r k) ^ a i`. -/
  R : Fin d → ℝ
  /-- Target shrunk rectangle half-side lengths `R' i = (r k) ^ (a i + t i)`. -/
  R' : Fin d → ℝ
  /-- Shortest coordinate mesh scale `δ = (r k) ^ A_max`. -/
  δ : ℝ
  /-- Pairwise disjoint Vitali-selected rectangle centers. -/
  Gm : Finset (Fin d → ℝ)
  /-- Uniform weight assigned to each grid child ball. -/
  u : ℝ
  /-- List of grid child balls `(center, radius, weight)`. -/
  children : List ((Fin d → ℝ) × ℝ × ℝ)

private lemma rect_vitali_vol_and_card_bounds {d : ℕ} {a t : Fin d → ℝ} {rk : ℝ}
    (hrk0 : 0 < rk) {c' : Fin d → ℝ} {r_L c_u η_vol : ℝ} (hr_L : 0 < r_L) (hc_u : 0 < c_u)
    (hk_vol : ((r_L / 4) ^ d * 2 ^ d) * rk ^ (∑ i : Fin d, t i) ≤ η_vol)
    (Gm : Finset (Fin d → ℝ))
    (hGm_disj : (Gm : Set (Fin d → ℝ)).PairwiseDisjoint
      (fun z ↦ closedAxisRect z (fun i ↦ rk ^ a i)))
    (hGm_ball : ∀ z ∈ Gm, closedAxisRect z (fun i ↦ rk ^ a i) ⊆ Metric.closedBall c' (r_L / 8))
    (hcov_vol : ENNReal.ofReal (c_u / 2) * volume (Metric.ball c' (r_L / 16)) ≤
      volume (⋃ z ∈ Gm, closedAxisRect z ((5 : ℝ) • fun i ↦ rk ^ a i))) :
    volume (⋃ z ∈ Gm, closedAxisRect z ((2 : ℝ) • fun i ↦ rk ^ (a i + t i))) ≤
      ENNReal.ofReal η_vol ∧
    (c_u / (2 * 80 ^ d)) * r_L ^ d / (∏ i : Fin d, rk ^ a i) ≤ (Gm.card : ℝ) := by
  let R : Fin d → ℝ := fun i ↦ rk ^ a i; let R' : Fin d → ℝ := fun i ↦ rk ^ (a i + t i)
  have hR_pos : ∀ i, 0 < R i := fun i ↦ Real.rpow_pos_of_pos hrk0 _
  have hR'_pos : ∀ i, 0 < R' i := fun i ↦ Real.rpow_pos_of_pos hrk0 _
  have hB8_eq : volume (Metric.closedBall c' (r_L / 8)) = ENNReal.ofReal ((r_L / 4) ^ d) := by
    rw [Real.volume_pi_closedBall c' (by positivity), Fintype.card_fin]; congr 1; ring
  have hB_eq : volume (Metric.ball c' (r_L / 16)) = ENNReal.ofReal ((r_L / 8) ^ d) := by
    rw [Real.volume_pi_ball c' (by positivity), Fintype.card_fin]; congr 1; ring
  constructor
  · have hreal1 : (Gm.card : ℝ) * ((2 : ℝ) ^ d * ∏ i : Fin d, R i) ≤ (r_L / 4) ^ d :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp <| by
        rw [← volume_biUnion_closedAxisRect_eq Gm R (fun i ↦ (hR_pos i).le) hGm_disj, ← hB8_eq]
        exact measure_mono (iUnion₂_subset hGm_ball)
    have hprod_rat : (∏ i : Fin d, R' i) / (∏ i : Fin d, R i) = rk ^ (∑ i : Fin d, t i) := by
      rw [← Finset.prod_div_distrib]
      simp_rw [show ∀ i : Fin d, R' i / R i = rk ^ t i from fun i ↦ by
        dsimp only [R', R]; rw [← Real.rpow_sub hrk0]; congr 1; ring,
        ← Real.rpow_sum_of_pos hrk0 t Finset.univ]
    refine (volume_biUnion_closedAxisRect_smul_le Gm zero_le_two fun i ↦ (hR'_pos i).le).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have h2 : (Gm.card : ℝ) * ((2 * 2) ^ d * ∏ i : Fin d, R' i) =
        ((Gm.card : ℝ) * ((2 : ℝ) ^ d * ∏ i : Fin d, R i)) *
          ((2 : ℝ) ^ d * ((∏ i : Fin d, R' i) / ∏ i : Fin d, R i)) := by
      have hp : ∏ i : Fin d, R i ≠ 0 := (Finset.prod_pos fun i _ ↦ hR_pos i).ne'
      rw [mul_pow]; field_simp [hp]
    rw [h2, hprod_rat]
    exact (mul_le_mul_of_nonneg_right hreal1 (by positivity)).trans (by linarith)
  · have hcomb := hcov_vol.trans
      (volume_biUnion_closedAxisRect_smul_le Gm (by norm_num : (0 : ℝ) ≤ 5) fun i ↦ (hR_pos i).le)
    rw [hB_eq, ← ENNReal.ofReal_mul (by positivity)] at hcomb
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcomb
    rw [div_le_iff₀ (Finset.prod_pos fun i _ ↦ hR_pos i)]
    have h80 : (c_u / 2) * (r_L / 8) ^ d = ((c_u / (2 * 80 ^ d)) * r_L ^ d) * (2 * 5) ^ d := by
      rw [div_pow, show (80 : ℝ) ^ d = (8 : ℝ) ^ d * (2 * 5 : ℝ) ^ d by
        rw [← mul_pow]; norm_num]; field_simp
    exact le_of_mul_le_mul_right (by linarith) (by positivity : (0 : ℝ) < (2 * 5 : ℝ) ^ d)

/-- Single-round Vitali rectangle packing: avoids a small forbidden set `C_prev` of measure at
most `(c_u / 2) * volume (ball c' (r_L / 16))` and extracts a finite pairwise-disjoint family `Gm`
of ambient rectangles satisfying both the shrunk-volume budget `η_vol` and a cardinality lower
bound. -/
theorem exists_rect_vitali_pack {d : ℕ} (hd : 1 ≤ d) {a t : Fin d → ℝ}
    (ha : ∀ i, 0 < a i) (hsum_t : 0 < ∑ i : Fin d, t i)
    {J : ℕ → Set (Fin d → ℝ)} {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0)) {c_u : ℝ} (hc_u : 0 < c_u)
    (hubiq : ∀ x₀ ∈ Set.Icc (0 : Fin d → ℝ) 1, ∀ r₀ > 0,
      Metric.ball x₀ r₀ ⊆ Set.Icc (0 : Fin d → ℝ) 1 →
      ∀ᶠ k in Filter.atTop, ENNReal.ofReal c_u * volume (Metric.ball x₀ r₀) ≤
        volume (Metric.ball x₀ r₀ ∩ ⋃ y ∈ J k, openAxisRect y (fun i ↦ (r k) ^ (a i))))
    {c' : Fin d → ℝ} {r_L : ℝ} (hr_L : 0 < r_L)
    (hB_sub : Metric.ball c' (r_L / 16) ⊆ Set.Icc (0 : Fin d → ℝ) 1)
    {C_prev : Set (Fin d → ℝ)}
    (hC_vol : volume C_prev ≤ ENNReal.ofReal (c_u / 2) * volume (Metric.ball c' (r_L / 16)))
    (m₀ : ℕ) {η_rad η_vol : ℝ} (hη_rad : 0 < η_rad) (hη_vol : 0 < η_vol) :
    let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    let a_min : ℝ := Finset.univ.inf' Finset.univ_nonempty a
    ∃ k : ℕ, m₀ ≤ k ∧ 0 < r k ∧ r k < 1 ∧ (r k) ^ a_min ≤ min η_rad (r_L / 32) ∧
      ∃ Gm : Finset (Fin d → ℝ),
        (Gm : Set (Fin d → ℝ)).PairwiseDisjoint (fun z ↦ closedAxisRect z (fun i ↦ (r k) ^ a i)) ∧
        (∀ z ∈ Gm, z ∈ J k ∧
          (openAxisRect z (fun i ↦ (r k) ^ a i) ∩
            (Metric.ball c' (r_L / 16) \ C_prev)).Nonempty ∧
          closedAxisRect z (fun i ↦ (r k) ^ a i) ⊆ Metric.closedBall c' (r_L / 8)) ∧
        volume (⋃ z ∈ Gm, closedAxisRect z ((2 : ℝ) • fun i ↦ (r k) ^ (a i + t i))) ≤
          ENNReal.ofReal η_vol ∧
        (c_u / (2 * 80 ^ d)) * r_L ^ d / (∏ i : Fin d, (r k) ^ a i) ≤ (Gm.card : ℝ) := by
  classical
  intro _ a_min
  have ha_min_pos : 0 < a_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ ha i
  have hpow_tend : ∀ {e : ℝ}, 0 < e → Filter.Tendsto (fun k ↦ (r k) ^ e) Filter.atTop (𝓝 0) :=
    fun {e} he ↦ by
      simpa [Function.comp_def, Real.zero_rpow he.ne'] using
        ((Real.continuous_rpow_const he.le).tendsto 0).comp hr_tend
  have hrad_ev : ∀ᶠ k in Filter.atTop, (r k) ^ a_min ≤ min η_rad (r_L / 32) :=
    (hpow_tend ha_min_pos).eventually
      (gt_mem_nhds (lt_min hη_rad (by positivity : 0 < r_L / 32))) |>.mono fun _ h ↦ h.le
  have hvol_ev : ∀ᶠ k in Filter.atTop,
      ((r_L / 4) ^ d * 2 ^ d) * (r k) ^ (∑ i : Fin d, t i) ≤ η_vol := by
    have hmul := (hpow_tend hsum_t).const_mul ((r_L / 4) ^ d * 2 ^ d)
    rw [mul_zero] at hmul; exact (hmul.eventually (gt_mem_nhds hη_vol)).mono fun _ h ↦ h.le
  obtain ⟨k, hk_ge, hk_ubiq, hk_lt1, hk_rad, hk_vol⟩ := ((Filter.eventually_ge_atTop m₀).and
    ((hubiq c' (hB_sub (Metric.mem_ball_self (by positivity))) (r_L / 16) (by positivity)
      hB_sub).and ((hr_tend.eventually (gt_mem_nhds one_pos)).and (hrad_ev.and hvol_ev)))).exists
  have hrk0 : 0 < r k := hr_pos k
  let R : Fin d → ℝ := fun i ↦ (r k) ^ a i
  have hR_pos : ∀ i, 0 < R i := fun i ↦ Real.rpow_pos_of_pos hrk0 _
  have hR_le : ∀ i, R i ≤ r_L / 32 := fun i ↦ (Real.rpow_le_rpow_of_exponent_ge hrk0 hk_lt1.le
    (Finset.inf'_le a (Finset.mem_univ i))).trans (hk_rad.trans (min_le_right _ _))
  let T : (Fin d → ℝ) → (Fin d → ℝ) := fun x i ↦ x i / R i
  let Tinv : (Fin d → ℝ) → (Fin d → ℝ) := fun v i ↦ v i * R i
  have hTTinv : ∀ v, T (Tinv v) = v := fun v ↦ funext fun i ↦ mul_div_cancel_right₀ _ (hR_pos i).ne'
  have hTinvT : ∀ x, Tinv (T x) = x := fun x ↦ funext fun i ↦ div_mul_cancel₀ _ (hR_pos i).ne'
  have hmem_T : ∀ x z {η : ℝ}, 0 ≤ η →
      (T x ∈ Metric.closedBall (T z) η ↔ x ∈ closedAxisRect z (η • R)) := fun x z η hη ↦ by
    rw [Metric.mem_closedBall, dist_pi_le_iff hη]; refine forall_congr' fun i ↦ ?_
    rw [Real.dist_eq, show T x i - T z i = (x i - z i) / R i by dsimp only [T]; ring,
      abs_div, abs_of_pos (hR_pos i), div_le_iff₀ (hR_pos i), Pi.smul_apply, smul_eq_mul]
  let I_rect : Set (Fin d → ℝ) :=
    {y ∈ J k | (openAxisRect y R ∩ (Metric.ball c' (r_L / 16) \ C_prev)).Nonempty}
  obtain ⟨U, hU_sub, hU_disj, hU_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
      (T '' I_rect) id (fun _ ↦ (1 : ℝ)) 1 (fun _ _ ↦ le_rfl) 5 (by norm_num)
  let G_set : Set (Fin d → ℝ) := Tinv '' U
  have hG_sub : G_set ⊆ I_rect := fun z ⟨v, hvU, hvz⟩ ↦ by
    rcases hU_sub hvU with ⟨y, hyI, hyv⟩; rw [← hvz, ← hyv, hTinvT]; exact hyI
  have hG_disj : G_set.PairwiseDisjoint (fun z ↦ closedAxisRect z R) := by
    rintro z₁ ⟨v₁, hv₁, rfl⟩ z₂ ⟨v₂, hv₂, rfl⟩ hne
    rw [Function.onFun, Set.disjoint_left]; intro x hx₁ hx₂
    have h1 := (hmem_T x (Tinv v₁) zero_le_one).mpr (by simpa [one_smul] using hx₁)
    have h2 := (hmem_T x (Tinv v₂) zero_le_one).mpr (by simpa [one_smul] using hx₂)
    rw [hTTinv] at h1 h2
    exact Set.disjoint_left.mp (hU_disj hv₁ hv₂ (fun h ↦ hne (congrArg Tinv h))) h1 h2
  have hG_ball : ∀ z ∈ G_set, closedAxisRect z R ⊆ Metric.closedBall c' (r_L / 8) :=
    fun z hz w hw ↦ by
      obtain ⟨p, hpR, hpB, -⟩ := (hG_sub hz).2
      rw [Metric.mem_closedBall, dist_pi_le_iff (by positivity)]; intro i
      have hpi := abs_lt.mp (by simpa [Real.dist_eq] using
        (dist_pi_lt_iff (by positivity)).mp (Metric.mem_ball.mp hpB) i)
      have h1 := abs_le.mp (hw i); have h2 := abs_lt.mp (hpR i); have := hR_le i
      rw [Real.dist_eq, abs_le]; constructor <;> linarith
  have hG_fin : G_set.Finite := by
    by_contra hinf
    let vol1 : ℝ := (2 : ℝ) ^ d * ∏ i : Fin d, R i
    have hvol1_pos : 0 < vol1 := mul_pos (by positivity) (Finset.prod_pos fun i _ ↦ hR_pos i)
    let N_cap : ℕ := Nat.floor ((r_L / 4) ^ d / vol1) + 1
    obtain ⟨F, hFG, hFcard⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq N_cap
    have hsum_le : ENNReal.ofReal ((N_cap : ℝ) * vol1) ≤ ENNReal.ofReal ((r_L / 4) ^ d) := by
      rw [← hFcard,
        ← volume_biUnion_closedAxisRect_eq F R (fun i ↦ (hR_pos i).le) (hG_disj.subset hFG),
        show ENNReal.ofReal ((r_L / 4) ^ d) = volume (Metric.closedBall c' (r_L / 8)) by
          rw [Real.volume_pi_closedBall c' (by positivity), Fintype.card_fin]; congr 1; ring]
      exact measure_mono (iUnion₂_subset fun z hz ↦ hG_ball z (hFG hz))
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsum_le
    have hlt := (div_lt_iff₀ hvol1_pos).mp (Nat.lt_floor_add_one ((r_L / 4) ^ d / vol1))
    have hN : (N_cap : ℝ) = (Nat.floor ((r_L / 4) ^ d / vol1) : ℝ) + 1 := by push_cast [N_cap]; rfl
    nlinarith
  let Gm : Finset (Fin d → ℝ) := hG_fin.toFinset
  have hGm_mem : ∀ z, z ∈ Gm ↔ z ∈ G_set := fun z ↦ hG_fin.mem_toFinset
  have hcov : (Metric.ball c' (r_L / 16) \ C_prev) ∩ (⋃ y ∈ J k, openAxisRect y R) ⊆
      ⋃ z ∈ Gm, closedAxisRect z ((5 : ℝ) • R) := fun x ⟨⟨hxB, hxC⟩, hxU⟩ ↦ by
    rcases mem_iUnion₂.mp hxU with ⟨y, hyJ, hxy⟩
    obtain ⟨v, hvU, hv_cov⟩ := hU_cov (T y) (mem_image_of_mem T ⟨hyJ, ⟨x, hxy, hxB, hxC⟩⟩)
    refine mem_iUnion₂.mpr ⟨Tinv v, (hGm_mem _).mpr (mem_image_of_mem Tinv hvU), ?_⟩
    rw [← hmem_T x (Tinv v) (by norm_num), hTTinv]
    simpa using hv_cov ((hmem_T x y zero_le_one).mpr (by
      rw [one_smul]; exact show x ∈ closedAxisRect y R from fun i ↦ (hxy i).le))
  have hB_eq : volume (Metric.ball c' (r_L / 16)) = ENNReal.ofReal ((r_L / 8) ^ d) := by
    rw [Real.volume_pi_ball c' (by positivity), Fintype.card_fin]; congr 1; ring
  have hvol_diff : ENNReal.ofReal (c_u / 2) * volume (Metric.ball c' (r_L / 16)) ≤
      volume ((Metric.ball c' (r_L / 16) \ C_prev) ∩ ⋃ y ∈ J k, openAxisRect y R) := by
    have hA_sub : Metric.ball c' (r_L / 16) ∩ (⋃ y ∈ J k, openAxisRect y R) ⊆
        ((Metric.ball c' (r_L / 16) \ C_prev) ∩ ⋃ y ∈ J k, openAxisRect y R) ∪ C_prev :=
      fun x ⟨hxB, hxU⟩ ↦ by
        by_cases hxC : x ∈ C_prev <;> [exact Or.inr hxC; exact Or.inl ⟨⟨hxB, hxC⟩, hxU⟩]
    have h_le_add := hk_ubiq.trans ((measure_mono hA_sub).trans (measure_union_le _ C_prev))
    have hsplit : ENNReal.ofReal (c_u / 2) * volume (Metric.ball c' (r_L / 16)) +
        ENNReal.ofReal (c_u / 2) * volume (Metric.ball c' (r_L / 16)) =
        ENNReal.ofReal c_u * volume (Metric.ball c' (r_L / 16)) := by
      rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    rw [← hsplit] at h_le_add
    exact ENNReal.le_of_add_le_add_right
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by rw [hB_eq]; exact ENNReal.ofReal_ne_top))
      (h_le_add.trans (add_le_add le_rfl hC_vol))
  have hGm_disj : (Gm : Set (Fin d → ℝ)).PairwiseDisjoint (fun z ↦ closedAxisRect z R) :=
    fun z₁ hz₁ z₂ hz₂ hne ↦ hG_disj ((hGm_mem _).mp hz₁) ((hGm_mem _).mp hz₂) hne
  obtain ⟨hv1, hv2⟩ := rect_vitali_vol_and_card_bounds hrk0 hr_L hc_u hk_vol Gm hGm_disj
    (fun z hz ↦ hG_ball z ((hGm_mem _).mp hz)) (hvol_diff.trans (measure_mono hcov))
  exact ⟨k, hk_ge, hrk0, hk_lt1, hk_rad, Gm, hGm_disj,
    (fun z hz ↦ ⟨(hG_sub ((hGm_mem _).mp hz)).1, (hG_sub ((hGm_mem _).mp hz)).2,
      hG_ball z ((hGm_mem _).mp hz)⟩), hv1, hv2⟩

/-- Grid-child invariants for a single Cantor round: total weight formula, grid cardinality lower
bound, ball containment in `openAxisRect z R'`, $3r$-disjointness of child balls, and the
ball-intersection weight bound. -/
theorem rectRound_children_props {d : ℕ} (Gm : Finset (Fin d → ℝ)) (R R' : Fin d → ℝ)
    {δ u : ℝ} (hδ : 0 < δ) (hu : 0 ≤ u) (hR : ∀ i, 0 < R i) (hδ_le : ∀ i, δ ≤ R' i)
    (hR'_le : ∀ i, R' i ≤ R i)
    (hdisj : (Gm : Set (Fin d → ℝ)).PairwiseDisjoint (fun z ↦ closedAxisRect z R)) :
    let Q := ∀ i : Fin d, Fin (Nat.floor (R' i / δ))
    let children : List ((Fin d → ℝ) × ℝ × ℝ) :=
      Gm.toList.flatMap fun z ↦ (Finset.univ : Finset Q).toList.map fun q ↦
        (rectGridPt z R' δ q, δ / 4, u)
    (children.map (·.2.2)).sum = (Gm.card : ℝ) * (Fintype.card Q : ℝ) * u ∧
    (2 : ℝ)⁻¹ ^ d * (∏ i : Fin d, R' i) / δ ^ d ≤ (Fintype.card Q : ℝ) ∧
    (∀ b ∈ children, b.2.2 = u ∧ b.2.1 = δ / 4 ∧
      ∃ z ∈ Gm, Metric.closedBall b.1 (3 * b.2.1) ⊆ openAxisRect z R') ∧
    children.Pairwise (fun b₁ b₂ ↦
      Disjoint (Metric.closedBall b₁.1 (3 * b₁.2.1)) (Metric.closedBall b₂.1 (3 * b₂.2.1))) ∧
    (∀ (y : Fin d → ℝ) (ρ : ℝ) (S : List ((Fin d → ℝ) × ℝ × ℝ)),
      δ / 4 ≤ ρ → S.Sublist children →
      (∀ b ∈ S, (Metric.closedBall b.1 b.2.1 ∩ Metric.ball y ρ).Nonempty) →
      (S.map (·.2.2)).sum ≤ 18 ^ d * (∏ i : Fin d, max 1 (ρ / R i)) *
        (∏ i : Fin d, min (R' i) ρ / δ) * u) := by
  classical
  intro Q children
  have hgrid := fun z ↦ rectGrid_props z R' hδ hδ_le
  let g : (Fin d → ℝ) → List ((Fin d → ℝ) × ℝ × ℝ) := fun z ↦
    (Finset.univ : Finset Q).toList.map fun q ↦ (rectGridPt z R' δ q, δ / 4, u)
  have hmem : ∀ b ∈ children, ∃ z ∈ Gm, ∃ q : Q, b = (rectGridPt z R' δ q, δ / 4, u) := by
    intro b hb; rcases List.mem_flatMap.mp hb with ⟨z, hz, hbz⟩
    rcases List.mem_map.mp hbz with ⟨q, -, rfl⟩; exact ⟨z, Finset.mem_toList.mp hz, q, rfl⟩
  have hsum_rep : ∀ (l : List ((Fin d → ℝ) × ℝ × ℝ)),
      (∀ b ∈ l, b.2.2 = u) → (l.map (·.2.2)).sum = (l.length : ℝ) * u := fun l hl ↦ by
    have hrep : l.map (·.2.2) = List.replicate l.length u := by
      rw [List.eq_replicate_iff]; refine ⟨by simp, fun x hx ↦ ?_⟩
      rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩; exact hl b hb
    simp [hrep]
  have hch_len : children.length = Gm.card * Fintype.card Q := by
    have hconst : (Gm.toList.map fun z ↦ (g z).length) =
        List.replicate Gm.card (Fintype.card Q) := by
      rw [List.eq_replicate_iff]; refine ⟨by simp, fun n hn ↦ ?_⟩
      rcases List.mem_map.mp hn with ⟨z, -, rfl⟩
      dsimp only [g]; rw [List.length_map, Finset.length_toList, Finset.card_univ]
    rw [show children = Gm.toList.flatMap g from rfl, List.length_flatMap, hconst,
      List.sum_replicate, smul_eq_mul]
  have hsum_ch : (children.map (·.2.2)).sum = (Gm.card : ℝ) * (Fintype.card Q : ℝ) * u := by
    rw [hsum_rep children fun b hb ↦ by obtain ⟨_, -, _, rfl⟩ := hmem b hb; rfl, hch_len,
      Nat.cast_mul]
  have hq_card : (2 : ℝ)⁻¹ ^ d * (∏ i : Fin d, R' i) / δ ^ d ≤ (Fintype.card Q : ℝ) := by
    simp only [Q, Fintype.card_pi, Fintype.card_fin, Nat.cast_prod]
    calc (2 : ℝ)⁻¹ ^ d * (∏ i : Fin d, R' i) / δ ^ d
        = ∏ i : Fin d, ((1 / 2 : ℝ) * (R' i / δ)) := by
          simp only [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin, one_div]; ring
      _ ≤ ∏ i : Fin d, (Nat.floor (R' i / δ) : ℝ) := by
          gcongr with i
          · exact fun i _ ↦ mul_nonneg (by norm_num) (div_nonneg (hδ.le.trans (hδ_le i)) hδ.le)
          · exact (hgrid 0).1 i
  have hch_mem : ∀ b ∈ children, b.2.2 = u ∧ b.2.1 = δ / 4 ∧
      ∃ z ∈ Gm, Metric.closedBall b.1 (3 * b.2.1) ⊆ openAxisRect z R' := fun b hb ↦ by
    obtain ⟨z, hz, q, rfl⟩ := hmem b hb
    exact ⟨rfl, rfl, z, hz, (hgrid z).2.1 q⟩
  have hch_pw : children.Pairwise (fun b₁ b₂ ↦
      Disjoint (Metric.closedBall b₁.1 (3 * b₁.2.1)) (Metric.closedBall b₂.1 (3 * b₂.2.1))) := by
    rw [show children = Gm.toList.flatMap g from rfl, List.pairwise_flatMap]
    refine ⟨fun z _ ↦ ?_,
        (Gm.nodup_toList).imp_of_mem fun {z₁ z₂} hz₁ hz₂ hne b₁ hb₁ b₂ hb₂ ↦ ?_⟩
    · rw [List.pairwise_map]
      exact ((Finset.univ : Finset Q).nodup_toList).imp fun hq ↦ (hgrid z).2.2 _ _ hq
    · rcases List.mem_map.mp hb₁ with ⟨q₁, -, rfl⟩
      rcases List.mem_map.mp hb₂ with ⟨q₂, -, rfl⟩
      refine (hdisj (Finset.mem_toList.mp hz₁) (Finset.mem_toList.mp hz₂) hne).mono ?_ ?_
      · exact fun x hx i ↦ (((hgrid z₁).2.1 q₁ (by simpa using hx)) i).le.trans (hR'_le i)
      · exact fun x hx i ↦ (((hgrid z₂).2.1 q₂ (by simpa using hx)) i).le.trans (hR'_le i)
  refine ⟨hsum_ch, hq_card, hch_mem, hch_pw, fun y ρ S hρ hS hmeet ↦ ?_⟩
  have hmin_nn : ∀ i, 0 ≤ min (R' i) ρ / δ := fun i ↦
    div_nonneg (le_min (hδ.le.trans (hδ_le i)) (by linarith)) hδ.le
  have hS_sum : (S.map (·.2.2)).sum = (S.length : ℝ) * u :=
    hsum_rep S fun b hb ↦ (hch_mem b (hS.subset hb)).1
  have hsingle : ∀ z (S₁ : List ((Fin d → ℝ) × ℝ × ℝ)), S₁.Sublist (g z) →
      (∀ b ∈ S₁, (Metric.closedBall b.1 b.2.1 ∩ Metric.ball y ρ).Nonempty) →
      (S₁.length : ℝ) ≤ 6 ^ d * ∏ i : Fin d, (min (R' i) ρ / δ) ∧
      (S₁ ≠ [] → (closedAxisRect z R ∩ Metric.ball y ρ).Nonempty) := fun z S₁ hS₁ hm₁ ↦ by
    obtain ⟨Qs, hQs_sub, rfl⟩ := List.sublist_map_iff.mp hS₁
    have hQs_nd : Qs.Nodup := ((Finset.univ : Finset Q).nodup_toList).sublist hQs_sub
    let Qm : Finset Q := Finset.univ.filter fun q ↦
      (Metric.closedBall (rectGridPt z R' δ q) (δ / 4) ∩ Metric.ball y ρ).Nonempty
    have hQs_len : (Qs.length : ℝ) ≤ (Qm.card : ℝ) := by
      exact_mod_cast (List.toFinset_card_of_nodup hQs_nd).symm.trans_le
        (Finset.card_le_card fun q hq ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ q, hm₁ _ (List.mem_map.mpr ⟨q, List.mem_toFinset.mp hq, rfl⟩)⟩)
    have hbd := rectGrid_meet_card_le z R' hδ hδ_le y hρ Qm fun q hq ↦ (Finset.mem_filter.mp hq).2
    refine ⟨by simpa using hQs_len.trans hbd, fun hne ↦ ?_⟩
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil Qs (by simpa using hne)
    refine (hm₁ _ (List.mem_map.mpr ⟨q, hq, rfl⟩)).mono (inter_subset_inter_left _ fun x hx i ↦ ?_)
    exact (((hgrid z).2.1 q (Metric.closedBall_subset_closedBall (by linarith) hx)) i).le.trans
      (hR'_le i)
  have hflat : ∀ (l : List (Fin d → ℝ)) (S' : List ((Fin d → ℝ) × ℝ × ℝ)),
      S'.Sublist (l.flatMap g) →
      (∀ b ∈ S', (Metric.closedBall b.1 b.2.1 ∩ Metric.ball y ρ).Nonempty) →
      (S'.length : ℝ) ≤ ((l.filter fun z ↦
        decide ((closedAxisRect z R ∩ Metric.ball y ρ).Nonempty)).length : ℝ) *
          (6 ^ d * ∏ i : Fin d, (min (R' i) ρ / δ)) := by
    intro l S' hS' hm'; induction l generalizing S' with
    | nil => rw [List.flatMap_nil, List.sublist_nil] at hS'; subst hS'; simp
    | cons z zs ih =>
      rw [List.flatMap_cons] at hS'
      obtain ⟨S₁, S₂, hS'_eq, hS₁, hS₂⟩ := List.sublist_append_iff.mp hS'; subst hS'_eq
      have ih2 := ih S₂ hS₂ fun b hb ↦ hm' b (List.mem_append_right S₁ hb)
      rcases eq_or_ne S₁ [] with rfl | hne
      · simp only [List.nil_append]
        refine ih2.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity)
          (Finset.prod_nonneg fun i _ ↦ hmin_nn i)))
        exact_mod_cast (by rw [List.filter_cons]; split_ifs <;> simp)
      · obtain ⟨hlen1, hmeet1⟩ := hsingle z S₁ hS₁ fun b hb ↦ hm' b (List.mem_append_left S₂ hb)
        have hf_cons :
            (List.filter (fun w ↦ decide ((closedAxisRect w R ∩ Metric.ball y ρ).Nonempty))
              (z :: zs)).length = (List.filter (fun w ↦
                decide ((closedAxisRect w R ∩ Metric.ball y ρ).Nonempty)) zs).length + 1 := by
          simp [decide_eq_true (hmeet1 hne)]
        rw [List.length_append, Nat.cast_add, hf_cons, Nat.cast_add, Nat.cast_one, add_mul,
          one_mul]; linarith
  let Gm_meet := Gm.filter fun z ↦ (closedAxisRect z R ∩ Metric.ball y ρ).Nonempty
  have hGm_len : ((Gm.toList.filter fun z ↦
      decide ((closedAxisRect z R ∩ Metric.ball y ρ).Nonempty)).length : ℝ) ≤
      (Gm_meet.card : ℝ) := by
    have hnd := (Gm.nodup_toList).sublist (List.filter_sublist (l := Gm.toList)
      (p := fun z ↦ decide ((closedAxisRect z R ∩ Metric.ball y ρ).Nonempty)))
    exact_mod_cast (List.toFinset_card_of_nodup hnd).symm.trans_le
      (Finset.card_le_card fun z hz ↦ by
        have hz' := List.mem_filter.mp (List.mem_toFinset.mp hz)
        exact Finset.mem_filter.mpr ⟨Finset.mem_toList.mp hz'.1, of_decide_eq_true hz'.2⟩)
  have hGm_bd := rectFamily_meet_card_le Gm_meet R hR (hdisj.subset (Finset.filter_subset _ _)) y
    ((by positivity : 0 < δ / 4).trans_le hρ) fun z hz ↦ (Finset.mem_filter.mp hz).2
  have hlen_le : (S.length : ℝ) ≤
      (3 ^ d * ∏ i : Fin d, max 1 (ρ / R i)) * (6 ^ d * ∏ i : Fin d, (min (R' i) ρ / δ)) :=
    (hflat Gm.toList S hS hmeet).trans (mul_le_mul_of_nonneg_right (hGm_len.trans hGm_bd)
      (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ ↦ hmin_nn i)))
  rw [hS_sum]
  refine (mul_le_mul_of_nonneg_right hlen_le hu).trans_eq ?_
  rw [show (18 : ℝ) ^ d = 3 ^ d * 6 ^ d by rw [← mul_pow]; norm_num]; ring

/-- Invariant predicate satisfied by every round `rd : RectRound d` constructed in
`MeasureTheory.exists_rect_rounds`. -/
structure RectRoundOk {d : ℕ} (a t : Fin d → ℝ) (J : ℕ → Set (Fin d → ℝ))
    (r : ℕ → ℝ) (c' : Fin d → ℝ) (r_L c_u : ℝ) (m₀ : ℕ) (rd : RectRound d) : Prop where
  /-- Round index is at least `m₀`. -/
  k_ge : m₀ ≤ rd.k
  /-- Positive scale `r rd.k`. -/
  rk_pos : 0 < r rd.k
  /-- Subunit scale `r rd.k < 1`. -/
  rk_lt1 : r rd.k < 1
  /-- Ambient half-side lengths equal `(r rd.k) ^ a i`. -/
  R_eq : rd.R = (fun i ↦ (r rd.k) ^ a i)
  /-- Shrunk half-side lengths equal `(r rd.k) ^ (a i + t i)`. -/
  R'_eq : rd.R' = (fun i ↦ (r rd.k) ^ (a i + t i))
  /-- Positive grid mesh `δ`. -/
  δ_pos : 0 < rd.δ
  /-- Mesh `δ` fits inside every shrunk side length `R' i`. -/
  δ_le : ∀ i, rd.δ ≤ rd.R' i
  /-- Shrunk side lengths are bounded by ambient side lengths. -/
  R'_le : ∀ i, rd.R' i ≤ rd.R i
  /-- Ambient side lengths fit inside `r_L / 32`. -/
  R_le : ∀ i, rd.R i ≤ r_L / 32
  /-- Vitali rectangles `closedAxisRect z rd.R` are pairwise disjoint across `rd.Gm`. -/
  Gm_disj : (rd.Gm : Set (Fin d → ℝ)).PairwiseDisjoint (fun z ↦ closedAxisRect z rd.R)
  /-- Vitali centers lie in `J rd.k` and rectangles lie in `closedBall c' (r_L / 8)`. -/
  Gm_sub : ∀ z ∈ rd.Gm, z ∈ J rd.k ∧ closedAxisRect z rd.R ⊆ Metric.closedBall c' (r_L / 8)
  /-- Positive child weight `rd.u`. -/
  u_pos : 0 < rd.u
  /-- Exact weight formula `rd.u = 4⁻¹^d * δ^d * (∏ R) / (∏ R')`. -/
  u_eq : rd.u = (4 : ℝ)⁻¹ ^ d * rd.δ ^ d * (∏ i, rd.R i) / (∏ i, rd.R' i)
  /-- Child ball weight, radius, and `openAxisRect` containment properties. -/
  ch_mem : ∀ b ∈ rd.children, b.2.2 = rd.u ∧ b.2.1 = rd.δ / 4 ∧
    ∃ z ∈ rd.Gm, Metric.closedBall b.1 (3 * b.2.1) ⊆ openAxisRect z rd.R'
  /-- Wang--Wu Frostman upper bound on child weight `rd.u`. -/
  u_le : rd.u ≤ (rd.δ / 4) ^ wangWuDim a t
  /-- Total round child weight lower bound `(c_u / (2 * 640 ^ d)) * r_L ^ d`. -/
  sum_lb : (c_u / (2 * 640 ^ d)) * r_L ^ d ≤ (rd.children.map (·.2.2)).sum
  /-- Child balls are pairwise `3r`-disjoint. -/
  ch_pw : rd.children.Pairwise (fun b₁ b₂ ↦
    Disjoint (Metric.closedBall b₁.1 (3 * b₁.2.1)) (Metric.closedBall b₂.1 (3 * b₂.2.1)))
  /-- Ball-intersection weight upper bound for arbitrary sublists of `rd.children`. -/
  ch_bd : ∀ (y : Fin d → ℝ) (ρ : ℝ) (S : List ((Fin d → ℝ) × ℝ × ℝ)),
    rd.δ / 4 ≤ ρ → S.Sublist rd.children →
    (∀ b ∈ S, (Metric.closedBall b.1 b.2.1 ∩ Metric.ball y ρ).Nonempty) →
    (S.map (·.2.2)).sum ≤ 18 ^ d * (∏ i : Fin d, max 1 (ρ / rd.R i)) *
      (∏ i : Fin d, min (rd.R' i) ρ / rd.δ) * rd.u

/-- Constructs a list of `T` pairwise-separated Cantor rounds inside `ball c' (r_L / 16)`,
each satisfying `RectRoundOk`, with shrunk rectangles disjoint from all later ambient rectangles
and total volume budget below `(c_u / 2) * volume (ball c' (r_L / 16))`. -/
theorem exists_rect_rounds {d : ℕ} (hd : 1 ≤ d) {a t : Fin d → ℝ}
    (ha : ∀ i, 0 < a i) (ht : ∀ i, 0 ≤ t i) (hsum_t : 0 < ∑ i : Fin d, t i)
    {J : ℕ → Set (Fin d → ℝ)} {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0)) {c_u : ℝ} (hc_u : 0 < c_u)
    (hubiq : ∀ x₀ ∈ Set.Icc (0 : Fin d → ℝ) 1, ∀ r₀ > 0,
      Metric.ball x₀ r₀ ⊆ Set.Icc (0 : Fin d → ℝ) 1 →
      ∀ᶠ k in Filter.atTop, ENNReal.ofReal c_u * volume (Metric.ball x₀ r₀) ≤
        volume (Metric.ball x₀ r₀ ∩ ⋃ y ∈ J k, openAxisRect y (fun i ↦ (r k) ^ (a i))))
    {c' : Fin d → ℝ} {r_L : ℝ} (hr_L : 0 < r_L)
    (hB_sub : Metric.ball c' (r_L / 16) ⊆ Set.Icc (0 : Fin d → ℝ) 1) (m₀ T : ℕ) :
    ∃ (rounds : List (RectRound d)) (η_rad : ℝ),
      rounds.length = T ∧ 0 < η_rad ∧ (∀ rd ∈ rounds, η_rad ≤ rd.δ / 8) ∧
      volume (⋃ rd ∈ rounds, ⋃ z ∈ rd.Gm, closedAxisRect z ((2 : ℝ) • rd.R')) ≤
        ENNReal.ofReal ((c_u / 2) * (r_L / 8) ^ d * (1 - (2 : ℝ)⁻¹ ^ T)) ∧
      (∀ rd ∈ rounds, RectRoundOk a t J r c' r_L c_u m₀ rd) ∧
      rounds.Pairwise (fun rd₁ rd₂ ↦ (∀ i, rd₂.R i ≤ rd₁.δ / 8) ∧
        ∀ z₁ ∈ rd₁.Gm, ∀ z₂ ∈ rd₂.Gm,
          Disjoint (closedAxisRect z₁ rd₁.R') (closedAxisRect z₂ rd₂.R)) := by
  classical
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let A_max : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ a i + t i)
  induction T with
  | zero =>
    refine ⟨[], 1, rfl, one_pos, by simp, ?_, by simp, List.Pairwise.nil⟩
    simp [ENNReal.ofReal_zero]
  | succ T ih =>
    obtain ⟨rounds, η_rad, hlen, hη_pos, hη_le, hvol, hprops, hpw⟩ := ih
    let C_prev : Set (Fin d → ℝ) :=
      ⋃ rd ∈ rounds, ⋃ z ∈ rd.Gm, closedAxisRect z ((2 : ℝ) • rd.R')
    have hB_eq : volume (Metric.ball c' (r_L / 16)) = ENNReal.ofReal ((r_L / 8) ^ d) := by
      rw [Real.volume_pi_ball c' (by positivity), Fintype.card_fin]; congr 1; ring
    have hC_vol :
        volume C_prev ≤ ENNReal.ofReal (c_u / 2) * volume (Metric.ball c' (r_L / 16)) := by
      rw [hB_eq, ← ENNReal.ofReal_mul (by positivity)]
      refine hvol.trans (ENNReal.ofReal_le_ofReal ?_)
      have h1_le : (1 - (2 : ℝ)⁻¹ ^ T) ≤ 1 := by
        linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ T by positivity]
      nlinarith [show 0 ≤ (c_u / 2) * (r_L / 8) ^ d by positivity]
    let η_vol : ℝ := (c_u / 2) * (r_L / 8) ^ d * (2 : ℝ)⁻¹ ^ (T + 1)
    have hη_vol : 0 < η_vol := by positivity
    obtain ⟨k, hk_ge, hrk0, hk_lt1, hk_rad, Gm, hGm_disj, hGm_props, hGm_vol, hGm_card⟩ :=
      exists_rect_vitali_pack hd ha hsum_t hr_pos hr_tend hc_u hubiq hr_L hB_sub hC_vol m₀
        hη_pos hη_vol
    let R : Fin d → ℝ := fun i ↦ (r k) ^ a i
    let R' : Fin d → ℝ := fun i ↦ (r k) ^ (a i + t i)
    let δ : ℝ := (r k) ^ A_max
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hrk0 _
    have hR_pos : ∀ i, 0 < R i := fun i ↦ Real.rpow_pos_of_pos hrk0 _
    have hR'_pos : ∀ i, 0 < R' i := fun i ↦ Real.rpow_pos_of_pos hrk0 _
    have hδ_le : ∀ i, δ ≤ R' i := fun i ↦ Real.rpow_le_rpow_of_exponent_ge hrk0 hk_lt1.le
      (Finset.le_sup' (fun j ↦ a j + t j) (Finset.mem_univ i))
    have hR'_le : ∀ i, R' i ≤ R i := fun i ↦
      Real.rpow_le_rpow_of_exponent_ge hrk0 hk_lt1.le (by linarith [ht i])
    have hR_le : ∀ i, R i ≤ min η_rad (r_L / 32) := fun i ↦ (Real.rpow_le_rpow_of_exponent_ge hrk0
      hk_lt1.le (Finset.inf'_le a (Finset.mem_univ i))).trans hk_rad
    let u : ℝ := (4 : ℝ)⁻¹ ^ d * δ ^ d * (∏ i : Fin d, R i) / (∏ i : Fin d, R' i)
    have hu_pos : 0 < u := by
      have h1 : 0 < ∏ i : Fin d, R i := Finset.prod_pos fun i _ ↦ hR_pos i
      have h2 : 0 < ∏ i : Fin d, R' i := Finset.prod_pos fun i _ ↦ hR'_pos i
      positivity
    let Q := ∀ i : Fin d, Fin (Nat.floor (R' i / δ))
    let ch : List ((Fin d → ℝ) × ℝ × ℝ) := Gm.toList.flatMap fun z ↦
      (Finset.univ : Finset Q).toList.map fun q ↦ (rectGridPt z R' δ q, δ / 4, u)
    obtain ⟨hch_sum, hq_card, hch_mem, hch_pw, hch_bd⟩ :=
      rectRound_children_props Gm R R' hδ_pos hu_pos.le hR_pos hδ_le hR'_le hGm_disj
    have hu_le : u ≤ (δ / 4) ^ wangWuDim a t := wangWu_u_le_rpow hd ha ht hrk0 hk_lt1
    have hsum_lb : (c_u / (2 * 640 ^ d)) * r_L ^ d ≤ (ch.map (·.2.2)).sum := by
      rw [hch_sum]
      have hprod_R' : 0 < ∏ i : Fin d, R' i := Finset.prod_pos fun i _ ↦ hR'_pos i
      have hprod_R : 0 < ∏ i : Fin d, R i := Finset.prod_pos fun i _ ↦ hR_pos i
      have h1 : ((c_u / (2 * 80 ^ d)) * r_L ^ d / ∏ i : Fin d, R i) *
          ((2 : ℝ)⁻¹ ^ d * (∏ i : Fin d, R' i) / δ ^ d) * u ≤
          (Gm.card : ℝ) * (Fintype.card Q : ℝ) * u :=
        mul_le_mul_of_nonneg_right (mul_le_mul hGm_card hq_card (by positivity) (by positivity))
          hu_pos.le
      refine le_trans (le_of_eq ?_) h1
      dsimp only [u]; rw [inv_pow, inv_pow,
        show (640 : ℝ) ^ d = (80 : ℝ) ^ d * 2 ^ d * 4 ^ d by rw [← mul_pow, ← mul_pow]; norm_num]
      field_simp [hprod_R'.ne', hprod_R.ne', hδ_pos.ne']
    let rd : RectRound d := ⟨k, R, R', δ, Gm, u, ch⟩
    refine ⟨rounds ++ [rd], min η_rad (δ / 8), by simp [hlen], lt_min hη_pos (by positivity),
      fun rd' hrd' ↦ ?_, ?_, fun rd' hrd' ↦ ?_, ?_⟩
    · rcases List.mem_append.mp hrd' with h | h
      · exact (min_le_left _ _).trans (hη_le rd' h)
      · rw [List.mem_singleton.mp h]; exact min_le_right _ _
    · have hU_eq : (⋃ rd' ∈ rounds ++ [rd], ⋃ z ∈ rd'.Gm, closedAxisRect z ((2 : ℝ) • rd'.R')) =
          C_prev ∪ ⋃ z ∈ Gm, closedAxisRect z ((2 : ℝ) • R') := by
        ext x; simp [C_prev, rd, R', or_comm]
      rw [hU_eq]
      refine (measure_union_le _ _).trans ((add_le_add hvol hGm_vol).trans ?_)
      have hsub_nn : 0 ≤ (c_u / 2) * (r_L / 8) ^ d * (1 - (2 : ℝ)⁻¹ ^ T) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))
      rw [← ENNReal.ofReal_add hsub_nn hη_vol.le]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_); dsimp only [η_vol]; ring
    · rcases List.mem_append.mp hrd' with h | h
      · exact hprops rd' h
      · rw [List.mem_singleton.mp h]
        exact ⟨hk_ge, hrk0, hk_lt1, rfl, rfl, hδ_pos, hδ_le, hR'_le,
          fun i ↦ (hR_le i).trans (min_le_right _ _), hGm_disj,
          fun z hz ↦ ⟨(hGm_props z hz).1, (hGm_props z hz).2.2⟩, hu_pos, rfl, hch_mem,
          hu_le, hsum_lb, hch_pw, hch_bd⟩
    · rw [List.pairwise_append]
      refine ⟨hpw, List.pairwise_singleton _ _, fun rd₁ hrd₁ rd₂ hrd₂ ↦ ?_⟩
      rw [List.mem_singleton.mp hrd₂]
      have hrad₁ : ∀ i, R i ≤ rd₁.δ / 8 := fun i ↦
        (hR_le i).trans ((min_le_left _ _).trans (hη_le rd₁ hrd₁))
      refine ⟨hrad₁, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
      rw [Set.disjoint_left]; intro w hw₁ hw₂
      obtain ⟨x, hxR, -, hxC⟩ := (hGm_props z₂ hz₂).2.1
      apply hxC; refine mem_iUnion₂.mpr ⟨rd₁, hrd₁, mem_iUnion₂.mpr ⟨z₁, hz₁, fun i ↦ ?_⟩⟩
      have h1 := abs_lt.mp (hxR i); have h2 := abs_le.mp (hw₂ i); have h3 := abs_le.mp (hw₁ i)
      have h4 := hrad₁ i; have h5 := (hprops rd₁ hrd₁).δ_le i
      rw [Pi.smul_apply, smul_eq_mul, abs_le]; constructor <;> linarith

end VitaliCantorRounds

end MeasureTheory

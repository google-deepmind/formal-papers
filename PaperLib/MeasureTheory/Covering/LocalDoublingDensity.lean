module

public import PaperLib.MeasureTheory.Geometric.AhlforsRegular

import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Locally Doubling Measures and the Full-Measure Local Density Criterion

Locally doubling measures on a subset `K` of a pseudometric space `X`
(`MeasureTheory.IsLocallyDoublingOn μ K`), bridges from Ahlfors regularity, Mathlib's
`IsUnifLocDoublingMeasure`, and real-valued measures `μ.real`, and the Vitali `5r`-covering
full-measure local density criterion: if a finite Borel measure `μ` on a separable pseudometric
space is locally doubling on `K` and a `μ`-null-measurable set `E` has uniform lower density
`c > 0` on small balls around each `x ∈ K`, then `μ (K \ E) = 0` (and `μ E = μ Set.univ`, or
`μ E = 1` for probability measures, when `μ Kᶜ = 0`).

## Main declarations

- `MeasureTheory.IsLocallyDoublingOn`, `MeasureTheory.isLocallyDoublingOn_def`,
  `MeasureTheory.isLocallyDoublingOn_iff`, `MeasureTheory.IsLocallyDoublingOn.mono_set`,
  `MeasureTheory.isLocallyDoublingOn_empty`,
  `MeasureTheory.IsLocallyDoublingOn.ball_two_pow_mul_le`,
  `MeasureTheory.IsLocallyDoublingOn.ball_five_mul_le`,
  `MeasureTheory.isLocallyDoublingOn_of_measureReal`
- `MeasureTheory.IsAhlforsRegularUpTo.isLocallyDoublingOn`,
  `MeasureTheory.IsUnifLocAhlforsRegularOn.isLocallyDoublingOn`,
  `MeasureTheory.IsUnifLocDoublingMeasure.isLocallyDoublingOn`
- `MeasureTheory.measure_diff_eq_zero_of_forall_pos_density`,
  `MeasureTheory.measure_eq_univ_of_forall_pos_density`,
  `MeasureTheory.measure_eq_one_of_forall_pos_density`,
  `MeasureTheory.measure_eq_one_of_forall_pos_density_of_measurableSet`,
  `MeasureTheory.measure_eq_one_of_uniform_pos_density`,
  `MeasureTheory.measure_diff_eq_zero_of_forall_pos_density_measureReal`,
  `MeasureTheory.measure_eq_univ_of_forall_pos_density_measureReal`,
  `MeasureTheory.measure_eq_one_of_forall_pos_density_measureReal`,
  `MeasureTheory.measure_diff_eq_zero_of_forall_pos_density_closedBall`,
  `MeasureTheory.measure_eq_univ_of_forall_pos_density_closedBall`,
  `MeasureTheory.measure_eq_one_of_forall_pos_density_closedBall`
- `MeasureTheory.isLocallyDoublingOn_volume_univ`, `MeasureTheory.isLocallyDoublingOn_volume_Icc`,
  `MeasureTheory.not_measure_eq_one_of_zero_density`,
  `MeasureTheory.exists_isFiniteMeasure_not_isLocallyDoublingOn_real`
-/

@[expose] public section

open Filter Function Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Locally Doubling Measures on a Set -/

section LocallyDoubling

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- A measure `μ` on a pseudometric space `X` is *locally doubling on `K`* if there is a uniform
constant `C > 0` such that every `x ∈ K` admits a scale `r₀ > 0` with
`μ (B(x, 2r)) ≤ C · μ (B(x, r))` for all `0 < r ≤ r₀`. -/
def IsLocallyDoublingOn (μ : Measure X) (K : Set X) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
    μ (Metric.ball x (2 * r)) ≤ ENNReal.ofReal C * μ (Metric.ball x r)

/-- Definitional unfolding of `MeasureTheory.IsLocallyDoublingOn`. -/
theorem isLocallyDoublingOn_def (μ : Measure X) (K : Set X) :
    IsLocallyDoublingOn μ K = (∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
        μ (Metric.ball x (2 * r)) ≤ ENNReal.ofReal C * μ (Metric.ball x r)) := rfl

/-- Characterization of `MeasureTheory.IsLocallyDoublingOn` by its defining condition. -/
@[simp, grind =]
theorem isLocallyDoublingOn_iff {μ : Measure X} {K : Set X} :
    IsLocallyDoublingOn μ K ↔ ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
        μ (Metric.ball x (2 * r)) ≤ ENNReal.ofReal C * μ (Metric.ball x r) := Iff.rfl

/-- Every measure is vacuously locally doubling on the empty set. -/
theorem isLocallyDoublingOn_empty (μ : Measure X) : IsLocallyDoublingOn μ (∅ : Set X) :=
  ⟨1, zero_lt_one, fun _ hx ↦ False.elim hx⟩

variable {μ : Measure X} {K K' : Set X}

/-- Local doubling is antitonic in the set `K`. -/
theorem IsLocallyDoublingOn.mono_set (h : IsLocallyDoublingOn μ K) (hK' : K' ⊆ K) :
    IsLocallyDoublingOn μ K' := by
  obtain ⟨C, hC, hdoub⟩ := h; exact ⟨C, hC, fun x hx ↦ hdoub x (hK' hx)⟩

/-- Iterating local doubling `n` times controls balls of radius `2 ^ n * r` by `C ^ n`. -/
theorem IsLocallyDoublingOn.ball_two_pow_mul_le (h : IsLocallyDoublingOn μ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ (n : ℕ) (r : ℝ),
      0 < r → 2 ^ n * r ≤ 2 * r₀ →
      μ (Metric.ball x (2 ^ n * r)) ≤ ENNReal.ofReal (C ^ n) * μ (Metric.ball x r) := by
  obtain ⟨C, hC, hdoub⟩ := h
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  obtain ⟨r₀, hr₀, hball⟩ := hdoub x hx
  refine ⟨r₀, hr₀, fun n ↦ ?_⟩
  induction n with
  | zero => intro r _ _; simp
  | succ n ih =>
    intro r hr hle
    have hrn_pos : 0 < 2 ^ n * r := mul_pos (pow_pos zero_lt_two n) hr
    have hrn_le : 2 ^ n * r ≤ r₀ := by
      have : 2 * (2 ^ n * r) = 2 ^ (n + 1) * r := by ring
      linarith
    have hstep := hball (2 ^ n * r) hrn_pos hrn_le
    have hprev := ih r hr (by linarith)
    calc μ (Metric.ball x (2 ^ (n + 1) * r))
        = μ (Metric.ball x (2 * (2 ^ n * r))) := by ring_nf
      _ ≤ ENNReal.ofReal C * μ (Metric.ball x (2 ^ n * r)) := hstep
      _ ≤ ENNReal.ofReal C * (ENNReal.ofReal (C ^ n) * μ (Metric.ball x r)) := by gcongr
      _ = ENNReal.ofReal (C ^ (n + 1)) * μ (Metric.ball x r) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hC.le, pow_succ']

/-- Local doubling controls `5r`-enlarged open balls by a uniform constant at small radii. -/
theorem IsLocallyDoublingOn.ball_five_mul_le (h : IsLocallyDoublingOn μ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      μ (Metric.ball x (5 * r)) ≤ ENNReal.ofReal C * μ (Metric.ball x r) := by
  obtain ⟨C, hC, hpow⟩ := h.ball_two_pow_mul_le
  refine ⟨C ^ 3, pow_pos hC 3, fun x hx ↦ ?_⟩
  obtain ⟨r₀, hr₀, hball⟩ := hpow x hx
  exact ⟨r₀ / 4, by positivity, fun r hr hle ↦
    (measure_mono (Metric.ball_subset_ball (by norm_num; linarith))).trans
      (hball 3 r hr (by norm_num; linarith))⟩

/-- Any measure that is Ahlfors `(s, c₁, c₂)`-regular on `K` up to scale `R₀` with `μ Kᶜ = 0` is
locally doubling on `K`. -/
theorem IsAhlforsRegularUpTo.isLocallyDoublingOn {s c₁ c₂ : ℝ} {R₀ : ℝ≥0∞}
    (h : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ K) (hK : μ Kᶜ = 0) :
    IsLocallyDoublingOn μ K := by
  obtain ⟨R, -, hR_pos, hR_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp h.R₀_pos
  have hR : 0 < R := ENNReal.ofReal_pos.mp hR_pos
  have hC_pos : 0 < 4 ^ s * c₂ / c₁ :=
    div_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) s) h.c₂_pos) h.c₁_pos
  have h_inter (A : Set X) : μ (K ∩ A) = μ A := by
    refine le_antisymm (measure_mono inter_subset_right) ?_
    have hsub : A ⊆ (K ∩ A) ∪ Kᶜ := fun y hy ↦ by
      by_cases hyK : y ∈ K
      · exact Or.inl ⟨hyK, hy⟩
      · exact Or.inr hyK
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hK, add_zero]))
  refine ⟨4 ^ s * c₂ / c₁, hC_pos, fun x hx ↦ ⟨R / 2, half_pos hR, fun r hr hle ↦ ?_⟩⟩
  have h2r_lt : ENNReal.ofReal (2 * r) < R₀ :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hR_lt
  have hhalf_lt : ENNReal.ofReal (r / 2) < R₀ :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt h2r_lt
  have hup : μ (Metric.ball x (2 * r)) ≤ ENNReal.ofReal (c₂ * (2 * r) ^ s) :=
    (measure_mono Metric.ball_subset_closedBall).trans <| by
      rw [← h_inter]; exact h.measure_inter_closedBall_le hx (by positivity) h2r_lt
  have hlow : ENNReal.ofReal (c₁ * (r / 2) ^ s) ≤ μ (Metric.ball x r) :=
    (h.le_measure_inter_closedBall hx (half_pos hr) hhalf_lt).trans <| by
      rw [h_inter]; exact measure_mono (Metric.closedBall_subset_ball (by linarith))
  have halg : c₂ * (2 * r) ^ s = (4 ^ s * c₂ / c₁) * (c₁ * (r / 2) ^ s) := by
    rw [show (2 * r : ℝ) = 4 * (r / 2) by ring, Real.mul_rpow (by norm_num) (half_pos hr).le]
    have hc₁ : c₁ ≠ 0 := h.c₁_pos.ne'; field_simp [hc₁]
  calc μ (Metric.ball x (2 * r)) ≤ ENNReal.ofReal (c₂ * (2 * r) ^ s) := hup
    _ = ENNReal.ofReal (4 ^ s * c₂ / c₁) * ENNReal.ofReal (c₁ * (r / 2) ^ s) := by
        rw [halg, ENNReal.ofReal_mul hC_pos.le]
    _ ≤ ENNReal.ofReal (4 ^ s * c₂ / c₁) * μ (Metric.ball x r) := by gcongr

/-- Any uniformly locally Ahlfors `s`-regular measure on `K` with `μ Kᶜ = 0` is locally doubling
on `K`. -/
theorem IsUnifLocAhlforsRegularOn.isLocallyDoublingOn {s : ℝ}
    (h : IsUnifLocAhlforsRegularOn μ s K) (hK : μ Kᶜ = 0) : IsLocallyDoublingOn μ K := by
  obtain ⟨_, _, _, hreg⟩ := isUnifLocAhlforsRegularOn_iff.mp h
  exact hreg.isLocallyDoublingOn hK

/-- Any uniformly locally doubling measure (`IsUnifLocDoublingMeasure`) is locally doubling on
every subset `K` of `X`. -/
theorem IsUnifLocDoublingMeasure.isLocallyDoublingOn (μ : Measure X)
    [IsUnifLocDoublingMeasure μ] (K : Set X) : IsLocallyDoublingOn μ K := by
  let C : ℝ≥0 := IsUnifLocDoublingMeasure.scalingConstantOf μ 4
  have hC_pos : (0 : ℝ) < (C : ℝ) := lt_of_lt_of_le zero_lt_one
    (by exact_mod_cast IsUnifLocDoublingMeasure.one_le_scalingConstantOf μ 4)
  let R : ℝ := IsUnifLocDoublingMeasure.scalingScaleOf μ 4
  have hR_pos : 0 < R := IsUnifLocDoublingMeasure.scalingScaleOf_pos μ 4
  refine ⟨(C : ℝ), hC_pos, fun x _ ↦ ⟨2 * R, by positivity, fun r hr hle ↦ ?_⟩⟩
  have hstep : μ (Metric.closedBall x (4 * (r / 2))) ≤
      (C : ℝ≥0∞) * μ (Metric.closedBall x (r / 2)) :=
    IsUnifLocDoublingMeasure.measure_mul_le_scalingConstantOf_mul μ ⟨by norm_num, le_rfl⟩
      (by linarith)
  rw [show (4 : ℝ) * (r / 2) = 2 * r by ring, ← ENNReal.ofReal_coe_nnreal] at hstep
  have hcb : μ (Metric.closedBall x (r / 2)) ≤ μ (Metric.ball x r) :=
    measure_mono (Metric.closedBall_subset_ball (by linarith))
  exact (measure_mono Metric.ball_subset_closedBall).trans <|
    hstep.trans (mul_le_mul_of_nonneg_left hcb zero_le)

/-- A finite measure satisfying the local doubling inequality in `μ.real` on `K` is locally
doubling on `K`. -/
theorem isLocallyDoublingOn_of_measureReal [IsFiniteMeasure μ]
    (h : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      μ.real (Metric.ball x (2 * r)) ≤ C * μ.real (Metric.ball x r)) :
    IsLocallyDoublingOn μ K := by
  obtain ⟨C, hC, hdoub⟩ := h
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  obtain ⟨r₀, hr₀, hball⟩ := hdoub x hx
  refine ⟨r₀, hr₀, fun r hr hle ↦ ?_⟩
  have hle' := ENNReal.ofReal_le_ofReal (hball r hr hle)
  rwa [ENNReal.ofReal_mul hC.le, measureReal_def, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)] at hle'

end LocallyDoubling

/-! ### Full-Measure Local Density Criterion -/

private lemma measure_eq_univ_of_measure_sdiff_eq_zero {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {K E : Set X} (hK : μ Kᶜ = 0) (hE : NullMeasurableSet E μ)
    (hdiff : μ (K \ E) = 0) : μ E = μ Set.univ := by
  have hsub : Eᶜ ⊆ (K \ E) ∪ Kᶜ := fun y hy ↦ by
    by_cases hyK : y ∈ K
    · exact Or.inl ⟨hyK, hy⟩
    · exact Or.inr hyK
  have hcompl : μ Eᶜ = 0 := le_antisymm
    ((measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hdiff, hK, add_zero]))) zero_le
  have hsum := measure_add_measure_compl₀ (μ := μ) hE
  rw [hcompl, add_zero] at hsum; exact hsum

section LocalDensityCriterion

variable {X : Type*} [PseudoMetricSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Local density criterion (null-difference form)**: if `μ` is a finite Borel measure on a
separable pseudometric space that is locally doubling on `K`, and a `μ`-null-measurable set `E`
has uniform lower density at least `c > 0` along small open balls around every point of `K`, then
`μ (K \ E) = 0`. -/
theorem measure_diff_eq_zero_of_forall_pos_density {μ : Measure X} [IsFiniteMeasure μ]
    {K E : Set X} (hD : IsLocallyDoublingOn μ K) (hE : NullMeasurableSet E μ) {c : ℝ}
    (hc : 0 < c)
    (hdens : ∀ x ∈ K, ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r : ℝ, 0 < r → r ≤ r₁ →
      ENNReal.ofReal c * μ (Metric.ball x r) ≤ μ (E ∩ Metric.ball x r)) :
    μ (K \ E) = 0 := by
  classical
  obtain ⟨C₅, hC₅_pos, hfive⟩ := hD.ball_five_mul_le
  set F : Set X := K \ E
  set H : Set X := toMeasurable μ F \ E
  have hFH : F ⊆ H := fun x hx ↦ ⟨subset_toMeasurable μ F hx, hx.2⟩
  have hH_meas : NullMeasurableSet H μ := (measurableSet_toMeasurable μ F).nullMeasurableSet.diff hE
  have hstep : ∀ ε : ℝ≥0∞, ε ≠ 0 → ENNReal.ofReal c * μ F ≤ ENNReal.ofReal C₅ * ε := by
    intro ε hε
    obtain ⟨U, hHU, hU_open, hμU⟩ := H.exists_isOpen_lt_add (measure_ne_top μ H) hε
    have hEU_sub : E ∩ U ⊆ U \ H := fun y ⟨hyE, hyU⟩ ↦ ⟨hyU, fun hyH ↦ hyH.2 hyE⟩
    have hEU_le : μ (E ∩ U) ≤ ε :=
      (measure_mono hEU_sub).trans
        (measure_sdiff_lt_of_lt_add hH_meas hHU (measure_ne_top μ H) hμU).le
    have hrad : ∀ x ∈ F, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ Metric.ball x r ⊆ U ∧
        μ (Metric.ball x (5 * r)) ≤ ENNReal.ofReal C₅ * μ (Metric.ball x r) ∧
        ENNReal.ofReal c * μ (Metric.ball x r) ≤ μ (E ∩ Metric.ball x r) := by
      intro x hx
      obtain ⟨δ, hδ_pos, hδU⟩ := Metric.isOpen_iff.mp hU_open x (hHU (hFH hx))
      obtain ⟨r₀, hr₀_pos, h5⟩ := hfive x hx.1
      obtain ⟨r₁, hr₁_pos, h1⟩ := hdens x hx.1
      let r : ℝ := min 1 (min δ (min r₀ r₁))
      have hr_pos : 0 < r := lt_min zero_lt_one (lt_min hδ_pos (lt_min hr₀_pos hr₁_pos))
      refine ⟨r, hr_pos, min_le_left _ _,
        (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))).trans hδU,
        h5 r hr_pos ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
        h1 r hr_pos ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
    let r : X → ℝ := fun x ↦ if hx : x ∈ F then (hrad x hx).choose else 0
    have hr_spec : ∀ x ∈ F, 0 < r x ∧ r x ≤ 1 ∧ Metric.ball x (r x) ⊆ U ∧
        μ (Metric.ball x (5 * r x)) ≤ ENNReal.ofReal C₅ * μ (Metric.ball x (r x)) ∧
        ENNReal.ofReal c * μ (Metric.ball x (r x)) ≤ μ (E ∩ Metric.ball x (r x)) := fun x hx ↦ by
      simp only [r, hx, ↓reduceDIte]; exact (hrad x hx).choose_spec
    obtain ⟨u, huF, hu_disj, hu_cov⟩ :=
      Vitali.exists_disjoint_subfamily_covering_enlargement_ball F id r 1
        (fun x hx ↦ (hr_spec x hx).2.1) 5 (by norm_num)
    have hu_cnt : u.Countable := hu_disj.countable_of_isOpen (fun _ _ ↦ Metric.isOpen_ball)
      (fun x hx ↦ ⟨x, Metric.mem_ball_self (hr_spec x (huF hx)).1⟩)
    have hF_cov : F ⊆ ⋃ y ∈ u, Metric.ball y (5 * r y) := fun x hx ↦ by
      obtain ⟨y, hyu, hxy⟩ := hu_cov x hx
      exact mem_biUnion hyu (hxy (Metric.mem_ball_self (hr_spec x hx).1))
    have hdisj_E : u.Pairwise (AEDisjoint μ on fun y ↦ E ∩ Metric.ball y (r y)) :=
      (hu_disj.mono fun _ ↦ inter_subset_right).aedisjoint
    have hmeas_E : ∀ y ∈ u, NullMeasurableSet (E ∩ Metric.ball y (r y)) μ :=
      fun _ _ ↦ hE.inter Metric.isOpen_ball.measurableSet.nullMeasurableSet
    have h_union_sub : (⋃ y ∈ u, E ∩ Metric.ball y (r y)) ⊆ E ∩ U :=
      iUnion₂_subset fun y hy ↦ inter_subset_inter_right E (hr_spec y (huF hy)).2.2.1
    have hsum_le :
        μ (⋃ y ∈ u, Metric.ball y (5 * r y)) ≤ ∑' y : u, μ (Metric.ball y (5 * r y)) := by
      have := hu_cnt.toEncodable; rw [biUnion_eq_iUnion]; exact measure_iUnion_le _
    calc ENNReal.ofReal c * μ F
        ≤ ENNReal.ofReal c * μ (⋃ y ∈ u, Metric.ball y (5 * r y)) := by gcongr
      _ ≤ ENNReal.ofReal c * ∑' y : u, μ (Metric.ball y (5 * r y)) := by gcongr
      _ ≤ ENNReal.ofReal c * ∑' y : u, (ENNReal.ofReal C₅ * μ (Metric.ball y (r y))) := by
          gcongr with y; exact (hr_spec y (huF y.property)).2.2.2.1
      _ = ENNReal.ofReal C₅ * ∑' y : u, (ENNReal.ofReal c * μ (Metric.ball y (r y))) := by
          simp_rw [ENNReal.tsum_mul_left]; ring
      _ ≤ ENNReal.ofReal C₅ * ∑' y : u, μ (E ∩ Metric.ball y (r y)) := by
          gcongr with y; exact (hr_spec y (huF y.property)).2.2.2.2
      _ = ENNReal.ofReal C₅ * μ (⋃ y ∈ u, E ∩ Metric.ball y (r y)) := by
          rw [measure_biUnion₀ hu_cnt hdisj_E hmeas_E]
      _ ≤ ENNReal.ofReal C₅ * μ (E ∩ U) := by gcongr
      _ ≤ ENNReal.ofReal C₅ * ε := by gcongr
  have hprod_zero : ENNReal.ofReal c * μ F = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_) zero_le
    have hC₅_ne0 : ENNReal.ofReal C₅ ≠ 0 := (ENNReal.ofReal_pos.mpr hC₅_pos).ne'
    have hε_ne0 : (δ : ℝ≥0∞) / ENNReal.ofReal C₅ ≠ 0 := by
      simp [ENNReal.div_eq_zero_iff, hδ.ne', ENNReal.ofReal_ne_top]
    simpa [ENNReal.mul_div_cancel hC₅_ne0 ENNReal.ofReal_ne_top] using hstep _ hε_ne0
  exact (mul_eq_zero.mp hprod_zero).resolve_left (ENNReal.ofReal_pos.mpr hc).ne'

/-- **Full-measure local density criterion (finite measure form)**: under `μ Kᶜ = 0` and the
hypotheses of `measure_diff_eq_zero_of_forall_pos_density`, `μ E = μ Set.univ`. -/
theorem measure_eq_univ_of_forall_pos_density {μ : Measure X} [IsFiniteMeasure μ]
    {K E : Set X} (hK : μ Kᶜ = 0) (hD : IsLocallyDoublingOn μ K) (hE : NullMeasurableSet E μ)
    {c : ℝ} (hc : 0 < c)
    (hdens : ∀ x ∈ K, ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r : ℝ, 0 < r → r ≤ r₁ →
      ENNReal.ofReal c * μ (Metric.ball x r) ≤ μ (E ∩ Metric.ball x r)) : μ E = μ Set.univ :=
  measure_eq_univ_of_measure_sdiff_eq_zero hK hE
    (measure_diff_eq_zero_of_forall_pos_density hD hE hc hdens)

/-- **Full-measure local density criterion (probability measure form)**: if `μ` is a Borel
probability measure on a separable pseudometric space with `μ Kᶜ = 0` that is locally doubling on
`K`, and a `μ`-null-measurable set `E` has uniform lower density at least `c > 0` along small open
balls around every point of `K`, then `μ E = 1`. -/
theorem measure_eq_one_of_forall_pos_density {μ : Measure X} [IsProbabilityMeasure μ]
    {K E : Set X} (hK : μ Kᶜ = 0) (hD : IsLocallyDoublingOn μ K) (hE : NullMeasurableSet E μ)
    {c : ℝ} (hc : 0 < c)
    (hdens : ∀ x ∈ K, ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r : ℝ, 0 < r → r ≤ r₁ →
      ENNReal.ofReal c * μ (Metric.ball x r) ≤ μ (E ∩ Metric.ball x r)) : μ E = 1 := by
  rw [measure_eq_univ_of_forall_pos_density hK hD hE hc hdens, measure_univ]

/-- Measurable-set specialization of `measure_eq_one_of_forall_pos_density` for a Borel probability
measure `μ` locally doubling on `K` with `μ Kᶜ = 0`. -/
theorem measure_eq_one_of_forall_pos_density_of_measurableSet {μ : Measure X}
    [IsProbabilityMeasure μ] {K E : Set X} (hK : μ Kᶜ = 0) (hD : IsLocallyDoublingOn μ K)
    (hE : MeasurableSet E) {c : ℝ} (hc : 0 < c)
    (hdens : ∀ x ∈ K, ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r : ℝ, 0 < r → r ≤ r₁ →
      ENNReal.ofReal c * μ (Metric.ball x r) ≤ μ (E ∩ Metric.ball x r)) : μ E = 1 :=
  measure_eq_one_of_forall_pos_density hK hD hE.nullMeasurableSet hc hdens

/-- **Uniform-scale full-measure density criterion**: if `μ` is a Borel probability measure on a
separable pseudometric space with `μ Kᶜ = 0` that is locally doubling on `K`, `E` is
`μ`-null-measurable, and `c > 0`, `r₀ > 0` satisfy
`ENNReal.ofReal c * μ (B(x, r)) ≤ μ (E ∩ B(x, r))` for all `x ∈ K` and `0 < r < r₀`, then
`μ E = 1`. -/
theorem measure_eq_one_of_uniform_pos_density {μ : Measure X} [IsProbabilityMeasure μ]
    {K E : Set X} (hK : μ Kᶜ = 0) (hD : IsLocallyDoublingOn μ K) (hE : NullMeasurableSet E μ)
    {c r₀ : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀)
    (hdens : ∀ x ∈ K, ∀ r : ℝ, 0 < r → r < r₀ →
      ENNReal.ofReal c * μ (Metric.ball x r) ≤ μ (E ∩ Metric.ball x r)) : μ E = 1 :=
  measure_eq_one_of_forall_pos_density hK hD hE hc fun x hx ↦
    ⟨r₀ / 2, half_pos hr₀, fun r hr hle ↦ hdens x hx r hr (by linarith)⟩

/-- **Local density criterion (real-measure null-difference form)**: if `μ` is a finite Borel
measure on a separable pseudometric space that is locally doubling on `K`, and a
`μ`-null-measurable set `E` satisfies `c * μ.real (B(x, r)) ≤ μ.real (E ∩ B(x, r))` for some
`c > 0` and all sufficiently small open balls around every `x ∈ K`, then `μ (K \ E) = 0`. -/
theorem measure_diff_eq_zero_of_forall_pos_density_measureReal {μ : Measure X} [IsFiniteMeasure μ]
    {K E : Set X} (hD : IsLocallyDoublingOn μ K) (hE : NullMeasurableSet E μ) {c : ℝ}
    (hc : 0 < c)
    (hdens : ∀ x ∈ K, ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r : ℝ, 0 < r → r ≤ r₁ →
      c * μ.real (Metric.ball x r) ≤ μ.real (E ∩ Metric.ball x r)) :
    μ (K \ E) = 0 := by
  refine measure_diff_eq_zero_of_forall_pos_density hD hE hc fun x hx ↦ ?_
  obtain ⟨r₁, hr₁, hball⟩ := hdens x hx
  refine ⟨r₁, hr₁, fun r hr hle ↦ ?_⟩
  have hle' := ENNReal.ofReal_le_ofReal (hball r hr hle)
  rwa [ENNReal.ofReal_mul hc.le, measureReal_def, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)] at hle'

/-- **Full-measure local density criterion (real-measure finite-measure form)**: under `μ Kᶜ = 0`
and the hypotheses of `measure_diff_eq_zero_of_forall_pos_density_measureReal`,
`μ E = μ Set.univ`. -/
theorem measure_eq_univ_of_forall_pos_density_measureReal {μ : Measure X} [IsFiniteMeasure μ]
    {K E : Set X} (hK : μ Kᶜ = 0) (hD : IsLocallyDoublingOn μ K) (hE : NullMeasurableSet E μ)
    {c : ℝ} (hc : 0 < c)
    (hdens : ∀ x ∈ K, ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r : ℝ, 0 < r → r ≤ r₁ →
      c * μ.real (Metric.ball x r) ≤ μ.real (E ∩ Metric.ball x r)) : μ E = μ Set.univ :=
  measure_eq_univ_of_measure_sdiff_eq_zero hK hE
    (measure_diff_eq_zero_of_forall_pos_density_measureReal hD hE hc hdens)

/-- **Full-measure local density criterion (real-measure probability form)**: if `μ` is a Borel
probability measure on a separable pseudometric space with `μ Kᶜ = 0` that is locally doubling on
`K`, and a `μ`-null-measurable set `E` satisfies `c * μ.real (B(x, r)) ≤ μ.real (E ∩ B(x, r))`
for some `c > 0` and all sufficiently small open balls around every `x ∈ K`, then `μ E = 1`. -/
theorem measure_eq_one_of_forall_pos_density_measureReal {μ : Measure X} [IsProbabilityMeasure μ]
    {K E : Set X} (hK : μ Kᶜ = 0) (hD : IsLocallyDoublingOn μ K) (hE : NullMeasurableSet E μ)
    {c : ℝ} (hc : 0 < c)
    (hdens : ∀ x ∈ K, ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r : ℝ, 0 < r → r ≤ r₁ →
      c * μ.real (Metric.ball x r) ≤ μ.real (E ∩ Metric.ball x r)) : μ E = 1 := by
  rw [measure_eq_univ_of_forall_pos_density_measureReal hK hD hE hc hdens, measure_univ]

/-- **Closed-ball local density criterion (null-difference form)**: if `μ` is a finite Borel
measure on a separable pseudometric space that is locally doubling on `K`, and a
`μ`-null-measurable set `E` has uniform lower density at least `c > 0` along small closed balls
around every point of `K`, then `μ (K \ E) = 0`. -/
theorem measure_diff_eq_zero_of_forall_pos_density_closedBall {μ : Measure X} [IsFiniteMeasure μ]
    {K E : Set X} (hD : IsLocallyDoublingOn μ K) (hE : NullMeasurableSet E μ) {c : ℝ}
    (hc : 0 < c)
    (hdens : ∀ x ∈ K, ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r : ℝ, 0 < r → r ≤ r₁ →
      ENNReal.ofReal c * μ (Metric.closedBall x r) ≤ μ (E ∩ Metric.closedBall x r)) :
    μ (K \ E) = 0 := by
  obtain ⟨C, hC_pos, hdoub⟩ := hD
  refine measure_diff_eq_zero_of_forall_pos_density ⟨C, hC_pos, hdoub⟩ hE
    (div_pos hc hC_pos) fun x hx ↦ ?_
  obtain ⟨r₀, hr₀_pos, hball⟩ := hdoub x hx; obtain ⟨r₁, hr₁_pos, hcb⟩ := hdens x hx
  refine ⟨min r₀ r₁, lt_min hr₀_pos hr₁_pos, fun r hr hle ↦ ?_⟩
  have hhalf_pos : 0 < r / 2 := half_pos hr
  have hdoub_r : μ (Metric.ball x r) ≤ ENNReal.ofReal C * μ (Metric.closedBall x (r / 2)) := by
    calc μ (Metric.ball x r) = μ (Metric.ball x (2 * (r / 2))) := by ring_nf
      _ ≤ ENNReal.ofReal C * μ (Metric.ball x (r / 2)) :=
          hball (r / 2) hhalf_pos (by linarith [hle.trans (min_le_left _ _)])
      _ ≤ ENNReal.ofReal C * μ (Metric.closedBall x (r / 2)) :=
          mul_le_mul_of_nonneg_left (measure_mono Metric.ball_subset_closedBall) zero_le
  have hcC_mul : ENNReal.ofReal (c / C) * ENNReal.ofReal C = ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_mul (div_pos hc hC_pos).le, div_mul_cancel₀ c hC_pos.ne']
  calc ENNReal.ofReal (c / C) * μ (Metric.ball x r)
      ≤ ENNReal.ofReal (c / C) * (ENNReal.ofReal C * μ (Metric.closedBall x (r / 2))) := by gcongr
    _ = ENNReal.ofReal c * μ (Metric.closedBall x (r / 2)) := by rw [← mul_assoc, hcC_mul]
    _ ≤ μ (E ∩ Metric.closedBall x (r / 2)) :=
        hcb (r / 2) hhalf_pos (by linarith [hle.trans (min_le_right _ _)])
    _ ≤ μ (E ∩ Metric.ball x r) :=
        measure_mono (inter_subset_inter_right E (Metric.closedBall_subset_ball (by linarith)))

/-- **Closed-ball full-measure density criterion (finite measure form)**: under `μ Kᶜ = 0` and the
hypotheses of `measure_diff_eq_zero_of_forall_pos_density_closedBall`, `μ E = μ Set.univ`. -/
theorem measure_eq_univ_of_forall_pos_density_closedBall {μ : Measure X} [IsFiniteMeasure μ]
    {K E : Set X} (hK : μ Kᶜ = 0) (hD : IsLocallyDoublingOn μ K) (hE : NullMeasurableSet E μ)
    {c : ℝ} (hc : 0 < c)
    (hdens : ∀ x ∈ K, ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r : ℝ, 0 < r → r ≤ r₁ →
      ENNReal.ofReal c * μ (Metric.closedBall x r) ≤ μ (E ∩ Metric.closedBall x r)) :
    μ E = μ Set.univ :=
  measure_eq_univ_of_measure_sdiff_eq_zero hK hE
    (measure_diff_eq_zero_of_forall_pos_density_closedBall hD hE hc hdens)

/-- **Closed-ball full-measure density criterion (probability measure form)**: if `μ` is a Borel
probability measure on a separable pseudometric space with `μ Kᶜ = 0` that is locally doubling on
`K`, and a `μ`-null-measurable set `E` has uniform lower density at least `c > 0` along small
closed balls around every point of `K`, then `μ E = 1`. -/
theorem measure_eq_one_of_forall_pos_density_closedBall {μ : Measure X} [IsProbabilityMeasure μ]
    {K E : Set X} (hK : μ Kᶜ = 0) (hD : IsLocallyDoublingOn μ K) (hE : NullMeasurableSet E μ)
    {c : ℝ} (hc : 0 < c)
    (hdens : ∀ x ∈ K, ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r : ℝ, 0 < r → r ≤ r₁ →
      ENNReal.ofReal c * μ (Metric.closedBall x r) ≤ μ (E ∩ Metric.closedBall x r)) : μ E = 1 := by
  rw [measure_eq_univ_of_forall_pos_density_closedBall hK hD hE hc hdens, measure_univ]

end LocalDensityCriterion

/-! ### Witnesses and Sharpness Counterexamples on `ℝ` -/

section Witnesses

/-- Lebesgue measure on `ℝ` is locally doubling on `Set.univ`. -/
theorem isLocallyDoublingOn_volume_univ : IsLocallyDoublingOn (volume : Measure ℝ) Set.univ := by
  refine ⟨2, zero_lt_two, fun x _ ↦ ⟨1, zero_lt_one, fun r _ _ ↦ ?_⟩⟩
  rw [Real.volume_ball, Real.volume_ball, ← ENNReal.ofReal_mul zero_le_two]

/-- Lebesgue measure restricted to `[0, 1]` is locally doubling on `[0, 1]`. -/
theorem isLocallyDoublingOn_volume_Icc :
    IsLocallyDoublingOn ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) (Set.Icc 0 1) := by
  refine ⟨8, by norm_num, fun x hx ↦ ⟨1, zero_lt_one, fun r hr hle ↦ ?_⟩⟩
  have hup : ((volume : Measure ℝ).restrict (Set.Icc 0 1)) (Metric.ball x (2 * r)) ≤
      ENNReal.ofReal (4 * r) := by
    rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet]
    exact (measure_mono inter_subset_left).trans (by rw [Real.volume_ball]; ring_nf; rfl)
  have hlow : ENNReal.ofReal (r / 2) ≤
      ((volume : Measure ℝ).restrict (Set.Icc 0 1)) (Metric.ball x r) := by
    rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet]
    rcases le_total x (1 / 2 : ℝ) with hx_le | hx_ge
    · exact (by rw [Real.volume_Ioo]; ring_nf :
        ENNReal.ofReal (r / 2) = volume (Set.Ioo x (x + r / 2))).trans_le <|
        measure_mono fun y hy ↦ ⟨Metric.mem_ball.mpr (by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]),
          by linarith [hx.1, hy.1], by linarith [hx_le, hy.2, hle]⟩
    · exact (by rw [Real.volume_Ioo]; ring_nf :
        ENNReal.ofReal (r / 2) = volume (Set.Ioo (x - r / 2) x)).trans_le <|
        measure_mono fun y hy ↦ ⟨Metric.mem_ball.mpr (by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]),
          by linarith [hx_ge, hy.1, hle], by linarith [hx.2, hy.2]⟩
  calc ((volume : Measure ℝ).restrict (Set.Icc 0 1)) (Metric.ball x (2 * r))
      ≤ ENNReal.ofReal (4 * r) := hup
    _ = ENNReal.ofReal 8 * ENNReal.ofReal (r / 2) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]; ring_nf
    _ ≤ ENNReal.ofReal 8 * ((volume : Measure ℝ).restrict (Set.Icc 0 1)) (Metric.ball x r) := by
        gcongr

/-- Sharpness of `0 < c` in the local density criterion: with `c = 0`, `E = ∅` satisfies all
remaining hypotheses on `([0, 1], volume.restrict [0, 1])` while `μ E = 0 ≠ 1`. -/
theorem not_measure_eq_one_of_zero_density :
    ∃ (μ : Measure ℝ) (K E : Set ℝ),
      IsProbabilityMeasure μ ∧ μ Kᶜ = 0 ∧ IsLocallyDoublingOn μ K ∧ MeasurableSet E ∧
      (∀ x ∈ K, ∀ r : ℝ, 0 < r →
        ENNReal.ofReal 0 * μ (Metric.ball x r) ≤ μ (E ∩ Metric.ball x r)) ∧ μ E ≠ 1 := by
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  refine ⟨μ, Set.Icc 0 1, ∅, ⟨by simp [μ, Real.volume_Icc]⟩, ?_, isLocallyDoublingOn_volume_Icc,
    MeasurableSet.empty, fun _ _ _ _ ↦ by simp, by simp⟩
  rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]

private lemma factorial_mul_two_pow_le (n k : ℕ) :
    (n + 1).factorial * 2 ^ k ≤ (n + 1 + k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc (n + 1).factorial * 2 ^ (k + 1) = 2 * ((n + 1).factorial * 2 ^ k) := by ring
      _ ≤ (n + 1 + k + 1) * (n + 1 + k).factorial := Nat.mul_le_mul (by omega) ih
      _ = (n + 1 + (k + 1)).factorial := by
          rw [show n + 1 + (k + 1) = (n + 1 + k) + 1 by omega, Nat.factorial_succ]

/-- There exists a finite Borel measure on `ℝ` that is not locally doubling on `Set.univ`
(specifically, `∑_{n ≥ 0} (n!)⁻¹ δ_{2⁻ⁿ}` fails doubling at `0`). -/
theorem exists_isFiniteMeasure_not_isLocallyDoublingOn_real :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ ¬ IsLocallyDoublingOn μ Set.univ := by
  let w : ℕ → ℝ := fun n ↦ (n.factorial : ℝ)⁻¹
  let μ : Measure ℝ := Measure.sum fun n : ℕ ↦ ENNReal.ofReal (w n) • Measure.dirac ((2 : ℝ)⁻¹ ^ n)
  have hw_sum : Summable w := by
    simpa [w] using Real.summable_pow_div_factorial (1 : ℝ)
  have hfin : IsFiniteMeasure μ := ⟨by
    rw [show μ Set.univ = ∑' n : ℕ, ENNReal.ofReal (w n) by
      simp [μ, Measure.sum_apply _ MeasurableSet.univ],
      ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) hw_sum]
    exact ENNReal.ofReal_lt_top⟩
  refine ⟨μ, hfin, fun ⟨C, hC_pos, hdoub⟩ ↦ ?_⟩
  obtain ⟨r₀, hr₀_pos, hball⟩ := hdoub 0 (mem_univ 0)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num))).2 r₀ hr₀_pos)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * C)
  let n : ℕ := max N₁ N₂; let r : ℝ := (3 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ n
  have hr_pos : 0 < r := by positivity
  have hr_le : r ≤ r₀ := by
    have hlt := hN₁ n (le_max_left _ _); have hpow : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
    dsimp only [r]; linarith
  have hlow : ENNReal.ofReal (w n) ≤ μ (Metric.ball (0 : ℝ) (2 * r)) := by
    rw [Measure.sum_apply _ Metric.isOpen_ball.measurableSet]
    have hmem : (2 : ℝ)⁻¹ ^ n ∈ Metric.ball (0 : ℝ) (2 * r) := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by positivity)]
      have hpow : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
      dsimp only [r]; linarith
    exact (by simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _
      Metric.isOpen_ball.measurableSet, Set.indicator_of_mem hmem, Pi.one_apply, mul_one] :
      ENNReal.ofReal (w n) = (ENNReal.ofReal (w n) • Measure.dirac ((2 : ℝ)⁻¹ ^ n))
        (Metric.ball (0 : ℝ) (2 * r))).trans_le (le_tsum (f := fun k : ℕ ↦
      (ENNReal.ofReal (w k) • Measure.dirac ((2 : ℝ)⁻¹ ^ k)) (Metric.ball (0 : ℝ) (2 * r))) n)
  have hup : μ (Metric.ball (0 : ℝ) r) ≤ ENNReal.ofReal (2 * w (n + 1)) := by
    let g : ℕ → ℝ := fun k ↦ if k < n + 1 then 0 else w (n + 1) * (2 : ℝ)⁻¹ ^ (k - (n + 1))
    have hg_shift : (fun k ↦ g (k + (n + 1))) = fun k ↦ w (n + 1) * (2 : ℝ)⁻¹ ^ k := by
      ext k; dsimp only [g]; split_ifs with hlt <;> [omega; simp]
    have hg_hasSum : HasSum g (2 * w (n + 1)) := by
      have h0 : HasSum (fun k ↦ g (k + (n + 1))) (w (n + 1) * 2) := by
        rw [hg_shift]; simpa only [one_div] using hasSum_geometric_two.mul_left (w (n + 1))
      have hhead : ∑ i ∈ Finset.range (n + 1), g i = 0 := Finset.sum_eq_zero fun i hi ↦ by
        have hlt : i < n + 1 := Finset.mem_range.mp hi; dsimp only [g]; split_ifs; rfl
      simpa [hhead, mul_comm] using h0.sum_range_add
    have hle : ∀ k : ℕ, (ENNReal.ofReal (w k) • Measure.dirac ((2 : ℝ)⁻¹ ^ k))
        (Metric.ball (0 : ℝ) r) ≤ ENNReal.ofReal (g k) := fun k ↦ by
      by_cases hk : k < n + 1
      · have hnotmem : (2 : ℝ)⁻¹ ^ k ∉ Metric.ball (0 : ℝ) r := by
          rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by positivity), not_lt]
          have hmono := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
            (Nat.lt_succ_iff.mp hk)
          have hpow : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
          dsimp only [r]; linarith
        simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet,
          Set.indicator_of_notMem hnotmem, mul_zero, zero_le]
      · have hfact : w k ≤ g k := by
          have hnat : (n + 1).factorial * 2 ^ (k - (n + 1)) ≤ k.factorial := by
            have hk_eq : n + 1 + (k - (n + 1)) = k := by omega
            simpa only [hk_eq] using factorial_mul_two_pow_le n (k - (n + 1))
          have hcast : ((n + 1).factorial : ℝ) * (2 : ℝ) ^ (k - (n + 1)) ≤ (k.factorial : ℝ) := by
            exact_mod_cast hnat
          simp only [g, hk, ↓reduceIte]
          simpa [w, inv_pow, mul_inv, mul_comm] using inv_anti₀ (by positivity) hcast
        simp only [smul_apply, smul_eq_mul]
        have hdir : Measure.dirac ((2 : ℝ)⁻¹ ^ k) (Metric.ball (0 : ℝ) r) ≤ 1 :=
          (measure_mono (subset_univ _)).trans (by simp)
        exact (mul_le_mul_of_nonneg_left hdir zero_le).trans
          (by rw [mul_one]; exact ENNReal.ofReal_le_ofReal hfact)
    calc μ (Metric.ball (0 : ℝ) r)
        = ∑' k : ℕ, (ENNReal.ofReal (w k) • Measure.dirac ((2 : ℝ)⁻¹ ^ k))
            (Metric.ball (0 : ℝ) r) := Measure.sum_apply _ Metric.isOpen_ball.measurableSet
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (g k) := tsum_le_tsum hle
      _ = ENNReal.ofReal (2 * w (n + 1)) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by dsimp only [g]; split_ifs <;> positivity)
            hg_hasSum.summable, hg_hasSum.tsum_eq]
  have hreal : w n ≤ C * (2 * w (n + 1)) := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp <|
    hlow.trans <| (hball r hr_pos hr_le).trans <| by rw [ENNReal.ofReal_mul hC_pos.le]; gcongr
  have hfact_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hsucc_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have h1 : (n.factorial : ℝ)⁻¹ ≤ C * (2 * (((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ))⁻¹) := by
    simpa [w, Nat.factorial_succ, Nat.cast_mul] using hreal
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h1 hsucc_pos.le) hfact_pos.le
  field_simp [hfact_pos.ne', hsucc_pos.ne'] at h2
  have hN₂n : (N₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
  push_cast at h2; linarith

end Witnesses

end MeasureTheory

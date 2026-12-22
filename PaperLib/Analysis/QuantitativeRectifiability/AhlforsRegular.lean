module

public import PaperLib.Analysis.QuantitativeRectifiability.Basic
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Basic

import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.MeasureTheory.Rectifiable.Bilipschitz
import TauCeti.MeasureTheory.Covering.HausdorffDensity

/-!
# Countable Rectifiability of Uniformly Rectifiable Sets and Euclidean Models

This module bridges quantitative David–Semmes uniform rectifiability to qualitative countable
rectifiability (`TauCeti.CountablyRectifiable`) and constructs the canonical positive and negative
Euclidean model sets across all dimensions:

1. **Unconditional bridge to `TauCeti.CountablyRectifiable`**: outer Hausdorff zero-density
   (`TauCeti.ae_tendsto_hausdorffMeasure_inter_closedBall_div`) and countable $L^1$ exhaustion
   upgrade every uniformly $d$-rectifiable set in a separable metric Borel space to
   `TauCeti.CountablyRectifiable d`, yielding Borel bi-Lipschitz covers in $\mathbb{R}^m$
   (`MeasureTheory.IsUniformlyRectifiableSet.exists_bilipschitz_cover`).
2. **Canonical Euclidean models and separation witnesses**:
   * `MeasureTheory.parallelHyperplanePair`: closed, nonempty, with extended diameter $1$ at $n = 0$
     and $\infty$ for $n \ge 1$, satisfying both $(n, C)$-Ahlfors–David regularity and
     $(n, C, \theta, 1)$-uniform rectifiability across every $n \in \mathbb{N}$.
   * `MeasureTheory.harmonicPointStack`: compact, closed, nonempty, countably infinite of extended
     diameter $1$, failing $d$-dimensional Ahlfors–David regularity and uniform $d$-rectifiability
     across every $d \in \mathbb{N}$.

## Main declarations
* `MeasureTheory.IsUniformlyRectifiableSetWith.countablyRectifiable`,
  `MeasureTheory.IsUniformlyRectifiableSet.countablyRectifiable`,
  `MeasureTheory.IsUniformlyRectifiableSet.exists_bilipschitz_cover`
* `MeasureTheory.parallelHyperplanePair`, `MeasureTheory.parallelHyperplaneADRConst`,
  `MeasureTheory.ediam_parallelHyperplanePair_zero`,
  `MeasureTheory.ediam_parallelHyperplanePair_of_pos`,
  `MeasureTheory.isADRegularSetWith_parallelHyperplanePair`,
  `MeasureTheory.isUniformlyRectifiableSetWith_parallelHyperplanePair`,
  `MeasureTheory.isUniformlyRectifiableSet_parallelHyperplanePair`
* `MeasureTheory.harmonicPointStack`, `MeasureTheory.isCompact_harmonicPointStack`,
  `MeasureTheory.countable_harmonicPointStack`, `MeasureTheory.ediam_harmonicPointStack`,
  `MeasureTheory.not_isADRegularSet_harmonicPointStack`,
  `MeasureTheory.not_isUniformlyRectifiableSet_harmonicPointStack`
-/

@[expose] public section
open Set Filter Metric MeasureTheory Measure TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Unconditional bridge from uniform rectifiability to `TauCeti.CountablyRectifiable` -/
section CountablyRectifiableBridge

private lemma measurableSet_image_ball_of_lipschitzOnWith {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {d : ℕ} {M : ℝ≥0}
    {g : EuclideanSpace ℝ (Fin d) → X} {r : ℝ} (hr : 0 < r)
    (hg : LipschitzOnWith M g (Metric.ball 0 r)) :
    MeasurableSet (g '' Metric.ball 0 r) := by
  have hball_eq : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r =
      ⋃ k : ℕ, Metric.closedBall 0 (r - r / ((k : ℝ) + 2)) := by
    ext y; simp only [mem_ball, mem_iUnion, mem_closedBall]
    refine ⟨fun hy ↦ ?_, fun ⟨k, hk⟩ ↦ by linarith [div_pos hr (by positivity : 0 < (k : ℝ) + 2)]⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (r / (r - dist y 0))
    have hden_pos : 0 < r - dist y 0 := sub_pos.mpr hy
    have hk2_pos : 0 < (k : ℝ) + 2 := by positivity
    have hk_lt : r / (r - dist y 0) < (k : ℝ) + 2 := hk.trans (by linarith)
    have hdiv_lt : r / ((k : ℝ) + 2) < r - dist y 0 := by
      rw [div_lt_iff₀ hk2_pos, mul_comm]
      exact (div_mul_cancel₀ r hden_pos.ne').symm.trans_lt (mul_lt_mul_of_pos_right hk_lt hden_pos)
    exact ⟨k, by linarith⟩
  rw [hball_eq, Set.image_iUnion]
  refine MeasurableSet.iUnion fun k ↦ ?_
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r - r / ((k : ℝ) + 2)) ⊆
      Metric.ball 0 r :=
    Metric.closedBall_subset_ball (sub_lt_self r (div_pos hr (by positivity)))
  exact ((isCompact_closedBall _ _).image_of_continuousOn
    (hg.continuousOn.mono hsub)).isClosed.measurableSet

private lemma exists_rectifiable_inter_pos_of_subset_ball {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {d : ℕ} {C θ : ℝ} {M : ℝ≥0} {E : Set X}
    (hE : IsUniformlyRectifiableSetWith d C θ M E) {z : X} (hz : z ∈ E) {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hr₀_diam : ENNReal.ofReal r₀ ≤ Metric.ediam E) {B : Set X}
    (hB_meas : MeasurableSet B) (hB_sub : B ⊆ E ∩ Metric.ball z (r₀ / 2))
    (hB_pos : 0 < μH[d] B) :
    ∃ Γ : Set X, MeasurableSet Γ ∧ TauCeti.CountablyRectifiable d Γ ∧ 0 < μH[d] (B ∩ Γ) := by
  let Uz : Set X := E ∩ Metric.ball z r₀
  have hUz_meas : MeasurableSet Uz :=
    hE.isADRegularSetWith.isClosed.measurableSet.inter measurableSet_ball
  have hUz_lt_top : μH[d] Uz < ⊤ :=
    (hE.isADRegularSetWith.upper_bound hz hr₀ hr₀_diam).trans_lt ENNReal.ofReal_lt_top
  let A : Set X := Uz \ B
  have hae := TauCeti.ae_tendsto_hausdorffMeasure_inter_closedBall_div
    (hUz_meas.diff hB_meas).nullMeasurableSet
    (((measure_mono sdiff_subset).trans_lt hUz_lt_top).ne)
  obtain ⟨x, hxB, hxtend⟩ : ∃ x ∈ B,
      Tendsto (fun r ↦ μH[d] (A ∩ Metric.closedBall x r) / ENNReal.ofReal (2 * r) ^ (d : ℝ))
        (𝓝[>] 0) (𝓝 0) := by
    by_contra! hall
    have hsub : B ⊆ {y | ¬ (y ∉ A → Tendsto (fun r ↦
        μH[d] (A ∩ Metric.closedBall y r) / ENNReal.ofReal (2 * r) ^ (d : ℝ)) (𝓝[>] 0) (𝓝 0))} :=
      fun y hy hok ↦ hall y hy (hok fun hyA ↦ hyA.2 hy)
    exact hB_pos.ne' (measure_mono_null hsub (ae_iff.mp hae))
  obtain ⟨hxE, hxz⟩ := hB_sub hxB
  have hθ_pos : 0 < θ := hE.theta_pos
  let ε : ℝ≥0∞ := ENNReal.ofReal (θ / 2 / (2 : ℝ) ^ d)
  have hε_pos : 0 < ε := ENNReal.ofReal_pos.mpr (div_pos (half_pos hθ_pos) (by positivity))
  have hIoo : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r < r₀ / 2 := Ioo_mem_nhdsGT (half_pos hr₀)
  obtain ⟨r, ⟨⟨hr_pos, hr_lt⟩, hr_div⟩⟩ :=
    (hIoo.and ((tendsto_order.mp hxtend).2 ε hε_pos)).exists
  obtain ⟨g, hg, hpiece⟩ := hE.exists_lipschitz_piece hxE hr_pos
    ((ENNReal.ofReal_le_ofReal (by linarith)).trans hr₀_diam)
  let Γ : Set X := g '' Metric.ball 0 r
  refine ⟨Γ, measurableSet_image_ball_of_lipschitzOnWith hr_pos hg,
    TauCeti.CountablyRectifiable.of_lipschitzOnWith hg, pos_iff_ne_zero.mpr fun hBΓ_zero ↦ ?_⟩
  have hw_eq : ENNReal.ofReal (2 * r) ^ (d : ℝ) = ENNReal.ofReal ((2 * r) ^ d) := by
    rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (by positivity)]
  have hw_ne_zero : ENNReal.ofReal (2 * r) ^ (d : ℝ) ≠ 0 := by
    rw [hw_eq]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hw_ne_top : ENNReal.ofReal (2 * r) ^ (d : ℝ) ≠ ⊤ := by
    rw [hw_eq]; exact ENNReal.ofReal_ne_top
  have hA_le : μH[d] (A ∩ Metric.closedBall x r) ≤ ENNReal.ofReal (θ / 2 * r ^ d) := by
    refine ((ENNReal.div_le_iff_le_mul (.inl hw_ne_zero) (.inl hw_ne_top)).mp hr_div.le).trans_eq ?_
    rw [hw_eq, ← ENNReal.ofReal_mul (by positivity)]; congr 1
    have h2d : (2 : ℝ) ^ d ≠ 0 := by positivity
    rw [mul_pow]; field_simp [h2d]
  have hcov : E ∩ Metric.ball x r ∩ Γ ⊆ (A ∩ Metric.closedBall x r) ∪ (B ∩ Γ) := by
    rintro y ⟨⟨hyE, hyx⟩, hyΓ⟩
    by_cases hyB : y ∈ B
    · exact Or.inr ⟨hyB, hyΓ⟩
    · refine Or.inl ⟨⟨⟨hyE, mem_ball.mpr ?_⟩, hyB⟩, Metric.ball_subset_closedBall hyx⟩
      linarith [mem_ball.mp hyx, mem_ball.mp hxz, dist_triangle y x z]
  have hle_half : ENNReal.ofReal (θ * r ^ d) ≤ ENNReal.ofReal (θ / 2 * r ^ d) :=
    hpiece.trans ((measure_mono hcov).trans ((measure_union_le _ _).trans
      (by rw [hBΓ_zero, add_zero]; exact hA_le)))
  have hreal_le := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_half
  nlinarith [pow_pos hr_pos d]

private lemma countablyRectifiable_inter_ball {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {d : ℕ} {C θ : ℝ} {M : ℝ≥0} {E : Set X}
    (hE : IsUniformlyRectifiableSetWith d C θ M E) {z : X} (hz : z ∈ E) {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hr₀_diam : ENNReal.ofReal r₀ ≤ Metric.ediam E) :
    TauCeti.CountablyRectifiable d (E ∩ Metric.ball z (r₀ / 2)) := by
  let Ez : Set X := E ∩ Metric.ball z (r₀ / 2)
  have hEz_meas : MeasurableSet Ez :=
    hE.isADRegularSetWith.isClosed.measurableSet.inter measurableSet_ball
  have hEz_lt_top : μH[d] Ez < ⊤ :=
    ((measure_mono (inter_subset_inter_right E (Metric.ball_subset_ball (half_le_self hr₀.le)))
      ).trans (hE.isADRegularSetWith.upper_bound hz hr₀ hr₀_diam)).trans_lt ENNReal.ofReal_lt_top
  let S : Set ℝ := {t : ℝ | ∃ R : Set X,
    MeasurableSet R ∧ TauCeti.CountablyRectifiable d R ∧ t = (μH[d] (Ez ∩ R)).toReal}
  have hS_ne : S.Nonempty :=
    ⟨0, ∅, MeasurableSet.empty, TauCeti.CountablyRectifiable.empty, by simp⟩
  have hS_bdd : BddAbove S := ⟨(μH[d] Ez).toReal, by
    rintro _ ⟨R, -, -, rfl⟩
    exact ENNReal.toReal_mono hEz_lt_top.ne (measure_mono inter_subset_left)⟩
  have hex_seq (k : ℕ) : ∃ R : Set X,
      MeasurableSet R ∧ TauCeti.CountablyRectifiable d R ∧
        sSup S - 1 / ((k : ℝ) + 1) < (μH[d] (Ez ∩ R)).toReal := by
    have hlt : sSup S - 1 / ((k : ℝ) + 1) < sSup S :=
      sub_lt_self _ (div_pos zero_lt_one (by positivity : 0 < (k : ℝ) + 1))
    obtain ⟨_, ⟨R, hRm, hRr, rfl⟩, hgt⟩ := (lt_csSup_iff hS_bdd hS_ne).mp hlt
    exact ⟨R, hRm, hRr, hgt⟩
  choose R hR_meas hR_rect hR_gt using hex_seq
  let R_inf : Set X := ⋃ k : ℕ, R k
  have hR_inf_meas : MeasurableSet R_inf := MeasurableSet.iUnion hR_meas
  have hR_inf_rect : TauCeti.CountablyRectifiable d R_inf :=
    TauCeti.CountablyRectifiable.iUnion hR_rect
  have hEzR_inf_ne_top : μH[d] (Ez ∩ R_inf) ≠ ⊤ :=
    ((measure_mono inter_subset_left).trans_lt hEz_lt_top).ne
  have hR_inf_eq_sSup : (μH[d] (Ez ∩ R_inf)).toReal = sSup S := by
    refine le_antisymm (le_csSup hS_bdd ⟨R_inf, hR_inf_meas, hR_inf_rect, rfl⟩) ?_
    by_contra! hlt
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (sSup S - (μH[d] (Ez ∩ R_inf)).toReal))
    have hden_pos : 0 < sSup S - (μH[d] (Ez ∩ R_inf)).toReal := sub_pos.mpr hlt
    have hk_pos : 0 < (k : ℝ) + 1 := by positivity
    have hk_lt : 1 / (sSup S - (μH[d] (Ez ∩ R_inf)).toReal) < (k : ℝ) + 1 := hk.trans (by linarith)
    have hdiv_lt : 1 / ((k : ℝ) + 1) < sSup S - (μH[d] (Ez ∩ R_inf)).toReal := by
      rw [div_lt_iff₀ hk_pos, mul_comm]
      exact (div_mul_cancel₀ 1 hden_pos.ne').symm.trans_lt (mul_lt_mul_of_pos_right hk_lt hden_pos)
    have hmono : (μH[d] (Ez ∩ R k)).toReal ≤ (μH[d] (Ez ∩ R_inf)).toReal :=
      ENNReal.toReal_mono hEzR_inf_ne_top
        (measure_mono (inter_subset_inter_right Ez (subset_iUnion R k)))
    linarith [hR_gt k]
  have hdiff_zero : μH[d] (Ez \ R_inf) = 0 := by
    by_contra hne
    obtain ⟨Γ, hΓ_meas, hΓ_rect, hΓ_pos⟩ := exists_rectifiable_inter_pos_of_subset_ball hE hz hr₀
      hr₀_diam (hEz_meas.diff hR_inf_meas) sdiff_subset (pos_iff_ne_zero.mpr hne)
    let R' : Set X := R_inf ∪ Γ
    have hsplit : Ez ∩ R' = (Ez ∩ R_inf) ∪ ((Ez \ R_inf) ∩ Γ) := by
      ext y; simp only [R', mem_inter_iff, mem_union, Set.mem_sdiff]; tauto
    have hdisj : Disjoint (Ez ∩ R_inf) ((Ez \ R_inf) ∩ Γ) :=
      disjoint_left.mpr fun _ hy1 hy2 ↦ hy2.1.2 hy1.2
    have hΓ_ne_top : μH[d] ((Ez \ R_inf) ∩ Γ) ≠ ⊤ :=
      ((measure_mono (inter_subset_left.trans sdiff_subset)).trans_lt hEz_lt_top).ne
    have hadd : (μH[d] (Ez ∩ R')).toReal =
        sSup S + (μH[d] ((Ez \ R_inf) ∩ Γ)).toReal := by
      rw [hsplit, measure_union hdisj ((hEz_meas.diff hR_inf_meas).inter hΓ_meas),
        ENNReal.toReal_add hEzR_inf_ne_top hΓ_ne_top, hR_inf_eq_sSup]
    have hle_sup : (μH[d] (Ez ∩ R')).toReal ≤ sSup S :=
      le_csSup hS_bdd ⟨R', hR_inf_meas.union hΓ_meas, hR_inf_rect.union hΓ_rect, rfl⟩
    linarith [ENNReal.toReal_pos hΓ_pos.ne' hΓ_ne_top]
  have hdiff_he : μHE[d] (Ez \ R_inf) = 0 :=
    Measure.euclideanHausdorffMeasure_eq_zero_iff.mpr hdiff_zero
  refine (hR_inf_rect.union (TauCeti.CountablyRectifiable.of_null hdiff_he)).mono fun y hy ↦ ?_
  by_cases hyR : y ∈ R_inf
  · exact Or.inl hyR
  · exact Or.inr ⟨hy, hyR⟩

/-- Every quantitatively uniformly $d$-rectifiable subset of a separable metric Borel space is
countably $d$-rectifiable (`TauCeti.CountablyRectifiable d E`). -/
theorem IsUniformlyRectifiableSetWith.countablyRectifiable {X : Type*} [MetricSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] {d : ℕ} {C θ : ℝ} {M : ℝ≥0}
    {E : Set X} (hE : IsUniformlyRectifiableSetWith d C θ M E) :
    TauCeti.CountablyRectifiable d E := by
  by_cases hzero : Metric.ediam E = 0
  · obtain ⟨x₀, hx₀⟩ := hE.isADRegularSetWith.nonempty
    refine (TauCeti.CountablyRectifiable.of_lipschitzWith (A := Set.univ)
      (LipschitzWith.const x₀)).mono fun y hy ↦ ⟨⟨0, trivial⟩, ?_⟩
    exact (edist_le_zero.mp ((Metric.edist_le_ediam_of_mem hy hx₀).trans_eq hzero)).symm
  · obtain ⟨r₀, hr₀, hr₀_diam⟩ : ∃ r₀ : ℝ, 0 < r₀ ∧ ENNReal.ofReal r₀ ≤ Metric.ediam E := by
      by_cases htop : Metric.ediam E = ⊤
      · exact ⟨1, zero_lt_one, by simp [htop]⟩
      · refine ⟨(Metric.ediam E).toReal / 2, half_pos (ENNReal.toReal_pos hzero htop), ?_⟩
        exact (ENNReal.ofReal_le_ofReal (half_le_self ENNReal.toReal_nonneg)).trans_eq
          (ENNReal.ofReal_toReal htop)
    have hLind : IsLindelof E := IsLindelof.of_coe
    obtain ⟨T, hT_cnt, hTE, hT_cov⟩ := hLind.elim_nhds_subcover
      (fun z ↦ Metric.ball z (r₀ / 2)) (fun z _ ↦ Metric.ball_mem_nhds z (half_pos hr₀))
    have : Countable T := hT_cnt.to_subtype
    refine (TauCeti.CountablyRectifiable.iUnion fun z : T ↦
      countablyRectifiable_inter_ball hE (hTE z.val z.property) hr₀ hr₀_diam).mono fun y hy ↦ ?_
    obtain ⟨z, hzT, hyz⟩ := mem_iUnion₂.mp (hT_cov hy)
    exact mem_iUnion.mpr ⟨⟨z, hzT⟩, hy, hyz⟩

/-- Every uniformly $d$-rectifiable subset of a separable metric Borel space is countably
$d$-rectifiable (`TauCeti.CountablyRectifiable d E`). -/
theorem IsUniformlyRectifiableSet.countablyRectifiable {X : Type*} [MetricSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] {d : ℕ} {E : Set X}
    (hE : IsUniformlyRectifiableSet d E) : TauCeti.CountablyRectifiable d E :=
  let ⟨_, _, _, h⟩ := hE; h.countablyRectifiable

/-- Every uniformly $d$-rectifiable subset $E \subseteq \mathbb{R}^m$ admits countably many
bi-Lipschitz patches with Borel domains covering $E$ up to $\mathcal{H}_E^d$-measure zero. -/
theorem IsUniformlyRectifiableSet.exists_bilipschitz_cover {m d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin m))} (hE : IsUniformlyRectifiableSet d E) :
    ∃ (A : ℕ → Set (EuclideanSpace ℝ (Fin d)))
      (f : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)),
      (∀ n, MeasurableSet (A n)) ∧
      (∀ n, ∃ K L : ℝ≥0,
        LipschitzWith K (f n) ∧ AntilipschitzWith L ((A n).domRestrict (f n))) ∧
      μHE[d] (E \ ⋃ n, f n '' A n) = 0 :=
  hE.countablyRectifiable.exists_bilipschitz_cover

end CountablyRectifiableBridge

/-! ### Canonical Euclidean models and separation witnesses -/
section EuclideanModels

/-- The union of the two parallel horizontal hyperplanes $\{x_n = 0\} \cup \{x_n = 1\}$ in
`EuclideanSpace ℝ (Fin (n + 1))`. -/
def parallelHyperplanePair (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | x (Fin.last n) = 0 ∨ x (Fin.last n) = 1}

/-- Definitional expansion of `MeasureTheory.parallelHyperplanePair`. -/
theorem parallelHyperplanePair_def (n : ℕ) :
    parallelHyperplanePair n = {x | x (Fin.last n) = 0 ∨ x (Fin.last n) = 1} := rfl

/-- Membership characterization for `MeasureTheory.parallelHyperplanePair`. -/
@[simp, grind =] theorem mem_parallelHyperplanePair_iff {n : ℕ}
    {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ parallelHyperplanePair n ↔ x (Fin.last n) = 0 ∨ x (Fin.last n) = 1 := Iff.rfl

/-- `MeasureTheory.parallelHyperplanePair` $n$ is closed in $\mathbb{R}^{n+1}$ as the union of two
closed horizontal hyperplanes. -/
theorem isClosed_parallelHyperplanePair (n : ℕ) : IsClosed (parallelHyperplanePair n) :=
  (EuclideanSpace.isClosed_hyperplaneSlice n 0).union
    (EuclideanSpace.isClosed_hyperplaneSlice n 1)

/-- `MeasureTheory.parallelHyperplanePair` $n$ is nonempty since it contains the origin. -/
theorem nonempty_parallelHyperplanePair (n : ℕ) : (parallelHyperplanePair n).Nonempty :=
  ⟨0, Or.inl rfl⟩

/-- At $n = 0$, `MeasureTheory.parallelHyperplanePair` $0$ consists of the two points $\{0, e_0\}$
in $\mathbb{R}^1$ and has extended diameter $1$. -/
theorem ediam_parallelHyperplanePair_zero : Metric.ediam (parallelHyperplanePair 0) = 1 := by
  refine le_antisymm (Metric.ediam_le_iff.mpr fun x hx y hy ↦ ?_) ?_
  · have hxy_init : x.initCoords = y.initCoords := Subsingleton.elim _ _
    have hd_sq : dist x y ^ 2 = (x (Fin.last 0) - y (Fin.last 0)) ^ 2 := by
      conv_lhs =>
        rw [← EuclideanSpace.snocCoords_initCoords_last x,
          ← EuclideanSpace.snocCoords_initCoords_last y,
          EuclideanSpace.dist_sq_snocCoords, hxy_init, dist_self, sq, zero_mul, zero_add]
    have hd_le : dist x y ≤ 1 := by
      rw [← sq_le_sq₀ dist_nonneg zero_le_one, hd_sq, one_pow]
      rcases hx with hx | hx <;> rcases hy with hy | hy <;> norm_num [hx, hy]
    simpa [edist_dist] using ENNReal.ofReal_le_ofReal hd_le
  · let p₀ : EuclideanSpace ℝ (Fin (0 + 1)) := (0 : EuclideanSpace ℝ (Fin 0)).snocCoords 0
    let p₁ : EuclideanSpace ℝ (Fin (0 + 1)) := (0 : EuclideanSpace ℝ (Fin 0)).snocCoords 1
    have hp₀ : p₀ ∈ parallelHyperplanePair 0 := Or.inl (EuclideanSpace.snocCoords_last 0 0)
    have hp₁ : p₁ ∈ parallelHyperplanePair 0 := Or.inr (EuclideanSpace.snocCoords_last 0 1)
    have hd : dist p₀ p₁ = 1 := by
      have hsq : dist p₀ p₁ ^ 2 = 1 ^ 2 := by
        rw [EuclideanSpace.dist_sq_snocCoords, dist_self]
        norm_num
      exact (sq_eq_sq₀ dist_nonneg zero_le_one).mp hsq
    simpa [edist_dist, hd] using Metric.edist_le_ediam_of_mem hp₀ hp₁

/-- For $n \ge 1$, `MeasureTheory.parallelHyperplanePair` $n$ contains the unbounded hyperplane
$\{x_n = 0\}$ and therefore has infinite extended diameter. -/
theorem ediam_parallelHyperplanePair_of_pos {n : ℕ} (hn : 1 ≤ n) :
    Metric.ediam (parallelHyperplanePair n) = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun R ↦ ?_
  let i₀ : Fin n := ⟨0, hn⟩
  let p : EuclideanSpace ℝ (Fin (n + 1)) := (EuclideanSpace.single i₀ (R : ℝ)).snocCoords 0
  have hp : p ∈ parallelHyperplanePair n := Or.inl (EuclideanSpace.snocCoords_last _ 0)
  have h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ parallelHyperplanePair n := Or.inl rfl
  have hd : dist p 0 = (R : ℝ) := by
    rw [← EuclideanSpace.snocCoords_zero_zero (n := n),
      (EuclideanSpace.isometry_snocCoords_const n 0).dist_eq, dist_zero_right,
      PiLp.norm_single, Real.norm_of_nonneg R.coe_nonneg]
  calc (R : ℝ≥0∞) = ENNReal.ofReal (R : ℝ) := ENNReal.ofReal_coe_nnreal.symm
    _ = edist p 0 := by rw [edist_dist, hd]
    _ ≤ Metric.ediam (parallelHyperplanePair n) := Metric.edist_le_ediam_of_mem hp h0

/-- Explicit positive regularity constant for `MeasureTheory.parallelHyperplanePair` in dimension
$n$, expressed in terms of the $n$-dimensional Hausdorff measure of the unit ball in
$\mathbb{R}^n$. -/
noncomputable def parallelHyperplaneADRConst (n : ℕ) : ℝ :=
  max (2 * (μH[n] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal)
    ((μH[n] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal)⁻¹

/-- Definitional expansion of `MeasureTheory.parallelHyperplaneADRConst`. -/
theorem parallelHyperplaneADRConst_def (n : ℕ) :
    parallelHyperplaneADRConst n =
      max (2 * (μH[n] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal)
        ((μH[n] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal)⁻¹ := rfl

private lemma hyperplaneSlice_inter_ball_subset_image (n : ℕ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ) :
    {y : EuclideanSpace ℝ (Fin (n + 1)) | y (Fin.last n) = c} ∩ Metric.ball x r ⊆
      (fun u : EuclideanSpace ℝ (Fin n) ↦ u.snocCoords c) '' Metric.ball x.initCoords r := by
  rintro y ⟨hyc, hy_ball⟩
  have hd : dist y.initCoords x.initCoords ≤ dist y x := by
    simpa using EuclideanSpace.lipschitzWith_initCoords.dist_le_mul y x
  refine ⟨y.initCoords, mem_ball.mpr (hd.trans_lt (mem_ball.mp hy_ball)), ?_⟩
  rw [← hyc]; exact EuclideanSpace.snocCoords_initCoords_last y

private lemma hyperplaneSlice_inter_ball_eq_image (n : ℕ) {c : ℝ}
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hxc : x (Fin.last n) = c) (r : ℝ) :
    {y : EuclideanSpace ℝ (Fin (n + 1)) | y (Fin.last n) = c} ∩ Metric.ball x r =
      (fun u : EuclideanSpace ℝ (Fin n) ↦ u.snocCoords c) '' Metric.ball x.initCoords r := by
  refine Subset.antisymm (hyperplaneSlice_inter_ball_subset_image n c x r) ?_
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨EuclideanSpace.snocCoords_last u c, ?_⟩
  have hx_eq : x = x.initCoords.snocCoords c := by
    rw [← hxc]; exact (EuclideanSpace.snocCoords_initCoords_last x).symm
  rw [mem_ball, hx_eq, (EuclideanSpace.isometry_snocCoords_const n c).dist_eq]
  exact mem_ball.mp hu

private lemma hausdorffMeasure_image_snocCoords_ball (n : ℕ) (c : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    μH[n] ((fun u : EuclideanSpace ℝ (Fin n) ↦ u.snocCoords c) '' Metric.ball u₀ r) =
      ENNReal.ofReal ((μH[n] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal * r ^ n) := by
  have hunit : μH[n] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) =
      ENNReal.ofReal (μH[n] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal :=
    (ENNReal.ofReal_toReal (hausdorffMeasure_unitBall_lt_top n).ne).symm
  conv_lhs =>
    rw [(EuclideanSpace.isometry_snocCoords_const n c).hausdorffMeasure_image
        (Or.inl (Nat.cast_nonneg n)),
      hausdorffMeasure_ball_euclidean n u₀ hr, hunit, ← ENNReal.ofReal_mul (pow_nonneg hr.le n),
      mul_comm]

/-- Positive witness: `MeasureTheory.parallelHyperplanePair` $n$ is quantitatively $n$-dimensional
Ahlfors–David regular with constant `MeasureTheory.parallelHyperplaneADRConst` $n$ for every
$n \in \mathbb{N}$. -/
theorem isADRegularSetWith_parallelHyperplanePair (n : ℕ) :
    IsADRegularSetWith n (parallelHyperplaneADRConst n) (parallelHyperplanePair n) := by
  set ω : ℝ := (μH[n] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  have hω_pos : 0 < ω := ENNReal.toReal_pos (hausdorffMeasure_unitBall_pos n).ne'
    (hausdorffMeasure_unitBall_lt_top n).ne
  have hC_pos : 0 < parallelHyperplaneADRConst n :=
    (mul_pos two_pos hω_pos).trans_le (le_max_left _ _)
  let H (c : ℝ) : Set (EuclideanSpace ℝ (Fin (n + 1))) := {y | y (Fin.last n) = c}
  have hH0_sub : H 0 ⊆ parallelHyperplanePair n := fun _ hy ↦ Or.inl hy
  have hH1_sub : H 1 ⊆ parallelHyperplanePair n := fun _ hy ↦ Or.inr hy
  refine ⟨isClosed_parallelHyperplanePair n, ?_, hC_pos, ?_, ?_⟩
  · intro hzero
    have hball0 : μH[n] (H 0 ∩ Metric.ball 0 1) = ENNReal.ofReal (ω * 1 ^ n) := by
      rw [hyperplaneSlice_inter_ball_eq_image n (c := 0) rfl 1]
      exact hausdorffMeasure_image_snocCoords_ball n 0 _ zero_lt_one
    have hle0 : μH[n] (H 0 ∩ Metric.ball 0 1) = 0 :=
      measure_mono_null (inter_subset_left.trans hH0_sub) hzero
    rw [hball0, one_pow, mul_one, ENNReal.ofReal_eq_zero] at hle0; linarith
  · intro x hx r hr _
    have h1 : ω⁻¹ ≤ parallelHyperplaneADRConst n := le_max_right _ _
    have hC_inv_le : (parallelHyperplaneADRConst n)⁻¹ ≤ ω := by
      have h2 := inv_anti₀ (inv_pos.mpr hω_pos) h1; rwa [inv_inv] at h2
    have hlow : ENNReal.ofReal ((parallelHyperplaneADRConst n)⁻¹ * r ^ n) ≤
        ENNReal.ofReal (ω * r ^ n) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC_inv_le (pow_nonneg hr.le n))
    rcases hx with hx0 | hx1
    · refine hlow.trans (le_trans ?_ (measure_mono (inter_subset_inter_left _ hH0_sub)))
      rw [hyperplaneSlice_inter_ball_eq_image n hx0 r]
      exact (hausdorffMeasure_image_snocCoords_ball n 0 x.initCoords hr).ge
    · refine hlow.trans (le_trans ?_ (measure_mono (inter_subset_inter_left _ hH1_sub)))
      rw [hyperplaneSlice_inter_ball_eq_image n hx1 r]
      exact (hausdorffMeasure_image_snocCoords_ball n 1 x.initCoords hr).ge
  · intro x _ r hr _
    have hsplit : parallelHyperplanePair n ∩ Metric.ball x r =
        (H 0 ∩ Metric.ball x r) ∪ (H 1 ∩ Metric.ball x r) := by
      ext y; simp only [H, mem_inter_iff, mem_parallelHyperplanePair_iff, mem_union,
        Set.mem_ofPred_eq]; tauto
    have hslice_le (c : ℝ) : μH[n] (H c ∩ Metric.ball x r) ≤ ENNReal.ofReal (ω * r ^ n) :=
      (measure_mono (hyperplaneSlice_inter_ball_subset_image n c x r)).trans_eq
        (hausdorffMeasure_image_snocCoords_ball n c x.initCoords hr)
    calc μH[n] (parallelHyperplanePair n ∩ Metric.ball x r)
        ≤ μH[n] (H 0 ∩ Metric.ball x r) + μH[n] (H 1 ∩ Metric.ball x r) := by
          rw [hsplit]; exact measure_union_le _ _
      _ ≤ ENNReal.ofReal (ω * r ^ n) + ENNReal.ofReal (ω * r ^ n) :=
          add_le_add (hslice_le 0) (hslice_le 1)
      _ = ENNReal.ofReal (2 * ω * r ^ n) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
      _ ≤ ENNReal.ofReal (parallelHyperplaneADRConst n * r ^ n) :=
          ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hr.le n))

/-- `MeasureTheory.parallelHyperplanePair` $n$ is $n$-dimensional Ahlfors–David regular. -/
theorem isADRegularSet_parallelHyperplanePair (n : ℕ) :
    IsADRegularSet n (parallelHyperplanePair n) :=
  ⟨parallelHyperplaneADRConst n, isADRegularSetWith_parallelHyperplanePair n⟩

/-- Quantitative positive witness: `MeasureTheory.parallelHyperplanePair` $n$ is uniformly
$n$-rectifiable with explicit parameters
$(\mathrm{parallelHyperplaneADRConst}(n), \mathcal{H}^n(B_1(0)), 1)$. -/
theorem isUniformlyRectifiableSetWith_parallelHyperplanePair (n : ℕ) :
    IsUniformlyRectifiableSetWith n (parallelHyperplaneADRConst n)
      (μH[n] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal 1
      (parallelHyperplanePair n) := by
  set ω : ℝ := (μH[n] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  have hω_pos : 0 < ω := ENNReal.toReal_pos (hausdorffMeasure_unitBall_pos n).ne'
    (hausdorffMeasure_unitBall_lt_top n).ne
  refine ⟨isADRegularSetWith_parallelHyperplanePair n, hω_pos, by simp, fun x hx r hr _ ↦ ?_⟩
  let c : ℝ := if x (Fin.last n) = 0 then 0 else 1
  have hxc : x (Fin.last n) = c := by rcases hx with hx0 | hx1 <;> [simp [c, hx0]; simp [c, hx1]]
  have hHc_sub : {y : EuclideanSpace ℝ (Fin (n + 1)) | y (Fin.last n) = c} ⊆
      parallelHyperplanePair n := fun y hy ↦ by
    rcases hx with hx0 | hx1
    · exact Or.inl (by simpa [c, hx0] using hy)
    · exact Or.inr (by simpa [c, hx1] using hy)
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun u ↦ (x.initCoords + u).snocCoords c
  have hg_iso : Isometry g :=
    (EuclideanSpace.isometry_snocCoords_const n c).comp (isometry_add_left x.initCoords)
  refine ⟨g, hg_iso.lipschitzWith.lipschitzOnWith, ?_⟩
  have hg_img : g '' Metric.ball 0 r =
      {y : EuclideanSpace ℝ (Fin (n + 1)) | y (Fin.last n) = c} ∩ Metric.ball x r := by
    have htr : (fun u : EuclideanSpace ℝ (Fin n) ↦ x.initCoords + u) '' Metric.ball 0 r =
        Metric.ball x.initCoords r := by simp
    calc g '' Metric.ball 0 r
        = (fun w : EuclideanSpace ℝ (Fin n) ↦ w.snocCoords c) ''
            ((fun u ↦ x.initCoords + u) '' Metric.ball 0 r) :=
          (Set.image_image (fun w : EuclideanSpace ℝ (Fin n) ↦ w.snocCoords c)
            (fun u ↦ x.initCoords + u) (Metric.ball 0 r)).symm
      _ = (fun w : EuclideanSpace ℝ (Fin n) ↦ w.snocCoords c) '' Metric.ball x.initCoords r := by
          rw [htr]
      _ = {y : EuclideanSpace ℝ (Fin (n + 1)) | y (Fin.last n) = c} ∩ Metric.ball x r :=
          (hyperplaneSlice_inter_ball_eq_image n hxc r).symm
  have hsub : {y : EuclideanSpace ℝ (Fin (n + 1)) | y (Fin.last n) = c} ∩ Metric.ball x r ⊆
      parallelHyperplanePair n ∩ Metric.ball x r ∩ g '' Metric.ball 0 r := by
    rw [hg_img]; exact fun y hy ↦ ⟨⟨hHc_sub hy.1, hy.2⟩, hy⟩
  refine le_trans ?_ (measure_mono hsub)
  rw [hyperplaneSlice_inter_ball_eq_image n hxc r,
    hausdorffMeasure_image_snocCoords_ball n c x.initCoords hr]

/-- Positive witness: `MeasureTheory.parallelHyperplanePair` $n$ is uniformly $n$-rectifiable in
$\mathbb{R}^{n+1}$ for every $n \in \mathbb{N}$. -/
theorem isUniformlyRectifiableSet_parallelHyperplanePair (n : ℕ) :
    IsUniformlyRectifiableSet n (parallelHyperplanePair n) :=
  ⟨_, _, _, isUniformlyRectifiableSetWith_parallelHyperplanePair n⟩

/-- The compact harmonic point stack $\{0\} \cup \{(k + 1)^{-1} e_0 : k \in \mathbb{N}\}$ in
`EuclideanSpace ℝ (Fin (m + 1))`. -/
noncomputable def harmonicPointStack (m : ℕ) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  insert 0 (Set.range fun k : ℕ ↦ EuclideanSpace.single 0 (((k : ℝ) + 1)⁻¹))

/-- Definitional expansion of `MeasureTheory.harmonicPointStack`. -/
theorem harmonicPointStack_def (m : ℕ) :
    harmonicPointStack m =
      insert 0 (Set.range fun k : ℕ ↦ EuclideanSpace.single 0 (((k : ℝ) + 1)⁻¹)) := rfl

/-- Membership characterization for `MeasureTheory.harmonicPointStack`. -/
@[simp, grind =] theorem mem_harmonicPointStack_iff {m : ℕ}
    {x : EuclideanSpace ℝ (Fin (m + 1))} :
    x ∈ harmonicPointStack m ↔
      x = 0 ∨ ∃ k : ℕ, EuclideanSpace.single 0 (((k : ℝ) + 1)⁻¹) = x := Iff.rfl

/-- `MeasureTheory.harmonicPointStack` $m$ is compact in $\mathbb{R}^{m+1}$ as the range of a
sequence converging to $0$ together with its limit. -/
theorem isCompact_harmonicPointStack (m : ℕ) : IsCompact (harmonicPointStack m) := by
  have htend : Tendsto
      (fun k : ℕ ↦ (EuclideanSpace.single 0 (((k : ℝ) + 1)⁻¹) : EuclideanSpace ℝ (Fin (m + 1))))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun k : ℕ ↦
        ‖(EuclideanSpace.single 0 (((k : ℝ) + 1)⁻¹) : EuclideanSpace ℝ (Fin (m + 1)))‖) =
        fun k : ℕ ↦ 1 / ((k : ℝ) + 1) := by
      ext k; rw [PiLp.norm_single, Real.norm_of_nonneg (by positivity), one_div]
    rw [hnorm]; exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  exact htend.isCompact_insert_range

/-- `MeasureTheory.harmonicPointStack` is closed in $\mathbb{R}^{m+1}$. -/
theorem isClosed_harmonicPointStack (m : ℕ) : IsClosed (harmonicPointStack m) :=
  (isCompact_harmonicPointStack m).isClosed

/-- `MeasureTheory.harmonicPointStack` $m$ is nonempty since it contains $0$. -/
theorem nonempty_harmonicPointStack (m : ℕ) : (harmonicPointStack m).Nonempty := insert_nonempty _ _

/-- `MeasureTheory.harmonicPointStack` $m$ is countable for every $m \in \mathbb{N}$. -/
theorem countable_harmonicPointStack (m : ℕ) : (harmonicPointStack m).Countable :=
  (Set.countable_range _).insert 0

/-- `MeasureTheory.harmonicPointStack` is countably infinite for every $m \in \mathbb{N}$. -/
theorem infinite_harmonicPointStack (m : ℕ) : (harmonicPointStack m).Infinite := by
  have hinj : Function.Injective
      (fun k : ℕ ↦ (EuclideanSpace.single 0 (((k : ℝ) + 1)⁻¹) : EuclideanSpace ℝ (Fin (m + 1)))) :=
    fun i j hij ↦ by
      have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin (m + 1)) ↦ v 0) hij
      simp only [EuclideanSpace.single, PiLp.single_apply, ↓reduceIte, inv_inj] at hc
      exact Nat.cast_injective (R := ℝ) (add_right_cancel hc)
  exact (Set.infinite_range_of_injective hinj).mono (subset_insert _ _)

/-- Every `MeasureTheory.harmonicPointStack` $m$ has extended diameter $1$, attained between $0$
and $e_0$. -/
theorem ediam_harmonicPointStack (m : ℕ) : Metric.ediam (harmonicPointStack m) = 1 := by
  have hmem_Icc {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ harmonicPointStack m) :
      ∃ t ∈ Set.Icc (0 : ℝ) 1, x = EuclideanSpace.single 0 t := by
    rcases hx with rfl | ⟨k, rfl⟩
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by ext i; simp⟩
    · refine ⟨((k : ℝ) + 1)⁻¹, ⟨by positivity, ?_⟩, rfl⟩
      exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  refine le_antisymm (Metric.ediam_le_iff.mpr fun x hx y hy ↦ ?_) ?_
  · obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hmem_Icc hx
    obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hmem_Icc hy
    have hsub : (EuclideanSpace.single 0 t : EuclideanSpace ℝ (Fin (m + 1))) -
        EuclideanSpace.single 0 s = EuclideanSpace.single 0 (t - s) := by
      ext i; by_cases hi : i = 0 <;> simp [hi]
    have hd : dist (EuclideanSpace.single 0 t : EuclideanSpace ℝ (Fin (m + 1)))
        (EuclideanSpace.single 0 s) ≤ 1 := by
      rw [dist_eq_norm, hsub, PiLp.norm_single, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith, by linarith⟩
    simpa [edist_dist] using ENNReal.ofReal_le_ofReal hd
  · have h0 : (0 : EuclideanSpace ℝ (Fin (m + 1))) ∈ harmonicPointStack m := Or.inl rfl
    let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 (((0 : ℕ) : ℝ) + 1)⁻¹
    have he₀ : e₀ ∈ harmonicPointStack m := Or.inr ⟨0, rfl⟩
    have hd : dist e₀ 0 = 1 := by
      rw [dist_zero_right, PiLp.norm_single]
      norm_num
    simpa [edist_dist, hd] using Metric.edist_le_ediam_of_mem he₀ h0

/-- Non-tautology witness: the closed nonempty bounded set `MeasureTheory.harmonicPointStack` $m$
is infinite and therefore fails $0$-dimensional Ahlfors–David regularity. -/
theorem not_isADRegularSet_zero_harmonicPointStack (m : ℕ) :
    ¬ IsADRegularSet 0 (harmonicPointStack m) := fun ⟨_, hADR⟩ ↦
  infinite_harmonicPointStack m hADR.finite_of_zero

/-- Non-tautology witness across all dimensions: `MeasureTheory.harmonicPointStack` $m$ is closed
and nonempty in $\mathbb{R}^{m+1}$ yet fails `MeasureTheory.IsADRegularSet` $d$ for every
$d \in \mathbb{N}$. -/
theorem not_isADRegularSet_harmonicPointStack (m d : ℕ) :
    ¬ IsADRegularSet d (harmonicPointStack m) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · exact not_isADRegularSet_zero_harmonicPointStack m
  · intro hADR
    have := Measure.nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin (m + 1)))
      (Nat.cast_pos.mpr hd_pos)
    exact hADR.hausdorffMeasure_ne_zero ((countable_harmonicPointStack m).measure_zero _)

/-- Non-tautology witness across all dimensions: `MeasureTheory.harmonicPointStack` $m$ fails
`MeasureTheory.IsUniformlyRectifiableSet` $d$ for every $d \in \mathbb{N}$. -/
theorem not_isUniformlyRectifiableSet_harmonicPointStack (m d : ℕ) :
    ¬ IsUniformlyRectifiableSet d (harmonicPointStack m) := fun h ↦
  not_isADRegularSet_harmonicPointStack m d h.isADRegularSet

end EuclideanModels
end MeasureTheory

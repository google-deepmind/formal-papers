module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Probability.ConditionalProbability
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Directional Width Volume Bounds on Euclidean Balls

Volume and conditional-probability bounds for Lebesgue-measurable subsets of Euclidean balls with
bounded directional width along a unit vector $e$, via orthogonal Cavalieri slicing
(`TauCeti.volume_eq_lintegral_volume_lineSection`), exact ball volumes
(`InnerProductSpace.volume_ball`), and an elementary Gautschi-type Gamma ratio inequality.

## Main declarations & source correspondence
Spec:.
- Lemma: `gamma_ratio_sq_le`, `gamma_div_gamma_le_sqrt`,
  `gamma_ratio_sq_zero_gt`.
- Theorem:
  `volume_real_orthogonal_ball_div_volume_real_ball`,
  `volume_real_orthogonal_ball_div_volume_real_ball_le`,
  `volume_real_orthogonal_closedBall_div_volume_real_closedBall`,
  `volume_real_orthogonal_closedBall_div_volume_real_closedBall_le`,
  `forall_sub_eq_smul_iff_lineSection_abs_sub_le`, `volume_le_of_forall_abs_sub_le`,
  `volume_lineSection_le_of_diam`, `volume_le_mul_volume_orthogonal_ball_of_width`,
  `volume_le_mul_volume_orthogonal_closedBall_of_width`,
  `volume_real_le_mul_volume_real_ball_of_directional_width`,
  `volume_real_le_mul_volume_real_closedBall_of_directional_width`,
  `volume_real_div_ball_le_of_directional_width`,
  `volume_real_div_closedBall_le_of_directional_width`,
  `cond_volume_ball_real_le_of_directional_width`,
  `cond_volume_closedBall_real_le_of_directional_width`,
  `euclideanSpace_volume_real_div_ball_le_of_directional_width`,
  `euclideanSpace_cond_volume_ball_real_le_of_directional_width`,
  `measureReal_preimage_le_of_map_eq_cond_ball`,
  `measureReal_preimage_le_of_map_eq_cond_closedBall`.
- Remark: `thin_slab_real_witness`,
  `thin_slab_euclidean_one_witness`, `whole_ball_width_sharpness_witness`.
-/

public section
noncomputable section

open MeasureTheory Metric Module Real Set
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

namespace MeasureTheory

/-! ### Part 1: Elementary Gautschi / Gamma Ratio Inequality -/

/-- For every natural number $d \ge 1$, $(\Gamma(d/2 + 1) / \Gamma((d + 1)/2))^2 \le d$. -/
theorem gamma_ratio_sq_le {d : ℕ} (hd : 1 ≤ d) :
    (Real.Gamma ((d : ℝ) / 2 + 1) / Real.Gamma (((d : ℝ) + 1) / 2)) ^ 2 ≤ d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    match d with
    | 0 => omega
    | 1 =>
      rw [Nat.cast_one, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Real.Gamma_one, div_one,
        Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq, mul_pow,
        Real.sq_sqrt pi_pos.le]; linarith [Real.pi_lt_four]
    | 2 =>
      have h2 : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
        rw [show (2 : ℝ) / 2 + 1 = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero,
          Real.Gamma_one, mul_one]
      rw [Nat.cast_ofNat, h2, show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq, div_pow, one_pow, mul_pow,
        Real.sq_sqrt pi_pos.le, div_le_iff₀ (by positivity)]
      linarith [Real.pi_gt_three]
    | k + 3 =>
      have hih := ih (k + 1) (by omega) (by omega)
      have hnum : Real.Gamma (((k + 3 : ℕ) : ℝ) / 2 + 1) =
          (((k + 1 : ℕ) : ℝ) / 2 + 1) * Real.Gamma (((k + 1 : ℕ) : ℝ) / 2 + 1) := by
        rw [show ((k + 3 : ℕ) : ℝ) / 2 + 1 = (((k + 1 : ℕ) : ℝ) / 2 + 1) + 1 by push_cast; ring,
          Real.Gamma_add_one (by positivity)]
      have hden : Real.Gamma ((((k + 3 : ℕ) : ℝ) + 1) / 2) =
          ((((k + 1 : ℕ) : ℝ) + 1) / 2) * Real.Gamma ((((k + 1 : ℕ) : ℝ) + 1) / 2) := by
        rw [show (((k + 3 : ℕ) : ℝ) + 1) / 2 = ((((k + 1 : ℕ) : ℝ) + 1) / 2) + 1 by
          push_cast; ring, Real.Gamma_add_one (by positivity)]
      rw [hnum, hden, mul_div_mul_comm, mul_pow,
        show (((k + 1 : ℕ) : ℝ) / 2 + 1) / ((((k + 1 : ℕ) : ℝ) + 1) / 2) =
          ((k : ℝ) + 3) / ((k : ℝ) + 2) by push_cast; field_simp; ring]
      refine le_trans (mul_le_mul_of_nonneg_left hih (sq_nonneg _)) ?_
      rw [div_pow, mul_comm, ← mul_div_assoc,
        div_le_iff₀ (sq_pos_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 2))]
      push_cast; nlinarith

/-- For every natural number $d \ge 1$, $\Gamma(d/2 + 1) / \Gamma((d + 1)/2) \le \sqrt{d}$. -/
theorem gamma_div_gamma_le_sqrt {d : ℕ} (hd : 1 ≤ d) :
    Real.Gamma ((d : ℝ) / 2 + 1) / Real.Gamma (((d : ℝ) + 1) / 2) ≤ Real.sqrt d :=
  Real.le_sqrt_of_sq_le (gamma_ratio_sq_le hd)

/-- Sharpness witness for `1 ≤ d` in `gamma_ratio_sq_le`: at $d = 0$, the squared ratio is
$1 / \pi > 0$. -/
theorem gamma_ratio_sq_zero_gt :
    0 < (Real.Gamma (((0 : ℕ) : ℝ) / 2 + 1) / Real.Gamma ((((0 : ℕ) : ℝ) + 1) / 2)) ^ 2 ∧
      (Real.Gamma (((0 : ℕ) : ℝ) / 2 + 1) / Real.Gamma ((((0 : ℕ) : ℝ) + 1) / 2)) ^ 2 =
        1 / Real.pi := by
  have h : (Real.Gamma (((0 : ℕ) : ℝ) / 2 + 1) / Real.Gamma ((((0 : ℕ) : ℝ) + 1) / 2)) ^ 2 =
      1 / Real.pi := by
    simp only [Nat.cast_zero, zero_div, zero_add, Real.Gamma_one, Real.Gamma_one_half_eq,
      div_pow, one_pow, Real.sq_sqrt pi_pos.le]
  exact ⟨h.symm ▸ one_div_pos.mpr pi_pos, h⟩

/-! ### Part 2: Hyperplane Ball-to-Ambient Ball Volume Ratio -/

private lemma nontrivial_of_norm_eq_one {E : Type*} [NormedAddCommGroup E] {e : E} (he : ‖e‖ = 1) :
    Nontrivial E := ⟨⟨0, e, fun h ↦ by simp [← h] at he⟩⟩

private lemma finrank_orthogonal_span_add_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {e : E} (he : ‖e‖ = 1) :
    Module.finrank ℝ (ℝ ∙ e)ᗮ + 1 = Module.finrank ℝ E := by
  have hspan : Module.finrank ℝ (ℝ ∙ e) = 1 :=
    finrank_span_singleton (K := ℝ) (V := E) fun h ↦ by simp [h] at he
  have horth := (ℝ ∙ e).finrank_add_finrank_orthogonal; omega

private lemma norm_le_norm_add_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : E} (he : ‖e‖ = 1) (y : (ℝ ∙ e)ᗮ) (t : ℝ) : ‖y‖ ≤ ‖(y : E) + t • e‖ :=
  (sq_le_sq₀ (norm_nonneg y) (norm_nonneg _)).mp <| by
    rw [TauCeti.norm_add_smul_sq e he y t]; exact le_add_of_nonneg_right (sq_nonneg t)

section InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
private lemma volume_real_ball_formula (x : E) {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.ball x r) = r ^ (Module.finrank ℝ E) *
      (√π ^ (Module.finrank ℝ E) / Real.Gamma ((Module.finrank ℝ E : ℝ) / 2 + 1)) := by
  rcases subsingleton_or_nontrivial E with hV | hV
  · simp [measureReal_def, TauCeti.volume_eq_one_of_subsingleton ⟨x, mem_ball_self hr⟩,
      finrank_zero_of_subsingleton]
  · rw [measureReal_def, InnerProductSpace.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal (by positivity)]

private lemma volume_real_closedBall_eq_ball (x : E) {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.closedBall x r) = volume.real (Metric.ball x r) := by
  rcases subsingleton_or_nontrivial E with hV | hV
  · simp [measureReal_def, TauCeti.volume_eq_one_of_subsingleton ⟨x, mem_closedBall_self hr.le⟩,
      TauCeti.volume_eq_one_of_subsingleton ⟨x, mem_ball_self hr⟩]
  · rw [measureReal_def, measureReal_def, Measure.addHaar_closedBall_eq_addHaar_ball]

private lemma volume_real_ball_pos {e : E} (he : ‖e‖ = 1) (x₀ : E) {r : ℝ} (hr : 0 < r) :
    0 < volume.real (Metric.ball x₀ r) := by
  have : Nontrivial E := nontrivial_of_norm_eq_one he
  exact ENNReal.toReal_pos (measure_ball_pos volume x₀ hr).ne' measure_ball_lt_top.ne

section Ratio
variable {e : E} (he : ‖e‖ = 1) {r : ℝ} (hr : 0 < r)
include he hr

/-- Exact ratio between `Metric.ball (0 : (ℝ ∙ e)ᗮ) r` and `Metric.ball (0 : E) r`. -/
theorem volume_real_orthogonal_ball_div_volume_real_ball :
    volume.real (Metric.ball (0 : (ℝ ∙ e)ᗮ) r) / volume.real (Metric.ball (0 : E) r) =
      (Real.Gamma ((Module.finrank ℝ E : ℝ) / 2 + 1) /
        Real.Gamma (((Module.finrank ℝ E : ℝ) + 1) / 2)) / (r * Real.sqrt Real.pi) := by
  rw [volume_real_ball_formula (0 : (ℝ ∙ e)ᗮ) hr, volume_real_ball_formula (0 : E) hr]
  set k := Module.finrank ℝ (ℝ ∙ e)ᗮ
  rw [(finrank_orthogonal_span_add_one he).symm]
  have hG1 : 0 < Real.Gamma ((k : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hG2 : 0 < Real.Gamma (((k + 1 : ℕ) : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hsqpi : 0 < √π := Real.sqrt_pos.mpr pi_pos
  rw [show (((k + 1 : ℕ) : ℝ) + 1) / 2 = (k : ℝ) / 2 + 1 by push_cast; ring,
    pow_succ r k, pow_succ (√π) k]; field_simp

/-- Hyperplane-to-ambient open ball volume ratio bound $\sqrt{d} / (r \sqrt{\pi})$. -/
theorem volume_real_orthogonal_ball_div_volume_real_ball_le :
    volume.real (Metric.ball (0 : (ℝ ∙ e)ᗮ) r) / volume.real (Metric.ball (0 : E) r) ≤
      Real.sqrt (Module.finrank ℝ E : ℝ) / (r * Real.sqrt Real.pi) := by
  have hd : 1 ≤ Module.finrank ℝ E := by have := finrank_orthogonal_span_add_one he; omega
  rw [volume_real_orthogonal_ball_div_volume_real_ball he hr]
  exact div_le_div_of_nonneg_right (gamma_div_gamma_le_sqrt hd) (by positivity)

/-- Exact ratio between `Metric.closedBall (0 : (ℝ ∙ e)ᗮ) r` and `Metric.closedBall (0 : E) r`. -/
theorem volume_real_orthogonal_closedBall_div_volume_real_closedBall :
    volume.real (Metric.closedBall (0 : (ℝ ∙ e)ᗮ) r) / volume.real (Metric.closedBall (0 : E) r) =
      (Real.Gamma ((Module.finrank ℝ E : ℝ) / 2 + 1) /
        Real.Gamma (((Module.finrank ℝ E : ℝ) + 1) / 2)) / (r * Real.sqrt Real.pi) := by
  rw [volume_real_closedBall_eq_ball (0 : (ℝ ∙ e)ᗮ) hr, volume_real_closedBall_eq_ball (0 : E) hr]
  exact volume_real_orthogonal_ball_div_volume_real_ball he hr

/-- Hyperplane-to-ambient closed ball volume ratio bound $\sqrt{d} / (r \sqrt{\pi})$. -/
theorem volume_real_orthogonal_closedBall_div_volume_real_closedBall_le :
    volume.real (Metric.closedBall (0 : (ℝ ∙ e)ᗮ) r) / volume.real (Metric.closedBall (0 : E) r) ≤
      Real.sqrt (Module.finrank ℝ E : ℝ) / (r * Real.sqrt Real.pi) := by
  rw [volume_real_closedBall_eq_ball (0 : (ℝ ∙ e)ᗮ) hr, volume_real_closedBall_eq_ball (0 : E) hr]
  exact volume_real_orthogonal_ball_div_volume_real_ball_le he hr
end Ratio
end InnerProductSpace

/-! ### Part 3: Directional Width Volume Bounds -/

/-- Equivalence between difference-based and line-section-based directional width conditions. -/
theorem forall_sub_eq_smul_iff_lineSection_abs_sub_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    (e : E) (S : Set E) (w : ℝ) :
    (∀ x₁ ∈ S, ∀ x₂ ∈ S, ∀ t : ℝ, x₂ - x₁ = t • e → |t| ≤ w) ↔
      (∀ y : E, ∀ t₁ t₂ : ℝ, y + t₁ • e ∈ S → y + t₂ • e ∈ S → |t₂ - t₁| ≤ w) :=
  ⟨fun h y t₁ t₂ h₁ h₂ ↦ h _ h₁ _ h₂ (t₂ - t₁) (by rw [sub_smul]; abel),
    fun h x₁ hx₁ x₂ hx₂ t ht ↦ by
      simpa using h x₁ 0 t (by simpa using hx₁) (by rwa [show x₁ + t • e = x₂ by rw [← ht]; abel])⟩

/-- Any subset $T \subseteq \mathbb{R}$ of pairwise diameter at most $w$ has outer measure at most
`ENNReal.ofReal w`. -/
theorem volume_le_of_forall_abs_sub_le {T : Set ℝ} {w : ℝ}
    (hT : ∀ t₁ ∈ T, ∀ t₂ ∈ T, |t₂ - t₁| ≤ w) : volume T ≤ ENNReal.ofReal w := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · simp
  · have hA : BddAbove T := ⟨t₀ + w, fun t ht ↦ by linarith [(abs_le.mp (hT t₀ ht₀ t ht)).2]⟩
    have hB : BddBelow T := ⟨t₀ - w, fun t ht ↦ by linarith [(abs_le.mp (hT t₀ ht₀ t ht)).1]⟩
    have hsub : T ⊆ Set.Icc (sInf T) (sSup T) := fun t ht ↦ ⟨csInf_le hB ht, le_csSup hA ht⟩
    have hlen : sSup T - sInf T ≤ w := by
      rw [sub_le_iff_le_add']
      refine csSup_le ⟨t₀, ht₀⟩ fun t₂ ht₂ ↦ (sub_le_iff_le_add.mp ?_)
      exact le_csInf ⟨t₀, ht₀⟩ fun t₁ ht₁ ↦ by linarith [(abs_le.mp (hT t₁ ht₁ t₂ ht₂)).2]
    exact (measure_mono hsub).trans (Real.volume_Icc.le.trans (ENNReal.ofReal_le_ofReal hlen))

/-- Every parallel line section $\{t \in \mathbb{R} \mid y + t e \in S\}$ of a set $S$ with
directional width at most $w$ along $e$ has measure at most `ENNReal.ofReal w` (not $2w$). -/
theorem volume_lineSection_le_of_diam {E : Type*} [AddCommGroup E] [Module ℝ E]
    {e : E} {S : Set E} {w : ℝ}
    (hw_diam : ∀ x₁ ∈ S, ∀ x₂ ∈ S, ∀ t : ℝ, x₂ - x₁ = t • e → |t| ≤ w) (y : E) :
    volume {t : ℝ | y + t • e ∈ S} ≤ ENNReal.ofReal w :=
  volume_le_of_forall_abs_sub_le fun t₁ ht₁ t₂ ht₂ ↦
    (forall_sub_eq_smul_iff_lineSection_abs_sub_le e S w).mp hw_diam y t₁ t₂ ht₁ ht₂

section DirectionalWidthBounds
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma volume_le_mul_of_mem_section_subset {e : E} (he : ‖e‖ = 1) (x₀ : E) {w : ℝ}
    {S : Set E} {B : Set (ℝ ∙ e)ᗮ} (hB : MeasurableSet B) (hS : NullMeasurableSet S volume)
    (hw_diam : ∀ x₁ ∈ S, ∀ x₂ ∈ S, ∀ t : ℝ, x₂ - x₁ = t • e → |t| ≤ w)
    (hproj : ∀ (y : (ℝ ∙ e)ᗮ) (t : ℝ), x₀ + ((y : E) + t • e) ∈ S → y ∈ B) :
    volume S ≤ ENNReal.ofReal w * volume B := by
  let S' : Set E := (fun x ↦ x + x₀) ⁻¹' S
  have hS'_m : NullMeasurableSet S' volume :=
    hS.preimage (measurePreserving_add_right volume x₀).quasiMeasurePreserving
  have hS'_d : ∀ x₁ ∈ S', ∀ x₂ ∈ S', ∀ t : ℝ, x₂ - x₁ = t • e → |t| ≤ w := fun x₁ hx₁ x₂ hx₂
    t ht ↦ hw_diam (x₁ + x₀) hx₁ (x₂ + x₀) hx₂ t (by simpa [add_sub_add_right_eq_sub] using ht)
  rw [← measure_preimage_add_right volume x₀ S,
    TauCeti.volume_eq_lintegral_volume_lineSection e he hS'_m, ← lintegral_indicator_const hB]
  refine lintegral_mono fun y ↦ ?_
  by_cases hy : y ∈ B
  · rw [Set.indicator_of_mem hy]; exact volume_lineSection_le_of_diam hS'_d (y : E)
  · rw [Set.indicator_of_notMem hy,
      show {t : ℝ | (y : E) + t • e ∈ S'} = ∅ from by
        ext t; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun ht ↦ hy (hproj y t (by simpa [S', add_comm] using ht)), measure_empty]

private lemma cond_real_eq_div {B S : Set E} (hB_meas : MeasurableSet B) :
    (volume[|B]).real S = volume.real (B ∩ S) / volume.real B := by
  rw [measureReal_def, ProbabilityTheory.cond_apply hB_meas, ENNReal.toReal_mul,
    ENNReal.toReal_inv, div_eq_inv_mul, measureReal_def, measureReal_def]

private lemma measureReal_preimage_eq_cond_real {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → E} {B S : Set E} (hY_meas : AEMeasurable Y μ) (hY_law : μ.map Y = volume[|B])
    (hS : NullMeasurableSet S volume) : μ.real (Y ⁻¹' S) = (volume[|B]).real S := by
  have hS_cond : NullMeasurableSet S (μ.map Y) :=
    hY_law ▸ hS.mono_ac ((Measure.restrict_le_self.absolutelyContinuous).smul_left _)
  rw [measureReal_def, measureReal_def, ← hY_law, Measure.map_apply₀ hY_meas hS_cond]

section WidthCore
variable {e x₀ : E} {r w : ℝ} {S : Set E} (he : ‖e‖ = 1) (hS : NullMeasurableSet S volume)
  (hw_diam : ∀ x₁ ∈ S, ∀ x₂ ∈ S, ∀ t : ℝ, x₂ - x₁ = t • e → |t| ≤ w)
include he hS hw_diam

/-- Extended-real Cavalieri bound for an open ball $B(x_0, r)$. -/
theorem volume_le_mul_volume_orthogonal_ball_of_width (hSub : S ⊆ Metric.ball x₀ r) :
    volume S ≤ ENNReal.ofReal w * volume (Metric.ball (0 : (ℝ ∙ e)ᗮ) r) := by
  refine volume_le_mul_of_mem_section_subset he x₀ measurableSet_ball hS hw_diam fun y t ht ↦ ?_
  have hmem := hSub ht; rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left] at hmem
  exact mem_ball_zero_iff.mpr (lt_of_le_of_lt (norm_le_norm_add_smul he y t) hmem)

/-- Extended-real Cavalieri bound for a closed ball $\overline{B}(x_0, r)$. -/
theorem volume_le_mul_volume_orthogonal_closedBall_of_width (hSub : S ⊆ Metric.closedBall x₀ r) :
    volume S ≤ ENNReal.ofReal w * volume (Metric.closedBall (0 : (ℝ ∙ e)ᗮ) r) := by
  refine volume_le_mul_of_mem_section_subset he x₀ measurableSet_closedBall hS hw_diam
    fun y t ht ↦ ?_
  have hmem := hSub ht; rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left] at hmem
  exact mem_closedBall_zero_iff.mpr (le_trans (norm_le_norm_add_smul he y t) hmem)

section RealBounds
variable (hr : 0 < r) (hw : 0 ≤ w)
include hr hw

/-- Real-valued directional width bound relative to $\mathrm{vol}(\overline{B}(x_0, r))$. -/
theorem volume_real_le_mul_volume_real_closedBall_of_directional_width
    (hSub : S ⊆ Metric.closedBall x₀ r) :
    volume.real S ≤ (w * Real.sqrt (Module.finrank ℝ E : ℝ) / (r * Real.sqrt Real.pi)) *
        volume.real (Metric.closedBall x₀ r) := by
  have h1 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne)
    (volume_le_mul_volume_orthogonal_closedBall_of_width he hS hw_diam hSub)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hw] at h1
  have hpos : 0 < volume.real (Metric.closedBall (0 : E) r) := by
    rw [volume_real_closedBall_eq_ball (0 : E) hr]; exact volume_real_ball_pos he 0 hr
  have hratio := (div_le_iff₀ hpos).mp
    (volume_real_orthogonal_closedBall_div_volume_real_closedBall_le he hr)
  rw [show volume.real (Metric.closedBall x₀ r) = volume.real (Metric.closedBall (0 : E) r) by
    simp [measureReal_def, Measure.addHaar_closedBall_center]]
  calc volume.real S ≤ w * volume.real (Metric.closedBall (0 : (ℝ ∙ e)ᗮ) r) := h1
    _ ≤ w * ((Real.sqrt (Module.finrank ℝ E : ℝ) / (r * Real.sqrt Real.pi)) *
          volume.real (Metric.closedBall (0 : E) r)) := mul_le_mul_of_nonneg_left hratio hw
    _ = _ := by ring

/-- Real-valued directional width bound relative to $\mathrm{vol}(B(x_0, r))$. -/
theorem volume_real_le_mul_volume_real_ball_of_directional_width (hSub : S ⊆ Metric.ball x₀ r) :
    volume.real S ≤ (w * Real.sqrt (Module.finrank ℝ E : ℝ) / (r * Real.sqrt Real.pi)) *
        volume.real (Metric.ball x₀ r) := by
  rw [← volume_real_closedBall_eq_ball x₀ hr]
  exact volume_real_le_mul_volume_real_closedBall_of_directional_width he hS hw_diam hr hw
    (hSub.trans Metric.ball_subset_closedBall)

/-- Relative volume ratio bound for $S \subseteq B(x_0, r)$ of directional width at most $w$. -/
theorem volume_real_div_ball_le_of_directional_width (hSub : S ⊆ Metric.ball x₀ r) :
    volume.real S / volume.real (Metric.ball x₀ r) ≤
      w * Real.sqrt (Module.finrank ℝ E : ℝ) / (r * Real.sqrt Real.pi) :=
  (div_le_iff₀ (volume_real_ball_pos he x₀ hr)).mpr
    (volume_real_le_mul_volume_real_ball_of_directional_width he hS hw_diam hr hw hSub)

/-- Relative volume ratio bound for $S \subseteq \overline{B}(x_0, r)$. -/
theorem volume_real_div_closedBall_le_of_directional_width (hSub : S ⊆ Metric.closedBall x₀ r) :
    volume.real S / volume.real (Metric.closedBall x₀ r) ≤
      w * Real.sqrt (Module.finrank ℝ E : ℝ) / (r * Real.sqrt Real.pi) :=
  (div_le_iff₀ (by
    rw [volume_real_closedBall_eq_ball x₀ hr]; exact volume_real_ball_pos he x₀ hr)).mpr
    (volume_real_le_mul_volume_real_closedBall_of_directional_width he hS hw_diam hr hw hSub)

/-- Conditional-measure bound on `volume[|Metric.ball x₀ r]` without $S \subseteq B(x_0, r)$. -/
theorem cond_volume_ball_real_le_of_directional_width :
    (volume[|Metric.ball x₀ r]).real S ≤
      w * Real.sqrt (Module.finrank ℝ E : ℝ) / (r * Real.sqrt Real.pi) := by
  rw [cond_real_eq_div measurableSet_ball]
  exact volume_real_div_ball_le_of_directional_width he
    (measurableSet_ball.nullMeasurableSet.inter hS)
    (fun x₁ hx₁ x₂ hx₂ t ht ↦ hw_diam x₁ hx₁.2 x₂ hx₂.2 t ht) hr hw Set.inter_subset_left

/-- Conditional-measure bound on `volume[|Metric.closedBall x₀ r]` without
$S \subseteq \overline{B}(x_0, r)$. -/
theorem cond_volume_closedBall_real_le_of_directional_width :
    (volume[|Metric.closedBall x₀ r]).real S ≤
      w * Real.sqrt (Module.finrank ℝ E : ℝ) / (r * Real.sqrt Real.pi) := by
  rw [cond_real_eq_div measurableSet_closedBall]
  exact volume_real_div_closedBall_le_of_directional_width he
    (measurableSet_closedBall.nullMeasurableSet.inter hS)
    (fun x₁ hx₁ x₂ hx₂ t ht ↦ hw_diam x₁ hx₁.2 x₂ hx₂.2 t ht) hr hw Set.inter_subset_left

/-- Pullback directional width bound when `μ.map Y = volume[|Metric.ball x₀ r]`. -/
theorem measureReal_preimage_le_of_map_eq_cond_ball {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → E} (hY_meas : AEMeasurable Y μ) (hY_law : μ.map Y = volume[|Metric.ball x₀ r]) :
    μ.real (Y ⁻¹' S) ≤ w * Real.sqrt (Module.finrank ℝ E : ℝ) / (r * Real.sqrt Real.pi) := by
  rw [measureReal_preimage_eq_cond_real hY_meas hY_law hS]
  exact cond_volume_ball_real_le_of_directional_width he hS hw_diam hr hw

/-- Pullback directional width bound when `μ.map Y = volume[|Metric.closedBall x₀ r]`. -/
theorem measureReal_preimage_le_of_map_eq_cond_closedBall {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : Ω → E} (hY_meas : AEMeasurable Y μ)
    (hY_law : μ.map Y = volume[|Metric.closedBall x₀ r]) :
    μ.real (Y ⁻¹' S) ≤ w * Real.sqrt (Module.finrank ℝ E : ℝ) / (r * Real.sqrt Real.pi) := by
  rw [measureReal_preimage_eq_cond_real hY_meas hY_law hS]
  exact cond_volume_closedBall_real_le_of_directional_width he hS hw_diam hr hw

end RealBounds
end WidthCore
end DirectionalWidthBounds

/-- Specialization of `volume_real_div_ball_le_of_directional_width` to
`EuclideanSpace ℝ (Fin d)`. -/
theorem euclideanSpace_volume_real_div_ball_le_of_directional_width {d : ℕ}
    {e x₀ : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1) {r w : ℝ} (hr : 0 < r) (hw : 0 ≤ w)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : NullMeasurableSet S volume)
    (hSub : S ⊆ Metric.ball x₀ r)
    (hw_diam : ∀ x₁ ∈ S, ∀ x₂ ∈ S, ∀ t : ℝ, x₂ - x₁ = t • e → |t| ≤ w) :
    volume.real S / volume.real (Metric.ball x₀ r) ≤
      w * Real.sqrt (d : ℝ) / (r * Real.sqrt Real.pi) := by
  simpa [finrank_euclideanSpace_fin] using
    volume_real_div_ball_le_of_directional_width he hS hw_diam hr hw hSub

/-- Specialization of `cond_volume_ball_real_le_of_directional_width` to
`EuclideanSpace ℝ (Fin d)`. -/
theorem euclideanSpace_cond_volume_ball_real_le_of_directional_width {d : ℕ}
    {e x₀ : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1) {r w : ℝ} (hr : 0 < r) (hw : 0 ≤ w)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : NullMeasurableSet S volume)
    (hw_diam : ∀ x₁ ∈ S, ∀ x₂ ∈ S, ∀ t : ℝ, x₂ - x₁ = t • e → |t| ≤ w) :
    (volume[|Metric.ball x₀ r]).real S ≤ w * Real.sqrt (d : ℝ) / (r * Real.sqrt Real.pi) := by
  simpa [finrank_euclideanSpace_fin] using
    cond_volume_ball_real_le_of_directional_width he hS hw_diam hr hw

/-! ### Part 4: Positive, Exact, and Sharpness Witnesses -/

private lemma quarter_lt_inv_two_sqrt_pi :
    (1 / 4 : ℝ) < (1 / 2 : ℝ) * Real.sqrt (1 : ℝ) / (1 * Real.sqrt Real.pi) := by
  rw [Real.sqrt_one, mul_one, one_mul, div_div]
  refine one_div_lt_one_div_of_lt (by positivity) ?_
  have : Real.sqrt Real.pi < 2 := by rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_four]
  linarith

/-- Non-vacuity and exactness witness on `ℝ`: `Set.Icc (0 : ℝ) (1 / 2)` inside `ball 0 1` has
width `1 / 2`, exact conditional measure `1 / 4`, strictly below `1 / (2 * √π)`. -/
theorem thin_slab_real_witness :
    let S : Set ℝ := Set.Icc 0 (1 / 2)
    NullMeasurableSet S volume ∧ S ⊆ Metric.ball (0 : ℝ) 1 ∧
      (∀ x₁ ∈ S, ∀ x₂ ∈ S, ∀ t : ℝ, x₂ - x₁ = t • (1 : ℝ) → |t| ≤ 1 / 2) ∧
      (volume[|Metric.ball (0 : ℝ) 1]).real S = 1 / 4 ∧
      (volume[|Metric.ball (0 : ℝ) 1]).real S <
        (1 / 2 : ℝ) * Real.sqrt (1 : ℝ) / (1 * Real.sqrt Real.pi) := by
  dsimp only
  have hSub : Set.Icc (0 : ℝ) (1 / 2) ⊆ Metric.ball (0 : ℝ) 1 := fun x hx ↦ by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]; constructor <;> linarith [hx.1, hx.2]
  have hcond : (volume[|Metric.ball (0 : ℝ) 1]).real (Set.Icc (0 : ℝ) (1 / 2)) = 1 / 4 := by
    rw [cond_real_eq_div measurableSet_ball, Set.inter_eq_right.mpr hSub, measureReal_def,
      measureReal_def, Real.volume_Icc, Real.volume_ball]; norm_num [ENNReal.toReal_ofReal]
  exact ⟨measurableSet_Icc.nullMeasurableSet, hSub, fun x₁ hx₁ x₂ hx₂ t ht ↦ by
    rw [smul_eq_mul, mul_one] at ht; rw [← ht, abs_le]
    constructor <;> linarith [hx₁.1, hx₁.2, hx₂.1, hx₂.2],
    hcond, hcond.symm ▸ quarter_lt_inv_two_sqrt_pi⟩

/-- Non-vacuity and exactness witness on `EuclideanSpace ℝ (Fin 1)`: the slab
`{x | 0 ≤ x 0 ∧ x 0 ≤ 1 / 2}` inside `Metric.ball 0 1` along `EuclideanSpace.single 0 1` has
exact relative and conditional measure `1 / 4`, strictly below `1 / (2 * √π)`. -/
theorem thin_slab_euclidean_one_witness :
    let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1 / 2}
    ‖e‖ = 1 ∧ NullMeasurableSet S volume ∧ S ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ∧
      (∀ x₁ ∈ S, ∀ x₂ ∈ S, ∀ t : ℝ, x₂ - x₁ = t • e → |t| ≤ 1 / 2) ∧
      volume.real S / volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) = 1 / 4 ∧
      (volume[|Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1]).real S = 1 / 4 ∧
      (volume[|Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1]).real S <
        (1 / 2 : ℝ) * Real.sqrt (1 : ℝ) / (1 * Real.sqrt Real.pi) := by
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1 / 2}
  let φ : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
    { toFun := fun x ↦ x 0, invFun := fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
      left_inv := fun x ↦ by ext i; fin_cases i; rfl
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      norm_map' := fun x ↦ by
        change ‖x 0‖ = ‖x‖; rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
          Real.sqrt_sq_eq_abs, abs_abs] }
  have hφe : φ (EuclideanSpace.single 0 1) = 1 := by
    change (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1; simp
  have hSub : S ⊆ Metric.ball 0 1 := fun x hx ↦ by
    rw [mem_ball_zero_iff, ← φ.norm_map]; change |x 0| < 1; rw [abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  have hS : volume.real S = 1 / 2 := by
    rw [measureReal_def, show S = φ ⁻¹' Set.Icc (0 : ℝ) (1 / 2) from rfl,
      φ.measurePreserving.measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc]
    norm_num [ENNReal.toReal_ofReal]
  have hB : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) = 2 := by
    rw [measureReal_def, show Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 =
      φ ⁻¹' Metric.ball (0 : ℝ) 1 from by ext x; simp only [mem_ball_zero_iff, mem_preimage,
        φ.norm_map],
      φ.measurePreserving.measure_preimage measurableSet_ball.nullMeasurableSet, Real.volume_ball]
    norm_num [ENNReal.toReal_ofReal]
  have hratio : volume.real S / volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) =
      1 / 4 := by rw [hS, hB]; norm_num
  have hcond : (volume[|Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1]).real S = 1 / 4 := by
    rw [cond_real_eq_div measurableSet_ball, Set.inter_eq_right.mpr hSub, hratio]
  refine ⟨by rw [← φ.norm_map, hφe, norm_one],
    (measurableSet_Icc.preimage φ.continuous.measurable).nullMeasurableSet, hSub,
    fun x₁ hx₁ x₂ hx₂ t ht ↦ ?_, hratio, hcond, hcond.symm ▸ quarter_lt_inv_two_sqrt_pi⟩
  have h0 : φ x₂ - φ x₁ = t := by simpa [map_sub, map_smul, hφe] using congrArg φ ht
  change x₂ 0 - x₁ 0 = t at h0; rw [← h0, abs_le]
  constructor <;> linarith [hx₁.1, hx₁.2, hx₂.1, hx₂.2]

/-- Sharpness witness for the whole open ball $B(x_0, r)$ along any unit vector $e$: exact
directional width $2r$, conditional measure $1$, and at $w = 2r$ the upper bound strictly exceeds
$1$ in every dimension $d \ge 1$ (so $w < 2r$ is needed for a nontrivial bound $< 1$). -/
theorem whole_ball_width_sharpness_witness {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {e : E} (he : ‖e‖ = 1) (x₀ : E) {r : ℝ} (hr : 0 < r) :
    (∀ x₁ ∈ Metric.ball x₀ r, ∀ x₂ ∈ Metric.ball x₀ r, ∀ t : ℝ, x₂ - x₁ = t • e → |t| ≤ 2 * r) ∧
      (∀ w : ℝ, w < 2 * r →
        ∃ x₁ ∈ Metric.ball x₀ r, ∃ x₂ ∈ Metric.ball x₀ r, ∃ t : ℝ, x₂ - x₁ = t • e ∧ w < |t|) ∧
      (volume[|Metric.ball x₀ r]).real (Metric.ball x₀ r) = 1 ∧
      1 < (2 * r) * Real.sqrt (Module.finrank ℝ E : ℝ) / (r * Real.sqrt Real.pi) := by
  have : Nontrivial E := nontrivial_of_norm_eq_one he
  refine ⟨fun x₁ hx₁ x₂ hx₂ t ht ↦ ?_, fun w hw ↦ ?_, ?_, ?_⟩
  · have htri := dist_triangle x₂ x₀ x₁; rw [dist_comm x₂ x₀] at htri
    rw [Metric.mem_ball, dist_comm] at hx₁ hx₂
    rw [show |t| = dist x₂ x₁ by rw [dist_eq_norm, ht, norm_smul, Real.norm_eq_abs, he, mul_one]]
    linarith
  · set s : ℝ := max (r / 2) ((w + 2 * r) / 4)
    have hs_pos : 0 < s := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hs_lt : s < r := max_lt (by linarith) (by linarith)
    refine ⟨x₀ - s • e, ?_, x₀ + s • e, ?_, 2 * s, by rw [two_mul, add_smul]; abel, ?_⟩
    · simp [Metric.mem_ball, norm_smul, abs_of_pos hs_pos, he, hs_lt]
    · simp [Metric.mem_ball, norm_smul, abs_of_pos hs_pos, he, hs_lt]
    · rw [abs_of_pos (by linarith)]; linarith [le_max_right (r / 2) ((w + 2 * r) / 4)]
  · rw [measureReal_def, ProbabilityTheory.cond_apply_self
      (measure_ball_pos volume x₀ hr).ne' measure_ball_lt_top.ne, ENNReal.toReal_one]
  · have hd : 1 ≤ Module.finrank ℝ E := by have := finrank_orthogonal_span_add_one he; omega
    have hsqd : (1 : ℝ) ≤ Real.sqrt (Module.finrank ℝ E : ℝ) :=
      Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hd)
    have hsqrt_pi : Real.sqrt Real.pi < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_four]
    rw [one_lt_div (by positivity)]; nlinarith

end MeasureTheory

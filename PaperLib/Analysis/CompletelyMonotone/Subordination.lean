module

public import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.LevyKhintchine.Basic
public import TauCeti.Analysis.CompletelyMonotone.Composition
public import TauCeti.Analysis.Semigroups.ExponentialShift
public import TauCeti.Analysis.Semigroups.Identity

import PaperLib.Analysis.CompletelyMonotone.PostWidder
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.CompletelyMonotone.Bernstein.LevyKhintchine.Representation
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Power
import TauCeti.Analysis.Semigroups.Orbit.Algebra
import TauCeti.Analysis.SpecialFunctions.Exp.Limits

/-!
# Bochner Subordination of Contraction Semigroups and Phillips' Generator Theorem

This module develops vector-valued Laplace continuity for finite Borel measures on `[0, ∞)`, the
sub-Markovian subordinator convolution semigroup `(η_t^f)_{t ≥ 0}` of a Bernstein function `f`,
Bochner subordination `(S_t^f)_{t ≥ 0}` of strongly continuous contraction semigroups on real
Banach spaces with iterated functoriality `(S^f)^g = S^{g ∘ f}`, and Phillips' integral formula for
the infinitesimal generator of `S^f` on the generator domain `D(A)` of `S`.

## Main declarations
- `TauCeti.tendsto_integral_of_tendsto_laplaceTransform_natCast` and its `ℝ≥0 →ᵇ X` form.
- `TauCeti.subordinatorMeasure` and the `TauCeti.IsBernsteinFunction` subordinator semigroup API.
- `TauCeti.Semigroups.ContractionSemigroup.subordinateOp`, `subordinate`, `subordinate_id`,
  `subordinate_subordinate`, and `exists_subordinate_ne_self`.
- `TauCeti.Semigroups.ContractionSemigroup.integrable_orbit_sub_of_isBernsteinLevyMeasure`,
  `mem_subordinate_domain`, `subordinate_domain_ge`, and `generator_subordinate`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology unitInterval

namespace TauCeti

/-! ### Vector-valued Laplace continuity on `[0, ∞)` -/

section VectorLaplaceHelpers
private noncomputable def expNegUnitInterval (u : ℝ≥0) : I :=
  ⟨Real.exp (-(u : ℝ)), ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr u.coe_nonneg)⟩⟩

private lemma coe_expNegUnitInterval (u : ℝ≥0) : (expNegUnitInterval u : ℝ) = Real.exp (-u) := rfl

private lemma continuous_expNegUnitInterval : Continuous expNegUnitInterval :=
  Continuous.subtype_mk (by fun_prop) _

private def bernsteinExpCoeff (m j r : ℕ) : ℝ := m.choose j * ((-1) ^ r * (m - j).choose r)

private lemma bernstein_expNegUnitInterval_eq_sum (m : ℕ) (j : Fin (m + 1)) (u : ℝ≥0) :
    bernstein m j (expNegUnitInterval u) = ∑ r ∈ Finset.range (m - (j : ℕ) + 1),
      bernsteinExpCoeff m j r * Real.exp (-((((j : ℕ) + r : ℕ) : ℝ) * (u : ℝ))) := by
  rw [bernstein_apply, coe_expNegUnitInterval,
    show 1 - Real.exp (-(u : ℝ)) = -Real.exp (-(u : ℝ)) + 1 by ring, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hexp : Real.exp (-(u : ℝ)) ^ (j : ℕ) * Real.exp (-(u : ℝ)) ^ r =
      Real.exp (-((((j : ℕ) + r : ℕ) : ℝ) * (u : ℝ))) := by
    rw [← pow_add, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [one_pow, mul_one, neg_eq_neg_one_mul (Real.exp _), mul_pow, ← hexp, bernsteinExpCoeff]; ring

private lemma integral_bernsteinApproximation_expNegUnitInterval {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (μ : Measure ℝ≥0)
    [IsFiniteMeasure μ] (m : ℕ) (F : C(I, Y)) :
    ∫ u : ℝ≥0, bernsteinApproximation m F (expNegUnitInterval u) ∂μ = ∑ j : Fin (m + 1),
      (∑ r ∈ Finset.range (m - (j : ℕ) + 1),
        bernsteinExpCoeff m j r * laplaceTransform μ (((j : ℕ) + r : ℕ) : ℝ)) •
        F (bernstein.z j) := by
  simp_rw [bernsteinApproximation.apply]; rw [integral_finsetSum Finset.univ]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_smul_const]; congr 1; simp_rw [bernstein_expNegUnitInterval_eq_sum]
    rw [integral_finsetSum _ fun _ _ ↦ (integrable_exp_neg_mul μ (Nat.cast_nonneg _)).const_mul _]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [integral_const_mul, ← laplaceTransform_apply]
  · exact fun j _ ↦ (integrable_const (‖bernstein m j‖ * ‖F (bernstein.z j)‖)).mono'
      (((bernstein m j).continuous.comp continuous_expNegUnitInterval).smul
        (continuous_const (y := F (bernstein.z j)))).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ (norm_smul _ _).trans_le
        (mul_le_mul_of_nonneg_right ((bernstein m j).norm_coe_le_norm _) (norm_nonneg _)))

private lemma integrable_comp_expNegUnitInterval {Y : Type*} [NormedAddCommGroup Y]
    (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (F : C(I, Y)) :
    Integrable (fun u : ℝ≥0 ↦ F (expNegUnitInterval u)) μ := (integrable_const ‖F‖).mono'
  (F.continuous.comp continuous_expNegUnitInterval).aestronglyMeasurable
  (Eventually.of_forall fun _ ↦ F.norm_coe_le_norm _)

private lemma dist_integral_comp_expNegUnitInterval_le {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (ρ : Measure ℝ≥0) [IsFiniteMeasure ρ] (F₁ F₂ : C(I, Y)) :
    dist (∫ u : ℝ≥0, F₁ (expNegUnitInterval u) ∂ρ) (∫ u : ℝ≥0, F₂ (expNegUnitInterval u) ∂ρ) ≤
      ρ.real univ * ‖F₁ - F₂‖ := by
  rw [dist_eq_norm, ← integral_sub (integrable_comp_expNegUnitInterval ρ F₁)
    (integrable_comp_expNegUnitInterval ρ F₂)]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae
    (integrable_comp_expNegUnitInterval ρ (F₁ - F₂)).norm (integrable_const _)
    (Eventually.of_forall fun _ ↦ (F₁ - F₂).norm_coe_le_norm _)).trans ?_)
  simp only [integral_const, smul_eq_mul, le_rfl]

private lemma tendsto_functional_comp_expNegUnitInterval {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] {ι : Type*} {l : Filter ι} {μ : Measure ℝ≥0}
    [IsFiniteMeasure μ] {Λ : ι → C(I, Y) → Y} {a : ι → ℕ → ℝ}
    (h_bern : ∀ i (m : ℕ) (F : C(I, Y)), Λ i (bernsteinApproximation m F) = ∑ j : Fin (m + 1),
      (∑ r ∈ Finset.range (m - (j : ℕ) + 1), bernsteinExpCoeff m j r * a i ((j : ℕ) + r)) •
        F (bernstein.z j))
    (h_dist : ∀ i (F₁ F₂ : C(I, Y)), dist (Λ i F₁) (Λ i F₂) ≤ a i 0 * ‖F₁ - F₂‖)
    (hlap : ∀ k : ℕ, Tendsto (fun i ↦ a i k) l (𝓝 (laplaceTransform μ (k : ℝ)))) (F : C(I, Y)) :
    Tendsto (fun i ↦ Λ i F) l (𝓝 (∫ u : ℝ≥0, F (expNegUnitInterval u) ∂μ)) := by
  rw [Metric.tendsto_nhds]; intro ε hε; let C : ℝ := μ.real univ + 1
  have hC_pos : 0 < C := by positivity
  have h0 : Tendsto (fun i ↦ a i 0) l (𝓝 (μ.real univ)) := by
    simpa only [Nat.cast_zero, laplaceTransform_zero] using hlap 0
  obtain ⟨m, hm⟩ := (Metric.tendsto_nhds.mp (bernsteinApproximation_uniform F) (ε / (3 * C))
    (div_pos hε (by positivity))).exists
  rw [dist_eq_norm] at hm; let B : C(I, Y) := bernsteinApproximation m F
  have hB_lim : Tendsto (fun i ↦ Λ i B) l (𝓝 (∫ u : ℝ≥0, B (expNegUnitInterval u) ∂μ)) := by
    simp_rw [B, h_bern, integral_bernsteinApproximation_expNegUnitInterval]
    exact tendsto_finsetSum _ fun _ _ ↦
      Tendsto.smul_const (tendsto_finsetSum _ fun _ _ ↦ (hlap _).const_mul _) _
  filter_upwards [h0.eventually (gt_mem_nhds (lt_add_one _ : μ.real univ < C)),
    Metric.tendsto_nhds.mp hB_lim (ε / 3) (by positivity)] with i hi_m hi_B
  have h1 : dist (Λ i F) (Λ i B) < ε / 3 := ((h_dist i F B).trans (by
    rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_right hi_m.le (norm_nonneg _))).trans_lt <|
      (mul_lt_mul_of_pos_left hm hC_pos).trans_eq (by field_simp)
  have h2 : dist (∫ u : ℝ≥0, B (expNegUnitInterval u) ∂μ)
      (∫ u : ℝ≥0, F (expNegUnitInterval u) ∂μ) < ε / 3 :=
    ((dist_integral_comp_expNegUnitInterval_le _ B F).trans
      (mul_le_mul_of_nonneg_right (lt_add_one _ : μ.real univ < C).le (norm_nonneg _))).trans_lt <|
        (mul_lt_mul_of_pos_left hm hC_pos).trans_eq (by field_simp)
  exact ((dist_triangle _ (Λ i B) _).trans (add_le_add le_rfl
    (dist_triangle _ (∫ u : ℝ≥0, B (expNegUnitInterval u) ∂μ) _))).trans_lt (by linarith)

private lemma exists_exp_tail_measureReal_lt (μ : Measure ℝ≥0) [IsFiniteMeasure μ] {η : ℝ}
    (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧ μ.real {u : ℝ≥0 | Real.exp (-(u : ℝ)) ≤ 2 * δ} < η := by
  let A : ℕ → Set ℝ≥0 := fun n ↦ {u : ℝ≥0 | Real.exp (-(u : ℝ)) ≤ (1 / 2 : ℝ) ^ (n + 1)}
  have hA_meas : ∀ n, NullMeasurableSet (A n) μ := fun _ ↦
    (isClosed_le (by fun_prop) continuous_const).measurableSet.nullMeasurableSet
  have hA_anti : Antitone A := fun _ _ hmn _ hu ↦ le_trans hu (pow_le_pow_of_le_one
    (a := (1 / 2 : ℝ)) (by positivity) (by norm_num) (Nat.add_le_add_right hmn 1))
  have hA_inter : ⋂ n : ℕ, A n = ∅ := by
    ext u; simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall, A,
      Set.mem_ofPred_eq, not_le]
    exact (((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)).eventually (gt_mem_nhds (Real.exp_pos (-(u : ℝ))))).exists
  have hlim_enn : Tendsto (fun n ↦ μ (A n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hA_inter, measure_empty] using
      tendsto_measure_iInter_atTop hA_meas hA_anti ⟨0, measure_ne_top μ _⟩
  have hlim_real : Tendsto (fun n ↦ μ.real (A n)) atTop (𝓝 0) := by
    simpa only [measureReal_def, ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim_enn
  obtain ⟨n, hn⟩ := (hlim_real.eventually (gt_mem_nhds hη)).exists
  exact ⟨(1 / 2 : ℝ) ^ (n + 2), by positivity, by
    simpa only [show 2 * (1 / 2 : ℝ) ^ (n + 2) = (1 / 2 : ℝ) ^ (n + 1) by ring, A] using hn⟩

private noncomputable def tailCutoff (δ : ℝ) : C(I, ℝ) where
  toFun y := min 1 (max 0 ((2 * δ - (y : ℝ)) / δ))
  continuous_toFun := by fun_prop

private lemma integral_tailCutoff_le_measureReal (μ : Measure ℝ≥0) [IsFiniteMeasure μ] {δ : ℝ}
    (hδ : 0 < δ) : ∫ u : ℝ≥0, tailCutoff δ (expNegUnitInterval u) ∂μ ≤
      μ.real {w : ℝ≥0 | Real.exp (-(w : ℝ)) ≤ 2 * δ} := by
  have hmeas_set : MeasurableSet {w : ℝ≥0 | Real.exp (-(w : ℝ)) ≤ 2 * δ} :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  rw [← integral_indicator_one hmeas_set]
  refine integral_mono (integrable_comp_expNegUnitInterval μ (tailCutoff δ))
    ((integrable_const (1 : ℝ)).indicator hmeas_set) fun u ↦ ?_
  by_cases hu : Real.exp (-(u : ℝ)) ≤ 2 * δ
  · rw [indicator_of_mem hu, Pi.one_apply]; exact min_le_left _ _
  · rw [indicator_of_notMem hu]; push Not at hu; refine le_of_eq ?_
    dsimp only [tailCutoff, ContinuousMap.coe_mk]
    rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by rw [coe_expNegUnitInterval]; linarith)
      hδ.le), min_eq_right zero_le_one]

private noncomputable def truncUnitIntervalMap {Y : Type*} [TopologicalSpace Y] {G : ℝ≥0 → Y}
    (hG : Continuous G) {δ : ℝ} (hδ : 0 < δ) : C(I, Y) where
  toFun y := G (Real.toNNReal (-Real.log (max (y : ℝ) δ)))
  continuous_toFun := hG.comp <| continuous_real_toNNReal.comp <| Continuous.neg <|
    Continuous.log (continuous_subtypeVal.max continuous_const) fun _ ↦
      ne_of_gt (lt_of_lt_of_le hδ (le_max_right _ _))

private lemma dist_integral_truncUnitIntervalMap_le {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (ρ : Measure ℝ≥0) [IsFiniteMeasure ρ] {G : ℝ≥0 → Y} (hG : Continuous G)
    {M : ℝ} (hM_pos : 0 < M) (hG_bdd : ∀ u, ‖G u‖ ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    dist (∫ u : ℝ≥0, G u ∂ρ) (∫ u : ℝ≥0, truncUnitIntervalMap hG hδ (expNegUnitInterval u) ∂ρ) ≤
      2 * M * ∫ u : ℝ≥0, tailCutoff δ (expNegUnitInterval u) ∂ρ := by
  have hintG : Integrable G ρ :=
    (integrable_const M).mono' hG.aestronglyMeasurable (Eventually.of_forall hG_bdd)
  have hintH := integrable_comp_expNegUnitInterval ρ (truncUnitIntervalMap hG hδ)
  have hintχ := integrable_comp_expNegUnitInterval ρ (tailCutoff δ)
  rw [dist_eq_norm, ← integral_sub hintG hintH, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae (hintG.sub hintH).norm
    (hintχ.const_mul _) (Eventually.of_forall fun u ↦ ?_))
  dsimp only; by_cases hu : δ ≤ Real.exp (-(u : ℝ))
  · have heq : truncUnitIntervalMap hG hδ (expNegUnitInterval u) = G u := by
      dsimp only [truncUnitIntervalMap, ContinuousMap.coe_mk, coe_expNegUnitInterval]
      rw [max_eq_left hu, Real.log_exp, neg_neg, Real.toNNReal_coe]
    rw [heq, sub_self, norm_zero]
    exact mul_nonneg (by positivity) (le_min zero_le_one (le_max_left _ _))
  · push Not at hu
    have h1 : 1 ≤ (2 * δ - (expNegUnitInterval u : ℝ)) / δ :=
      (le_div_iff₀ hδ).mpr (by rw [coe_expNegUnitInterval]; linarith)
    rw [show tailCutoff δ (expNegUnitInterval u) = 1 from
      min_eq_left (le_trans h1 (le_max_right _ _)), mul_one]
    exact ((norm_sub_le _ _).trans (add_le_add (hG_bdd u) (hG_bdd _))).trans_eq (by ring)

private lemma tendsto_functional_of_trunc {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ι : Type*} {l : Filter ι} {μ : Measure ℝ≥0} [IsFiniteMeasure μ] {I_vec : ι → (ℝ≥0 → Y) → Y}
    {I_cut : ι → ℝ → ℝ}
    (h_comp : ∀ F : C(I, Y), Tendsto (fun i ↦ I_vec i (fun u ↦ F (expNegUnitInterval u))) l
      (𝓝 (∫ u : ℝ≥0, F (expNegUnitInterval u) ∂μ)))
    (h_cut : ∀ {δ : ℝ}, 0 < δ → Tendsto (fun i ↦ I_cut i δ) l
      (𝓝 (∫ u : ℝ≥0, tailCutoff δ (expNegUnitInterval u) ∂μ)))
    {G : ℝ≥0 → Y} (hG_cont : Continuous G) {M : ℝ} (hM_pos : 0 < M) (hG_M : ∀ u, ‖G u‖ ≤ M)
    (h_trunc : ∀ i {δ : ℝ} (hδ : 0 < δ),
      dist (I_vec i G) (I_vec i (fun u ↦ truncUnitIntervalMap hG_cont hδ (expNegUnitInterval u))) ≤
        2 * M * I_cut i δ) : Tendsto (fun i ↦ I_vec i G) l (𝓝 (∫ u : ℝ≥0, G u ∂μ)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ_tail⟩ :=
    exists_exp_tail_measureReal_lt μ (div_pos hε (by positivity : 0 < 12 * M))
  have hχ_μ : ∫ u : ℝ≥0, tailCutoff δ (expNegUnitInterval u) ∂μ < ε / (6 * M) :=
    ((integral_tailCutoff_le_measureReal μ hδ_pos).trans_lt hδ_tail).trans
      (div_lt_div_of_pos_left hε (by positivity) (by linarith))
  let H : C(I, Y) := truncUnitIntervalMap hG_cont hδ_pos
  filter_upwards [(h_cut hδ_pos).eventually (gt_mem_nhds hχ_μ),
    Metric.tendsto_nhds.mp (h_comp H) (ε / 3) (by positivity)] with i hi_χ hi_H
  have h_err_i : dist (I_vec i G) (I_vec i (fun u ↦ H (expNegUnitInterval u))) < ε / 3 :=
    (h_trunc i hδ_pos).trans_lt <|
      (mul_lt_mul_of_pos_left hi_χ (by positivity)).trans_eq (by field_simp; ring)
  have h_err_μ : dist (∫ u : ℝ≥0, H (expNegUnitInterval u) ∂μ) (∫ u : ℝ≥0, G u ∂μ) < ε / 3 :=
    (dist_comm _ _).trans_lt <|
      (dist_integral_truncUnitIntervalMap_le μ hG_cont hM_pos hG_M hδ_pos).trans_lt <|
        (mul_lt_mul_of_pos_left hχ_μ (by positivity)).trans_eq (by field_simp; ring)
  exact ((dist_triangle _ (I_vec i (fun u ↦ H (expNegUnitInterval u))) _).trans (add_le_add le_rfl
    (dist_triangle _ (∫ u : ℝ≥0, H (expNegUnitInterval u) ∂μ) _))).trans_lt (by linarith)

private lemma tendsto_integral_comp_expNegUnitInterval {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] {ι : Type*} {l : Filter ι} {μ : Measure ℝ≥0}
    [IsFiniteMeasure μ] {μs : ι → Measure ℝ≥0} [∀ i, IsFiniteMeasure (μs i)]
    (hlap : ∀ k : ℕ, Tendsto (fun i ↦ laplaceTransform (μs i) (k : ℝ)) l
      (𝓝 (laplaceTransform μ (k : ℝ)))) (F : C(I, Y)) :
    Tendsto (fun i ↦ ∫ u : ℝ≥0, F (expNegUnitInterval u) ∂(μs i)) l
      (𝓝 (∫ u : ℝ≥0, F (expNegUnitInterval u) ∂μ)) := tendsto_functional_comp_expNegUnitInterval
  (fun i m F ↦ integral_bernsteinApproximation_expNegUnitInterval (μs i) m F)
  (fun i F₁ F₂ ↦ by
    simpa only [Nat.cast_zero, laplaceTransform_zero] using
      dist_integral_comp_expNegUnitInterval_le (μs i) F₁ F₂) hlap F
end VectorLaplaceHelpers

section VectorLaplaceContinuity
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {ι : Type*}
  {l : Filter ι} {μ : Measure ℝ≥0} [IsFiniteMeasure μ] {μs : ι → Measure ℝ≥0}
  [∀ i, IsFiniteMeasure (μs i)]

/-- **Vector-valued Laplace continuity on `[0, ∞)`.** Convergence `(ℒ (μs i))(k) → (ℒ μ)(k)` for
all `k : ℕ` implies `∫ u, G u ∂(μs i) → ∫ u, G u ∂μ` for every bounded continuous `G : ℝ≥0 → X`. -/
theorem tendsto_integral_of_tendsto_laplaceTransform_natCast
    (hlap : ∀ k : ℕ, Tendsto (fun i ↦ laplaceTransform (μs i) (k : ℝ)) l
      (𝓝 (laplaceTransform μ (k : ℝ))))
    {G : ℝ≥0 → X} (hG_cont : Continuous G) (hG_bdd : ∃ M : ℝ, ∀ u : ℝ≥0, ‖G u‖ ≤ M) :
    Tendsto (fun i ↦ ∫ u : ℝ≥0, G u ∂(μs i)) l (𝓝 (∫ u : ℝ≥0, G u ∂μ)) := by
  obtain ⟨M₀, hM₀⟩ := hG_bdd
  have hM_pos : 0 < max M₀ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hG_M : ∀ u, ‖G u‖ ≤ max M₀ 1 := fun u ↦ (hM₀ u).trans (le_max_left _ _)
  exact tendsto_functional_of_trunc (I_vec := fun i f ↦ ∫ u : ℝ≥0, f u ∂(μs i))
    (I_cut := fun i δ ↦ ∫ u : ℝ≥0, tailCutoff δ (expNegUnitInterval u) ∂(μs i))
    (tendsto_integral_comp_expNegUnitInterval hlap)
    (fun {δ} _ ↦ tendsto_integral_comp_expNegUnitInterval hlap (tailCutoff δ)) hG_cont hM_pos hG_M
    fun i {δ} hδ ↦ dist_integral_truncUnitIntervalMap_le (μs i) hG_cont hM_pos hG_M hδ

/-- `BoundedContinuousFunction` form of `tendsto_integral_of_tendsto_laplaceTransform_natCast`. -/
theorem tendsto_integral_boundedContinuousFunction_of_tendsto_laplaceTransform_natCast
    (hlap : ∀ k : ℕ, Tendsto (fun i ↦ laplaceTransform (μs i) (k : ℝ)) l
      (𝓝 (laplaceTransform μ (k : ℝ)))) (G : ℝ≥0 →ᵇ X) :
    Tendsto (fun i ↦ ∫ u : ℝ≥0, G u ∂(μs i)) l (𝓝 (∫ u : ℝ≥0, G u ∂μ)) :=
  tendsto_integral_of_tendsto_laplaceTransform_natCast hlap G.continuous ⟨‖G‖, G.norm_coe_le_norm⟩
end VectorLaplaceContinuity

/-! ### Subordinator convolution semigroup of a Bernstein function -/

/-- The subordinator measure `η_t^f` on `ℝ≥0`, representing `s ↦ exp (-t f(s))`. -/
noncomputable def subordinatorMeasure (f : ℝ → ℝ) (t : ℝ≥0) : Measure ℝ≥0 :=
  bernsteinMeasure fun s : ℝ ↦ Real.exp (-((t : ℝ) * f s))

/-- Definitional unfolding of `subordinatorMeasure`. -/
theorem subordinatorMeasure_def (f : ℝ → ℝ) (t : ℝ≥0) :
    subordinatorMeasure f t = bernsteinMeasure fun s ↦ Real.exp (-((t : ℝ) * f s)) := by rfl

/-- Every subordinator measure `subordinatorMeasure f t` is a finite Borel measure on `ℝ≥0`. -/
instance isFiniteMeasure_subordinatorMeasure (f : ℝ → ℝ) (t : ℝ≥0) :
    IsFiniteMeasure (subordinatorMeasure f t) := by rw [subordinatorMeasure_def]; infer_instance

/-- At `t = 0`, the subordinator measure is the Dirac mass `Measure.dirac 0`. -/
@[simp, grind =] theorem subordinatorMeasure_zero (f : ℝ → ℝ) :
    subordinatorMeasure f 0 = Measure.dirac 0 := by
  simp only [subordinatorMeasure_def, NNReal.coe_zero, zero_mul, neg_zero, Real.exp_zero,
    bernsteinMeasure_one]

/-- For the identity Bernstein function `s ↦ s`, the subordinator measure at `t : ℝ≥0` is the
Dirac mass `Measure.dirac t`. -/
@[simp, grind =] theorem subordinatorMeasure_id (t : ℝ≥0) :
    subordinatorMeasure (fun s : ℝ ↦ s) t = Measure.dirac t := by
  simp_rw [subordinatorMeasure_def, mul_comm (t : ℝ), bernsteinMeasure_exp_neg_mul]

namespace IsBernsteinFunction
section Subordinator
variable {f g : ℝ → ℝ}
private lemma isContinuousCompletelyMonotoneOnIoi_subordinatorKernel (hf : IsBernsteinFunction f)
    (t : ℝ≥0) : IsContinuousCompletelyMonotoneOnIoi fun s : ℝ ↦ Real.exp (-((t : ℝ) * f s)) := by
  simpa only [neg_mul] using hf.isContinuousCompletelyMonotoneOnIoi_exp_neg_mul t.coe_nonneg

/-- `subordinatorMeasure f t` represents `s ↦ exp (-t f(s))` on `[0, ∞)`. -/
theorem representsLaplace_subordinatorMeasure (hf : IsBernsteinFunction f) (t : ℝ≥0) :
    RepresentsLaplace (subordinatorMeasure f t) (fun s : ℝ ↦ Real.exp (-((t : ℝ) * f s))) :=
  representsLaplace_bernsteinMeasure (hf.isContinuousCompletelyMonotoneOnIoi_subordinatorKernel t)

/-- For `0 ≤ s`, `(ℒ η_t^f)(s) = exp (-t f(s))`. -/
theorem laplaceTransform_subordinatorMeasure (hf : IsBernsteinFunction f) (t : ℝ≥0) {s : ℝ}
    (hs : 0 ≤ s) : laplaceTransform (subordinatorMeasure f t) s = Real.exp (-((t : ℝ) * f s)) :=
  ((hf.representsLaplace_subordinatorMeasure t).eq_laplaceTransform hs).symm

/-- The total mass of `subordinatorMeasure f t` is `exp (-t f(0))`. -/
theorem subordinatorMeasure_real_univ (hf : IsBernsteinFunction f) (t : ℝ≥0) :
    (subordinatorMeasure f t).real univ = Real.exp (-((t : ℝ) * f 0)) := by
  rw [subordinatorMeasure_def,
    bernsteinMeasure_real_univ (hf.isContinuousCompletelyMonotoneOnIoi_subordinatorKernel t)]

/-- Every subordinator measure of a Bernstein function is sub-Markovian (`η_t^f([0, ∞)) ≤ 1`). -/
theorem subordinatorMeasure_real_univ_le_one (hf : IsBernsteinFunction f) (t : ℝ≥0) :
    (subordinatorMeasure f t).real univ ≤ 1 := by
  rw [hf.subordinatorMeasure_real_univ t, Real.exp_le_one_iff, neg_nonpos]
  exact mul_nonneg t.coe_nonneg (hf.nonneg le_rfl)

/-- For `0 < t`, `subordinatorMeasure f t` is a probability measure if and only if `f 0 = 0`. -/
theorem isProbabilityMeasure_subordinatorMeasure_iff (hf : IsBernsteinFunction f) {t : ℝ≥0}
    (ht : 0 < t) : IsProbabilityMeasure (subordinatorMeasure f t) ↔ f 0 = 0 := by
  rw [isProbabilityMeasure_iff_real, hf.subordinatorMeasure_real_univ t, Real.exp_eq_one_iff,
    neg_eq_zero, mul_eq_zero]; exact or_iff_right (NNReal.coe_ne_zero.mpr ht.ne')

/-- **Convolution semigroup property (`η_{s + t}^f = η_s^f ∗ η_t^f`).** -/
theorem subordinatorMeasure_add (hf : IsBernsteinFunction f) (s t : ℝ≥0) :
    subordinatorMeasure f (s + t) = subordinatorMeasure f s ∗ subordinatorMeasure f t := by
  rw [subordinatorMeasure_def, subordinatorMeasure_def, subordinatorMeasure_def,
    ← bernsteinMeasure_mul (hf.isContinuousCompletelyMonotoneOnIoi_subordinatorKernel s)
      (hf.isContinuousCompletelyMonotoneOnIoi_subordinatorKernel t)]
  congr 1; ext r; simp only [Pi.mul_apply, NNReal.coe_add, ← Real.exp_add]; congr 1; ring

/-- Continuity of `t ↦ ∫ u, G u ∂(subordinatorMeasure f t)` for bounded continuous `G : ℝ≥0 → X`. -/
theorem continuous_integral_subordinatorMeasure {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (hf : IsBernsteinFunction f) {G : ℝ≥0 → X}
    (hG_cont : Continuous G) (hG_bdd : ∃ M : ℝ, ∀ u : ℝ≥0, ‖G u‖ ≤ M) :
    Continuous fun t : ℝ≥0 ↦ ∫ u : ℝ≥0, G u ∂(subordinatorMeasure f t) := by
  refine continuous_iff_continuousAt.mpr fun _ ↦
    tendsto_integral_of_tendsto_laplaceTransform_natCast (fun k ↦ ?_) hG_cont hG_bdd
  simp_rw [hf.laplaceTransform_subordinatorMeasure _ (Nat.cast_nonneg k)]
  exact (Real.continuous_exp.comp ((NNReal.continuous_coe.mul continuous_const).neg)).continuousAt

/-- **Iterated Laplace transform (`(ℒ η_t^{g ∘ f})(s) = ∫ (ℒ η_u^f)(s) dη_t^g`).** -/
theorem laplaceTransform_subordinatorMeasure_comp (hf : IsBernsteinFunction f)
    (hg : IsBernsteinFunction g) (t : ℝ≥0) {s : ℝ} (hs : 0 ≤ s) :
    laplaceTransform (subordinatorMeasure (g ∘ f) t) s =
      ∫ u : ℝ≥0, laplaceTransform (subordinatorMeasure f u) s ∂(subordinatorMeasure g t) := by
  rw [(hg.comp hf).laplaceTransform_subordinatorMeasure t hs, Function.comp_apply,
    ← hg.laplaceTransform_subordinatorMeasure t (hf.nonneg hs), laplaceTransform_apply]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only; rw [hf.laplaceTransform_subordinatorMeasure u hs, mul_comm]

private lemma integrable_subordinatorExpectation (hf : IsBernsteinFunction f) (μ : Measure ℝ≥0)
    [IsFiniteMeasure μ] {ψ : ℝ≥0 → ℝ} (hψ_cont : Continuous ψ) {M : ℝ} (hM : 0 ≤ M)
    (hψ_bdd : ∀ r, ‖ψ r‖ ≤ M) :
    Integrable (fun u : ℝ≥0 ↦ ∫ r : ℝ≥0, ψ r ∂(subordinatorMeasure f u)) μ := by
  refine (integrable_const M).mono'
    (hf.continuous_integral_subordinatorMeasure hψ_cont ⟨M, hψ_bdd⟩).aestronglyMeasurable
    (Eventually.of_forall fun u ↦ ?_)
  refine ((norm_integral_le_integral_norm _).trans (integral_mono_ae
    ((integrable_const M).mono' hψ_cont.aestronglyMeasurable (Eventually.of_forall hψ_bdd)).norm
    (integrable_const M) (Eventually.of_forall hψ_bdd))).trans ?_
  simp only [integral_const, smul_eq_mul]; nlinarith [hf.subordinatorMeasure_real_univ_le_one u]

private lemma integrable_comp_subordinatorExpectation (hf : IsBernsteinFunction f)
    (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (F : C(I, ℝ)) :
    Integrable (fun u : ℝ≥0 ↦ ∫ r : ℝ≥0, F (expNegUnitInterval r) ∂(subordinatorMeasure f u)) μ :=
  hf.integrable_subordinatorExpectation μ (F.continuous.comp continuous_expNegUnitInterval)
    (norm_nonneg F) fun _ ↦ F.norm_coe_le_norm _

/-- **Iterated subordinator integral formula.** For Bernstein functions `f` and `g`, `t : ℝ≥0`, and
every bounded continuous `φ : ℝ≥0 → ℝ`, `∫ r, φ r ∂η_t^{g ∘ f} = ∫ u, (∫ r, φ r ∂η_u^f) dη_t^g`. -/
theorem integral_subordinatorMeasure_comp (hf : IsBernsteinFunction f) (hg : IsBernsteinFunction g)
    (t : ℝ≥0) {φ : ℝ≥0 → ℝ} (hφ_cont : Continuous φ) (hφ_bdd : ∃ M : ℝ, ∀ u : ℝ≥0, |φ u| ≤ M) :
    ∫ r : ℝ≥0, φ r ∂(subordinatorMeasure (g ∘ f) t) =
      ∫ u : ℝ≥0, (∫ r : ℝ≥0, φ r ∂(subordinatorMeasure f u)) ∂(subordinatorMeasure g t) := by
  obtain ⟨M₀, hM₀⟩ := hφ_bdd; let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hφ_M : ∀ u, ‖φ u‖ ≤ M := fun u ↦ by
    rw [Real.norm_eq_abs]; exact (hM₀ u).trans (le_max_left _ _)
  have hlap_int : ∀ k : ℕ, Integrable
      (fun u : ℝ≥0 ↦ laplaceTransform (subordinatorMeasure f u) (k : ℝ))
      (subordinatorMeasure g t) := fun k ↦ by
    simp_rw [laplaceTransform_apply]
    exact hf.integrable_subordinatorExpectation _ (by fun_prop) zero_le_one fun u ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact exp_neg_mul_le_one (Nat.cast_nonneg k) u
  have h_comp : ∀ F : C(I, ℝ), Tendsto
      (fun _ : Unit ↦ ∫ u : ℝ≥0, (∫ r : ℝ≥0, F (expNegUnitInterval r) ∂(subordinatorMeasure f u))
        ∂(subordinatorMeasure g t))
      (𝓝 ()) (𝓝 (∫ r : ℝ≥0, F (expNegUnitInterval r) ∂(subordinatorMeasure (g ∘ f) t))) :=
    tendsto_functional_comp_expNegUnitInterval
      (a := fun _ k ↦ ∫ u : ℝ≥0, laplaceTransform (subordinatorMeasure f u) (k : ℝ)
        ∂(subordinatorMeasure g t)) (fun _ m F ↦ by
        simp_rw [integral_bernsteinApproximation_expNegUnitInterval]
        rw [integral_finsetSum Finset.univ fun _ _ ↦
          (integrable_finsetSum _ fun _ _ ↦ (hlap_int _).const_mul _).smul_const _]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_; simp only [smul_eq_mul]
        rw [integral_mul_const, integral_finsetSum _ fun _ _ ↦ (hlap_int _).const_mul _]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _) (fun _ F₁ F₂ ↦ by
        have hF₁ := hf.integrable_comp_subordinatorExpectation (subordinatorMeasure g t) F₁
        have hF₂ := hf.integrable_comp_subordinatorExpectation (subordinatorMeasure g t) F₂
        rw [dist_eq_norm, ← integral_sub hF₁ hF₂]
        refine ((norm_integral_le_integral_norm _).trans (integral_mono_ae (hF₁.sub hF₂).norm
          ((hlap_int 0).mul_const ‖F₁ - F₂‖) (Eventually.of_forall fun _ ↦ ?_))).trans_eq
          (integral_mul_const _ _)
        dsimp only [Pi.sub_apply]; rw [← dist_eq_norm, Nat.cast_zero, laplaceTransform_zero]
        exact dist_integral_comp_expNegUnitInterval_le _ F₁ F₂) fun k ↦ by
          rw [hf.laplaceTransform_subordinatorMeasure_comp hg t (Nat.cast_nonneg k)]
          exact tendsto_const_nhds
  refine (tendsto_nhds_unique tendsto_const_nhds <| tendsto_functional_of_trunc (l := 𝓝 ())
    (μ := subordinatorMeasure (g ∘ f) t) (I_vec := fun _ ψ ↦ ∫ u : ℝ≥0,
      (∫ r : ℝ≥0, ψ r ∂(subordinatorMeasure f u)) ∂(subordinatorMeasure g t))
    (I_cut := fun _ δ ↦ ∫ u : ℝ≥0, (∫ r : ℝ≥0, tailCutoff δ (expNegUnitInterval r)
      ∂(subordinatorMeasure f u)) ∂(subordinatorMeasure g t))
    h_comp (fun {δ} _ ↦ h_comp (tailCutoff δ)) hφ_cont hM_pos hφ_M fun _ {δ} hδ ↦ ?_).symm
  have hIφ := hf.integrable_subordinatorExpectation (subordinatorMeasure g t) hφ_cont hM_pos.le hφ_M
  have hIH := hf.integrable_comp_subordinatorExpectation (subordinatorMeasure g t)
    (truncUnitIntervalMap hφ_cont hδ)
  have hIχ := hf.integrable_comp_subordinatorExpectation (subordinatorMeasure g t) (tailCutoff δ)
  rw [dist_eq_norm, ← integral_sub hIφ hIH, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae (hIφ.sub hIH).norm
    (hIχ.const_mul _) (Eventually.of_forall fun _ ↦ ?_))
  dsimp only [Pi.sub_apply]; rw [← dist_eq_norm]
  exact dist_integral_truncUnitIntervalMap_le _ hφ_cont hM_pos hφ_M hδ

/-- Bundled `BoundedContinuousFunction` specialization of `integral_subordinatorMeasure_comp`. -/
theorem integral_boundedContinuousFunction_subordinatorMeasure_comp (hf : IsBernsteinFunction f)
    (hg : IsBernsteinFunction g) (t : ℝ≥0) (φ : ℝ≥0 →ᵇ ℝ) :
    ∫ r : ℝ≥0, φ r ∂(subordinatorMeasure (g ∘ f) t) =
      ∫ u : ℝ≥0, (∫ r : ℝ≥0, φ r ∂(subordinatorMeasure f u)) ∂(subordinatorMeasure g t) :=
  hf.integral_subordinatorMeasure_comp hg t φ.continuous
    ⟨‖φ‖, fun u ↦ by simpa only [Real.norm_eq_abs] using φ.norm_coe_le_norm u⟩

/-- **Narrow convergence at `t = 0`.** `∫ u, φ u ∂(subordinatorMeasure f t) → φ 0` as `t → 0`. -/
theorem tendsto_integral_subordinatorMeasure_zero (hf : IsBernsteinFunction f) {φ : ℝ≥0 → ℝ}
    (hφ_cont : Continuous φ) (hφ_bdd : ∃ M : ℝ, ∀ u : ℝ≥0, |φ u| ≤ M) :
    Tendsto (fun t : ℝ≥0 ↦ ∫ u : ℝ≥0, φ u ∂(subordinatorMeasure f t)) (𝓝 0) (𝓝 (φ 0)) := by
  have hφ_bdd' : ∃ M : ℝ, ∀ u : ℝ≥0, ‖φ u‖ ≤ M := by simpa only [Real.norm_eq_abs] using hφ_bdd
  simpa only [subordinatorMeasure_zero, integral_dirac] using
    (hf.continuous_integral_subordinatorMeasure hφ_cont hφ_bdd').tendsto 0

/-- Right-limit form on `ℝ` (`t → 0⁺`) of `tendsto_integral_subordinatorMeasure_zero`. -/
theorem tendsto_integral_subordinatorMeasure_nhdsGT_zero (hf : IsBernsteinFunction f)
    {φ : ℝ≥0 → ℝ} (hφ_cont : Continuous φ) (hφ_bdd : ∃ M : ℝ, ∀ u : ℝ≥0, |φ u| ≤ M) :
    Tendsto (fun t : ℝ ↦ ∫ u : ℝ≥0, φ u ∂(subordinatorMeasure f t.toNNReal))
      (𝓝[>] 0) (𝓝 (φ 0)) := (hf.tendsto_integral_subordinatorMeasure_zero hφ_cont hφ_bdd).comp <| by
  simpa only [Real.toNNReal_zero] using
    (continuous_real_toNNReal.tendsto 0).mono_left nhdsWithin_le_nhds
end Subordinator
end IsBernsteinFunction
end TauCeti

/-! ### Bochner subordination of contraction semigroups -/

namespace TauCeti.Semigroups
namespace ContractionSemigroup
section Subordination
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  (S : ContractionSemigroup X)

/-- Every orbit `u ↦ S u x` of a contraction semigroup on a Banach space is continuous on `ℝ≥0`. -/
theorem continuous_orbit (x : X) : Continuous fun u : ℝ≥0 ↦ S u x := by
  have hc : Continuous fun u : ℝ≥0 ↦ S.toStronglyContinuousSemigroup.realOperator (u : ℝ) x :=
    (S.toStronglyContinuousSemigroup.continuous_realOperator_apply x).comp NNReal.continuous_coe
  simpa only [StronglyContinuousSemigroup.realOperator_coe, toStronglyContinuousSemigroup_apply]
    using hc

/-- Every orbit `u ↦ S u x` is Bochner integrable against any finite Borel measure on `ℝ≥0`. -/
theorem integrable_orbit (x : X) (μ : Measure ℝ≥0) [IsFiniteMeasure μ] :
    Integrable (fun u : ℝ≥0 ↦ S u x) μ :=
  (integrable_const ‖x‖).mono' (S.continuous_orbit x).aestronglyMeasurable
    (Eventually.of_forall fun u ↦ S.norm_apply_le u x)

/-- The Bochner subordinate operator `S_t^f : X →L[ℝ] X` given by `x ↦ ∫ u, S u x ∂η_t^f`. -/
noncomputable def subordinateOp (f : ℝ → ℝ) (t : ℝ≥0) : X →L[ℝ] X := LinearMap.mkContinuous
  { toFun := fun x ↦ ∫ u : ℝ≥0, S u x ∂(subordinatorMeasure f t)
    map_add' := fun x y ↦ by
      simp_rw [map_add]; exact integral_add (S.integrable_orbit x _) (S.integrable_orbit y _)
    map_smul' := fun c x ↦ by
      simp_rw [map_smul]
      simpa only [RingHom.id_apply] using integral_smul c (fun u : ℝ≥0 ↦ S u x) }
  ((subordinatorMeasure f t).real univ) fun x ↦ by
    refine ((norm_integral_le_integral_norm _).trans (integral_mono_ae
      (S.integrable_orbit x _).norm (integrable_const ‖x‖)
      (Eventually.of_forall fun u ↦ S.norm_apply_le u x))).trans ?_
    simp only [integral_const, smul_eq_mul, le_rfl]

/-- Definitional unfolding of `ContractionSemigroup.subordinateOp`. -/
theorem subordinateOp_def (f : ℝ → ℝ) (t : ℝ≥0) :
    ⇑(S.subordinateOp f t) = fun x : X ↦ ∫ u : ℝ≥0, S u x ∂(subordinatorMeasure f t) := by rfl

/-- Pointwise evaluation of `ContractionSemigroup.subordinateOp` as a Bochner integral against
`subordinatorMeasure f t`. -/
@[simp, grind =] theorem subordinateOp_apply (f : ℝ → ℝ) (t : ℝ≥0) (x : X) :
    S.subordinateOp f t x = ∫ u : ℝ≥0, S u x ∂(subordinatorMeasure f t) := by rw [subordinateOp_def]

/-- Operator-norm bound `‖S_t^f‖ ≤ η_t^f([0, ∞))`. -/
theorem norm_subordinateOp_le_measureReal_univ (f : ℝ → ℝ) (t : ℝ≥0) :
    ‖S.subordinateOp f t‖ ≤ (subordinatorMeasure f t).real univ := by
  rw [subordinateOp]; exact LinearMap.mkContinuous_norm_le _ measureReal_nonneg _

/-- At `t = 0`, `ContractionSemigroup.subordinateOp` equals the identity operator on `X`. -/
@[simp, grind =] theorem subordinateOp_zero (f : ℝ → ℝ) :
    S.subordinateOp f 0 = ContinuousLinearMap.id ℝ X := by
  ext x; simp only [subordinateOp_apply, subordinatorMeasure_zero, integral_dirac,
    ContinuousLinearMap.id_apply]; exact S.toStronglyContinuousSemigroup.map_zero_apply x

private theorem subordinateOp_add {f : ℝ → ℝ} (hf : IsBernsteinFunction f) (s t : ℝ≥0) :
    S.subordinateOp f (s + t) = (S.subordinateOp f s).comp (S.subordinateOp f t) := by
  ext x; simp only [ContinuousLinearMap.comp_apply, subordinateOp_apply]
  rw [hf.subordinatorMeasure_add s t, Measure.conv,
    integral_map (by fun_prop) (S.continuous_orbit x).aestronglyMeasurable]
  have hprod_int : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ S (p.1 + p.2) x)
      ((subordinatorMeasure f s).prod (subordinatorMeasure f t)) := (integrable_const ‖x‖).mono'
    ((S.continuous_orbit x).comp (continuous_fst.add continuous_snd)).aestronglyMeasurable
    (Eventually.of_forall fun p ↦ S.norm_apply_le (p.1 + p.2) x)
  rw [integral_prod _ hprod_int]; refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only; rw [← (S u).integral_comp_comm (S.integrable_orbit x (subordinatorMeasure f t))]
  exact integral_congr_ae (Eventually.of_forall fun v ↦
    S.toStronglyContinuousSemigroup.map_add_apply u v x)

private theorem continuousAt_subordinateOp_zero {f : ℝ → ℝ} (hf : IsBernsteinFunction f) (x : X) :
    ContinuousAt (fun t : ℝ≥0 ↦ S.subordinateOp f t x) 0 := by
  simp_rw [subordinateOp_apply]
  exact (hf.continuous_integral_subordinatorMeasure (S.continuous_orbit x)
    ⟨‖x‖, fun u ↦ S.norm_apply_le u x⟩).continuousAt

/-- **Bochner subordinate contraction semigroup** `t ↦ ∫ u, S u · ∂(subordinatorMeasure f t)`. -/
noncomputable def subordinate {f : ℝ → ℝ} (hf : IsBernsteinFunction f) : ContractionSemigroup X :=
  { toFun := fun t ↦ S.subordinateOp f t
    map_zero' := S.subordinateOp_zero f
    map_add' := S.subordinateOp_add hf
    continuousAt_zero' := S.continuousAt_subordinateOp_zero hf
    contracting := fun t ↦ (S.norm_subordinateOp_le_measureReal_univ f t).trans
      (hf.subordinatorMeasure_real_univ_le_one t) }

/-- Evaluating `ContractionSemigroup.subordinate` at `t : ℝ≥0` recovers `S.subordinateOp f t`. -/
@[simp, grind =] theorem subordinate_apply {f : ℝ → ℝ} (hf : IsBernsteinFunction f) (t : ℝ≥0) :
    S.subordinate hf t = S.subordinateOp f t := by rw [subordinate]; rfl

/-- Pointwise Bochner integral formula for `ContractionSemigroup.subordinate`. -/
theorem subordinate_apply_apply {f : ℝ → ℝ} (hf : IsBernsteinFunction f) (t : ℝ≥0) (x : X) :
    S.subordinate hf t x = ∫ u : ℝ≥0, S u x ∂(subordinatorMeasure f t) := by rfl

/-- Exponential killing bound `‖S_t^f‖ ≤ exp (-t f(0))` for the subordinate semigroup. -/
theorem norm_subordinate_le_exp {f : ℝ → ℝ} (hf : IsBernsteinFunction f) (t : ℝ≥0) :
    ‖S.subordinate hf t‖ ≤ Real.exp (-((t : ℝ) * f 0)) := by
  rw [subordinate_apply, ← hf.subordinatorMeasure_real_univ t]
  exact S.norm_subordinateOp_le_measureReal_univ f t

/-- Contraction bound `‖S_t^f‖ ≤ 1` for the subordinate semigroup. -/
theorem norm_subordinate_le_one {f : ℝ → ℝ} (hf : IsBernsteinFunction f) (t : ℝ≥0) :
    ‖S.subordinate hf t‖ ≤ 1 := (S.subordinate hf).contracting t

/-- **Identity functoriality (`S^{\mathrm{id}} = S`).** -/
@[simp, grind =] theorem subordinate_id : S.subordinate isBernsteinFunction_id = S := by
  ext t x; simp only [subordinate_apply, subordinateOp_apply, subordinatorMeasure_id,
    integral_dirac]

/-- **Iterated functoriality (`(S^f)^g = S^{g ∘ f}`).** -/
@[simp, grind =] theorem subordinate_subordinate {f g : ℝ → ℝ} (hf : IsBernsteinFunction f)
    (hg : IsBernsteinFunction g) :
    (S.subordinate hf).subordinate hg = S.subordinate (hg.comp hf) := by
  ext t x; refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun ℓ ↦ ?_
  have h1 := ℓ.integral_comp_comm ((S.subordinate hf).integrable_orbit x (subordinatorMeasure g t))
  have h2 := ℓ.integral_comp_comm (S.integrable_orbit x (subordinatorMeasure (g ∘ f) t))
  simp only [subordinate_apply, subordinateOp_apply] at h1 h2 ⊢; rw [← h1, ← h2]
  have hinner : ∀ u : ℝ≥0, ℓ (∫ r : ℝ≥0, S r x ∂(subordinatorMeasure f u)) =
      ∫ r : ℝ≥0, ℓ (S r x) ∂(subordinatorMeasure f u) := fun _ ↦
    (ℓ.integral_comp_comm (S.integrable_orbit x _)).symm
  simp_rw [hinner]
  exact (hf.integral_subordinatorMeasure_comp hg t (ℓ.continuous.comp (S.continuous_orbit x))
    ⟨‖ℓ‖ * ‖x‖, fun r ↦ by
      rw [← Real.norm_eq_abs]; exact (ℓ.le_opNorm (S r x)).trans
        (mul_le_mul_of_nonneg_left (S.norm_apply_le r x) (norm_nonneg ℓ))⟩).symm
end Subordination
end ContractionSemigroup

/-- Subordinating `t ↦ exp (-c t) • id` (`0 ≤ c`) by `f` yields `t ↦ exp (-t f(c)) • id`. -/
theorem StronglyContinuousSemigroup.expShiftContraction_id_subordinate_apply
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {c : ℝ} (hc : 0 ≤ c)
    {hb : (StronglyContinuousSemigroup.id X).HasGrowthBound c 1} {f : ℝ → ℝ}
    (hf : IsBernsteinFunction f) (t : ℝ≥0) (x : X) :
    (((StronglyContinuousSemigroup.id X).expShiftContraction c hb).subordinate hf) t x =
      Real.exp (-((t : ℝ) * f c)) • x := by
  simp only [ContractionSemigroup.subordinate_apply, ContractionSemigroup.subordinateOp_apply,
    StronglyContinuousSemigroup.expShiftContraction_apply, FunLike.coe_smul, Pi.smul_apply,
    StronglyContinuousSemigroup.id_apply, ContinuousLinearMap.id_apply]
  rw [integral_smul_const, ← laplaceTransform_apply, hf.laplaceTransform_subordinatorMeasure t hc]

/-- **Non-vacuity witness on any nontrivial real Banach space.** For `S_t = exp (-4 t) • id` and
`f(s) = s^{1/2}`, `S_t^f = exp (-2 t) • id ≠ S_t`. -/
theorem ContractionSemigroup.exists_subordinate_ne_self (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [Nontrivial X] :
    ∃ (S : ContractionSemigroup X) (f : ℝ → ℝ) (hf : IsBernsteinFunction f), S.subordinate hf ≠ S ∧
      ∀ (t : ℝ≥0) (x : X), S.subordinate hf t x = Real.exp (-(2 * (t : ℝ))) • x := by
  let S := (StronglyContinuousSemigroup.id X).expShiftContraction 4
    ((StronglyContinuousSemigroup.id_hasGrowthBound (X := X)).mono (by norm_num) le_rfl)
  let f : ℝ → ℝ := fun s ↦ s ^ (1 / 2 : ℝ)
  have hf : IsBernsteinFunction f := isBernsteinFunction_rpow (by positivity) (by norm_num)
  have hf4 : f 4 = 2 := by
    dsimp only [f]; rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by positivity)]
    norm_num
  have heval (t : ℝ≥0) (x : X) : S.subordinate hf t x = Real.exp (-(2 * (t : ℝ))) • x := by
    simpa only [S, hf4, mul_comm (t : ℝ) 2] using
      StronglyContinuousSemigroup.expShiftContraction_id_subordinate_apply (c := 4)
        (by norm_num) hf t x
  refine ⟨S, f, hf, fun h_eq ↦ ?_, heval⟩; obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have h1 : S.subordinate hf 1 x = S 1 x := by rw [h_eq]
  rw [heval 1 x] at h1
  simp only [S, StronglyContinuousSemigroup.expShiftContraction_apply, NNReal.coe_one, mul_one,
    FunLike.coe_smul, Pi.smul_apply, StronglyContinuousSemigroup.id_apply,
    ContinuousLinearMap.id_apply] at h1
  rcases smul_eq_zero.mp (by rw [sub_smul, h1, sub_self] : (Real.exp (-2) - Real.exp (-4)) • x = 0)
    with hscal | hx0
  · linarith [Real.exp_lt_exp.mpr (by norm_num : (-4 : ℝ) < -2)]
  · exact hx hx0

/-! ### Phillips' generator theorem -/

namespace ContractionSemigroup
section PhillipsMeasures
private lemma lintegral_Ioi_exp_neg_mul_eq {c : ℝ} (hc : 0 < c) :
    ∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal (Real.exp (-(c * r))) = ENNReal.ofReal c⁻¹ := by
  have hint : IntegrableOn (fun r : ℝ ↦ Real.exp (-(c * r))) (Ioi 0) volume := by
    simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0
  have h := integral_exp_mul_Ioi (neg_lt_zero.mpr hc) 0
  simp only [neg_mul, mul_zero, Real.exp_zero] at h
  rw [show c⁻¹ = ∫ r : ℝ in Ioi 0, Real.exp (-(c * r)) by rw [h]; ring]
  exact (ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)).symm

private lemma sigmaFinite_of_isBernsteinLevyMeasure {ν : Measure ℝ≥0}
    (hν : IsBernsteinLevyMeasure ν) : SigmaFinite ν := by
  let S : ℕ → Set ℝ≥0 := fun n ↦ if n = 0 then {0} else {u : ℝ≥0 | (1 / (n : ℝ)) ≤ min 1 (u : ℝ)}
  refine ⟨⟨⟨S, fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
  · dsimp only [S]; split_ifs
    · simp only [hν.measure_singleton_zero, ENNReal.zero_lt_top]
    · exact hν.integrable_min_one.measure_ge_lt_top (by positivity)
  · ext u; simp only [mem_iUnion, mem_univ, iff_true]; by_cases hu : u = 0
    · exact ⟨0, by simp [S, hu]⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt
        (lt_min zero_lt_one (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu)))
      exact ⟨n + 1, by
        simpa only [S, Nat.succ_ne_zero, ↓reduceIte, Set.mem_ofPred_eq, Nat.cast_add,
          Nat.cast_one] using hn.le⟩

private noncomputable abbrev phillipsWeight (u : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal ((u : ℝ) / (1 + (u : ℝ)))

private lemma phillipsWeight_le_one (u : ℝ≥0) : phillipsWeight u ≤ 1 :=
  ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal
    ((div_le_one (by positivity)).mpr (by linarith [u.coe_nonneg]))

private noncomputable def phillipsMeasure (f : ℝ → ℝ) (h : ℝ) : Measure ℝ≥0 :=
  ENNReal.ofReal h⁻¹ • (subordinatorMeasure f h.toNNReal).withDensity phillipsWeight

private instance isFiniteMeasure_phillipsMeasure (f : ℝ → ℝ) (h : ℝ) :
    IsFiniteMeasure (phillipsMeasure f h) := by
  have h1 : IsFiniteMeasure ((subordinatorMeasure f h.toNNReal).withDensity phillipsWeight) :=
    isFiniteMeasure_withDensity (ne_of_lt ((lintegral_mono phillipsWeight_le_one).trans_lt
      (by simp [measure_lt_top])))
  refine ⟨?_⟩; dsimp only [phillipsMeasure]; rw [smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

private lemma isFiniteMeasure_withDensity_phillipsWeight {ν : Measure ℝ≥0}
    (hν : IsBernsteinLevyMeasure ν) : IsFiniteMeasure (ν.withDensity phillipsWeight) := by
  refine isFiniteMeasure_withDensity (ne_of_lt ((lintegral_mono fun u ↦ ENNReal.ofReal_le_ofReal
    (le_min ((div_le_one (by positivity)).mpr (by linarith [u.coe_nonneg]))
      (div_le_self u.coe_nonneg (by linarith [u.coe_nonneg])))).trans_lt ?_))
  rw [← ofReal_integral_eq_lintegral_ofReal hν.integrable_min_one
    (Eventually.of_forall fun u ↦ le_min zero_le_one u.coe_nonneg)]; exact ENNReal.ofReal_lt_top

private noncomputable def phillipsLimitMeasure (b : ℝ) (ν : Measure ℝ≥0) : Measure ℝ≥0 :=
  ENNReal.ofReal b • Measure.dirac 0 + ν.withDensity phillipsWeight

private lemma isFiniteMeasure_phillipsLimitMeasure (b : ℝ) {ν : Measure ℝ≥0}
    (hν : IsBernsteinLevyMeasure ν) : IsFiniteMeasure (phillipsLimitMeasure b ν) := by
  have h1 : IsFiniteMeasure (ENNReal.ofReal b • Measure.dirac (0 : ℝ≥0)) :=
    ⟨by simp [ENNReal.ofReal_lt_top]⟩
  have h2 := isFiniteMeasure_withDensity_phillipsWeight hν
  dsimp only [phillipsLimitMeasure]; infer_instance

private lemma lintegral_withDensity_phillipsWeight_exp (ρ : Measure ℝ≥0) [SigmaFinite ρ] (k : ℕ) :
    ∫⁻ u : ℝ≥0, ENNReal.ofReal (Real.exp (-((k : ℝ) * (u : ℝ)))) ∂(ρ.withDensity phillipsWeight) =
      ∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal (Real.exp (-r)) *
        ∫⁻ u : ℝ≥0, ENNReal.ofReal ((u : ℝ) * Real.exp (-(((k : ℝ) + r) * (u : ℝ)))) ∂ρ := by
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  simp only [Pi.mul_apply, phillipsWeight]
  have hstep : ∀ u : ℝ≥0, ENNReal.ofReal ((u : ℝ) / (1 + (u : ℝ))) *
      ENNReal.ofReal (Real.exp (-((k : ℝ) * (u : ℝ)))) = ∫⁻ r : ℝ in Ioi 0,
        ENNReal.ofReal (Real.exp (-r)) *
          ENNReal.ofReal ((u : ℝ) * Real.exp (-(((k : ℝ) + r) * (u : ℝ)))) := fun u ↦ by
    have hprod : ∀ r : ℝ, ENNReal.ofReal (Real.exp (-r)) *
        ENNReal.ofReal ((u : ℝ) * Real.exp (-(((k : ℝ) + r) * (u : ℝ)))) =
          ENNReal.ofReal ((u : ℝ) * Real.exp (-((k : ℝ) * (u : ℝ)))) *
            ENNReal.ofReal (Real.exp (-((1 + (u : ℝ)) * r))) := fun r ↦ by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_left_comm,
        ← Real.exp_add, show -r + -(((k : ℝ) + r) * (u : ℝ)) =
          -((k : ℝ) * (u : ℝ)) + -((1 + (u : ℝ)) * r) by ring, Real.exp_add, mul_assoc]
    simp_rw [hprod]; rw [lintegral_const_mul _ (by fun_prop),
      lintegral_Ioi_exp_neg_mul_eq (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  simp_rw [hstep]; rw [lintegral_lintegral_swap (by fun_prop)]
  exact setLIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ lintegral_const_mul _ (by fun_prop)

private lemma lintegral_phillipsMeasure_exp_eq {f : ℝ → ℝ} (hf : IsBernsteinFunction f) {h : ℝ}
    (hh : 0 < h) (k : ℕ) :
    ∫⁻ u : ℝ≥0, ENNReal.ofReal (Real.exp (-((k : ℝ) * (u : ℝ)))) ∂(phillipsMeasure f h) =
      ∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal
        (Real.exp (-r) * deriv f ((k : ℝ) + r) * Real.exp (-(h * f ((k : ℝ) + r)))) := by
  have hrep : RepresentsLaplaceOnIoi (subordinatorMeasure f h.toNNReal)
      (fun s : ℝ ↦ Real.exp (-(h * f s))) := by
    simpa only [Real.coe_toNNReal h hh.le] using
      (hf.representsLaplace_subordinatorMeasure h.toNNReal).representsLaplaceOnIoi
  dsimp only [phillipsMeasure]
  rw [lintegral_smul_measure, lintegral_withDensity_phillipsWeight_exp, smul_eq_mul,
    ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hs_pos : 0 < (k : ℝ) + r := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) (mem_Ioi.mp hr)
  have hint_u : Integrable (fun u : ℝ≥0 ↦ (u : ℝ) * Real.exp (-(((k : ℝ) + r) * (u : ℝ))))
      (subordinatorMeasure f h.toNNReal) := by
    simpa only [pow_one] using hrep.integrable_pow_mul_exp_neg_mul 1 hs_pos
  rw [← ofReal_integral_eq_lintegral_ofReal hint_u
    (Eventually.of_forall fun u ↦ mul_nonneg u.coe_nonneg (Real.exp_nonneg _))]
  have hmom := hrep.neg_one_pow_mul_iteratedDeriv_eq_integral 1 hs_pos
  simp only [pow_one, iteratedDeriv_one, neg_one_mul] at hmom
  have hdf := (hf.differentiableOn.differentiableAt (isOpen_Ioi.mem_nhds hs_pos)).hasDerivAt
  have hd_exp : deriv (fun s : ℝ ↦ Real.exp (-(h * f s))) ((k : ℝ) + r) =
      Real.exp (-(h * f ((k : ℝ) + r))) * (-(h * deriv f ((k : ℝ) + r))) :=
    (show HasDerivAt (fun s : ℝ ↦ -(h * f s)) (-(h * deriv f ((k : ℝ) + r))) ((k : ℝ) + r) from
      (hdf.const_mul h).neg).exp.deriv
  rw [← hmom, hd_exp, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp

private lemma lintegral_phillipsLimitMeasure_exp_eq {f : ℝ → ℝ} {a b : ℝ} (hb : 0 ≤ b)
    {ν : Measure ℝ≥0} (hν : IsBernsteinLevyMeasure ν)
    (hf_eq : Set.EqOn f (bernsteinLevyKhintchineExponent a b ν) (Ici 0)) (k : ℕ) :
    ∫⁻ u : ℝ≥0, ENNReal.ofReal (Real.exp (-((k : ℝ) * (u : ℝ)))) ∂(phillipsLimitMeasure b ν) =
      ∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal (Real.exp (-r) * deriv f ((k : ℝ) + r)) := by
  have hσ : SigmaFinite ν := sigmaFinite_of_isBernsteinLevyMeasure hν
  dsimp only [phillipsLimitMeasure]
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_dirac' _ (by fun_prop),
    lintegral_withDensity_phillipsWeight_exp]
  simp only [NNReal.coe_zero, mul_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one, smul_eq_mul,
    mul_one]
  have hb_int : ENNReal.ofReal b = ∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal (Real.exp (-r) * b) := by
    nth_rw 1 [show b = ∫ r : ℝ in Ioi 0, Real.exp (-r) * b by
      rw [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]]
    exact ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_neg_Ioi 0).mul_const b)
      (Eventually.of_forall fun _ ↦ mul_nonneg (Real.exp_nonneg _) hb)
  rw [hb_int, ← lintegral_add_left (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hs_pos : 0 < (k : ℝ) + r := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) (mem_Ioi.mp hr)
  have hint_ν := integrable_mul_exp_neg_mul_of_integrable_min_one hν.integrable_min_one hs_pos
  rw [← ofReal_integral_eq_lintegral_ofReal hint_ν
      (Eventually.of_forall fun u ↦ mul_nonneg u.coe_nonneg (Real.exp_nonneg _)),
    ← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← ENNReal.ofReal_add (mul_nonneg (Real.exp_nonneg _) hb) (mul_nonneg (Real.exp_nonneg _)
      (integral_nonneg fun u ↦ mul_nonneg u.coe_nonneg (Real.exp_nonneg _)))]
  have hev : f =ᶠ[𝓝 ((k : ℝ) + r)] bernsteinLevyKhintchineExponent a b ν :=
    (hf_eq.mono Ioi_subset_Ici_self).eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hs_pos)
  rw [hev.deriv_eq, deriv_bernsteinLevyKhintchineExponent hν.integrable_min_one a b hs_pos]
  congr 1; ring

private lemma tendsto_laplaceTransform_phillipsMeasure {f : ℝ → ℝ} (hf : IsBernsteinFunction f)
    {a b : ℝ} (hb : 0 ≤ b) {ν : Measure ℝ≥0} (hν : IsBernsteinLevyMeasure ν)
    (hf_eq : Set.EqOn f (bernsteinLevyKhintchineExponent a b ν) (Ici 0)) (k : ℕ) :
    Tendsto (fun h : ℝ ↦ laplaceTransform (phillipsMeasure f h) (k : ℝ))
      (𝓝[>] 0) (𝓝 (laplaceTransform (phillipsLimitMeasure b ν) (k : ℝ))) := by
  have hfin_lim := isFiniteMeasure_phillipsLimitMeasure b hν
  let g_dom : ℝ → ℝ := fun r ↦ Real.exp (-r) * deriv f ((k : ℝ) + r)
  have hpos_kr : ∀ r ∈ Ioi (0 : ℝ), 0 < (k : ℝ) + r := fun _ hr ↦
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) (mem_Ioi.mp hr)
  have hg_meas : AEStronglyMeasurable g_dom (volume.restrict (Ioi (0 : ℝ))) :=
    ((Real.continuous_exp.comp continuous_neg).continuousOn.mul
      (hf.deriv_isCompletelyMonotoneOnIoi.contDiffOn.continuousOn.comp
        (continuousOn_const.add continuousOn_id) fun r hr ↦
          mem_Ioi.mpr (hpos_kr r hr))).aestronglyMeasurable measurableSet_Ioi
  have hh_meas : ∀ h : ℝ, AEStronglyMeasurable
      (fun r : ℝ ↦ g_dom r * Real.exp (-(h * f ((k : ℝ) + r)))) (volume.restrict (Ioi 0)) :=
    fun _ ↦ hg_meas.mul <| (Real.continuous_exp.continuousOn.comp ((continuousOn_const.mul
      (hf.continuousOn.comp (continuousOn_const.add continuousOn_id) fun r hr ↦
        mem_Ici.mpr (hpos_kr r hr).le)).neg) (mapsTo_univ _ _)).aestronglyMeasurable
      measurableSet_Ioi
  have hg_nn : ∀ᵐ r : ℝ ∂(volume.restrict (Ioi 0)), 0 ≤ g_dom r :=
    (ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦
      mul_nonneg (Real.exp_nonneg _) (hf.deriv_nonneg (hpos_kr r hr))
  have hg_int : Integrable g_dom (volume.restrict (Ioi 0)) := by
    refine ⟨hg_meas, (hasFiniteIntegral_iff_ofReal hg_nn).mpr ?_⟩
    rw [← lintegral_phillipsLimitMeasure_exp_eq hb hν hf_eq k,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul _ (Nat.cast_nonneg k))
        (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)]; exact ENNReal.ofReal_lt_top
  rw [laplaceTransform_apply, integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ Real.exp_nonneg _) (by fun_prop),
    lintegral_phillipsLimitMeasure_exp_eq hb hν hf_eq k,
    ← integral_eq_lintegral_of_nonneg_ae hg_nn hg_meas]
  refine (tendsto_integral_filter_of_dominated_convergence (bound := g_dom)
    (Eventually.of_forall hh_meas) ?_ hg_int ?_).congr' ?_
  · filter_upwards [self_mem_nhdsWithin] with h hh
    filter_upwards [hg_nn, ae_restrict_mem measurableSet_Ioi] with r hr_nn hr
    rw [Real.norm_of_nonneg (mul_nonneg hr_nn (Real.exp_nonneg _))]
    exact mul_le_of_le_one_right hr_nn (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg hh.le (hf.nonneg (hpos_kr r hr).le))))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
    have hc : Continuous fun h : ℝ ↦ g_dom r * Real.exp (-(h * f ((k : ℝ) + r))) := by fun_prop
    simpa only [zero_mul, neg_zero, Real.exp_zero, mul_one] using
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with h hh
    rw [laplaceTransform_apply, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ Real.exp_nonneg _) (by fun_prop),
      lintegral_phillipsMeasure_exp_eq hf hh k, ← integral_eq_lintegral_of_nonneg_ae
        (hg_nn.mono fun _ hr ↦ mul_nonneg hr (Real.exp_nonneg _)) (hh_meas h)]
end PhillipsMeasures

section PhillipsKernel
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
private noncomputable def genApply (T : StronglyContinuousSemigroup X) {x : X}
    (hx : x ∈ T.domain) : X := T.generator ⟨x, by rwa [T.generator_domain]⟩
variable (S : ContractionSemigroup X)
private noncomputable def phillipsKernel {x : X} (hx : x ∈ S.toStronglyContinuousSemigroup.domain)
    (u : ℝ≥0) : X :=
  if u = 0 then genApply S.toStronglyContinuousSemigroup hx
  else ((1 + (u : ℝ)) / (u : ℝ)) • (S u x - x)

private lemma smul_phillipsKernel_eq {x : X} (hx : x ∈ S.toStronglyContinuousSemigroup.domain)
    (u : ℝ≥0) : ((u : ℝ) / (1 + (u : ℝ))) • S.phillipsKernel hx u = S u x - x := by
  dsimp only [phillipsKernel]; split_ifs with hu
  · subst u; rw [NNReal.coe_zero, zero_div, zero_smul, ← toStronglyContinuousSemigroup_apply,
      S.toStronglyContinuousSemigroup.map_zero_apply, sub_self]
  · have hu_ne : (u : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hu
    have h1_ne : 1 + (u : ℝ) ≠ 0 := by positivity
    rw [smul_smul, show (u : ℝ) / (1 + (u : ℝ)) * ((1 + (u : ℝ)) / (u : ℝ)) = 1 by field_simp,
      one_smul]

private lemma integral_withDensity_phillipsWeight_kernel {x : X}
    (hx : x ∈ S.toStronglyContinuousSemigroup.domain) (ρ : Measure ℝ≥0) :
    ∫ u : ℝ≥0, S.phillipsKernel hx u ∂(ρ.withDensity phillipsWeight) =
      ∫ u : ℝ≥0, (S u x - x) ∂ρ := by
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_); dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg u.coe_nonneg (by positivity))]
  exact S.smul_phillipsKernel_eq hx u
end PhillipsKernel

section PhillipsGenerator
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  (S : ContractionSemigroup X)
private lemma norm_orbit_sub_le_mul_generator {x : X}
    (hx : x ∈ S.toStronglyContinuousSemigroup.domain) (u : ℝ≥0) :
    ‖S u x - x‖ ≤ (u : ℝ) * ‖genApply S.toStronglyContinuousSemigroup hx‖ := by
  let S₀ := S.toStronglyContinuousSemigroup; let Ax : X := genApply S₀ hx
  have hmvt := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ ↦ S₀.realOperator s x) (f' := fun s : ℝ ↦ S₀.realOperator s Ax) (C := ‖Ax‖)
    (fun s hs ↦ by
      dsimp only [Ax, genApply]; rw [← S₀.realOperator_generator_map ⟨x, hx⟩]
      exact S₀.realOperator_hasDerivWithinAt_Ici ⟨x, hx⟩ hs)
    (fun s _ ↦ ((S₀.realOperator s).le_opNorm Ax).trans <| by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (S.contracting_real s) (norm_nonneg Ax))
    (mem_Ici.mpr le_rfl) (mem_Ici.mpr u.coe_nonneg)
  simpa only [S₀, Ax, StronglyContinuousSemigroup.realOperator_coe,
    toStronglyContinuousSemigroup_apply, StronglyContinuousSemigroup.realOperator_zero_apply,
    sub_zero, Real.norm_of_nonneg u.coe_nonneg, mul_comm] using hmvt

/-- For `x ∈ D(A)` and `u ↦ min 1 u` `ν`-integrable, `u ↦ S u x - x` is Bochner `ν`-integrable. -/
theorem integrable_orbit_sub_of_integrable_min_one {ν : Measure ℝ≥0}
    (hν : Integrable (fun u : ℝ≥0 ↦ min 1 (u : ℝ)) ν) {x : X}
    (hx : x ∈ S.toStronglyContinuousSemigroup.domain) : Integrable (fun u : ℝ≥0 ↦ S u x - x) ν := by
  let C : ℝ := max ‖genApply S.toStronglyContinuousSemigroup hx‖ (2 * ‖x‖)
  refine (hν.const_mul C).mono' ((S.continuous_orbit x).sub continuous_const).aestronglyMeasurable
    (Eventually.of_forall fun u ↦ ?_)
  by_cases hu : (u : ℝ) ≤ 1
  · rw [min_eq_right hu, mul_comm C]
    exact (S.norm_orbit_sub_le_mul_generator hx u).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) u.coe_nonneg)
  · rw [min_eq_left (le_of_not_ge hu), mul_one]
    exact ((norm_sub_le _ _).trans (by linarith [S.norm_apply_le u x])).trans (le_max_right _ _)

/-- **Phillips' generator theorem, part (i).** For any Bernstein Lévy measure `ν` and `x ∈ D(A)`,
`u ↦ S u x - x` is Bochner `ν`-integrable. -/
theorem integrable_orbit_sub_of_isBernsteinLevyMeasure {ν : Measure ℝ≥0}
    (hν : IsBernsteinLevyMeasure ν) {x : X} (hx : x ∈ S.toStronglyContinuousSemigroup.domain) :
    Integrable (fun u : ℝ≥0 ↦ S u x - x) ν :=
  S.integrable_orbit_sub_of_integrable_min_one hν.integrable_min_one hx

private lemma continuous_phillipsKernel {x : X} (hx : x ∈ S.toStronglyContinuousSemigroup.domain) :
    Continuous (S.phillipsKernel hx) := by
  refine continuous_iff_continuousAt.mpr fun u₀ ↦ ?_
  by_cases hu₀ : u₀ = 0
  · subst u₀; rw [continuousAt_iff_punctured_nhds]
    have hcoe_lim : Tendsto ((↑) : ℝ≥0 → ℝ) (𝓝[≠] (0 : ℝ≥0)) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨(NNReal.continuous_coe.tendsto 0).mono_left
        nhdsWithin_le_nhds, Filter.Eventually.mono self_mem_nhdsWithin fun _ hu ↦
          mem_Ioi.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu))⟩
    have hgen := (S.toStronglyContinuousSemigroup.generator_tendsto ⟨x, hx⟩).comp hcoe_lim
    have h1 : Tendsto (fun u : ℝ≥0 ↦ 1 + (u : ℝ)) (𝓝[≠] 0) (𝓝 1) := by
      have hc : Continuous fun u : ℝ≥0 ↦ 1 + (u : ℝ) := continuous_const.add NNReal.continuous_coe
      simpa only [NNReal.coe_zero, add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hprod := h1.smul hgen; simp only [one_smul] at hprod
    rw [show S.phillipsKernel hx 0 = genApply S.toStronglyContinuousSemigroup hx by
      simp [phillipsKernel]]
    refine hprod.congr' ?_; filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ 0)
    simp only [phillipsKernel, hu, ↓reduceIte, Function.comp_apply,
      StronglyContinuousSemigroup.realOperator_coe, toStronglyContinuousSemigroup_apply,
      smul_smul, div_eq_mul_inv, one_mul]
  · have hscal : ContinuousAt (fun u : ℝ≥0 ↦ (1 + (u : ℝ)) / (u : ℝ)) u₀ :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (NNReal.coe_ne_zero.mpr hu₀)
    refine (hscal.smul ((S.continuous_orbit x).sub (continuous_const (y := x))).continuousAt
      ).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hu₀] with u (hu : u ≠ 0)
    simp only [phillipsKernel, hu, ↓reduceIte]; rfl

private lemma norm_phillipsKernel_le {x : X} (hx : x ∈ S.toStronglyContinuousSemigroup.domain)
    (u : ℝ≥0) :
    ‖S.phillipsKernel hx u‖ ≤ ‖genApply S.toStronglyContinuousSemigroup hx‖ + 2 * ‖x‖ := by
  let Ax : X := genApply S.toStronglyContinuousSemigroup hx
  dsimp only [phillipsKernel]; split_ifs with hu
  · linarith [norm_nonneg x]
  · have hu_pos : 0 < (u : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu)
    rw [show (1 + (u : ℝ)) / (u : ℝ) = (u : ℝ)⁻¹ + 1 by field_simp, add_smul, one_smul]
    calc ‖(u : ℝ)⁻¹ • (S u x - x) + (S u x - x)‖
        ≤ (u : ℝ)⁻¹ * ‖S u x - x‖ + ‖S u x - x‖ := (norm_add_le _ _).trans (by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le)])
      _ ≤ (u : ℝ)⁻¹ * ((u : ℝ) * ‖Ax‖) + (‖S u x‖ + ‖x‖) := add_le_add
          (mul_le_mul_of_nonneg_left (S.norm_orbit_sub_le_mul_generator hx u)
            (inv_nonneg.mpr hu_pos.le)) (norm_sub_le _ _)
      _ ≤ ‖Ax‖ + 2 * ‖x‖ := by rw [inv_mul_cancel_left₀ hu_pos.ne']; linarith [S.norm_apply_le u x]

private lemma tendsto_subordinate_genQuot {f : ℝ → ℝ} (hf : IsBernsteinFunction f) {a b : ℝ}
    (hb : 0 ≤ b) {ν : Measure ℝ≥0} (hν : IsBernsteinLevyMeasure ν)
    (hf_eq : Set.EqOn f (bernsteinLevyKhintchineExponent a b ν) (Ici 0))
    {x : X} (hx : x ∈ S.toStronglyContinuousSemigroup.domain) : Tendsto (fun h : ℝ ↦
        (1 / h) • ((S.subordinate hf).toStronglyContinuousSemigroup.realOperator h x - x))
      (𝓝[>] 0) (𝓝 (-(a • x) + b • genApply S.toStronglyContinuousSemigroup hx +
        ∫ u : ℝ≥0, (S u x - x) ∂ν)) := by
  have hfin_lim := isFiniteMeasure_phillipsLimitMeasure b hν
  let Ax : X := genApply S.toStronglyContinuousSemigroup hx
  let G : ℝ≥0 → X := S.phillipsKernel hx
  have hG_lim := tendsto_integral_of_tendsto_laplaceTransform_natCast
    (tendsto_laplaceTransform_phillipsMeasure hf hb hν hf_eq)
    (S.continuous_phillipsKernel hx) ⟨‖Ax‖ + 2 * ‖x‖, S.norm_phillipsKernel_le hx⟩
  have hG_lim_val : ∫ u : ℝ≥0, G u ∂(phillipsLimitMeasure b ν) =
      b • Ax + ∫ u : ℝ≥0, (S u x - x) ∂ν := by
    have h1 : IsFiniteMeasure (ENNReal.ofReal b • Measure.dirac (0 : ℝ≥0)) :=
      ⟨by simp [ENNReal.ofReal_lt_top]⟩
    have h2 := isFiniteMeasure_withDensity_phillipsWeight hν
    have hint : ∀ (ρ : Measure ℝ≥0) [IsFiniteMeasure ρ], Integrable G ρ := fun _ _ ↦
      (integrable_const (‖Ax‖ + 2 * ‖x‖)).mono'
        (S.continuous_phillipsKernel hx).aestronglyMeasurable
        (Eventually.of_forall (S.norm_phillipsKernel_le hx))
    dsimp only [phillipsLimitMeasure]
    rw [integral_add_measure (hint _) (hint _), integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal hb, show G 0 = Ax by simp [G, phillipsKernel, Ax],
      S.integral_withDensity_phillipsWeight_kernel hx]
  rw [hG_lim_val] at hG_lim
  have hf0 : f 0 = a := by rw [hf_eq (mem_Ici.mpr le_rfl), bernsteinLevyKhintchineExponent_zero]
  have hkill : Tendsto (fun h : ℝ ↦ ((Real.exp (-a * h) - 1) / h) • x) (𝓝[>] 0) (𝓝 (-(a • x))) := by
    simpa only [neg_smul] using
      ((Real.tendsto_exp_mul_sub_one_div (-a)).mono_left (nhdsGT_le_nhdsNE 0)).smul_const x
  have hsum := hkill.add hG_lim; rw [← add_assoc] at hsum; refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  have hG_h : ∫ u : ℝ≥0, G u ∂(phillipsMeasure f h) =
      (1 / h) • ∫ u : ℝ≥0, (S u x - x) ∂(subordinatorMeasure f h.toNNReal) := by
    dsimp only [phillipsMeasure, G]
    rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hh.le),
      S.integral_withDensity_phillipsWeight_kernel hx, one_div]
  have hrealOp : (S.subordinate hf).toStronglyContinuousSemigroup.realOperator h x =
      ∫ u : ℝ≥0, S u x ∂(subordinatorMeasure f h.toNNReal) := by
    rw [StronglyContinuousSemigroup.realOperator_def, toStronglyContinuousSemigroup_apply,
      subordinate_apply, subordinateOp_apply]
  have hsplit : (∫ u : ℝ≥0, S u x ∂(subordinatorMeasure f h.toNNReal)) - x =
      ((subordinatorMeasure f h.toNNReal).real univ - 1) • x +
        ∫ u : ℝ≥0, (S u x - x) ∂(subordinatorMeasure f h.toNNReal) := by
    rw [integral_sub (S.integrable_orbit x _) (integrable_const x), integral_const]; module
  rw [hG_h, hrealOp, hsplit, hf.subordinatorMeasure_real_univ h.toNNReal,
    Real.coe_toNNReal h hh.le, hf0, smul_add, smul_smul]; congr 2; field_simp

/-- Every vector in `D(A)` belongs to the generator domain `D(A^f)` of `S.subordinate hf`. -/
theorem mem_subordinate_domain {f : ℝ → ℝ} (hf : IsBernsteinFunction f) {x : X}
    (hx : x ∈ S.toStronglyContinuousSemigroup.domain) :
    x ∈ (S.subordinate hf).toStronglyContinuousSemigroup.domain := by
  obtain ⟨a, b, ν, -, hb, hν, hf_eq⟩ := hf.exists_eqOn_bernsteinLevyKhintchineExponent
  exact ((S.subordinate hf).toStronglyContinuousSemigroup.mem_domain_iff_tendsto x).mpr
    ⟨_, S.tendsto_subordinate_genQuot hf hb hν hf_eq hx⟩

/-- The generator domain `D(A)` of `S` is contained in `D(A^f)` for `S.subordinate hf`. -/
theorem subordinate_domain_ge {f : ℝ → ℝ} (hf : IsBernsteinFunction f) :
    S.toStronglyContinuousSemigroup.domain ≤
      (S.subordinate hf).toStronglyContinuousSemigroup.domain :=
  fun _ hx ↦ S.mem_subordinate_domain hf hx

/-- **Phillips' generator theorem, part (ii).** For a Bernstein function `f` agreeing on `[0, ∞)`
with `bernsteinLevyKhintchineExponent a b ν` (`0 ≤ b`, `IsBernsteinLevyMeasure ν`) and `x ∈ D(A)`,
`x ∈ D(A^f)` and `A^f x = -(a • x) + b • A x + ∫ u : ℝ≥0, (S u x - x) ∂ν`. -/
theorem generator_subordinate {f : ℝ → ℝ} (hf : IsBernsteinFunction f) {a b : ℝ} (hb : 0 ≤ b)
    {ν : Measure ℝ≥0} (hν : IsBernsteinLevyMeasure ν)
    (hf_eq : Set.EqOn f (bernsteinLevyKhintchineExponent a b ν) (Ici 0)) {x : X}
    (hx : x ∈ S.toStronglyContinuousSemigroup.domain) :
    (S.subordinate hf).toStronglyContinuousSemigroup.generator
        ⟨x, by
          rw [StronglyContinuousSemigroup.generator_domain]; exact S.mem_subordinate_domain hf hx⟩ =
      -(a • x) + b • S.toStronglyContinuousSemigroup.generator
        ⟨x, by rwa [StronglyContinuousSemigroup.generator_domain]⟩ + ∫ u : ℝ≥0, (S u x - x) ∂ν :=
  (S.subordinate hf).toStronglyContinuousSemigroup.generator_eq_of_tendsto
    (S.mem_subordinate_domain hf hx) (S.tendsto_subordinate_genQuot hf hb hν hf_eq hx)

/-- Specialization of `generator_subordinate` to `bernsteinLevyKhintchineExponent a b ν`. -/
theorem generator_subordinate_bernsteinLevyKhintchineExponent {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {ν : Measure ℝ≥0} (hν : IsBernsteinLevyMeasure ν) {x : X}
    (hx : x ∈ S.toStronglyContinuousSemigroup.domain) :
    ((S.subordinate (isBernsteinFunction_bernsteinLevyKhintchineExponent hν ha hb)
      ).toStronglyContinuousSemigroup).generator ⟨x, by
        rw [StronglyContinuousSemigroup.generator_domain]
        exact S.mem_subordinate_domain
          (isBernsteinFunction_bernsteinLevyKhintchineExponent hν ha hb) hx⟩ =
      -(a • x) + b • S.toStronglyContinuousSemigroup.generator
        ⟨x, by rwa [StronglyContinuousSemigroup.generator_domain]⟩ + ∫ u : ℝ≥0, (S u x - x) ∂ν :=
  S.generator_subordinate (isBernsteinFunction_bernsteinLevyKhintchineExponent hν ha hb) hb hν
    (Set.eqOn_refl _ _) hx
end PhillipsGenerator
end ContractionSemigroup
end TauCeti.Semigroups

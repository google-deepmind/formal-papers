module

public import PaperLib.Statistics.Semiparametric.TangentSpace.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Semiparametric Tangent Spaces and the Nonparametric Maximal Tangent

This module builds the semiparametric tangent cone and closed tangent space on top of DQM scores
from `PaperLib.Statistics.Semiparametric.TangentSpace.Basic`, proves that the full probability
model attains the maximal zero-mean tangent space via bounded rational tilting, and provides
nontrivial separation witnesses on `Bool`:

- The pathwise score cone `tangentSet M P`, the closed linear `semiparametricTangentSpace M P`,
  and their monotonicity, completeness, orthogonal projection instances, and singleton collapse.
- The maximal nonparametric probability model `probMeasureModel 𝒳`, whose tangent set and tangent
  space both coincide with `zeroMeanL2 P` via bounded rational tilting.
- Nontrivial separation witnesses on `Bool` under the symmetric Bernoulli law.

## Main declarations

- `MeasureTheory.tangentSet`, `MeasureTheory.semiparametricTangentSpace`: the collection of DQM
  scores of `M` at `P` and its closed linear span in `Lp ℝ 2 P`.
- `MeasureTheory.probMeasureModel`, `MeasureTheory.tangentSet_probMeasureModel`,
  `MeasureTheory.semiparametricTangentSpace_probMeasureModel`: the full probability model on `𝒳`
  attains the maximal zero-mean tangent space `zeroMeanL2 P`.
- `MeasureTheory.isProbabilityMeasure_symmBernoulliBool`,
  `MeasureTheory.exists_ne_zero_mem_zeroMeanL2_bool`,
  `MeasureTheory.semiparametricTangentSpace_singleton_lt_probMeasureModel_bool`,
  `MeasureTheory.exists_nontrivial_hasModelDQMScoreAt_bool`,
  `MeasureTheory.exists_not_hasDQMScoreAt_bool`,
  `MeasureTheory.exists_not_hasModelDQMScoreAt_bool`: separation and non-vacuity witnesses on
  `Bool`.
-/

@[expose] public section

open Filter
open scoped ENNReal Topology InnerProductSpace

namespace MeasureTheory

section SemiparametricTangentSpace

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The tangent set (score collection) of a statistical model $M$ at a probability
measure $P$, consisting of all $g \in L^2(P)$ realized as the DQM score of some path in
$M$ through $P$. -/
def tangentSet (M : Set (Measure 𝒳)) (P : Measure 𝒳) [IsProbabilityMeasure P] :
    Set (Lp ℝ 2 P) :=
  {g : Lp ℝ 2 P | ∃ P_path : ℝ → Measure 𝒳, HasModelDQMScoreAt M P_path P g}

/-- Definitional equality for `tangentSet`. -/
lemma tangentSet_def (M : Set (Measure 𝒳)) (P : Measure 𝒳) [IsProbabilityMeasure P] :
    tangentSet M P =
      {g : Lp ℝ 2 P | ∃ P_path : ℝ → Measure 𝒳, HasModelDQMScoreAt M P_path P g} :=
  rfl

/-- Membership in `tangentSet M P` is equivalent to the existence of a path in $M$ with
DQM score $g$ at $P$. -/
@[simp, grind =]
theorem mem_tangentSet_iff {M : Set (Measure 𝒳)} {P : Measure 𝒳} [IsProbabilityMeasure P]
    {g : Lp ℝ 2 P} :
    g ∈ tangentSet M P ↔ ∃ P_path : ℝ → Measure 𝒳, HasModelDQMScoreAt M P_path P g :=
  Iff.rfl

/-- Any score of a DQM path in $M$ at $P$ belongs to `tangentSet M P`. -/
theorem HasModelDQMScoreAt.mem_tangentSet {M : Set (Measure 𝒳)} {P_path : ℝ → Measure 𝒳}
    {P : Measure 𝒳} [IsProbabilityMeasure P] {g : Lp ℝ 2 P}
    (h : HasModelDQMScoreAt M P_path P g) :
    g ∈ tangentSet M P :=
  ⟨P_path, h⟩

/-- Every tangent score of $M$ at $P$ lies in the zero-mean subspace `zeroMeanL2 P`. -/
theorem tangentSet_subset_zeroMeanL2 (M : Set (Measure 𝒳)) (P : Measure 𝒳)
    [IsProbabilityMeasure P] :
    tangentSet M P ⊆ (zeroMeanL2 P : Set (Lp ℝ 2 P)) := by
  rintro g ⟨_, -, hg⟩
  exact hg.mem_zeroMeanL2

/-- Whenever $P \in M$, the zero function belongs to `tangentSet M P`. -/
theorem zero_mem_tangentSet {M : Set (Measure 𝒳)} {P : Measure 𝒳} [IsProbabilityMeasure P]
    (hP : P ∈ M) :
    (0 : Lp ℝ 2 P) ∈ tangentSet M P :=
  ⟨fun _ ↦ P, Eventually.of_forall fun _ ↦ hP, HasDQMScoreAt.const P⟩

/-- The tangent set `tangentSet M P` is a cone under real scalar multiplication. -/
theorem smul_mem_tangentSet {M : Set (Measure 𝒳)} {P : Measure 𝒳} [IsProbabilityMeasure P]
    {g : Lp ℝ 2 P} (hg : g ∈ tangentSet M P) (c : ℝ) :
    c • g ∈ tangentSet M P := by
  obtain ⟨P_path, hmem, hdqm⟩ := hg
  have hfun_cont : Continuous (fun s : ℝ ↦ c * s) := by fun_prop
  have hcont : Tendsto (fun s : ℝ ↦ c * s) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using hfun_cont.tendsto 0
  exact ⟨fun s ↦ P_path (c * s), hcont.eventually hmem, hdqm.reparam c⟩

/-- Larger statistical models have larger tangent sets at $P$. -/
theorem tangentSet_mono {M M' : Set (Measure 𝒳)} {P : Measure 𝒳} [IsProbabilityMeasure P]
    (h : M ⊆ M') :
    tangentSet M P ⊆ tangentSet M' P := by
  rintro g ⟨P_path, hpath⟩
  exact ⟨P_path, hpath.mono h⟩

/-- The tangent set of the singleton model $\{P\}$ at $P$ consists solely of $0$. -/
@[simp]
theorem tangentSet_singleton (P : Measure 𝒳) [IsProbabilityMeasure P] :
    tangentSet {P} P = {0} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr (zero_mem_tangentSet rfl))
  rintro g ⟨P_path, hmem, _, -, hlim⟩
  have hconst : HasDQMScoreAt (fun _ ↦ P) P g := by
    refine ⟨rfl, Eventually.of_forall fun _ ↦ inferInstance, hlim.congr' ?_⟩
    filter_upwards [nhdsWithin_le_nhds hmem] with t ht
    rw [Set.mem_singleton_iff.mp ht]
  exact Set.mem_singleton_iff.mpr (hconst.unique (HasDQMScoreAt.const P))

/-- The semiparametric tangent space of a model $M$ at a probability measure $P$,
defined as the $L^2(P)$-closure of the real linear span of `tangentSet M P`. -/
noncomputable def semiparametricTangentSpace (M : Set (Measure 𝒳)) (P : Measure 𝒳)
    [IsProbabilityMeasure P] : Submodule ℝ (Lp ℝ 2 P) :=
  (Submodule.span ℝ (tangentSet M P)).topologicalClosure

/-- Definitional equality for `semiparametricTangentSpace`. -/
lemma semiparametricTangentSpace_def (M : Set (Measure 𝒳)) (P : Measure 𝒳)
    [IsProbabilityMeasure P] :
    semiparametricTangentSpace M P = (Submodule.span ℝ (tangentSet M P)).topologicalClosure :=
  rfl

/-- The semiparametric tangent space is a closed subspace of $L^2(P)$. -/
theorem isClosed_semiparametricTangentSpace (M : Set (Measure 𝒳)) (P : Measure 𝒳)
    [IsProbabilityMeasure P] :
    IsClosed (semiparametricTangentSpace M P : Set (Lp ℝ 2 P)) :=
  Submodule.isClosed_topologicalClosure _

/-- As a closed subspace of $L^2(P)$, `semiparametricTangentSpace M P` is complete. -/
instance instCompleteSpaceSemiparametricTangentSpace (M : Set (Measure 𝒳)) (P : Measure 𝒳)
    [IsProbabilityMeasure P] : CompleteSpace (semiparametricTangentSpace M P) :=
  (isClosed_semiparametricTangentSpace M P).completeSpace_coe

/-- The closed Hilbert subspace `semiparametricTangentSpace M P` admits an orthogonal projection. -/
instance instHasOrthogonalProjectionSemiparametricTangentSpace (M : Set (Measure 𝒳))
    (P : Measure 𝒳) [IsProbabilityMeasure P] :
    (semiparametricTangentSpace M P).HasOrthogonalProjection :=
  inferInstance

/-- The tangent set `tangentSet M P` is contained in `semiparametricTangentSpace M P`. -/
theorem tangentSet_subset_semiparametricTangentSpace (M : Set (Measure 𝒳)) (P : Measure 𝒳)
    [IsProbabilityMeasure P] :
    tangentSet M P ⊆ (semiparametricTangentSpace M P : Set (Lp ℝ 2 P)) :=
  Submodule.subset_span.trans (Submodule.le_topologicalClosure _)

/-- Any element of `tangentSet M P` belongs to `semiparametricTangentSpace M P`. -/
theorem mem_semiparametricTangentSpace_of_mem_tangentSet {M : Set (Measure 𝒳)} {P : Measure 𝒳}
    [IsProbabilityMeasure P] {g : Lp ℝ 2 P} (hg : g ∈ tangentSet M P) :
    g ∈ semiparametricTangentSpace M P :=
  tangentSet_subset_semiparametricTangentSpace M P hg

/-- Every semiparametric tangent space at $P$ is a subspace of `zeroMeanL2 P`. -/
theorem semiparametricTangentSpace_le_zeroMeanL2 (M : Set (Measure 𝒳)) (P : Measure 𝒳)
    [IsProbabilityMeasure P] :
    semiparametricTangentSpace M P ≤ zeroMeanL2 P :=
  Submodule.topologicalClosure_minimal _
    (Submodule.span_le.mpr (tangentSet_subset_zeroMeanL2 M P))
    (isClosed_zeroMeanL2 P)

/-- Monotonicity of `semiparametricTangentSpace` with respect to the statistical model $M$. -/
theorem semiparametricTangentSpace_mono {M M' : Set (Measure 𝒳)} {P : Measure 𝒳}
    [IsProbabilityMeasure P] (h : M ⊆ M') :
    semiparametricTangentSpace M P ≤ semiparametricTangentSpace M' P :=
  Submodule.topologicalClosure_mono (Submodule.span_mono (tangentSet_mono h))

/-- The semiparametric tangent space of the degenerate singleton model $\{P\}$ at $P$ is trivial. -/
@[simp]
theorem semiparametricTangentSpace_singleton (P : Measure 𝒳) [IsProbabilityMeasure P] :
    semiparametricTangentSpace {P} P = ⊥ := by
  rw [semiparametricTangentSpace_def, tangentSet_singleton, Submodule.span_zero_singleton]
  exact IsClosed.submodule_topologicalClosure_eq isClosed_singleton

end SemiparametricTangentSpace

section ProbMeasureModel

/-- The nonparametric statistical model consisting of all probability measures on $\mathcal{X}$. -/
def probMeasureModel (𝒳 : Type*) [MeasurableSpace 𝒳] : Set (Measure 𝒳) :=
  {Q : Measure 𝒳 | IsProbabilityMeasure Q}

/-- Definitional equality for `probMeasureModel`. -/
lemma probMeasureModel_def (𝒳 : Type*) [MeasurableSpace 𝒳] :
    probMeasureModel 𝒳 = {Q : Measure 𝒳 | IsProbabilityMeasure Q} :=
  rfl

end ProbMeasureModel

section NonparametricMaximalTangent

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- A measure $Q$ belongs to `probMeasureModel 𝒳` if and only if $Q$ is a probability measure. -/
@[simp, grind =]
theorem mem_probMeasureModel_iff {Q : Measure 𝒳} :
    Q ∈ probMeasureModel 𝒳 ↔ IsProbabilityMeasure Q :=
  Iff.rfl

private noncomputable def tiltFn (u : ℝ) : ℝ :=
  1 + u / (1 + u ^ 2)

private lemma tiltFn_zero : tiltFn 0 = 1 := by
  simp [tiltFn]

private lemma continuous_tiltFn : Continuous tiltFn := by
  change Continuous fun u : ℝ ↦ 1 + u / (1 + u ^ 2)
  fun_prop (disch := intro u; positivity)

private lemma tiltFn_bounds (u : ℝ) : 1 / 2 ≤ tiltFn u ∧ tiltFn u ≤ 3 / 2 := by
  have hden : 0 < 1 + u ^ 2 := by positivity
  rw [tiltFn]
  constructor
  · rw [← sub_nonneg]
    have h_eq : 1 + u / (1 + u ^ 2) - 1 / 2 = (1 + u) ^ 2 / (2 * (1 + u ^ 2)) := by
      field_simp; ring
    rw [h_eq]
    positivity
  · rw [← sub_nonneg]
    have h_eq : 3 / 2 - (1 + u / (1 + u ^ 2)) = (1 - u) ^ 2 / (2 * (1 + u ^ 2)) := by
      field_simp; ring
    rw [h_eq]
    positivity

private lemma abs_tiltFn_sub_one_sub_le (u : ℝ) : |tiltFn u - 1 - u| ≤ u ^ 2 := by
  have hden : 0 < 1 + u ^ 2 := by positivity
  have h_eq : tiltFn u - 1 - u = -(u ^ 2 * u) / (1 + u ^ 2) := by
    rw [tiltFn]; field_simp; ring
  rw [h_eq, abs_div, abs_neg, abs_mul, abs_sq, abs_of_pos hden, div_le_iff₀ hden]
  have hu_le : |u| ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg (1 - |u|), sq_abs u]
  nlinarith [sq_nonneg u]

private lemma sqrt_tiltFn_sub_one_eq (u : ℝ) :
    √(tiltFn u) - 1 = u / ((1 + u ^ 2) * (√(tiltFn u) + 1)) := by
  have hpos : 0 ≤ tiltFn u := by linarith [(tiltFn_bounds u).1]
  have hden1 : 0 < 1 + u ^ 2 := by positivity
  have hden2 : 0 < √(tiltFn u) + 1 := by positivity
  have hprod : (√(tiltFn u) - 1) * (√(tiltFn u) + 1) = u / (1 + u ^ 2) := by
    calc (√(tiltFn u) - 1) * (√(tiltFn u) + 1)
        = √(tiltFn u) ^ 2 - 1 := by ring
      _ = tiltFn u - 1 := by rw [Real.sq_sqrt hpos]
      _ = u / (1 + u ^ 2) := by rw [tiltFn]; ring
  rw [eq_div_iff (mul_pos hden1 hden2).ne']
  calc (√(tiltFn u) - 1) * ((1 + u ^ 2) * (√(tiltFn u) + 1))
      = (1 + u ^ 2) * ((√(tiltFn u) - 1) * (√(tiltFn u) + 1)) := by ring
    _ = (1 + u ^ 2) * (u / (1 + u ^ 2)) := by rw [hprod]
    _ = u := by field_simp

private lemma abs_sqrt_tiltFn_sub_one_le (u : ℝ) : |√(tiltFn u) - 1| ≤ |u| := by
  rw [sqrt_tiltFn_sub_one_eq, abs_div]
  have hden : 1 ≤ (1 + u ^ 2) * (√(tiltFn u) + 1) := by
    have h1 : 1 ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg u]
    have h2 : 1 ≤ √(tiltFn u) + 1 := by linarith [Real.sqrt_nonneg (tiltFn u)]
    nlinarith
  have hden_pos : 0 < (1 + u ^ 2) * (√(tiltFn u) + 1) := by linarith
  rw [abs_of_pos hden_pos]
  exact div_le_self (abs_nonneg u) hden

private lemma normConst_bounds {P : Measure 𝒳} [IsProbabilityMeasure P] (g : Lp ℝ 2 P) (t : ℝ) :
    let ψ : 𝒳 → ℝ := fun x ↦ tiltFn (t * g x)
    Integrable ψ P ∧ 1 / 2 ≤ ∫ x, ψ x ∂P ∧ ∫ x, ψ x ∂P ≤ 3 / 2 := by
  intro ψ
  have hg_meas : Measurable (g : 𝒳 → ℝ) := g.val.measurable
  have hψ_meas : Measurable ψ := continuous_tiltFn.measurable.comp (measurable_const.mul hg_meas)
  have hψ_int : Integrable ψ P :=
    (integrable_const (3 / 2 : ℝ)).mono' hψ_meas.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        obtain ⟨hl, hu⟩ := tiltFn_bounds (t * g x)
        rw [Real.norm_of_nonneg (by linarith)]
        exact hu)
  refine ⟨hψ_int, ?_, ?_⟩
  · calc (1 / 2 : ℝ) = ∫ _ : 𝒳, (1 / 2 : ℝ) ∂P := by simp [probReal_univ]
      _ ≤ ∫ x, ψ x ∂P := integral_mono (integrable_const _) hψ_int fun x ↦ (tiltFn_bounds _).1
  · calc ∫ x, ψ x ∂P ≤ ∫ _ : 𝒳, (3 / 2 : ℝ) ∂P :=
          integral_mono hψ_int (integrable_const _) fun x ↦ (tiltFn_bounds _).2
      _ = 3 / 2 := by simp [probReal_univ]

private lemma normConst_sub_one_le {P : Measure 𝒳} [IsProbabilityMeasure P] {g : Lp ℝ 2 P}
    (hg0 : ∫ x, g x ∂P = 0) (t : ℝ) :
    |(∫ x, tiltFn (t * g x) ∂P) - 1| ≤ t ^ 2 * ∫ x, g x ^ 2 ∂P := by
  let ψ : 𝒳 → ℝ := fun x ↦ tiltFn (t * g x)
  have hψ_int : Integrable ψ P := (normConst_bounds g t).1
  have hg_int : Integrable g P := (Lp.memLp g).integrable one_le_two
  have hg2_int : Integrable (fun x ↦ g x ^ 2) P := (Lp.memLp g).integrable_sq
  have h_eq : (∫ x, ψ x ∂P) - 1 = ∫ x, (ψ x - 1 - t * g x) ∂P := by
    have h1 : Integrable (fun _ : 𝒳 ↦ (1 : ℝ)) P := integrable_const 1
    have hψ1 : Integrable (fun x ↦ ψ x - 1) P := hψ_int.sub h1
    have htg : Integrable (fun x ↦ t * g x) P := hg_int.const_mul t
    rw [integral_sub hψ1 htg, integral_sub hψ_int h1, integral_const_mul, hg0, mul_zero, sub_zero]
    simp [probReal_univ]
  rw [h_eq, ← Real.norm_eq_abs]
  calc ‖∫ x, (ψ x - 1 - t * g x) ∂P‖
      ≤ ∫ x, ‖ψ x - 1 - t * g x‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ x, t ^ 2 * g x ^ 2 ∂P := by
        refine integral_mono ((hψ_int.sub (integrable_const 1)).sub (hg_int.const_mul t)).norm
          (hg2_int.const_mul (t ^ 2)) fun x ↦ ?_
        rw [Real.norm_eq_abs]
        calc |ψ x - 1 - t * g x| ≤ (t * g x) ^ 2 := abs_tiltFn_sub_one_sub_le (t * g x)
          _ = t ^ 2 * g x ^ 2 := by ring
    _ = t ^ 2 * ∫ x, g x ^ 2 ∂P := integral_const_mul _ _

private lemma sqrt_inv_normConst_sub_one_le {c K t : ℝ} (hc_pos : 1 / 2 ≤ c)
    (hc_sub : |c - 1| ≤ t ^ 2 * K) :
    |√(c⁻¹) - 1| ≤ 2 * t ^ 2 * K := by
  have hden_pos : 1 / 2 ≤ c * (√(c⁻¹) + 1) := by nlinarith [Real.sqrt_nonneg (c⁻¹)]
  have h_id : (√(c⁻¹) - 1) * (c * (√(c⁻¹) + 1)) = 1 - c := by
    have hinv_nonneg : 0 ≤ c⁻¹ := by positivity
    have hc_ne : c ≠ 0 := by linarith
    calc (√(c⁻¹) - 1) * (c * (√(c⁻¹) + 1))
        = c * (√(c⁻¹) ^ 2 - 1) := by ring
      _ = c * (c⁻¹ - 1) := by rw [Real.sq_sqrt hinv_nonneg]
      _ = 1 - c := by field_simp
  have habs := congrArg abs h_id
  have hden0 : 0 < c * (√(c⁻¹) + 1) := by linarith
  rw [abs_mul, abs_of_pos hden0, abs_sub_comm 1 c] at habs
  nlinarith [abs_nonneg (√(c⁻¹) - 1)]

private lemma tendsto_tiltFn_diff_quot (y : ℝ) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (√(tiltFn (t * y)) - 1 - (t / 2) * y)) (𝓝[≠] 0) (𝓝 0) := by
  have hlim_t : Tendsto (fun t : ℝ ↦ t) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlim_u : Tendsto (fun t : ℝ ↦ t * y) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [zero_mul] using hlim_t.mul_const y
  have hlim_sqrt : Tendsto (fun t : ℝ ↦ √(tiltFn (t * y))) (𝓝[≠] 0) (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ ↦ tiltFn (t * y)) (𝓝[≠] 0) (𝓝 1) := by
      simpa only [Function.comp_def, tiltFn_zero] using (continuous_tiltFn.tendsto 0).comp hlim_u
    simpa only [Function.comp_def, Real.sqrt_one] using (Real.continuous_sqrt.tendsto 1).comp h1
  have hlim_den :
      Tendsto (fun t : ℝ ↦ (1 + (t * y) ^ 2) * (√(tiltFn (t * y)) + 1)) (𝓝[≠] 0) (𝓝 2) := by
    have hd1 : Tendsto (fun t : ℝ ↦ 1 + (t * y) ^ 2) (𝓝[≠] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hlim_u.pow 2)
    have hd2 : Tendsto (fun t : ℝ ↦ √(tiltFn (t * y)) + 1) (𝓝[≠] 0) (𝓝 2) := by
      simpa only [one_add_one_eq_two] using hlim_sqrt.add (tendsto_const_nhds (x := (1 : ℝ)))
    simpa only [one_mul] using hd1.mul hd2
  have hlim_alt : Tendsto
      (fun t : ℝ ↦ y / ((1 + (t * y) ^ 2) * (√(tiltFn (t * y)) + 1)) - (1 / 2) * y)
      (𝓝[≠] 0) (𝓝 0) := by
    have hdiv : Tendsto (fun t : ℝ ↦ y / ((1 + (t * y) ^ 2) * (√(tiltFn (t * y)) + 1)))
        (𝓝[≠] 0) (𝓝 (y / 2)) :=
      (tendsto_const_nhds (x := y)).div hlim_den two_ne_zero
    have htarget : y / 2 - (1 / 2) * y = 0 := by ring
    simpa only [htarget] using hdiv.sub (tendsto_const_nhds (x := (1 / 2) * y))
  refine hlim_alt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht_ne
  have ht0 : t ≠ 0 := ht_ne
  rw [sqrt_tiltFn_sub_one_eq (t * y)]
  field_simp [ht0]

/-- For the full nonparametric model `probMeasureModel 𝒳`, every zero-mean function in $L^2(P)$ is
realized as the DQM score of a smooth bounded-tilting path of probability measures through $P$, so
`tangentSet (probMeasureModel 𝒳) P` equals `zeroMeanL2 P`. -/
theorem tangentSet_probMeasureModel (P : Measure 𝒳) [IsProbabilityMeasure P] :
    tangentSet (probMeasureModel 𝒳) P = (zeroMeanL2 P : Set (Lp ℝ 2 P)) := by
  refine Set.Subset.antisymm (tangentSet_subset_zeroMeanL2 (probMeasureModel 𝒳) P) ?_
  intro g hg
  have hg0 : ∫ x, g x ∂P = 0 := mem_zeroMeanL2_iff.mp hg
  have hg_meas : Measurable (g : 𝒳 → ℝ) := g.val.measurable
  have hg2_int : Integrable (fun x ↦ g x ^ 2) P := (Lp.memLp g).integrable_sq
  let ψ : ℝ → 𝒳 → ℝ := fun t x ↦ tiltFn (t * g x)
  have hψ_meas : ∀ t : ℝ, Measurable (ψ t) := fun t ↦
    continuous_tiltFn.measurable.comp (measurable_const.mul hg_meas)
  let c : ℝ → ℝ := fun t ↦ ∫ x, ψ t x ∂P
  have hc0 : c 0 = 1 := by simp [c, ψ, tiltFn_zero, probReal_univ]
  have hc_bounds : ∀ t : ℝ, 1 / 2 ≤ c t ∧ c t ≤ 3 / 2 := fun t ↦
    ⟨(normConst_bounds g t).2.1, (normConst_bounds g t).2.2⟩
  let ρ : ℝ → 𝒳 → ℝ := fun t x ↦ (c t)⁻¹ * ψ t x
  let P_path : ℝ → Measure 𝒳 := fun t ↦ P.withDensity fun x ↦ ENNReal.ofReal (ρ t x)
  have hρ_nonneg : ∀ t x, 0 ≤ ρ t x := fun t x ↦
    mul_nonneg (inv_nonneg.mpr (by linarith [(hc_bounds t).1]))
      (by linarith [(tiltFn_bounds (t * g x)).1])
  have hρ_meas : ∀ t, Measurable (ρ t) := fun t ↦ measurable_const.mul (hψ_meas t)
  have hpath_prob : ∀ t : ℝ, IsProbabilityMeasure (P_path t) := fun t ↦ by
    refine ⟨?_⟩
    have hc_ne : c t ≠ 0 := by linarith [(hc_bounds t).1]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal ((normConst_bounds g t).1.const_mul (c t)⁻¹)
        (ae_of_all _ (hρ_nonneg t)),
      integral_const_mul, inv_mul_cancel₀ hc_ne, ENNReal.ofReal_one]
  have hpath0 : P_path 0 = P := by
    have h1 : (fun x ↦ ENNReal.ofReal (ρ 0 x)) = 1 := by ext x; simp [ρ, hc0, ψ, tiltFn_zero]
    dsimp only [P_path]; rw [h1, withDensity_one]
  refine ⟨P_path, Eventually.of_forall hpath_prob, hpath0, Eventually.of_forall hpath_prob, ?_⟩
  let Φ : ℝ → 𝒳 → ℝ := fun t x ↦ t⁻¹ * (√(ρ t x) - 1 - (t / 2) * g x)
  have h_rem_eq : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      t⁻¹ ^ 2 * dqmRemainderSq P (P_path t) t g = ∫ x, Φ t x ^ 2 ∂P := by
    filter_upwards [self_mem_nhdsWithin] with t _
    have : IsProbabilityMeasure (P_path t) := hpath_prob t
    rw [dqmRemainderSq_eq_integral_of_ac Measure.AbsolutelyContinuous.rfl
      (withDensity_absolutelyContinuous _ _) t g, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_self P,
      Measure.rnDeriv_withDensity P (hρ_meas t).ennreal_ofReal] with x hxP hxQ
    change P.rnDeriv P x = 1 at hxP
    rw [hxP, hxQ, ENNReal.toReal_one, Real.sqrt_one, mul_one,
      ENNReal.toReal_ofReal (hρ_nonneg t x)]
    dsimp [Φ]; ring
  refine (tendsto_congr' h_rem_eq).mpr ?_
  let K : ℝ := ∫ y, g y ^ 2 ∂P
  have h_a_bound : ∀ t : ℝ, |√((c t)⁻¹) - 1| ≤ 2 * t ^ 2 * K := fun t ↦
    sqrt_inv_normConst_sub_one_le (hc_bounds t).1 (normConst_sub_one_le hg0 t)
  have hlim_a : Tendsto (fun t : ℝ ↦ t⁻¹ * (√((c t)⁻¹) - 1)) (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ 2 * |t| * K) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht_ne
      rw [Real.norm_eq_abs, abs_mul, abs_inv]
      have h1 := mul_le_mul_of_nonneg_left (h_a_bound t) (inv_nonneg.mpr (abs_nonneg t))
      have ht_abs : |t| ≠ 0 := abs_ne_zero.mpr ht_ne
      have h2 : |t|⁻¹ * (2 * t ^ 2 * K) = 2 * |t| * K := by rw [← sq_abs t]; field_simp [ht_abs]
      linarith
    · have h_abs : Tendsto (fun t : ℝ ↦ |t|) (𝓝[≠] 0) (𝓝 0) := by
        simpa only [abs_zero] using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      simpa only [mul_zero, zero_mul] using (h_abs.const_mul 2).mul_const K
  let bound : 𝒳 → ℝ := fun x ↦ 32 * K ^ 2 + (9 / 2) * g x ^ 2
  have hbound_int : Integrable bound P :=
    (integrable_const (32 * K ^ 2)).add (hg2_int.const_mul (9 / 2))
  have hF_meas : ∀ᶠ t in 𝓝[≠] (0 : ℝ), AEStronglyMeasurable (fun x ↦ Φ t x ^ 2) P :=
    Eventually.of_forall fun t ↦
      ((measurable_const.mul (((Real.continuous_sqrt.measurable.comp (hρ_meas t)).sub
        measurable_const).sub (measurable_const.mul hg_meas))).pow_const 2).aestronglyMeasurable
  have h_dom : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ᵐ x ∂P, ‖Φ t x ^ 2‖ ≤ bound x := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one),
      self_mem_nhdsWithin] with t ht_ball ht_ne
    have ht_le1 : |t| ≤ 1 := by
      have hd : dist t 0 < 1 := Metric.mem_ball.mp ht_ball
      rw [Real.dist_eq, sub_zero] at hd; exact hd.le
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hinv_pos : 0 ≤ (c t)⁻¹ := inv_nonneg.mpr (by linarith [(hc_bounds t).1])
    set p₁ := t⁻¹ * (√((c t)⁻¹) - 1) * √(ψ t x)
    set p₂ := t⁻¹ * (√(ψ t x) - 1 - (t / 2) * g x)
    have hΦ_split : Φ t x = p₁ + p₂ := by dsimp [Φ, p₁, p₂]; rw [Real.sqrt_mul hinv_pos]; ring
    have hψ_le2 : √(ψ t x) ≤ 2 := by
      calc √(ψ t x) ≤ √(2 ^ 2) := Real.sqrt_le_sqrt (by linarith [(tiltFn_bounds (t * g x)).2])
        _ = 2 := Real.sqrt_sq (by norm_num)
    have hp₁_abs : |p₁| ≤ 4 * K := by
      have hK_nonneg : 0 ≤ K := integral_nonneg fun _ ↦ sq_nonneg _
      have ha_t : |t⁻¹ * (√((c t)⁻¹) - 1)| ≤ 2 * K := by
        rw [abs_mul, abs_inv]
        have h1 := mul_le_mul_of_nonneg_left (h_a_bound t) (inv_nonneg.mpr (abs_nonneg t))
        have ht_abs : |t| ≠ 0 := abs_ne_zero.mpr ht_ne
        have h2 : |t|⁻¹ * (2 * t ^ 2 * K) = 2 * |t| * K := by rw [← sq_abs t]; field_simp [ht_abs]
        nlinarith
      rw [show p₁ = (t⁻¹ * (√((c t)⁻¹) - 1)) * √(ψ t x) from rfl, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      nlinarith [abs_nonneg (t⁻¹ * (√((c t)⁻¹) - 1))]
    have hp₂_abs : |p₂| ≤ (3 / 2) * |g x| := by
      have ht0 : t ≠ 0 := ht_ne
      have hsub : p₂ = t⁻¹ * (√(ψ t x) - 1) - (1 / 2) * g x := by dsimp [p₂]; field_simp [ht0]
      rw [hsub]
      have hterm1 : |t⁻¹ * (√(ψ t x) - 1)| ≤ |g x| := by
        rw [abs_mul, abs_inv]
        have hle := mul_le_mul_of_nonneg_left
          (abs_sqrt_tiltFn_sub_one_le (t * g x)) (inv_nonneg.mpr (abs_nonneg t))
        rwa [abs_mul, inv_mul_cancel_left₀ (abs_ne_zero.mpr ht0)] at hle
      have htri := abs_sub (t⁻¹ * (√(ψ t x) - 1)) ((1 / 2) * g x)
      have hhalf : |(1 / 2 : ℝ) * g x| = (1 / 2) * |g x| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith
    have hp₁_sq : p₁ ^ 2 ≤ (4 * K) ^ 2 := by
      rw [← sq_abs p₁]; exact pow_le_pow_left₀ (abs_nonneg _) hp₁_abs 2
    have hp₂_sq : p₂ ^ 2 ≤ (9 / 4) * g x ^ 2 := by
      have hsq : ((3 / 2) * |g x|) ^ 2 = (9 / 4) * g x ^ 2 := by
        calc ((3 / 2) * |g x|) ^ 2 = (9 / 4) * |g x| ^ 2 := by ring
          _ = (9 / 4) * g x ^ 2 := by rw [sq_abs]
      rw [← sq_abs p₂, ← hsq]; exact pow_le_pow_left₀ (abs_nonneg _) hp₂_abs 2
    rw [hΦ_split]; dsimp [bound]; nlinarith [sq_nonneg (p₁ - p₂), hp₁_sq, hp₂_sq]
  have h_pt_lim : ∀ᵐ x ∂P, Tendsto (fun t ↦ Φ t x ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    refine ae_of_all _ fun x ↦ ?_
    have hlim_t : Tendsto (fun t : ℝ ↦ t) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hlim_u : Tendsto (fun t : ℝ ↦ t * g x) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [zero_mul] using hlim_t.mul_const (g x)
    have hlim_sqrt_ψ : Tendsto (fun t : ℝ ↦ √(ψ t x)) (𝓝[≠] 0) (𝓝 1) := by
      have h1 : Tendsto (fun t : ℝ ↦ ψ t x) (𝓝[≠] 0) (𝓝 1) := by
        simpa only [Function.comp_def, tiltFn_zero] using (continuous_tiltFn.tendsto 0).comp hlim_u
      simpa only [Function.comp_def, Real.sqrt_one] using (Real.continuous_sqrt.tendsto 1).comp h1
    have hlim_p₁ : Tendsto (fun t : ℝ ↦ t⁻¹ * (√((c t)⁻¹) - 1) * √(ψ t x)) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [zero_mul] using hlim_a.mul hlim_sqrt_ψ
    have hlim_sum : Tendsto
        (fun t : ℝ ↦ t⁻¹ * (√((c t)⁻¹) - 1) * √(ψ t x) +
          t⁻¹ * (√(ψ t x) - 1 - (t / 2) * g x)) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [add_zero] using hlim_p₁.add (tendsto_tiltFn_diff_quot (g x))
    have hlim_Φ : Tendsto (fun t : ℝ ↦ Φ t x) (𝓝[≠] 0) (𝓝 0) := by
      refine hlim_sum.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      have hinv_pos : 0 ≤ (c t)⁻¹ := inv_nonneg.mpr (by linarith [(hc_bounds t).1])
      dsimp [Φ]; rw [Real.sqrt_mul hinv_pos (ψ t x)]; ring
    simpa using hlim_Φ.pow 2
  simpa using tendsto_integral_filter_of_dominated_convergence bound hF_meas h_dom hbound_int
    h_pt_lim

/-- The semiparametric tangent space of the full probability model `probMeasureModel 𝒳` at any
probability measure $P$ is the entire zero-mean Hilbert space `zeroMeanL2 P`. -/
@[simp]
theorem semiparametricTangentSpace_probMeasureModel (P : Measure 𝒳) [IsProbabilityMeasure P] :
    semiparametricTangentSpace (probMeasureModel 𝒳) P = zeroMeanL2 P := by
  refine le_antisymm (semiparametricTangentSpace_le_zeroMeanL2 (probMeasureModel 𝒳) P) ?_
  calc zeroMeanL2 P
      = Submodule.span ℝ (zeroMeanL2 P : Set (Lp ℝ 2 P)) := (Submodule.span_eq _).symm
    _ = Submodule.span ℝ (tangentSet (probMeasureModel 𝒳) P) := by
        rw [tangentSet_probMeasureModel]
    _ ≤ semiparametricTangentSpace (probMeasureModel 𝒳) P :=
        Submodule.le_topologicalClosure _

end NonparametricMaximalTangent

section SeparationWitnesses

/-- The symmetric Bernoulli measure $\frac{1}{2}\delta_{\mathrm{true}} +
\frac{1}{2}\delta_{\mathrm{false}}$ on `Bool` is a probability measure. -/
theorem isProbabilityMeasure_symmBernoulliBool :
    IsProbabilityMeasure
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false) := by
  refine ⟨?_⟩
  simp [ENNReal.inv_two_add_inv_two]

/-- Local `IsProbabilityMeasure` instance for the symmetric Bernoulli measure on `Bool`. -/
local instance instIsProbabilityMeasureSymmBernoulliBool :
    IsProbabilityMeasure
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false) :=
  isProbabilityMeasure_symmBernoulliBool

private lemma integral_indicatorConstLp_one_eq {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Measure 𝒳) [IsFiniteMeasure P] {s : Set 𝒳} (hs : MeasurableSet s) :
    ∫ x, indicatorConstLp 2 hs (measure_ne_top P s) (1 : ℝ) x ∂P = P.real s := by
  have h1 := L2.inner_indicatorConstLp_one (𝕜 := ℝ)
    MeasurableSet.univ (measure_ne_top P Set.univ)
    (indicatorConstLp 2 hs (measure_ne_top P s) (1 : ℝ))
  have h2 := L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (μ := P)
    MeasurableSet.univ hs
  rw [setIntegral_univ] at h1
  rw [Set.univ_inter] at h2
  exact h1.symm.trans h2

private lemma symmBernoulli_real_true :
    ((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false).real {true} =
      2⁻¹ := by
  simp [measureReal_def]

private lemma symmBernoulli_real_false :
    ((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false).real {false} =
      2⁻¹ := by
  simp [measureReal_def]

/-- Under the symmetric Bernoulli measure $P$ on `Bool`, there exists a nonzero centered score
$g \in L^2_0(P)$. -/
theorem exists_ne_zero_mem_zeroMeanL2_bool :
    let P : Measure Bool :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
    ∃ g : Lp ℝ 2 P, g ≠ 0 ∧ g ∈ zeroMeanL2 P := by
  intro P
  have hm_t : MeasurableSet ({true} : Set Bool) := MeasurableSet.singleton true
  have hm_f : MeasurableSet ({false} : Set Bool) := MeasurableSet.singleton false
  let u_t : Lp ℝ 2 P := indicatorConstLp 2 hm_t (measure_ne_top P {true}) (1 : ℝ)
  let u_f : Lp ℝ 2 P := indicatorConstLp 2 hm_f (measure_ne_top P {false}) (1 : ℝ)
  refine ⟨u_t - u_f, ?_, ?_⟩
  · intro h_eq
    have h_inner : ⟪u_t, u_t - u_f⟫_ℝ = 0 := by rw [h_eq, inner_zero_right]
    have h_disj : ({true} : Set Bool) ∩ {false} = ∅ := by ext b; simp
    rw [inner_sub_right, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one hm_t hm_t,
      L2.real_inner_indicatorConstLp_one_indicatorConstLp_one hm_t hm_f,
      Set.inter_self, h_disj, measureReal_empty, sub_zero, symmBernoulli_real_true] at h_inner
    norm_num at h_inner
  · rw [mem_zeroMeanL2_iff, integral_congr_ae (Lp.coeFn_sub u_t u_f)]
    change ∫ x, (u_t x - u_f x) ∂P = 0
    rw [integral_sub ((Lp.memLp u_t).integrable one_le_two) ((Lp.memLp u_f).integrable one_le_two),
      integral_indicatorConstLp_one_eq P hm_t, integral_indicatorConstLp_one_eq P hm_f,
      symmBernoulli_real_true, symmBernoulli_real_false, sub_self]

/-- Under the symmetric Bernoulli measure $P$ on `Bool`, there exists $f \in L^2(P)$ outside
`zeroMeanL2 P`. -/
theorem exists_notMem_zeroMeanL2_bool :
    let P : Measure Bool :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
    ∃ f : Lp ℝ 2 P, f ∉ zeroMeanL2 P := by
  intro P
  have hm_t : MeasurableSet ({true} : Set Bool) := MeasurableSet.singleton true
  refine ⟨indicatorConstLp 2 hm_t (measure_ne_top P {true}) (1 : ℝ), ?_⟩
  rw [mem_zeroMeanL2_iff, integral_indicatorConstLp_one_eq P hm_t, symmBernoulli_real_true]
  norm_num

/-- Under the symmetric Bernoulli measure $P$ on `Bool`, `zeroMeanL2 P` is a proper subspace of
$L^2(P)$. -/
theorem zeroMeanL2_lt_top_bool :
    let P : Measure Bool :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
    zeroMeanL2 P < ⊤ := by
  intro P
  rw [lt_top_iff_ne_top]
  intro htop
  obtain ⟨f, hf⟩ := exists_notMem_zeroMeanL2_bool
  exact hf (htop ▸ Submodule.mem_top)

/-- Strict separation of tangent spaces on `Bool`: under the symmetric Bernoulli measure $P$,
the singleton tangent space is strictly smaller than the full nonparametric tangent space. -/
theorem semiparametricTangentSpace_singleton_lt_probMeasureModel_bool :
    let P : Measure Bool :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
    semiparametricTangentSpace {P} P < semiparametricTangentSpace (probMeasureModel Bool) P := by
  intro P
  rw [semiparametricTangentSpace_singleton, semiparametricTangentSpace_probMeasureModel,
    bot_lt_iff_ne_bot]
  intro hbot
  obtain ⟨g, hg_ne, hg_mem⟩ := exists_ne_zero_mem_zeroMeanL2_bool
  exact hg_ne ((Submodule.mem_bot ℝ).mp (hbot ▸ hg_mem))

/-- Positive non-vacuity witness on `Bool`: there exist a path of probability laws and a nonzero
score $g \in L^2(P)$ satisfying `HasModelDQMScoreAt (probMeasureModel Bool) P_path P g`. -/
theorem exists_nontrivial_hasModelDQMScoreAt_bool :
    let P : Measure Bool :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
    ∃ (P_path : ℝ → Measure Bool) (g : Lp ℝ 2 P),
      g ≠ 0 ∧ HasModelDQMScoreAt (probMeasureModel Bool) P_path P g := by
  intro P
  obtain ⟨g, hg_ne, hg_mem⟩ := exists_ne_zero_mem_zeroMeanL2_bool
  have hg_tan : g ∈ tangentSet (probMeasureModel Bool) P := by
    rwa [tangentSet_probMeasureModel]
  obtain ⟨P_path, hpath⟩ := hg_tan
  exact ⟨P_path, g, hg_ne, hpath⟩

/-- Negative non-tautology witness on `Bool`: there exists $f \in L^2(P)$ that is not the DQM
score of any curve of measures at the symmetric Bernoulli law $P$. -/
theorem exists_not_hasDQMScoreAt_bool :
    let P : Measure Bool :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
    ∃ f : Lp ℝ 2 P, ∀ P_path : ℝ → Measure Bool, ¬ HasDQMScoreAt P_path P f := by
  intro P
  obtain ⟨f, hf⟩ := exists_notMem_zeroMeanL2_bool
  exact ⟨f, fun P_path hdqm ↦ hf hdqm.mem_zeroMeanL2⟩

/-- Negative non-tautology witness on `Bool` for `HasModelDQMScoreAt`: there exists $f \in L^2(P)$
that is not the DQM score of any submodel in any model $M$ at the symmetric Bernoulli law $P$. -/
theorem exists_not_hasModelDQMScoreAt_bool :
    let P : Measure Bool :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
    ∃ f : Lp ℝ 2 P, ∀ (M : Set (Measure Bool)) (P_path : ℝ → Measure Bool),
      ¬ HasModelDQMScoreAt M P_path P f := by
  intro P
  obtain ⟨f, hf⟩ := exists_not_hasDQMScoreAt_bool
  exact ⟨f, fun _ P_path h ↦ hf P_path h.2⟩

end SeparationWitnesses

end MeasureTheory

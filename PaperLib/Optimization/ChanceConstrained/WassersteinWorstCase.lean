module

public import PaperLib.Analysis.NormedSpace.EuclideanDual
public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.ChanceConstrained.WassersteinDualNorm
public import PaperLib.Probability.Decision.RiskMeasure

import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Worst-Case 1-Wasserstein Chance Constraints, Halfspace Distance, and Worst-Case Value-at-Risk

Theory for distributionally robust chance-constrained optimization under the
1-Wasserstein ambiguity ball:

1. **Halfspace distance via dual norm**: `ChanceConstrained.closedHalfspace` and
   `ChanceConstrained.openHalfspace`, with exact dual-norm formulas
   `ChanceConstrained.infDist_closedHalfspace_eq`, `ChanceConstrained.infDist_strictHalfspace_eq`,
   `ChanceConstrained.infDist_lt_halfspace_compl_eq`, and
   `ChanceConstrained.infDist_le_halfspace_compl_eq` on nontrivial real normed spaces.
2. **Worst-case Value-at-Risk and suprema equivalence**: `ChanceConstrained.varLevelSet`,
   `ChanceConstrained.wcVarLevelSet`, and `ChanceConstrained.wcVaR`, together with the intersection
   identity `ChanceConstrained.wcVarLevelSet_eq_iInter_varLevelSet`, bridge to
   `ProbabilityTheory.rvValueAtRisk`, and exact worst-case supremum identity
   `ChanceConstrained.wcVaR_eq_sSup_rvValueAtRisk` (both on `EReal` and on `ℝ`).
3. **Worst-case 1-Wasserstein probability over an empirical ball**: closest-point attainment on
   proper spaces (`ChanceConstrained.exists_closestUnsafePoint`), sorted-sample threshold indices
   `ChanceConstrained.worstCaseUnsafeCount`, `ChanceConstrained.worstCaseSplitIdx`, and
   `ChanceConstrained.worstCaseSplitFrac`, explicit discrete worst-case distribution
   `ChanceConstrained.worstCaseMeasure` and coupling `ChanceConstrained.worstCaseCoupling`,
   feasibility in `ChanceConstrained.empiricalWassersteinBall`, and exact optimality via
   Kantorovich–Rubinstein weak duality
   (`TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one`).
4. **Deterministic reformulation and Big-$M$ linearization**: exact equivalence between the
   1-Wasserstein distributionally robust chance constraint for arbitrary (unsorted) samples and
   the finite-dimensional deterministic system (`ChanceConstrained.drcc_iff_exists_deterministic`),
   its halfspace specialization (`ChanceConstrained.drcc_openHalfspace_iff_exists_deterministic`),
   and its binary Big-$M$ reformulation (`ChanceConstrained.drcc_openHalfspace_iff_exists_bigM`)
   using `Optimization.IsBinary`.

## Main declarations

- `ChanceConstrained.closedHalfspace`, `ChanceConstrained.openHalfspace`,
  `ChanceConstrained.infDist_closedHalfspace_eq`, `ChanceConstrained.infDist_strictHalfspace_eq`,
  `ChanceConstrained.infDist_lt_halfspace_compl_eq`,
  `ChanceConstrained.infDist_le_halfspace_compl_eq`,
  `ChanceConstrained.infDist_closedHalfspace_real_witness`.
- `ChanceConstrained.varLevelSet`, `ChanceConstrained.wcVarLevelSet`, `ChanceConstrained.wcVaR`,
  `ChanceConstrained.wcVarLevelSet_eq_iInter_varLevelSet`,
  `ChanceConstrained.rvValueAtRisk_eq_sInf_varLevelSet`,
  `ChanceConstrained.wcVaR_eq_sSup_rvValueAtRisk`,
  `ChanceConstrained.wcVaR_ereal_eq_sSup_rvValueAtRisk`,
  `ChanceConstrained.wcVaR_dirac_fin2_witness`.
- `ChanceConstrained.exists_closestUnsafePoint`, `ChanceConstrained.worstCaseUnsafeCount`,
  `ChanceConstrained.worstCaseSplitIdx`, `ChanceConstrained.worstCaseSplitFrac`,
  `ChanceConstrained.worstCaseMeasure`, `ChanceConstrained.worstCaseCoupling`,
  `ChanceConstrained.worstCaseMeasure_mem_empiricalWassersteinBall`,
  `ChanceConstrained.worstCaseMeasure_real_compl_eq_one`,
  `ChanceConstrained.worstCaseMeasure_real_compl_eq_div`,
  `ChanceConstrained.measureReal_compl_le_worstCaseMeasure_real_compl`,
  `ChanceConstrained.isGreatest_measureReal_compl_empiricalWassersteinBall`.
- `ChanceConstrained.drcc_iff_exists_deterministic`,
  `ChanceConstrained.drcc_openHalfspace_iff_exists_deterministic`,
  `ChanceConstrained.drcc_openHalfspace_iff_exists_bigM`,
  `ChanceConstrained.drcc_openHalfspace_real_witness`.

## References

* Immanuel M. Bomze, Daniel De Vicente, Simge Küçükyavuz, *Distributionally robust
  chance-constrained standard quadratic optimization with Wasserstein ambiguity*,
  arXiv:2610.39823 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ChanceConstrained

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-! ### 1. Halfspace distance via dual norm -/

section HalfspaceDistance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The closed halfspace `{z : E | b ≤ φ z}` determined by a continuous linear functional
`φ : StrongDual ℝ E` and threshold `b : ℝ`. -/
def closedHalfspace (φ : StrongDual ℝ E) (b : ℝ) : Set E := {z : E | b ≤ φ z}

theorem closedHalfspace_def (φ : StrongDual ℝ E) (b : ℝ) :
    closedHalfspace φ b = {z : E | b ≤ φ z} := rfl

@[simp, grind =]
theorem mem_closedHalfspace_iff {φ : StrongDual ℝ E} {b : ℝ} {z : E} :
    z ∈ closedHalfspace φ b ↔ b ≤ φ z := Iff.rfl

/-- The open halfspace `{z : E | φ z < b}` determined by a continuous linear functional
`φ : StrongDual ℝ E` and threshold `b : ℝ`. -/
def openHalfspace (φ : StrongDual ℝ E) (b : ℝ) : Set E := {z : E | φ z < b}

theorem openHalfspace_def (φ : StrongDual ℝ E) (b : ℝ) :
    openHalfspace φ b = {z : E | φ z < b} := rfl

@[simp, grind =]
theorem mem_openHalfspace_iff {φ : StrongDual ℝ E} {b : ℝ} {z : E} :
    z ∈ openHalfspace φ b ↔ φ z < b := Iff.rfl

/-- The complement of `openHalfspace φ b` is `closedHalfspace φ b`. -/
@[simp, grind =]
theorem compl_openHalfspace (φ : StrongDual ℝ E) (b : ℝ) :
    (openHalfspace φ b)ᶜ = closedHalfspace φ b := by ext z; simp [not_lt]

/-- `openHalfspace φ b` is open. -/
theorem isOpen_openHalfspace (φ : StrongDual ℝ E) (b : ℝ) : IsOpen (openHalfspace φ b) :=
  isOpen_lt φ.continuous continuous_const

/-- `closedHalfspace φ b` is closed. -/
theorem isClosed_closedHalfspace (φ : StrongDual ℝ E) (b : ℝ) : IsClosed (closedHalfspace φ b) :=
  isClosed_le continuous_const φ.continuous

private lemma nonempty_strictHalfspace {φ : StrongDual ℝ E} (hφ : φ ≠ 0) (b : ℝ) :
    {z : E | b < φ z}.Nonempty := by
  have hex : ∃ v : E, φ v ≠ 0 := by
    by_contra h
    push Not at h
    exact hφ (ContinuousLinearMap.ext h)
  obtain ⟨v, hv⟩ := hex
  refine ⟨((b + 1) / φ v) • v, ?_⟩
  simp only [Set.mem_ofPred_eq, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
  linarith

private lemma nonempty_closedHalfspace {φ : StrongDual ℝ E} (hφ : φ ≠ 0) (b : ℝ) :
    (closedHalfspace φ b).Nonempty := by
  obtain ⟨z, hz⟩ := nonempty_strictHalfspace hφ b
  exact ⟨z, mem_closedHalfspace_iff.mpr (le_of_lt hz)⟩

private lemma max_sub_div_norm_le_dist_of_le {φ : StrongDual ℝ E} (hφ : φ ≠ 0)
    (b : ℝ) (y z : E) (hz : b ≤ φ z) :
    max (b - φ y) 0 / ‖φ‖ ≤ dist y z := by
  have hφ_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ
  rw [div_le_iff₀ hφ_pos, max_le_iff]
  refine ⟨?_, mul_nonneg dist_nonneg hφ_pos.le⟩
  have hdiff : φ (z - y) ≤ ‖φ‖ * ‖z - y‖ :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using φ.le_opNorm (z - y))
  rw [map_sub, ← dist_eq_norm, dist_comm] at hdiff
  linarith

private lemma infDist_strictHalfspace_le [Nontrivial E] {φ : StrongDual ℝ E} (hφ : φ ≠ 0)
    (b : ℝ) (y : E) :
    Metric.infDist y {z : E | b < φ z} ≤ max (b - φ y) 0 / ‖φ‖ := by
  have hφ_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ
  obtain ⟨v₀, hv₀_gt⟩ := nonempty_strictHalfspace hφ 0
  have hv₀_pos : 0 < φ v₀ := hv₀_gt
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ by simp [h] at hv₀_pos
  have hv₀_norm : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  by_cases hby : b ≤ φ y
  · rw [max_eq_right (sub_nonpos.mpr hby), zero_div, zero_add]
    let t : ℝ := δ / (2 * ‖v₀‖)
    have ht_pos : 0 < t := div_pos hδ (by positivity)
    have hmem : y + t • v₀ ∈ {z : E | b < φ z} := by
      simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul]
      nlinarith
    have hdist : dist y (y + t • v₀) ≤ δ := by
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have : t * ‖v₀‖ = δ / 2 := by
        dsimp only [t]
        field_simp [hv₀_norm.ne']
      linarith
    exact (Metric.infDist_le_dist_of_mem hmem).trans hdist
  · push Not at hby
    have hgap : 0 < b - φ y := sub_pos.mpr hby
    rw [max_eq_left hgap.le]
    let ε : ℝ := δ * ‖φ‖ / 2
    have hε_pos : 0 < ε := by positivity
    let target : ℝ := (b - φ y + ε) / (b - φ y + δ * ‖φ‖) * ‖φ‖
    have hdenom_pos : 0 < b - φ y + δ * ‖φ‖ := by positivity
    have htarget_lt : target < ‖φ‖ := by
      have hδφ_pos : 0 < δ * ‖φ‖ := mul_pos hδ hφ_pos
      have hnum_lt : b - φ y + ε < b - φ y + δ * ‖φ‖ := by dsimp only [ε]; linarith
      have hfrac_lt : (b - φ y + ε) / (b - φ y + δ * ‖φ‖) < 1 :=
        (div_lt_one hdenom_pos).mpr hnum_lt
      simpa [target] using mul_lt_of_lt_one_left hφ_pos hfrac_lt
    rw [NormedSpace.norm_strongDual_eq_sSup] at htarget_lt
    obtain ⟨r, ⟨w, hw_ne, rfl⟩, hr⟩ :=
      exists_lt_of_lt_csSup (NormedSpace.dualNormQuotientSet_nonempty φ) htarget_lt
    have hw_norm : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have htarget_pos : 0 < target := by positivity
    have hφw_pos : 0 < φ w := by
      have hquot : 0 < φ w / ‖w‖ := htarget_pos.trans hr
      exact (div_pos_iff_of_pos_right hw_norm).mp hquot
    let s : ℝ := (b - φ y + ε) / φ w
    have hs_pos : 0 < s := by positivity
    have hmem : y + s • w ∈ {z : E | b < φ z} := by
      simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul, s,
        div_mul_cancel₀ _ hφw_pos.ne']
      linarith
    have hdist : dist y (y + s • w) ≤ (b - φ y) / ‖φ‖ + δ := by
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hs_pos.le]
      have hs_mul : s * ‖w‖ = (b - φ y + ε) / (φ w / ‖w‖) := by
        dsimp only [s]
        field_simp [hφw_pos.ne', hw_norm.ne']
      rw [hs_mul]
      have hdiv_le : (b - φ y + ε) / (φ w / ‖w‖) ≤ (b - φ y + ε) / target :=
        div_le_div_of_nonneg_left (by positivity) htarget_pos hr.le
      refine hdiv_le.trans_eq ?_
      dsimp only [target]
      field_simp [hφ_pos.ne', (show b - φ y + ε ≠ 0 by positivity)]
    exact (Metric.infDist_le_dist_of_mem hmem).trans hdist

/-- **Dual-norm formula for distance to a closed halfspace**: for any nonzero
`φ : StrongDual ℝ E` on a nontrivial real normed space `E`, `b : ℝ`, and `y : E`,
`Metric.infDist y (closedHalfspace φ b) = max (b - φ y) 0 / ‖φ‖`. -/
theorem infDist_closedHalfspace_eq [Nontrivial E] {φ : StrongDual ℝ E} (hφ : φ ≠ 0)
    (b : ℝ) (y : E) :
    Metric.infDist y (closedHalfspace φ b) = max (b - φ y) 0 / ‖φ‖ := by
  refine le_antisymm ?_ ?_
  · have hsub : {z : E | b < φ z} ⊆ closedHalfspace φ b := fun _ hz ↦
      mem_closedHalfspace_iff.mpr (le_of_lt hz)
    exact (Metric.infDist_le_infDist_of_subset hsub
      (nonempty_strictHalfspace hφ b)).trans (infDist_strictHalfspace_le hφ b y)
  · exact (Metric.le_infDist (nonempty_closedHalfspace hφ b)).mpr fun z hz ↦
      max_sub_div_norm_le_dist_of_le hφ b y z hz

/-- **Dual-norm formula for distance to a strict halfspace**: for any nonzero `φ : StrongDual ℝ E`
on a nontrivial real normed space `E`, `b : ℝ`, and `y : E`,
`Metric.infDist y {z : E | b < φ z} = max (b - φ y) 0 / ‖φ‖`. -/
theorem infDist_strictHalfspace_eq [Nontrivial E] {φ : StrongDual ℝ E} (hφ : φ ≠ 0)
    (b : ℝ) (y : E) :
    Metric.infDist y {z : E | b < φ z} = max (b - φ y) 0 / ‖φ‖ := by
  refine le_antisymm (infDist_strictHalfspace_le hφ b y) ?_
  exact (Metric.le_infDist (nonempty_strictHalfspace hφ b)).mpr fun z (hz : b < φ z) ↦
    max_sub_div_norm_le_dist_of_le hφ b y z (le_of_lt hz)

/-- Distance from `y` to the complement `{z : E | φ z < b}ᶜ` of an open halfspace. -/
theorem infDist_lt_halfspace_compl_eq [Nontrivial E] {φ : StrongDual ℝ E} (hφ : φ ≠ 0)
    (b : ℝ) (y : E) :
    Metric.infDist y {z : E | φ z < b}ᶜ = max (b - φ y) 0 / ‖φ‖ := by
  have hcompl : {z : E | φ z < b}ᶜ = closedHalfspace φ b := by
    ext z; simp [not_lt]
  rw [hcompl, infDist_closedHalfspace_eq hφ b y]

/-- Distance from `y` to the complement `{z : E | φ z ≤ b}ᶜ` of a closed lower halfspace. -/
theorem infDist_le_halfspace_compl_eq [Nontrivial E] {φ : StrongDual ℝ E} (hφ : φ ≠ 0)
    (b : ℝ) (y : E) :
    Metric.infDist y {z : E | φ z ≤ b}ᶜ = max (b - φ y) 0 / ‖φ‖ := by
  have hcompl : {z : E | φ z ≤ b}ᶜ = {z : E | b < φ z} := by
    ext z; simp [not_le]
  rw [hcompl, infDist_strictHalfspace_eq hφ b y]

/-- Concrete witness on `ℝ`: for `φ = 2 • id`, `b = 6`, the distance from `y = 1` to
`closedHalfspace φ 6` is `2`, while the distance from `y = 4` (inside the halfspace) is `0`. -/
theorem infDist_closedHalfspace_real_witness :
    let φ : StrongDual ℝ ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    Metric.infDist (1 : ℝ) (closedHalfspace φ 6) = 2 ∧
      Metric.infDist (4 : ℝ) (closedHalfspace φ 6) = 0 := by
  intro φ
  have hnorm : ‖φ‖ = 2 := by simp [φ, norm_smul]
  have hne : φ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnorm
    norm_num at hnorm
  rw [infDist_closedHalfspace_eq hne 6 1, infDist_closedHalfspace_eq hne 6 4, hnorm]
  simp [φ]
  norm_num

end HalfspaceDistance

/-! ### 2. Worst-case Value-at-Risk and suprema equivalence -/

section WorstCaseVaR

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The Value-at-Risk level set `{t : ℝ | 1 - ε ≤ P.real {ω | ζ ω ≤ t}}` of random loss `ζ`
under measure `P` at violation tolerance `ε`. -/
def varLevelSet (P : Measure Ω) (ζ : Ω → ℝ) (ε : ℝ) : Set ℝ :=
  {t : ℝ | 1 - ε ≤ P.real {ω | ζ ω ≤ t}}

/-- Definitional unfolding of `ChanceConstrained.varLevelSet`. -/
theorem varLevelSet_def (P : Measure Ω) (ζ : Ω → ℝ) (ε : ℝ) :
    varLevelSet P ζ ε = {t : ℝ | 1 - ε ≤ P.real {ω | ζ ω ≤ t}} :=
  rfl

/-- Membership characterization for `ChanceConstrained.varLevelSet`. -/
@[simp, grind =]
theorem mem_varLevelSet_iff {P : Measure Ω} {ζ : Ω → ℝ} {ε t : ℝ} :
    t ∈ varLevelSet P ζ ε ↔ 1 - ε ≤ P.real {ω | ζ ω ≤ t} :=
  Iff.rfl

/-- The worst-case Value-at-Risk level set
`{t : ℝ | ∀ P ∈ D, 1 - ε ≤ P.real {ω | ζ ω ≤ t}}` over an ambiguity set `D` of measures. -/
def wcVarLevelSet (D : Set (Measure Ω)) (ζ : Ω → ℝ) (ε : ℝ) : Set ℝ :=
  {t : ℝ | ∀ P ∈ D, 1 - ε ≤ P.real {ω | ζ ω ≤ t}}

/-- Definitional unfolding of `ChanceConstrained.wcVarLevelSet`. -/
theorem wcVarLevelSet_def (D : Set (Measure Ω)) (ζ : Ω → ℝ) (ε : ℝ) :
    wcVarLevelSet D ζ ε = {t : ℝ | ∀ P ∈ D, 1 - ε ≤ P.real {ω | ζ ω ≤ t}} :=
  rfl

/-- Membership characterization for `ChanceConstrained.wcVarLevelSet`. -/
@[simp, grind =]
theorem mem_wcVarLevelSet_iff {D : Set (Measure Ω)} {ζ : Ω → ℝ} {ε t : ℝ} :
    t ∈ wcVarLevelSet D ζ ε ↔ ∀ P ∈ D, 1 - ε ≤ P.real {ω | ζ ω ≤ t} :=
  Iff.rfl

/-- The worst-case Value-at-Risk `wcVaR D ζ ε := sInf (wcVarLevelSet D ζ ε)` of random loss `ζ`
over ambiguity set `D` at violation tolerance `ε`. -/
noncomputable def wcVaR (D : Set (Measure Ω)) (ζ : Ω → ℝ) (ε : ℝ) : ℝ :=
  sInf (wcVarLevelSet D ζ ε)

/-- Definitional unfolding of `ChanceConstrained.wcVaR`. -/
theorem wcVaR_def (D : Set (Measure Ω)) (ζ : Ω → ℝ) (ε : ℝ) :
    wcVaR D ζ ε = sInf (wcVarLevelSet D ζ ε) :=
  rfl

/-- The worst-case Value-at-Risk level set is the intersection of the individual level sets. -/
theorem wcVarLevelSet_eq_iInter_varLevelSet (D : Set (Measure Ω)) (ζ : Ω → ℝ) (ε : ℝ) :
    wcVarLevelSet D ζ ε = ⋂ P ∈ D, varLevelSet P ζ ε := by
  ext t
  simp

/-- Bridge between `ProbabilityTheory.rvValueAtRisk` and `ChanceConstrained.varLevelSet`:
for a probability measure `P` and `AEMeasurable ζ P`,
`rvValueAtRisk P (1 - ε) ζ = sInf (varLevelSet P ζ ε)`. -/
theorem rvValueAtRisk_eq_sInf_varLevelSet {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : Ω → ℝ} (hζ : AEMeasurable ζ P) (ε : ℝ) :
    ProbabilityTheory.rvValueAtRisk P (1 - ε) ζ = sInf (varLevelSet P ζ ε) := by
  rw [ProbabilityTheory.rvValueAtRisk_apply, ProbabilityTheory.valueAtRisk_apply,
    Measure.quantile_def]
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq, mem_varLevelSet_iff, Measure.cdf_map P ζ hζ t]
  rfl

/-- Under `IsProbabilityMeasure P`, `AEMeasurable ζ P`, and `ε ∈ Set.Ioo 0 1`, the individual
Value-at-Risk level set is the closed ray `Set.Ici (rvValueAtRisk P (1 - ε) ζ)`. -/
theorem varLevelSet_eq_Ici_rvValueAtRisk {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : Ω → ℝ} (hζ : AEMeasurable ζ P) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    varLevelSet P ζ ε = Set.Ici (ProbabilityTheory.rvValueAtRisk P (1 - ε) ζ) := by
  ext t
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε.2
  have h1ε_lt : 1 - ε < 1 := sub_lt_self 1 hε.1
  simp only [mem_varLevelSet_iff, Set.mem_Ici, ProbabilityTheory.rvValueAtRisk_apply,
    ProbabilityTheory.valueAtRisk_apply]
  rw [Measure.quantile_le_iff (P.map ζ) h1ε_pos h1ε_lt, Measure.cdf_map P ζ hζ t]
  rfl

/-- Exact ray characterization of the worst-case level set in `EReal`: for every ambiguity set
`D` of probability measures with `AEMeasurable ζ P` and `ε ∈ Set.Ioo 0 1`,
`t ∈ wcVarLevelSet D ζ ε ↔ ⨆ P ∈ D, (rvValueAtRisk P (1 - ε) ζ : EReal) ≤ t`. -/
theorem mem_wcVarLevelSet_iff_iSup_ereal_le {D : Set (Measure Ω)}
    (hprob : ∀ P ∈ D, IsProbabilityMeasure P)
    {ζ : Ω → ℝ} (hζ : ∀ P ∈ D, AEMeasurable ζ P)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (t : ℝ) :
    t ∈ wcVarLevelSet D ζ ε ↔
      (⨆ P ∈ D, (ProbabilityTheory.rvValueAtRisk P (1 - ε) ζ : EReal)) ≤ (t : EReal) := by
  rw [wcVarLevelSet_eq_iInter_varLevelSet, Set.mem_iInter₂]
  simp only [iSup_le_iff, EReal.coe_le_coe_iff]
  refine forall₂_congr fun P hP ↦ ?_
  have := hprob P hP
  rw [varLevelSet_eq_Ici_rvValueAtRisk (hζ P hP) hε, Set.mem_Ici]

/-- **Worst-case Value-at-Risk equals the supremum of Value-at-Risk (`EReal` form)**:
without any boundedness hypothesis on `D`, the extended real infimum of `wcVarLevelSet D ζ ε`
equals the extended real supremum of `rvValueAtRisk P (1 - ε) ζ` over `P ∈ D`. -/
theorem wcVaR_ereal_eq_sSup_rvValueAtRisk {D : Set (Measure Ω)} (hD : D.Nonempty)
    (hprob : ∀ P ∈ D, IsProbabilityMeasure P)
    {ζ : Ω → ℝ} (hζ : ∀ P ∈ D, AEMeasurable ζ P)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    sInf ((fun t : ℝ ↦ (t : EReal)) '' wcVarLevelSet D ζ ε) =
      ⨆ P ∈ D, (ProbabilityTheory.rvValueAtRisk P (1 - ε) ζ : EReal) := by
  set S : EReal := ⨆ P ∈ D, (ProbabilityTheory.rvValueAtRisk P (1 - ε) ζ : EReal)
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne S ⊤ with htop | hne_top
    · rw [htop]; exact le_top
    · have hne_bot : S ≠ ⊥ := by
        obtain ⟨P₀, hP₀⟩ := hD
        have hle : (ProbabilityTheory.rvValueAtRisk P₀ (1 - ε) ζ : EReal) ≤ S :=
          le_biSup (fun P ↦ (ProbabilityTheory.rvValueAtRisk P (1 - ε) ζ : EReal)) hP₀
        intro hbot
        rw [hbot] at hle
        exact EReal.coe_ne_bot _ (le_bot_iff.mp hle)
      have hreal : S = (S.toReal : EReal) := (EReal.coe_toReal hne_top hne_bot).symm
      rw [hreal]
      refine sInf_le ⟨S.toReal, ?_, rfl⟩
      exact (mem_wcVarLevelSet_iff_iSup_ereal_le hprob hζ hε S.toReal).mpr hreal.le
  · refine le_sInf ?_
    rintro _ ⟨t, ht, rfl⟩
    exact (mem_wcVarLevelSet_iff_iSup_ereal_le hprob hζ hε t).mp ht

/-- Under `IsProbabilityMeasure`, `AEMeasurable`, and `ε ∈ Set.Ioo 0 1`, nonemptiness of
`wcVarLevelSet D ζ ε` is equivalent to `BddAbove` of the individual VaR values. -/
theorem wcVarLevelSet_nonempty_iff_bddAbove {D : Set (Measure Ω)}
    (hprob : ∀ P ∈ D, IsProbabilityMeasure P)
    {ζ : Ω → ℝ} (hζ : ∀ P ∈ D, AEMeasurable ζ P)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (wcVarLevelSet D ζ ε).Nonempty ↔
      BddAbove ((fun P ↦ ProbabilityTheory.rvValueAtRisk P (1 - ε) ζ) '' D) := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    have := hprob P hP
    have htP := (mem_wcVarLevelSet_iff.mp ht) P hP
    have hmem : t ∈ varLevelSet P ζ ε := htP
    rw [varLevelSet_eq_Ici_rvValueAtRisk (hζ P hP) hε] at hmem
    exact hmem
  · rintro ⟨M, hM⟩
    refine ⟨M, mem_wcVarLevelSet_iff.mpr fun P hP ↦ ?_⟩
    have := hprob P hP
    have hle : ProbabilityTheory.rvValueAtRisk P (1 - ε) ζ ≤ M := hM ⟨P, hP, rfl⟩
    have hmem : M ∈ varLevelSet P ζ ε := by
      rw [varLevelSet_eq_Ici_rvValueAtRisk (hζ P hP) hε]
      exact hle
    exact hmem

/-- **Worst-case Value-at-Risk equals the supremum of Value-at-Risk (`ℝ` form)**:
for a nonempty ambiguity set `D` of probability measures with `AEMeasurable ζ P`,
`ε ∈ Set.Ioo 0 1`, and bounded VaR values (equivalently `(wcVarLevelSet D ζ ε).Nonempty`),
`wcVaR D ζ ε = sSup ((fun P ↦ rvValueAtRisk P (1 - ε) ζ) '' D)`. -/
theorem wcVaR_eq_sSup_rvValueAtRisk {D : Set (Measure Ω)} (hD : D.Nonempty)
    (hprob : ∀ P ∈ D, IsProbabilityMeasure P)
    {ζ : Ω → ℝ} (hζ : ∀ P ∈ D, AEMeasurable ζ P)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hbdd : BddAbove ((fun P ↦ ProbabilityTheory.rvValueAtRisk P (1 - ε) ζ) '' D)) :
    wcVaR D ζ ε = sSup ((fun P ↦ ProbabilityTheory.rvValueAtRisk P (1 - ε) ζ) '' D) := by
  set v : ℝ := sSup ((fun P ↦ ProbabilityTheory.rvValueAtRisk P (1 - ε) ζ) '' D)
  have hwc_eq : wcVarLevelSet D ζ ε = Set.Ici v := by
    ext t
    rw [wcVarLevelSet_eq_iInter_varLevelSet, Set.mem_iInter₂, Set.mem_Ici]
    have hiff : (∀ P ∈ D, t ∈ varLevelSet P ζ ε) ↔
        ∀ P ∈ D, ProbabilityTheory.rvValueAtRisk P (1 - ε) ζ ≤ t := by
      refine forall₂_congr fun P hP ↦ ?_
      have := hprob P hP
      rw [varLevelSet_eq_Ici_rvValueAtRisk (hζ P hP) hε, Set.mem_Ici]
    rw [hiff, csSup_le_iff hbdd (hD.image _)]
    exact ⟨fun h _ ⟨P, hP, hr⟩ ↦ hr ▸ h P hP, fun h P hP ↦ h _ ⟨P, hP, rfl⟩⟩
  rw [wcVaR_def, hwc_eq, csInf_Ici]

/-- Concrete witness on `Fin 2` with two Dirac measures `δ_0, δ_1`: for `ζ = ![1, 4]` and
`ε = 1 / 2`, `wcVaR {δ_0, δ_1} ζ (1 / 2) = 4 = sSup {1, 4}`. -/
theorem wcVaR_dirac_fin2_witness :
    let D : Set (Measure (Fin 2)) := {Measure.dirac 0, Measure.dirac 1}
    let ζ : Fin 2 → ℝ := ![1, 4]
    wcVaR D ζ (1 / 2) = 4 ∧
      wcVaR D ζ (1 / 2) =
        sSup ((fun P ↦ ProbabilityTheory.rvValueAtRisk P (1 - 1 / 2) ζ) '' D) := by
  intro D ζ
  have hprob : ∀ P ∈ D, IsProbabilityMeasure P := by
    rintro P (rfl | rfl) <;> infer_instance
  have hζ : ∀ P ∈ D, AEMeasurable ζ P := fun P _ ↦ (measurable_of_finite ζ).aemeasurable
  have hε : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hwc_set : wcVarLevelSet D ζ (1 / 2) = Set.Ici (4 : ℝ) := by
    ext t
    simp only [mem_wcVarLevelSet_iff, D, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_Ici, forall_eq_or_imp, forall_eq, measureReal_def]
    have h0 : (Measure.dirac (0 : Fin 2) {ω | ζ ω ≤ t}).toReal = if 1 ≤ t then 1 else 0 := by
      rw [Measure.dirac_apply' _ (Set.toFinite _).measurableSet]
      by_cases h : 1 ≤ t
      · rw [ite_eq_left h, Set.indicator_of_mem (by simpa [ζ] using h)]; simp
      · rw [ite_eq_right h, Set.indicator_of_notMem (by simpa [ζ] using h)]; simp
    have h1 : (Measure.dirac (1 : Fin 2) {ω | ζ ω ≤ t}).toReal = if 4 ≤ t then 1 else 0 := by
      rw [Measure.dirac_apply' _ (Set.toFinite _).measurableSet]
      by_cases h : 4 ≤ t
      · rw [ite_eq_left h, Set.indicator_of_mem (by simpa [ζ] using h)]; simp
      · rw [ite_eq_right h, Set.indicator_of_notMem (by simpa [ζ] using h)]; simp
    rw [h0, h1]
    split_ifs
    · constructor <;> intro _ <;> [assumption; constructor <;> norm_num]
    · constructor <;> intro h <;> linarith
    · constructor <;> intro h <;> linarith
    · constructor <;> intro h <;> linarith
  have hbdd : BddAbove ((fun P ↦ ProbabilityTheory.rvValueAtRisk P (1 - 1 / 2) ζ) '' D) :=
    (wcVarLevelSet_nonempty_iff_bddAbove hprob hζ hε).mp ⟨4, by rw [hwc_set]; exact le_rfl⟩
  have hval : wcVaR D ζ (1 / 2) = 4 := by rw [wcVaR_def, hwc_set, csInf_Ici]
  exact ⟨hval, wcVaR_eq_sSup_rvValueAtRisk ⟨Measure.dirac 0, Or.inl rfl⟩ hprob hζ hε hbdd⟩

end WorstCaseVaR

/-! ### 3. Worst-case 1-Wasserstein probability over an empirical ball -/

section WorstCaseIndices

variable {E : Type*} [PseudoMetricSpace E]

private lemma card_filter_fin_lt {N j : ℕ} (hj : j ≤ N) :
    (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < j).card = j := by
  have hbij : (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < j) =
      (Finset.range j).attach.map
        ⟨fun k ↦ ⟨k.val, (Finset.mem_range.mp k.property).trans_le hj⟩,
          fun _ _ h ↦ Subtype.ext (by simpa [Fin.ext_iff] using h)⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff]
    exact ⟨fun h ↦ ⟨i.val, h, rfl⟩, fun ⟨_, hk, heq⟩ ↦ heq ▸ hk⟩
  rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]

/-- Number of sample indices `i : Fin N` at distance `0` from `Sᶜ`. When `i ↦ infDist (ξ i) Sᶜ`
is monotone, this equals the count of already-unsafe samples (`ξ i ∈ Sᶜ`). -/
noncomputable def worstCaseUnsafeCount {N : ℕ} (ξ : Fin N → E) (S : Set E) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ Metric.infDist (ξ i) Sᶜ = 0).card

/-- Definitional unfolding of `ChanceConstrained.worstCaseUnsafeCount`. -/
theorem worstCaseUnsafeCount_def {N : ℕ} (ξ : Fin N → E) (S : Set E) :
    worstCaseUnsafeCount ξ S =
      (Finset.univ.filter fun i : Fin N ↦ Metric.infDist (ξ i) Sᶜ = 0).card :=
  rfl

/-- Prefix transport cost `∑_{i < j} infDist (ξ i) Sᶜ` for the first `j` samples. -/
noncomputable def prefixUnsafeDistSum {N : ℕ} (ξ : Fin N → E) (S : Set E) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < j, Metric.infDist (ξ i) Sᶜ

/-- Definitional unfolding of `ChanceConstrained.prefixUnsafeDistSum`. -/
theorem prefixUnsafeDistSum_def {N : ℕ} (ξ : Fin N → E) (S : Set E) (j : ℕ) :
    prefixUnsafeDistSum ξ S j =
      ∑ i ∈ Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < j, Metric.infDist (ξ i) Sᶜ :=
  rfl

/-- At `j = 0`, `prefixUnsafeDistSum` vanishes. -/
@[simp, grind =]
theorem prefixUnsafeDistSum_zero {N : ℕ} (ξ : Fin N → E) (S : Set E) :
    prefixUnsafeDistSum ξ S 0 = 0 := by
  simp [prefixUnsafeDistSum_def]

/-- Recurrence for `prefixUnsafeDistSum` at `j + 1` when `j < N`. -/
theorem prefixUnsafeDistSum_succ {N : ℕ} (ξ : Fin N → E) (S : Set E) {j : ℕ} (hj : j < N) :
    prefixUnsafeDistSum ξ S (j + 1) =
      prefixUnsafeDistSum ξ S j + Metric.infDist (ξ ⟨j, hj⟩) Sᶜ := by
  classical
  rw [prefixUnsafeDistSum_def, prefixUnsafeDistSum_def]
  have hfilt : (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < j + 1) =
      insert ⟨j, hj⟩ (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : (⟨j, hj⟩ : Fin N) ∉ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < j) := by
    simp
  rw [hfilt, Finset.sum_insert hnotmem, add_comm]

/-- `prefixUnsafeDistSum` is nonnegative. -/
theorem prefixUnsafeDistSum_nonneg {N : ℕ} (ξ : Fin N → E) (S : Set E) (j : ℕ) :
    0 ≤ prefixUnsafeDistSum ξ S j :=
  Finset.sum_nonneg fun _ _ ↦ Metric.infDist_nonneg

/-- `prefixUnsafeDistSum` is monotone in `j`. -/
theorem prefixUnsafeDistSum_mono {N : ℕ} (ξ : Fin N → E) (S : Set E) :
    Monotone (prefixUnsafeDistSum ξ S) := by
  intro j₁ j₂ hle
  rw [prefixUnsafeDistSum_def, prefixUnsafeDistSum_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun i hi ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega)
    (fun _ _ _ ↦ Metric.infDist_nonneg)

/-- The largest index `j* ≤ N` such that the prefix transport cost `∑_{i < j*} d_i` is at most
`θ * N`. -/
noncomputable def worstCaseSplitIdx {N : ℕ} (ξ : Fin N → E) (S : Set E) (θ : ℝ) : ℕ := by
  classical
  exact if h : ((Finset.range (N + 1)).filter fun j ↦
      prefixUnsafeDistSum ξ S j ≤ θ * (N : ℝ)).Nonempty then
    ((Finset.range (N + 1)).filter fun j ↦
      prefixUnsafeDistSum ξ S j ≤ θ * (N : ℝ)).max' h
  else 0

/-- Definitional unfolding of `ChanceConstrained.worstCaseSplitIdx`. -/
theorem worstCaseSplitIdx_def {N : ℕ} (ξ : Fin N → E) (S : Set E) (θ : ℝ) :
    worstCaseSplitIdx ξ S θ = by
      classical
      exact if h : ((Finset.range (N + 1)).filter fun j ↦
          prefixUnsafeDistSum ξ S j ≤ θ * (N : ℝ)).Nonempty then
        ((Finset.range (N + 1)).filter fun j ↦
          prefixUnsafeDistSum ξ S j ≤ θ * (N : ℝ)).max' h
      else 0 :=
  rfl

/-- `worstCaseSplitIdx ξ S θ ≤ N`. -/
theorem worstCaseSplitIdx_le {N : ℕ} (ξ : Fin N → E) (S : Set E) (θ : ℝ) :
    worstCaseSplitIdx ξ S θ ≤ N := by
  classical
  rw [worstCaseSplitIdx_def]
  split_ifs with h
  · have hmem := Finset.max'_mem _ h
    simp only [Finset.mem_filter, Finset.mem_range] at hmem
    omega
  · exact Nat.zero_le N

/-- For `0 ≤ θ`, the prefix sum up to `worstCaseSplitIdx ξ S θ` is at most `θ * N`. -/
theorem prefixUnsafeDistSum_worstCaseSplitIdx_le {N : ℕ} (ξ : Fin N → E) (S : Set E)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    prefixUnsafeDistSum ξ S (worstCaseSplitIdx ξ S θ) ≤ θ * (N : ℝ) := by
  classical
  have h0 : 0 ∈ (Finset.range (N + 1)).filter fun j ↦
      prefixUnsafeDistSum ξ S j ≤ θ * (N : ℝ) := by
    simp only [Finset.mem_filter, Finset.mem_range, Nat.zero_lt_succ, true_and,
      prefixUnsafeDistSum_zero]
    positivity
  have hne : ((Finset.range (N + 1)).filter fun j ↦
      prefixUnsafeDistSum ξ S j ≤ θ * (N : ℝ)).Nonempty := ⟨0, h0⟩
  rw [worstCaseSplitIdx_def, dite_eq_left hne]
  exact (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2

/-- Maximality of `worstCaseSplitIdx ξ S θ`: every `j ≤ N` with `prefixUnsafeDistSum ξ S j ≤ θ * N`
satisfies `j ≤ worstCaseSplitIdx ξ S θ`. -/
theorem le_worstCaseSplitIdx_of_le {N : ℕ} (ξ : Fin N → E) (S : Set E) (θ : ℝ)
    {j : ℕ} (hj : j ≤ N) (hsum : prefixUnsafeDistSum ξ S j ≤ θ * (N : ℝ)) :
    j ≤ worstCaseSplitIdx ξ S θ := by
  classical
  have hjmem : j ∈ (Finset.range (N + 1)).filter fun k ↦
      prefixUnsafeDistSum ξ S k ≤ θ * (N : ℝ) := by
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le hj, hsum⟩
  have hne : ((Finset.range (N + 1)).filter fun k ↦
      prefixUnsafeDistSum ξ S k ≤ θ * (N : ℝ)).Nonempty := ⟨j, hjmem⟩
  rw [worstCaseSplitIdx_def, dite_eq_left hne]
  exact Finset.le_max' _ j hjmem

/-- When `worstCaseSplitIdx ξ S θ < N`, adding the next distance strictly exceeds `θ * N`. -/
theorem lt_prefixUnsafeDistSum_worstCaseSplitIdx_succ {N : ℕ} (ξ : Fin N → E) (S : Set E) (θ : ℝ)
    (h : worstCaseSplitIdx ξ S θ < N) :
    θ * (N : ℝ) < prefixUnsafeDistSum ξ S (worstCaseSplitIdx ξ S θ + 1) := by
  by_contra hle
  push Not at hle
  have hle' := le_worstCaseSplitIdx_of_le ξ S θ (Nat.succ_le_of_lt h) hle
  omega

/-- When `0 ≤ θ` and `j* = worstCaseSplitIdx ξ S θ < N`, the split sample `ξ ⟨j*, hj⟩` has
strictly positive distance to `Sᶜ`. -/
theorem infDist_worstCaseSplitIdx_pos {N : ℕ} (ξ : Fin N → E) (S : Set E)
    {θ : ℝ} (hθ : 0 ≤ θ) (hj : worstCaseSplitIdx ξ S θ < N) :
    0 < Metric.infDist (ξ ⟨worstCaseSplitIdx ξ S θ, hj⟩) Sᶜ := by
  have h1 := prefixUnsafeDistSum_worstCaseSplitIdx_le ξ S hθ
  have h2 := lt_prefixUnsafeDistSum_worstCaseSplitIdx_succ ξ S θ hj
  rw [prefixUnsafeDistSum_succ ξ S hj] at h2
  linarith

/-- The fractional mass `k* ∈ [0, 1)` transported at the split index `j* < N`, defined as
`(θ * N - ∑_{i < j*} d_i) / d_{j*}` when `j* < N`, and `0` when `j* = N`. -/
noncomputable def worstCaseSplitFrac {N : ℕ} (ξ : Fin N → E) (S : Set E) (θ : ℝ) : ℝ :=
  if h : worstCaseSplitIdx ξ S θ < N then
    (θ * (N : ℝ) - prefixUnsafeDistSum ξ S (worstCaseSplitIdx ξ S θ)) /
      Metric.infDist (ξ ⟨worstCaseSplitIdx ξ S θ, h⟩) Sᶜ
  else 0

/-- Definitional unfolding of `ChanceConstrained.worstCaseSplitFrac`. -/
theorem worstCaseSplitFrac_def {N : ℕ} (ξ : Fin N → E) (S : Set E) (θ : ℝ) :
    worstCaseSplitFrac ξ S θ =
      if h : worstCaseSplitIdx ξ S θ < N then
        (θ * (N : ℝ) - prefixUnsafeDistSum ξ S (worstCaseSplitIdx ξ S θ)) /
          Metric.infDist (ξ ⟨worstCaseSplitIdx ξ S θ, h⟩) Sᶜ
      else 0 :=
  rfl

/-- For `0 ≤ θ` and `j* < N`, `0 ≤ worstCaseSplitFrac ξ S θ` and `worstCaseSplitFrac ξ S θ < 1`. -/
theorem worstCaseSplitFrac_mem_Ico {N : ℕ} (ξ : Fin N → E) (S : Set E)
    {θ : ℝ} (hθ : 0 ≤ θ) (hj : worstCaseSplitIdx ξ S θ < N) :
    worstCaseSplitFrac ξ S θ ∈ Set.Ico (0 : ℝ) 1 := by
  rw [worstCaseSplitFrac_def, dite_eq_left hj]
  have hd_pos := infDist_worstCaseSplitIdx_pos ξ S hθ hj
  have h1 := prefixUnsafeDistSum_worstCaseSplitIdx_le ξ S hθ
  have h2 := lt_prefixUnsafeDistSum_worstCaseSplitIdx_succ ξ S θ hj
  rw [prefixUnsafeDistSum_succ ξ S hj] at h2
  refine ⟨div_nonneg (sub_nonneg.mpr h1) hd_pos.le, (div_lt_one hd_pos).mpr (by linarith)⟩

/-- Exact transport budget identity when `0 ≤ θ` and `j* < N`:
`prefixUnsafeDistSum ξ S j* + k* * d_{j*} = θ * N`. -/
theorem prefixUnsafeDistSum_add_splitFrac_mul {N : ℕ} (ξ : Fin N → E) (S : Set E)
    {θ : ℝ} (hθ : 0 ≤ θ) (hj : worstCaseSplitIdx ξ S θ < N) :
    prefixUnsafeDistSum ξ S (worstCaseSplitIdx ξ S θ) +
      worstCaseSplitFrac ξ S θ * Metric.infDist (ξ ⟨worstCaseSplitIdx ξ S θ, hj⟩) Sᶜ =
        θ * (N : ℝ) := by
  rw [worstCaseSplitFrac_def, dite_eq_left hj,
    div_mul_cancel₀ _ (infDist_worstCaseSplitIdx_pos ξ S hθ hj).ne']
  ring

/-- Fraction of mass moved to `closestUnsafePoint` at sample index `i : Fin N`: `1` for `i < j*`,
`k*` for `i = j*`, and `0` for `i > j*`. -/
noncomputable def worstCaseMoveFrac {N : ℕ} (ξ : Fin N → E) (S : Set E) (θ : ℝ) (i : Fin N) : ℝ :=
  if (i : ℕ) < worstCaseSplitIdx ξ S θ then 1
  else if (i : ℕ) = worstCaseSplitIdx ξ S θ then worstCaseSplitFrac ξ S θ
  else 0

/-- Definitional unfolding of `ChanceConstrained.worstCaseMoveFrac`. -/
theorem worstCaseMoveFrac_def {N : ℕ} (ξ : Fin N → E) (S : Set E) (θ : ℝ) (i : Fin N) :
    worstCaseMoveFrac ξ S θ i =
      if (i : ℕ) < worstCaseSplitIdx ξ S θ then 1
      else if (i : ℕ) = worstCaseSplitIdx ξ S θ then worstCaseSplitFrac ξ S θ
      else 0 :=
  rfl

/-- Every moved-mass fraction `worstCaseMoveFrac ξ S θ i` lies in `[0, 1]` when `0 ≤ θ`. -/
theorem worstCaseMoveFrac_mem_Icc {N : ℕ} (ξ : Fin N → E) (S : Set E)
    {θ : ℝ} (hθ : 0 ≤ θ) (i : Fin N) :
    worstCaseMoveFrac ξ S θ i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [worstCaseMoveFrac_def]
  split_ifs with hlt heq
  · exact ⟨zero_le_one, le_rfl⟩
  · have hk := worstCaseSplitFrac_mem_Ico ξ S hθ (heq ▸ i.isLt)
    exact ⟨hk.1, hk.2.le⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Weight vector on `Fin N ⊕ Fin N` for the worst-case discrete distribution: for each sample `i`,
weight `worstCaseMoveFrac ξ S θ i / N` is placed at `closestUnsafePoint (ξ i)` and weight
`(1 - worstCaseMoveFrac ξ S θ i) / N` remains at `ξ i`. -/
noncomputable def worstCaseWeights {N : ℕ} (ξ : Fin N → E) (S : Set E) (θ : ℝ) :
    Fin N ⊕ Fin N → ℝ :=
  Sum.elim (fun i ↦ worstCaseMoveFrac ξ S θ i / (N : ℝ))
    (fun i ↦ (1 - worstCaseMoveFrac ξ S θ i) / (N : ℝ))

/-- Definitional unfolding of `ChanceConstrained.worstCaseWeights`. -/
theorem worstCaseWeights_def {N : ℕ} (ξ : Fin N → E) (S : Set E) (θ : ℝ) :
    worstCaseWeights ξ S θ =
      Sum.elim (fun i ↦ worstCaseMoveFrac ξ S θ i / (N : ℝ))
        (fun i ↦ (1 - worstCaseMoveFrac ξ S θ i) / (N : ℝ)) :=
  rfl

@[simp, grind =]
theorem worstCaseWeights_inl {N : ℕ} (ξ : Fin N → E) (S : Set E) (θ : ℝ) (i : Fin N) :
    worstCaseWeights ξ S θ (Sum.inl i) = worstCaseMoveFrac ξ S θ i / (N : ℝ) :=
  rfl

@[simp, grind =]
theorem worstCaseWeights_inr {N : ℕ} (ξ : Fin N → E) (S : Set E) (θ : ℝ) (i : Fin N) :
    worstCaseWeights ξ S θ (Sum.inr i) = (1 - worstCaseMoveFrac ξ S θ i) / (N : ℝ) :=
  rfl

/-- Coupling matrix on `(Fin N ⊕ Fin N) × Fin N` pairing each split piece of sample `i` with
sample `i` of the empirical distribution. -/
noncomputable def worstCaseCouplingMatrix {N : ℕ} (ξ : Fin N → E) (S : Set E) (θ : ℝ) :
    Fin N ⊕ Fin N → Fin N → ℝ :=
  fun p j ↦ match p with
    | Sum.inl i => if i = j then worstCaseMoveFrac ξ S θ i / (N : ℝ) else 0
    | Sum.inr i => if i = j then (1 - worstCaseMoveFrac ξ S θ i) / (N : ℝ) else 0

/-- Definitional unfolding of `ChanceConstrained.worstCaseCouplingMatrix`. -/
theorem worstCaseCouplingMatrix_def {N : ℕ} (ξ : Fin N → E) (S : Set E) (θ : ℝ) :
    worstCaseCouplingMatrix ξ S θ = fun p j ↦ match p with
      | Sum.inl i => if i = j then worstCaseMoveFrac ξ S θ i / (N : ℝ) else 0
      | Sum.inr i => if i = j then (1 - worstCaseMoveFrac ξ S θ i) / (N : ℝ) else 0 :=
  rfl

/-- `worstCaseWeights ξ S θ` is a probability weight vector whenever `0 < N` and `0 ≤ θ`. -/
theorem isWeightVec_worstCaseWeights {N : ℕ} (hN : 0 < N) (ξ : Fin N → E) (S : Set E)
    {θ : ℝ} (hθ : 0 ≤ θ) : IsWeightVec (worstCaseWeights ξ S θ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨fun p ↦ ?_, ?_⟩
  · cases p with
    | inl i => exact div_nonneg (worstCaseMoveFrac_mem_Icc ξ S hθ i).1 hN_pos.le
    | inr i => exact div_nonneg (sub_nonneg.mpr (worstCaseMoveFrac_mem_Icc ξ S hθ i).2) hN_pos.le
  · rw [Fintype.sum_sum_type]
    simp only [worstCaseWeights, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib]
    have hterm : ∀ i : Fin N,
        worstCaseMoveFrac ξ S θ i / (N : ℝ) + (1 - worstCaseMoveFrac ξ S θ i) / (N : ℝ) =
          (N : ℝ)⁻¹ := fun i ↦ by rw [← add_div, add_sub_cancel, one_div]
    simp_rw [hterm]
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hN_pos.ne']

/-- `worstCaseCouplingMatrix ξ S θ` couples `worstCaseWeights ξ S θ` with uniform `1 / N`
weights. -/
theorem isDiscreteCoupling_worstCaseCouplingMatrix {N : ℕ} (hN : 0 < N) (ξ : Fin N → E)
    (S : Set E) {θ : ℝ} (hθ : 0 ≤ θ) :
    IsDiscreteCoupling (worstCaseWeights ξ S θ) (fun _ : Fin N ↦ (N : ℝ)⁻¹)
      (worstCaseCouplingMatrix ξ S θ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨fun p j ↦ ?_, fun p ↦ ?_, fun j ↦ ?_⟩
  · cases p with
    | inl i =>
      simp only [worstCaseCouplingMatrix]; split_ifs
      · exact div_nonneg (worstCaseMoveFrac_mem_Icc ξ S hθ i).1 hN_pos.le
      · exact le_rfl
    | inr i =>
      simp only [worstCaseCouplingMatrix]; split_ifs
      · exact div_nonneg (sub_nonneg.mpr (worstCaseMoveFrac_mem_Icc ξ S hθ i).2) hN_pos.le
      · exact le_rfl
  · cases p with
    | inl i => simp [worstCaseCouplingMatrix, worstCaseWeights]
    | inr i => simp [worstCaseCouplingMatrix, worstCaseWeights]
  · rw [Fintype.sum_sum_type]
    simp only [worstCaseCouplingMatrix, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← add_div, add_sub_cancel, one_div]

private lemma sum_fin_split_at {N jStar : ℕ} (hj : jStar < N) (f : Fin N → ℝ) :
    ∑ i : Fin N, f i =
      (∑ i ∈ Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < jStar, f i) +
      f ⟨jStar, hj⟩ +
      (∑ i ∈ Finset.univ.filter fun i : Fin N ↦ jStar < (i : ℕ), f i) := by
  classical
  have hpart : (Finset.univ : Finset (Fin N)) =
      (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < jStar) ∪
        ({⟨jStar, hj⟩} ∪ Finset.univ.filter fun i : Fin N ↦ jStar < (i : ℕ)) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
      Finset.mem_singleton, Fin.ext_iff, true_iff]
    omega
  have hdisj1 : Disjoint (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < jStar)
      ({⟨jStar, hj⟩} ∪ Finset.univ.filter fun i : Fin N ↦ jStar < (i : ℕ)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton, Fin.ext_iff] at hi1 hi2
    omega
  have hdisj2 : Disjoint ({⟨jStar, hj⟩} : Finset (Fin N))
      (Finset.univ.filter fun i : Fin N ↦ jStar < (i : ℕ)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_singleton, Fin.ext_iff, Finset.mem_filter, Finset.mem_univ,
      true_and] at hi1 hi2
    omega
  conv_lhs => rw [hpart]
  rw [Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton, add_assoc]

/-- Transport-budget bound for `worstCaseMoveFrac`:
`∑ i, worstCaseMoveFrac ξ S θ i * Metric.infDist (ξ i) Sᶜ ≤ θ * N` whenever `0 ≤ θ`. -/
theorem sum_moveFrac_mul_infDist_le {N : ℕ} (ξ : Fin N → E) (S : Set E)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    ∑ i : Fin N, worstCaseMoveFrac ξ S θ i * Metric.infDist (ξ i) Sᶜ ≤ θ * (N : ℝ) := by
  classical
  set jStar := worstCaseSplitIdx ξ S θ
  by_cases hj : jStar < N
  · have hsplit : ∑ i : Fin N, worstCaseMoveFrac ξ S θ i * Metric.infDist (ξ i) Sᶜ =
        prefixUnsafeDistSum ξ S jStar +
          worstCaseSplitFrac ξ S θ * Metric.infDist (ξ ⟨jStar, hj⟩) Sᶜ := by
      rw [sum_fin_split_at hj]
      have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < jStar),
          worstCaseMoveFrac ξ S θ i * Metric.infDist (ξ i) Sᶜ =
            prefixUnsafeDistSum ξ S jStar := by
        rw [prefixUnsafeDistSum_def]
        exact Finset.sum_congr rfl fun i hi ↦ by
          simp [worstCaseMoveFrac_def, jStar, (Finset.mem_filter.mp hi).2]
      have h2 : worstCaseMoveFrac ξ S θ ⟨jStar, hj⟩ = worstCaseSplitFrac ξ S θ := by
        simp [worstCaseMoveFrac_def, jStar]
      have h3 : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ jStar < (i : ℕ)),
          worstCaseMoveFrac ξ S θ i * Metric.infDist (ξ i) Sᶜ = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hgt : jStar < (i : ℕ) := (Finset.mem_filter.mp hi).2
          simp [worstCaseMoveFrac_def, jStar, show ¬ (i : ℕ) < jStar by omega,
            show (i : ℕ) ≠ jStar by omega]
      rw [h1, h2, h3, add_zero]
    rw [hsplit]
    exact (prefixUnsafeDistSum_add_splitFrac_mul ξ S hθ hj).le
  · have hj_eq : jStar = N := le_antisymm (worstCaseSplitIdx_le ξ S θ) (not_lt.mp hj)
    have hsum_eq : ∑ i : Fin N, worstCaseMoveFrac ξ S θ i * Metric.infDist (ξ i) Sᶜ =
        prefixUnsafeDistSum ξ S jStar := by
      rw [prefixUnsafeDistSum_def]
      have hall : (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < jStar) = Finset.univ := by
        ext i; simp [hj_eq]
      rw [hall]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hlt : (i : ℕ) < worstCaseSplitIdx ξ S θ := by
        change (i : ℕ) < jStar; rw [hj_eq]; exact i.isLt
      simp [worstCaseMoveFrac_def, hlt]
    rw [hsum_eq]
    exact prefixUnsafeDistSum_worstCaseSplitIdx_le ξ S hθ

private lemma sum_max_sub_infDist_eq_of_monotone {N : ℕ} (ξ : Fin N → E) (S : Set E)
    {jStar : ℕ} (hj : jStar < N)
    (hmono : Monotone fun i : Fin N ↦ Metric.infDist (ξ i) Sᶜ) :
    ∑ i : Fin N, max (Metric.infDist (ξ ⟨jStar, hj⟩) Sᶜ - Metric.infDist (ξ i) Sᶜ) 0 =
      (jStar : ℝ) * Metric.infDist (ξ ⟨jStar, hj⟩) Sᶜ - prefixUnsafeDistSum ξ S jStar := by
  classical
  set γ : ℝ := Metric.infDist (ξ ⟨jStar, hj⟩) Sᶜ
  have hpart : (Finset.univ : Finset (Fin N)) =
      (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < jStar) ∪
        (Finset.univ.filter fun i : Fin N ↦ jStar ≤ (i : ℕ)) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    omega
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < jStar)
      (Finset.univ.filter fun i : Fin N ↦ jStar ≤ (i : ℕ)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    omega
  rw [hpart, Finset.sum_union hdisj]
  have hlow : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < jStar),
      max (γ - Metric.infDist (ξ i) Sᶜ) 0 =
      (jStar : ℝ) * γ - prefixUnsafeDistSum ξ S jStar := by
    have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < jStar),
        max (γ - Metric.infDist (ξ i) Sᶜ) 0 = γ - Metric.infDist (ξ i) Sᶜ := fun i hi ↦ by
      have hlt : (i : ℕ) < jStar := (Finset.mem_filter.mp hi).2
      exact max_eq_left (sub_nonneg.mpr (hmono (Fin.le_def.mpr hlt.le)))
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← prefixUnsafeDistSum_def, card_filter_fin_lt hj.le]
  have hhigh : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ jStar ≤ (i : ℕ)),
      max (γ - Metric.infDist (ξ i) Sᶜ) 0 = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hge : jStar ≤ (i : ℕ) := (Finset.mem_filter.mp hi).2
    exact max_eq_right (sub_nonpos.mpr (hmono (Fin.le_def.mpr hge)))
  rw [hlow, hhigh, add_zero]

end WorstCaseIndices

section KantorovichBound

/-- Identification of `TauCeti.Probability.empiricalFiniteMeasure ξ` with
`MeasureTheory.finiteProbMeasure ξ (fun _ ↦ (N : ℝ)⁻¹)` when `0 < N`. -/
theorem empiricalFiniteMeasure_eq_finiteProbMeasure {X : Type*} [MeasurableSpace X]
    {N : ℕ} (hN : 0 < N) (ξ : Fin N → X) :
    (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure X) =
      finiteProbMeasure ξ (fun _ : Fin N ↦ (N : ℝ)⁻¹) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [TauCeti.Probability.empiricalFiniteMeasure_toMeasure, finiteProbMeasure_def]
  simp only [Fintype.card_fin]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.ofReal_inv_of_pos hN_pos, ENNReal.ofReal_natCast]

/-- Kantorovich–Rubinstein upper bound for any probability measure `P` in the empirical
1-Wasserstein ball and any threshold `γ > 0`:
`γ * P.real Sᶜ ≤ θ + (1 / N) * ∑ i, max (γ - infDist (ξ i) Sᶜ) 0`. -/
theorem mul_measureReal_compl_le_of_mem_empiricalWassersteinBall {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] {N : ℕ}
    (ξ : Fin N → X) {S : Set X} (hS : IsOpen S) {θ : ℝ} (hθ : 0 ≤ θ)
    {P : Measure X} (hP : P ∈ empiricalWassersteinBall 1 Set.univ ξ θ)
    {γ : ℝ} (hγ : 0 < γ) :
    γ * P.real Sᶜ ≤
      θ + (N : ℝ)⁻¹ * ∑ i : Fin N, max (γ - Metric.infDist (ξ i) Sᶜ) 0 := by
  have : IsProbabilityMeasure P := hP.1
  let g : X → ℝ := fun z ↦ max (γ - Metric.infDist z Sᶜ) 0
  have hg_lip : LipschitzWith 1 g := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, g]
    calc |max (γ - Metric.infDist x Sᶜ) 0 - max (γ - Metric.infDist y Sᶜ) 0|
        ≤ |(γ - Metric.infDist x Sᶜ) - (γ - Metric.infDist y Sᶜ)| :=
          abs_max_sub_max_le_abs _ _ 0
      _ = |Metric.infDist y Sᶜ - Metric.infDist x Sᶜ| := by
          rw [show (γ - Metric.infDist x Sᶜ) - (γ - Metric.infDist y Sᶜ) =
            Metric.infDist y Sᶜ - Metric.infDist x Sᶜ by ring]
      _ ≤ dist y x := by
          simpa [Real.dist_eq] using Metric.lipschitz_infDist_pt Sᶜ |>.dist_le_mul y x
      _ = dist x y := dist_comm y x
  have hg_bound : ∀ z : X, ‖g z‖ ≤ γ := fun z ↦ by
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [Metric.infDist_nonneg (x := z) (s := Sᶜ)]) hγ.le
  have hg_cont : Continuous g := hg_lip.continuous
  have hg_intP : Integrable g P :=
    Integrable.of_bound hg_cont.aestronglyMeasurable γ (Filter.Eventually.of_forall hg_bound)
  have hg_intEmp : Integrable g (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure X) :=
    Integrable.of_bound hg_cont.aestronglyMeasurable γ (Filter.Eventually.of_forall hg_bound)
  have hKR := (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hg_lip hg_intP
    hg_intEmp).trans hP.2.2
  have hKR_real : ∫ z, g z ∂P -
      ∫ z, g z ∂(TauCeti.Probability.empiricalFiniteMeasure ξ : Measure X) ≤ θ := by
    have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top hKR
    rw [ENNReal.toReal_ofReal hθ] at hmono
    by_cases hsub : 0 ≤ ∫ z, g z ∂P -
        ∫ z, g z ∂(TauCeti.Probability.empiricalFiniteMeasure ξ : Measure X)
    · rwa [ENNReal.toReal_ofReal hsub] at hmono
    · linarith
  have hP_lb : γ * P.real Sᶜ ≤ ∫ z, g z ∂P := by
    have hpt : ∀ z : X, Sᶜ.indicator (fun _ ↦ γ) z ≤ g z := fun z ↦ by
      by_cases hz : z ∈ Sᶜ
      · simp [Set.indicator_of_mem hz, g, Metric.infDist_zero_of_mem hz, hγ.le]
      · simp [Set.indicator_of_notMem hz, g]
    have hind_int : Integrable (Sᶜ.indicator (fun _ : X ↦ γ)) P :=
      (integrable_const γ).indicator hS.isClosed_compl.measurableSet
    calc γ * P.real Sᶜ = ∫ z, Sᶜ.indicator (fun _ : X ↦ γ) z ∂P := by
          rw [integral_indicator_const _ hS.isClosed_compl.measurableSet, smul_eq_mul, mul_comm]
      _ ≤ ∫ z, g z ∂P := integral_mono hind_int hg_intP hpt
  have hemp : ∫ z, g z ∂(TauCeti.Probability.empiricalFiniteMeasure ξ : Measure X) =
      (N : ℝ)⁻¹ * ∑ i : Fin N, max (γ - Metric.infDist (ξ i) Sᶜ) 0 := by
    rw [TauCeti.Probability.integral_empiricalFiniteMeasure hg_cont.stronglyMeasurable,
      Fintype.card_fin, smul_eq_mul]
  linarith

end KantorovichBound

section WorstCaseDistribution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a finite-dimensional real normed space, every point `x : E` has a closest point in the
complement `Sᶜ` of any open set `S` with `Sᶜ.Nonempty`. -/
theorem exists_closestUnsafePoint {S : Set E} (hS : IsOpen S) (hne : Sᶜ.Nonempty) (x : E) :
    ∃ y ∈ Sᶜ, dist x y = Metric.infDist x Sᶜ := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨y, hy, hdist⟩ := hS.isClosed_compl.exists_infDist_eq_dist hne x
  exact ⟨y, hy, hdist.symm⟩

/-- Chosen closest unsafe point in `Sᶜ` to `x : E` when `S` is open and `Sᶜ.Nonempty`. -/
noncomputable def closestUnsafePoint {S : Set E} (hS : IsOpen S) (hne : Sᶜ.Nonempty) (x : E) : E :=
  Classical.choose (exists_closestUnsafePoint hS hne x)

/-- Specification of `ChanceConstrained.closestUnsafePoint`: it lies in `Sᶜ` and attains
`Metric.infDist x Sᶜ`. -/
theorem closestUnsafePoint_spec {S : Set E} (hS : IsOpen S) (hne : Sᶜ.Nonempty) (x : E) :
    closestUnsafePoint hS hne x ∈ Sᶜ ∧
      dist x (closestUnsafePoint hS hne x) = Metric.infDist x Sᶜ :=
  Classical.choose_spec (exists_closestUnsafePoint hS hne x)

/-- Support map on `Fin N ⊕ Fin N` for the worst-case discrete distribution: left indices carry
moved unsafe points `closestUnsafePoint hS hne (ξ i)` and right indices carry original points
`ξ i`. -/
noncomputable def worstCaseSupport {N : ℕ} (ξ : Fin N → E) {S : Set E} (hS : IsOpen S)
    (hne : Sᶜ.Nonempty) : Fin N ⊕ Fin N → E :=
  Sum.elim (fun i ↦ closestUnsafePoint hS hne (ξ i)) ξ

/-- Definitional unfolding of `ChanceConstrained.worstCaseSupport`. -/
theorem worstCaseSupport_def {N : ℕ} (ξ : Fin N → E) {S : Set E} (hS : IsOpen S)
    (hne : Sᶜ.Nonempty) :
    worstCaseSupport ξ hS hne = Sum.elim (fun i ↦ closestUnsafePoint hS hne (ξ i)) ξ :=
  rfl

@[simp, grind =]
theorem worstCaseSupport_inl {N : ℕ} (ξ : Fin N → E) {S : Set E} (hS : IsOpen S)
    (hne : Sᶜ.Nonempty) (i : Fin N) :
    worstCaseSupport ξ hS hne (Sum.inl i) = closestUnsafePoint hS hne (ξ i) :=
  rfl

@[simp, grind =]
theorem worstCaseSupport_inr {N : ℕ} (ξ : Fin N → E) {S : Set E} (hS : IsOpen S)
    (hne : Sᶜ.Nonempty) (i : Fin N) :
    worstCaseSupport ξ hS hne (Sum.inr i) = ξ i :=
  rfl

section MeasurableWorstCase

variable [MeasurableSpace E]

/-- Explicit worst-case discrete probability distribution attaining the 1-Wasserstein worst-case
unsafe probability over the empirical ball. -/
noncomputable def worstCaseMeasure {N : ℕ} (ξ : Fin N → E) {S : Set E} (hS : IsOpen S)
    (hne : Sᶜ.Nonempty) (θ : ℝ) : Measure E :=
  finiteProbMeasure (worstCaseSupport ξ hS hne) (worstCaseWeights ξ S θ)

/-- Definitional unfolding of `ChanceConstrained.worstCaseMeasure`. -/
theorem worstCaseMeasure_def {N : ℕ} (ξ : Fin N → E) {S : Set E} (hS : IsOpen S)
    (hne : Sᶜ.Nonempty) (θ : ℝ) :
    worstCaseMeasure ξ hS hne θ =
      finiteProbMeasure (worstCaseSupport ξ hS hne) (worstCaseWeights ξ S θ) :=
  rfl

/-- Explicit discrete optimal transport coupling between `worstCaseMeasure ξ hS hne θ` and the
empirical measure of `ξ`. -/
noncomputable def worstCaseCoupling {N : ℕ} (ξ : Fin N → E) {S : Set E} (hS : IsOpen S)
    (hne : Sᶜ.Nonempty) (θ : ℝ) : Measure (E × E) :=
  discreteCouplingMeasure (worstCaseSupport ξ hS hne) ξ (worstCaseCouplingMatrix ξ S θ)

/-- Definitional unfolding of `ChanceConstrained.worstCaseCoupling`. -/
theorem worstCaseCoupling_def {N : ℕ} (ξ : Fin N → E) {S : Set E} (hS : IsOpen S)
    (hne : Sᶜ.Nonempty) (θ : ℝ) :
    worstCaseCoupling ξ hS hne θ =
      discreteCouplingMeasure (worstCaseSupport ξ hS hne) ξ (worstCaseCouplingMatrix ξ S θ) :=
  rfl

/-- `worstCaseMeasure ξ hS hne θ` is a probability measure whenever `0 < N` and `0 ≤ θ`. -/
theorem isProbabilityMeasure_worstCaseMeasure {N : ℕ} (hN : 0 < N) (ξ : Fin N → E)
    {S : Set E} (hS : IsOpen S) (hne : Sᶜ.Nonempty) {θ : ℝ} (hθ : 0 ≤ θ) :
    IsProbabilityMeasure (worstCaseMeasure ξ hS hne θ) :=
  isProbabilityMeasure_finiteProbMeasure _ (isWeightVec_worstCaseWeights hN ξ S hθ)

/-- `worstCaseCoupling ξ hS hne θ` is a valid coupling of `worstCaseMeasure ξ hS hne θ` and the
empirical measure of `ξ`. -/
theorem isCoupling_worstCaseCoupling {N : ℕ} (hN : 0 < N) (ξ : Fin N → E)
    {S : Set E} (hS : IsOpen S) (hne : Sᶜ.Nonempty) {θ : ℝ} (hθ : 0 ≤ θ) :
    TauCeti.IsCoupling (worstCaseCoupling ξ hS hne θ) (worstCaseMeasure ξ hS hne θ)
      (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure E) := by
  rw [worstCaseCoupling_def, worstCaseMeasure_def, empiricalFiniteMeasure_eq_finiteProbMeasure hN]
  exact isCoupling_discreteCouplingMeasure _ _
    (isDiscreteCoupling_worstCaseCouplingMatrix hN ξ S hθ)

end MeasurableWorstCase

variable [MeasurableSpace E] [BorelSpace E]

/-- **Feasibility of the worst-case distribution**: `worstCaseMeasure ξ hS hne θ` belongs to
`empiricalWassersteinBall 1 Set.univ ξ θ` for every `0 < N`, `0 ≤ θ`, open `S` with `Sᶜ.Nonempty`,
and any sample `ξ : Fin N → E`. -/
theorem worstCaseMeasure_mem_empiricalWassersteinBall {N : ℕ} (hN : 0 < N) (ξ : Fin N → E)
    {S : Set E} (hS : IsOpen S) (hne : Sᶜ.Nonempty) {θ : ℝ} (hθ : 0 ≤ θ) :
    worstCaseMeasure ξ hS hne θ ∈ empiricalWassersteinBall 1 Set.univ ξ θ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨isProbabilityMeasure_worstCaseMeasure hN ξ hS hne hθ, by simp, ?_⟩
  rw [worstCaseMeasure_def, empiricalFiniteMeasure_eq_finiteProbMeasure hN]
  have hW := wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling (p := 1)
    one_ne_zero ENNReal.one_ne_top (worstCaseSupport ξ hS hne) ξ
    (isDiscreteCoupling_worstCaseCouplingMatrix hN ξ S hθ)
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hW
  refine hW.trans ?_
  rw [Fintype.sum_sum_type]
  have hright : ∑ i : Fin N, ∑ j : Fin N,
      ENNReal.ofReal (worstCaseCouplingMatrix ξ S θ (Sum.inr i) j) *
        edist (worstCaseSupport ξ hS hne (Sum.inr i)) (ξ j) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [worstCaseCouplingMatrix, worstCaseSupport, Sum.elim_inr]
    split_ifs with hij
    · subst hij; simp
    · simp
  have hleft : ∑ i : Fin N, ∑ j : Fin N,
      ENNReal.ofReal (worstCaseCouplingMatrix ξ S θ (Sum.inl i) j) *
        edist (worstCaseSupport ξ hS hne (Sum.inl i)) (ξ j) =
      ENNReal.ofReal ((∑ i : Fin N, worstCaseMoveFrac ξ S θ i * Metric.infDist (ξ i) Sᶜ) /
        (N : ℝ)) := by
    rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg fun i _ ↦
      div_nonneg (mul_nonneg (worstCaseMoveFrac_mem_Icc ξ S hθ i).1 Metric.infDist_nonneg)
        hN_pos.le]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp only [worstCaseCouplingMatrix, ↓reduceIte, worstCaseSupport, Sum.elim_inl, edist_dist]
      rw [dist_comm, (closestUnsafePoint_spec hS hne (ξ i)).2,
        ← ENNReal.ofReal_mul (div_nonneg (worstCaseMoveFrac_mem_Icc ξ S hθ i).1 hN_pos.le),
        div_mul_eq_mul_div]
    · intro j _ hji
      simp [worstCaseCouplingMatrix, Ne.symm hji]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  rw [hright, add_zero, hleft]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ hN_pos]
  exact sum_moveFrac_mul_infDist_le ξ S hθ

/-- Exact unsafe probability of `worstCaseMeasure` in the saturated case `j* = N`:
`worstCaseMeasure.real Sᶜ = 1`. -/
theorem worstCaseMeasure_real_compl_eq_one {N : ℕ} (hN : 0 < N) (ξ : Fin N → E)
    {S : Set E} (hS : IsOpen S) (hne : Sᶜ.Nonempty) (θ : ℝ)
    (hj : worstCaseSplitIdx ξ S θ = N) :
    (worstCaseMeasure ξ hS hne θ).real Sᶜ = 1 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [measureReal_def, worstCaseMeasure_def,
    finiteProbMeasure_apply _ _ hS.isClosed_compl.measurableSet, Fintype.sum_sum_type]
  have hright : ∑ i : Fin N, ENNReal.ofReal (worstCaseWeights ξ S θ (Sum.inr i)) *
      Sᶜ.indicator 1 (worstCaseSupport ξ hS hne (Sum.inr i)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      have hlt : (i : ℕ) < worstCaseSplitIdx ξ S θ := by rw [hj]; exact i.isLt
      simp [worstCaseMoveFrac_def, hlt]
  have hleft : ∑ i : Fin N, ENNReal.ofReal (worstCaseWeights ξ S θ (Sum.inl i)) *
      Sᶜ.indicator 1 (worstCaseSupport ξ hS hne (Sum.inl i)) = 1 := by
    have hterm : ∀ i : Fin N,
        ENNReal.ofReal (worstCaseWeights ξ S θ (Sum.inl i)) *
          Sᶜ.indicator 1 (worstCaseSupport ξ hS hne (Sum.inl i)) =
          ENNReal.ofReal ((N : ℝ)⁻¹) := fun i ↦ by
      have hlt : (i : ℕ) < worstCaseSplitIdx ξ S θ := by rw [hj]; exact i.isLt
      simp [worstCaseMoveFrac_def, hlt,
        Set.indicator_of_mem (closestUnsafePoint_spec hS hne (ξ i)).1, one_div]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.ofReal_inv_of_pos hN_pos, ENNReal.ofReal_natCast,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hN.ne') (ENNReal.natCast_ne_top N)]
  rw [hright, add_zero, hleft, ENNReal.toReal_one]

/-- Exact unsafe probability of `worstCaseMeasure` in the unsaturated case `j* < N` under sorted
distances `Monotone (fun i ↦ Metric.infDist (ξ i) Sᶜ)`:
`worstCaseMeasure.real Sᶜ = (j* + k*) / N`. -/
theorem worstCaseMeasure_real_compl_eq_div {N : ℕ} (hN : 0 < N) (ξ : Fin N → E)
    {S : Set E} (hS : IsOpen S) (hne : Sᶜ.Nonempty) {θ : ℝ} (hθ : 0 ≤ θ)
    (hmono : Monotone fun i : Fin N ↦ Metric.infDist (ξ i) Sᶜ)
    (hj : worstCaseSplitIdx ξ S θ < N) :
    (worstCaseMeasure ξ hS hne θ).real Sᶜ =
      ((worstCaseSplitIdx ξ S θ : ℝ) + worstCaseSplitFrac ξ S θ) / (N : ℝ) := by
  classical
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set jStar := worstCaseSplitIdx ξ S θ
  have hd_j_pos : 0 < Metric.infDist (ξ ⟨jStar, hj⟩) Sᶜ :=
    infDist_worstCaseSplitIdx_pos ξ S hθ hj
  have hsafe : ∀ i : Fin N, jStar ≤ (i : ℕ) → ξ i ∉ Sᶜ := fun i hi hmem ↦ by
    have h0 : Metric.infDist (ξ i) Sᶜ = 0 := Metric.infDist_zero_of_mem hmem
    linarith [hmono (a := ⟨jStar, hj⟩) (b := i) (Fin.le_def.mpr hi)]
  rw [measureReal_def, worstCaseMeasure_def,
    finiteProbMeasure_apply _ _ hS.isClosed_compl.measurableSet, Fintype.sum_sum_type]
  have hright : ∑ i : Fin N, ENNReal.ofReal (worstCaseWeights ξ S θ (Sum.inr i)) *
      Sᶜ.indicator 1 (worstCaseSupport ξ hS hne (Sum.inr i)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      by_cases hlt : (i : ℕ) < jStar
      · simp [worstCaseMoveFrac_def, jStar, hlt]
      · simp [Set.indicator_of_notMem (hsafe i (not_lt.mp hlt))]
  have hleft : ∑ i : Fin N, ENNReal.ofReal (worstCaseWeights ξ S θ (Sum.inl i)) *
      Sᶜ.indicator 1 (worstCaseSupport ξ hS hne (Sum.inl i)) =
      ENNReal.ofReal (((jStar : ℝ) + worstCaseSplitFrac ξ S θ) / (N : ℝ)) := by
    have hterm : ∀ i : Fin N,
        ENNReal.ofReal (worstCaseWeights ξ S θ (Sum.inl i)) *
          Sᶜ.indicator 1 (worstCaseSupport ξ hS hne (Sum.inl i)) =
          ENNReal.ofReal (worstCaseMoveFrac ξ S θ i / (N : ℝ)) := fun i ↦ by
      simp [Set.indicator_of_mem (closestUnsafePoint_spec hS hne (ξ i)).1]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
      div_nonneg (worstCaseMoveFrac_mem_Icc ξ S hθ i).1 hN_pos.le, ← Finset.sum_div]
    congr 2
    rw [sum_fin_split_at hj]
    have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < jStar),
        worstCaseMoveFrac ξ S θ i = (jStar : ℝ) := by
      have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < jStar),
          worstCaseMoveFrac ξ S θ i = 1 := fun i hi ↦ by
        simp [worstCaseMoveFrac_def, jStar, (Finset.mem_filter.mp hi).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one,
        card_filter_fin_lt hj.le]
    have h2 : worstCaseMoveFrac ξ S θ ⟨jStar, hj⟩ = worstCaseSplitFrac ξ S θ := by
      simp [worstCaseMoveFrac_def, jStar]
    have h3 : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ jStar < (i : ℕ)),
        worstCaseMoveFrac ξ S θ i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hgt : jStar < (i : ℕ) := (Finset.mem_filter.mp hi).2
        simp [worstCaseMoveFrac_def, jStar, show ¬ (i : ℕ) < jStar by omega,
          show (i : ℕ) ≠ jStar by omega]
    rw [h1, h2, h3, add_zero]
  rw [hright, add_zero, hleft, ENNReal.toReal_ofReal]
  have hk := (worstCaseSplitFrac_mem_Ico ξ S hθ hj).1
  positivity

/-- **Worst-case optimality**: for sorted sample distances
`Monotone (fun i ↦ Metric.infDist (ξ i) Sᶜ)`, every distribution `P` in the empirical 1-Wasserstein
ball satisfies `P.real Sᶜ ≤ (worstCaseMeasure ξ hS hne θ).real Sᶜ`. -/
theorem measureReal_compl_le_worstCaseMeasure_real_compl {N : ℕ} (hN : 0 < N) (ξ : Fin N → E)
    {S : Set E} (hS : IsOpen S) (hne : Sᶜ.Nonempty) {θ : ℝ} (hθ : 0 ≤ θ)
    (hmono : Monotone fun i : Fin N ↦ Metric.infDist (ξ i) Sᶜ)
    {P : Measure E} (hP : P ∈ empiricalWassersteinBall 1 Set.univ ξ θ) :
    P.real Sᶜ ≤ (worstCaseMeasure ξ hS hne θ).real Sᶜ := by
  have : IsProbabilityMeasure P := hP.1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set jStar := worstCaseSplitIdx ξ S θ
  by_cases hj : jStar < N
  · rw [worstCaseMeasure_real_compl_eq_div hN ξ hS hne hθ hmono hj]
    set γ : ℝ := Metric.infDist (ξ ⟨jStar, hj⟩) Sᶜ
    have hγ_pos : 0 < γ := infDist_worstCaseSplitIdx_pos ξ S hθ hj
    have hKR := mul_measureReal_compl_le_of_mem_empiricalWassersteinBall ξ hS hθ hP hγ_pos
    rw [sum_max_sub_infDist_eq_of_monotone ξ S hj hmono] at hKR
    have hbudget := prefixUnsafeDistSum_add_splitFrac_mul ξ S hθ hj
    have hmul : γ * P.real Sᶜ ≤ γ * (((jStar : ℝ) + worstCaseSplitFrac ξ S θ) / (N : ℝ)) := by
      have hEq : θ + (N : ℝ)⁻¹ * ((jStar : ℝ) * γ - prefixUnsafeDistSum ξ S jStar) =
          γ * (((jStar : ℝ) + worstCaseSplitFrac ξ S θ) / (N : ℝ)) := by
        have : θ * (N : ℝ) - prefixUnsafeDistSum ξ S jStar =
            worstCaseSplitFrac ξ S θ * γ := by linarith
        field_simp [hN_pos.ne']
        linarith
      linarith
    exact le_of_mul_le_mul_left hmul hγ_pos
  · have hj_eq : jStar = N := le_antisymm (worstCaseSplitIdx_le ξ S θ) (not_lt.mp hj)
    rw [worstCaseMeasure_real_compl_eq_one hN ξ hS hne θ hj_eq, measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := P) (s := Sᶜ))

/-- Complete attainment statement (`IsGreatest`) for the worst-case 1-Wasserstein unsafe
probability over the empirical ambiguity ball. -/
theorem isGreatest_measureReal_compl_empiricalWassersteinBall {N : ℕ} (hN : 0 < N)
    (ξ : Fin N → E) {S : Set E} (hS : IsOpen S) (hne : Sᶜ.Nonempty) {θ : ℝ} (hθ : 0 ≤ θ)
    (hmono : Monotone fun i : Fin N ↦ Metric.infDist (ξ i) Sᶜ) :
    IsGreatest ((fun P : Measure E ↦ P.real Sᶜ) '' empiricalWassersteinBall 1 Set.univ ξ θ)
      ((worstCaseMeasure ξ hS hne θ).real Sᶜ) := by
  refine ⟨⟨worstCaseMeasure ξ hS hne θ,
    worstCaseMeasure_mem_empiricalWassersteinBall hN ξ hS hne hθ, rfl⟩, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  exact measureReal_compl_le_worstCaseMeasure_real_compl hN ξ hS hne hθ hmono hP

end WorstCaseDistribution

/-! ### 4. Deterministic reformulation and Big-$M$ linearization -/

section DeterministicAndBigM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Deterministic reformulation of 1-Wasserstein DRCC**: for any (not necessarily sorted) finite
sample `ξ : Fin N → E` (`0 < N`), radius `0 < θ`, risk tolerance `ε ∈ Set.Ioo 0 1`, and open safety
set `S` with `Sᶜ.Nonempty`, `∀ P ∈ empiricalWassersteinBall 1 Set.univ ξ θ, P.real Sᶜ ≤ ε` holds if
and only if there exist `γ ≥ 0` and `s : Fin N → ℝ` (`s ≥ 0`) with
`θ * N + ∑ i, s i ≤ ε * N * γ` and `γ - s i ≤ Metric.infDist (ξ i) Sᶜ` for all `i`. -/
theorem drcc_iff_exists_deterministic {N : ℕ} (hN : 0 < N) (ξ : Fin N → E)
    {S : Set E} (hS : IsOpen S) (hne : Sᶜ.Nonempty)
    {θ : ℝ} (hθ : 0 < θ) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ P ∈ empiricalWassersteinBall 1 Set.univ ξ θ, P.real Sᶜ ≤ ε) ↔
      ∃ γ : ℝ, 0 ≤ γ ∧ ∃ s : Fin N → ℝ, (∀ i, 0 ≤ s i) ∧
        θ * (N : ℝ) + ∑ i, s i ≤ ε * (N : ℝ) * γ ∧
        ∀ i, γ - s i ≤ Metric.infDist (ξ i) Sᶜ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  constructor
  · intro hdrcc
    let d : Fin N → ℝ := fun i ↦ Metric.infDist (ξ i) Sᶜ
    let σ : Equiv.Perm (Fin N) := Tuple.sort d
    let ξ' : Fin N → E := ξ ∘ σ
    have hmono' : Monotone fun i : Fin N ↦ Metric.infDist (ξ' i) Sᶜ :=
      Tuple.monotone_sort d
    have hball_eq : empiricalWassersteinBall 1 Set.univ ξ' θ =
        empiricalWassersteinBall 1 Set.univ ξ θ := by
      simp only [empiricalWassersteinBall_def, ξ',
        TauCeti.Probability.empiricalFiniteMeasure_comp_equiv σ ξ]
    have hw_mem : worstCaseMeasure ξ' hS hne θ ∈ empiricalWassersteinBall 1 Set.univ ξ θ := by
      rw [← hball_eq]
      exact worstCaseMeasure_mem_empiricalWassersteinBall hN ξ' hS hne hθ.le
    have hw_le : (worstCaseMeasure ξ' hS hne θ).real Sᶜ ≤ ε := hdrcc _ hw_mem
    have hj_lt : worstCaseSplitIdx ξ' S θ < N := by
      by_contra hnot
      have hj_eq : worstCaseSplitIdx ξ' S θ = N :=
        le_antisymm (worstCaseSplitIdx_le ξ' S θ) (not_lt.mp hnot)
      rw [worstCaseMeasure_real_compl_eq_one hN ξ' hS hne θ hj_eq] at hw_le
      linarith [hε.2]
    set jStar := worstCaseSplitIdx ξ' S θ
    set γ : ℝ := Metric.infDist (ξ' ⟨jStar, hj_lt⟩) Sᶜ
    have hγ_pos : 0 < γ := infDist_worstCaseSplitIdx_pos ξ' S hθ.le hj_lt
    refine ⟨γ, hγ_pos.le, fun i ↦ max (γ - Metric.infDist (ξ i) Sᶜ) 0,
      fun i ↦ le_max_right _ _, ?_, fun i ↦ ?_⟩
    · have hsum_perm : ∑ i : Fin N, max (γ - Metric.infDist (ξ i) Sᶜ) 0 =
          ∑ i : Fin N, max (γ - Metric.infDist (ξ' i) Sᶜ) 0 :=
        (Equiv.sum_comp σ (fun i : Fin N ↦ max (γ - Metric.infDist (ξ i) Sᶜ) 0)).symm
      rw [hsum_perm, sum_max_sub_infDist_eq_of_monotone ξ' S hj_lt hmono']
      have hbudget := prefixUnsafeDistSum_add_splitFrac_mul ξ' S hθ.le hj_lt
      rw [worstCaseMeasure_real_compl_eq_div hN ξ' hS hne hθ.le hmono' hj_lt] at hw_le
      have hle_N : (jStar : ℝ) + worstCaseSplitFrac ξ' S θ ≤ ε * (N : ℝ) :=
        (div_le_iff₀ hN_pos).mp hw_le
      have hmul_γ := mul_le_mul_of_nonneg_right hle_N hγ_pos.le
      nlinarith
    · have hle : γ - Metric.infDist (ξ i) Sᶜ ≤ max (γ - Metric.infDist (ξ i) Sᶜ) 0 :=
        le_max_left _ _
      linarith
  · rintro ⟨γ, hγ0, s, hs0, hbudget, hdist⟩ P hP
    have hγ_pos : 0 < γ := by
      have hsum0 : 0 ≤ ∑ i : Fin N, s i := Finset.sum_nonneg fun i _ ↦ hs0 i
      have hpos : 0 < ε * (N : ℝ) * γ := by nlinarith
      have hεN_pos : 0 < ε * (N : ℝ) := mul_pos hε.1 hN_pos
      nlinarith
    have hKR := mul_measureReal_compl_le_of_mem_empiricalWassersteinBall ξ hS hθ.le hP hγ_pos
    have hmax_le : ∑ i : Fin N, max (γ - Metric.infDist (ξ i) Sᶜ) 0 ≤ ∑ i : Fin N, s i :=
      Finset.sum_le_sum fun i _ ↦ max_le (by linarith [hdist i]) (hs0 i)
    have hmul : γ * P.real Sᶜ ≤ γ * ε := by
      have h1 : γ * P.real Sᶜ ≤ θ + (N : ℝ)⁻¹ * ∑ i : Fin N, s i :=
        hKR.trans (add_le_add_right (mul_le_mul_of_nonneg_left hmax_le (by positivity)) θ)
      have h2 : (N : ℝ) * (θ + (N : ℝ)⁻¹ * ∑ i : Fin N, s i) =
          θ * (N : ℝ) + ∑ i : Fin N, s i := by
        field_simp [hN_pos.ne']
      have h3 : (N : ℝ) * (γ * P.real Sᶜ) ≤ (N : ℝ) * (γ * ε) := by
        calc (N : ℝ) * (γ * P.real Sᶜ)
            ≤ (N : ℝ) * (θ + (N : ℝ)⁻¹ * ∑ i : Fin N, s i) :=
              mul_le_mul_of_nonneg_left h1 hN_pos.le
          _ = θ * (N : ℝ) + ∑ i : Fin N, s i := h2
          _ ≤ ε * (N : ℝ) * γ := hbudget
          _ = (N : ℝ) * (γ * ε) := by ring
      exact le_of_mul_le_mul_left h3 hN_pos
    exact le_of_mul_le_mul_left hmul hγ_pos

/-- **Open-halfspace deterministic reformulation**: specialization of
`ChanceConstrained.drcc_iff_exists_deterministic` to `S = openHalfspace φ b` (`φ ≠ 0`),
using the dual-norm distance formula `max (b - φ (ξ i)) 0 / ‖φ‖`. -/
theorem drcc_openHalfspace_iff_exists_deterministic [Nontrivial E] {N : ℕ} (hN : 0 < N)
    (ξ : Fin N → E) {φ : StrongDual ℝ E} (hφ : φ ≠ 0) (b : ℝ)
    {θ : ℝ} (hθ : 0 < θ) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ P ∈ empiricalWassersteinBall 1 Set.univ ξ θ, P.real (openHalfspace φ b)ᶜ ≤ ε) ↔
      ∃ γ : ℝ, 0 ≤ γ ∧ ∃ s : Fin N → ℝ, (∀ i, 0 ≤ s i) ∧
        θ * (N : ℝ) + ∑ i, s i ≤ ε * (N : ℝ) * γ ∧
        ∀ i, γ - s i ≤ max (b - φ (ξ i)) 0 / ‖φ‖ := by
  have hne : (openHalfspace φ b)ᶜ.Nonempty := by
    rw [compl_openHalfspace]
    exact nonempty_closedHalfspace hφ b
  rw [drcc_iff_exists_deterministic hN ξ (isOpen_openHalfspace φ b) hne hθ hε]
  simp_rw [compl_openHalfspace, infDist_closedHalfspace_eq hφ b]

/-- **Big-$M$ binary linearization**: eliminates the positive-part operator
`max (b - φ (ξ i)) 0 / ‖φ‖` via binary indicators `u : Fin N → ℝ` (`Optimization.IsBinary`)
whenever `M` dominates `|b - φ (ξ i)| / ‖φ‖` for all `i : Fin N`. -/
theorem drcc_openHalfspace_iff_exists_bigM [Nontrivial E] {N : ℕ} (hN : 0 < N)
    (ξ : Fin N → E) {φ : StrongDual ℝ E} (hφ : φ ≠ 0) (b : ℝ)
    {θ : ℝ} (hθ : 0 < θ) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {M : ℝ}
    (hM_data : ∀ i : Fin N, |b - φ (ξ i)| / ‖φ‖ ≤ M) :
    (∀ P ∈ empiricalWassersteinBall 1 Set.univ ξ θ, P.real (openHalfspace φ b)ᶜ ≤ ε) ↔
      ∃ γ : ℝ, 0 ≤ γ ∧ ∃ s : Fin N → ℝ, (∀ i, 0 ≤ s i) ∧
        ∃ u : Fin N → ℝ, (∀ i, Optimization.IsBinary (u i)) ∧
          θ * (N : ℝ) + ∑ i, s i ≤ ε * (N : ℝ) * γ ∧
          (∀ i, γ - s i ≤ (b - φ (ξ i)) / ‖φ‖ + M * u i) ∧
          (∀ i, γ - s i ≤ M * (1 - u i)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hφ_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ
  have hM_nonneg : 0 ≤ M :=
    (div_nonneg (abs_nonneg _) hφ_pos.le).trans (hM_data ⟨0, hN⟩)
  rw [drcc_openHalfspace_iff_exists_deterministic hN ξ hφ b hθ hε]
  constructor
  · rintro ⟨γ, hγ0, s, hs0, hbudget, hdist⟩
    set d : Fin N → ℝ := fun i ↦ max (b - φ (ξ i)) 0 / ‖φ‖
    have hd_le_M : ∀ i : Fin N, d i ≤ M := fun i ↦ by
      dsimp only [d]
      refine (div_le_div_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _))
        hφ_pos.le).trans (hM_data i)
    set γ' : ℝ := min γ M
    have hγ'_nonneg : 0 ≤ γ' := le_min hγ0 hM_nonneg
    have hγ'_le_M : γ' ≤ M := min_le_right _ _
    let s' : Fin N → ℝ := fun i ↦ max (γ' - d i) 0
    have hs'_nonneg : ∀ i, 0 ≤ s' i := fun i ↦ le_max_right _ _
    have hbudget' : θ * (N : ℝ) + ∑ i, s' i ≤ ε * (N : ℝ) * γ' := by
      rcases le_total γ M with hle | hge
      · have hγ'_eq : γ' = γ := min_eq_left hle
        have hs'_le : ∑ i, s' i ≤ ∑ i, s i :=
          Finset.sum_le_sum fun i _ ↦ max_le (by rw [hγ'_eq]; linarith [hdist i]) (hs0 i)
        rw [hγ'_eq]
        linarith
      · have hγ'_eq : γ' = M := min_eq_right hge
        have hs'_eq : ∀ i : Fin N, s' i = M - d i := fun i ↦ by
          dsimp only [s']
          rw [hγ'_eq, max_eq_left (sub_nonneg.mpr (hd_le_M i))]
        have hs_ge : ∀ i : Fin N, γ - d i ≤ s i := fun i ↦ by linarith [hdist i]
        have hsum_diff : (N : ℝ) * (γ - M) ≤ ∑ i : Fin N, (s i - s' i) := by
          have hpt : ∀ i : Fin N, γ - M ≤ s i - s' i := fun i ↦ by
            rw [hs'_eq i]; linarith [hs_ge i]
          calc (N : ℝ) * (γ - M) = ∑ _i : Fin N, (γ - M) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ ≤ ∑ i : Fin N, (s i - s' i) := Finset.sum_le_sum fun i _ ↦ hpt i
        rw [Finset.sum_sub_distrib] at hsum_diff
        rw [hγ'_eq]
        have hε_lt1 : ε < 1 := hε.2
        nlinarith [mul_le_mul_of_nonneg_left (sub_nonneg.mpr hge) hN_pos.le]
    classical
    let u : Fin N → ℝ := fun i ↦ if b - φ (ξ i) ≤ 0 then 1 else 0
    refine ⟨γ', hγ'_nonneg, s', hs'_nonneg, u, fun i ↦ Optimization.isBinary_ite _, hbudget',
      fun i ↦ ?_, fun i ↦ ?_⟩
    · have hle_d : γ' - s' i ≤ d i := by
        have : γ' - d i ≤ s' i := le_max_left _ _
        linarith
      dsimp only [u]
      split_ifs with hneg
      · have hd0 : d i = 0 := by
          dsimp only [d]; rw [max_eq_right hneg, zero_div]
        have hneg_ge : -M ≤ (b - φ (ξ i)) / ‖φ‖ := by
          have habs := hM_data i
          have hneg_abs : |b - φ (ξ i)| = -(b - φ (ξ i)) := abs_of_nonpos hneg
          rw [hneg_abs, neg_div] at habs
          linarith
        rw [hd0] at hle_d
        linarith
      · push Not at hneg
        have hd_eq : d i = (b - φ (ξ i)) / ‖φ‖ := by
          dsimp only [d]; rw [max_eq_left hneg.le]
        rw [hd_eq] at hle_d
        linarith
    · dsimp only [u]
      split_ifs with hneg
      · have hd0 : d i = 0 := by
          dsimp only [d]; rw [max_eq_right hneg, zero_div]
        have hle0 : γ' - s' i ≤ 0 := by
          have : γ' - d i ≤ s' i := le_max_left _ _
          rw [hd0, sub_zero] at this
          linarith
        linarith
      · have hleM : γ' - s' i ≤ M := by linarith [hs'_nonneg i, hγ'_le_M]
        linarith
  · rintro ⟨γ, hγ0, s, hs0, u, hu, hbudget, h1, h2⟩
    refine ⟨γ, hγ0, s, hs0, hbudget, fun i ↦ ?_⟩
    rcases hu i with hu0 | hu1
    · have hi1 := h1 i
      rw [hu0, mul_zero, add_zero] at hi1
      exact hi1.trans (div_le_div_of_nonneg_right (le_max_left _ _) hφ_pos.le)
    · have hi2 := h2 i
      rw [hu1, sub_self, mul_zero] at hi2
      exact hi2.trans (div_nonneg (le_max_right _ _) hφ_pos.le)

/-- Concrete positive and negative witnesses for `drcc_openHalfspace_iff_exists_bigM` on `ℝ`
with `N = 2`, `ξ = ![0, 0]`, `φ = id`, `b = 4`, `θ = 1`, `ε = 1 / 2`, and `M = 4`:
the DRCC holds at `θ = 1` (since `dist(0, [4, ∞)) = 4` allows at most `1 / 4 ≤ 1 / 2` unsafe mass)
and fails at `θ = 3` (where `3 / 4 > 1 / 2`). -/
theorem drcc_openHalfspace_real_witness :
    let φ : StrongDual ℝ ℝ := ContinuousLinearMap.id ℝ ℝ
    let ξ : Fin 2 → ℝ := ![0, 0]
    (∀ P ∈ empiricalWassersteinBall 1 Set.univ ξ 1, P.real (openHalfspace φ 4)ᶜ ≤ 1 / 2) ∧
      ¬ (∀ P ∈ empiricalWassersteinBall 1 Set.univ ξ 3, P.real (openHalfspace φ 4)ᶜ ≤ 1 / 2) := by
  intro φ ξ
  have hnorm : ‖φ‖ = 1 := ContinuousLinearMap.norm_id
  have hφ : φ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnorm
    norm_num at hnorm
  have hε : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  constructor
  · rw [drcc_openHalfspace_iff_exists_bigM (by norm_num) ξ hφ 4 (by norm_num) hε (M := 4)
      (fun i ↦ by fin_cases i <;> simp [φ, ξ, hnorm])]
    refine ⟨4, by norm_num, fun _ ↦ 0, fun _ ↦ le_rfl, fun _ ↦ 0,
      fun _ ↦ Optimization.isBinary_zero, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · norm_num
    · fin_cases i <;> simp [φ, ξ, hnorm]
    · norm_num
  · rw [drcc_openHalfspace_iff_exists_deterministic (by norm_num) ξ hφ 4 (by norm_num) hε]
    rintro ⟨γ, _hγ0, s, hs0, hbudget, hdist⟩
    have h0 := hdist 0
    have h1 := hdist 1
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, sub_zero,
      hnorm, div_one, ξ, φ] at h0 h1
    have hmax : max (4 : ℝ) 0 = 4 := by norm_num
    rw [hmax] at h0 h1
    simp only [Fin.sum_univ_two, Nat.cast_ofNat] at hbudget
    linarith [hs0 0, hs0 1]

end DeterministicAndBigM

end ChanceConstrained

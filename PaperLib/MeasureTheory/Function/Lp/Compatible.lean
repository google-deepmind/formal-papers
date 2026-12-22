module

public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Compatibility of `Lᵖ(μ)` and `Lʳ(ν)` Spaces on `σ`-Finite Measure Spaces

Given two `σ`-finite measures `μ` and `ν` on a measurable space `α` and finite positive
exponents `p, r ∈ (0, ∞)`, there exists a strictly positive measurable function `g : α → ℝ`
belonging simultaneously to `Lᵖ(μ)` and `Lʳ(ν)`. Radial truncation against multiples `n * g`
approximates every `f ∈ Lᵖ(μ)` in `Lᵖ(μ)`-norm by functions in `Lᵖ(μ) ∩ Lʳ(ν)` via dominated
convergence. When `ν ≪ μ`, membership in `Lʳ(ν)` respects `μ`-almost-everywhere equality,
yielding the canonical Banach intersection space `MeasureTheory.LpInter E p r μ ν` equipped with
the sum norm `‖x‖_{Lᵖ(μ)} + ‖x‖_{Lʳ(ν)}` and continuous embeddings into `Lᵖ(μ)` and `Lʳ(ν)`.
When `μ` and `ν` are mutually absolutely continuous and `1 ≤ p, r < ∞`, both embeddings have
dense range, and any pair of consistent bounded operators on `Lᵖ(μ)` and `Lʳ(ν)` induces a
bounded linear operator on `MeasureTheory.LpInter E p r μ ν` by the closed graph theorem.

## Main declarations

* `MeasureTheory.exists_pos_memLp_both`, `MeasureTheory.exists_pos_memLp_of_sigmaFinite`:
  existence of strictly positive measurable functions in `Lᵖ(μ) ∩ Lʳ(ν)` and `Lᵖ(μ)`.
* `MeasureTheory.lpTruncate`, `MeasureTheory.lpTruncate_def`, `MeasureTheory.lpTruncate_apply`,
  `MeasureTheory.norm_lpTruncate_le_norm`, `MeasureTheory.norm_lpTruncate_le_mul`,
  `MeasureTheory.norm_lpTruncate_sub_le`, `MeasureTheory.memLp_lpTruncate_left`,
  `MeasureTheory.memLp_lpTruncate_right`, `MeasureTheory.tendsto_eLpNorm_lpTruncate_sub`,
  `MeasureTheory.tendsto_toLp_lpTruncate`, `MeasureTheory.dense_memLp_of_sigmaFinite`:
  radial truncation by a positive gauge `g` and density of `Lᵖ(μ) ∩ Lʳ(ν)` in `Lᵖ(μ)`.
* `MeasureTheory.LpInter`, `MeasureTheory.LpInter.toLeft`, `MeasureTheory.LpInter.toRight`,
  `MeasureTheory.LpInter.ofLp`, `MeasureTheory.LpInter.norm_def`,
  `MeasureTheory.LpInter.instNormedAddCommGroup`, `MeasureTheory.LpInter.instNormedSpace`,
  `MeasureTheory.LpInter.instCompleteSpace`, `MeasureTheory.LpInter.toLpLeft`,
  `MeasureTheory.LpInter.toLpRight`, `MeasureTheory.LpInter.toLpLeft_injective`,
  `MeasureTheory.LpInter.toLpRight_injective`, `MeasureTheory.LpInter.denseRange_toLpLeft`,
  `MeasureTheory.LpInter.denseRange_toLpRight`, `MeasureTheory.LpInter.clmOfConsistent`,
  `MeasureTheory.LpInter.toLpLeft_clmOfConsistent`,
  `MeasureTheory.LpInter.toLpRight_clmOfConsistent`:
  canonical Banach intersection space `Lᵖ(μ) ∩ Lʳ(ν)`, embeddings, density, and consistent
  operator restriction.
* `MeasureTheory.LpInter.nontrivial_volume`, `MeasureTheory.LpInter.dense_memLp_volume`,
  `MeasureTheory.LpInter.dense_memLp_right_volume`,
  `MeasureTheory.not_dense_memLp_top_volume`,
  `MeasureTheory.LpInter.not_injective_toLpRight_dirac_add_volume`,
  `MeasureTheory.exists_ae_eq_not_memLp_of_not_ac`:
  concrete `[Nontrivial]` witness on `(ℝ, volume)` and sharpness counterexamples.

## References

* Jean-François Delmas, Dylan Dronnier, Pierre-André Zitt, *The effective reproduction number:
  convexity, concavity and invariance*, arXiv:2211.11862 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Strictly Positive `Lᵖ`-Functions on `σ`-Finite Spaces -/

section PositiveMemLp

private lemma memLp_partition_tsum {α : Type*} [MeasurableSpace α] {D : ℕ → Set α}
    (hD_meas : ∀ n, MeasurableSet (D n)) (hD_disj : Pairwise fun i j ↦ Disjoint (D i) (D j))
    (hD_union : ⋃ n, D n = univ) {c : ℕ → ℝ} (hc_pos : ∀ n, 0 < c n) (hc_le : ∀ n, c n ≤ 1)
    {M : ℕ → ℝ} (hM_pos : ∀ n, 0 < M n) {q : ℝ}
    (hcq : ∀ n, c n ^ q = (1 / 2 : ℝ) ^ n / M n) {ρ : Measure α}
    (hρ : ∀ n, ρ (D n) ≤ ENNReal.ofReal (M n)) {s : ℝ≥0∞} (hs₀ : s ≠ 0) (hs : s ≠ ∞)
    (hqs : q ≤ s.toReal) :
    MemLp (fun x ↦ (∑' n, (D n).indicator (fun _ ↦ ENNReal.ofReal (c n)) x).toReal) s ρ := by
  let g : α → ℝ≥0∞ := fun x ↦ ∑' n, (D n).indicator (fun _ ↦ ENNReal.ofReal (c n)) x
  let f : α → ℝ := fun x ↦ (g x).toReal
  have hg_meas : Measurable g :=
    Measurable.tsum fun n ↦ measurable_const.indicator (hD_meas n)
  have hf_meas : Measurable f := hg_meas.ennreal_toReal
  have hval : ∀ x n, x ∈ D n → f x = c n := by
    intro x n hxn
    have hsum : g x = ENNReal.ofReal (c n) := by
      refine (tsum_eq_single n ?_).trans (by simp [hxn])
      intro m hmn
      have hxm : x ∉ D m := fun hx ↦ (hD_disj hmn).le_bot ⟨hx, hxn⟩
      simp [hxm]
    simp [f, hsum, (hc_pos n).le]
  have hpow : ∀ x, ‖f x‖ₑ ^ s.toReal =
      ∑' n, (D n).indicator (fun _ ↦ ENNReal.ofReal (c n ^ s.toReal)) x := by
    intro x
    obtain ⟨n, hxn⟩ := mem_iUnion.mp (hD_union.symm ▸ mem_univ x)
    have hfx : f x = c n := hval x n hxn
    have hlhs : ‖f x‖ₑ ^ s.toReal = ENNReal.ofReal (c n ^ s.toReal) := by
      rw [hfx, Real.eNorm_eq_ofReal_abs, abs_of_pos (hc_pos n),
        ← ENNReal.ofReal_rpow_of_pos (hc_pos n)]
    have hrhs : (∑' m, (D m).indicator (fun _ ↦ ENNReal.ofReal (c m ^ s.toReal)) x) =
        ENNReal.ofReal (c n ^ s.toReal) := by
      refine (tsum_eq_single n ?_).trans (by simp [hxn])
      intro m hmn
      have hxm : x ∉ D m := fun hx ↦ (hD_disj hmn).le_bot ⟨hx, hxn⟩
      simp [hxm]
    exact hlhs.trans hrhs.symm
  have hlint : ∫⁻ x, ‖f x‖ₑ ^ s.toReal ∂ρ < ∞ := by
    simp_rw [hpow]
    rw [lintegral_tsum (fun n ↦ (measurable_const.indicator (hD_meas n)).aemeasurable)]
    have hterm : ∀ n, ∫⁻ x, (D n).indicator (fun _ ↦ ENNReal.ofReal (c n ^ s.toReal)) x ∂ρ ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
      intro n
      rw [lintegral_indicator (hD_meas n), lintegral_const, Measure.restrict_apply_univ]
      have hcrpow : c n ^ s.toReal ≤ c n ^ q :=
        Real.rpow_le_rpow_of_exponent_ge (hc_pos n) (hc_le n) hqs
      calc
        ENNReal.ofReal (c n ^ s.toReal) * ρ (D n)
            ≤ ENNReal.ofReal (c n ^ q) * ENNReal.ofReal (M n) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hcrpow) (hρ n)
        _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ n / M n) * ENNReal.ofReal (M n) := by rw [hcq n]
        _ = ENNReal.ofReal (((1 / 2 : ℝ) ^ n / M n) * M n) :=
          (ENNReal.ofReal_mul (div_nonneg (by positivity) (hM_pos n).le)).symm
        _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by rw [div_mul_cancel₀ _ (hM_pos n).ne']
    have hgeom : ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ n) < ∞ := by
      have hs_geom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs_geom]
      exact ENNReal.ofReal_lt_top
    exact (tsum_le_tsum hterm).trans_lt hgeom
  exact (memLp_iff_lintegral_rpow_eNorm_lt_top hs₀ hs hf_meas.aestronglyMeasurable).mpr hlint

/-- On a measurable space equipped with two `σ`-finite measures `μ` and `ν`, for any exponents
`p, r ∈ (0, ∞)`, there exists a measurable function `f : α → ℝ` that is strictly positive
everywhere and belongs to both `Lᵖ(μ)` and `Lʳ(ν)`. -/
theorem exists_pos_memLp_both {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [SigmaFinite μ] [SigmaFinite ν] {p r : ℝ≥0∞}
    (hp₀ : p ≠ 0) (hp : p ≠ ∞) (hr₀ : r ≠ 0) (hr : r ≠ ∞) :
    ∃ f : α → ℝ, Measurable f ∧ (∀ x, 0 < f x) ∧ MemLp f p μ ∧ MemLp f r ν := by
  let E : ℕ → Set α := fun n ↦ spanningSets μ n ∩ spanningSets ν n
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦
    (measurableSet_spanningSets μ n).inter (measurableSet_spanningSets ν n)
  have hE_union : ⋃ n, E n = univ := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_univ, iff_true, E]
    obtain ⟨i, hi⟩ := mem_iUnion.mp ((iUnion_spanningSets μ).symm ▸ mem_univ x)
    obtain ⟨j, hj⟩ := mem_iUnion.mp ((iUnion_spanningSets ν).symm ▸ mem_univ x)
    exact ⟨max i j, spanningSets_mono (le_max_left i j) hi,
      spanningSets_mono (le_max_right i j) hj⟩
  let D : ℕ → Set α := disjointed E
  have hD_meas : ∀ n, MeasurableSet (D n) := MeasurableSet.disjointed hE_meas
  have hD_disj : Pairwise fun i j ↦ Disjoint (D i) (D j) := disjoint_disjointed E
  have hD_union : ⋃ n, D n = univ := iUnion_disjointed.trans hE_union
  have hD_μ_lt : ∀ n, μ (D n) < ∞ := fun n ↦
    (measure_mono ((disjointed_subset E n).trans inter_subset_left)).trans_lt
      (measure_spanningSets_lt_top μ n)
  have hD_ν_lt : ∀ n, ν (D n) < ∞ := fun n ↦
    (measure_mono ((disjointed_subset E n).trans inter_subset_right)).trans_lt
      (measure_spanningSets_lt_top ν n)
  let q : ℝ := min p.toReal r.toReal
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr₀ hr
  have hq_pos : 0 < q := lt_min hp_pos hr_pos
  let M : ℕ → ℝ := fun n ↦ max (μ (D n)).toReal (ν (D n)).toReal + 1
  have hM_ge : ∀ n, 1 ≤ M n := fun n ↦ by
    have : 0 ≤ max (μ (D n)).toReal (ν (D n)).toReal := le_max_of_le_left ENNReal.toReal_nonneg
    linarith
  have hM_pos : ∀ n, 0 < M n := fun n ↦ lt_of_lt_of_le zero_lt_one (hM_ge n)
  let c : ℕ → ℝ := fun n ↦ ((1 / 2 : ℝ) ^ n / M n) ^ (1 / q)
  have hc_pos : ∀ n, 0 < c n := fun n ↦
    Real.rpow_pos_of_pos (div_pos (by positivity) (hM_pos n)) _
  have hc_le : ∀ n, c n ≤ 1 := fun n ↦ by
    refine Real.rpow_le_one (div_nonneg (by positivity) (hM_pos n).le) ?_ (by positivity)
    exact div_le_one_of_le₀ ((pow_le_one₀ (by norm_num) (by norm_num)).trans (hM_ge n))
      (hM_pos n).le
  have hcq : ∀ n, c n ^ q = (1 / 2 : ℝ) ^ n / M n := fun n ↦ by
    dsimp [c]
    rw [← Real.rpow_mul (div_nonneg (by positivity) (hM_pos n).le), one_div_mul_cancel hq_pos.ne',
      Real.rpow_one]
  let g : α → ℝ≥0∞ := fun x ↦ ∑' n, (D n).indicator (fun _ ↦ ENNReal.ofReal (c n)) x
  let f : α → ℝ := fun x ↦ (g x).toReal
  have hf_meas : Measurable f :=
    (Measurable.tsum fun n ↦ measurable_const.indicator (hD_meas n)).ennreal_toReal
  have hf_pos : ∀ x, 0 < f x := by
    intro x
    obtain ⟨n, hxn⟩ := mem_iUnion.mp (hD_union.symm ▸ mem_univ x)
    have hsum : g x = ENNReal.ofReal (c n) := by
      refine (tsum_eq_single n ?_).trans (by simp [hxn])
      intro m hmn
      have hxm : x ∉ D m := fun hx ↦ (hD_disj hmn).le_bot ⟨hx, hxn⟩
      simp [hxm]
    simpa [f, hsum, (hc_pos n).le] using hc_pos n
  have hμ_le : ∀ n, μ (D n) ≤ ENNReal.ofReal (M n) := fun n ↦ by
    rw [← ENNReal.ofReal_toReal (hD_μ_lt n).ne]
    exact ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  have hν_le : ∀ n, ν (D n) ≤ ENNReal.ofReal (M n) := fun n ↦ by
    rw [← ENNReal.ofReal_toReal (hD_ν_lt n).ne]
    exact ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))
  exact ⟨f, hf_meas, hf_pos,
    memLp_partition_tsum hD_meas hD_disj hD_union hc_pos hc_le hM_pos hcq hμ_le hp₀ hp
      (min_le_left _ _),
    memLp_partition_tsum hD_meas hD_disj hD_union hc_pos hc_le hM_pos hcq hν_le hr₀ hr
      (min_le_right _ _)⟩

/-- On a `σ`-finite measure space `(α, μ)`, for any exponent `p ∈ (0, ∞)`, there exists a
measurable function `f : α → ℝ` that is strictly positive everywhere and belongs to `Lᵖ(μ)`. -/
theorem exists_pos_memLp_of_sigmaFinite {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [SigmaFinite μ] {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ∞) :
    ∃ f : α → ℝ, Measurable f ∧ (∀ x, 0 < f x) ∧ MemLp f p μ := by
  obtain ⟨f, hmeas, hpos, hmem, _⟩ := exists_pos_memLp_both μ μ hp₀ hp hp₀ hp
  exact ⟨f, hmeas, hpos, hmem⟩

end PositiveMemLp

/-! ### Radial Truncation and Joint Density -/

section TruncationAndDensity

/-- Pointwise radial truncation of `f : α → E` against a nonnegative gauge `n * g`: equals `f x`
when `‖f x‖ ≤ (n : ℝ) * g x` and rescales `f x` to norm `(n : ℝ) * g x` otherwise. -/
def lpTruncate {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : α → E) (g : α → ℝ) (n : ℕ) (x : α) : E :=
  if ‖f x‖ ≤ (n : ℝ) * g x then f x else ((n : ℝ) * g x / ‖f x‖) • f x

/-- Definitional unfolding of `MeasureTheory.lpTruncate`. -/
theorem lpTruncate_def {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : α → E) (g : α → ℝ) (n : ℕ) :
    lpTruncate f g n = fun x ↦
      if ‖f x‖ ≤ (n : ℝ) * g x then f x else ((n : ℝ) * g x / ‖f x‖) • f x :=
  rfl

/-- Pointwise evaluation of `MeasureTheory.lpTruncate`. -/
@[simp, grind =]
theorem lpTruncate_apply {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : α → E) (g : α → ℝ) (n : ℕ) (x : α) :
    lpTruncate f g n x =
      if ‖f x‖ ≤ (n : ℝ) * g x then f x else ((n : ℝ) * g x / ‖f x‖) • f x :=
  rfl

/-- The norm of `lpTruncate f g n x` is bounded above by `‖f x‖` whenever `0 ≤ g x`. -/
theorem norm_lpTruncate_le_norm {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : α → E} {g : α → ℝ} {x : α} (hg : 0 ≤ g x) (n : ℕ) :
    ‖lpTruncate f g n x‖ ≤ ‖f x‖ := by
  rw [lpTruncate_apply]
  split_ifs with h
  · exact le_rfl
  · have hlt : (n : ℝ) * g x < ‖f x‖ := lt_of_not_ge h
    have hng : 0 ≤ (n : ℝ) * g x := mul_nonneg (Nat.cast_nonneg n) hg
    have hfpos : 0 < ‖f x‖ := lt_of_le_of_lt hng hlt
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hng hfpos.le), div_mul_cancel₀ _ hfpos.ne']
    exact hlt.le

/-- The norm of `lpTruncate f g n x` is bounded above by `(n : ℝ) * g x` whenever `0 ≤ g x`. -/
theorem norm_lpTruncate_le_mul {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : α → E} {g : α → ℝ} {x : α} (hg : 0 ≤ g x) (n : ℕ) :
    ‖lpTruncate f g n x‖ ≤ (n : ℝ) * g x := by
  rw [lpTruncate_apply]
  split_ifs with h
  · exact h
  · have hlt : (n : ℝ) * g x < ‖f x‖ := lt_of_not_ge h
    have hng : 0 ≤ (n : ℝ) * g x := mul_nonneg (Nat.cast_nonneg n) hg
    have hfpos : 0 < ‖f x‖ := lt_of_le_of_lt hng hlt
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hng hfpos.le), div_mul_cancel₀ _ hfpos.ne']

/-- The truncation remainder satisfies `‖lpTruncate f g n x - f x‖ ≤ ‖f x‖` whenever `0 ≤ g x`. -/
theorem norm_lpTruncate_sub_le {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : α → E} {g : α → ℝ} {x : α} (hg : 0 ≤ g x) (n : ℕ) :
    ‖lpTruncate f g n x - f x‖ ≤ ‖f x‖ := by
  rw [lpTruncate_apply]
  split_ifs with h
  · simp
  · have hlt : (n : ℝ) * g x < ‖f x‖ := lt_of_not_ge h
    have hng : 0 ≤ (n : ℝ) * g x := mul_nonneg (Nat.cast_nonneg n) hg
    have hfpos : 0 < ‖f x‖ := lt_of_le_of_lt hng hlt
    have hsub : ((n : ℝ) * g x / ‖f x‖) • f x - f x = ((n : ℝ) * g x / ‖f x‖ - 1) • f x := by
      rw [sub_smul, one_smul]
    have hr_le : (n : ℝ) * g x / ‖f x‖ ≤ 1 := (div_le_one hfpos).2 hlt.le
    have hr_nonneg : 0 ≤ (n : ℝ) * g x / ‖f x‖ := div_nonneg hng hfpos.le
    rw [hsub, norm_smul, Real.norm_of_nonpos (sub_nonpos.2 hr_le), neg_sub]
    calc
      (1 - (n : ℝ) * g x / ‖f x‖) * ‖f x‖ ≤ 1 * ‖f x‖ :=
        mul_le_mul_of_nonneg_right (sub_le_self 1 hr_nonneg) hfpos.le
      _ = ‖f x‖ := one_mul _

private lemma stronglyMeasurable_lpTruncate {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : α → E} {g : α → ℝ}
    (hf : StronglyMeasurable f) (hg : StronglyMeasurable g) (n : ℕ) :
    StronglyMeasurable (lpTruncate f g n) := by
  have hs : MeasurableSet {x : α | ‖f x‖ ≤ (n : ℝ) * g x} :=
    measurableSet_le hf.norm.measurable (measurable_const.mul hg.measurable)
  have hscaled : StronglyMeasurable (fun x ↦ ((n : ℝ) * g x / ‖f x‖) • f x) :=
    ((stronglyMeasurable_const.mul hg).div hf.norm).smul hf
  exact StronglyMeasurable.ite hs hf hscaled

private lemma aestronglyMeasurable_lpTruncate {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : α → E} {g : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) (n : ℕ) :
    AEStronglyMeasurable (lpTruncate f g n) μ := by
  refine ⟨lpTruncate (hf.mk f) (hg.mk g) n,
    stronglyMeasurable_lpTruncate hf.stronglyMeasurable_mk hg.stronglyMeasurable_mk n, ?_⟩
  filter_upwards [hf.ae_eq_mk, hg.ae_eq_mk] with x hfx hgx
  simp only [lpTruncate_apply, hfx, hgx]

/-- Whenever `0 < g x`, the truncations `lpTruncate f g n x` eventually equal `f x` and hence
converge to `f x`. -/
theorem tendsto_lpTruncate {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : α → E) {g : α → ℝ} {x : α} (hg : 0 < g x) :
    Tendsto (fun n ↦ lpTruncate f g n x) atTop (𝓝 (f x)) := by
  refine tendsto_const_nhds.congr' ?_
  have htop : Tendsto (fun n : ℕ ↦ (n : ℝ) * g x) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hg
  filter_upwards [htop.eventually_ge_atTop ‖f x‖] with n hn
  simp [lpTruncate_apply, hn]

/-- Radial truncation preserves `MemLp f p μ` whenever `g` is `μ`-almost-everywhere strongly
measurable and nonnegative. -/
theorem memLp_lpTruncate_left {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : α → E} {g : α → ℝ} {p : ℝ≥0∞}
    (hf : MemLp f p μ) (hg : AEStronglyMeasurable g μ) (hg_nonneg : ∀ᵐ x ∂μ, 0 ≤ g x) (n : ℕ) :
    MemLp (lpTruncate f g n) p μ := by
  refine hf.of_le (aestronglyMeasurable_lpTruncate hf.aestronglyMeasurable hg n) ?_
  filter_upwards [hg_nonneg] with x hx
  exact norm_lpTruncate_le_norm hx n

/-- Radial truncation belongs to `Lʳ(ν)` whenever `f` is `ν`-almost-everywhere strongly measurable,
`g ∈ Lʳ(ν)`, and `0 ≤ g` `ν`-almost everywhere. -/
theorem memLp_lpTruncate_right {α E : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : α → E} {g : α → ℝ} {r : ℝ≥0∞}
    (hf : AEStronglyMeasurable f ν) (hg : MemLp g r ν) (hg_nonneg : ∀ᵐ x ∂ν, 0 ≤ g x) (n : ℕ) :
    MemLp (lpTruncate f g n) r ν := by
  refine (hg.const_mul (n : ℝ)).mono'
    (aestronglyMeasurable_lpTruncate hf hg.aestronglyMeasurable n) ?_
  filter_upwards [hg_nonneg] with x hx
  exact norm_lpTruncate_le_mul hx n

/-- `Lᵖ` dominated convergence for radial truncations: for `p ∈ (0, ∞)`, `f ∈ Lᵖ(μ)`, and
`g > 0` `μ`-a.e., the truncations `lpTruncate f g n` converge to `f` in `eLpNorm · p μ`. -/
theorem tendsto_eLpNorm_lpTruncate_sub {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : α → E} {g : α → ℝ} {p : ℝ≥0∞}
    (hp₀ : p ≠ 0) (hp : p ≠ ∞) (hf : MemLp f p μ) (hg : AEStronglyMeasurable g μ)
    (hg_pos : ∀ᵐ x ∂μ, 0 < g x) :
    Tendsto (fun n ↦ eLpNorm (lpTruncate f g n - f) p μ) atTop (𝓝 0) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  have hF_meas : ∀ n, AEStronglyMeasurable (fun x ↦ lpTruncate f g n x - f x) μ := fun n ↦
    (aestronglyMeasurable_lpTruncate hf.aestronglyMeasurable hg n).sub hf.aestronglyMeasurable
  have heq : ∀ n, eLpNorm (lpTruncate f g n - f) p μ =
      (∫⁻ x, ‖lpTruncate f g n x - f x‖ₑ ^ p.toReal ∂μ) ^ p.toReal⁻¹ := fun n ↦ by
    dsimp only [Pi.sub_def]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp (hF_meas n), one_div]
  simp_rw [heq]
  suffices hlint : Tendsto (fun n ↦ ∫⁻ x, ‖lpTruncate f g n x - f x‖ₑ ^ p.toReal ∂μ)
      atTop (𝓝 0) by
    have hcomp := (ENNReal.continuous_rpow_const (y := p.toReal⁻¹)).tendsto 0 |>.comp hlint
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (inv_pos.mpr hp_pos)] using hcomp
  have hdom : Tendsto (fun n ↦ ∫⁻ x, ‖lpTruncate f g n x - f x‖ₑ ^ p.toReal ∂μ)
      atTop (𝓝 (∫⁻ _ : α, (0 : ℝ≥0∞) ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun x ↦ ‖f x‖ₑ ^ p.toReal)
      (fun n ↦ ((hF_meas n).eNorm.pow_const _)) ?_ ?_ ?_
    · intro n
      filter_upwards [hg_pos] with x hx
      refine ENNReal.rpow_le_rpow ?_ hp_pos.le
      simpa [eNorm_le_iff_norm_le] using norm_lpTruncate_sub_le hx.le n
    · exact (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp₀ hp hf.eLpNorm_lt_top).ne
    · filter_upwards [hg_pos] with x hx
      have hsub : Tendsto (fun n ↦ lpTruncate f g n x - f x) atTop (𝓝 (f x - f x)) :=
        (tendsto_lpTruncate f hx).sub tendsto_const_nhds
      rw [sub_self] at hsub
      have henorm : Tendsto (fun n ↦ ‖lpTruncate f g n x - f x‖ₑ) atTop (𝓝 0) := by
        simpa only [Function.comp_def, eNorm_zero] using (continuous_eNorm.tendsto 0).comp hsub
      have hrpow := (ENNReal.continuous_rpow_const (y := p.toReal)).tendsto 0 |>.comp henorm
      simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos hp_pos] using hrpow
  simpa using hdom

/-- Convergence in `Lp E p μ` of the radial truncations of `f : Lp E p μ` against a `μ`-a.e.
strictly positive gauge `g`. -/
theorem tendsto_toLp_lpTruncate {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ≥0∞} [hp₁ : Fact (1 ≤ p)] (hp : p ≠ ∞)
    (f : Lp E p μ) {g : α → ℝ} (hg : AEStronglyMeasurable g μ) (hg_pos : ∀ᵐ x ∂μ, 0 < g x)
    (hmem : ∀ n, MemLp (lpTruncate f g n) p μ) :
    Tendsto (fun n ↦ (hmem n).toLp (lpTruncate f g n)) atTop (𝓝 f) := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le hp₁.elim).ne'
  have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n ↦ lpTruncate f g n) hmem
    (f : α → E) (Lp.memLp f)).mpr
    (tendsto_eLpNorm_lpTruncate_sub hp₀ hp (Lp.memLp f) hg hg_pos)
  simpa only [Lp.toLp_coeFn] using h

/-- **Joint `Lᵖ`-density**: if `μ` and `ν` are `σ`-finite measures with `ν ≪ μ`, `1 ≤ p < ∞`,
and `0 < r < ∞`, then `{f : Lp E p μ | MemLp (f : α → E) r ν}` is dense in `Lp E p μ`. -/
theorem dense_memLp_of_sigmaFinite {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ ν : Measure α} [SigmaFinite μ] [SigmaFinite ν]
    (hνμ : ν ≪ μ) {p r : ℝ≥0∞} [hp₁ : Fact (1 ≤ p)] (hp : p ≠ ∞) (hr₀ : r ≠ 0) (hr : r ≠ ∞) :
    Dense {f : Lp E p μ | MemLp (f : α → E) r ν} := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le hp₁.elim).ne'
  obtain ⟨g, hg_meas, hg_pos, _, hg_r⟩ := exists_pos_memLp_both μ ν hp₀ hp hr₀ hr
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro f
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hmem_p : ∀ n, MemLp (lpTruncate f g n) p μ := fun n ↦
    memLp_lpTruncate_left (Lp.memLp f) hg_meas.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ (hg_pos x).le) n
  have hlim := tendsto_toLp_lpTruncate hp f hg_meas.aestronglyMeasurable
    (Eventually.of_forall hg_pos) hmem_p
  obtain ⟨n, hn⟩ := (hlim.eventually (Metric.ball_mem_nhds f hε)).exists
  refine ⟨(hmem_p n).toLp (lpTruncate f g n), ?_, by simpa [dist_comm] using hn⟩
  have hmem_r : MemLp (lpTruncate f g n) r ν :=
    memLp_lpTruncate_right (Lp.stronglyMeasurable f).aestronglyMeasurable hg_r
      (Eventually.of_forall fun x ↦ (hg_pos x).le) n
  have hae : (lpTruncate f g n) =ᵐ[ν] ⇑((hmem_p n).toLp (lpTruncate f g n)) :=
    hνμ.ae_eq (MemLp.coeFn_toLp (hmem_p n)).symm
  exact hmem_r.ae_eq hae

end TruncationAndDensity

/-! ### Canonical Banach Intersection Space `LpInter E p r μ ν` -/

section LpInterSpace

/-- The Banach intersection space `Lᵖ(μ) ∩ Lʳ(ν)` modeled as `Lᵖ(μ)` functions whose
representative lies in `Lʳ(ν)`, equipped with the sum norm `‖x‖_{Lᵖ(μ)} + ‖x‖_{Lʳ(ν)}`. -/
structure LpInter {α : Type*} [MeasurableSpace α] (E : Type*) [NormedAddCommGroup E]
    (p r : ℝ≥0∞) (μ ν : Measure α) where
  /-- Underlying `Lᵖ(μ)` class paired with its `MemLp · r ν` certificate. -/
  val : {f : Lp E p μ // MemLp (f : α → E) r ν}

namespace LpInter

section BasicAPI

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
  {p r : ℝ≥0∞} {μ ν : Measure α}

/-- Underlying element of `Lp E p μ`. -/
def toLeft (x : LpInter E p r μ ν) : Lp E p μ :=
  x.val.val

/-- Proof that the underlying `Lᵖ(μ)` representative belongs to `Lʳ(ν)`. -/
theorem memLp_right (x : LpInter E p r μ ν) : MemLp (x.toLeft : α → E) r ν :=
  x.val.property

/-- Associated element of `Lp E r ν` obtained from the `MemLp · r ν` certificate. -/
def toRight (x : LpInter E p r μ ν) : Lp E r ν :=
  x.memLp_right.toLp x.toLeft

/-- Construct an element of `LpInter E p r μ ν` from `f : Lp E p μ` and `MemLp (f : α → E) r ν`. -/
def ofLp (f : Lp E p μ) (hf : MemLp (f : α → E) r ν) : LpInter E p r μ ν :=
  ⟨⟨f, hf⟩⟩

instance instCoeFun : CoeFun (LpInter E p r μ ν) (fun _ ↦ α → E) :=
  ⟨fun x ↦ x.toLeft⟩

/-- Definitional unfolding of `MeasureTheory.LpInter.toLeft` on `LpInter.mk`. -/
@[simp, grind =]
theorem toLeft_mk (v : {f : Lp E p μ // MemLp (f : α → E) r ν}) :
    (⟨v⟩ : LpInter E p r μ ν).toLeft = v.val :=
  rfl

/-- Definitional unfolding of `MeasureTheory.LpInter.toLeft` on `LpInter.ofLp`. -/
@[simp, grind =]
theorem toLeft_ofLp (f : Lp E p μ) (hf : MemLp (f : α → E) r ν) :
    (ofLp f hf).toLeft = f :=
  rfl

/-- Definitional unfolding of `MeasureTheory.LpInter.toRight`. -/
theorem toRight_def (x : LpInter E p r μ ν) : x.toRight = x.memLp_right.toLp x.toLeft :=
  rfl

/-- Evaluation of `MeasureTheory.LpInter.toRight` on `LpInter.ofLp`. -/
@[simp, grind =]
theorem toRight_ofLp (f : Lp E p μ) (hf : MemLp (f : α → E) r ν) :
    (ofLp f hf).toRight = hf.toLp f :=
  rfl

/-- The `Lʳ(ν)` representative `x.toRight` agrees `ν`-almost everywhere with `x`. -/
theorem coeFn_toRight (x : LpInter E p r μ ν) : (x.toRight : α → E) =ᵐ[ν] (x : α → E) :=
  x.memLp_right.coeFn_toLp

/-- Extensionality for `MeasureTheory.LpInter` via `toLeft`. -/
@[ext]
theorem ext {x y : LpInter E p r μ ν} (h : x.toLeft = y.toLeft) : x = y := by
  cases x; cases y; congr; exact Subtype.ext h

/-- Almost-everywhere extensionality on `MeasureTheory.LpInter` with respect to `μ`. -/
theorem ext_ae {x y : LpInter E p r μ ν} (h : (x : α → E) =ᵐ[μ] (y : α → E)) : x = y :=
  ext (Lp.ext h)

end BasicAPI

section AlgebraAndNorm

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
  {p r : ℝ≥0∞} {μ ν : Measure α}

instance instZero [hνμ : Fact (ν ≪ μ)] : Zero (LpInter E p r μ ν) :=
  ⟨ofLp 0 (MemLp.zero.ae_eq (EventuallyEq.symm (hνμ.elim (Lp.coeFn_zero E p μ))))⟩

instance instAdd [hνμ : Fact (ν ≪ μ)] : Add (LpInter E p r μ ν) :=
  ⟨fun x y ↦ ofLp (x.toLeft + y.toLeft)
    ((x.memLp_right.add y.memLp_right).ae_eq
      (EventuallyEq.symm (hνμ.elim (Lp.coeFn_add x.toLeft y.toLeft))))⟩

instance instNeg [hνμ : Fact (ν ≪ μ)] : Neg (LpInter E p r μ ν) :=
  ⟨fun x ↦ ofLp (-x.toLeft)
    (x.memLp_right.neg.ae_eq (EventuallyEq.symm (hνμ.elim (Lp.coeFn_neg x.toLeft))))⟩

instance instSub [hνμ : Fact (ν ≪ μ)] : Sub (LpInter E p r μ ν) :=
  ⟨fun x y ↦ ofLp (x.toLeft - y.toLeft)
    ((x.memLp_right.sub y.memLp_right).ae_eq
      (EventuallyEq.symm (hνμ.elim (Lp.coeFn_sub x.toLeft y.toLeft))))⟩

/-- Left projection of `0 : LpInter E p r μ ν`. -/
@[simp, grind =]
theorem toLeft_zero [Fact (ν ≪ μ)] : (0 : LpInter E p r μ ν).toLeft = 0 :=
  rfl

/-- Left projection of `x + y` in `LpInter E p r μ ν`. -/
@[simp, grind =]
theorem toLeft_add [Fact (ν ≪ μ)] (x y : LpInter E p r μ ν) :
    (x + y).toLeft = x.toLeft + y.toLeft :=
  rfl

/-- Left projection of `-x` in `LpInter E p r μ ν`. -/
@[simp, grind =]
theorem toLeft_neg [Fact (ν ≪ μ)] (x : LpInter E p r μ ν) : (-x).toLeft = -x.toLeft :=
  rfl

/-- Left projection of `x - y` in `LpInter E p r μ ν`. -/
@[simp, grind =]
theorem toLeft_sub [Fact (ν ≪ μ)] (x y : LpInter E p r μ ν) :
    (x - y).toLeft = x.toLeft - y.toLeft :=
  rfl

/-- Right projection of `0 : LpInter E p r μ ν`. -/
@[simp, grind =]
theorem toRight_zero [hνμ : Fact (ν ≪ μ)] : (0 : LpInter E p r μ ν).toRight = 0 := by
  refine Lp.ext ?_
  filter_upwards [(0 : LpInter E p r μ ν).coeFn_toRight, hνμ.elim (Lp.coeFn_zero E p μ),
    Lp.coeFn_zero E r ν] with _ hx h0 h0'
  rw [hx, toLeft_zero, h0, h0']

/-- Right projection of `x + y` in `LpInter E p r μ ν`. -/
@[simp, grind =]
theorem toRight_add [hνμ : Fact (ν ≪ μ)] (x y : LpInter E p r μ ν) :
    (x + y).toRight = x.toRight + y.toRight := by
  refine Lp.ext ?_
  filter_upwards [(x + y).coeFn_toRight, hνμ.elim (Lp.coeFn_add x.toLeft y.toLeft),
    Lp.coeFn_add x.toRight y.toRight, x.coeFn_toRight, y.coeFn_toRight]
    with _ hxy hadd1 hadd2 hx hy
  rw [hxy, toLeft_add, hadd1, Pi.add_apply, hadd2, Pi.add_apply, ← hx, ← hy]

/-- Right projection of `-x` in `LpInter E p r μ ν`. -/
@[simp, grind =]
theorem toRight_neg [hνμ : Fact (ν ≪ μ)] (x : LpInter E p r μ ν) :
    (-x).toRight = -x.toRight := by
  refine Lp.ext ?_
  filter_upwards [(-x).coeFn_toRight, hνμ.elim (Lp.coeFn_neg x.toLeft),
    Lp.coeFn_neg x.toRight, x.coeFn_toRight] with _ hnx hneg1 hneg2 hx
  rw [hnx, toLeft_neg, hneg1, Pi.neg_apply, hneg2, Pi.neg_apply, ← hx]

/-- Right projection of `x - y` in `LpInter E p r μ ν`. -/
@[simp, grind =]
theorem toRight_sub [hνμ : Fact (ν ≪ μ)] (x y : LpInter E p r μ ν) :
    (x - y).toRight = x.toRight - y.toRight := by
  refine Lp.ext ?_
  filter_upwards [(x - y).coeFn_toRight, hνμ.elim (Lp.coeFn_sub x.toLeft y.toLeft),
    Lp.coeFn_sub x.toRight y.toRight, x.coeFn_toRight, y.coeFn_toRight]
    with _ hxy hsub1 hsub2 hx hy
  rw [hxy, toLeft_sub, hsub1, Pi.sub_apply, hsub2, Pi.sub_apply, ← hx, ← hy]

instance instAddCommGroup [Fact (ν ≪ μ)] : AddCommGroup (LpInter E p r μ ν) where
  add_assoc x y z := ext (by simp [add_assoc])
  zero_add x := ext (by simp)
  add_zero x := ext (by simp)
  neg_add_cancel x := ext (by simp)
  add_comm x y := ext (by simp [add_comm])
  sub_eq_add_neg x y := ext (by simp [sub_eq_add_neg])
  nsmul := nsmulRec
  zsmul := zsmulRec

section SMulModule

variable {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] [hνμ : Fact (ν ≪ μ)]

instance instSMul : SMul 𝕜 (LpInter E p r μ ν) :=
  ⟨fun c x ↦ ofLp (c • x.toLeft)
    ((x.memLp_right.const_smul c).ae_eq
      (EventuallyEq.symm (hνμ.elim (Lp.coeFn_smul c x.toLeft))))⟩

/-- Left projection of `c • x` in `LpInter E p r μ ν`. -/
@[simp, grind =]
theorem toLeft_smul (c : 𝕜) (x : LpInter E p r μ ν) : (c • x).toLeft = c • x.toLeft :=
  rfl

/-- Right projection of `c • x` in `LpInter E p r μ ν`. -/
@[simp, grind =]
theorem toRight_smul (c : 𝕜) (x : LpInter E p r μ ν) : (c • x).toRight = c • x.toRight := by
  refine Lp.ext ?_
  filter_upwards [(c • x).coeFn_toRight, hνμ.elim (Lp.coeFn_smul c x.toLeft),
    Lp.coeFn_smul c x.toRight, x.coeFn_toRight] with _ hcx hc1 hc2 hx
  rw [hcx, toLeft_smul, hc1, Pi.smul_apply, hc2, Pi.smul_apply, ← hx]

instance instModule : Module 𝕜 (LpInter E p r μ ν) where
  one_smul x := ext (by simp)
  mul_smul a b x := ext (by simp [mul_smul])
  smul_zero a := ext (by simp)
  smul_add a x y := ext (by simp [smul_add])
  add_smul a b x := ext (by simp [add_smul])
  zero_smul x := ext (by simp)

end SMulModule

section Normed

instance instNorm : Norm (LpInter E p r μ ν) where
  norm x := ‖x.toLeft‖ + ‖x.toRight‖

/-- Definitional unfolding of the sum norm on `MeasureTheory.LpInter`. -/
theorem norm_def (x : LpInter E p r μ ν) : ‖x‖ = ‖x.toLeft‖ + ‖x.toRight‖ :=
  rfl

/-- Left `Lᵖ(μ)` norm bound by the `MeasureTheory.LpInter` norm. -/
theorem norm_toLeft_le (x : LpInter E p r μ ν) : ‖x.toLeft‖ ≤ ‖x‖ :=
  le_add_of_nonneg_right (by rw [Lp.norm_def]; exact ENNReal.toReal_nonneg)

/-- Right `Lʳ(ν)` norm bound by the `MeasureTheory.LpInter` norm. -/
theorem norm_toRight_le (x : LpInter E p r μ ν) : ‖x.toRight‖ ≤ ‖x‖ :=
  le_add_of_nonneg_left (by rw [Lp.norm_def]; exact ENNReal.toReal_nonneg)

instance instNormedAddCommGroup [Fact (1 ≤ p)] [Fact (1 ≤ r)] [Fact (ν ≪ μ)] :
    NormedAddCommGroup (LpInter E p r μ ν) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := (norm : LpInter E p r μ ν → ℝ)
      map_zero' := by simp [norm_def]
      neg' := fun x ↦ by simp [norm_def]
      add_le' := fun x y ↦ by
        simp only [norm_def, toLeft_add, toRight_add]
        exact (add_le_add (norm_add_le x.toLeft y.toLeft)
          (norm_add_le x.toRight y.toRight)).trans_eq (by ring)
      eq_zero_of_map_eq_zero' := fun x hx ↦ by
        have hleft : ‖x.toLeft‖ = 0 :=
          le_antisymm (hx ▸ norm_toLeft_le x) (norm_nonneg x.toLeft)
        exact ext (norm_eq_zero.mp hleft) }

instance instNormedSpace {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    [Fact (1 ≤ p)] [Fact (1 ≤ r)] [Fact (ν ≪ μ)] :
    NormedSpace 𝕜 (LpInter E p r μ ν) where
  norm_smul_le c x := by
    simp only [norm_def, toLeft_smul, toRight_smul, norm_smul]
    rw [mul_add]

end Normed

end AlgebraAndNorm

section Completeness

/-- The intersection space `LpInter E p r μ ν` is a Banach space (`CompleteSpace`) whenever `E`
is complete, `1 ≤ p, r`, and `ν ≪ μ`. -/
instance instCompleteSpace {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [CompleteSpace E] {p r : ℝ≥0∞} {μ ν : Measure α} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    [hνμ : Fact (ν ≪ μ)] : CompleteSpace (LpInter E p r μ ν) := by
  refine Metric.complete_of_cauchySeq_tendsto fun x hx ↦ ?_
  have hx_left : CauchySeq (fun n ↦ (x n).toLeft) := by
    rw [Metric.cauchySeq_iff] at hx ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hx ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hle : dist (x m).toLeft (x n).toLeft ≤ dist (x m) (x n) := by
      simpa only [dist_eq_norm, ← toLeft_sub] using norm_toLeft_le (x m - x n)
    exact hle.trans_lt (hN m hm n hn)
  have hx_right : CauchySeq (fun n ↦ (x n).toRight) := by
    rw [Metric.cauchySeq_iff] at hx ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hx ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hle : dist (x m).toRight (x n).toRight ≤ dist (x m) (x n) := by
      simpa only [dist_eq_norm, ← toRight_sub] using norm_toRight_le (x m - x n)
    exact hle.trans_lt (hN m hm n hn)
  obtain ⟨f, hf_tendsto⟩ := cauchySeq_tendsto_of_complete hx_left
  obtain ⟨g, hg_tendsto⟩ := cauchySeq_tendsto_of_complete hx_right
  obtain ⟨φ, hφ_mono, hφ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hf_tendsto).exists_seq_tendsto_ae
  have hg_sub : Tendsto (fun k ↦ (x (φ k)).toRight) atTop (𝓝 g) :=
    hg_tendsto.comp hφ_mono.tendsto_atTop
  obtain ⟨ψ, hψ_mono, hψ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hg_sub).exists_seq_tendsto_ae
  have hη_left : ∀ᵐ a ∂ν, Tendsto (fun k ↦ (x (φ (ψ k))).toLeft a) atTop (𝓝 (f a)) := by
    filter_upwards [hνμ.elim hφ_ae] with a ha
    exact ha.comp hψ_mono.tendsto_atTop
  have hη_eq : ∀ᵐ a ∂ν, ∀ k, (x (φ (ψ k))).toRight a = (x (φ (ψ k))).toLeft a :=
    ae_all_iff.mpr fun k ↦ (x (φ (ψ k))).coeFn_toRight
  have hfg : (f : α → E) =ᵐ[ν] (g : α → E) := by
    filter_upwards [hη_left, hψ_ae, hη_eq] with a ha_left ha_right ha_eq
    have ha_right' : Tendsto (fun k ↦ (x (φ (ψ k))).toLeft a) atTop (𝓝 (g a)) := by
      simpa [ha_eq] using ha_right
    exact tendsto_nhds_unique ha_left ha_right'
  have hf_mem_r : MemLp (f : α → E) r ν := (Lp.memLp g).ae_eq hfg.symm
  let z : LpInter E p r μ ν := ofLp f hf_mem_r
  have hz_right : z.toRight = g := Lp.ext (z.coeFn_toRight.trans hfg)
  refine ⟨z, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm : (fun n ↦ ‖x n - z‖) =
      fun n ↦ ‖(x n).toLeft - f‖ + ‖(x n).toRight - g‖ := by
    ext n
    simp [norm_def, hz_right, z]
  rw [hnorm, ← add_zero (0 : ℝ)]
  exact (tendsto_iff_norm_sub_tendsto_zero.mp hf_tendsto).add
    (tendsto_iff_norm_sub_tendsto_zero.mp hg_tendsto)

end Completeness

section Embeddings

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p r : ℝ≥0∞} {μ ν : Measure α} [Fact (1 ≤ p)] [Fact (1 ≤ r)] [Fact (ν ≪ μ)]

/-- Continuous linear embedding `LpInter E p r μ ν →L[ℝ] Lp E p μ`. -/
def toLpLeft : LpInter E p r μ ν →L[ℝ] Lp E p μ :=
  LinearMap.mkContinuous
    { toFun := toLeft
      map_add' := toLeft_add
      map_smul' := toLeft_smul }
    1 fun x ↦ by
      change ‖x.toLeft‖ ≤ 1 * ‖x‖
      simpa only [one_mul] using norm_toLeft_le x

/-- Continuous linear embedding `LpInter E p r μ ν →L[ℝ] Lp E r ν`. -/
def toLpRight : LpInter E p r μ ν →L[ℝ] Lp E r ν :=
  LinearMap.mkContinuous
    { toFun := toRight
      map_add' := toRight_add
      map_smul' := toRight_smul }
    1 fun x ↦ by
      change ‖x.toRight‖ ≤ 1 * ‖x‖
      simpa only [one_mul] using norm_toRight_le x

/-- Evaluation of `MeasureTheory.LpInter.toLpLeft`. -/
@[simp, grind =]
theorem toLpLeft_apply (x : LpInter E p r μ ν) : toLpLeft x = x.toLeft :=
  rfl

/-- Evaluation of `MeasureTheory.LpInter.toLpRight`. -/
@[simp, grind =]
theorem toLpRight_apply (x : LpInter E p r μ ν) : toLpRight x = x.toRight :=
  rfl

/-- `MeasureTheory.LpInter.toLpLeft` is unconditionally injective. -/
theorem toLpLeft_injective : Function.Injective (toLpLeft : LpInter E p r μ ν →L[ℝ] Lp E p μ) :=
  fun _ _ h ↦ ext h

/-- `MeasureTheory.LpInter.toLpRight` is injective whenever `μ ≪ ν`. -/
theorem toLpRight_injective [hμν : Fact (μ ≪ ν)] :
    Function.Injective (toLpRight : LpInter E p r μ ν →L[ℝ] Lp E r ν) := by
  intro x y h
  have hν : (x : α → E) =ᵐ[ν] (y : α → E) :=
    x.coeFn_toRight.symm.trans ((Lp.ext_iff.mp h).trans y.coeFn_toRight)
  exact ext_ae (hμν.elim hν)

/-- The range of `toLpLeft : LpInter E p r μ ν →L[ℝ] Lp E p μ` is dense in `Lp E p μ` when
`μ, ν` are `σ`-finite, `ν ≪ μ`, and `1 ≤ p, r < ∞`. -/
theorem denseRange_toLpLeft [SigmaFinite μ] [SigmaFinite ν] (hp : p ≠ ∞) (hr : r ≠ ∞) :
    DenseRange (toLpLeft : LpInter E p r μ ν →L[ℝ] Lp E p μ) := by
  have hr₀ : r ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hdense := dense_memLp_of_sigmaFinite (E := E) (Fact.out : ν ≪ μ) hp hr₀ hr
  rw [DenseRange, dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro f
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨u, hu_mem, hu_dist⟩ := Metric.mem_closure_iff.mp (hdense.closure_eq ▸ mem_univ f) ε hε
  exact ⟨u, ⟨ofLp u hu_mem, rfl⟩, hu_dist⟩

/-- The range of `toLpRight : LpInter E p r μ ν →L[ℝ] Lp E r ν` is dense in `Lp E r ν` when
`μ, ν` are `σ`-finite, `μ ≪ ν`, `ν ≪ μ`, and `1 ≤ p, r < ∞`. -/
theorem denseRange_toLpRight [SigmaFinite μ] [SigmaFinite ν] [hμν : Fact (μ ≪ ν)]
    (hp : p ≠ ∞) (hr : r ≠ ∞) :
    DenseRange (toLpRight : LpInter E p r μ ν →L[ℝ] Lp E r ν) := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hdense := dense_memLp_of_sigmaFinite (E := E) hμν.elim hr hp₀ hp
  rw [DenseRange, dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro g
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨v, hv_mem, hv_dist⟩ := Metric.mem_closure_iff.mp (hdense.closure_eq ▸ mem_univ g) ε hε
  let u : Lp E p μ := hv_mem.toLp (v : α → E)
  have hu_ae_ν : (u : α → E) =ᵐ[ν] (v : α → E) := (Fact.out : ν ≪ μ) (MemLp.coeFn_toLp hv_mem)
  have hu_mem_r : MemLp (u : α → E) r ν := (Lp.memLp v).ae_eq hu_ae_ν.symm
  let x : LpInter E p r μ ν := ofLp u hu_mem_r
  have hx_right : toLpRight x = v := Lp.ext (x.coeFn_toRight.trans hu_ae_ν)
  exact ⟨v, ⟨x, hx_right⟩, hv_dist⟩

end Embeddings

section ConsistentOperators

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p r : ℝ≥0∞} {μ ν : Measure α}
  [Fact (1 ≤ p)] [Fact (1 ≤ r)] [hνμ : Fact (ν ≪ μ)]

/-- **Consistent operator restriction** via the closed graph theorem: if bounded linear operators
`Tμ` on `Lp E p μ` and `Tν` on `Lp E r ν` agree on `LpInter E p r μ ν`, then they induce a
bounded linear operator on `LpInter E p r μ ν` intertwining `Tμ` and `Tν`. -/
def clmOfConsistent [CompleteSpace E] (Tμ : Lp E p μ →L[ℝ] Lp E p μ)
    (Tν : Lp E r ν →L[ℝ] Lp E r ν)
    (hcompat : ∀ x : LpInter E p r μ ν,
      (Tμ (toLpLeft x) : α → E) =ᵐ[μ] (Tν (toLpRight x) : α → E)) :
    LpInter E p r μ ν →L[ℝ] LpInter E p r μ ν :=
  let g : LpInter E p r μ ν →ₗ[ℝ] LpInter E p r μ ν :=
    { toFun := fun x ↦ ofLp (Tμ (toLpLeft x))
        ((Lp.memLp (Tν (toLpRight x))).ae_eq (EventuallyEq.symm (hνμ.elim (hcompat x))))
      map_add' := fun x y ↦ ext (by simp)
      map_smul' := fun c x ↦ ext (by simp) }
  ContinuousLinearMap.ofSeqClosedGraph (g := g) fun u x y hu hTu ↦
    toLpLeft_injective <| tendsto_nhds_unique
      ((toLpLeft.continuous.tendsto y).comp hTu)
      (by
        have hcomp : (fun n ↦ toLpLeft (g (u n))) = fun n ↦ Tμ (toLpLeft (u n)) := rfl
        simpa [Function.comp_def, hcomp, g] using
          ((Tμ.continuous.comp toLpLeft.continuous).tendsto x).comp hu)

/-- Left projection of `MeasureTheory.LpInter.clmOfConsistent`. -/
@[simp, grind =]
theorem toLeft_clmOfConsistent [CompleteSpace E] (Tμ : Lp E p μ →L[ℝ] Lp E p μ)
    (Tν : Lp E r ν →L[ℝ] Lp E r ν)
    (hcompat : ∀ x : LpInter E p r μ ν,
      (Tμ (toLpLeft x) : α → E) =ᵐ[μ] (Tν (toLpRight x) : α → E))
    (x : LpInter E p r μ ν) :
    (clmOfConsistent Tμ Tν hcompat x).toLeft = Tμ x.toLeft :=
  rfl

/-- Right projection of `MeasureTheory.LpInter.clmOfConsistent`. -/
@[simp, grind =]
theorem toRight_clmOfConsistent [CompleteSpace E] (Tμ : Lp E p μ →L[ℝ] Lp E p μ)
    (Tν : Lp E r ν →L[ℝ] Lp E r ν)
    (hcompat : ∀ x : LpInter E p r μ ν,
      (Tμ (toLpLeft x) : α → E) =ᵐ[μ] (Tν (toLpRight x) : α → E))
    (x : LpInter E p r μ ν) :
    (clmOfConsistent Tμ Tν hcompat x).toRight = Tν x.toRight := by
  refine Lp.ext ?_
  have h1 : ((clmOfConsistent Tμ Tν hcompat x).toRight : α → E) =ᵐ[ν]
      (Tμ (toLpLeft x) : α → E) :=
    (clmOfConsistent Tμ Tν hcompat x).coeFn_toRight
  exact h1.trans (hνμ.elim (hcompat x))

/-- Intertwining of `MeasureTheory.LpInter.clmOfConsistent` with `toLpLeft`. -/
theorem toLpLeft_clmOfConsistent [CompleteSpace E] (Tμ : Lp E p μ →L[ℝ] Lp E p μ)
    (Tν : Lp E r ν →L[ℝ] Lp E r ν)
    (hcompat : ∀ x : LpInter E p r μ ν,
      (Tμ (toLpLeft x) : α → E) =ᵐ[μ] (Tν (toLpRight x) : α → E))
    (x : LpInter E p r μ ν) :
    toLpLeft (clmOfConsistent Tμ Tν hcompat x) = Tμ (toLpLeft x) :=
  rfl

/-- Intertwining of `MeasureTheory.LpInter.clmOfConsistent` with `toLpRight`. -/
theorem toLpRight_clmOfConsistent [CompleteSpace E] (Tμ : Lp E p μ →L[ℝ] Lp E p μ)
    (Tν : Lp E r ν →L[ℝ] Lp E r ν)
    (hcompat : ∀ x : LpInter E p r μ ν,
      (Tμ (toLpLeft x) : α → E) =ᵐ[μ] (Tν (toLpRight x) : α → E))
    (x : LpInter E p r μ ν) :
    toLpRight (clmOfConsistent Tμ Tν hcompat x) = Tν (toLpRight x) :=
  toRight_clmOfConsistent Tμ Tν hcompat x

end ConsistentOperators

end LpInter

end LpInterSpace

/-! ### Positive and Sharpness Witnesses on `(ℝ, volume)` -/

section Witnesses

namespace LpInter

/-- Concrete `[Nontrivial]` positive witness: the intersection space `L¹(volume) ∩ L²(volume)` on
`ℝ` is nontrivial, witnessed by the indicator of `[0, 1]`. -/
theorem nontrivial_volume : Nontrivial (LpInter ℝ 1 2 (volume : Measure ℝ) volume) := by
  let f : Lp ℝ 1 (volume : Measure ℝ) :=
    indicatorConstLp (1 : ℝ≥0∞) (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
      measure_Icc_lt_top.ne (1 : ℝ)
  have hf2 : MemLp (f : ℝ → ℝ) 2 (volume : Measure ℝ) := by
    have hind : MemLp (Set.indicator (Icc (0 : ℝ) 1) fun _ ↦ (1 : ℝ)) 2 (volume : Measure ℝ) :=
      memLp_indicator_const 2 (measurableSet_Icc (a := (0 : ℝ)) (b := 1)).nullMeasurableSet
        (1 : ℝ) (Or.inr measure_Icc_lt_top.ne)
    exact hind.ae_eq indicatorConstLp_coeFn.symm
  let f0 : Lp ℝ 1 (volume : Measure ℝ) := 0
  have hf0_2 : MemLp (f0 : ℝ → ℝ) 2 (volume : Measure ℝ) :=
    MemLp.zero.ae_eq (EventuallyEq.symm (Lp.coeFn_zero ℝ 1 volume))
  refine ⟨⟨ofLp f hf2, ofLp f0 hf0_2, fun heq ↦ ?_⟩⟩
  have hf0 : f = 0 := congrArg toLeft heq
  have hnorm0 : ‖f‖ = 0 := by rw [hf0, norm_zero]
  have hnorm1 : ‖f‖ = 1 := by
    simp [f, norm_indicatorConstLp]
  linarith

/-- On `(ℝ, volume)`, the subspace `{f : Lp ℝ 1 volume | MemLp (f : ℝ → ℝ) 2 volume}` is dense
in `Lp ℝ 1 volume`. -/
theorem dense_memLp_volume :
    Dense {f : Lp ℝ 1 (volume : Measure ℝ) | MemLp (f : ℝ → ℝ) 2 volume} :=
  dense_memLp_of_sigmaFinite Measure.AbsolutelyContinuous.rfl (by simp) (by simp) (by simp)

/-- On `(ℝ, volume)`, the subspace `{f : Lp ℝ 2 volume | MemLp (f : ℝ → ℝ) 1 volume}` is dense
in `Lp ℝ 2 volume`. -/
theorem dense_memLp_right_volume :
    Dense {f : Lp ℝ 2 (volume : Measure ℝ) | MemLp (f : ℝ → ℝ) 1 volume} :=
  dense_memLp_of_sigmaFinite Measure.AbsolutelyContinuous.rfl (by simp) (by simp) (by simp)

/-- Sharpness witness for `¬ (μ ≪ ν)`: taking `μ = volume + Measure.dirac 0` and `ν = volume`
on `ℝ` yields `ν ≪ μ` and `Nontrivial (LpInter ℝ 1 1 μ ν)`, yet `toLpRight` fails to be
injective because the indicator of `{0}` is nonzero in `L¹(μ)` and vanishes in `L¹(ν)`. -/
theorem not_injective_toLpRight_dirac_add_volume :
    let μ : Measure ℝ := volume + Measure.dirac 0
    let ν : Measure ℝ := volume
    let hνμ : Fact (ν ≪ μ) :=
      ⟨Measure.AbsolutelyContinuous.add_right Measure.AbsolutelyContinuous.rfl _⟩
    ¬ Function.Injective
      (@toLpRight ℝ ℝ _ _ _ 1 1 μ ν _ _ hνμ) := by
  intro μ ν hνμ hinj
  have hμ0_lt : μ {0} < ∞ := by simp [μ]
  let f : Lp ℝ 1 μ :=
    indicatorConstLp (1 : ℝ≥0∞) (measurableSet_singleton 0) hμ0_lt.ne (1 : ℝ)
  have hf_ae_ν : (f : ℝ → ℝ) =ᵐ[ν] 0 := by
    have h1 : (f : ℝ → ℝ) =ᵐ[μ] Set.indicator {0} fun _ ↦ (1 : ℝ) := indicatorConstLp_coeFn
    have h2 : (f : ℝ → ℝ) =ᵐ[ν] Set.indicator {0} fun _ ↦ (1 : ℝ) := hνμ.elim h1
    refine h2.trans ?_
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton (0 : ℝ) (μ := ν))
    by_contra hx0
    exact hx (by simp [Set.indicator_of_notMem hx0])
  have hf_ν : MemLp (f : ℝ → ℝ) 1 ν := MemLp.zero.ae_eq hf_ae_ν.symm
  let x : LpInter ℝ 1 1 μ ν := ofLp f hf_ν
  have hx_right : @toLpRight ℝ ℝ _ _ _ 1 1 μ ν _ _ hνμ x = 0 :=
    Lp.ext (x.coeFn_toRight.trans (hf_ae_ν.trans (Lp.coeFn_zero ℝ 1 ν).symm))
  have hx_zero : x = 0 := hinj (hx_right.trans (map_zero _).symm)
  have hf_zero : f = 0 := congrArg toLeft hx_zero
  have hnorm0 : ‖f‖ = 0 := by rw [hf_zero, norm_zero]
  have hnorm1 : ‖f‖ = 1 := by
    simp [f, norm_indicatorConstLp, μ, Measure.real]
  linarith

end LpInter

/-- Sharpness witness for `p = ∞`: on `(ℝ, volume)`, the constant function `1 ∈ L^∞(volume)`
has distance at least `1` from every function in `L^∞(volume) ∩ L¹(volume)`, so
`{f : Lp ℝ ∞ volume | MemLp (f : ℝ → ℝ) 1 volume}` is not dense in `Lp ℝ ∞ volume`. -/
theorem not_dense_memLp_top_volume :
    ¬ Dense {f : Lp ℝ ∞ (volume : Measure ℝ) | MemLp (f : ℝ → ℝ) 1 volume} := by
  intro hdense
  let c₁ : Lp ℝ ∞ (volume : Measure ℝ) := (memLp_top_const (1 : ℝ)).toLp fun _ ↦ 1
  obtain ⟨f, hf_mem, hdist⟩ :=
    Metric.mem_closure_iff.mp (hdense.closure_eq ▸ mem_univ c₁) (1 / 2) (by norm_num)
  have hdist' : ‖c₁ - f‖ < 1 / 2 := by simpa [dist_eq_norm] using hdist
  have hbound : ∀ᵐ x ∂(volume : Measure ℝ), ‖(c₁ - f) x‖ₑ ≤ ‖c₁ - f‖ₑ := by
    simpa only [MeasureTheory.Lp.eNorm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable (c₁ -
      f))] using
      ae_le_eLpNormEssSup (f := ⇑(c₁ - f)) (μ := (volume : Measure ℝ))
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), (1 / 2 : ℝ) ≤ |f x| := by
    filter_upwards [hbound, Lp.coeFn_sub c₁ f, (memLp_top_const (1 : ℝ)).coeFn_toLp]
      with x hx hsub hc1
    have hnorm_le : |1 - f x| ≤ ‖c₁ - f‖ := by
      have hx' := ENNReal.toReal_mono eNorm_ne_top hx
      simp only [toReal_eNorm] at hx'
      rw [hsub, Pi.sub_apply, hc1, Real.norm_eq_abs] at hx'
      exact hx'
    have h2 : 1 - |f x| ≤ |1 - f x| := by
      have := abs_sub_abs_le_abs_sub (1 : ℝ) (f x)
      simpa using this
    linarith
  have hlint_ge : ∫⁻ _, ENNReal.ofReal (1 / 2 : ℝ) ∂(volume : Measure ℝ) ≤
      ∫⁻ x, ‖f x‖ₑ ∂(volume : Measure ℝ) := by
    refine lintegral_mono_ae ?_
    filter_upwards [hae] with x hx
    simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal hx
  have hlint_top : ∫⁻ _ : ℝ, ENNReal.ofReal (1 / 2 : ℝ) ∂(volume : Measure ℝ) = ∞ := by
    simp [lintegral_const]
  have hf_eLp : eLpNorm (f : ℝ → ℝ) 1 volume = ∫⁻ x, ‖f x‖ₑ ∂(volume : Measure ℝ) :=
    eLpNorm_one_eq_lintegral_eNorm hf_mem.aestronglyMeasurable
  rw [hlint_top] at hlint_ge
  exact hf_mem.eLpNorm_ne_top (hf_eLp.trans (top_unique hlint_ge))

/-- Sharpness witness for `¬ (ν ≪ μ)`: for `μ = volume` and `ν = Measure.sum (fun n : ℕ ↦
Measure.dirac (n : ℝ))` on `ℝ`, the indicator of `ℕ` is `μ`-a.e. equal to `0` (hence represents
`0` in `L¹(μ)`), yet fails to belong to `L¹(ν)`. -/
theorem exists_ae_eq_not_memLp_of_not_ac :
    let μ : Measure ℝ := volume
    let ν : Measure ℝ := Measure.sum (fun n : ℕ ↦ Measure.dirac (n : ℝ))
    ∃ f : ℝ → ℝ, f =ᵐ[μ] 0 ∧ MemLp (0 : ℝ → ℝ) 1 ν ∧ ¬ MemLp f 1 ν := by
  intro μ ν
  let S : Set ℝ := Set.range ((↑) : ℕ → ℝ)
  let f : ℝ → ℝ := S.indicator fun _ ↦ 1
  have hS_meas : MeasurableSet S := (Set.countable_range _).measurableSet
  have hμS : μ S = 0 := (Set.countable_range _).measure_zero μ
  have hae : f =ᵐ[μ] 0 := by
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hμS
    by_contra hxS
    exact hx (by simp [f, Set.indicator_of_notMem hxS])
  refine ⟨f, hae, MemLp.zero, fun hmem ↦ ?_⟩
  have hlint : ∫⁻ x, ‖f x‖ₑ ∂ν = ∞ := by
    have hf_meas : Measurable f := measurable_const.indicator hS_meas
    rw [lintegral_sum_measure]
    have hterm : ∀ n : ℕ, ∫⁻ x, ‖f x‖ₑ ∂Measure.dirac (n : ℝ) = 1 := by
      intro n
      rw [lintegral_dirac' _ hf_meas.eNorm]
      simp [f, S]
    simp [hterm]
  have heq : eLpNorm f 1 ν = ∫⁻ x, ‖f x‖ₑ ∂ν :=
    eLpNorm_one_eq_lintegral_eNorm hmem.aestronglyMeasurable
  exact hmem.eLpNorm_ne_top (heq.trans hlint)

end Witnesses

end MeasureTheory

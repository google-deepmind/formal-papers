module

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import PaperLib.Optimization.ChanceConstrained.EmpiricalTrimming
public import PaperLib.Optimization.ChanceConstrained.WassersteinDualNorm
public import Mathlib.Data.Fin.Tuple.Sort
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.LowerSemicontinuous
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Mixture.Basic

/-!
# Minimum Transportation Budget and Trimmings-Based 1-Wasserstein Ambiguity Sets

Reusable optimization and optimal-transport infrastructure for minimum transportation budgets and
trimmings-based 1-Wasserstein distributionally robust ambiguity sets built on
`PaperLib.Optimization.ChanceConstrained.EmpiricalTrimming`:

1. **Minimum transportation budget**: sorted-order greedy weights
   `ChanceConstrained.minTransportWeights`, closed-form budget formula
   `ChanceConstrained.minTransportBudgetFormula` (with explicit floor expansion and greedy
   optimality), optimization infimum `ChanceConstrained.minTransportBudget`, exact equality
   `ChanceConstrained.minTransportBudget_eq_formula` via Kantorovich–Rubinstein weak duality, and
   attainment `ChanceConstrained.exists_optimal_minTransportBudget` on proper spaces.
2. **Trimmings-based 1-Wasserstein ambiguity sets**: `ChanceConstrained.trimmingsWassersteinBall`
   with monotonicity in radius and support, antitonicity in `α`, collapse to
   `ChanceConstrained.empiricalWassersteinBall` at `α = 1`, exact nonemptiness threshold
   `ChanceConstrained.trimmingsWassersteinBall_nonempty_iff`, convex-combination closure, and weak
   compactness `ChanceConstrained.isCompact_trimmingsWassersteinBall_probabilityMeasure` on Polish
   Borel metric spaces with compact support.
3. **Non-vacuity and sharpness witnesses**: concrete `N = 3, α = 1 / 2` witnesses on `ℝ` for the
   minimum transportation budget, emptiness below budget, nonemptiness at and above budget, and
   strict enlargement over `ChanceConstrained.empiricalWassersteinBall`.

## Main declarations

- `ChanceConstrained.minTransportWeights`,
  `ChanceConstrained.minTransportWeights_def`,
  `ChanceConstrained.minTransportWeights_nonneg`,
  `ChanceConstrained.isEmpiricalTrimmingWeights_minTransportWeights`,
  `ChanceConstrained.minTransportBudgetFormula`,
  `ChanceConstrained.minTransportBudgetFormula_def`,
  `ChanceConstrained.minTransportBudgetFormula_nonneg`,
  `ChanceConstrained.minTransportBudgetFormula_eq_add`,
  `ChanceConstrained.minTransportBudgetFormula_one`,
  `ChanceConstrained.minTransportBudgetFormula_le_sum_mul_infDist`,
  `ChanceConstrained.minTransportBudget`,
  `ChanceConstrained.minTransportBudget_def`,
  `ChanceConstrained.minTransportBudget_nonneg`,
  `ChanceConstrained.minTransportBudget_eq_formula`,
  `ChanceConstrained.exists_optimal_minTransportBudget`.
- `ChanceConstrained.trimmingsWassersteinBall`,
  `ChanceConstrained.trimmingsWassersteinBall_def`,
  `ChanceConstrained.mem_trimmingsWassersteinBall_iff`,
  `ChanceConstrained.trimmingsWassersteinBall_mono_radius`,
  `ChanceConstrained.trimmingsWassersteinBall_mono_support`,
  `ChanceConstrained.trimmingsWassersteinBall_antitone_alpha`,
  `ChanceConstrained.trimmingsWassersteinBall_one_eq_empiricalWassersteinBall`,
  `ChanceConstrained.trimmingsWassersteinBall_nonempty_iff`,
  `ChanceConstrained.convex_trimmingsWassersteinBall`,
  `ChanceConstrained.isCompact_trimmingsWassersteinBall_probabilityMeasure`.
- `ChanceConstrained.minTransportBudget_real_fin3_witness`,
  `ChanceConstrained.trimmingsWassersteinBall_real_fin3_empty_lt`,
  `ChanceConstrained.dirac_three_mem_trimmingsWassersteinBall_real_fin3`.

## References

* Adrián Esteban-Pérez, Juan M. Morales, *Distributionally Robust Optimal Power Flow with
  Contextual Information*, arXiv:2109.07896 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ChanceConstrained

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Private helpers -/

private lemma sum_fin_split_at_lt {N m : ℕ} (hm : m < N) (f : Fin N → ℝ) :
    ∑ k : Fin N, f k =
      (∑ k ∈ Finset.univ.filter fun k : Fin N ↦ (k : ℕ) < m, f k) +
      f ⟨m, hm⟩ +
      (∑ k ∈ Finset.univ.filter fun k : Fin N ↦ m < (k : ℕ), f k) := by
  classical
  have hpart : (Finset.univ : Finset (Fin N)) =
      (Finset.univ.filter fun k : Fin N ↦ (k : ℕ) < m) ∪
        ({⟨m, hm⟩} ∪ Finset.univ.filter fun k : Fin N ↦ m < (k : ℕ)) := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
      Finset.mem_singleton, Fin.ext_iff, true_iff]
    omega
  have hdisj1 : Disjoint (Finset.univ.filter fun k : Fin N ↦ (k : ℕ) < m)
      ({⟨m, hm⟩} ∪ Finset.univ.filter fun k : Fin N ↦ m < (k : ℕ)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton, Fin.ext_iff] at hk1 hk2
    omega
  have hdisj2 : Disjoint ({⟨m, hm⟩} : Finset (Fin N))
      (Finset.univ.filter fun k : Fin N ↦ m < (k : ℕ)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_singleton, Fin.ext_iff, Finset.mem_filter, Finset.mem_univ,
      true_and] at hk1 hk2
    omega
  conv_lhs => rw [hpart]
  rw [Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton, add_assoc]

private lemma card_filter_fin_lt_local {N m : ℕ} (hm : m ≤ N) :
    (Finset.univ.filter fun k : Fin N ↦ (k : ℕ) < m).card = m := by
  have hbij : (Finset.univ.filter fun k : Fin N ↦ (k : ℕ) < m) =
      (Finset.range m).attach.map
        ⟨fun k ↦ ⟨k.val, (Finset.mem_range.mp k.property).trans_le hm⟩,
          fun _ _ h ↦ Subtype.ext (by simpa [Fin.ext_iff] using h)⟩ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff]
    exact ⟨fun h ↦ ⟨k.val, h, rfl⟩, fun ⟨_, hk, heq⟩ ↦ heq ▸ hk⟩
  rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]

private lemma wassersteinEDist_comm_general {Ξ : Type*} [MeasurableSpace Ξ] [PseudoEMetricSpace Ξ]
    (p : ℝ≥0∞) (μ ν : Measure Ξ) :
    TauCeti.wassersteinEDist p μ ν = TauCeti.wassersteinEDist p ν μ := by
  let f : Ξ × Ξ → ℝ≥0∞ := fun z ↦ edist z.1 z.2
  have hf_swap : f ∘ Prod.swap = f := funext fun z ↦ edist_comm z.2 z.1
  have hswap_eLpNorm : ∀ π : Measure (Ξ × Ξ),
      eLpNorm f p (π.map Prod.swap) = eLpNorm f p π := fun π ↦ by
    by_cases hm : AEStronglyMeasurable f (π.map Prod.swap)
    · rw [eLpNorm_map_measure hm measurable_swap.aemeasurable, hf_swap]
    · have hm' : ¬ AEStronglyMeasurable f π := by
        intro hπ
        have hmp : MeasurePreserving Prod.swap (π.map Prod.swap) π :=
          ⟨measurable_swap, by
            rw [Measure.map_map measurable_swap measurable_swap]
            simp⟩
        have hswap := hπ.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
        rw [hf_swap] at hswap
        exact hm hswap
      rw [eLpNorm_of_not_aestronglyMeasurable hm, eLpNorm_of_not_aestronglyMeasurable hm']
  have key : ∀ μ' ν' : Measure Ξ,
      TauCeti.wassersteinEDist p ν' μ' ≤ TauCeti.wassersteinEDist p μ' ν' := by
    intro μ' ν'
    refine TauCeti.le_wassersteinEDist fun π hπ ↦ ?_
    exact (TauCeti.wassersteinEDist_le (TauCeti.isCoupling_map_swap_iff.2 hπ) p).trans_eq
      (hswap_eLpNorm π)
  exact le_antisymm (key ν μ) (key μ ν)

private lemma wassersteinEDist_one_smul_le {Ξ : Type*} [MeasurableSpace Ξ] [PseudoEMetricSpace Ξ]
    {c : ℝ≥0∞} (hc : c ≠ ∞) (μ ν : Measure Ξ) :
    TauCeti.wassersteinEDist 1 (c • μ) (c • ν) ≤ c * TauCeti.wassersteinEDist 1 μ ν := by
  by_cases hc0 : c = 0
  · subst hc0
    rw [zero_smul, zero_smul, zero_mul]
    exact (TauCeti.wassersteinEDist_le TauCeti.isCoupling_zero 1).trans_eq eLpNorm_measure_zero
  · rw [TauCeti.wassersteinEDist_smul hc0 hc]
    simp

private lemma wassersteinEDist_dirac_dirac_le {Ξ : Type*} [PseudoMetricSpace Ξ]
    [MeasurableSpace Ξ] [BorelSpace Ξ] (x y : Ξ) :
    TauCeti.wassersteinEDist 1 (Measure.dirac x) (Measure.dirac y) ≤ edist x y := by
  refine (TauCeti.wassersteinEDist_le (TauCeti.isCoupling_dirac_dirac x y) 1).trans_eq ?_
  let A : Set (Ξ × Ξ) := Metric.closedBall x 0 ×ˢ Metric.closedBall y 0
  have hA_meas : MeasurableSet A :=
    Metric.isClosed_closedBall.measurableSet.prod Metric.isClosed_closedBall.measurableSet
  have hxy_mem : (x, y) ∈ A :=
    ⟨Metric.mem_closedBall_self le_rfl, Metric.mem_closedBall_self le_rfl⟩
  have hA_ae : ∀ᵐ z ∂Measure.dirac (x, y), z ∈ A := by
    refine mem_ae_iff.2 ?_
    rw [show {z | z ∈ A} = A from rfl, Measure.dirac_apply' _ hA_meas.compl]
    simp [hxy_mem]
  have hae : (fun z : Ξ × Ξ ↦ edist z.1 z.2) =ᵐ[Measure.dirac (x, y)] fun _ ↦ edist x y := by
    filter_upwards [hA_ae] with z hz
    have hz1 : dist z.1 x = 0 := le_antisymm (Metric.mem_closedBall.mp hz.1) dist_nonneg
    have hz2 : dist z.2 y = 0 := le_antisymm (Metric.mem_closedBall.mp hz.2) dist_nonneg
    have h1 : dist z.1 z.2 ≤ dist x y := by
      have ht := dist_triangle4 z.1 x y z.2
      rw [hz1, dist_comm y z.2, hz2] at ht
      linarith
    have h2 : dist x y ≤ dist z.1 z.2 := by
      have ht := dist_triangle4 x z.1 z.2 y
      rw [dist_comm x z.1, hz1, hz2] at ht
      linarith
    simp [edist_dist, le_antisymm h1 h2]
  rw [eLpNorm_congr_ae hae, eLpNorm_const _ one_ne_zero (IsProbabilityMeasure.ne_zero _)]
  simp

private lemma wassersteinEDist_one_finiteProbMeasure_le {Ξ : Type*} [PseudoMetricSpace Ξ]
    [MeasurableSpace Ξ] [BorelSpace Ξ] {N : ℕ} (x y : Fin N → Ξ) (b : Fin N → ℝ) :
    TauCeti.wassersteinEDist 1 (finiteProbMeasure x b) (finiteProbMeasure y b) ≤
      ∑ i : Fin N, ENNReal.ofReal (b i) * edist (x i) (y i) := by
  classical
  rw [finiteProbMeasure_def, finiteProbMeasure_def]
  induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (TauCeti.wassersteinEDist_le TauCeti.isCoupling_zero 1).trans_eq eLpNorm_measure_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    have hadd := TauCeti.wassersteinEDist_add_rpow_le (p := 1)
      (ENNReal.ofReal (b i) • Measure.dirac (x i))
      (∑ j ∈ s, ENNReal.ofReal (b j) • Measure.dirac (x j))
      (ENNReal.ofReal (b i) • Measure.dirac (y i))
      (∑ j ∈ s, ENNReal.ofReal (b j) • Measure.dirac (y j))
    simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hadd
    refine hadd.trans (add_le_add ?_ ih)
    exact (wassersteinEDist_one_smul_le ENNReal.ofReal_ne_top _ _).trans
      (mul_le_mul_right (wassersteinEDist_dirac_dirac_le (x i) (y i)) _)

private lemma integral_finiteProbMeasure_continuous {Ξ : Type*} [MeasurableSpace Ξ]
    {N : ℕ} (ξ : Fin N → Ξ) {b : Fin N → ℝ} (hb : ∀ i, 0 ≤ b i) {f : Ξ → ℝ}
    (hf : StronglyMeasurable f) :
    Integrable f (finiteProbMeasure ξ b) ∧
      ∫ z, f z ∂finiteProbMeasure ξ b = ∑ i : Fin N, b i * f (ξ i) := by
  have hint_term : ∀ i : Fin N, Integrable f (ENNReal.ofReal (b i) • Measure.dirac (ξ i)) :=
    fun i ↦ (integrable_dirac' hf (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [finiteProbMeasure_def]
  refine ⟨integrable_finsetSum_measure.mpr fun i _ ↦ hint_term i, ?_⟩
  rw [integral_finsetSum_measure fun i _ ↦ hint_term i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_measure, integral_dirac' f _ hf, ENNReal.toReal_ofReal (hb i), smul_eq_mul]

/-! ### 1. Minimum transportation budget -/

section MinTransportBudget

/-- Sorted-order greedy weights realizing the minimum transportation budget for empirical
`(1 - α)`-trimmings: places `(N * α)⁻¹` on the first `⌊N * α⌋` indices, residual mass
`1 - ⌊N * α⌋ / (N * α)` on index `⌊N * α⌋`, and `0` thereafter. -/
noncomputable def minTransportWeights (N : ℕ) (α : ℝ) (k : Fin N) : ℝ :=
  let m := Nat.floor ((N : ℝ) * α)
  if (k : ℕ) < m then ((N : ℝ) * α)⁻¹
  else if (k : ℕ) = m then 1 - (m : ℝ) / ((N : ℝ) * α)
  else 0

/-- Definitional unfolding of `ChanceConstrained.minTransportWeights`. -/
theorem minTransportWeights_def (N : ℕ) (α : ℝ) (k : Fin N) :
    minTransportWeights N α k =
      let m := Nat.floor ((N : ℝ) * α)
      if (k : ℕ) < m then ((N : ℝ) * α)⁻¹
      else if (k : ℕ) = m then 1 - (m : ℝ) / ((N : ℝ) * α)
      else 0 :=
  rfl

/-- Every entry of `ChanceConstrained.minTransportWeights` is nonnegative unconditionally. -/
theorem minTransportWeights_nonneg (N : ℕ) (α : ℝ) (k : Fin N) :
    0 ≤ minTransportWeights N α k := by
  rw [minTransportWeights_def]
  dsimp only
  split_ifs with hlt heq
  · have hm_pos : 0 < Nat.floor ((N : ℝ) * α) := lt_of_le_of_lt (Nat.zero_le _) hlt
    have hNa_pos : 0 < (N : ℝ) * α := by
      by_contra hle
      push Not at hle
      rw [Nat.floor_of_nonpos hle] at hm_pos
      exact lt_irrefl 0 hm_pos
    exact inv_nonneg.mpr hNa_pos.le
  · by_cases hNa : 0 < (N : ℝ) * α
    · have hle : (Nat.floor ((N : ℝ) * α) : ℝ) ≤ (N : ℝ) * α := Nat.floor_le hNa.le
      exact sub_nonneg.mpr ((div_le_one hNa).mpr hle)
    · push Not at hNa
      rw [Nat.floor_of_nonpos hNa]
      simp
  · exact le_rfl

/-- For `0 < N` and `α ∈ (0, 1]`, `ChanceConstrained.minTransportWeights N α` satisfies
`ChanceConstrained.IsEmpiricalTrimmingWeights α`. -/
theorem isEmpiricalTrimmingWeights_minTransportWeights {N : ℕ} (hN : 0 < N) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    IsEmpiricalTrimmingWeights α (minTransportWeights N α) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNa_pos : 0 < (N : ℝ) * α := mul_pos hN_pos hα0
  have hNa_le : (N : ℝ) * α ≤ N := by simpa using mul_le_mul_of_nonneg_left hα1 hN_pos.le
  set m : ℕ := Nat.floor ((N : ℝ) * α)
  have hm_le_real : (m : ℝ) ≤ (N : ℝ) * α := Nat.floor_le hNa_pos.le
  have hreal_lt_succ : (N : ℝ) * α < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm_le_N : m ≤ N := by exact_mod_cast hm_le_real.trans hNa_le
  refine ⟨fun k ↦ ⟨minTransportWeights_nonneg N α k, ?_⟩, ?_⟩
  · rw [minTransportWeights_def]
    dsimp only
    split_ifs with hlt heq
    · exact le_rfl
    · have hsub : 1 - (m : ℝ) / ((N : ℝ) * α) = ((N : ℝ) * α - m) / ((N : ℝ) * α) := by
        field_simp [hNa_pos.ne']
      rw [hsub, ← one_div]
      refine div_le_div_of_nonneg_right (by linarith) hNa_pos.le
    · exact inv_nonneg.mpr hNa_pos.le
  · rcases eq_or_lt_of_le hm_le_N with hm_eq | hm_lt
    · have hNa_eq : (N : ℝ) * α = N := le_antisymm hNa_le (hm_eq ▸ hm_le_real)
      have hconst : ∀ k : Fin N, minTransportWeights N α k = ((N : ℝ) * α)⁻¹ := fun k ↦ by
        have hk : (k : ℕ) < m := hm_eq.symm ▸ k.isLt
        simp [minTransportWeights_def, m, hk]
      simp_rw [hconst]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hNa_eq,
        mul_inv_cancel₀ hN_pos.ne']
    · rw [sum_fin_split_at_lt hm_lt]
      have h1 : ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < m),
          minTransportWeights N α k = (m : ℝ) * ((N : ℝ) * α)⁻¹ := by
        have hterm : ∀ k ∈ Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < m),
            minTransportWeights N α k = ((N : ℝ) * α)⁻¹ := fun k hk ↦ by
          simp [minTransportWeights_def, m, (Finset.mem_filter.mp hk).2]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
          card_filter_fin_lt_local hm_le_N]
      have h2 : minTransportWeights N α ⟨m, hm_lt⟩ = 1 - (m : ℝ) / ((N : ℝ) * α) := by
        simp [minTransportWeights_def, m]
      have h3 : ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ m < (k : ℕ)),
          minTransportWeights N α k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hgt : m < (k : ℕ) := (Finset.mem_filter.mp hk).2
          simp [minTransportWeights_def, m, show ¬ (k : ℕ) < m by omega,
            show (k : ℕ) ≠ m by omega]
      rw [h1, h2, h3, add_zero, ← div_eq_mul_inv]
      ring

/-- Closed-form minimum transportation budget obtained by assigning `minTransportWeights N α`
to the samples `ξ` sorted by nondecreasing distance `Metric.infDist (ξ i) S`. -/
noncomputable def minTransportBudgetFormula {Ξ : Type*} [PseudoMetricSpace Ξ] {N : ℕ}
    (α : ℝ) (ξ : Fin N → Ξ) (S : Set Ξ) : ℝ :=
  ∑ k : Fin N,
    minTransportWeights N α k *
      Metric.infDist (ξ (Tuple.sort (fun i ↦ Metric.infDist (ξ i) S) k)) S

/-- Definitional unfolding of `ChanceConstrained.minTransportBudgetFormula`. -/
theorem minTransportBudgetFormula_def {Ξ : Type*} [PseudoMetricSpace Ξ] {N : ℕ}
    (α : ℝ) (ξ : Fin N → Ξ) (S : Set Ξ) :
    minTransportBudgetFormula α ξ S =
      ∑ k : Fin N,
        minTransportWeights N α k *
          Metric.infDist (ξ (Tuple.sort (fun i ↦ Metric.infDist (ξ i) S) k)) S :=
  rfl

/-- `ChanceConstrained.minTransportBudgetFormula` is always nonnegative. -/
theorem minTransportBudgetFormula_nonneg {Ξ : Type*} [PseudoMetricSpace Ξ] {N : ℕ}
    (α : ℝ) (ξ : Fin N → Ξ) (S : Set Ξ) :
    0 ≤ minTransportBudgetFormula α ξ S :=
  Finset.sum_nonneg fun k _ ↦
    mul_nonneg (minTransportWeights_nonneg N α k) Metric.infDist_nonneg

/-- Explicit floor-formula expansion of `ChanceConstrained.minTransportBudgetFormula` whenever
`Nat.floor ((N : ℝ) * α) < N`. -/
theorem minTransportBudgetFormula_eq_add {Ξ : Type*} [PseudoMetricSpace Ξ] {N : ℕ}
    (α : ℝ) (ξ : Fin N → Ξ) (S : Set Ξ) (hm : Nat.floor ((N : ℝ) * α) < N) :
    minTransportBudgetFormula α ξ S =
      ((N : ℝ) * α)⁻¹ *
          (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < Nat.floor ((N : ℝ) * α)),
            Metric.infDist (ξ (Tuple.sort (fun i ↦ Metric.infDist (ξ i) S) k)) S) +
        (1 - (Nat.floor ((N : ℝ) * α) : ℝ) / ((N : ℝ) * α)) *
          Metric.infDist
            (ξ (Tuple.sort (fun i ↦ Metric.infDist (ξ i) S) ⟨Nat.floor ((N : ℝ) * α), hm⟩))
            S := by
  set m : ℕ := Nat.floor ((N : ℝ) * α)
  set d : Fin N → ℝ := fun i ↦ Metric.infDist (ξ i) S
  set σ : Equiv.Perm (Fin N) := Tuple.sort d
  rw [minTransportBudgetFormula_def, sum_fin_split_at_lt hm]
  have h1 : ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < m),
      minTransportWeights N α k * d (σ k) =
      ((N : ℝ) * α)⁻¹ * ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < m), d (σ k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [minTransportWeights_def, m, (Finset.mem_filter.mp hk).2]
  have h2 : minTransportWeights N α ⟨m, hm⟩ * d (σ ⟨m, hm⟩) =
      (1 - (m : ℝ) / ((N : ℝ) * α)) * d (σ ⟨m, hm⟩) := by
    simp [minTransportWeights_def, m]
  have h3 : ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ m < (k : ℕ)),
      minTransportWeights N α k * d (σ k) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hgt : m < (k : ℕ) := (Finset.mem_filter.mp hk).2
      simp [minTransportWeights_def, m, show ¬ (k : ℕ) < m by omega, show (k : ℕ) ≠ m by omega]
  rw [h1, h2, h3, add_zero]

/-- At `α = 1`, `ChanceConstrained.minTransportBudgetFormula` reduces to the uniform average of the
sample distances to `S`. -/
theorem minTransportBudgetFormula_one {Ξ : Type*} [PseudoMetricSpace Ξ] {N : ℕ}
    (ξ : Fin N → Ξ) (S : Set Ξ) :
    minTransportBudgetFormula 1 ξ S = (N : ℝ)⁻¹ * ∑ i : Fin N, Metric.infDist (ξ i) S := by
  set d : Fin N → ℝ := fun i ↦ Metric.infDist (ξ i) S
  set σ : Equiv.Perm (Fin N) := Tuple.sort d
  rw [minTransportBudgetFormula_def]
  have hconst : ∀ k : Fin N, minTransportWeights N 1 k = (N : ℝ)⁻¹ := fun k ↦ by
    have hlt : (k : ℕ) < Nat.floor ((N : ℝ) * 1) := by
      simp [mul_one]
    simp [minTransportWeights_def]
  simp_rw [hconst, ← Finset.mul_sum]
  congr 1
  exact Equiv.sum_comp σ d

/-- **Greedy optimality**: `ChanceConstrained.minTransportBudgetFormula α ξ S` bounds
`∑ i, b i * Metric.infDist (ξ i) S` from below for any empirical trimming weight vector `b`. -/
theorem minTransportBudgetFormula_le_sum_mul_infDist {Ξ : Type*} [PseudoMetricSpace Ξ] {N : ℕ}
    {α : ℝ} (ξ : Fin N → Ξ) (S : Set Ξ) {b : Fin N → ℝ}
    (hb : IsEmpiricalTrimmingWeights α b) :
    minTransportBudgetFormula α ξ S ≤ ∑ i : Fin N, b i * Metric.infDist (ξ i) S := by
  obtain ⟨hN, hα0, hα1⟩ := hb.domain_pos_le
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNa_pos : 0 < (N : ℝ) * α := mul_pos hN_pos hα0
  have hNa_le : (N : ℝ) * α ≤ N := by simpa using mul_le_mul_of_nonneg_left hα1 hN_pos.le
  let d : Fin N → ℝ := fun i ↦ Metric.infDist (ξ i) S
  let σ : Equiv.Perm (Fin N) := Tuple.sort d
  have hd_mono : Monotone (d ∘ σ) := Tuple.monotone_sort d
  let b' : Fin N → ℝ := b ∘ σ
  have hb'_sum : ∑ k : Fin N, b' k = 1 := (Equiv.sum_comp σ b).trans hb.sum_eq_one
  let w : Fin N → ℝ := minTransportWeights N α
  have hw := isEmpiricalTrimmingWeights_minTransportWeights hN hα0 hα1
  have hsum_eq : ∑ i : Fin N, b i * d i = ∑ k : Fin N, b' k * d (σ k) :=
    (Equiv.sum_comp σ fun i ↦ b i * d i).symm
  rw [minTransportBudgetFormula_def, hsum_eq]
  set m : ℕ := Nat.floor ((N : ℝ) * α)
  have hm_le_real : (m : ℝ) ≤ (N : ℝ) * α := Nat.floor_le hNa_pos.le
  have hm_le_N : m ≤ N := by exact_mod_cast hm_le_real.trans hNa_le
  rcases eq_or_lt_of_le hm_le_N with hm_eq | hm_lt
  · have hNa_eq : (N : ℝ) * α = N := le_antisymm hNa_le (hm_eq ▸ hm_le_real)
    have hα_eq : α = 1 := by
      have := congrArg (· / (N : ℝ)) hNa_eq
      simpa [hN_pos.ne'] using this
    have hb_eq : ∀ i, b i = (N : ℝ)⁻¹ := fun i ↦ by
      have hdiff_nonneg : ∀ j : Fin N, 0 ≤ (N : ℝ)⁻¹ - b j := fun j ↦
        sub_nonneg.mpr (by simpa [hα_eq] using hb.le_bound j)
      have hdiff_sum : ∑ j : Fin N, ((N : ℝ)⁻¹ - b j) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_inv_cancel₀ hN_pos.ne', hb.sum_eq_one, sub_self]
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hdiff_nonneg j).mp hdiff_sum i
        (Finset.mem_univ i)
      linarith
    have hw_eq : ∀ k : Fin N, w k = (N : ℝ)⁻¹ := fun k ↦ by
      have hk : (k : ℕ) < m := hm_eq.symm ▸ k.isLt
      simp [w, minTransportWeights_def, hNa_eq]
    refine le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
    dsimp only [b']
    rw [show minTransportWeights N α k = w k from rfl, hw_eq k, Function.comp_apply,
      hb_eq (σ k)]
  · set γ : ℝ := d (σ ⟨m, hm_lt⟩)
    have hpt : ∀ k : Fin N, 0 ≤ (b' k - w k) * (d (σ k) - γ) := fun k ↦ by
      rcases lt_trichotomy (k : ℕ) m with hlt | heq | hgt
      · have hw_k : w k = ((N : ℝ) * α)⁻¹ := by simp [w, minTransportWeights_def, m, hlt]
        have hbw : b' k - w k ≤ 0 := sub_nonpos.mpr (hw_k ▸ hb.le_bound (σ k))
        have hd_le : d (σ k) - γ ≤ 0 :=
          sub_nonpos.mpr (hd_mono (Fin.le_def.mpr hlt.le))
        exact mul_nonneg_of_nonpos_of_nonpos hbw hd_le
      · have hk_eq : k = ⟨m, hm_lt⟩ := Fin.ext heq
        simp [hk_eq, γ]
      · have hw_k : w k = 0 := by
          rw [show w k = minTransportWeights N α k from rfl, minTransportWeights_def]
          dsimp only
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
            ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
        have hbw : 0 ≤ b' k - w k := sub_nonneg.mpr (hw_k ▸ hb.nonneg (σ k))
        have hd_ge : 0 ≤ d (σ k) - γ :=
          sub_nonneg.mpr (hd_mono (Fin.le_def.mpr hgt.le))
        exact mul_nonneg hbw hd_ge
    have hsum_nonneg : 0 ≤ ∑ k : Fin N, (b' k - w k) * (d (σ k) - γ) :=
      Finset.sum_nonneg fun k _ ↦ hpt k
    have hrewrite : ∑ k : Fin N, (b' k - w k) * (d (σ k) - γ) =
        (∑ k : Fin N, b' k * d (σ k) - ∑ k : Fin N, w k * d (σ k)) -
          γ * (∑ k : Fin N, b' k - ∑ k : Fin N, w k) := by
      simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      ring
    rw [hrewrite, hb'_sum, hw.sum_eq_one, sub_self, mul_zero, sub_zero] at hsum_nonneg
    linarith

/-- The minimum 1-Wasserstein transportation budget from
`ChanceConstrained.empiricalTrimmingSet α ξ` to probability distributions supported on `S`:
`sInf {r ≥ 0 | ∃ B ∈ empiricalTrimmingSet α ξ, ∃ Q, IsProbabilityMeasure Q ∧ Q Sᶜ = 0 ∧`
`W₁(B, Q) ≤ r}`. -/
noncomputable def minTransportBudget {Ξ : Type*} [PseudoMetricSpace Ξ] [MeasurableSpace Ξ]
    {N : ℕ} (α : ℝ) (ξ : Fin N → Ξ) (S : Set Ξ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ ∃ B ∈ empiricalTrimmingSet α ξ, ∃ Q : Measure Ξ,
    IsProbabilityMeasure Q ∧ Q Sᶜ = 0 ∧ TauCeti.wassersteinEDist 1 B Q ≤ ENNReal.ofReal r}

/-- Definitional unfolding of `ChanceConstrained.minTransportBudget`. -/
theorem minTransportBudget_def {Ξ : Type*} [PseudoMetricSpace Ξ] [MeasurableSpace Ξ]
    {N : ℕ} (α : ℝ) (ξ : Fin N → Ξ) (S : Set Ξ) :
    minTransportBudget α ξ S =
      sInf {r : ℝ | 0 ≤ r ∧ ∃ B ∈ empiricalTrimmingSet α ξ, ∃ Q : Measure Ξ,
        IsProbabilityMeasure Q ∧ Q Sᶜ = 0 ∧ TauCeti.wassersteinEDist 1 B Q ≤ ENNReal.ofReal r} :=
  rfl

/-- `ChanceConstrained.minTransportBudget` is always nonnegative. -/
theorem minTransportBudget_nonneg {Ξ : Type*} [PseudoMetricSpace Ξ] [MeasurableSpace Ξ]
    {N : ℕ} (α : ℝ) (ξ : Fin N → Ξ) (S : Set Ξ) :
    0 ≤ minTransportBudget α ξ S :=
  Real.sInf_nonneg fun _ hr ↦ hr.1

private lemma minTransportBudgetFormula_le_of_mem_nonneg {Ξ : Type*} [PseudoMetricSpace Ξ]
    [MeasurableSpace Ξ] [BorelSpace Ξ] {N : ℕ} {α : ℝ} {ξ : Fin N → Ξ} {S : Set Ξ}
    {B Q : Measure Ξ} (hB : B ∈ empiricalTrimmingSet α ξ) (hQS : Q Sᶜ = 0) {r : ℝ} (hr : 0 ≤ r)
    (hW : TauCeti.wassersteinEDist 1 B Q ≤ ENNReal.ofReal r) :
    minTransportBudgetFormula α ξ S ≤ r := by
  obtain ⟨b, hb, rfl⟩ := hB
  let f : Ξ → ℝ := fun z ↦ Metric.infDist z S
  have hf_lip : LipschitzWith 1 f := Metric.lipschitz_infDist_pt S
  have hB_int : Integrable f (finiteProbMeasure ξ b) ∧
      ∫ z, f z ∂finiteProbMeasure ξ b = ∑ i : Fin N, b i * f (ξ i) :=
    integral_finiteProbMeasure_continuous ξ hb.nonneg
      hf_lip.continuous.measurable.stronglyMeasurable
  have hQ_ae : f =ᵐ[Q] 0 := by
    filter_upwards [mem_ae_iff.mpr hQS] with z hz
    exact Metric.infDist_zero_of_mem hz
  have hQ_int : Integrable f Q := (integrable_zero _ ℝ Q).congr hQ_ae.symm
  have hQ_zero : ∫ z, f z ∂Q = 0 := by rw [integral_congr_ae hQ_ae]; simp
  have hKR := (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hf_lip hB_int.1
    hQ_int).trans hW
  rw [hB_int.2, hQ_zero, sub_zero] at hKR
  exact (minTransportBudgetFormula_le_sum_mul_infDist ξ S hb).trans
    ((ENNReal.ofReal_le_ofReal_iff hr).mp hKR)

/-- **Exact formula for the minimum transportation budget**: on any Borel pseudometric space,
for `0 < N`, `0 < α ≤ 1`, and a nonempty measurable support `S`,
`ChanceConstrained.minTransportBudget α ξ S` equals
`ChanceConstrained.minTransportBudgetFormula α ξ S`. -/
theorem minTransportBudget_eq_formula {Ξ : Type*} [PseudoMetricSpace Ξ] [MeasurableSpace Ξ]
    [BorelSpace Ξ] {N : ℕ} (hN : 0 < N) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ξ : Fin N → Ξ) {S : Set Ξ} (hSne : S.Nonempty) (hS : MeasurableSet S) :
    minTransportBudget α ξ S = minTransportBudgetFormula α ξ S := by
  set E : Set ℝ := {r : ℝ | 0 ≤ r ∧ ∃ B ∈ empiricalTrimmingSet α ξ, ∃ Q : Measure Ξ,
    IsProbabilityMeasure Q ∧ Q Sᶜ = 0 ∧ TauCeti.wassersteinEDist 1 B Q ≤ ENNReal.ofReal r}
  let d : Fin N → ℝ := fun i ↦ Metric.infDist (ξ i) S
  let σ : Equiv.Perm (Fin N) := Tuple.sort d
  let b : Fin N → ℝ := fun i ↦ minTransportWeights N α (σ.symm i)
  have hw := isEmpiricalTrimmingWeights_minTransportWeights hN hα0 hα1
  have hb : IsEmpiricalTrimmingWeights α b :=
    ⟨fun i ↦ ⟨hw.nonneg _, hw.le_bound _⟩, (Equiv.sum_comp σ.symm (minTransportWeights N α)).trans
      hw.sum_eq_one⟩
  have hB_mem : finiteProbMeasure ξ b ∈ empiricalTrimmingSet α ξ := ⟨b, hb, rfl⟩
  have hsum_formula : ∑ i : Fin N, b i * d i = minTransportBudgetFormula α ξ S := by
    rw [minTransportBudgetFormula_def]
    exact (Equiv.sum_comp σ fun i ↦ b i * d i).symm.trans
      (Finset.sum_congr rfl fun k _ ↦ by simp [b, d, σ])
  have heps : ∀ ε : ℝ, 0 < ε → minTransportBudgetFormula α ξ S + ε ∈ E := fun ε hε ↦ by
    have hlt : ∀ i : Fin N, ∃ y ∈ S, dist (ξ i) y < d i + ε := fun i ↦
      (Metric.infDist_lt_iff hSne).mp (lt_add_of_pos_right (d i) hε)
    choose y hyS hy_dist using hlt
    let Q : Measure Ξ := finiteProbMeasure y b
    have hQ_prob : IsProbabilityMeasure Q := isProbabilityMeasure_finiteProbMeasure y hb.isWeightVec
    have hQ_supp : Q Sᶜ = 0 := by
      rw [finiteProbMeasure_apply y b hS.compl]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [Set.indicator_of_notMem, hyS i]
    have hW : TauCeti.wassersteinEDist 1 (finiteProbMeasure ξ b) Q ≤
        ENNReal.ofReal (minTransportBudgetFormula α ξ S + ε) := by
      refine (wassersteinEDist_one_finiteProbMeasure_le ξ y b).trans ?_
      have hterm : ∀ i : Fin N, ENNReal.ofReal (b i) * edist (ξ i) (y i) ≤
          ENNReal.ofReal (b i * (d i + ε)) := fun i ↦ by
        rw [edist_dist, ← ENNReal.ofReal_mul (hb.nonneg i)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hy_dist i).le (hb.nonneg i))
      refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
        mul_nonneg (hb.nonneg i) (add_nonneg Metric.infDist_nonneg hε.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hb.sum_eq_one, one_mul, hsum_formula]
    exact ⟨add_nonneg (minTransportBudgetFormula_nonneg α ξ S) hε.le,
      finiteProbMeasure ξ b, hB_mem, Q, hQ_prob, hQ_supp, hW⟩
  have hE_ne : E.Nonempty := ⟨_, heps 1 zero_lt_one⟩
  have hE_bdd : BddBelow E := ⟨0, fun _ hr ↦ hr.1⟩
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    exact csInf_le hE_bdd (heps ε hε)
  · refine le_csInf hE_ne ?_
    rintro r ⟨hr0, B, hB, Q, _hQ, hQS, hW⟩
    exact minTransportBudgetFormula_le_of_mem_nonneg hB hQS hr0 hW

/-- **Attainment of the minimum transportation budget**: on a proper Borel pseudometric space, for
`0 < N`, `0 < α ≤ 1`, and a nonempty closed support `S`, there exist `B ∈ empiricalTrimmingSet α ξ`
and a probability measure `Q` concentrated on `S` with `W₁(B, Q) ≤ minTransportBudget α ξ S`. -/
theorem exists_optimal_minTransportBudget {Ξ : Type*} [PseudoMetricSpace Ξ] [ProperSpace Ξ]
    [MeasurableSpace Ξ] [BorelSpace Ξ] {N : ℕ} (hN : 0 < N) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (ξ : Fin N → Ξ) {S : Set Ξ} (hSne : S.Nonempty) (hS : IsClosed S) :
    ∃ B ∈ empiricalTrimmingSet α ξ, ∃ Q : Measure Ξ,
      IsProbabilityMeasure Q ∧ Q Sᶜ = 0 ∧
        TauCeti.wassersteinEDist 1 B Q ≤ ENNReal.ofReal (minTransportBudget α ξ S) := by
  let d : Fin N → ℝ := fun i ↦ Metric.infDist (ξ i) S
  let σ : Equiv.Perm (Fin N) := Tuple.sort d
  let b : Fin N → ℝ := fun i ↦ minTransportWeights N α (σ.symm i)
  have hw := isEmpiricalTrimmingWeights_minTransportWeights hN hα0 hα1
  have hb : IsEmpiricalTrimmingWeights α b :=
    ⟨fun i ↦ ⟨hw.nonneg _, hw.le_bound _⟩, (Equiv.sum_comp σ.symm (minTransportWeights N α)).trans
      hw.sum_eq_one⟩
  have hclosest : ∀ i : Fin N, ∃ y ∈ S, Metric.infDist (ξ i) S = dist (ξ i) y := fun i ↦
    hS.exists_infDist_eq_dist hSne (ξ i)
  choose y hyS hy_dist using hclosest
  let B : Measure Ξ := finiteProbMeasure ξ b
  let Q : Measure Ξ := finiteProbMeasure y b
  refine ⟨B, ⟨b, hb, rfl⟩, Q, isProbabilityMeasure_finiteProbMeasure y hb.isWeightVec, ?_, ?_⟩
  · rw [finiteProbMeasure_apply y b hS.measurableSet.compl]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [Set.indicator_of_notMem, hyS i]
  · rw [minTransportBudget_eq_formula hN hα0 hα1 ξ hSne hS.measurableSet]
    refine (wassersteinEDist_one_finiteProbMeasure_le ξ y b).trans ?_
    have hterm : ∀ i : Fin N, ENNReal.ofReal (b i) * edist (ξ i) (y i) =
        ENNReal.ofReal (b i * d i) := fun i ↦ by
      rw [edist_dist, ← hy_dist i, ← ENNReal.ofReal_mul (hb.nonneg i)]
    have hsum_enn : ∑ i : Fin N, ENNReal.ofReal (b i) * edist (ξ i) (y i) =
        ENNReal.ofReal (∑ i : Fin N, b i * d i) := by
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i,
        ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (hb.nonneg i) Metric.infDist_nonneg]
    have hsum_formula : ∑ i : Fin N, b i * d i = minTransportBudgetFormula α ξ S := by
      rw [minTransportBudgetFormula_def]
      exact (Equiv.sum_comp σ fun i ↦ b i * d i).symm.trans
        (Finset.sum_congr rfl fun k _ ↦ by simp [b, d, σ])
    rw [hsum_enn, hsum_formula]

end MinTransportBudget

/-! ### 2. Trimmings-based Wasserstein ambiguity set -/

section TrimmingsWassersteinBall

/-- The trimmings-based 1-Wasserstein ambiguity ball of radius `ρ` around empirical samples
`ξ : Fin N → Ξ` at trimming level `1 - α` and support `S`: all probability measures `Q` with
`Q Sᶜ = 0` whose 1-Wasserstein distance to some `B ∈ empiricalTrimmingSet α ξ` is at most `ρ`
(requiring `0 ≤ ρ`, so negative radii yield the empty set). -/
def trimmingsWassersteinBall {Ξ : Type*} [PseudoMetricSpace Ξ] [MeasurableSpace Ξ] {N : ℕ}
    (α : ℝ) (S : Set Ξ) (ξ : Fin N → Ξ) (ρ : ℝ) : Set (Measure Ξ) :=
  {Q | 0 ≤ ρ ∧ IsProbabilityMeasure Q ∧ Q Sᶜ = 0 ∧
    ∃ B ∈ empiricalTrimmingSet α ξ, TauCeti.wassersteinEDist 1 B Q ≤ ENNReal.ofReal ρ}

/-- Definitional unfolding of `ChanceConstrained.trimmingsWassersteinBall`. -/
theorem trimmingsWassersteinBall_def {Ξ : Type*} [PseudoMetricSpace Ξ] [MeasurableSpace Ξ]
    {N : ℕ} (α : ℝ) (S : Set Ξ) (ξ : Fin N → Ξ) (ρ : ℝ) :
    trimmingsWassersteinBall α S ξ ρ =
      {Q | 0 ≤ ρ ∧ IsProbabilityMeasure Q ∧ Q Sᶜ = 0 ∧
        ∃ B ∈ empiricalTrimmingSet α ξ, TauCeti.wassersteinEDist 1 B Q ≤ ENNReal.ofReal ρ} :=
  rfl

/-- Membership characterization for `ChanceConstrained.trimmingsWassersteinBall`. -/
@[simp, grind =]
theorem mem_trimmingsWassersteinBall_iff {Ξ : Type*} [PseudoMetricSpace Ξ] [MeasurableSpace Ξ]
    {N : ℕ} {α : ℝ} {S : Set Ξ} {ξ : Fin N → Ξ} {ρ : ℝ} {Q : Measure Ξ} :
    Q ∈ trimmingsWassersteinBall α S ξ ρ ↔
      0 ≤ ρ ∧ IsProbabilityMeasure Q ∧ Q Sᶜ = 0 ∧
        ∃ B ∈ empiricalTrimmingSet α ξ, TauCeti.wassersteinEDist 1 B Q ≤ ENNReal.ofReal ρ :=
  Iff.rfl

/-- Monotonicity of `ChanceConstrained.trimmingsWassersteinBall` in the radius `ρ`. -/
theorem trimmingsWassersteinBall_mono_radius {Ξ : Type*} [PseudoMetricSpace Ξ] [MeasurableSpace Ξ]
    {N : ℕ} (α : ℝ) (S : Set Ξ) (ξ : Fin N → Ξ) {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) :
    trimmingsWassersteinBall α S ξ ρ₁ ⊆ trimmingsWassersteinBall α S ξ ρ₂ := by
  rintro Q ⟨hρ₁, hQ, hQS, B, hB, hW⟩
  exact ⟨hρ₁.trans hρ, hQ, hQS, B, hB, hW.trans (ENNReal.ofReal_le_ofReal hρ)⟩

/-- Monotonicity of `ChanceConstrained.trimmingsWassersteinBall` in the support set `S`. -/
theorem trimmingsWassersteinBall_mono_support {Ξ : Type*} [PseudoMetricSpace Ξ]
    [MeasurableSpace Ξ] {N : ℕ} (α : ℝ) {S₁ S₂ : Set Ξ} (ξ : Fin N → Ξ) (ρ : ℝ)
    (hS : S₁ ⊆ S₂) :
    trimmingsWassersteinBall α S₁ ξ ρ ⊆ trimmingsWassersteinBall α S₂ ξ ρ := by
  rintro Q ⟨hρ, hQ, hQS, B, hB, hW⟩
  exact ⟨hρ, hQ, measure_mono_null (Set.compl_subset_compl.mpr hS) hQS, B, hB, hW⟩

/-- Antitonicity of `ChanceConstrained.trimmingsWassersteinBall` in `α` for `0 < α₁ ≤ α₂`. -/
theorem trimmingsWassersteinBall_antitone_alpha {Ξ : Type*} [PseudoMetricSpace Ξ]
    [MeasurableSpace Ξ] {N : ℕ} {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα : α₁ ≤ α₂)
    (S : Set Ξ) (ξ : Fin N → Ξ) (ρ : ℝ) :
    trimmingsWassersteinBall α₂ S ξ ρ ⊆ trimmingsWassersteinBall α₁ S ξ ρ := by
  rintro Q ⟨hρ, hQ, hQS, B, hB, hW⟩
  exact ⟨hρ, hQ, hQS, B, empiricalTrimmingSet_antitone_alpha hα₁ hα ξ hB, hW⟩

/-- At `α = 1` with `0 < N` and `0 ≤ ρ`, `ChanceConstrained.trimmingsWassersteinBall 1 S ξ ρ`
coincides with `ChanceConstrained.empiricalWassersteinBall 1 S ξ ρ`. -/
theorem trimmingsWassersteinBall_one_eq_empiricalWassersteinBall {Ξ : Type*} [PseudoMetricSpace Ξ]
    [MeasurableSpace Ξ] {N : ℕ} (hN : 0 < N) (S : Set Ξ) (ξ : Fin N → Ξ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) :
    trimmingsWassersteinBall 1 S ξ ρ = empiricalWassersteinBall 1 S ξ ρ := by
  ext Q
  simp only [mem_trimmingsWassersteinBall_iff, hρ, true_and, empiricalTrimmingSet_one hN ξ,
    Set.mem_singleton_iff, exists_eq_left, mem_empiricalWassersteinBall_iff]
  rw [wassersteinEDist_comm_general]

/-- **Nonemptiness characterization of the trimmings-based Wasserstein ball**: for `0 < N`,
`0 < α ≤ 1`, and a nonempty closed support `S` on a proper Borel pseudometric space,
`trimmingsWassersteinBall α S ξ ρ` is nonempty if and only if `minTransportBudget α ξ S ≤ ρ`. -/
theorem trimmingsWassersteinBall_nonempty_iff {Ξ : Type*} [PseudoMetricSpace Ξ] [ProperSpace Ξ]
    [MeasurableSpace Ξ] [BorelSpace Ξ] {N : ℕ} (hN : 0 < N) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) {S : Set Ξ} (hSne : S.Nonempty) (hS : IsClosed S) (ξ : Fin N → Ξ) (ρ : ℝ) :
    (trimmingsWassersteinBall α S ξ ρ).Nonempty ↔ minTransportBudget α ξ S ≤ ρ := by
  constructor
  · rintro ⟨Q, hρ, _hQ, hQS, B, hB, hW⟩
    have hformula := minTransportBudgetFormula_le_of_mem_nonneg hB hQS hρ hW
    rwa [minTransportBudget_eq_formula hN hα0 hα1 ξ hSne hS.measurableSet]
  · intro hle
    have hρ : 0 ≤ ρ := (minTransportBudget_nonneg α ξ S).trans hle
    obtain ⟨B, hB, Q, hQ, hQS, hW⟩ :=
      exists_optimal_minTransportBudget hN hα0 hα1 ξ hSne hS
    exact ⟨Q, hρ, hQ, hQS, B, hB, hW.trans (ENNReal.ofReal_le_ofReal hle)⟩

/-- Closure of `ChanceConstrained.trimmingsWassersteinBall` under convex combinations
`ENNReal.ofReal t • Q₁ + ENNReal.ofReal (1 - t) • Q₂` for `t ∈ [0, 1]`. -/
theorem convex_trimmingsWassersteinBall {Ξ : Type*} [PseudoMetricSpace Ξ] [MeasurableSpace Ξ]
    {N : ℕ} (α : ℝ) (S : Set Ξ) (ξ : Fin N → Ξ) (ρ : ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {Q₁ Q₂ : Measure Ξ}
    (hQ₁ : Q₁ ∈ trimmingsWassersteinBall α S ξ ρ)
    (hQ₂ : Q₂ ∈ trimmingsWassersteinBall α S ξ ρ) :
    ENNReal.ofReal t • Q₁ + ENNReal.ofReal (1 - t) • Q₂ ∈ trimmingsWassersteinBall α S ξ ρ := by
  obtain ⟨hρ, hQ₁_prob, hQ₁_S, B₁, hB₁, hW₁⟩ := hQ₁
  obtain ⟨_, hQ₂_prob, hQ₂_S, B₂, hB₂, hW₂⟩ := hQ₂
  have ht0 : 0 ≤ t := ht.1
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hsum_enn : ENNReal.ofReal t + ENNReal.ofReal (1 - t) = 1 := by
    rw [← ENNReal.ofReal_add ht0 h1t, add_sub_cancel, ENNReal.ofReal_one]
  refine ⟨hρ, TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul hsum_enn Q₁ Q₂, ?_,
    ENNReal.ofReal t • B₁ + ENNReal.ofReal (1 - t) • B₂,
    convex_empiricalTrimmingSet α ξ ht hB₁ hB₂, ?_⟩
  · simp [hQ₁_S, hQ₂_S]
  · have hadd := TauCeti.wassersteinEDist_add_rpow_le (p := 1)
      (ENNReal.ofReal t • B₁) (ENNReal.ofReal (1 - t) • B₂)
      (ENNReal.ofReal t • Q₁) (ENNReal.ofReal (1 - t) • Q₂)
    simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hadd
    refine hadd.trans ?_
    have h1 : TauCeti.wassersteinEDist 1 (ENNReal.ofReal t • B₁) (ENNReal.ofReal t • Q₁) ≤
        ENNReal.ofReal t * ENNReal.ofReal ρ :=
      (wassersteinEDist_one_smul_le ENNReal.ofReal_ne_top B₁ Q₁).trans
        (mul_le_mul_right hW₁ _)
    have h2 : TauCeti.wassersteinEDist 1 (ENNReal.ofReal (1 - t) • B₂)
        (ENNReal.ofReal (1 - t) • Q₂) ≤ ENNReal.ofReal (1 - t) * ENNReal.ofReal ρ :=
      (wassersteinEDist_one_smul_le ENNReal.ofReal_ne_top B₂ Q₂).trans
        (mul_le_mul_right hW₂ _)
    refine (add_le_add h1 h2).trans_eq ?_
    rw [← add_mul, hsum_enn, one_mul]

/-- **Weak compactness of the trimmings-based Wasserstein ball**: on a Polish Borel metric space
with compact support `S`,
`{Q : ProbabilityMeasure Ξ | (Q : Measure Ξ) ∈ trimmingsWassersteinBall α S ξ ρ}`
is compact in the topology of weak convergence. -/
theorem isCompact_trimmingsWassersteinBall_probabilityMeasure {Ξ : Type*} [MetricSpace Ξ]
    [PolishSpace Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ] {N : ℕ} (α : ℝ) {S : Set Ξ}
    (hS : IsCompact S) (ξ : Fin N → Ξ) (ρ : ℝ) :
    IsCompact {Q : ProbabilityMeasure Ξ | (Q : Measure Ξ) ∈ trimmingsWassersteinBall α S ξ ρ} := by
  by_cases hρ : 0 ≤ ρ
  · let Epm : Set (ProbabilityMeasure Ξ) :=
      {B : ProbabilityMeasure Ξ | (B : Measure Ξ) ∈ empiricalTrimmingSet α ξ}
    have hE : IsCompact Epm := isCompact_empiricalTrimmingSet_probabilityMeasure α ξ
    let Ksupp : Set (ProbabilityMeasure Ξ) :=
      {Q : ProbabilityMeasure Ξ | (Q : Measure Ξ) Sᶜ = 0}
    have hK : IsCompact Ksupp := by
      have hprok : IsCompact {Q : ProbabilityMeasure Ξ | ∀ _n : ℕ, Q Sᶜ ≤ (0 : ℝ≥0)} :=
        isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
          tendsto_const_nhds (fun _ ↦ hS) (Or.inr fun _ _ _ ↦ le_rfl)
      have hEq : Ksupp = {Q : ProbabilityMeasure Ξ | ∀ _n : ℕ, Q Sᶜ ≤ (0 : ℝ≥0)} := by
        ext Q
        simp [Ksupp, nonpos_iff_eq_zero]
      rw [hEq]
      exact hprok
    let C : Set (ProbabilityMeasure Ξ × ProbabilityMeasure Ξ) :=
      {q | TauCeti.wassersteinEDist 1 q.1.toMeasure q.2.toMeasure ≤ ENNReal.ofReal ρ}
    have hC : IsClosed C :=
      (TauCeti.lowerSemicontinuous_wassersteinEDist 1).isClosed_preimage (ENNReal.ofReal ρ)
    have hset : {Q : ProbabilityMeasure Ξ | (Q : Measure Ξ) ∈ trimmingsWassersteinBall α S ξ ρ} =
        Prod.snd '' ((Epm ×ˢ Ksupp) ∩ C) := by
      ext Q
      rw [Set.mem_ofPred_eq, mem_trimmingsWassersteinBall_iff]
      constructor
      · rintro ⟨_, _hQ_prob, hQS, B, hB, hW⟩
        have hB_prob : IsProbabilityMeasure B := isProbabilityMeasure_of_mem_empiricalTrimmingSet hB
        exact ⟨(⟨B, hB_prob⟩, Q), ⟨⟨hB, hQS⟩, hW⟩, rfl⟩
      · rintro ⟨⟨B, Q'⟩, ⟨⟨hB, hQ'S⟩, hW⟩, rfl⟩
        exact ⟨hρ, Q'.prop, hQ'S, (B : Measure Ξ), hB, hW⟩
    rw [hset]
    exact ((hE.prod hK).inter_right hC).image continuous_snd
  · have hempty : {Q : ProbabilityMeasure Ξ | (Q : Measure Ξ) ∈ trimmingsWassersteinBall α S ξ ρ} =
        ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro Q ⟨hρ0, _⟩
      exact hρ hρ0
    rw [hempty]
    exact isCompact_empty

end TrimmingsWassersteinBall

/-! ### 3. Non-vacuity and sharpness witnesses on `ℝ` -/

section Witnesses

private lemma infDist_Ici_real (x a : ℝ) : Metric.infDist x (Set.Ici a) = max (a - x) 0 := by
  refine le_antisymm ?_ ?_
  · by_cases hxa : a ≤ x
    · rw [max_eq_right (sub_nonpos.mpr hxa), Metric.infDist_zero_of_mem (Set.mem_Ici.mpr hxa)]
    · push Not at hxa
      rw [max_eq_left (sub_nonneg.mpr hxa.le)]
      refine (Metric.infDist_le_dist_of_mem (Set.mem_Ici.mpr le_rfl)).trans_eq ?_
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hxa), neg_sub]
  · refine (Metric.le_infDist ⟨a, Set.mem_Ici.mpr le_rfl⟩).mpr fun y hy ↦ ?_
    refine max_le ?_ dist_nonneg
    rw [Real.dist_eq]
    have h1 : y - x ≤ |x - y| := by simpa [neg_sub] using neg_le_abs (x - y)
    linarith [Set.mem_Ici.mp hy]

/-- Non-vacuity and exact evaluation witness on `ℝ` for `N = 3`, `α = 1 / 2`, `ξ = ![0, 1, 2]`, and
`S = Set.Ici 3`: `minTransportBudget (1 / 2) ![0, 1, 2] (Set.Ici 3) = 4 / 3`. -/
theorem minTransportBudget_real_fin3_witness :
    minTransportBudget (1 / 2) (![0, 1, 2] : Fin 3 → ℝ) (Set.Ici (3 : ℝ)) = 4 / 3 := by
  let ξ : Fin 3 → ℝ := ![0, 1, 2]
  let S : Set ℝ := Set.Ici (3 : ℝ)
  have hformula : minTransportBudget (1 / 2) ξ S = minTransportBudgetFormula (1 / 2) ξ S :=
    minTransportBudget_eq_formula (by norm_num) (by norm_num) (by norm_num) ξ ⟨3, le_rfl⟩
      isClosed_Ici.measurableSet
  rw [hformula]
  let d : Fin 3 → ℝ := fun i ↦ Metric.infDist (ξ i) S
  have hd_eq : ∀ i : Fin 3, Metric.infDist (ξ i) S = 3 - ξ i := fun i ↦ by
    rw [infDist_Ici_real]
    fin_cases i <;> norm_num [ξ]
  let σ : Equiv.Perm (Fin 3) := Fin.revPerm
  have hmono : Monotone (d ∘ σ) := by
    intro i j hij
    simp only [Function.comp_apply, d, σ, Fin.revPerm_apply, hd_eq]
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | norm_num [ξ]
  have hsort : d ∘ Tuple.sort d = d ∘ σ := (Tuple.comp_sort_eq_comp_iff_monotone.mpr hmono).symm
  have hsort_k : ∀ k : Fin 3,
      Metric.infDist (ξ (Tuple.sort (fun i ↦ Metric.infDist (ξ i) S) k)) S =
        Metric.infDist (ξ (Fin.rev k)) S := fun k ↦ congrFun hsort k
  have hm_eq : Nat.floor (((3 : ℕ) : ℝ) * (1 / 2)) = 1 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  have hm : Nat.floor (((3 : ℕ) : ℝ) * (1 / 2)) < 3 := by
    rw [hm_eq]
    norm_num
  rw [minTransportBudgetFormula_eq_add (1 / 2) ξ S hm]
  have hterm0 : (∑ k ∈ Finset.univ.filter
      (fun k : Fin 3 ↦ (k : ℕ) < Nat.floor (((3 : ℕ) : ℝ) * (1 / 2))),
      Metric.infDist (ξ (Tuple.sort (fun i ↦ Metric.infDist (ξ i) S) k)) S) = 1 := by
    have hfilt : (Finset.univ.filter
        fun k : Fin 3 ↦ (k : ℕ) < Nat.floor (((3 : ℕ) : ℝ) * (1 / 2))) = {0} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hm_eq]
      fin_cases k <;> decide
    rw [hfilt, Finset.sum_singleton, hsort_k 0, hd_eq]
    simp [ξ]
    norm_num
  have hterm1 : Metric.infDist
      (ξ (Tuple.sort (fun i ↦ Metric.infDist (ξ i) S)
        ⟨Nat.floor (((3 : ℕ) : ℝ) * (1 / 2)), hm⟩)) S = 2 := by
    rw [hsort_k, hd_eq]
    have hrev : Fin.rev ⟨Nat.floor (((3 : ℕ) : ℝ) * (1 / 2)), hm⟩ = 1 := by
      ext
      rw [Fin.val_rev, Fin.val_mk, hm_eq]
      rfl
    rw [hrev]
    simp [ξ]
    norm_num
  rw [hterm0, hterm1, hm_eq]
  norm_num

/-- Below the minimum transportation budget `4 / 3`, `trimmingsWassersteinBall` is empty for every
`ρ < 4 / 3`. -/
theorem trimmingsWassersteinBall_real_fin3_empty_lt {ρ : ℝ} (hρ : ρ < 4 / 3) :
    trimmingsWassersteinBall (1 / 2) (Set.Ici (3 : ℝ)) (![0, 1, 2] : Fin 3 → ℝ) ρ = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro Q hQ
  have hne : (trimmingsWassersteinBall (1 / 2) (Set.Ici (3 : ℝ))
      (![0, 1, 2] : Fin 3 → ℝ) ρ).Nonempty := ⟨Q, hQ⟩
  rw [trimmingsWassersteinBall_nonempty_iff (by norm_num) (by norm_num) (by norm_num)
    ⟨3, le_rfl⟩ isClosed_Ici, minTransportBudget_real_fin3_witness] at hne
  linarith

/-- At and above the minimum transportation budget `4 / 3`, `Measure.dirac 3` witnesses nonemptiness
of `trimmingsWassersteinBall`, while falling strictly outside the untrimmed
`empiricalWassersteinBall` at radius `4 / 3`. -/
theorem dirac_three_mem_trimmingsWassersteinBall_real_fin3 :
    Measure.dirac (3 : ℝ) ∈
        trimmingsWassersteinBall (1 / 2) (Set.Ici (3 : ℝ)) (![0, 1, 2] : Fin 3 → ℝ) (4 / 3) ∧
      Measure.dirac (3 : ℝ) ∉
        empiricalWassersteinBall 1 (Set.Ici (3 : ℝ)) (![0, 1, 2] : Fin 3 → ℝ) (4 / 3) := by
  let ξ : Fin 3 → ℝ := ![0, 1, 2]
  let b : Fin 3 → ℝ := ![0, 1 / 3, 2 / 3]
  have hb : IsEmpiricalTrimmingWeights (1 / 2) b := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [b]
    · simp [Fin.sum_univ_three, b]
      norm_num
  have hS3 : Measure.dirac (3 : ℝ) (Set.Ici (3 : ℝ))ᶜ = 0 := by
    rw [Measure.dirac_apply' _ isClosed_Ici.measurableSet.compl]
    simp
  have : IsProbabilityMeasure (finiteProbMeasure ξ b) :=
    isProbabilityMeasure_finiteProbMeasure ξ hb.isWeightVec
  refine ⟨⟨by norm_num, inferInstance, hS3, finiteProbMeasure ξ b, ⟨b, hb, rfl⟩, ?_⟩, ?_⟩
  · rw [TauCeti.wassersteinEDist_dirac_right measurable_edist,
      eLpNorm_one_eq_lintegral_eNorm measurable_edist_left.aestronglyMeasurable]
    simp_rw [eNorm_eq_self]
    rw [lintegral_finiteProbMeasure]
    simp_rw [edist_dist, Real.dist_eq]
    simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, ξ, b]
    norm_num
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · intro h
    have hW := (mem_empiricalWassersteinBall_iff.mp h).2.2
    rw [TauCeti.wassersteinEDist_dirac_left measurable_edist,
      eLpNorm_one_eq_lintegral_eNorm measurable_edist_right.aestronglyMeasurable] at hW
    simp_rw [eNorm_eq_self] at hW
    rw [TauCeti.Probability.lintegral_empiricalFiniteMeasure measurable_edist_right] at hW
    simp_rw [edist_dist, Real.dist_eq] at hW
    simp only [Fin.sum_univ_three, Fin.isValue, Fintype.card_fin, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two] at hW
    norm_num at hW
    have hmul : (3 : ℝ≥0∞) * (3⁻¹ * 6) ≤ 3 * ENNReal.ofReal (4 / 3) :=
      mul_le_mul_of_nonneg_left hW zero_le
    rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul,
      ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)] at hmul
    norm_num at hmul

end Witnesses

end ChanceConstrained

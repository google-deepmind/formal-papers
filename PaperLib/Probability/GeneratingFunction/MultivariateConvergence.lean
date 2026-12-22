module

public import PaperLib.Probability.Distributions.CountConvergence
public import PaperLib.Probability.GeneratingFunction.Multivariate

import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Discrete

/-!
# Weak Convergence via Multivariate Probability Generating Functions

This module establishes multivariate probability generating function (PGF) weak convergence
criteria on finite-dimensional count lattices `ι → ℕ`, general countable discrete topological
spaces, bounded-below integer lattices `ι → ℤ`, and mixed product spaces `(ι₁ → ℕ) × (ι₂ → ℕ)` and
`(ι₁ → ℕ) × (ι₂ → ℤ)`, along **arbitrary** filters `l : Filter κ` (with no
`IsCountablyGenerated` assumption):

1. **Singleton mass convergence from multivariate PGF convergence**:
   `ProbabilityTheory.tendsto_real_singleton_of_tendsto_multivariate_pgf_Ioo` proves by induction
   on `n` (for `Fin n → ℕ`, pushing forward a tilted measure along the first coordinate and
   applying `ProbabilityTheory.tendsto_real_singleton_of_tendsto_pgf_Ioo`, then applying the
   induction hypothesis to the restricted tail slice) and equivalence transfer via
   `Fintype.equivFin` that convergence of multivariate PGFs on `(0, δ)^ι` (`δ > 0`) with
   eventually bounded total masses implies pointwise convergence of all singleton masses
   `(μ c).real {k} → ν.real {k}`.
2. **Countable discrete weak convergence & `ProbabilityMeasure` / `TendstoInDistribution` on
   `ι → ℕ`**:
   `ProbabilityTheory.tendstoInDistribution_iff_forall_tendsto_probReal_singleton_of_discrete`
   specializes `MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_tendsto_singleton`, yielding
   `ProbabilityTheory.tendsto_probabilityMeasure_pi_nat_of_tendsto_multivariate_pgf_Ioo`,
   `ProbabilityTheory.tendsto_toProbabilityMeasure_of_tendsto_multivariatePGF_Ioo`, and
   `ProbabilityTheory.tendstoInDistribution_pi_nat_of_tendsto_multivariate_pgf_Ioo`.
3. **Bounded-below integer tuples and mixed products**:
   `ProbabilityTheory.tendsto_probabilityMeasure_pi_int_of_boundedBelow_tendsto_zpow_Ioo`,
   `ProbabilityTheory.tendstoInDistribution_pi_int_of_boundedBelow_tendsto_zpow_Ioo`,
   `ProbabilityTheory.tendstoInDistribution_prod_pi_nat_of_tendsto_pgf_Ioo`, and
   `ProbabilityTheory.tendstoInDistribution_prod_pi_nat_int_of_boundedBelow_tendsto_pgf_Ioo` extend
   the criterion by shifting `k ↦ k - b` and merging coordinates via `ι₁ ⊕ ι₂`.
4. **Non-vacuity and sharpness witnesses**: concrete non-Dirac convergence on `Fin 2 → ℕ`, a
   slice-`1` PGF agreement counterexample on `Fin 2 → ℕ`, and an unbounded-below escape witness on
   `Fin 1 → ℤ`.

## Main declarations

- `ProbabilityTheory.tendsto_real_singleton_of_tendsto_multivariate_pgf_Ioo`
- `ProbabilityTheory.tendstoInDistribution_iff_forall_tendsto_probReal_singleton_of_discrete`
- `ProbabilityTheory.tendsto_probabilityMeasure_pi_nat_of_tendsto_multivariate_pgf_Ioo`
- `ProbabilityTheory.tendsto_toProbabilityMeasure_of_tendsto_multivariatePGF_Ioo`
- `ProbabilityTheory.tendstoInDistribution_pi_nat_of_tendsto_multivariate_pgf_Ioo`
- `ProbabilityTheory.tendsto_probabilityMeasure_pi_int_of_boundedBelow_tendsto_zpow_Ioo`
- `ProbabilityTheory.tendstoInDistribution_pi_int_of_boundedBelow_tendsto_zpow_Ioo`
- `ProbabilityTheory.tendstoInDistribution_prod_pi_nat_of_tendsto_pgf_Ioo`
- `ProbabilityTheory.tendstoInDistribution_prod_pi_nat_int_of_boundedBelow_tendsto_pgf_Ioo`
- `ProbabilityTheory.exists_nonconstant_tendsto_toProbabilityMeasure_fin_two`
- `ProbabilityTheory.not_tendsto_probabilityMeasure_of_tendsto_multivariatePGF_slice_one`
- `ProbabilityTheory.not_tendsto_probabilityMeasure_dirac_neg_int`

## References

* Wlodzimierz Bryc, Yizao Wang, *Limit theorems for random Motzkin paths near boundary*,
  arXiv:2304.00924 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

section SingletonMassConvergence

private lemma prod_tail_mem_Icc_zero_one {n : ℕ} {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {y : Fin n → ℝ} (hy : ∀ j, y j ∈ Set.Ioo 0 δ) (q : Fin (n + 1) → ℕ) :
    (∏ j : Fin n, y j ^ q j.succ) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Finset.prod_nonneg fun j _ ↦ pow_nonneg (hy j).1.le _, ?_⟩
  exact Finset.prod_le_one₀ (fun j _ ↦ pow_nonneg (hy j).1.le _) fun j _ ↦
    pow_le_one₀ (hy j).1.le ((hy j).2.trans hδ.2).le

private noncomputable def weightedFirstCoord {n : ℕ} (ρ : Measure (Fin (n + 1) → ℕ))
    (y : Fin n → ℝ) : Measure ℕ :=
  (ρ.withDensity (fun q ↦ ENNReal.ofReal (∏ j : Fin n, y j ^ q j.succ))).map (fun q ↦ q 0)

private lemma isFiniteMeasure_weightedFirstCoord {n : ℕ} {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (ρ : Measure (Fin (n + 1) → ℕ)) [IsFiniteMeasure ρ]
    {y : Fin n → ℝ} (hy : ∀ j, y j ∈ Set.Ioo 0 δ) :
    IsFiniteMeasure (weightedFirstCoord ρ y) := by
  have hle : ∀ q : Fin (n + 1) → ℕ,
      ENNReal.ofReal (∏ j : Fin n, y j ^ q j.succ) ≤ 1 := fun q ↦
    ENNReal.ofReal_le_one.mpr (prod_tail_mem_Icc_zero_one hδ hy q).2
  have hwd : IsFiniteMeasure
      (ρ.withDensity (fun q ↦ ENNReal.ofReal (∏ j : Fin n, y j ^ q j.succ))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    calc ∫⁻ q, ENNReal.ofReal (∏ j : Fin n, y j ^ q j.succ) ∂ρ
        ≤ ∫⁻ _ : Fin (n + 1) → ℕ, (1 : ℝ≥0∞) ∂ρ := lintegral_mono hle
      _ = ρ Set.univ := lintegral_one
      _ < ⊤ := measure_lt_top ρ Set.univ
  exact Measure.isFiniteMeasure_map _ _

private lemma weightedFirstCoord_real_univ_le {n : ℕ} {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (ρ : Measure (Fin (n + 1) → ℕ)) [IsFiniteMeasure ρ]
    {y : Fin n → ℝ} (hy : ∀ j, y j ∈ Set.Ioo 0 δ) :
    (weightedFirstCoord ρ y).real Set.univ ≤ ρ.real Set.univ := by
  have hle : ∀ q : Fin (n + 1) → ℕ,
      ENNReal.ofReal (∏ j : Fin n, y j ^ q j.succ) ≤ 1 := fun q ↦
    ENNReal.ofReal_le_one.mpr (prod_tail_mem_Icc_zero_one hδ hy q).2
  rw [Measure.real, Measure.real, weightedFirstCoord,
    Measure.map_apply Measurable.of_discrete MeasurableSet.univ, Set.preimage_univ,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  refine ENNReal.toReal_mono (measure_ne_top ρ Set.univ) ?_
  calc ∫⁻ q, ENNReal.ofReal (∏ j : Fin n, y j ^ q j.succ) ∂ρ
      ≤ ∫⁻ _ : Fin (n + 1) → ℕ, (1 : ℝ≥0∞) ∂ρ := lintegral_mono hle
    _ = ρ Set.univ := lintegral_one

private lemma pgf_weightedFirstCoord_eq {n : ℕ} {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (ρ : Measure (Fin (n + 1) → ℕ))
    {y : Fin n → ℝ} (hy : ∀ j, y j ∈ Set.Ioo 0 δ) (t : ℝ) :
    TauCeti.Probability.pgf id (weightedFirstCoord ρ y) t =
      ∫ q : Fin (n + 1) → ℕ, (∏ i : Fin (n + 1), (Fin.cons t y i) ^ q i) ∂ρ := by
  rw [TauCeti.Probability.pgf_def, weightedFirstCoord,
    integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul Measurable.of_discrete
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
  have hnn : 0 ≤ ∏ j : Fin n, y j ^ q j.succ := (prod_tail_mem_Icc_zero_one hδ hy q).1
  simp only [id_eq, smul_eq_mul, ENNReal.toReal_ofReal hnn, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ]
  ring

private lemma weightedFirstCoord_real_singleton_eq {n : ℕ} {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (ρ : Measure (Fin (n + 1) → ℕ)) [IsFiniteMeasure ρ]
    {y : Fin n → ℝ} (hy : ∀ j, y j ∈ Set.Ioo 0 δ) (k₀ : ℕ) :
    (weightedFirstCoord ρ y).real {k₀} =
      ∫ m : Fin n → ℕ, (∏ j : Fin n, y j ^ m j) ∂((ρ.restrict {q | q 0 = k₀}).map Fin.tail) := by
  have hint_res : Integrable (fun q : Fin (n + 1) → ℕ ↦ ∏ j : Fin n, y j ^ q j.succ)
      (ρ.restrict {q | q 0 = k₀}) :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (ae_of_all _ fun q ↦ by
      have hm := prod_tail_mem_Icc_zero_one hδ hy q
      rw [Real.norm_of_nonneg hm.1]
      exact hm.2)
  have hnn_int : 0 ≤ ∫ q in {q : Fin (n + 1) → ℕ | q 0 = k₀},
      (∏ j : Fin n, y j ^ q j.succ) ∂ρ :=
    integral_nonneg fun q ↦ (prod_tail_mem_Icc_zero_one hδ hy q).1
  rw [Measure.real, weightedFirstCoord,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton k₀),
    withDensity_apply _ (MeasurableSet.of_discrete),
    show (fun q : Fin (n + 1) → ℕ ↦ q 0) ⁻¹' {k₀} = {q : Fin (n + 1) → ℕ | q 0 = k₀} from rfl,
    ← ofReal_integral_eq_lintegral_ofReal hint_res
      (ae_of_all _ fun q ↦ (prod_tail_mem_Icc_zero_one hδ hy q).1),
    ENNReal.toReal_ofReal hnn_int,
    integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  rfl

private lemma tailSlice_real_singleton {n : ℕ} (ρ : Measure (Fin (n + 1) → ℕ))
    (k₀ : ℕ) (m : Fin n → ℕ) :
    ((ρ.restrict {q : Fin (n + 1) → ℕ | q 0 = k₀}).map Fin.tail).real {m} =
      ρ.real {Fin.cons k₀ m} := by
  rw [Measure.real, Measure.real,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton m),
    Measure.restrict_apply (MeasurableSet.of_discrete)]
  congr 2
  ext q
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨htail, hhead⟩
    rw [← htail, ← hhead, Fin.cons_self_tail]
  · intro hq
    subst hq
    simp

private lemma tendsto_real_singleton_fin_of_tendsto_pgf_Ioo {κ : Type*} {l : Filter κ}
    {C δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ (n : ℕ) {μ : κ → Measure (Fin n → ℕ)} [∀ c, IsFiniteMeasure (μ c)]
      {ν : Measure (Fin n → ℕ)} [IsFiniteMeasure ν],
      (∀ᶠ c in l, (μ c).real Set.univ ≤ C) →
      (∀ x : Fin n → ℝ, (∀ i, x i ∈ Set.Ioo 0 δ) →
        Tendsto (fun c ↦ ∫ k : Fin n → ℕ, (∏ i, x i ^ k i) ∂(μ c)) l
          (𝓝 (∫ k : Fin n → ℕ, (∏ i, x i ^ k i) ∂ν))) →
      ∀ k : Fin n → ℕ, Tendsto (fun c ↦ (μ c).real {k}) l (𝓝 (ν.real {k})) := by
  intro n
  induction n with
  | zero =>
    intro μ _ ν _ _ hpgf k
    have h_univ : ∀ m : Fin 0 → ℕ, ({m} : Set (Fin 0 → ℕ)) = Set.univ := fun m ↦
      Set.eq_univ_of_forall fun _ ↦ Subsingleton.elim _ _
    have hlim := hpgf Fin.elim0 fun i ↦ i.elim0
    simpa only [Fin.prod_univ_zero, integral_const, smul_eq_mul, mul_one, ← h_univ k] using hlim
  | succ n ih =>
    intro μ hμ_fin ν hν_fin hC hpgf k
    have hstep : ∀ (k₀ : ℕ) (m : Fin n → ℕ),
        Tendsto (fun c ↦ (μ c).real {Fin.cons k₀ m}) l (𝓝 (ν.real {Fin.cons k₀ m})) := by
      intro k₀ m
      let μTail : κ → Measure (Fin n → ℕ) :=
        fun c ↦ ((μ c).restrict {q : Fin (n + 1) → ℕ | q 0 = k₀}).map Fin.tail
      let νTail : Measure (Fin n → ℕ) :=
        (ν.restrict {q : Fin (n + 1) → ℕ | q 0 = k₀}).map Fin.tail
      have hμTail_fin : ∀ c, IsFiniteMeasure (μTail c) :=
        fun c ↦ Measure.isFiniteMeasure_map _ _
      have hνTail_fin : IsFiniteMeasure νTail := Measure.isFiniteMeasure_map _ _
      have hCTail : ∀ᶠ c in l, (μTail c).real Set.univ ≤ C := by
        filter_upwards [hC] with c hc
        have hle : (μTail c).real Set.univ ≤ (μ c).real Set.univ := by
          rw [Measure.real, Measure.real,
            Measure.map_apply Measurable.of_discrete MeasurableSet.univ, Set.preimage_univ,
            Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
          exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
        exact hle.trans hc
      have hpgfTail : ∀ y : Fin n → ℝ, (∀ j, y j ∈ Set.Ioo 0 δ) →
          Tendsto (fun c ↦ ∫ m' : Fin n → ℕ, (∏ j, y j ^ m' j) ∂(μTail c)) l
            (𝓝 (∫ m' : Fin n → ℕ, (∏ j, y j ^ m' j) ∂νTail)) := by
        intro y hy
        have h1d_fin : ∀ c, IsFiniteMeasure (weightedFirstCoord (μ c) y) :=
          fun c ↦ isFiniteMeasure_weightedFirstCoord hδ (μ c) hy
        have h1d_nu : IsFiniteMeasure (weightedFirstCoord ν y) :=
          isFiniteMeasure_weightedFirstCoord hδ ν hy
        have h1d_C : ∀ᶠ c in l, (weightedFirstCoord (μ c) y).real Set.univ ≤ C :=
          hC.mono fun c hc ↦ (weightedFirstCoord_real_univ_le hδ (μ c) hy).trans hc
        have h1d_pgf : ∃ δ' ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) δ',
            Tendsto (fun c ↦ TauCeti.Probability.pgf id (weightedFirstCoord (μ c) y) t) l
              (𝓝 (TauCeti.Probability.pgf id (weightedFirstCoord ν y) t)) := by
          refine ⟨δ, hδ, fun t ht ↦ ?_⟩
          have hcons_mem : ∀ i : Fin (n + 1), (Fin.cons t y : Fin (n + 1) → ℝ) i ∈ Set.Ioo 0 δ :=
            fun i ↦ by
              cases i using Fin.cases with
              | zero => exact ht
              | succ j => exact hy j
          have hlim := hpgf (Fin.cons t y) hcons_mem
          simpa only [← pgf_weightedFirstCoord_eq hδ _ hy t] using hlim
        have hsing := tendsto_real_singleton_of_tendsto_pgf_Ioo
          (μ := fun c ↦ weightedFirstCoord (μ c) y) (ν := weightedFirstCoord ν y) h1d_C h1d_pgf k₀
        simpa only [weightedFirstCoord_real_singleton_eq hδ _ hy k₀] using hsing
      have hlim_m := ih (μ := μTail) (ν := νTail) hCTail hpgfTail m
      dsimp only [μTail, νTail] at hlim_m
      simpa only [tailSlice_real_singleton] using hlim_m
    simpa only [Fin.cons_self_tail] using hstep (k 0) (Fin.tail k)

/-- If finite measures `μ c` on `ι → ℕ` (over a finite index type `ι`) have eventually bounded
total mass along an arbitrary filter `l` and their multivariate generating integrals converge on
`(0, δ)^ι` for some `δ > 0` to those of a finite measure `ν`, then `(μ c).real {k} → ν.real {k}`
for every `k : ι → ℕ`. -/
theorem tendsto_real_singleton_of_tendsto_multivariate_pgf_Ioo
    {ι κ : Type*} [Fintype ι] {l : Filter κ}
    {μ : κ → Measure (ι → ℕ)} [∀ c, IsFiniteMeasure (μ c)]
    {ν : Measure (ι → ℕ)} [IsFiniteMeasure ν]
    {C : ℝ} (hC : ∀ᶠ c in l, (μ c).real Set.univ ≤ C)
    (hpgf : ∃ δ > (0 : ℝ), ∀ x : ι → ℝ, (∀ i, x i ∈ Set.Ioo 0 δ) →
      Tendsto (fun c ↦ ∫ k : ι → ℕ, (∏ i, x i ^ k i) ∂(μ c)) l
        (𝓝 (∫ k : ι → ℕ, (∏ i, x i ^ k i) ∂ν))) :
    ∀ k : ι → ℕ, Tendsto (fun c ↦ (μ c).real {k}) l (𝓝 (ν.real {k})) := by
  obtain ⟨δ, hδpos, hpgf⟩ := hpgf
  let δ' : ℝ := min (δ / 2) (1 / 2)
  have hδ' : δ' ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min (half_pos hδpos) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let φ : (ι → ℕ) ≃ (Fin (Fintype.card ι) → ℕ) :=
    { toFun := fun k j ↦ k (e.symm j)
      invFun := fun m i ↦ m (e i)
      left_inv := fun k ↦ by ext i; simp
      right_inv := fun m ↦ by ext j; simp }
  let μ' : κ → Measure (Fin (Fintype.card ι) → ℕ) := fun c ↦ (μ c).map φ
  let ν' : Measure (Fin (Fintype.card ι) → ℕ) := ν.map φ
  have hμ'_fin : ∀ c, IsFiniteMeasure (μ' c) := fun c ↦ Measure.isFiniteMeasure_map _ _
  have hν'_fin : IsFiniteMeasure ν' := Measure.isFiniteMeasure_map _ _
  have hC' : ∀ᶠ c in l, (μ' c).real Set.univ ≤ C := by
    filter_upwards [hC] with c hc
    simpa only [μ', Measure.real, Measure.map_apply Measurable.of_discrete MeasurableSet.univ,
      Set.preimage_univ] using hc
  have hpgf' : ∀ x' : Fin (Fintype.card ι) → ℝ, (∀ j, x' j ∈ Set.Ioo 0 δ') →
      Tendsto (fun c ↦ ∫ m : Fin (Fintype.card ι) → ℕ, (∏ j, x' j ^ m j) ∂(μ' c)) l
        (𝓝 (∫ m : Fin (Fintype.card ι) → ℕ, (∏ j, x' j ^ m j) ∂ν')) := by
    intro x' hx'
    have hx_mem : ∀ i : ι, x' (e i) ∈ Set.Ioo 0 δ := fun i ↦
      ⟨(hx' (e i)).1, (hx' (e i)).2.trans_le ((min_le_left _ _).trans (half_le_self hδpos.le))⟩
    have hint_eq : ∀ ρ : Measure (ι → ℕ),
        ∫ m : Fin (Fintype.card ι) → ℕ, (∏ j, x' j ^ m j) ∂(ρ.map φ) =
          ∫ k : ι → ℕ, (∏ i, x' (e i) ^ k i) ∂ρ := fun ρ ↦ by
      rw [integral_map Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
      exact (Fintype.prod_equiv e (fun i ↦ x' (e i) ^ k i) (fun j ↦ x' j ^ φ k j)
        fun i ↦ by simp [φ]).symm
    simpa only [μ', ν', hint_eq] using hpgf (fun i ↦ x' (e i)) hx_mem
  intro k
  have hsing := tendsto_real_singleton_fin_of_tendsto_pgf_Ioo hδ' (Fintype.card ι)
    (μ := μ') (ν := ν') hC' hpgf' (φ k)
  have hpre : φ ⁻¹' {φ k} = {k} := by
    ext x
    simp [φ.injective.eq_iff]
  simpa only [μ', ν', Measure.real,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton (φ k)), hpre] using hsing

end SingletonMassConvergence

section CountableDiscreteWeakConvergence

/-- Characterization of `TendstoInDistribution` on any countable discrete topological space with an
open-measurable σ-algebra along an **arbitrary** filter `l` via singleton event probabilities. -/
theorem tendstoInDistribution_iff_forall_tendsto_probReal_singleton_of_discrete
    {α κ Ω' : Type*} [TopologicalSpace α] [DiscreteTopology α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [Countable α]
    {Ω : κ → Type*} {m : ∀ c, MeasurableSpace (Ω c)}
    {P : (c : κ) → Measure (Ω c)} [∀ c, IsProbabilityMeasure (P c)]
    {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (c : κ) → Ω c → α} {Z : Ω' → α} {l : Filter κ}
    (hX : ∀ c, AEMeasurable (X c) (P c)) (hZ : AEMeasurable Z P') :
    TendstoInDistribution X l Z P P' ↔
      ∀ a : α, Tendsto (fun c ↦ (P c).real (X c ⁻¹' {a})) l (𝓝 (P'.real (Z ⁻¹' {a}))) := by
  have : MeasurableSingletonClass α := ⟨fun a ↦ (isOpen_discrete {a}).measurableSet⟩
  let laws : κ → ProbabilityMeasure α := fun c ↦ ((P c).map (X c)).toProbabilityMeasure
  let lawZ : ProbabilityMeasure α := (P'.map Z).toProbabilityMeasure
  have ha_meas (a : α) : MeasurableSet ({a} : Set α) := (isOpen_discrete {a}).measurableSet
  have hmap_c (c : κ) (a : α) : ((laws c {a} : ℝ≥0) : ℝ) = (P c).real (X c ⁻¹' {a}) := by
    rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn, Measure.coe_toProbabilityMeasure]
    exact MeasureTheory.map_measureReal_apply_of_aemeasurable (hX c) (ha_meas a)
  have hmap_Z (a : α) : ((lawZ {a} : ℝ≥0) : ℝ) = P'.real (Z ⁻¹' {a}) := by
    rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn, Measure.coe_toProbabilityMeasure]
    exact MeasureTheory.map_measureReal_apply_of_aemeasurable hZ (ha_meas a)
  have hiff := ProbabilityMeasure.tendsto_iff_forall_tendsto_singleton
    (μ := laws) (ν := lawZ) (l := l)
  exact ⟨fun h a ↦ by
      simpa only [hmap_c, hmap_Z] using NNReal.tendsto_coe.mpr (hiff.mp h.tendsto a),
    fun h ↦ ⟨hX, hZ, hiff.mpr fun a ↦
      NNReal.tendsto_coe.mp (by simpa only [hmap_c, hmap_Z] using h a)⟩⟩

/-- Convergence of multivariate generating integrals on `(0, δ)^ι` (`δ > 0`) implies weak
convergence in `ProbabilityMeasure (ι → ℕ)` along an **arbitrary** filter `l`. -/
theorem tendsto_probabilityMeasure_pi_nat_of_tendsto_multivariate_pgf_Ioo
    {ι κ : Type*} [Fintype ι] {μ : κ → ProbabilityMeasure (ι → ℕ)}
    {ν : ProbabilityMeasure (ι → ℕ)} {l : Filter κ}
    (hpgf : ∃ δ > (0 : ℝ), ∀ x : ι → ℝ, (∀ i, x i ∈ Set.Ioo 0 δ) →
      Tendsto (fun c ↦ ∫ k : ι → ℕ, (∏ i, x i ^ k i) ∂(μ c : Measure (ι → ℕ))) l
        (𝓝 (∫ k : ι → ℕ, (∏ i, x i ^ k i) ∂(ν : Measure (ι → ℕ))))) :
    Tendsto μ l (𝓝 ν) :=
  ProbabilityMeasure.tendsto_iff_forall_tendsto_singleton.mpr fun k ↦
    NNReal.tendsto_coe.mp <| by
      simpa only [← ProbabilityMeasure.measureReal_eq_coe_coeFn] using
        tendsto_real_singleton_of_tendsto_multivariate_pgf_Ioo (C := 1)
          (Eventually.of_forall fun _ ↦ probReal_univ.le) hpgf k

/-- Specialization of multivariate PGF weak convergence to `PMF (ι → ℕ)` families using
`ProbabilityTheory.multivariatePGF`. -/
theorem tendsto_toProbabilityMeasure_of_tendsto_multivariatePGF_Ioo
    {ι κ : Type*} [Fintype ι] {p : κ → PMF (ι → ℕ)} {q : PMF (ι → ℕ)} {l : Filter κ}
    (hpgf : ∃ δ > (0 : ℝ), ∀ x : ι → ℝ, (∀ i, x i ∈ Set.Ioo 0 δ) →
      Tendsto (fun c ↦ multivariatePGF (p c) x) l (𝓝 (multivariatePGF q x))) :
    Tendsto (fun c ↦ (p c).toMeasure.toProbabilityMeasure) l
      (𝓝 q.toMeasure.toProbabilityMeasure) := by
  obtain ⟨δ, hδ, hpgf⟩ := hpgf
  let δ' : ℝ := min (δ / 2) (1 / 2)
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ) (by norm_num)
  refine tendsto_probabilityMeasure_pi_nat_of_tendsto_multivariate_pgf_Ioo
    ⟨δ', hδ'_pos, fun x hx ↦ ?_⟩
  have hx_abs : ∀ i : ι, |x i| ≤ 1 := fun i ↦
    abs_le.mpr ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (hx i).1.le,
      (hx i).2.le.trans ((min_le_right _ _).trans (by norm_num))⟩
  have hx_mem : ∀ i : ι, x i ∈ Set.Ioo 0 δ := fun i ↦
    ⟨(hx i).1, (hx i).2.trans_le ((min_le_left _ _).trans (half_le_self hδ.le))⟩
  simpa only [Measure.coe_toProbabilityMeasure, ← multivariatePGF_eq_integral _ hx_abs] using
    hpgf x hx_mem

/-- Convergence of multivariate generating integrals on `(0, δ)^ι` (`δ > 0`) implies
`TendstoInDistribution` on `ι → ℕ` along an **arbitrary** filter `l`. -/
theorem tendstoInDistribution_pi_nat_of_tendsto_multivariate_pgf_Ioo
    {ι κ Ω' : Type*} [Fintype ι] {Ω : κ → Type*} {m : ∀ c, MeasurableSpace (Ω c)}
    {P : (c : κ) → Measure (Ω c)} [∀ c, IsProbabilityMeasure (P c)]
    {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (c : κ) → Ω c → ι → ℕ} {Z : Ω' → ι → ℕ} {l : Filter κ}
    (hX : ∀ c, AEMeasurable (X c) (P c)) (hZ : AEMeasurable Z P')
    (hpgf : ∃ δ > (0 : ℝ), ∀ x : ι → ℝ, (∀ i, x i ∈ Set.Ioo 0 δ) →
      Tendsto (fun c ↦ ∫ ω, (∏ i, x i ^ X c ω i) ∂(P c)) l
        (𝓝 (∫ ω, (∏ i, x i ^ Z ω i) ∂P'))) :
    TendstoInDistribution X l Z P P' := by
  refine ⟨hX, hZ, tendsto_probabilityMeasure_pi_nat_of_tendsto_multivariate_pgf_Ioo ?_⟩
  obtain ⟨δ, hδ, hpgf⟩ := hpgf
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  have hmap_c (c : κ) :
      ∫ k : ι → ℕ, (∏ i, x i ^ k i) ∂((P c).map (X c)) = ∫ ω, (∏ i, x i ^ X c ω i) ∂(P c) :=
    integral_map (hX c) Measurable.of_discrete.aestronglyMeasurable
  have hmap_Z :
      ∫ k : ι → ℕ, (∏ i, x i ^ k i) ∂(P'.map Z) = ∫ ω, (∏ i, x i ^ Z ω i) ∂P' :=
    integral_map hZ Measurable.of_discrete.aestronglyMeasurable
  simpa only [Measure.coe_toProbabilityMeasure, hmap_c, hmap_Z] using hpgf x hx

end CountableDiscreteWeakConvergence

section BoundedBelowIntAndProd

private lemma prod_zpow_shift_eq {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : ∀ i, 0 < x i)
    {b k : ι → ℤ} (hbk : ∀ i, b i ≤ k i) :
    (∏ i : ι, x i ^ (k i - b i).toNat) = (∏ i : ι, x i ^ k i) * ∏ i : ι, x i ^ (-b i) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hcast : ((k i - b i).toNat : ℤ) = k i - b i := Int.toNat_of_nonneg (sub_nonneg.mpr (hbk i))
  rw [← zpow_natCast, hcast, sub_eq_add_neg, zpow_add₀ (hx i).ne']

private lemma prod_zpow_shift_integral_eq {ι₁ ι₂ Ω₀ : Type*} [Fintype ι₁] [Fintype ι₂]
    [MeasurableSpace Ω₀] (Q : Measure Ω₀) (U : Ω₀ → ι₁ → ℕ) (V : Ω₀ → ι₂ → ℤ) (b : ι₂ → ℤ)
    {x : ι₁ → ℝ} {y : ι₂ → ℝ} (hy_pos : ∀ j, 0 < y j)
    (hVb : ∀ᵐ ω ∂Q, ∀ j, b j ≤ V ω j) :
    ∫ ω, (∏ i, x i ^ U ω i) * (∏ j, y j ^ (V ω j - b j).toNat) ∂Q =
      (∫ ω, (∏ i, x i ^ U ω i) * (∏ j, y j ^ V ω j) ∂Q) * ∏ j, y j ^ (-b j) := by
  calc ∫ ω, (∏ i, x i ^ U ω i) * (∏ j, y j ^ (V ω j - b j).toNat) ∂Q
      = ∫ ω, ((∏ i, x i ^ U ω i) * (∏ j, y j ^ V ω j)) * ∏ j, y j ^ (-b j) ∂Q :=
        integral_congr_ae (hVb.mono fun ω hω ↦ by
          dsimp only
          rw [prod_zpow_shift_eq hy_pos hω, mul_assoc])
    _ = (∫ ω, (∏ i, x i ^ U ω i) * (∏ j, y j ^ V ω j) ∂Q) * ∏ j, y j ^ (-b j) :=
        integral_mul_const _ _

/-- Weak convergence in `ProbabilityMeasure (ι → ℤ)` for laws concentrated almost surely on
`{k | ∀ i, b i ≤ k i}`, from convergence of bilateral generating integrals on `(0, δ)^ι`. -/
theorem tendsto_probabilityMeasure_pi_int_of_boundedBelow_tendsto_zpow_Ioo
    {ι κ : Type*} [Fintype ι] {μ : κ → ProbabilityMeasure (ι → ℤ)}
    {ν : ProbabilityMeasure (ι → ℤ)} {l : Filter κ} {b : ι → ℤ}
    (hμb : ∀ c, ∀ᵐ k ∂(μ c : Measure (ι → ℤ)), ∀ i, b i ≤ k i)
    (hνb : ∀ᵐ k ∂(ν : Measure (ι → ℤ)), ∀ i, b i ≤ k i)
    (hpgf : ∃ δ > (0 : ℝ), ∀ x : ι → ℝ, (∀ i, x i ∈ Set.Ioo 0 δ) →
      Tendsto (fun c ↦ ∫ k : ι → ℤ, (∏ i, x i ^ k i) ∂(μ c : Measure (ι → ℤ))) l
        (𝓝 (∫ k : ι → ℤ, (∏ i, x i ^ k i) ∂(ν : Measure (ι → ℤ))))) :
    Tendsto μ l (𝓝 ν) := by
  let shift : (ι → ℤ) → (ι → ℕ) := fun k i ↦ (k i - b i).toNat
  let unshift : (ι → ℕ) → (ι → ℤ) := fun n i ↦ (n i : ℤ) + b i
  have hshift_meas : Measurable shift := Measurable.of_discrete
  have hunshift_cont : Continuous unshift := continuous_of_discreteTopology
  let μNat : κ → ProbabilityMeasure (ι → ℕ) := fun c ↦ (μ c).map shift
  let νNat : ProbabilityMeasure (ι → ℕ) := ν.map shift
  have hnat : Tendsto μNat l (𝓝 νNat) := by
    refine tendsto_probabilityMeasure_pi_nat_of_tendsto_multivariate_pgf_Ioo ?_
    obtain ⟨δ, hδ, hpgf⟩ := hpgf
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    have hx_pos : ∀ i, 0 < x i := fun i ↦ (hx i).1
    have hint_eq (ρ : ProbabilityMeasure (ι → ℤ))
        (hρb : ∀ᵐ k ∂(ρ : Measure (ι → ℤ)), ∀ i, b i ≤ k i) :
        ∫ n : ι → ℕ, (∏ i, x i ^ n i) ∂((ρ.map shift : ProbabilityMeasure (ι → ℕ)) :
            Measure (ι → ℕ)) =
          (∫ k : ι → ℤ, (∏ i, x i ^ k i) ∂(ρ : Measure (ι → ℤ))) * ∏ i, x i ^ (-b i) := by
      rw [ProbabilityMeasure.toMeasure_map,
        integral_map hshift_meas.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
      calc ∫ k : ι → ℤ, (∏ i, x i ^ shift k i) ∂(ρ : Measure (ι → ℤ))
          = ∫ k : ι → ℤ, ((∏ i, x i ^ k i) * ∏ i, x i ^ (-b i)) ∂(ρ : Measure (ι → ℤ)) :=
            integral_congr_ae (hρb.mono fun k hk ↦ prod_zpow_shift_eq hx_pos hk)
        _ = (∫ k : ι → ℤ, (∏ i, x i ^ k i) ∂(ρ : Measure (ι → ℤ))) * ∏ i, x i ^ (-b i) :=
            integral_mul_const _ _
    have hint_c (c : κ) := hint_eq (μ c) (hμb c)
    have hint_ν := hint_eq ν hνb
    simpa only [μNat, νNat, hint_c, hint_ν] using (hpgf x hx).mul_const (∏ i, x i ^ (-b i))
  have hunshift :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μNat νNat hnat hunshift_cont
  have hback (ρ : ProbabilityMeasure (ι → ℤ))
      (hρb : ∀ᵐ k ∂(ρ : Measure (ι → ℤ)), ∀ i, b i ≤ k i) :
      (ρ.map shift).map unshift = ρ := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map hunshift_cont.measurable hshift_meas]
    have hae : unshift ∘ shift =ᵐ[(ρ : Measure (ι → ℤ))] id := hρb.mono fun k hk ↦ by
      ext i
      simp [unshift, shift, Int.toNat_of_nonneg (sub_nonneg.mpr (hk i))]
    rw [Measure.map_congr hae, Measure.map_id]
  simpa only [μNat, νNat, hback (μ _) (hμb _), hback ν hνb] using hunshift

/-- `TendstoInDistribution` on `ι → ℤ` for almost surely bounded-below random vectors from
convergence of bilateral generating integrals on `(0, δ)^ι`. -/
theorem tendstoInDistribution_pi_int_of_boundedBelow_tendsto_zpow_Ioo
    {ι κ Ω' : Type*} [Fintype ι] {Ω : κ → Type*} {m : ∀ c, MeasurableSpace (Ω c)}
    {P : (c : κ) → Measure (Ω c)} [∀ c, IsProbabilityMeasure (P c)]
    {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (c : κ) → Ω c → ι → ℤ} {Z : Ω' → ι → ℤ} {l : Filter κ} {b : ι → ℤ}
    (hX : ∀ c, AEMeasurable (X c) (P c)) (hZ : AEMeasurable Z P')
    (hXb : ∀ c, ∀ᵐ ω ∂(P c), ∀ i, b i ≤ X c ω i)
    (hZb : ∀ᵐ ω ∂P', ∀ i, b i ≤ Z ω i)
    (hpgf : ∃ δ > (0 : ℝ), ∀ x : ι → ℝ, (∀ i, x i ∈ Set.Ioo 0 δ) →
      Tendsto (fun c ↦ ∫ ω, (∏ i, x i ^ X c ω i) ∂(P c)) l
        (𝓝 (∫ ω, (∏ i, x i ^ Z ω i) ∂P'))) :
    TendstoInDistribution X l Z P P' := by
  let laws : κ → ProbabilityMeasure (ι → ℤ) := fun c ↦ ((P c).map (X c)).toProbabilityMeasure
  let lawZ : ProbabilityMeasure (ι → ℤ) := (P'.map Z).toProbabilityMeasure
  have hmeas_set : MeasurableSet {k : ι → ℤ | ∀ i, b i ≤ k i} := MeasurableSet.of_discrete
  have hlaws_b : ∀ c, ∀ᵐ k ∂(laws c : Measure (ι → ℤ)), ∀ i, b i ≤ k i := fun c ↦
    (ae_map_iff (hX c) hmeas_set).mpr (hXb c)
  have hlawZ_b : ∀ᵐ k ∂(lawZ : Measure (ι → ℤ)), ∀ i, b i ≤ k i :=
    (ae_map_iff hZ hmeas_set).mpr hZb
  refine ⟨hX, hZ,
    tendsto_probabilityMeasure_pi_int_of_boundedBelow_tendsto_zpow_Ioo hlaws_b hlawZ_b ?_⟩
  obtain ⟨δ, hδ, hpgf⟩ := hpgf
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  have hmap_c (c : κ) :
      ∫ k : ι → ℤ, (∏ i, x i ^ k i) ∂((P c).map (X c)) =
        ∫ ω, (∏ i, x i ^ X c ω i) ∂(P c) :=
    integral_map (hX c) Measurable.of_discrete.aestronglyMeasurable
  have hmap_Z :
      ∫ k : ι → ℤ, (∏ i, x i ^ k i) ∂(P'.map Z) =
        ∫ ω, (∏ i, x i ^ Z ω i) ∂P' :=
    integral_map hZ Measurable.of_discrete.aestronglyMeasurable
  simpa only [laws, lawZ, Measure.coe_toProbabilityMeasure, hmap_c, hmap_Z] using hpgf x hx

/-- Joint `TendstoInDistribution` on `(ι₁ → ℕ) × (ι₂ → ℕ)` from product generating-integral
convergence on `(0, δ₁)^ι₁ × (0, δ₂)^ι₂`. -/
theorem tendstoInDistribution_prod_pi_nat_of_tendsto_pgf_Ioo
    {ι₁ ι₂ κ Ω' : Type*} [Fintype ι₁] [Fintype ι₂] {Ω : κ → Type*}
    {m : ∀ c, MeasurableSpace (Ω c)} {P : (c : κ) → Measure (Ω c)}
    [∀ c, IsProbabilityMeasure (P c)]
    {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (c : κ) → Ω c → ι₁ → ℕ} {Y : (c : κ) → Ω c → ι₂ → ℕ}
    {Z : Ω' → ι₁ → ℕ} {W : Ω' → ι₂ → ℕ} {l : Filter κ}
    (hX : ∀ c, AEMeasurable (X c) (P c)) (hY : ∀ c, AEMeasurable (Y c) (P c))
    (hZ : AEMeasurable Z P') (hW : AEMeasurable W P')
    (hpgf : ∃ δ₁ > (0 : ℝ), ∃ δ₂ > (0 : ℝ),
      ∀ (x : ι₁ → ℝ) (y : ι₂ → ℝ),
        (∀ i, x i ∈ Set.Ioo 0 δ₁) → (∀ j, y j ∈ Set.Ioo 0 δ₂) →
        Tendsto (fun c ↦ ∫ ω, (∏ i, x i ^ X c ω i) * (∏ j, y j ^ Y c ω j) ∂(P c)) l
          (𝓝 (∫ ω, (∏ i, x i ^ Z ω i) * (∏ j, y j ^ W ω j) ∂P'))) :
    TendstoInDistribution (fun c ω ↦ (X c ω, Y c ω)) l (fun ω ↦ (Z ω, W ω)) P P' := by
  let pack : (ι₁ → ℕ) × (ι₂ → ℕ) → (ι₁ ⊕ ι₂ → ℕ) := fun p ↦ Sum.elim p.1 p.2
  let unpack : (ι₁ ⊕ ι₂ → ℕ) → (ι₁ → ℕ) × (ι₂ → ℕ) :=
    fun f ↦ (fun i ↦ f (Sum.inl i), fun j ↦ f (Sum.inr j))
  have hpack_meas : Measurable pack := Measurable.of_discrete
  have hunpack_cont : Continuous unpack := continuous_of_discreteTopology
  have hsum : TendstoInDistribution (fun c ω ↦ pack (X c ω, Y c ω)) l
      (fun ω ↦ pack (Z ω, W ω)) P P' := by
    refine tendstoInDistribution_pi_nat_of_tendsto_multivariate_pgf_Ioo
      (fun c ↦ hpack_meas.comp_aemeasurable ((hX c).prodMk (hY c)))
      (hpack_meas.comp_aemeasurable (hZ.prodMk hW)) ?_
    obtain ⟨δ₁, hδ₁, δ₂, hδ₂, hpgf⟩ := hpgf
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz ↦ ?_⟩
    have hx : ∀ i : ι₁, z (Sum.inl i) ∈ Set.Ioo 0 δ₁ :=
      fun i ↦ ⟨(hz (Sum.inl i)).1, (hz (Sum.inl i)).2.trans_le (min_le_left _ _)⟩
    have hy : ∀ j : ι₂, z (Sum.inr j) ∈ Set.Ioo 0 δ₂ :=
      fun j ↦ ⟨(hz (Sum.inr j)).1, (hz (Sum.inr j)).2.trans_le (min_le_right _ _)⟩
    have hprod_eq (u : ι₁ → ℕ) (v : ι₂ → ℕ) :
        ∏ k : ι₁ ⊕ ι₂, z k ^ pack (u, v) k =
          (∏ i : ι₁, z (Sum.inl i) ^ u i) * ∏ j : ι₂, z (Sum.inr j) ^ v j :=
      Fintype.prod_sum_type (fun k ↦ z k ^ pack (u, v) k)
    simpa only [hprod_eq] using hpgf (fun i ↦ z (Sum.inl i)) (fun j ↦ z (Sum.inr j)) hx hy
  exact hsum.continuous_comp hunpack_cont

/-- Joint `TendstoInDistribution` on `(ι₁ → ℕ) × (ι₂ → ℤ)` when the integer component is almost
surely bounded below by `b : ι₂ → ℤ`, from product generating-integral convergence on
`(0, δ₁)^ι₁ × (0, δ₂)^ι₂`. -/
theorem tendstoInDistribution_prod_pi_nat_int_of_boundedBelow_tendsto_pgf_Ioo
    {ι₁ ι₂ κ Ω' : Type*} [Fintype ι₁] [Fintype ι₂] {Ω : κ → Type*}
    {m : ∀ c, MeasurableSpace (Ω c)} {P : (c : κ) → Measure (Ω c)}
    [∀ c, IsProbabilityMeasure (P c)]
    {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (c : κ) → Ω c → ι₁ → ℕ} {Y : (c : κ) → Ω c → ι₂ → ℤ}
    {Z : Ω' → ι₁ → ℕ} {W : Ω' → ι₂ → ℤ} {l : Filter κ} {b : ι₂ → ℤ}
    (hX : ∀ c, AEMeasurable (X c) (P c)) (hY : ∀ c, AEMeasurable (Y c) (P c))
    (hZ : AEMeasurable Z P') (hW : AEMeasurable W P')
    (hYb : ∀ c, ∀ᵐ ω ∂(P c), ∀ j, b j ≤ Y c ω j)
    (hWb : ∀ᵐ ω ∂P', ∀ j, b j ≤ W ω j)
    (hpgf : ∃ δ₁ > (0 : ℝ), ∃ δ₂ > (0 : ℝ),
      ∀ (x : ι₁ → ℝ) (y : ι₂ → ℝ),
        (∀ i, x i ∈ Set.Ioo 0 δ₁) → (∀ j, y j ∈ Set.Ioo 0 δ₂) →
        Tendsto (fun c ↦ ∫ ω, (∏ i, x i ^ X c ω i) * (∏ j, y j ^ Y c ω j) ∂(P c)) l
          (𝓝 (∫ ω, (∏ i, x i ^ Z ω i) * (∏ j, y j ^ W ω j) ∂P'))) :
    TendstoInDistribution (fun c ω ↦ (X c ω, Y c ω)) l (fun ω ↦ (Z ω, W ω)) P P' := by
  let shift : (ι₂ → ℤ) → (ι₂ → ℕ) := fun k j ↦ (k j - b j).toNat
  let unshift : (ι₁ → ℕ) × (ι₂ → ℕ) → (ι₁ → ℕ) × (ι₂ → ℤ) :=
    fun p ↦ (p.1, fun j ↦ (p.2 j : ℤ) + b j)
  have hshift_meas : Measurable shift := Measurable.of_discrete
  have hunshift_cont : Continuous unshift := continuous_of_discreteTopology
  have hshift_tend : TendstoInDistribution (fun c ω ↦ (X c ω, shift (Y c ω))) l
      (fun ω ↦ (Z ω, shift (W ω))) P P' := by
    refine tendstoInDistribution_prod_pi_nat_of_tendsto_pgf_Ioo hX
      (fun c ↦ hshift_meas.comp_aemeasurable (hY c)) hZ (hshift_meas.comp_aemeasurable hW) ?_
    obtain ⟨δ₁, hδ₁, δ₂, hδ₂, hpgf⟩ := hpgf
    refine ⟨δ₁, hδ₁, δ₂, hδ₂, fun x y hx hy ↦ ?_⟩
    have hy_pos : ∀ j, 0 < y j := fun j ↦ (hy j).1
    have hint_c (c : κ) :=
      prod_zpow_shift_integral_eq (P c) (X c) (Y c) b (x := x) hy_pos (hYb c)
    have hint_Z := prod_zpow_shift_integral_eq P' Z W b (x := x) hy_pos hWb
    simpa only [shift, hint_c, hint_Z] using (hpgf x y hx hy).mul_const (∏ j, y j ^ (-b j))
  have hunshift := hshift_tend.continuous_comp hunshift_cont
  refine hunshift.congr (fun c ↦ (hYb c).mono fun ω hω ↦ ?_) (hWb.mono fun ω hω ↦ ?_)
  · simp [unshift, shift, Int.toNat_of_nonneg (sub_nonneg.mpr (hω _))]
  · simp [unshift, shift, Int.toNat_of_nonneg (sub_nonneg.mpr (hω _))]

end BoundedBelowIntAndProd

section Witnesses

private lemma false_of_forall_probReal_singleton_eq_zero {α : Type*} [MeasurableSpace α]
    [Countable α] (ν : ProbabilityMeasure α)
    (hzero : ∀ a : α, (ν : Measure α).real {a} = 0) : False := by
  have hmeas_zero : (ν : Measure α) = 0 := by
    refine Measure.ext_of_singleton fun a ↦ ?_
    have ha := hzero a
    rw [Measure.real, ENNReal.toReal_eq_zero_iff] at ha
    exact ha.resolve_right (measure_ne_top _ _)
  have huniv : (1 : ℝ≥0∞) = 0 := by
    simpa only [measure_univ, FunLike.coe_zero, Pi.zero_apply] using
      congrArg (fun m : Measure α ↦ m Set.univ) hmeas_zero
  exact one_ne_zero huniv

/-- Positive non-vacuity witness on `Fin 2 → ℕ`: a strictly varying sequence of non-Dirac
two-point mixture probability mass functions whose multivariate PGFs converge everywhere on
`ℝ^2` and whose induced laws converge weakly in `ProbabilityMeasure (Fin 2 → ℕ)`. -/
theorem exists_nonconstant_tendsto_toProbabilityMeasure_fin_two :
    ∃ (p : ℕ → PMF (Fin 2 → ℕ)) (q : PMF (Fin 2 → ℕ)),
      (∀ n, p n ≠ q) ∧
      (∀ x : Fin 2 → ℝ, Tendsto (fun n ↦ multivariatePGF (p n) x) atTop
        (𝓝 (multivariatePGF q x))) ∧
      Tendsto (fun n ↦ (p n).toMeasure.toProbabilityMeasure) atTop
        (𝓝 q.toMeasure.toProbabilityMeasure) := by
  let k₀ : Fin 2 → ℕ := fun _ ↦ 1
  let k₁ : Fin 2 → ℕ := fun i ↦ if i = 0 then 2 else 0
  have hk_ne : k₁ ≠ k₀ := fun h ↦ by
    have h0 := congr_fun h 0
    simp [k₀, k₁] at h0
  let w : ℕ → Bool → ℝ≥0∞ :=
    fun n b ↦ if b then (1 : ℝ≥0∞) / (n + 2 : ℕ) else 1 - (1 : ℝ≥0∞) / (n + 2 : ℕ)
  have hw_sum (n : ℕ) : ∑ b : Bool, w n b = 1 := by
    have hle : (1 : ℝ≥0∞) / (n + 2 : ℕ) ≤ 1 := by
      rw [one_div]
      exact ENNReal.inv_le_one.mpr (by norm_cast; omega)
    simp only [w, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    exact add_tsub_cancel_of_le hle
  let p : ℕ → PMF (Fin 2 → ℕ) :=
    fun n ↦ (PMF.ofFintype (w n) (hw_sum n)).map (fun b ↦ if b then k₁ else k₀)
  let q : PMF (Fin 2 → ℕ) := PMF.pure k₀
  have hp_ne (n : ℕ) : p n ≠ q := by
    intro h
    have hk₁ := congrArg (fun r : PMF (Fin 2 → ℕ) ↦ r k₁) h
    have hne0 : (p n) k₁ ≠ 0 := by
      simp [p, PMF.map_apply, w, hk_ne]
    have hq0 : q k₁ = 0 := by simp [q, PMF.pure_apply, hk_ne]
    exact hne0 (hk₁.trans hq0)
  have hp_pgf (n : ℕ) (x : Fin 2 → ℝ) :
      multivariatePGF (p n) x =
        ((n : ℝ) + 2)⁻¹ * (∏ i, x i ^ k₁ i) +
          (1 - ((n : ℝ) + 2)⁻¹) * (∏ i, x i ^ k₀ i) := by
    rw [multivariatePGF_apply]
    have hsupp : ∀ k : Fin 2 → ℕ, k ∉ ({k₁, k₀} : Finset (Fin 2 → ℕ)) →
        ((p n) k).toReal * ∏ i, x i ^ k i = 0 := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [p, PMF.map_apply, hk.1, hk.2]
    rw [tsum_eq_sum hsupp, Finset.sum_pair hk_ne]
    have hp1 : (p n) k₁ = (1 : ℝ≥0∞) / (n + 2 : ℕ) := by
      simp [p, w, PMF.map_apply, hk_ne]
    have hp0 : (p n) k₀ = 1 - (1 : ℝ≥0∞) / (n + 2 : ℕ) := by
      simp [p, w, PMF.map_apply, hk_ne.symm]
    have hle_enn : (1 : ℝ≥0∞) / (n + 2 : ℕ) ≤ 1 := by
      rw [one_div]; exact ENNReal.inv_le_one.mpr (by norm_cast; omega)
    have h1_real : ((1 : ℝ≥0∞) / (n + 2 : ℕ)).toReal = ((n : ℝ) + 2)⁻¹ := by
      rw [one_div, ENNReal.toReal_inv]
      norm_cast
    rw [hp1, hp0, ENNReal.toReal_sub_of_le hle_enn ENNReal.one_ne_top, ENNReal.toReal_one, h1_real]
  have hpgf_lim (x : Fin 2 → ℝ) :
      Tendsto (fun n ↦ multivariatePGF (p n) x) atTop (𝓝 (multivariatePGF q x)) := by
    simp_rw [hp_pgf]
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim := ((hinv.mul_const (∏ i, x i ^ k₁ i)).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul_const (∏ i, x i ^ k₀ i)))
    simpa only [zero_mul, sub_zero, one_mul, zero_add, q, multivariatePGF_pure] using hlim
  exact ⟨p, q, hp_ne, hpgf_lim,
    tendsto_toProbabilityMeasure_of_tendsto_multivariatePGF_Ioo
      ⟨1, zero_lt_one, fun x _ ↦ hpgf_lim x⟩⟩

/-- Sharpness witness on `Fin 2 → ℕ`: agreeing identically on the boundary slice `{x | x 0 = 1}`
(hence converging at `x = (1, 1)`) does not guarantee weak convergence in
`ProbabilityMeasure (Fin 2 → ℕ)` to any limit. -/
theorem not_tendsto_probabilityMeasure_of_tendsto_multivariatePGF_slice_one :
    let p : ℕ → PMF (Fin 2 → ℕ) := fun n ↦ PMF.pure fun i ↦ if i = 0 then n else 0
    let q : PMF (Fin 2 → ℕ) := PMF.pure 0
    (∀ x : Fin 2 → ℝ, x 0 = 1 → ∀ n : ℕ, multivariatePGF (p n) x = multivariatePGF q x) ∧
      ∀ ν : ProbabilityMeasure (Fin 2 → ℕ),
        ¬ Tendsto (fun n ↦ (p n).toMeasure.toProbabilityMeasure) atTop (𝓝 ν) := by
  intro p q
  refine ⟨fun x hx0 n ↦ ?_, fun ν hν ↦ false_of_forall_probReal_singleton_eq_zero ν fun k ↦ ?_⟩
  · simp [p, q, multivariatePGF_pure, hx0]
  · have hsing : Tendsto
        (fun n ↦ ((p n).toMeasure.toProbabilityMeasure : Measure (Fin 2 → ℕ)).real {k})
        atTop (𝓝 ((ν : Measure (Fin 2 → ℕ)).real {k})) := by
      simpa only [ProbabilityMeasure.measureReal_eq_coe_coeFn] using
        NNReal.tendsto_coe.mpr
          (ProbabilityMeasure.tendsto_iff_forall_tendsto_singleton.mp hν k)
    have hev : ∀ᶠ n in atTop,
        ((p n).toMeasure.toProbabilityMeasure : Measure (Fin 2 → ℕ)).real {k} = 0 := by
      refine eventually_atTop.mpr ⟨k 0 + 1, fun n hn ↦ ?_⟩
      have hne : (fun i : Fin 2 ↦ if i = 0 then n else 0) ≠ k := fun h ↦ by
        have h0 := congr_fun h 0
        simp only [↓reduceIte] at h0
        omega
      simp [p, Measure.coe_toProbabilityMeasure, Measure.real,
        PMF.toMeasure_apply_singleton _ k (MeasurableSet.singleton k), PMF.pure_apply, hne.symm]
    exact tendsto_nhds_unique hsing (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

/-- Sharpness witness on `Fin 1 → ℤ` without a lower bound: `μ n = δ_{-n}` matches `δ_0` at
`x = 1`, diverges on `(0, 1)`, and has no weak limit in `ProbabilityMeasure (Fin 1 → ℤ)`. -/
theorem not_tendsto_probabilityMeasure_dirac_neg_int :
    let μ : ℕ → ProbabilityMeasure (Fin 1 → ℤ) :=
      fun n ↦ (Measure.dirac (fun _ : Fin 1 ↦ -(n : ℤ))).toProbabilityMeasure
    let ν₀ : ProbabilityMeasure (Fin 1 → ℤ) := (Measure.dirac 0).toProbabilityMeasure
    (∀ n : ℕ, ∫ k : Fin 1 → ℤ, (∏ i, (1 : ℝ) ^ k i) ∂(μ n : Measure (Fin 1 → ℤ)) =
        ∫ k : Fin 1 → ℤ, (∏ i, (1 : ℝ) ^ k i) ∂(ν₀ : Measure (Fin 1 → ℤ))) ∧
      (∀ x : Fin 1 → ℝ, x 0 ∈ Set.Ioo 0 1 →
        ¬ Tendsto (fun n ↦ ∫ k : Fin 1 → ℤ, (∏ i, x i ^ k i) ∂(μ n : Measure (Fin 1 → ℤ)))
            atTop (𝓝 (∫ k : Fin 1 → ℤ, (∏ i, x i ^ k i) ∂(ν₀ : Measure (Fin 1 → ℤ))))) ∧
      ∀ ν : ProbabilityMeasure (Fin 1 → ℤ), ¬ Tendsto μ atTop (𝓝 ν) := by
  intro μ ν₀
  refine ⟨fun n ↦ by simp, fun x hx hlim ↦ ?_,
    fun ν hν ↦ false_of_forall_probReal_singleton_eq_zero ν fun k ↦ ?_⟩
  · have hμ_eq (n : ℕ) :
        ∫ k : Fin 1 → ℤ, (∏ i, x i ^ k i) ∂(μ n : Measure (Fin 1 → ℤ)) = (x 0)⁻¹ ^ n := by
      simp [μ, Measure.coe_toProbabilityMeasure, zpow_neg, zpow_natCast, inv_pow]
    have hν_eq : ∫ k : Fin 1 → ℤ, (∏ i, x i ^ k i) ∂(ν₀ : Measure (Fin 1 → ℤ)) = 1 := by
      simp [ν₀, Measure.coe_toProbabilityMeasure]
    simp_rw [hμ_eq, hν_eq] at hlim
    have hgt : 1 < (x 0)⁻¹ := (one_lt_inv₀ hx.1).mpr hx.2
    have hinf := tendsto_pow_atTop_atTop_of_one_lt hgt
    obtain ⟨n, hn1, hn2⟩ :=
      ((hlim.eventually (Iio_mem_nhds one_lt_two)).and (hinf.eventually_gt_atTop 2)).exists
    linarith
  · have hsing : Tendsto (fun n ↦ (μ n : Measure (Fin 1 → ℤ)).real {k}) atTop
        (𝓝 ((ν : Measure (Fin 1 → ℤ)).real {k})) := by
      simpa only [ProbabilityMeasure.measureReal_eq_coe_coeFn] using
        NNReal.tendsto_coe.mpr
          (ProbabilityMeasure.tendsto_iff_forall_tendsto_singleton.mp hν k)
    have hev : ∀ᶠ n in atTop, (μ n : Measure (Fin 1 → ℤ)).real {k} = 0 := by
      refine eventually_atTop.mpr ⟨(Int.natAbs (k 0)) + 1, fun n hn ↦ ?_⟩
      have hne : (fun _ : Fin 1 ↦ -(n : ℤ)) ≠ k := fun h ↦ by
        have h0 := congr_fun h 0
        omega
      simp [μ, Measure.coe_toProbabilityMeasure, Measure.real,
        Measure.dirac_apply' _ (MeasurableSet.singleton k), hne.symm]
    exact tendsto_nhds_unique hsing (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

end Witnesses

end ProbabilityTheory

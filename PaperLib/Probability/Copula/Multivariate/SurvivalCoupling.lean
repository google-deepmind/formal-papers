module

public import PaperLib.Probability.Copula.Measure
public import PaperLib.Probability.Copula.Multivariate.Calculus
public import PaperLib.Probability.Copula.Multivariate.Measure
public import PaperLib.Statistics.Dependence.Copula.SurvivalSklar

/-!
# Multivariate Survival Functions and Universal Survival Quantile Couplings

This module defines the product-space multivariate cumulative distribution function `piCdf` and
multivariate survival function `multivariateSurvival` for Borel measures on `Fin d → ℝ`, proves the
bivariate compatibility bridge `MultivariateCopula.measure_equivBivariate`, and constructs the
universal multivariate survival quantile coupling `MultivariateCopula.survivalCoupling` realizing
arbitrary univariate probability marginals `ν : Fin d → Measure ℝ` with joint survival function
`x ↦ C (fun i ↦ survivalUnit (ν i) (x i))` without atomlessness assumptions on `ν`.

## Main declarations

* `ProbabilityTheory.piCdf`, `ProbabilityTheory.piCdf_def`,
  `ProbabilityTheory.eq_of_piCdf_eq`: multivariate cumulative distribution function on
  `Fin d → ℝ` and uniqueness for Borel probability measures.
* `ProbabilityTheory.multivariateSurvival`, `ProbabilityTheory.multivariateSurvival_def`,
  `ProbabilityTheory.multivariateSurvival_nonneg`,
  `ProbabilityTheory.multivariateSurvival_le_one`,
  `ProbabilityTheory.multivariateSurvival_pi`: multivariate survival function on `Fin d → ℝ` and
  product evaluation.
* `ProbabilityTheory.MultivariateCopula.measure_equivBivariate`: compatibility of
  `MultivariateCopula.measure` with the bivariate order isomorphism
  `MultivariateCopula.equivBivariate`.
* `ProbabilityTheory.MultivariateCopula.survivalCoupling`,
  `ProbabilityTheory.MultivariateCopula.survivalCoupling_def`,
  `ProbabilityTheory.MultivariateCopula.instIsProbabilityMeasureSurvivalCoupling`,
  `ProbabilityTheory.MultivariateCopula.map_eval_survivalCoupling`,
  `ProbabilityTheory.MultivariateCopula.multivariateSurvival_survivalCoupling`,
  `ProbabilityTheory.MultivariateCopula.ae_pos_survivalCoupling`,
  `ProbabilityTheory.MultivariateCopula.multivariateSurvival_survivalCoupling_zero`,
  `ProbabilityTheory.MultivariateCopula.survivalCoupling_indep`: universal survival quantile
  coupling with exact univariate marginals, survival Sklar evaluation, and strict positivity on
  `(0, ∞)ᵈ`.

## References

* Nawaf Mohammed, *Joint Exclusivity*, arXiv:2604.17490 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

namespace ProbabilityTheory

/-! ### 1. Multivariate CDF and Survival Functions on `Fin d → ℝ` -/

/-- The **multivariate cumulative distribution function** of a Borel measure `μ` on `Fin d → ℝ`,
defined by `F_μ(x) = μ.real (∏ᵢ (-∞, xᵢ])`. -/
def piCdf {d : ℕ} (μ : Measure (Fin d → ℝ)) (x : Fin d → ℝ) : ℝ :=
  μ.real (Set.pi Set.univ fun i ↦ Set.Iic (x i))

/-- Definitional unfolding of `ProbabilityTheory.piCdf`. -/
theorem piCdf_def {d : ℕ} (μ : Measure (Fin d → ℝ)) (x : Fin d → ℝ) :
    piCdf μ x = μ.real (Set.pi Set.univ fun i ↦ Set.Iic (x i)) :=
  (rfl)

/-- **Uniqueness by `piCdf`**: two Borel probability measures on `Fin d → ℝ` with the same
multivariate cumulative distribution function are equal. -/
theorem eq_of_piCdf_eq {d : ℕ} {μ₁ μ₂ : Measure (Fin d → ℝ)}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h : ∀ x : Fin d → ℝ, piCdf μ₁ x = piCdf μ₂ x) : μ₁ = μ₂ := by
  refine eq_of_forall_measureReal_Iic_eq fun x ↦ ?_
  have hpi : Set.Iic x = Set.pi Set.univ fun i ↦ Set.Iic (x i) := by ext y; simp
  rw [hpi, ← piCdf_def, ← piCdf_def, h x]

/-- The **multivariate survival function** of a Borel measure `μ` on `Fin d → ℝ`, defined by
`S_μ(x) = μ.real (∏ᵢ (xᵢ, ∞))`. -/
def multivariateSurvival {d : ℕ} (μ : Measure (Fin d → ℝ)) (x : Fin d → ℝ) : ℝ :=
  μ.real (Set.pi Set.univ fun i ↦ Set.Ioi (x i))

/-- Definitional unfolding of `ProbabilityTheory.multivariateSurvival`. -/
theorem multivariateSurvival_def {d : ℕ} (μ : Measure (Fin d → ℝ)) (x : Fin d → ℝ) :
    multivariateSurvival μ x = μ.real (Set.pi Set.univ fun i ↦ Set.Ioi (x i)) :=
  (rfl)

/-- Nonnegativity of `multivariateSurvival`. -/
theorem multivariateSurvival_nonneg {d : ℕ} (μ : Measure (Fin d → ℝ)) (x : Fin d → ℝ) :
    0 ≤ multivariateSurvival μ x :=
  measureReal_nonneg

/-- Upper bound `multivariateSurvival μ x ≤ 1` for a probability measure `μ`. -/
theorem multivariateSurvival_le_one {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (x : Fin d → ℝ) : multivariateSurvival μ x ≤ 1 := by
  have hle : μ (Set.pi Set.univ fun i ↦ Set.Ioi (x i)) ≤ 1 :=
    (measure_univ (μ := μ)) ▸ measure_mono (Set.subset_univ _)
  exact (ENNReal.toReal_mono ENNReal.one_ne_top hle).trans_eq (by simp)

/-- Multivariate survival function of a product measure `Measure.pi ν`. -/
theorem multivariateSurvival_pi {d : ℕ} (ν : Fin d → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (x : Fin d → ℝ) :
    multivariateSurvival (Measure.pi ν) x = ∏ i : Fin d, survivalFun (ν i) (x i) := by
  rw [multivariateSurvival_def, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦ (survivalFun_eq_measureReal_Ioi (ν i) (x i)).symm

namespace MultivariateCopula

/-! ### 2. Bivariate Bridge and Universal Survival Quantile Coupling -/

/-- Compatibility of `MultivariateCopula.measure` with the bivariate order isomorphism
`MultivariateCopula.equivBivariate`. -/
theorem measure_equivBivariate (C : MultivariateCopula 2) :
    (MultivariateCopula.equivBivariate C).measure = C.measure.map fun x ↦ (x 0, x 1) := by
  have hmeas : Measurable (fun x : Fin 2 → ℝ ↦ (x 0, x 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have _ : IsProbabilityMeasure (C.measure.map fun x : Fin 2 → ℝ ↦ (x 0, x 1)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  symm; rw [Copula.eq_measure_iff_jointCdf]; intro x y
  rw [jointCdf_def, map_measureReal_apply hmeas (measurableSet_Iic.prod measurableSet_Iic)]
  have hpre : ((fun z : Fin 2 → ℝ ↦ (z 0, z 1)) ⁻¹' (Set.Iic x ×ˢ Set.Iic y)) =
      Set.Iic (![x, y] : Fin 2 → ℝ) := by
    ext z
    simp only [mem_preimage, mem_prod, mem_Iic]
    exact ⟨fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption, fun h ↦ ⟨h 0, h 1⟩⟩
  rw [hpre, C.measureReal_Iic, Copula.cdf_def, equivBivariate_apply]
  congr 1; ext i; fin_cases i <;> rfl

private lemma map_one_sub_unitUniformMeasure :
    unitUniformMeasure.map (fun t : ℝ ↦ 1 - t) = unitUniformMeasure := by
  have hmeas : Measurable (fun t : ℝ ↦ 1 - t) := measurable_const.sub measurable_id
  have _ : IsProbabilityMeasure (unitUniformMeasure.map fun t : ℝ ↦ 1 - t) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [← ofReal_measureReal, ← ofReal_measureReal]; congr 1
  rw [map_measureReal_apply hmeas measurableSet_Iic, measureReal_Iic_unitUniformMeasure,
    measureReal_def, unitUniformMeasure_def,
    Measure.restrict_apply (measurableSet_Iic.preimage hmeas)]
  have hset : ((fun t : ℝ ↦ 1 - t) ⁻¹' Set.Iic x) ∩ Set.Icc (0 : ℝ) 1 =
      Set.Icc (max 0 (1 - x)) 1 := by
    ext t
    rw [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Icc, Set.mem_Icc, max_le_iff]
    exact ⟨fun ⟨h1, h0, ht1⟩ ↦ ⟨⟨h0, by linarith⟩, ht1⟩,
      fun ⟨⟨h0, h1⟩, ht1⟩ ↦ ⟨by linarith, h0, ht1⟩⟩
  rw [hset, Real.volume_Icc]
  rcases le_total x 0 with hx0 | hx0 <;> rcases le_total x 1 with hx1 | hx1
  · rw [min_eq_left hx1, max_eq_left hx0, max_eq_right (by linarith),
      ENNReal.ofReal_eq_zero.mpr (by linarith), ENNReal.toReal_zero]
  · linarith
  · rw [min_eq_left hx1, max_eq_right hx0, max_eq_right (by linarith)]
    have h1x : 1 - (1 - x) = x := by ring
    rw [h1x, ENNReal.toReal_ofReal hx0]
  · rw [min_eq_right hx1, max_eq_right zero_le_one, max_eq_left (by linarith), sub_zero,
      ENNReal.ofReal_one, ENNReal.toReal_one]

/-- The **multivariate survival quantile coupling** `C.survivalCoupling ν` on `Fin d → ℝ`
combining a `d`-copula `C` with an arbitrary `d`-tuple of real measures `ν : Fin d → Measure ℝ`
by pushing `C.measure` forward along `u ↦ fun i ↦ (ν i).quantile (1 - u i)` for `d ≥ 1` (and
`Measure.dirac 0` for `d = 0`). -/
def survivalCoupling {d : ℕ} (C : MultivariateCopula d) (ν : Fin d → Measure ℝ) :
    Measure (Fin d → ℝ) :=
  if hd : d = 0 then Measure.dirac 0
  else
    let _ : NeZero d := ⟨hd⟩
    C.measure.map fun u i ↦ (ν i).quantile (1 - u i)

/-- Definitional unfolding of `MultivariateCopula.survivalCoupling` for `d ≥ 1` (`[NeZero d]`). -/
theorem survivalCoupling_def {d : ℕ} [NeZero d] (C : MultivariateCopula d)
    (ν : Fin d → Measure ℝ) :
    C.survivalCoupling ν = C.measure.map fun u i ↦ (ν i).quantile (1 - u i) := by
  simp [survivalCoupling, NeZero.ne d]

private lemma measurable_survivalQuantileMap {d : ℕ} (ν : Fin d → Measure ℝ) :
    Measurable (fun u : Fin d → ℝ ↦ fun i : Fin d ↦ (ν i).quantile (1 - u i)) :=
  measurable_pi_iff.mpr fun i ↦
    (ν i).measurable_quantile.comp (measurable_const.sub (measurable_pi_apply i))

/-- For every `d`-copula `C` and any family `ν : Fin d → Measure ℝ`, `C.survivalCoupling ν` is a
Borel probability measure on `Fin d → ℝ`. -/
instance instIsProbabilityMeasureSurvivalCoupling {d : ℕ} (C : MultivariateCopula d)
    (ν : Fin d → Measure ℝ) : IsProbabilityMeasure (C.survivalCoupling ν) := by
  unfold survivalCoupling
  split_ifs with hd
  · infer_instance
  · let _ : NeZero d := ⟨hd⟩
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_survivalQuantileMap ν).aemeasurable).mpr inferInstance

/-- **Exact univariate marginals of `C.survivalCoupling ν`**: when each `ν i` is a probability
measure on `ℝ`, the `i`-th coordinate projection of `C.survivalCoupling ν` equals `ν i`. -/
@[simp]
theorem map_eval_survivalCoupling {d : ℕ} (C : MultivariateCopula d) (ν : Fin d → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (i : Fin d) :
    (C.survivalCoupling ν).map (fun z ↦ z i) = ν i := by
  let _ : NeZero d := ⟨(Fin.pos i).ne'⟩
  have h1 : Measurable (fun t : ℝ ↦ 1 - t) := measurable_const.sub measurable_id
  rw [survivalCoupling_def,
    Measure.map_map (measurable_pi_apply i) (measurable_survivalQuantileMap ν)]
  change C.measure.map (((ν i).quantile ∘ fun t : ℝ ↦ 1 - t) ∘ fun u : Fin d → ℝ ↦ u i) = ν i
  rw [← Measure.map_map ((ν i).measurable_quantile.comp h1) (measurable_pi_apply i),
    C.map_eval_measure i, ← Measure.map_map (ν i).measurable_quantile h1,
    map_one_sub_unitUniformMeasure, unitUniformMeasure_eq_Ioo]
  exact (ν i).map_quantile_volume_Ioo

/-- **Universal survival Sklar identity for `C.survivalCoupling ν`**: for every `d ≥ 1`
(`[NeZero d]`), every `d`-copula `C`, and *any* `d`-tuple of univariate Borel measures
`ν : Fin d → Measure ℝ` (with atoms allowed), the multivariate survival function of
`C.survivalCoupling ν` equals `C (fun i ↦ survivalUnit (ν i) (x i))` everywhere on `Fin d → ℝ`. -/
@[simp]
theorem multivariateSurvival_survivalCoupling {d : ℕ} [NeZero d] (C : MultivariateCopula d)
    (ν : Fin d → Measure ℝ) (x : Fin d → ℝ) :
    multivariateSurvival (C.survivalCoupling ν) x = C (fun i ↦ survivalUnit (ν i) (x i)) := by
  rw [multivariateSurvival_def, survivalCoupling_def,
    map_measureReal_apply (measurable_survivalQuantileMap ν)
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)]
  have hae : ((fun u : Fin d → ℝ ↦ fun i : Fin d ↦ (ν i).quantile (1 - u i)) ⁻¹'
      (Set.pi Set.univ fun i ↦ Set.Ioi (x i))) =ᵐ[C.measure]
      {u : Fin d → ℝ | ∀ i, u i < (survivalUnit (ν i) (x i) : ℝ)} := by
    filter_upwards [C.ae_mem_Ioo_measure] with u hu
    simp only [mem_preimage, mem_univ_pi, mem_Ioi, coe_survivalUnit, survivalFun_def]
    refine forall_congr' fun i ↦ ?_
    have h0 : 0 < 1 - u i := sub_pos.mpr (hu i).2
    have h1 : 1 - u i < 1 := sub_lt_self 1 (hu i).1
    rw [(ν i).lt_quantile_iff h0 h1]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [measureReal_congr hae, C.measureReal_forall_lt]

/-- When each marginal `ν i` assigns zero mass to `(-∞, 0]`, `C.survivalCoupling ν` is almost
surely supported on the strictly positive orthant `(0, ∞)ᵈ`. -/
theorem ae_pos_survivalCoupling {d : ℕ} (C : MultivariateCopula d) (ν : Fin d → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (h0 : ∀ i, ν i (Set.Iic 0) = 0) :
    ∀ᵐ z ∂(C.survivalCoupling ν), ∀ i : Fin d, 0 < z i := by
  rw [ae_all_iff]
  intro i
  refine (ae_map_iff (measurable_pi_apply i).aemeasurable measurableSet_Ioi).mp ?_
  rw [C.map_eval_survivalCoupling ν i, ae_iff]
  have hcompl : {t : ℝ | ¬ (0 : ℝ) < t} = Set.Iic 0 := by ext t; simp
  rw [hcompl]
  exact h0 i

/-- When each marginal `ν i` assigns zero mass to `(-∞, 0]` (`d ≥ 1`), the multivariate survival
function of `C.survivalCoupling ν` at `0` equals `1`. -/
theorem multivariateSurvival_survivalCoupling_zero {d : ℕ} [NeZero d] (C : MultivariateCopula d)
    (ν : Fin d → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (h0 : ∀ i, ν i (Set.Iic 0) = 0) :
    multivariateSurvival (C.survivalCoupling ν) 0 = 1 := by
  rw [C.multivariateSurvival_survivalCoupling ν 0]
  have h1 : (fun i : Fin d ↦ survivalUnit (ν i) ((0 : Fin d → ℝ) i)) = 1 := by
    ext i
    rw [Pi.zero_apply, coe_survivalUnit, survivalFun_eq_one_of_measure_Iic_eq_zero (h0 i),
      Pi.one_apply, Icc.coe_one]
  rw [h1, C.map_one]

/-- Under the independence copula `MultivariateCopula.indep d`, the survival quantile coupling
recovers the product law `Measure.pi ν`. -/
@[simp]
theorem survivalCoupling_indep {d : ℕ} (ν : Fin d → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] :
    (MultivariateCopula.indep d).survivalCoupling ν = Measure.pi ν := by
  rcases eq_or_ne d 0 with rfl | hd
  · refine Measure.ext fun s _ ↦ ?_
    by_cases h0 : (0 : Fin 0 → ℝ) ∈ s
    · have hs : s = Set.univ := Set.eq_univ_of_forall fun x ↦ Subsingleton.elim x 0 ▸ h0
      rw [hs, measure_univ, measure_univ]
    · have hs : s = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦ h0 (Subsingleton.elim x 0 ▸ hx)
      rw [hs, measure_empty, measure_empty]
  · let _ : NeZero d := ⟨hd⟩
    rw [survivalCoupling_def, measure_indep]
    have hsub : Measurable (fun t : ℝ ↦ 1 - t) := measurable_const.sub measurable_id
    let f : Fin d → ℝ → ℝ := fun i t ↦ (ν i).quantile (1 - t)
    have hf : ∀ i, Measurable (f i) := fun i ↦ (ν i).measurable_quantile.comp hsub
    have _ : ∀ i, IsProbabilityMeasure (unitUniformMeasure.map (f i)) := fun i ↦
      (Measure.isProbabilityMeasure_map_iff (hf i).aemeasurable).mpr inferInstance
    change (Measure.pi fun _ : Fin d ↦ unitUniformMeasure).map (fun u i ↦ f i (u i)) =
      Measure.pi ν
    rw [Measure.pi_map_pi fun i ↦ (hf i).aemeasurable]
    congr 1; ext i : 1
    change unitUniformMeasure.map ((ν i).quantile ∘ fun t : ℝ ↦ 1 - t) = ν i
    rw [← Measure.map_map (ν i).measurable_quantile hsub,
      map_one_sub_unitUniformMeasure, unitUniformMeasure_eq_Ioo, (ν i).map_quantile_volume_Ioo]

end MultivariateCopula

end ProbabilityTheory

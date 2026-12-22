module

public import PaperLib.Probability.Copula.DiagonalTail
public import PaperLib.Probability.Copula.Measure

import PaperLib.Probability.Copula.Checkerboard
import TauCeti.MeasureTheory.Measure.Real

/-!
# General Sklar's Theorem, Grid Volume Additivity, and Ordinal Sums

This module develops general bivariate Sklar representation theory for arbitrary (possibly atomic
or mixed) marginal laws on `ℝ`, together with symmetric copula calculus, rectangular boundary and
2D grid partition additivity for `Copula.rectVol`, binary ordinal-sum copulas
`Copula.ordinalSumTwo`, and non-degenerate discrete Sklar non-uniqueness with distinct extremal
tail-dependence coefficients:

1. **Symmetric copulas, rectangle boundary identities, and 2D grid volume additivity**:
   `Copula.IsSymmetric`, transpose characterization `C.swap = C`, invariance under survival duality
   and convex mixtures, non-symmetric separation witness `exists_not_isSymmetric_copula`, boundary
   evaluations of `Copula.rectVol`, and finite 2D grid telescoping `Copula.sum_rectVol_grid`.
2. **Real-line distributional transform and general Sklar's existence theorem**:
   Rüschendorf's real-line distributional transform `realDistributionalTransform μ x θ =
   μ.real (Set.Iio x) + θ * μ.real {x}`, joint measurability, `[0, 1]` and CDF bounds, uniform law
   on `μ.prod unitUniformMeasure`, plateau-null sublevel equivalence, the randomized grade copula
   `generalSklarCopula π` proving `exists_isSklarCopula` for every bivariate probability measure
   `π`, uniqueness on `closure (Set.range (cdfUnit π.fst)) ×ˢ closure (Set.range (cdfUnit π.snd))`,
   and collapse to `sklarCopula π` for atomless marginals.
3. **Binary ordinal-sum copulas and discrete Sklar non-uniqueness**:
   `Copula.ordinalSumTwo a C₁ C₂`, symmetry preservation, upper tail-dependence transfer
   `Copula.hasUpperTailDep_ordinalSumTwo` for `(a : ℝ) < 1`, and the fair Bernoulli(`1 / 2`)
   diagonal coupling `bernoulliDiagCoupling` admitting two symmetric Sklar copulas with upper
   tail-dependence coefficients `1` and `0`.

## Main declarations

* `ProbabilityTheory.Copula.IsSymmetric`, `ProbabilityTheory.exists_not_isSymmetric_copula`,
  `ProbabilityTheory.Copula.rectVol_zero_left_zero_right`,
  `ProbabilityTheory.Copula.rectVol_one_right_one_left_eq_survival`,
  `ProbabilityTheory.Copula.sum_rectVol_grid`: symmetric copulas, boundary rectangle identities,
  and 2D grid partition additivity.
* `ProbabilityTheory.realDistributionalTransform`,
  `ProbabilityTheory.measurable_realDistributionalTransform`,
  `ProbabilityTheory.measureReal_realDistributionalTransform_le`,
  `ProbabilityTheory.realDistributionalTransform_le_cdf_ae_eq`: real-line distributional transform,
  joint measurability, uniformity, and plateau-null sublevel equivalence.
* `ProbabilityTheory.IsSklarCopula`, `ProbabilityTheory.generalSklarCopula`,
  `ProbabilityTheory.isSklarCopula_generalSklarCopula`, `ProbabilityTheory.exists_isSklarCopula`,
  `ProbabilityTheory.IsSklarCopula.eq_of_mem_closure_range`,
  `ProbabilityTheory.isSklarCopula_iff_eq_sklarCopula`,
  `ProbabilityTheory.generalSklarCopula_eq_sklarCopula`: general Sklar representation, closure-range
  uniqueness, and atomless collapse.
* `ProbabilityTheory.Copula.ordinalSumTwo`,
  `ProbabilityTheory.Copula.hasUpperTailDep_ordinalSumTwo`,
  `ProbabilityTheory.bernoulliDiagCoupling`,
  `ProbabilityTheory.bernoulliDiagCoupling_nonunique_sklar`,
  `ProbabilityTheory.exists_nonunique_isSklarCopula_bernoulli`: binary ordinal sums, upper
  tail-dependence transfer, and discrete Sklar non-uniqueness witness.

## References

* Victory Idowu, *On tail dependence parameters for non-continuous and autocorrelated margins*,
  arXiv:2502.01271 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace ProbabilityTheory

/-! ### 1. Symmetric Copulas, Rectangle Boundary Identities, and Grid Volume Additivity -/

section SymmetricAndGrid

namespace Copula

/-- Predicate asserting that a bivariate copula `C` is **symmetric** (`C u v = C v u`). -/
def IsSymmetric (C : Copula) : Prop := ∀ u v : unitInterval, C u v = C v u

/-- Definitional unfolding of `Copula.IsSymmetric`. -/
theorem isSymmetric_def (C : Copula) : C.IsSymmetric ↔ ∀ u v : unitInterval, C u v = C v u :=
  Iff.rfl

@[simp, grind =]
theorem isSymmetric_iff {C : Copula} : C.IsSymmetric ↔ ∀ u v : unitInterval, C u v = C v u :=
  Iff.rfl

/-- A bivariate copula is symmetric if and only if it equals its coordinate transpose `C.swap`. -/
theorem isSymmetric_iff_swap_eq {C : Copula} : C.IsSymmetric ↔ C.swap = C := by
  simp only [isSymmetric_iff, Copula.ext_iff, swap_apply]
  exact ⟨fun h u v ↦ (h u v).symm, fun h u v ↦ (h u v).symm⟩

/-- For a symmetric bivariate copula `C`, `C.swap = C`. -/
theorem IsSymmetric.swap_eq {C : Copula} (hC : C.IsSymmetric) : C.swap = C :=
  isSymmetric_iff_swap_eq.mp hC

/-- The independence copula `Copula.indep` is symmetric. -/
theorem isSymmetric_indep : Copula.indep.IsSymmetric := isSymmetric_iff_swap_eq.mpr swap_indep

/-- The Fréchet–Hoeffding upper-bound copula `Copula.frechetUpper` is symmetric. -/
theorem isSymmetric_frechetUpper : Copula.frechetUpper.IsSymmetric :=
  isSymmetric_iff_swap_eq.mpr swap_frechetUpper

/-- The Fréchet–Hoeffding lower-bound copula `Copula.frechetLower` is symmetric. -/
theorem isSymmetric_frechetLower : Copula.frechetLower.IsSymmetric :=
  isSymmetric_iff_swap_eq.mpr swap_frechetLower

/-- Survival duality preserves symmetry of bivariate copulas. -/
theorem IsSymmetric.survival {C : Copula} (hC : C.IsSymmetric) : C.survival.IsSymmetric := by
  rw [isSymmetric_iff_swap_eq, swap_survival, hC.swap_eq]

/-- Convex mixtures of symmetric bivariate copulas are symmetric. -/
theorem IsSymmetric.mix {t : unitInterval} {C₁ C₂ : Copula}
    (h₁ : C₁.IsSymmetric) (h₂ : C₂.IsSymmetric) : (Copula.mix t C₁ C₂).IsSymmetric :=
  fun u v ↦ by rw [mix_apply, mix_apply, h₁ u v, h₂ u v]

/-- Lower-left grounded rectangle identity: `C.rectVol 0 u 0 v = C u v`. -/
@[simp, grind =]
theorem rectVol_zero_left_zero_right (C : Copula) (u v : unitInterval) :
    C.rectVol 0 u 0 v = C u v := by
  rw [rectVol_def, zero_right, zero_left, zero_left]; ring

/-- Upper-right corner rectangle identity: `C.rectVol u 1 v 1 = 1 - u - v + C u v`. -/
theorem rectVol_one_right_one_left (C : Copula) (u v : unitInterval) :
    C.rectVol u 1 v 1 = 1 - (u : ℝ) - v + C u v := by
  rw [rectVol_def, one_one, one_left, one_right]; ring

/-- Upper-right corner rectangle volume expressed via the survival copula. -/
theorem rectVol_one_right_one_left_eq_survival (C : Copula) (u v : unitInterval) :
    C.rectVol u 1 v 1 = C.survival (unitInterval.symm u) (unitInterval.symm v) := by
  rw [rectVol_one_right_one_left, survival_apply, unitInterval.coe_symm_eq,
    unitInterval.coe_symm_eq, unitInterval.symm_symm, unitInterval.symm_symm]; ring

private lemma fin_sum_sub_telescope {m : ℕ} (f : Fin (m + 1) → ℝ) :
    (∑ k : Fin m, (f k.succ - f k.castSucc)) = f (Fin.last m) - f 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hstep := ih (fun i : Fin (m + 1) ↦ f i.castSucc)
    have hcast : ∀ k : Fin m, (k.castSucc).succ = k.succ.castSucc := fun _ ↦ rfl
    have hcast0 : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
    simp_rw [hcast]; rw [hstep, hcast0, Fin.succ_last]; ring

/-- **2D rectangular grid partition additivity**: summing planar `C`-volumes over all `m × p`
subrectangles of a finite grid telescopes to `C.rectVol (u 0) (u (Fin.last m)) (v 0)
(v (Fin.last p))`. -/
theorem sum_rectVol_grid (C : Copula) {m p : ℕ}
    (u : Fin (m + 1) → unitInterval) (v : Fin (p + 1) → unitInterval) :
    (∑ k : Fin m, ∑ j : Fin p, C.rectVol (u k.castSucc) (u k.succ) (v j.castSucc) (v j.succ)) =
      C.rectVol (u 0) (u (Fin.last m)) (v 0) (v (Fin.last p)) := by
  have hinner (k : Fin m) :
      (∑ j : Fin p, C.rectVol (u k.castSucc) (u k.succ) (v j.castSucc) (v j.succ)) =
        C.rectVol (u k.castSucc) (u k.succ) (v 0) (v (Fin.last p)) := by
    have hrew : (∑ j : Fin p, C.rectVol (u k.castSucc) (u k.succ) (v j.castSucc) (v j.succ)) =
        ∑ j : Fin p, ((C (u k.succ) (v j.succ) - C (u k.castSucc) (v j.succ)) -
          (C (u k.succ) (v j.castSucc) - C (u k.castSucc) (v j.castSucc))) :=
      Finset.sum_congr rfl fun _ _ ↦ by rw [rectVol_def]; ring
    rw [hrew, fin_sum_sub_telescope (fun q ↦ C (u k.succ) (v q) - C (u k.castSucc) (v q)),
      rectVol_def]; ring
  simp_rw [hinner]
  have houter : (∑ k : Fin m, C.rectVol (u k.castSucc) (u k.succ) (v 0) (v (Fin.last p))) =
      ∑ k : Fin m, ((C (u k.succ) (v (Fin.last p)) - C (u k.succ) (v 0)) -
        (C (u k.castSucc) (v (Fin.last p)) - C (u k.castSucc) (v 0))) :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [rectVol_def]; ring
  rw [houter, fin_sum_sub_telescope (fun r ↦ C (u r) (v (Fin.last p)) - C (u r) (v 0)),
    rectVol_def]; ring

end Copula

/-- Non-vacuity witness: the `3 × 3` permutation checkerboard copula of the `3`-cycle `(0 1 2)` is
not symmetric. -/
theorem exists_not_isSymmetric_copula : ∃ C : Copula, ¬ C.IsSymmetric := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  refine ⟨Copula.checkerboardPerm σ, fun hsymm ↦ ?_⟩
  have hval := hsymm (copulaGridPoint 3 1) (copulaGridPoint 3 2)
  rw [Copula.checkerboardPerm_apply, Copula.checkerboardPerm_apply] at hval
  simp only [Fin.sum_univ_three, cellCoverage_copulaGridPoint, σ, Equiv.Perm.mul_apply] at hval
  have h0 : Equiv.swap (0 : Fin 3) 1 (Equiv.swap 1 2 0) = 1 := by decide
  have h1 : Equiv.swap (0 : Fin 3) 1 (Equiv.swap 1 2 1) = 2 := by decide
  have h2 : Equiv.swap (0 : Fin 3) 1 (Equiv.swap 1 2 2) = 0 := by decide
  rw [h0, h1, h2] at hval; norm_num at hval

end SymmetricAndGrid

/-! ### 2. Real-Line Distributional Transform and General Sklar's Existence Theorem -/

section GeneralSklar

/-- **Rüschendorf's real-line distributional transform**
`realDistributionalTransform μ x θ = μ((-∞, x)) + θ * μ({x})`. -/
def realDistributionalTransform (μ : Measure ℝ) (x θ : ℝ) : ℝ :=
  μ.real (Set.Iio x) + θ * μ.real {x}

/-- Definitional unfolding of `ProbabilityTheory.realDistributionalTransform`. -/
theorem realDistributionalTransform_def (μ : Measure ℝ) (x θ : ℝ) :
    realDistributionalTransform μ x θ = μ.real (Set.Iio x) + θ * μ.real {x} := (rfl)

private lemma measureReal_Iio_add_singleton (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) :
    μ.real (Set.Iio x) + μ.real {x} = μ.real (Set.Iic x) := by
  have hunion : Set.Iio x ∪ ({x} : Set ℝ) = Set.Iic x := by ext z; simp [le_iff_lt_or_eq]
  rw [← measureReal_union (disjoint_singleton_right.mpr (lt_irrefl x)) (measurableSet_singleton x),
    hunion]

/-- Joint Borel measurability of `(x, θ) ↦ realDistributionalTransform μ x θ` for `[IsFiniteMeasure
μ]`. -/
theorem measurable_realDistributionalTransform (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Measurable (fun p : ℝ × ℝ ↦ realDistributionalTransform μ p.1 p.2) := by
  have hm_iio : Measurable (fun x : ℝ ↦ μ.real (Set.Iio x)) :=
    (show Monotone (fun x : ℝ ↦ μ.real (Set.Iio x)) from
      fun _ _ h ↦ measureReal_mono (Set.Iio_subset_Iio h)).measurable
  have hm_iic : Measurable (fun x : ℝ ↦ μ.real (Set.Iic x)) :=
    (show Monotone (fun x : ℝ ↦ μ.real (Set.Iic x)) from
      fun _ _ h ↦ measureReal_mono (Set.Iic_subset_Iic.mpr h)).measurable
  have hm_sing : Measurable (fun x : ℝ ↦ μ.real ({x} : Set ℝ)) := by
    rw [show (fun x : ℝ ↦ μ.real ({x} : Set ℝ)) =
      fun x ↦ μ.real (Set.Iic x) - μ.real (Set.Iio x) from
      funext fun x ↦ by linarith [measureReal_Iio_add_singleton μ x]]
    exact hm_iic.sub hm_iio
  rw [show (fun p : ℝ × ℝ ↦ realDistributionalTransform μ p.1 p.2) =
      fun p : ℝ × ℝ ↦ μ.real (Set.Iio p.1) + p.2 * μ.real {p.1} from
      funext fun p ↦ realDistributionalTransform_def μ p.1 p.2]
  exact (hm_iio.comp measurable_fst).add (measurable_snd.mul (hm_sing.comp measurable_fst))

/-- For any probability measure `μ` on `ℝ` and `θ ≤ 1`,
`realDistributionalTransform μ x θ ≤ cdf μ x`. -/
theorem realDistributionalTransform_le_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ)
    {θ : ℝ} (hθ : θ ≤ 1) : realDistributionalTransform μ x θ ≤ cdf μ x := by
  rw [realDistributionalTransform_def, cdf_eq_real, ← measureReal_Iio_add_singleton μ x]
  nlinarith [measureReal_nonneg (μ := μ) (s := {x})]

/-- For any probability measure `μ` on `ℝ` and `θ ∈ [0, 1]`,
`realDistributionalTransform μ x θ ∈ [0, 1]`. -/
theorem realDistributionalTransform_mem_Icc (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    realDistributionalTransform μ x θ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by rw [realDistributionalTransform_def]
      exact add_nonneg measureReal_nonneg (mul_nonneg hθ.1 measureReal_nonneg),
   (realDistributionalTransform_le_cdf μ x hθ.2).trans (cdf_le_one μ x)⟩

private lemma cdf_le_measureReal_Iio_of_lt (μ : Measure ℝ) [IsProbabilityMeasure μ] {x y : ℝ}
    (hxy : x < y) : cdf μ x ≤ μ.real (Set.Iio y) := by
  rw [cdf_eq_real]; exact measureReal_mono fun _ hz ↦ lt_of_le_of_lt hz hxy

private lemma eq_cdf_of_realDistributionalTransform_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {z θ c : ℝ} (hθ : 0 < θ) (hc : c ≤ μ.real (Set.Iio z))
    (hT : realDistributionalTransform μ z θ ≤ c) : cdf μ z = c := by
  rw [realDistributionalTransform_def] at hT
  have hmul : θ * μ.real ({z} : Set ℝ) = 0 := by nlinarith [measureReal_nonneg (μ := μ) (s := {z})]
  have hsing : μ.real ({z} : Set ℝ) = 0 := (mul_eq_zero.mp hmul).resolve_left hθ.ne'
  rw [cdf_eq_real, ← measureReal_Iio_add_singleton μ z, hsing, add_zero]; linarith

private lemma measure_setOf_cdf_eq_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    μ {x : ℝ | cdf μ x = 0} = 0 := by
  set S : Set ℝ := {x : ℝ | cdf μ x = 0}
  by_cases hSne : S.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hSne, measure_empty]
  obtain ⟨M, hM⟩ :=
    eventually_atTop.mp ((tendsto_cdf_atTop μ).eventually (eventually_gt_nhds zero_lt_one))
  have hbdd : BddAbove S := ⟨M, fun z hz ↦ le_of_not_gt fun hzM ↦ (hM z hzM.le).ne' hz⟩
  set b : ℝ := sSup S
  by_cases hb : cdf μ b = 0
  · refine measure_mono_null (t := Set.Iic b) (fun z hz ↦ mem_Iic.mpr (le_csSup hbdd hz)) ?_
    rw [← ofReal_cdf μ b, hb, ENNReal.ofReal_zero]
  · have hsub : S ⊆ ⋃ n : ℕ, Set.Iic (b - 1 / ((n : ℝ) + 1)) := fun z hz ↦ by
      have hzb : z < b := lt_of_le_of_ne (le_csSup hbdd hz) fun heq ↦ hb (heq ▸ hz)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hzb)
      exact mem_iUnion.mpr ⟨n, mem_Iic.mpr (by linarith)⟩
    refine measure_mono_null hsub (measure_iUnion_null fun n ↦ ?_)
    have hlt : b - 1 / ((n : ℝ) + 1) < b := sub_lt_self b (by positivity)
    obtain ⟨w, hwS, hnw⟩ := exists_lt_of_lt_csSup hSne hlt
    have hcdf0 : cdf μ (b - 1 / ((n : ℝ) + 1)) = 0 :=
      le_antisymm ((monotone_cdf μ hnw.le).trans_eq hwS) (cdf_nonneg μ _)
    rw [← ofReal_cdf μ, hcdf0, ENNReal.ofReal_zero]

/-- **Uniformity of the real-line distributional transform**: for every probability measure `μ` on
`ℝ` and every `u : unitInterval`,
`(μ.prod unitUniformMeasure).real {p | realDistributionalTransform μ p.1 p.2 ≤ u} = u`. -/
theorem measureReal_realDistributionalTransform_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (u : unitInterval) :
    (μ.prod unitUniformMeasure).real
      {p : ℝ × ℝ | realDistributionalTransform μ p.1 p.2 ≤ (u : ℝ)} = u := by
  let ν : Measure (ℝ × ℝ) := μ.prod unitUniformMeasure
  have haeθ : ∀ᵐ p ∂ν, p.2 ∈ Set.Ioo (0 : ℝ) 1 :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd ae_mem_Ioo_unitUniformMeasure
  rcases eq_or_lt_of_le (unitInterval.nonneg u) with hu0 | hu0
  · rw [← hu0]
    have hsub : {p : ℝ × ℝ | realDistributionalTransform μ p.1 p.2 ≤ (0 : ℝ)} ⊆
        {p : ℝ × ℝ | p.2 ∉ Set.Ioo (0 : ℝ) 1} ∪ ({x : ℝ | cdf μ x = 0} ×ˢ Set.univ) :=
      fun p hp ↦ by
        by_cases hθ : p.2 ∈ Set.Ioo (0 : ℝ) 1
        · exact Or.inr ⟨eq_cdf_of_realDistributionalTransform_le μ hθ.1 measureReal_nonneg hp,
            trivial⟩
        · exact Or.inl hθ
    have hnull_prod : ν ({x : ℝ | cdf μ x = 0} ×ˢ Set.univ) = 0 := by
      rw [Measure.prod_prod, measure_setOf_cdf_eq_zero μ, zero_mul]
    have hnull : ν {p : ℝ × ℝ | realDistributionalTransform μ p.1 p.2 ≤ (0 : ℝ)} = 0 :=
      measure_mono_null hsub (measure_union_null (ae_iff.mp haeθ) hnull_prod)
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
  · rcases eq_or_lt_of_le (unitInterval.le_one u) with hu1 | hu1
    · rw [hu1]
      have hae : ({p : ℝ × ℝ | realDistributionalTransform μ p.1 p.2 ≤ (1 : ℝ)} : Set (ℝ × ℝ)) =ᵐ[ν]
          Set.univ := haeθ.mono fun p hp ↦
        ⟨fun _ ↦ trivial, fun _ ↦ (realDistributionalTransform_mem_Icc μ p.1 ⟨hp.1.le, hp.2.le⟩).2⟩
      rw [measureReal_congr hae, probReal_univ]
    · let q : ℝ := μ.quantile u
      have hgt_null : ν {p : ℝ × ℝ | q < p.1 ∧ realDistributionalTransform μ p.1 p.2 ≤ u} = 0 := by
        have hsub : {p : ℝ × ℝ | q < p.1 ∧ realDistributionalTransform μ p.1 p.2 ≤ u} ⊆
            {p : ℝ × ℝ | p.2 ∉ Set.Ioo (0 : ℝ) 1} ∪
              ({z : ℝ | q < z ∧ cdf μ q = cdf μ z} ×ˢ Set.univ) := fun p ⟨hgt, hT⟩ ↦ by
          by_cases hθ : p.2 ∈ Set.Ioo (0 : ℝ) 1
          · have hu_le := (μ.le_cdf_quantile hu1).trans (cdf_le_measureReal_Iio_of_lt μ hgt)
            have hcdf_eq := eq_cdf_of_realDistributionalTransform_le μ hθ.1 hu_le hT
            exact Or.inr ⟨⟨hgt, le_antisymm (monotone_cdf μ hgt.le)
              (hcdf_eq ▸ μ.le_cdf_quantile hu1)⟩, trivial⟩
          · exact Or.inl hθ
        have hplat : ν ({z : ℝ | q < z ∧ cdf μ q = cdf μ z} ×ˢ Set.univ) = 0 := by
          rw [Measure.prod_prod, Measure.measure_plateau_eq_zero, zero_mul]
        exact measure_mono_null hsub (measure_union_null (ae_iff.mp haeθ) hplat)
      have hae_notgt : ∀ᵐ p ∂ν, ¬ (q < p.1 ∧ realDistributionalTransform μ p.1 p.2 ≤ u) :=
        ae_iff.mpr (by simpa using hgt_null)
      have hdecomp : ({p : ℝ × ℝ | realDistributionalTransform μ p.1 p.2 ≤ u} : Set (ℝ × ℝ)) =ᵐ[ν]
          (Set.Iio q ×ˢ Set.univ) ∪
            {p : ℝ × ℝ | p.1 = q ∧ realDistributionalTransform μ q p.2 ≤ u} := by
        filter_upwards [haeθ, hae_notgt] with p hθ hnotgt
        refine ⟨fun hT ↦ ?_, fun h ↦ ?_⟩
        · rcases lt_trichotomy p.1 q with hlt | heq | hgt
          · exact Or.inl ⟨hlt, trivial⟩
          · exact Or.inr ⟨heq, heq ▸ hT⟩
          · exact absurd ⟨hgt, hT⟩ hnotgt
        · rcases h with ⟨hlt, _⟩ | ⟨heq, hT⟩
          · exact (realDistributionalTransform_le_cdf μ p.1 hθ.2.le).trans
              ((μ.lt_quantile_iff hu0 hu1).mp hlt).le
          · exact heq.symm ▸ hT
      have hdisj : Disjoint (Set.Iio q ×ˢ (Set.univ : Set ℝ))
          {p : ℝ × ℝ | p.1 = q ∧ realDistributionalTransform μ q p.2 ≤ u} :=
        disjoint_left.mpr fun _ hlt heq ↦ ne_of_lt hlt.1 heq.1
      have hmeas_eqT :
          MeasurableSet {p : ℝ × ℝ | p.1 = q ∧ realDistributionalTransform μ q p.2 ≤ u} :=
        (measurableSet_eq_fun measurable_fst measurable_const).inter
          (measurableSet_le ((measurable_realDistributionalTransform μ).comp
            (measurable_const.prodMk measurable_snd)) measurable_const)
      have hleft : ν.real (Set.Iio q ×ˢ Set.univ) = μ.real (Set.Iio q) := by
        rw [measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]
      rw [measureReal_congr hdecomp, measureReal_union hdisj hmeas_eqT, hleft]
      have hIio_le : μ.real (Set.Iio q) ≤ u := μ.measureReal_Iio_quantile_le hu0
      have hu_le_cdf : (u : ℝ) ≤ μ.real (Set.Iio q) + μ.real {q} := by
        rw [measureReal_Iio_add_singleton, ← cdf_eq_real]; exact μ.le_cdf_quantile hu1
      rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := {q})) with hsing0 | hsing_pos
      · have hle_sing : ν.real {p : ℝ × ℝ | p.1 = q ∧ realDistributionalTransform μ q p.2 ≤ u} ≤
            ν.real ({q} ×ˢ Set.univ) := measureReal_mono fun _ h ↦ ⟨h.1, trivial⟩
        have hsing_prod : ν.real ({q} ×ˢ Set.univ) = 0 := by
          rw [measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def,
            ← hsing0]
        linarith [measureReal_nonneg (μ := ν)
          (s := {p : ℝ × ℝ | p.1 = q ∧ realDistributionalTransform μ q p.2 ≤ u})]
      · let r : ℝ := ((u : ℝ) - μ.real (Set.Iio q)) / μ.real {q}
        have hr_mem : r ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (sub_nonneg.mpr hIio_le) hsing_pos.le,
            (div_le_one hsing_pos).mpr (by linarith)⟩
        have hset_eq : {p : ℝ × ℝ | p.1 = q ∧ realDistributionalTransform μ q p.2 ≤ u} =
            ({q} : Set ℝ) ×ˢ Set.Iic r := by
          ext p
          simp only [Set.mem_ofPred_eq, mem_prod, mem_singleton_iff, mem_Iic,
            realDistributionalTransform_def, r, and_congr_right_iff]
          intro _; rw [le_div_iff₀ hsing_pos]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
        have hatom : ν.real (({q} : Set ℝ) ×ˢ Set.Iic r) = (u : ℝ) - μ.real (Set.Iio q) := by
          rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
            ← measureReal_def, measureReal_Iic_unitUniformMeasure_of_mem_Icc hr_mem]
          exact mul_div_cancel₀ _ hsing_pos.ne'
        rw [hset_eq, hatom]; ring

/-- **Law form of real-line distributional transform uniformity**: pushing `μ.prod
unitUniformMeasure` forward along `realDistributionalTransform μ` yields `unitUniformMeasure`. -/
theorem map_realDistributionalTransform_eq_unitUniformMeasure (μ : Measure ℝ)
    [IsProbabilityMeasure μ] :
    (μ.prod unitUniformMeasure).map (fun p : ℝ × ℝ ↦ realDistributionalTransform μ p.1 p.2) =
      unitUniformMeasure := by
  let ν := μ.prod unitUniformMeasure
  have hmeas := measurable_realDistributionalTransform μ
  have : IsProbabilityMeasure (ν.map (fun p : ℝ × ℝ ↦ realDistributionalTransform μ p.1 p.2)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  have hae : ∀ᵐ p ∂ν, realDistributionalTransform μ p.1 p.2 ∈ Set.Icc (0 : ℝ) 1 :=
    (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      ae_mem_Ioo_unitUniformMeasure).mono fun p hp ↦
        realDistributionalTransform_mem_Icc μ p.1 ⟨hp.1.le, hp.2.le⟩
  refine Measure.ext_of_Iic _ _ fun v ↦ ?_
  rw [← ofReal_measureReal, ← ofReal_measureReal]; congr 1
  rw [map_measureReal_apply hmeas measurableSet_Iic, measureReal_Iic_unitUniformMeasure]
  rcases lt_or_ge v 0 with hv0 | hv0
  · rw [min_eq_left (hv0.le.trans zero_le_one), max_eq_left hv0.le]
    have hemp : ((fun p : ℝ × ℝ ↦ realDistributionalTransform μ p.1 p.2) ⁻¹' Set.Iic v :
        Set (ℝ × ℝ)) =ᵐ[ν] ∅ :=
      hae.mono fun _ hp ↦ ⟨fun hle ↦ (hv0.trans_le hp.1).not_ge hle, False.elim⟩
    rw [measureReal_congr hemp, measureReal_empty]
  · rcases le_or_gt v 1 with hv1 | hv1
    · rw [min_eq_left hv1, max_eq_right hv0]
      exact measureReal_realDistributionalTransform_le μ ⟨v, hv0, hv1⟩
    · rw [min_eq_right hv1.le, max_eq_right zero_le_one]
      have huniv : ((fun p : ℝ × ℝ ↦ realDistributionalTransform μ p.1 p.2) ⁻¹' Set.Iic v :
          Set (ℝ × ℝ)) =ᵐ[ν] Set.univ :=
        hae.mono fun _ hp ↦ ⟨fun _ ↦ trivial, fun _ ↦ hp.2.trans hv1.le⟩
      rw [measureReal_congr huniv, probReal_univ]

/-- **Plateau-null sublevel identity**: for any probability measure `μ` on `ℝ` and every `x : ℝ`,
the sublevel event `{p | realDistributionalTransform μ p.1 p.2 ≤ cdf μ x}` agrees
`(μ.prod unitUniformMeasure)`-almost everywhere with `{p | p.1 ≤ x}`. -/
theorem realDistributionalTransform_le_cdf_ae_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (x : ℝ) :
    {p : ℝ × ℝ | realDistributionalTransform μ p.1 p.2 ≤ cdf μ x} =ᵐ[μ.prod unitUniformMeasure]
      {p : ℝ × ℝ | p.1 ≤ x} := by
  have haeθ : ∀ᵐ p ∂(μ.prod unitUniformMeasure), p.2 ∈ Set.Ioo (0 : ℝ) 1 :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd ae_mem_Ioo_unitUniformMeasure
  have hae_plat : ∀ᵐ p ∂(μ.prod unitUniformMeasure), ¬ (x < p.1 ∧ cdf μ x = cdf μ p.1) :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (μ.ae_not_of_lt_of_cdf_eq x)
  filter_upwards [haeθ, hae_plat] with p hθ hnoplat
  refine ⟨fun hT ↦ ?_, fun hle ↦
    (realDistributionalTransform_le_cdf μ p.1 hθ.2.le).trans (monotone_cdf μ hle)⟩
  by_contra hnot; push Not at hnot
  exact hnoplat ⟨hnot, (eq_cdf_of_realDistributionalTransform_le μ hθ.1
    (cdf_le_measureReal_Iio_of_lt μ hnot) hT).symm⟩

/-- Predicate asserting that a bivariate copula `C` is a **Sklar copula** for a measure `π` on
`ℝ × ℝ`: `jointCdf π x y = C (cdfUnit π.fst x) (cdfUnit π.snd y)` for all `x, y : ℝ`. -/
def IsSklarCopula (C : Copula) (π : Measure (ℝ × ℝ)) : Prop :=
  ∀ x y : ℝ, jointCdf π x y = C (cdfUnit π.fst x) (cdfUnit π.snd y)

/-- Definitional unfolding of `ProbabilityTheory.IsSklarCopula`. -/
theorem isSklarCopula_def (C : Copula) (π : Measure (ℝ × ℝ)) :
    IsSklarCopula C π ↔ ∀ x y : ℝ, jointCdf π x y = C (cdfUnit π.fst x) (cdfUnit π.snd y) :=
  Iff.rfl

@[simp, grind =]
theorem isSklarCopula_iff {C : Copula} {π : Measure (ℝ × ℝ)} :
    IsSklarCopula C π ↔ ∀ x y : ℝ, jointCdf π x y = C (cdfUnit π.fst x) (cdfUnit π.snd y) :=
  Iff.rfl

private lemma map_prod_fst_fst (π : Measure (ℝ × ℝ)) :
    (π.prod (unitUniformMeasure.prod unitUniformMeasure)).map (Prod.map Prod.fst Prod.fst) =
      π.fst.prod unitUniformMeasure := by
  rw [← Measure.map_prod_map π (unitUniformMeasure.prod unitUniformMeasure) measurable_fst
    measurable_fst, ← Measure.fst, ← Measure.fst, Measure.fst_prod]

private lemma map_prod_snd_snd (π : Measure (ℝ × ℝ)) :
    (π.prod (unitUniformMeasure.prod unitUniformMeasure)).map (Prod.map Prod.snd Prod.snd) =
      π.snd.prod unitUniformMeasure := by
  rw [← Measure.map_prod_map π (unitUniformMeasure.prod unitUniformMeasure) measurable_snd
    measurable_snd, ← Measure.snd, ← Measure.snd, Measure.snd_prod]

private lemma generalSklar_sublevel_of_mp {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : Ω → ℝ × ℝ}
    (hmp : MeasurePreserving g ν (μ.prod unitUniformMeasure)) (u : unitInterval) :
    ν.real {p | realDistributionalTransform μ (g p).1 (g p).2 ≤ (u : ℝ)} = u := by
  have hmeas_set : MeasurableSet {q : ℝ × ℝ | realDistributionalTransform μ q.1 q.2 ≤ (u : ℝ)} :=
    measurableSet_le (measurable_realDistributionalTransform μ) measurable_const
  change ν.real (g ⁻¹' {q : ℝ × ℝ | realDistributionalTransform μ q.1 q.2 ≤ (u : ℝ)}) = u
  rw [← map_measureReal_apply hmp.measurable hmeas_set, hmp.map_eq,
    measureReal_realDistributionalTransform_le]

private lemma ae_le_of_measureReal_eq_one {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {f : Ω → ℝ} {c : ℝ} (hf : Measurable f)
    (h1 : ν.real {p | f p ≤ c} = 1) : ∀ᵐ p ∂ν, f p ≤ c := by
  refine ae_iff.mpr ?_
  rw [← ofReal_measureReal, show {p : Ω | ¬ f p ≤ c} = {p | f p ≤ c}ᶜ from rfl,
    probReal_compl_eq_one_sub (measurableSet_le hf measurable_const), h1, sub_self,
    ENNReal.ofReal_zero]

/-- **Rüschendorf's general Sklar copula** associated with an arbitrary bivariate probability
measure `π` on `ℝ × ℝ`, defined as the joint sublevel distribution of the independent randomized
distributional transforms of `π.fst` and `π.snd` under
`π.prod (unitUniformMeasure.prod unitUniformMeasure)`. -/
def generalSklarCopula (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π] : Copula where
  toFun u v :=
    (π.prod (unitUniformMeasure.prod unitUniformMeasure)).real
      {p : (ℝ × ℝ) × (ℝ × ℝ) |
        realDistributionalTransform π.fst p.1.1 p.2.1 ≤ (u : ℝ) ∧
        realDistributionalTransform π.snd p.1.2 p.2.2 ≤ (v : ℝ)}
  zero_right' u := by
    have hmp : MeasurePreserving (Prod.map Prod.snd Prod.snd)
        (π.prod (unitUniformMeasure.prod unitUniformMeasure)) (π.snd.prod unitUniformMeasure) :=
      ⟨measurable_snd.prodMap measurable_snd, map_prod_snd_snd π⟩
    refine le_antisymm ?_ measureReal_nonneg
    calc (π.prod (unitUniformMeasure.prod unitUniformMeasure)).real
          {p | realDistributionalTransform π.fst p.1.1 p.2.1 ≤ (u : ℝ) ∧
            realDistributionalTransform π.snd p.1.2 p.2.2 ≤ (0 : unitInterval)}
        ≤ (π.prod (unitUniformMeasure.prod unitUniformMeasure)).real
            {p | realDistributionalTransform π.snd p.1.2 p.2.2 ≤ (0 : unitInterval)} :=
          measureReal_mono fun _ h ↦ h.2
      _ = 0 := generalSklar_sublevel_of_mp hmp 0
  zero_left' v := by
    have hmp : MeasurePreserving (Prod.map Prod.fst Prod.fst)
        (π.prod (unitUniformMeasure.prod unitUniformMeasure)) (π.fst.prod unitUniformMeasure) :=
      ⟨measurable_fst.prodMap measurable_fst, map_prod_fst_fst π⟩
    refine le_antisymm ?_ measureReal_nonneg
    calc (π.prod (unitUniformMeasure.prod unitUniformMeasure)).real
          {p | realDistributionalTransform π.fst p.1.1 p.2.1 ≤ (0 : unitInterval) ∧
            realDistributionalTransform π.snd p.1.2 p.2.2 ≤ (v : ℝ)}
        ≤ (π.prod (unitUniformMeasure.prod unitUniformMeasure)).real
            {p | realDistributionalTransform π.fst p.1.1 p.2.1 ≤ (0 : unitInterval)} :=
          measureReal_mono fun _ h ↦ h.1
      _ = 0 := generalSklar_sublevel_of_mp hmp 0
  one_right' u := by
    let ν := π.prod (unitUniformMeasure.prod unitUniformMeasure)
    have hmp₁ : MeasurePreserving (Prod.map Prod.fst Prod.fst) ν (π.fst.prod unitUniformMeasure) :=
      ⟨measurable_fst.prodMap measurable_fst, map_prod_fst_fst π⟩
    have hmp₂ : MeasurePreserving (Prod.map Prod.snd Prod.snd) ν (π.snd.prod unitUniformMeasure) :=
      ⟨measurable_snd.prodMap measurable_snd, map_prod_snd_snd π⟩
    have hae₂ := ae_le_of_measureReal_eq_one
      ((measurable_realDistributionalTransform π.snd).comp hmp₂.measurable)
      (generalSklar_sublevel_of_mp hmp₂ 1)
    have hae : ({p : (ℝ × ℝ) × (ℝ × ℝ) |
          realDistributionalTransform π.fst p.1.1 p.2.1 ≤ (u : ℝ) ∧
          realDistributionalTransform π.snd p.1.2 p.2.2 ≤ (1 : unitInterval)} : Set _) =ᵐ[ν]
        {p | realDistributionalTransform π.fst p.1.1 p.2.1 ≤ (u : ℝ)} :=
      hae₂.mono fun _ hp ↦ ⟨And.left, fun h1 ↦ ⟨h1, hp⟩⟩
    rw [measureReal_congr hae]; exact generalSklar_sublevel_of_mp hmp₁ u
  one_left' v := by
    let ν := π.prod (unitUniformMeasure.prod unitUniformMeasure)
    have hmp₁ : MeasurePreserving (Prod.map Prod.fst Prod.fst) ν (π.fst.prod unitUniformMeasure) :=
      ⟨measurable_fst.prodMap measurable_fst, map_prod_fst_fst π⟩
    have hmp₂ : MeasurePreserving (Prod.map Prod.snd Prod.snd) ν (π.snd.prod unitUniformMeasure) :=
      ⟨measurable_snd.prodMap measurable_snd, map_prod_snd_snd π⟩
    have hae₁ := ae_le_of_measureReal_eq_one
      ((measurable_realDistributionalTransform π.fst).comp hmp₁.measurable)
      (generalSklar_sublevel_of_mp hmp₁ 1)
    have hae : ({p : (ℝ × ℝ) × (ℝ × ℝ) |
          realDistributionalTransform π.fst p.1.1 p.2.1 ≤ (1 : unitInterval) ∧
          realDistributionalTransform π.snd p.1.2 p.2.2 ≤ (v : ℝ)} : Set _) =ᵐ[ν]
        {p | realDistributionalTransform π.snd p.1.2 p.2.2 ≤ (v : ℝ)} :=
      hae₁.mono fun _ hp ↦ ⟨And.right, fun h2 ↦ ⟨hp, h2⟩⟩
    rw [measureReal_congr hae]; exact generalSklar_sublevel_of_mp hmp₂ v
  rectVol_nonneg' u₁ u₂ v₁ v₂ hu hv := by
    let ν := π.prod (unitUniformMeasure.prod unitUniformMeasure)
    let Φ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ := fun p ↦
      (realDistributionalTransform π.fst p.1.1 p.2.1,
       realDistributionalTransform π.snd p.1.2 p.2.2)
    have hΦ : Measurable Φ :=
      ((measurable_realDistributionalTransform π.fst).comp
        (measurable_fst.prodMap measurable_fst)).prodMk
      ((measurable_realDistributionalTransform π.snd).comp
        (measurable_snd.prodMap measurable_snd))
    have : IsProbabilityMeasure (ν.map Φ) :=
      (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).mpr inferInstance
    have heq (u v : unitInterval) :
        ν.real {p | realDistributionalTransform π.fst p.1.1 p.2.1 ≤ (u : ℝ) ∧
          realDistributionalTransform π.snd p.1.2 p.2.2 ≤ (v : ℝ)} = jointCdf (ν.map Φ) u v := by
      rw [jointCdf_def, map_measureReal_apply hΦ (measurableSet_Iic.prod measurableSet_Iic)]; rfl
    rw [heq, heq, heq, heq]
    exact jointCdf_rect_nonneg (ν.map Φ) hu hv

/-- Pointwise evaluation of `ProbabilityTheory.generalSklarCopula`. -/
@[simp, grind =]
theorem generalSklarCopula_apply (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    (u v : unitInterval) :
    generalSklarCopula π u v =
      (π.prod (unitUniformMeasure.prod unitUniformMeasure)).real
        {p : (ℝ × ℝ) × (ℝ × ℝ) |
          realDistributionalTransform π.fst p.1.1 p.2.1 ≤ (u : ℝ) ∧
          realDistributionalTransform π.snd p.1.2 p.2.2 ≤ (v : ℝ)} := by
  rw [← Copula.toFun_eq_coe]; rfl

/-- **General Sklar representation identity**: for *every* bivariate probability measure `π` on
`ℝ × ℝ` (with arbitrary marginals), `generalSklarCopula π` satisfies `IsSklarCopula _ π`. -/
theorem isSklarCopula_generalSklarCopula (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π] :
    IsSklarCopula (generalSklarCopula π) π := by
  intro x y
  let ν := π.prod (unitUniformMeasure.prod unitUniformMeasure)
  have hmp₁ : MeasurePreserving (Prod.map Prod.fst Prod.fst) ν (π.fst.prod unitUniformMeasure) :=
    ⟨measurable_fst.prodMap measurable_fst, map_prod_fst_fst π⟩
  have hmp₂ : MeasurePreserving (Prod.map Prod.snd Prod.snd) ν (π.snd.prod unitUniformMeasure) :=
    ⟨measurable_snd.prodMap measurable_snd, map_prod_snd_snd π⟩
  have hae₁ := hmp₁.quasiMeasurePreserving.preimage_ae_eq
    (realDistributionalTransform_le_cdf_ae_eq π.fst x)
  have hae₂ := hmp₂.quasiMeasurePreserving.preimage_ae_eq
    (realDistributionalTransform_le_cdf_ae_eq π.snd y)
  have hae : ({p : (ℝ × ℝ) × (ℝ × ℝ) |
        realDistributionalTransform π.fst p.1.1 p.2.1 ≤ cdf π.fst x ∧
        realDistributionalTransform π.snd p.1.2 p.2.2 ≤ cdf π.snd y} : Set _) =ᵐ[ν]
      (Set.Iic x ×ˢ Set.Iic y) ×ˢ Set.univ := by
    filter_upwards [hae₁, hae₂] with p hp₁ hp₂
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨hp₁.mp h1, hp₂.mp h2⟩, trivial⟩,
      fun ⟨⟨h1, h2⟩, _⟩ ↦ ⟨hp₁.mpr h1, hp₂.mpr h2⟩⟩
  rw [generalSklarCopula_apply, coe_cdfUnit, coe_cdfUnit, measureReal_congr hae,
    jointCdf_def, measureReal_def, measureReal_def, Measure.prod_prod, measure_univ, mul_one]

/-- **General Sklar's existence theorem**: every bivariate Borel probability measure `π` on `ℝ × ℝ`
admits a bivariate copula `C` such that `IsSklarCopula C π`. -/
theorem exists_isSklarCopula (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π] :
    ∃ C : Copula, IsSklarCopula C π :=
  ⟨generalSklarCopula π, isSklarCopula_generalSklarCopula π⟩

/-- Any two Sklar copulas of `π` agree on `Set.range (cdfUnit π.fst) ×ˢ Set.range (cdfUnit π.snd)`.
-/
theorem IsSklarCopula.eq_on_range_cdfUnit {C₁ C₂ : Copula} {π : Measure (ℝ × ℝ)}
    (h₁ : IsSklarCopula C₁ π) (h₂ : IsSklarCopula C₂ π) (x y : ℝ) :
    C₁ (cdfUnit π.fst x) (cdfUnit π.snd y) = C₂ (cdfUnit π.fst x) (cdfUnit π.snd y) :=
  (h₁ x y).symm.trans (h₂ x y)

/-- **Closure-of-range uniqueness in General Sklar's theorem**: any two Sklar copulas `C₁, C₂` of
`π` agree everywhere on `closure (Set.range (cdfUnit π.fst)) ×ˢ
closure (Set.range (cdfUnit π.snd))`. -/
theorem IsSklarCopula.eq_of_mem_closure_range {C₁ C₂ : Copula} {π : Measure (ℝ × ℝ)}
    (h₁ : IsSklarCopula C₁ π) (h₂ : IsSklarCopula C₂ π) {u v : unitInterval}
    (hu : u ∈ closure (Set.range (cdfUnit π.fst)))
    (hv : v ∈ closure (Set.range (cdfUnit π.snd))) :
    C₁ u v = C₂ u v := by
  have hmem : (u, v) ∈ closure (Set.range (cdfUnit π.fst) ×ˢ Set.range (cdfUnit π.snd)) := by
    rw [closure_prod_eq]; exact ⟨hu, hv⟩
  refine closure_minimal ?_ (isClosed_eq C₁.continuous_uncurry C₂.continuous_uncurry) hmem
  rintro ⟨_, _⟩ ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩; exact h₁.eq_on_range_cdfUnit h₂ x y

/-- When both marginals of `π` are atomless, `IsSklarCopula C π` holds iff `C = sklarCopula π`. -/
theorem isSklarCopula_iff_eq_sklarCopula {C : Copula} (π : Measure (ℝ × ℝ))
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    IsSklarCopula C π ↔ C = sklarCopula π :=
  ⟨fun h ↦ eq_sklarCopula_of_jointCdf_eq π h, fun h ↦ h ▸ jointCdf_eq_sklarCopula π⟩

/-- For atomless marginals, `generalSklarCopula π` coincides with `sklarCopula π`. -/
@[simp]
theorem generalSklarCopula_eq_sklarCopula (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    generalSklarCopula π = sklarCopula π :=
  (isSklarCopula_iff_eq_sklarCopula π).mp (isSklarCopula_generalSklarCopula π)

end GeneralSklar

/-! ### 3. Binary Ordinal-Sum Copulas and Discrete Sklar Non-Uniqueness -/

section OrdinalSumAndNonUniqueness

private def ordinalScaleLower (a u : unitInterval) : unitInterval :=
  if (a : ℝ) = 0 then 0 else Set.projIcc 0 1 zero_le_one ((u : ℝ) / a)

private def ordinalScaleUpper (a u : unitInterval) : unitInterval :=
  if (a : ℝ) = 1 then 0 else Set.projIcc 0 1 zero_le_one (((u : ℝ) - a) / (1 - a))

private lemma monotone_ordinalScaleLower (a : unitInterval) : Monotone (ordinalScaleLower a) :=
  fun _ _ hu ↦ by
    dsimp only [ordinalScaleLower]; split_ifs
    · exact le_rfl
    · exact Set.monotone_projIcc zero_le_one
        (div_le_div_of_nonneg_right hu (unitInterval.nonneg a))

private lemma monotone_ordinalScaleUpper (a : unitInterval) : Monotone (ordinalScaleUpper a) :=
  fun _ _ hu ↦ by
    dsimp only [ordinalScaleUpper]; split_ifs
    · exact le_rfl
    · exact Set.monotone_projIcc zero_le_one
        (div_le_div_of_nonneg_right (sub_le_sub_right (Subtype.coe_le_coe.mpr hu) _)
          (unitInterval.one_sub_nonneg a))

private lemma ordinalScaleLower_zero (a : unitInterval) : ordinalScaleLower a 0 = 0 := by
  dsimp only [ordinalScaleLower]; split_ifs <;> simp

private lemma ordinalScaleUpper_zero (a : unitInterval) : ordinalScaleUpper a 0 = 0 := by
  dsimp only [ordinalScaleUpper]; split_ifs
  · rfl
  · exact Set.projIcc_of_le_left zero_le_one
      (div_nonpos_of_nonpos_of_nonneg (by simp [unitInterval.nonneg a])
        (unitInterval.one_sub_nonneg a))

private lemma ordinalScaleLower_of_le {a u : unitInterval} (hu : u ≤ a) (ha : 0 < (a : ℝ)) :
    ordinalScaleLower a u =
      ⟨(u : ℝ) / a, div_nonneg (unitInterval.nonneg u) ha.le, (div_le_one ha).mpr hu⟩ := by
  simp only [ordinalScaleLower, ha.ne', ↓reduceIte]
  exact Set.projIcc_of_mem zero_le_one
    ⟨div_nonneg (unitInterval.nonneg u) ha.le, (div_le_one ha).mpr hu⟩

private lemma ordinalScaleLower_of_ge {a u : unitInterval} (hu : a ≤ u) (ha : 0 < (a : ℝ)) :
    ordinalScaleLower a u = 1 := by
  simp only [ordinalScaleLower, ha.ne', ↓reduceIte]
  exact Set.projIcc_of_right_le zero_le_one ((one_le_div ha).mpr hu)

private lemma ordinalScaleUpper_of_le {a u : unitInterval} (hu : u ≤ a) :
    ordinalScaleUpper a u = 0 := by
  dsimp only [ordinalScaleUpper]; split_ifs
  · rfl
  · exact Set.projIcc_of_le_left zero_le_one
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Subtype.coe_le_coe.mpr hu))
        (unitInterval.one_sub_nonneg a))

private lemma ordinalScaleUpper_of_ge {a u : unitInterval} (hu : a ≤ u) (ha : (a : ℝ) < 1) :
    ordinalScaleUpper a u =
      ⟨((u : ℝ) - a) / (1 - a),
        div_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hu)) (sub_nonneg.mpr ha.le),
        (div_le_one (sub_pos.mpr ha)).mpr (sub_le_sub_right (unitInterval.le_one u) _)⟩ := by
  simp only [ordinalScaleUpper, ha.ne, ↓reduceIte]
  exact Set.projIcc_of_mem zero_le_one
    ⟨div_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hu)) (sub_nonneg.mpr ha.le),
      (div_le_one (sub_pos.mpr ha)).mpr (sub_le_sub_right (unitInterval.le_one u) _)⟩

private lemma ordinalScaleUpper_one {a : unitInterval} (ha : (a : ℝ) < 1) :
    ordinalScaleUpper a 1 = 1 := by
  simp only [ordinalScaleUpper, ha.ne, ↓reduceIte, Icc.coe_one, div_self (sub_ne_zero.mpr ha.ne')]
  exact Set.projIcc_of_right_le zero_le_one le_rfl

private lemma ordinalScale_one_right_aux (a u : unitInterval) (C₁ C₂ : Copula) :
    (a : ℝ) * C₁ (ordinalScaleLower a u) (ordinalScaleLower a 1) +
      (1 - (a : ℝ)) * C₂ (ordinalScaleUpper a u) (ordinalScaleUpper a 1) = u := by
  rcases eq_or_lt_of_le (unitInterval.nonneg a) with ha0 | ha0
  · have ha_eq : a = 0 := Subtype.ext ha0.symm; subst ha_eq
    rw [ordinalScaleUpper_of_ge (unitInterval.nonneg' (t := u)) zero_lt_one,
      ordinalScaleUpper_one zero_lt_one]; simp [C₂.one_right]
  · rcases eq_or_lt_of_le (unitInterval.le_one a) with ha1 | ha1
    · have ha_eq : a = 1 := Subtype.ext ha1; subst ha_eq
      rw [ordinalScaleLower_of_le (unitInterval.le_one' (t := u)) zero_lt_one,
        ordinalScaleLower_of_ge le_rfl zero_lt_one]; simp [C₁.one_right]
    · rw [ordinalScaleLower_of_ge (unitInterval.le_one' (t := a)) ha0,
        ordinalScaleUpper_one ha1, C₁.one_right, C₂.one_right]
      rcases le_total u a with hua | hau
      · rw [ordinalScaleLower_of_le hua ha0, ordinalScaleUpper_of_le hua]
        simp [mul_div_cancel₀ _ ha0.ne']
      · rw [ordinalScaleLower_of_ge hau ha0, ordinalScaleUpper_of_ge hau ha1]
        simp only [Icc.coe_one, mul_one]; rw [mul_div_cancel₀ _ (sub_ne_zero.mpr ha1.ne')]; ring

namespace Copula

/-- The **binary ordinal-sum copula** `Copula.ordinalSumTwo a C₁ C₂` with split point
`a ∈ unitInterval`, pasting a scaled copy of `C₁` on `[0, a]²` and a scaled copy of `C₂` on
`[a, 1]²` while agreeing with `min(u, v)` off the two diagonal blocks (with `a = 0` returning `C₂`
and `a = 1` returning `C₁`). -/
def ordinalSumTwo (a : unitInterval) (C₁ C₂ : Copula) : Copula where
  toFun u v :=
    (a : ℝ) * C₁ (ordinalScaleLower a u) (ordinalScaleLower a v) +
      (1 - (a : ℝ)) * C₂ (ordinalScaleUpper a u) (ordinalScaleUpper a v)
  zero_right' u := by simp [ordinalScaleLower_zero, ordinalScaleUpper_zero]
  zero_left' v := by simp [ordinalScaleLower_zero, ordinalScaleUpper_zero]
  one_right' u := ordinalScale_one_right_aux a u C₁ C₂
  one_left' v := by simpa only [swap_apply] using ordinalScale_one_right_aux a v C₁.swap C₂.swap
  rectVol_nonneg' u₁ u₂ v₁ v₂ hu hv := by
    have h₁ := mul_nonneg (unitInterval.nonneg a)
      (C₁.rectVol_nonneg (monotone_ordinalScaleLower a hu) (monotone_ordinalScaleLower a hv))
    have h₂ := mul_nonneg (unitInterval.one_sub_nonneg a)
      (C₂.rectVol_nonneg (monotone_ordinalScaleUpper a hu) (monotone_ordinalScaleUpper a hv))
    rw [rectVol_def] at h₁ h₂; linarith

private lemma ordinalSumTwo_apply_raw (a : unitInterval) (C₁ C₂ : Copula) (u v : unitInterval) :
    ordinalSumTwo a C₁ C₂ u v =
      (a : ℝ) * C₁ (ordinalScaleLower a u) (ordinalScaleLower a v) +
        (1 - (a : ℝ)) * C₂ (ordinalScaleUpper a u) (ordinalScaleUpper a v) := by
  rw [← toFun_eq_coe]; rfl

/-- At split point `a = 0`, `Copula.ordinalSumTwo 0 C₁ C₂` reduces to `C₂`. -/
@[simp]
theorem ordinalSumTwo_zero (C₁ C₂ : Copula) : ordinalSumTwo 0 C₁ C₂ = C₂ := by
  ext u v
  rw [ordinalSumTwo_apply_raw, ordinalScaleUpper_of_ge (unitInterval.nonneg' (t := u)) zero_lt_one,
    ordinalScaleUpper_of_ge (unitInterval.nonneg' (t := v)) zero_lt_one]; simp

/-- At split point `a = 1`, `Copula.ordinalSumTwo 1 C₁ C₂` reduces to `C₁`. -/
@[simp]
theorem ordinalSumTwo_one (C₁ C₂ : Copula) : ordinalSumTwo 1 C₁ C₂ = C₁ := by
  ext u v
  rw [ordinalSumTwo_apply_raw, ordinalScaleLower_of_le (unitInterval.le_one' (t := u)) zero_lt_one,
    ordinalScaleLower_of_le (unitInterval.le_one' (t := v)) zero_lt_one]; simp

/-- Evaluation of `Copula.ordinalSumTwo a C₁ C₂` on `[0, a]²` when `0 < (a : ℝ)`. -/
theorem ordinalSumTwo_apply_of_le (a : unitInterval) (C₁ C₂ : Copula) {u v : unitInterval}
    (hu : u ≤ a) (hv : v ≤ a) (ha : 0 < (a : ℝ)) :
    ordinalSumTwo a C₁ C₂ u v =
      (a : ℝ) * C₁ ⟨(u : ℝ) / a, div_nonneg (unitInterval.nonneg u) ha.le, (div_le_one ha).mpr hu⟩
        ⟨(v : ℝ) / a, div_nonneg (unitInterval.nonneg v) ha.le, (div_le_one ha).mpr hv⟩ := by
  rw [ordinalSumTwo_apply_raw, ordinalScaleLower_of_le hu ha, ordinalScaleLower_of_le hv ha,
    ordinalScaleUpper_of_le hu, C₂.zero_left, mul_zero, add_zero]

/-- Evaluation of `Copula.ordinalSumTwo a C₁ C₂` on `[a, 1]²` when `(a : ℝ) < 1`. -/
theorem ordinalSumTwo_apply_of_ge (a : unitInterval) (C₁ C₂ : Copula) {u v : unitInterval}
    (hu : a ≤ u) (hv : a ≤ v) (ha : (a : ℝ) < 1) :
    ordinalSumTwo a C₁ C₂ u v =
      (a : ℝ) + (1 - (a : ℝ)) * C₂
        ⟨((u : ℝ) - a) / (1 - a),
          div_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hu)) (sub_nonneg.mpr ha.le),
          (div_le_one (sub_pos.mpr ha)).mpr (sub_le_sub_right (unitInterval.le_one u) _)⟩
        ⟨((v : ℝ) - a) / (1 - a),
          div_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hv)) (sub_nonneg.mpr ha.le),
          (div_le_one (sub_pos.mpr ha)).mpr (sub_le_sub_right (unitInterval.le_one v) _)⟩ := by
  rw [ordinalSumTwo_apply_raw, ordinalScaleUpper_of_ge hu ha, ordinalScaleUpper_of_ge hv ha]
  rcases eq_or_lt_of_le (unitInterval.nonneg a) with ha0 | ha0
  · simp [← ha0]
  · rw [ordinalScaleLower_of_ge hu ha0, ordinalScaleLower_of_ge hv ha0, C₁.one_one, mul_one]

/-- Off-diagonal evaluation of `Copula.ordinalSumTwo` when `u ≤ a` and `a ≤ v`. -/
theorem ordinalSumTwo_apply_of_le_of_ge (a : unitInterval) (C₁ C₂ : Copula) {u v : unitInterval}
    (hu : u ≤ a) (hv : a ≤ v) : ordinalSumTwo a C₁ C₂ u v = min (u : ℝ) v := by
  rw [min_eq_left (Subtype.coe_le_coe.mpr (hu.trans hv)), ordinalSumTwo_apply_raw,
    ordinalScaleUpper_of_le hu, C₂.zero_left, mul_zero, add_zero]
  rcases eq_or_lt_of_le (unitInterval.nonneg a) with ha0 | ha0
  · have hu0 : (u : ℝ) = 0 := le_antisymm ((Subtype.coe_le_coe.mpr hu).trans_eq ha0.symm)
      (unitInterval.nonneg u)
    rw [← ha0, zero_mul, hu0]
  · rw [ordinalScaleLower_of_le hu ha0, ordinalScaleLower_of_ge hv ha0, C₁.one_right]
    exact mul_div_cancel₀ _ ha0.ne'

/-- Coordinate transposition distributes over `Copula.ordinalSumTwo`. -/
@[simp]
theorem swap_ordinalSumTwo (a : unitInterval) (C₁ C₂ : Copula) :
    (ordinalSumTwo a C₁ C₂).swap = ordinalSumTwo a C₁.swap C₂.swap := by
  ext u v; simp only [swap_apply, ordinalSumTwo_apply_raw]

/-- Off-diagonal evaluation of `Copula.ordinalSumTwo` when `a ≤ u` and `v ≤ a`. -/
theorem ordinalSumTwo_apply_of_ge_of_le (a : unitInterval) (C₁ C₂ : Copula) {u v : unitInterval}
    (hu : a ≤ u) (hv : v ≤ a) : ordinalSumTwo a C₁ C₂ u v = min (u : ℝ) v := by
  rw [← swap_apply, swap_ordinalSumTwo, ordinalSumTwo_apply_of_le_of_ge a C₁.swap C₂.swap hv hu,
    min_comm]

/-- Every binary ordinal-sum copula fixes its diagonal split point. -/
@[simp]
theorem ordinalSumTwo_same_split (a : unitInterval) (C₁ C₂ : Copula) :
    ordinalSumTwo a C₁ C₂ a a = a := by
  rw [ordinalSumTwo_apply_of_le_of_ge a C₁ C₂ le_rfl le_rfl, min_self]

/-- Binary ordinal sums preserve symmetry of bivariate copulas. -/
theorem IsSymmetric.ordinalSumTwo {a : unitInterval} {C₁ C₂ : Copula}
    (h₁ : C₁.IsSymmetric) (h₂ : C₂.IsSymmetric) : (ordinalSumTwo a C₁ C₂).IsSymmetric := by
  rw [isSymmetric_iff_swap_eq, swap_ordinalSumTwo, h₁.swap_eq, h₂.swap_eq]

private lemma upperTailQuotient_ordinalSumTwo_eq {a : unitInterval} (C₁ C₂ : Copula)
    (ha : (a : ℝ) < 1) {u : ℝ} (hu : u ∈ Set.Ioo (a : ℝ) 1) :
    (ordinalSumTwo a C₁ C₂).upperTailQuotient u =
      C₂.upperTailQuotient ((u - (a : ℝ)) / (1 - (a : ℝ))) := by
  have h1a : 0 < 1 - (a : ℝ) := sub_pos.mpr ha
  have hu0 : 0 < u := (unitInterval.nonneg a).trans_lt hu.1
  have hw0 : 0 < (u - (a : ℝ)) / (1 - (a : ℝ)) := div_pos (sub_pos.mpr hu.1) h1a
  have hw1 : (u - (a : ℝ)) / (1 - (a : ℝ)) < 1 :=
    (div_lt_one h1a).mpr (sub_lt_sub_right hu.2 _)
  let u' : unitInterval := ⟨u, hu0.le, hu.2.le⟩
  let w' : unitInterval := ⟨(u - (a : ℝ)) / (1 - (a : ℝ)), hw0.le, hw1.le⟩
  have hau' : a ≤ u' := Subtype.coe_le_coe.mp hu.1.le
  rw [(ordinalSumTwo a C₁ C₂).upperTailQuotient_of_mem_Ioo ⟨hu0, hu.2⟩,
    C₂.upperTailQuotient_of_mem_Ioo ⟨hw0, hw1⟩,
    ordinalSumTwo_apply_of_ge a C₁ C₂ hau' hau' ha]
  have hne_u : 1 - u ≠ 0 := (sub_pos.mpr hu.2).ne'
  have hne_w : 1 - (u - (a : ℝ)) / (1 - (a : ℝ)) ≠ 0 := (sub_pos.mpr hw1).ne'
  change (1 - 2 * u + ((a : ℝ) + (1 - (a : ℝ)) * C₂ w' w')) / (1 - u) =
    (1 - 2 * ((u - (a : ℝ)) / (1 - (a : ℝ))) + C₂ w' w') /
      (1 - (u - (a : ℝ)) / (1 - (a : ℝ)))
  field_simp [h1a.ne', hne_u, hne_w]; ring

/-- **Upper tail-dependence transfer for binary ordinal sums**: whenever `(a : ℝ) < 1`,
`Copula.ordinalSumTwo a C₁ C₂` has upper tail-dependence coefficient `c` iff `C₂` does. -/
theorem hasUpperTailDep_ordinalSumTwo {a : unitInterval} {C₁ C₂ : Copula} {c : ℝ}
    (ha : (a : ℝ) < 1) :
    (ordinalSumTwo a C₁ C₂).HasUpperTailDep c ↔ C₂.HasUpperTailDep c := by
  have h1a : 0 < 1 - (a : ℝ) := sub_pos.mpr ha
  rw [hasUpperTailDep_iff_nhdsLT, hasUpperTailDep_iff_nhdsLT]
  let g : ℝ → ℝ := fun u ↦ (u - (a : ℝ)) / (1 - (a : ℝ))
  let f : ℝ → ℝ := fun w ↦ (a : ℝ) + (1 - (a : ℝ)) * w
  have hg_cont : Continuous g := (continuous_id.sub continuous_const).div_const _
  have hf_cont : Continuous f := continuous_const.add (continuous_const.mul continuous_id)
  have hg1 : g 1 = 1 := div_self h1a.ne'
  have hf1 : f 1 = 1 := by simp [f]
  have hg_lim : Tendsto g (𝓝[<] 1) (𝓝 1) := by
    simpa only [hg1] using (hg_cont.tendsto 1).mono_left nhdsWithin_le_nhds
  have hf_lim : Tendsto f (𝓝[<] 1) (𝓝 1) := by
    simpa only [hf1] using (hf_cont.tendsto 1).mono_left nhdsWithin_le_nhds
  have hg_tend : Tendsto g (𝓝[<] 1) (𝓝[<] 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within g hg_lim
      (Filter.eventually_of_mem self_mem_nhdsWithin fun u (hu : u < 1) ↦
        (div_lt_one h1a).mpr (sub_lt_sub_right hu _))
  have hf_tend : Tendsto f (𝓝[<] 1) (𝓝[<] 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within f hf_lim
      (Filter.eventually_of_mem self_mem_nhdsWithin fun w (hw : w < 1) ↦
        mem_Iio.mpr (by dsimp only [f]; nlinarith [hw, h1a]))
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine (h.comp hf_tend).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with w hw
    have hfw : f w ∈ Set.Ioo (a : ℝ) 1 :=
      ⟨by dsimp [f]; nlinarith [hw.1, h1a], by dsimp [f]; nlinarith [hw.2, h1a]⟩
    have hgfw : (f w - (a : ℝ)) / (1 - (a : ℝ)) = w := by dsimp [f]; field_simp [h1a.ne']; ring
    rw [Function.comp_apply, upperTailQuotient_ordinalSumTwo_eq C₁ C₂ ha hfw, hgfw]
  · refine (h.comp hg_tend).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT ha] with u hu
    exact (upperTailQuotient_ordinalSumTwo_eq C₁ C₂ ha hu).symm

end Copula

/-- Fair **Bernoulli(`1 / 2`) probability measure** `(1 / 2) • δ₀ + (1 / 2) • δ₁` on `ℝ`. -/
def bernoulliHalfMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)

/-- Definitional unfolding of `ProbabilityTheory.bernoulliHalfMeasure`. -/
theorem bernoulliHalfMeasure_def :
    bernoulliHalfMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) := (rfl)

/-- `bernoulliHalfMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureBernoulliHalfMeasure :
    IsProbabilityMeasure bernoulliHalfMeasure where
  measure_univ := by
    simp only [bernoulliHalfMeasure_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1

/-- **Fair Bernoulli(`1 / 2`) diagonal coupling** on `ℝ × ℝ`, placing mass `1 / 2` at `(0, 0)` and
mass `1 / 2` at `(1, 1)`. -/
def bernoulliDiagCoupling : Measure (ℝ × ℝ) :=
  bernoulliHalfMeasure.map (fun x : ℝ ↦ (x, x))

/-- Definitional unfolding of `ProbabilityTheory.bernoulliDiagCoupling`. -/
theorem bernoulliDiagCoupling_def :
    bernoulliDiagCoupling =
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)).map
        (fun x : ℝ ↦ (x, x)) := (rfl)

/-- `bernoulliDiagCoupling` is a probability measure on `ℝ × ℝ`. -/
instance instIsProbabilityMeasureBernoulliDiagCoupling :
    IsProbabilityMeasure bernoulliDiagCoupling := by
  rw [bernoulliDiagCoupling]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_id.prodMk measurable_id).aemeasurable).mpr inferInstance

private lemma fst_bernoulliDiagCoupling : bernoulliDiagCoupling.fst = bernoulliHalfMeasure := by
  rw [Measure.fst, bernoulliDiagCoupling, Measure.map_map measurable_fst (by fun_prop)]
  exact Measure.map_id

private lemma snd_bernoulliDiagCoupling : bernoulliDiagCoupling.snd = bernoulliHalfMeasure := by
  rw [Measure.snd, bernoulliDiagCoupling, Measure.map_map measurable_snd (by fun_prop)]
  exact Measure.map_id

private lemma cdf_bernoulliHalfMeasure (x : ℝ) :
    cdf bernoulliHalfMeasure x = if x < 0 then 0 else if x < 1 then 1 / 2 else 1 := by
  rw [cdf_eq_real, measureReal_def, bernoulliHalfMeasure_def]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_apply, mem_Iic, Pi.one_apply,
    smul_eq_mul]
  rcases lt_or_ge x 0 with hx0 | hx0
  · simp [hx0, not_le.mpr hx0, show ¬ (1 : ℝ) ≤ x by linarith]
  · rcases lt_or_ge x 1 with hx1 | hx1
    · simp [not_lt.mpr hx0, hx0, hx1, not_le.mpr hx1]
    · simp [not_lt.mpr (zero_le_one.trans hx1), hx0, not_lt.mpr hx1, hx1,
        ENNReal.inv_two_add_inv_two]

/-- The first marginal CDF of `bernoulliDiagCoupling` at `0` equals `1 / 2`. -/
@[simp]
theorem cdf_fst_bernoulliDiagCoupling_zero : cdf bernoulliDiagCoupling.fst 0 = 1 / 2 := by
  rw [fst_bernoulliDiagCoupling, cdf_bernoulliHalfMeasure]; norm_num

private lemma jointCdf_bernoulliDiagCoupling (x y : ℝ) :
    jointCdf bernoulliDiagCoupling x y =
      min (cdf bernoulliHalfMeasure x) (cdf bernoulliHalfMeasure y) := by
  have hmeas : Measurable (fun z : ℝ ↦ (z, z)) := measurable_id.prodMk measurable_id
  rw [jointCdf_def, bernoulliDiagCoupling,
    map_measureReal_apply hmeas (measurableSet_Iic.prod measurableSet_Iic)]
  have hpre : (fun z : ℝ ↦ (z, z)) ⁻¹' (Set.Iic x ×ˢ Set.Iic y) = Set.Iic (min x y) := by
    ext z; simp [le_min_iff]
  rw [hpre, ← cdf_eq_real]
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy, min_eq_left (monotone_cdf bernoulliHalfMeasure hxy)]
  · rw [min_eq_right hyx, min_eq_right (monotone_cdf bernoulliHalfMeasure hyx)]

private lemma isSklarCopula_bernoulliDiagCoupling_of_apply_half {C : Copula}
    (hC : C ⟨1 / 2, by norm_num, by norm_num⟩ ⟨1 / 2, by norm_num, by norm_num⟩ = 1 / 2) :
    IsSklarCopula C bernoulliDiagCoupling := by
  intro x y
  rw [jointCdf_bernoulliDiagCoupling, fst_bernoulliDiagCoupling, snd_bernoulliDiagCoupling]
  let h : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hunit (z : ℝ) :
      cdfUnit bernoulliHalfMeasure z = 0 ∨ cdfUnit bernoulliHalfMeasure z = h ∨
        cdfUnit bernoulliHalfMeasure z = 1 := by
    have hz := cdf_bernoulliHalfMeasure z; split_ifs at hz
    · exact Or.inl (Subtype.ext (by rw [coe_cdfUnit, Icc.coe_zero]; exact hz))
    · exact Or.inr (Or.inl (Subtype.ext (by rw [coe_cdfUnit]; exact hz)))
    · exact Or.inr (Or.inr (Subtype.ext (by rw [coe_cdfUnit, Icc.coe_one]; exact hz)))
  rw [← coe_cdfUnit, ← coe_cdfUnit]
  rcases hunit x with hx | hx | hx <;> rcases hunit y with hy | hy | hy <;> rw [hx, hy]
  · simp
  · simp [h]
  · simp
  · simp [h]
  · rw [hC]; norm_num [h]
  · rw [C.one_right]; norm_num [h]
  · simp
  · rw [C.one_left]; norm_num [h]
  · simp

/-- `Copula.frechetUpper` is a Sklar copula for `bernoulliDiagCoupling`. -/
theorem isSklarCopula_frechetUpper_bernoulliDiagCoupling :
    IsSklarCopula Copula.frechetUpper bernoulliDiagCoupling :=
  isSklarCopula_bernoulliDiagCoupling_of_apply_half (by simp)

/-- `Copula.ordinalSumTwo (1 / 2) Copula.frechetUpper Copula.indep` is a Sklar copula for
`bernoulliDiagCoupling`. -/
theorem isSklarCopula_ordinalSumTwo_bernoulliDiagCoupling :
    IsSklarCopula
      (Copula.ordinalSumTwo ⟨1 / 2, by norm_num, by norm_num⟩ Copula.frechetUpper Copula.indep)
      bernoulliDiagCoupling :=
  isSklarCopula_bernoulliDiagCoupling_of_apply_half (by simp)

/-- **Non-degenerate discrete Sklar non-uniqueness**: for the fair Bernoulli(`1 / 2`) diagonal
coupling `bernoulliDiagCoupling = ((1 / 2) • δ₀ + (1 / 2) • δ₁).map (fun x ↦ (x, x))` (a
probability measure with `cdf π.fst 0 = 1 / 2`), both `Copula.frechetUpper` and
`Copula.ordinalSumTwo (1 / 2) Copula.frechetUpper Copula.indep` are symmetric Sklar copulas of `π`,
with distinct upper tail-dependence coefficients `1` and `0`. -/
theorem bernoulliDiagCoupling_nonunique_sklar :
    let π := ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)).map (fun x : ℝ ↦ (x, x))
    let C₂ := Copula.ordinalSumTwo ⟨1 / 2, by norm_num, by norm_num⟩
      Copula.frechetUpper Copula.indep
    IsProbabilityMeasure π ∧ cdf π.fst 0 = 1 / 2 ∧
      Copula.frechetUpper.IsSymmetric ∧ C₂.IsSymmetric ∧
      IsSklarCopula Copula.frechetUpper π ∧ IsSklarCopula C₂ π ∧
      Copula.frechetUpper.HasUpperTailDep 1 ∧ C₂.HasUpperTailDep 0 ∧
      Copula.frechetUpper ≠ C₂ := by
  refine ⟨instIsProbabilityMeasureBernoulliDiagCoupling, cdf_fst_bernoulliDiagCoupling_zero,
    Copula.isSymmetric_frechetUpper,
    Copula.isSymmetric_frechetUpper.ordinalSumTwo Copula.isSymmetric_indep,
    isSklarCopula_frechetUpper_bernoulliDiagCoupling,
    isSklarCopula_ordinalSumTwo_bernoulliDiagCoupling,
    Copula.hasUpperTailDep_frechetUpper,
    (Copula.hasUpperTailDep_ordinalSumTwo (by norm_num)).mpr Copula.hasUpperTailDep_indep,
    fun heq ↦ ?_⟩
  have h0 : Copula.frechetUpper.HasUpperTailDep 0 :=
    heq ▸ (Copula.hasUpperTailDep_ordinalSumTwo (by norm_num)).mpr Copula.hasUpperTailDep_indep
  exact one_ne_zero (Copula.hasUpperTailDep_frechetUpper.unique h0)

/-- Existential summary of non-degenerate discrete Sklar non-uniqueness. -/
theorem exists_nonunique_isSklarCopula_bernoulli :
    ∃ (π : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure π) (C₁ C₂ : Copula),
      cdf π.fst 0 = 1 / 2 ∧ C₁ ≠ C₂ ∧ C₁.IsSymmetric ∧ C₂.IsSymmetric ∧
      IsSklarCopula C₁ π ∧ IsSklarCopula C₂ π ∧
      C₁.HasUpperTailDep 1 ∧ C₂.HasUpperTailDep 0 := by
  obtain ⟨hprob, hcdf, hs1, hs2, hsk1, hsk2, htd1, htd2, hne⟩ :=
    bernoulliDiagCoupling_nonunique_sklar
  exact ⟨bernoulliDiagCoupling, hprob, Copula.frechetUpper,
    Copula.ordinalSumTwo ⟨1 / 2, by norm_num, by norm_num⟩ Copula.frechetUpper Copula.indep,
    hcdf, hne, hs1, hs2, hsk1, hsk2, htd1, htd2⟩

end OrdinalSumAndNonUniqueness

end ProbabilityTheory

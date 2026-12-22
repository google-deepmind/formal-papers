module

public import PaperLib.Statistics.Dependence.Copula.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Basic

import TauCeti.MeasureTheory.Measure.Real
import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Bivariate CDFs, Quantile Couplings, and Sklar's Theorem

This module develops bivariate cumulative distribution and survival functions on `ℝ × ℝ`, monotone
and antithetic quantile couplings achieving the coupling Fréchet–Hoeffding bounds, density of
atomless CDF ranges in `unitInterval`, and Sklar's representation, uniqueness, and strict monotone
invariance theorem for bivariate probability measures with atomless marginals.

## Main declarations

* `ProbabilityTheory.cdfUnit`, `ProbabilityTheory.jointCdf`, `ProbabilityTheory.eq_of_jointCdf_eq`,
  `ProbabilityTheory.jointSurvival`, `ProbabilityTheory.jointSurvival_eq`: unit-interval CDF,
  bivariate CDF, measure uniqueness, bivariate survival function, and inclusion–exclusion identity.
* `MeasureTheory.Measure.antitheticCoupling`, `MeasureTheory.Measure.isCoupling_antitheticCoupling`,
  `ProbabilityTheory.frechetLower_le_jointCdf`, `ProbabilityTheory.jointCdf_le_frechetUpper`,
  `ProbabilityTheory.jointCdf_quantileCoupling`, `ProbabilityTheory.jointCdf_antitheticCoupling`:
  antithetic quantile coupling and exact attainment of coupling Fréchet–Hoeffding bounds.
* `ProbabilityTheory.dense_range_cdfUnit`, `ProbabilityTheory.sklarCopula`,
  `ProbabilityTheory.jointCdf_eq_sklarCopula`, `ProbabilityTheory.existsUnique_copula_jointCdf`,
  `ProbabilityTheory.sklarCopula_map_prodMap`: dense range of atomless CDFs and Sklar's
  representation, uniqueness, and strict monotone invariance for atomless marginals.

## References

* Suchandan Kayal, *Failure extropy, dynamic failure extropy and their weighted versions*,
  arXiv:2104.13705 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace ProbabilityTheory

/-! ### 1. Bivariate CDFs, Survival Functions, and Monotone/Antithetic Quantile Couplings -/

/-- The univariate cumulative distribution function `ProbabilityTheory.cdf μ x` bundled into
`unitInterval`. -/
def cdfUnit (μ : Measure ℝ) (x : ℝ) : unitInterval := ⟨cdf μ x, cdf_nonneg μ x, cdf_le_one μ x⟩

/-- Definitional unfolding of `ProbabilityTheory.cdfUnit`. -/
theorem cdfUnit_def (μ : Measure ℝ) (x : ℝ) :
    cdfUnit μ x = ⟨cdf μ x, cdf_nonneg μ x, cdf_le_one μ x⟩ := (rfl)

/-- Coercion of `cdfUnit μ x` to `ℝ` equals `cdf μ x`. -/
@[simp, grind =] theorem coe_cdfUnit (μ : Measure ℝ) (x : ℝ) : (cdfUnit μ x : ℝ) = cdf μ x := (rfl)

/-- Clamping `cdf μ x` into `unitInterval` recovers `cdfUnit μ x`. -/
@[simp] theorem projIcc_cdf (μ : Measure ℝ) (x : ℝ) :
    Set.projIcc 0 1 zero_le_one (cdf μ x) = cdfUnit μ x :=
  projIcc_of_mem zero_le_one ⟨cdf_nonneg μ x, cdf_le_one μ x⟩

/-- The **bivariate cumulative distribution function** `F_π(x, y) = π((-∞, x] × (-∞, y])` of a
measure `π` on `ℝ × ℝ`. -/
def jointCdf (π : Measure (ℝ × ℝ)) (x y : ℝ) : ℝ := π.real (Set.Iic x ×ˢ Set.Iic y)

/-- Definitional unfolding of `ProbabilityTheory.jointCdf`. -/
theorem jointCdf_def (π : Measure (ℝ × ℝ)) (x y : ℝ) :
    jointCdf π x y = π.real (Set.Iic x ×ˢ Set.Iic y) := (rfl)

/-- For a finite measure `π` on `ℝ × ℝ`, `ENNReal.ofReal (jointCdf π x y)` equals the measure of
the lower-left quadrant `Iic x ×ˢ Iic y`. -/
theorem ofReal_jointCdf (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π] (x y : ℝ) :
    ENNReal.ofReal (jointCdf π x y) = π (Set.Iic x ×ˢ Set.Iic y) := by
  rw [jointCdf_def, ofReal_measureReal]

/-- Nonnegativity of the bivariate cumulative distribution function. -/
theorem jointCdf_nonneg (π : Measure (ℝ × ℝ)) (x y : ℝ) : 0 ≤ jointCdf π x y := by
  rw [jointCdf_def]; exact measureReal_nonneg

/-- Upper bound `jointCdf π x y ≤ 1` for a probability measure `π` on `ℝ × ℝ`. -/
theorem jointCdf_le_one (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π] (x y : ℝ) :
    jointCdf π x y ≤ 1 := by rw [jointCdf_def]; exact measureReal_le_one

/-- Coordinatewise monotonicity of `jointCdf` for a finite measure `π`. -/
theorem jointCdf_mono (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π] {x₁ x₂ y₁ y₂ : ℝ}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) : jointCdf π x₁ y₁ ≤ jointCdf π x₂ y₂ := by
  rw [jointCdf_def, jointCdf_def]
  exact measureReal_mono (Set.prod_mono (Iic_subset_Iic.mpr hx) (Iic_subset_Iic.mpr hy))

/-- The bivariate CDF of a product probability measure `μ.prod ν` factors as `cdf μ x * cdf ν y`. -/
@[simp] theorem jointCdf_prod (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (x y : ℝ) : jointCdf (μ.prod ν) x y = cdf μ x * cdf ν y := by
  rw [jointCdf_def, cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def, measureReal_def,
    Measure.prod_prod, ENNReal.toReal_mul]

private lemma measureReal_rect_eq (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π]
    {A₁ A₂ Ad B₁ B₂ Bd : Set ℝ} (hAd : MeasurableSet Ad) (hB₁ : MeasurableSet B₁)
    (hB₂ : MeasurableSet B₂) (hBd : MeasurableSet Bd) (hA : A₂ = A₁ ∪ Ad) (hB : B₂ = B₁ ∪ Bd)
    (hdA : Disjoint A₁ Ad) (hdB : Disjoint B₁ Bd) :
    π.real (A₂ ×ˢ B₂) - π.real (A₂ ×ˢ B₁) - π.real (A₁ ×ˢ B₂) + π.real (A₁ ×ˢ B₁) =
      π.real (Ad ×ˢ Bd) := by
  have hm₁ := measureReal_union (μ := π) (s₁ := A₁ ×ˢ B₂) (s₂ := Ad ×ˢ B₂)
    (disjoint_left.mpr fun _ h1 h2 ↦ (disjoint_left.mp hdA h1.1) h2.1) (hAd.prod hB₂)
  have hm₂ := measureReal_union (μ := π) (s₁ := Ad ×ˢ B₁) (s₂ := Ad ×ˢ Bd)
    (disjoint_left.mpr fun _ h1 h2 ↦ (disjoint_left.mp hdB h1.2) h2.2) (hAd.prod hBd)
  have hm₃ := measureReal_union (μ := π) (s₁ := A₁ ×ˢ B₁) (s₂ := Ad ×ˢ B₁)
    (disjoint_left.mpr fun _ h1 h2 ↦ (disjoint_left.mp hdA h1.1) h2.1) (hAd.prod hB₁)
  rw [← Set.union_prod, ← hA] at hm₁ hm₃
  rw [← Set.prod_union, ← hB] at hm₂; linarith

/-- Two-increasingness of `jointCdf` for any finite measure `π` on `ℝ × ℝ`. -/
theorem jointCdf_rect_nonneg (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π] {x₁ x₂ y₁ y₂ : ℝ}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    0 ≤ jointCdf π x₂ y₂ - jointCdf π x₂ y₁ - jointCdf π x₁ y₂ + jointCdf π x₁ y₁ := by
  simp only [jointCdf_def]
  rw [measureReal_rect_eq π measurableSet_Ioc measurableSet_Iic measurableSet_Iic measurableSet_Ioc
    (Iic_union_Ioc_eq_Iic hx).symm (Iic_union_Ioc_eq_Iic hy).symm
    (disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.1.not_ge h₁)
    (disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.1.not_ge h₁)]
  exact measureReal_nonneg

/-- Downward sequential right-continuity of `jointCdf`: whenever `xₙ ↓ x₀` and `yₙ ↓ y₀`,
`jointCdf π (xₙ n) (yₙ n) → jointCdf π x₀ y₀`. -/
theorem tendsto_jointCdf_of_antitone (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π]
    {xₙ yₙ : ℕ → ℝ} {x₀ y₀ : ℝ} (hx_anti : Antitone xₙ) (hy_anti : Antitone yₙ)
    (hx_lim : Tendsto xₙ atTop (𝓝 x₀)) (hy_lim : Tendsto yₙ atTop (𝓝 y₀)) :
    Tendsto (fun n ↦ jointCdf π (xₙ n) (yₙ n)) atTop (𝓝 (jointCdf π x₀ y₀)) := by
  let S : ℕ → Set (ℝ × ℝ) := fun n ↦ Set.Iic (xₙ n) ×ˢ Set.Iic (yₙ n)
  have hS_meas : ∀ n, NullMeasurableSet (S n) π := fun _ ↦
    (measurableSet_Iic.prod measurableSet_Iic).nullMeasurableSet
  have hS_anti : Antitone S := fun _ _ hmn ↦
    Set.prod_mono (Iic_subset_Iic.mpr (hx_anti hmn)) (Iic_subset_Iic.mpr (hy_anti hmn))
  have hS_inter : (⋂ n, S n) = Set.Iic x₀ ×ˢ Set.Iic y₀ := by
    ext ⟨a, b⟩; simp only [mem_iInter, S, mem_prod, mem_Iic, forall_and]
    exact ⟨fun ⟨ha, hb⟩ ↦ ⟨ge_of_tendsto' hx_lim ha, ge_of_tendsto' hy_lim hb⟩,
      fun ⟨ha, hb⟩ ↦ ⟨fun n ↦ ha.trans (hx_anti.le_of_tendsto hx_lim n),
        fun n ↦ hb.trans (hy_anti.le_of_tendsto hy_lim n)⟩⟩
  have hmeas_lim := tendsto_measure_iInter_atTop hS_meas hS_anti ⟨0, measure_ne_top π _⟩
  rw [hS_inter] at hmeas_lim
  simpa only [Function.comp_def, jointCdf_def, measureReal_def, S] using
    (ENNReal.tendsto_toReal (measure_ne_top π _)).comp hmeas_lim

/-- **Bivariate CDF uniqueness**: two probability measures on `ℝ × ℝ` with equal bivariate CDFs are
equal. -/
theorem eq_of_jointCdf_eq {π₁ π₂ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    (h : ∀ x y, jointCdf π₁ x y = jointCdf π₂ x y) : π₁ = π₂ := by
  let C : Set (Set (ℝ × ℝ)) := Set.image2 (· ×ˢ ·) (Set.range Set.Iic) (Set.range Set.Iic)
  have hspan : IsCountablySpanning (Set.range (Set.Iic : ℝ → Set ℝ)) :=
    ⟨fun n : ℕ ↦ Set.Iic (n : ℝ), fun n ↦ ⟨n, rfl⟩, by ext x; simp [exists_nat_ge x]⟩
  have hR : (inferInstance : MeasurableSpace ℝ) =
      MeasurableSpace.generateFrom (Set.range Set.Iic) :=
    BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic (α := ℝ))
  refine ext_of_generate_finite C (generateFrom_eq_prod hR.symm hR.symm hspan hspan).symm
    (isPiSystem_Iic.prod isPiSystem_Iic) (fun s hs ↦ ?_) (by simp)
  rcases hs with ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
  rw [← ofReal_jointCdf π₁ x y, ← ofReal_jointCdf π₂ x y, h x y]

/-- The **bivariate survival function** `S_π(x, y) = π((x, ∞) × (y, ∞))` of a measure `π` on
`ℝ × ℝ`. -/
def jointSurvival (π : Measure (ℝ × ℝ)) (x y : ℝ) : ℝ := π.real (Set.Ioi x ×ˢ Set.Ioi y)

/-- Definitional unfolding of `ProbabilityTheory.jointSurvival`. -/
theorem jointSurvival_def (π : Measure (ℝ × ℝ)) (x y : ℝ) :
    jointSurvival π x y = π.real (Set.Ioi x ×ˢ Set.Ioi y) := (rfl)

/-- The bivariate survival function of a product probability measure `μ.prod ν` factors as
`(1 - cdf μ x) * (1 - cdf ν y)`. -/
@[simp]
theorem jointSurvival_prod (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (x y : ℝ) : jointSurvival (μ.prod ν) x y = (1 - cdf μ x) * (1 - cdf ν y) := by
  rw [jointSurvival_def, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def, Measure.measureReal_Ioi_eq_one_sub_cdf,
    Measure.measureReal_Ioi_eq_one_sub_cdf]

/-- **Bivariate survival inclusion–exclusion**:
`jointSurvival π x y = 1 - cdf π.fst x - cdf π.snd y + jointCdf π x y`. -/
theorem jointSurvival_eq (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π] (x y : ℝ) :
    jointSurvival π x y = 1 - cdf π.fst x - cdf π.snd y + jointCdf π x y := by
  let A : Set (ℝ × ℝ) := Set.Iic x ×ˢ Set.univ
  let B : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Iic y
  have hA : MeasurableSet A := measurableSet_Iic.prod MeasurableSet.univ
  have hB : MeasurableSet B := MeasurableSet.univ.prod measurableSet_Iic
  have hcompl : (A ∪ B)ᶜ = Set.Ioi x ×ˢ Set.Ioi y := by ext ⟨u, v⟩; simp [A, B]
  have hinter : A ∩ B = Set.Iic x ×ˢ Set.Iic y := by ext ⟨u, v⟩; simp [A, B]
  have hprobA : π.real A = cdf π.fst x := by
    rw [cdf_eq_real, Measure.fst, map_measureReal_apply measurable_fst measurableSet_Iic]
    simp [A, Set.prod_univ]
  have hprobB : π.real B = cdf π.snd y := by
    rw [cdf_eq_real, Measure.snd, map_measureReal_apply measurable_snd measurableSet_Iic]
    simp [B, Set.univ_prod]
  have hunion := measureReal_union_add_inter (μ := π) (s := A) hB
  rw [hinter] at hunion
  rw [jointSurvival_def, ← hcompl, probReal_compl_eq_one_sub (hA.union hB), jointCdf_def]
  linarith

end ProbabilityTheory

namespace MeasureTheory.Measure

/-- The **antithetic (countermonotone) quantile coupling** of two laws `μ` and `ν` on `ℝ`: the
pushforward of the uniform law on `(0, 1)` under `t ↦ (μ.quantile t, ν.quantile (1 - t))`. -/
def antitheticCoupling (μ ν : Measure ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Ioo (0 : ℝ) 1)).map fun t ↦ (μ.quantile t, ν.quantile (1 - t))

/-- Definitional unfolding of `MeasureTheory.Measure.antitheticCoupling`. -/
theorem antitheticCoupling_def (μ ν : Measure ℝ) : antitheticCoupling μ ν =
      (volume.restrict (Set.Ioo (0 : ℝ) 1)).map fun t ↦ (μ.quantile t, ν.quantile (1 - t)) := (rfl)

/-- The antithetic coupling of any two laws on `ℝ` is a probability measure. -/
instance isProbabilityMeasure_antitheticCoupling (μ ν : Measure ℝ) :
    IsProbabilityMeasure (μ.antitheticCoupling ν) := by
  have : IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  rw [antitheticCoupling_def]; infer_instance

private lemma map_one_sub_volume_Ioo :
    (volume.restrict (Set.Ioo (0 : ℝ) 1)).map (fun t : ℝ ↦ 1 - t) =
      volume.restrict (Set.Ioo (0 : ℝ) 1) := by
  ext s hs
  have hmeas : Measurable (fun t : ℝ ↦ 1 - t) := by fun_prop
  have hvol : volume.map (fun t : ℝ ↦ 1 - t) = volume := by
    have hfun : (fun t : ℝ ↦ 1 - t) = fun t ↦ (-1 : ℝ) * t + 1 := funext fun t ↦ by ring
    rw [hfun, TauCeti.map_volume_mul_add (by norm_num) 1]; simp
  have hpre : (fun t : ℝ ↦ 1 - t) ⁻¹' s ∩ Set.Ioo (0 : ℝ) 1 =
      (fun t : ℝ ↦ 1 - t) ⁻¹' (s ∩ Set.Ioo (0 : ℝ) 1) := by
    ext t; simp only [mem_inter_iff, mem_preimage, mem_Ioo, and_congr_right_iff]
    intro _; exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [map_apply hmeas hs, restrict_apply (hs.preimage hmeas), hpre,
    ← map_apply hmeas (hs.inter measurableSet_Ioo), hvol, restrict_apply hs]

/-- The antithetic quantile coupling is a genuine transport plan (`TauCeti.IsCoupling`) of `μ`
and `ν`. -/
theorem isCoupling_antitheticCoupling (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : TauCeti.IsCoupling (μ.antitheticCoupling ν) μ ν where
  fst_eq := by
    rw [Measure.fst, antitheticCoupling_def, Measure.map_map measurable_fst (by fun_prop)]
    exact μ.map_quantile_volume_Ioo
  snd_eq := by
    have hcomp : Prod.snd ∘ (fun t : ℝ ↦ (μ.quantile t, ν.quantile (1 - t))) =
        ν.quantile ∘ (fun t : ℝ ↦ 1 - t) := rfl
    rw [Measure.snd, antitheticCoupling_def, Measure.map_map measurable_snd (by fun_prop), hcomp,
      ← Measure.map_map (measurable_quantile ν) (by fun_prop), map_one_sub_volume_Ioo]
    exact ν.map_quantile_volume_Ioo

/-- Pushforward of an atomless real measure along a strictly monotone map has null singletons. -/
theorem nullSingletonClass_map_of_strictMono (μ : Measure ℝ) [NullSingletonClass μ] {φ : ℝ → ℝ}
    (hφ : StrictMono φ) : NullSingletonClass (μ.map φ) :=
  nullSingletonClass_map_of_injective hφ.monotone.measurable.aemeasurable hφ.injective

/-- First marginal of `μ.prod ν` inherits `NullSingletonClass`. -/
instance instNullSingletonClassFstProd (μ ν : Measure ℝ)
    [IsProbabilityMeasure ν] [NullSingletonClass μ] :
    NullSingletonClass (μ.prod ν).fst := by rw [Measure.fst_prod]; infer_instance

/-- Second marginal of `μ.prod ν` inherits `NullSingletonClass`. -/
instance instNullSingletonClassSndProd (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [SFinite ν] [NullSingletonClass ν] :
    NullSingletonClass (μ.prod ν).snd := by rw [Measure.snd_prod]; infer_instance

/-- First marginal of `μ.quantileCoupling ν` inherits `NullSingletonClass`. -/
instance instNullSingletonClassFstQuantileCoupling (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [NullSingletonClass μ] :
    NullSingletonClass (μ.quantileCoupling ν).fst := by
  rw [(μ.isCoupling_quantileCoupling ν).fst_eq]; infer_instance

/-- Second marginal of `μ.quantileCoupling ν` inherits `NullSingletonClass`. -/
instance instNullSingletonClassSndQuantileCoupling (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    NullSingletonClass (μ.quantileCoupling ν).snd := by
  rw [(μ.isCoupling_quantileCoupling ν).snd_eq]; infer_instance

/-- First marginal of `μ.antitheticCoupling ν` inherits `NullSingletonClass`. -/
instance instNullSingletonClassFstAntitheticCoupling (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [NullSingletonClass μ] :
    NullSingletonClass (μ.antitheticCoupling ν).fst := by
  rw [(μ.isCoupling_antitheticCoupling ν).fst_eq]; infer_instance

/-- Second marginal of `μ.antitheticCoupling ν` inherits `NullSingletonClass`. -/
instance instNullSingletonClassSndAntitheticCoupling (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    NullSingletonClass (μ.antitheticCoupling ν).snd := by
  rw [(μ.isCoupling_antitheticCoupling ν).snd_eq]; infer_instance

end MeasureTheory.Measure

namespace ProbabilityTheory

/-! ### 2. Coupling Fréchet–Hoeffding Bounds, Attainment, and Sklar's Theorem -/

/-- **Coupling Fréchet–Hoeffding lower bound**: every coupling `π` of probability laws `μ` and `ν`
satisfies `max (cdf μ x + cdf ν y - 1) 0 ≤ jointCdf π x y`. -/
theorem frechetLower_le_jointCdf {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] (hπ : TauCeti.IsCoupling π μ ν) (x y : ℝ) :
    max (cdf μ x + cdf ν y - 1) 0 ≤ jointCdf π x y := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  refine max_le ?_ (jointCdf_nonneg π x y)
  have hsurv := jointSurvival_eq π x y
  rw [hπ.fst_eq, hπ.snd_eq] at hsurv
  have hnonneg : 0 ≤ jointSurvival π x y := by rw [jointSurvival_def]; exact measureReal_nonneg
  linarith

/-- **Coupling Fréchet–Hoeffding upper bound**: every coupling `π` of probability laws `μ` and `ν`
satisfies `jointCdf π x y ≤ min (cdf μ x) (cdf ν y)`. -/
theorem jointCdf_le_frechetUpper {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] (hπ : TauCeti.IsCoupling π μ ν) (x y : ℝ) :
    jointCdf π x y ≤ min (cdf μ x) (cdf ν y) := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have : IsProbabilityMeasure ν := hπ.isProbabilityMeasure_right
  refine le_min ?_ ?_
  · calc
      jointCdf π x y ≤ π.real (Set.Iic x ×ˢ Set.univ) :=
        measureReal_mono (Set.prod_mono Subset.rfl (subset_univ _))
      _ = cdf μ x := by
        rw [cdf_eq_real, measureReal_def, hπ.measure_prod_univ measurableSet_Iic, ← measureReal_def]
  · calc
      jointCdf π x y ≤ π.real (Set.univ ×ˢ Set.Iic y) :=
        measureReal_mono (Set.prod_mono (subset_univ _) Subset.rfl)
      _ = cdf ν y := by
        rw [cdf_eq_real, measureReal_def, hπ.measure_univ_prod measurableSet_Iic, ← measureReal_def]

/-- **Comonotone attainment of the Fréchet–Hoeffding upper bound**:
`jointCdf (μ.quantileCoupling ν) x y = min (cdf μ x) (cdf ν y)`. -/
@[simp] theorem jointCdf_quantileCoupling (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (x y : ℝ) :
    jointCdf (μ.quantileCoupling ν) x y = min (cdf μ x) (cdf ν y) := by
  have hπ := μ.isCoupling_quantileCoupling ν
  have hsplit : Set.Iic x ×ˢ (Set.univ : Set ℝ) =
      (Set.Iic x ×ˢ Set.Iic y) ∪ (Set.Iic x ×ˢ Set.Ioi y) := by
    rw [← Set.prod_union, Iic_union_Ioi]
  have hunion := measureReal_union (μ := μ.quantileCoupling ν)
    (s₁ := Set.Iic x ×ˢ Set.Iic y) (s₂ := Set.Iic x ×ˢ Set.Ioi y)
    (disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2.not_ge h₁.2) (measurableSet_Iic.prod measurableSet_Ioi)
  rw [← hsplit] at hunion
  have hcyl : (μ.quantileCoupling ν).real (Set.Iic x ×ˢ Set.univ) = cdf μ x := by
    rw [measureReal_def, hπ.measure_prod_univ measurableSet_Iic, ← measureReal_def, ← cdf_eq_real]
  have hquad : (μ.quantileCoupling ν).real (Set.Iic x ×ˢ Set.Ioi y) =
      max (cdf μ x - cdf ν y) 0 := by
    rw [measureReal_def, Measure.quantileCoupling_Iic_prod_Ioi]
    rcases le_total 0 (cdf μ x - cdf ν y) with h0 | h0
    · rw [ENNReal.toReal_ofReal h0, max_eq_left h0]
    · rw [ENNReal.ofReal_eq_zero.mpr h0, ENNReal.toReal_zero, max_eq_right h0]
  rw [hcyl, hquad, ← jointCdf_def] at hunion
  rcases le_total (cdf μ x) (cdf ν y) with hle | hle
  · rw [max_eq_right (by linarith)] at hunion; rw [min_eq_left hle]; linarith
  · rw [max_eq_left (by linarith)] at hunion; rw [min_eq_right hle]; linarith

/-- **Countermonotone attainment of the Fréchet–Hoeffding lower bound**:
`jointCdf (μ.antitheticCoupling ν) x y = max (cdf μ x + cdf ν y - 1) 0`. -/
@[simp] theorem jointCdf_antitheticCoupling (μ ν : Measure ℝ) (x y : ℝ) :
    jointCdf (μ.antitheticCoupling ν) x y = max (cdf μ x + cdf ν y - 1) 0 := by
  have hmeas : MeasurableSet (Set.Iic x ×ˢ Set.Iic y) := measurableSet_Iic.prod measurableSet_Iic
  rw [jointCdf_def, measureReal_def, Measure.antitheticCoupling_def,
    Measure.map_apply (by fun_prop) hmeas, Measure.restrict_apply (hmeas.preimage (by fun_prop))]
  have hset :
      (fun t : ℝ ↦ (μ.quantile t, ν.quantile (1 - t))) ⁻¹' (Set.Iic x ×ˢ Set.Iic y) ∩
        Set.Ioo (0 : ℝ) 1 =
      Set.Icc (1 - cdf ν y) (cdf μ x) ∩ Set.Ioo (0 : ℝ) 1 := by
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Iic, mem_Ioo, mem_Icc,
      and_congr_left_iff]
    rintro ⟨ht0, ht1⟩
    rw [μ.quantile_le_iff ht0 ht1, ν.quantile_le_iff (by linarith) (by linarith)]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, h₁⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₂, by linarith⟩⟩
  have hae : (Set.Icc (1 - cdf ν y) (cdf μ x) ∩ Set.Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[volume]
      Set.Ioc (1 - cdf ν y) (cdf μ x) ∩ Set.Ioo (0 : ℝ) 1 :=
    Filter.EventuallyEqSet.inter Ioc_ae_eq_Icc.symm Filter.EventuallyEqSet.rfl
  rw [hset, measure_congr hae,
    TauCeti.volume_Ioc_inter_Ioo_of_le_of_le (by linarith [cdf_le_one ν y]) (cdf_le_one μ x)]
  have hsub : cdf μ x - (1 - cdf ν y) = cdf μ x + cdf ν y - 1 := by ring
  rw [hsub]
  rcases le_total 0 (cdf μ x + cdf ν y - 1) with h0 | h0
  · rw [ENNReal.toReal_ofReal h0, max_eq_left h0]
  · rw [ENNReal.ofReal_eq_zero.mpr h0, ENNReal.toReal_zero, max_eq_right h0]

/-- For a continuous (atomless) Borel probability measure `ν` on `ℝ`, the range of its
unit-interval CDF `cdfUnit ν` is dense in `[0, 1]`. -/
theorem dense_range_cdfUnit (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] : Dense (Set.range (cdfUnit ν)) := by
  rw [dense_iff_closure_eq]
  refine Set.eq_univ_of_forall fun u ↦ ?_
  rcases eq_or_lt_of_le (unitInterval.nonneg u) with hu0 | hu0
  · have hu_eq : u = 0 := Subtype.ext hu0.symm
    have hlim : Tendsto (cdfUnit ν) atBot (𝓝 u) := by
      rw [hu_eq, tendsto_subtype_rng]; exact tendsto_cdf_atBot ν
    exact mem_closure_of_tendsto hlim range_mem_map
  · rcases eq_or_lt_of_le (unitInterval.le_one u) with hu1 | hu1
    · have hu_eq : u = 1 := Subtype.ext hu1
      have hlim : Tendsto (cdfUnit ν) atTop (𝓝 u) := by
        rw [hu_eq, tendsto_subtype_rng]; exact tendsto_cdf_atTop ν
      exact mem_closure_of_tendsto hlim range_mem_map
    · exact subset_closure ⟨ν.quantile u, Subtype.ext (ν.cdf_quantile_of_noAtoms hu0 hu1)⟩

private lemma measureReal_cdf_sublevel (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (u : unitInterval) :
    ν.real {x : ℝ | cdf ν x ≤ u} = u := by
  rcases eq_or_lt_of_le (unitInterval.le_one u) with hu1 | hu1
  · have huniv : {x : ℝ | cdf ν x ≤ u} = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ (cdf_le_one ν x).trans_eq hu1.symm
    rw [huniv, probReal_univ, hu1]
  · rw [measureReal_def, ν.cdf_sublevel_measure u hu1,
      ENNReal.toReal_ofReal (unitInterval.nonneg u)]

private lemma sklar_sublevel_fst (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] (u : unitInterval) :
    π.real {z : ℝ × ℝ | cdf π.fst z.1 ≤ u} = u := by
  change π.real (Prod.fst ⁻¹' {x : ℝ | cdf π.fst x ≤ u}) = u
  rw [← map_measureReal_apply measurable_fst
      (measurableSet_le (monotone_cdf π.fst).measurable measurable_const),
    ← Measure.fst, measureReal_cdf_sublevel]

private lemma sklar_sublevel_snd (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.snd] (v : unitInterval) :
    π.real {z : ℝ × ℝ | cdf π.snd z.2 ≤ v} = v := by
  change π.real (Prod.snd ⁻¹' {y : ℝ | cdf π.snd y ≤ v}) = v
  rw [← map_measureReal_apply measurable_snd
      (measurableSet_le (monotone_cdf π.snd).measurable measurable_const),
    ← Measure.snd, measureReal_cdf_sublevel]

/-- **Sklar's copula** extracted from a bivariate probability measure `π` on `ℝ × ℝ` with atomless
marginals `π.fst` and `π.snd` via the grade-pushforward sublevel formula
`sklarCopula π u v = π.real {z : ℝ × ℝ | cdf π.fst z.1 ≤ u ∧ cdf π.snd z.2 ≤ v}`. -/
def sklarCopula (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] : Copula where
  toFun u v := π.real {z : ℝ × ℝ | cdf π.fst z.1 ≤ u ∧ cdf π.snd z.2 ≤ v}
  zero_right' u := by
    refine le_antisymm ?_ measureReal_nonneg
    calc π.real {z : ℝ × ℝ | cdf π.fst z.1 ≤ u ∧ cdf π.snd z.2 ≤ (0 : unitInterval)}
        ≤ π.real {z : ℝ × ℝ | cdf π.snd z.2 ≤ (0 : unitInterval)} := measureReal_mono fun _ h ↦ h.2
      _ = 0 := sklar_sublevel_snd π 0
  zero_left' v := by
    refine le_antisymm ?_ measureReal_nonneg
    calc π.real {z : ℝ × ℝ | cdf π.fst z.1 ≤ (0 : unitInterval) ∧ cdf π.snd z.2 ≤ v}
        ≤ π.real {z : ℝ × ℝ | cdf π.fst z.1 ≤ (0 : unitInterval)} := measureReal_mono fun _ h ↦ h.1
      _ = 0 := sklar_sublevel_fst π 0
  one_right' u := by
    have heq : {z : ℝ × ℝ | cdf π.fst z.1 ≤ u ∧ cdf π.snd z.2 ≤ (1 : unitInterval)} =
        {z : ℝ × ℝ | cdf π.fst z.1 ≤ u} := by ext z; simp [cdf_le_one π.snd z.2]
    rw [heq, sklar_sublevel_fst]
  one_left' v := by
    have heq : {z : ℝ × ℝ | cdf π.fst z.1 ≤ (1 : unitInterval) ∧ cdf π.snd z.2 ≤ v} =
        {z : ℝ × ℝ | cdf π.snd z.2 ≤ v} := by ext z; simp [cdf_le_one π.fst z.1]
    rw [heq, sklar_sublevel_snd]
  rectVol_nonneg' u₁ u₂ v₁ v₂ hu hv := by
    let U (u : unitInterval) := {x : ℝ | cdf π.fst x ≤ u}
    let V (v : unitInterval) := {y : ℝ | cdf π.snd y ≤ v}
    let Ud := {x : ℝ | (u₁ : ℝ) < cdf π.fst x ∧ cdf π.fst x ≤ u₂}
    let Vd := {y : ℝ | (v₁ : ℝ) < cdf π.snd y ∧ cdf π.snd y ≤ v₂}
    have hmU (u : unitInterval) : MeasurableSet (U u) :=
      measurableSet_le (monotone_cdf π.fst).measurable measurable_const
    have hmV (v : unitInterval) : MeasurableSet (V v) :=
      measurableSet_le (monotone_cdf π.snd).measurable measurable_const
    have hUd : MeasurableSet Ud :=
      (measurableSet_lt measurable_const (monotone_cdf π.fst).measurable).inter (hmU u₂)
    have hVd : MeasurableSet Vd :=
      (measurableSet_lt measurable_const (monotone_cdf π.snd).measurable).inter (hmV v₂)
    have hU : U u₂ = U u₁ ∪ Ud := by
      ext x; simp only [U, Ud, mem_union, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ (le_or_gt (cdf π.fst x) u₁).imp id fun hgt ↦ ⟨hgt, h⟩,
        fun h ↦ h.elim (fun h1 ↦ h1.trans (hu : (u₁ : ℝ) ≤ u₂)) And.right⟩
    have hV : V v₂ = V v₁ ∪ Vd := by
      ext y; simp only [V, Vd, mem_union, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ (le_or_gt (cdf π.snd y) v₁).imp id fun hgt ↦ ⟨hgt, h⟩,
        fun h ↦ h.elim (fun h1 ↦ h1.trans (hv : (v₁ : ℝ) ≤ v₂)) And.right⟩
    change 0 ≤ π.real (U u₂ ×ˢ V v₂) - π.real (U u₂ ×ˢ V v₁) - π.real (U u₁ ×ˢ V v₂) +
      π.real (U u₁ ×ˢ V v₁)
    rw [measureReal_rect_eq π hUd (hmV v₁) (hmV v₂) hVd hU hV
      (disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_ge h1)
      (disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_ge h1)]
    exact measureReal_nonneg

/-- Pointwise evaluation of `ProbabilityTheory.sklarCopula` on `unitInterval × unitInterval`. -/
@[simp, grind =]
theorem sklarCopula_apply (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] (u v : unitInterval) :
    sklarCopula π u v = π.real {z : ℝ × ℝ | cdf π.fst z.1 ≤ u ∧ cdf π.snd z.2 ≤ v} := by
  rw [← Copula.toFun_eq_coe]; rfl

/-- **Sklar's representation identity**: for any probability measure `π` on `ℝ × ℝ` with atomless
marginals, `jointCdf π x y = sklarCopula π (cdfUnit π.fst x) (cdfUnit π.snd y)`. -/
theorem jointCdf_eq_sklarCopula (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] (x y : ℝ) :
    jointCdf π x y = sklarCopula π (cdfUnit π.fst x) (cdfUnit π.snd y) := by
  rw [jointCdf_def, sklarCopula_apply, coe_cdfUnit, coe_cdfUnit]
  let S : Set (ℝ × ℝ) := Set.Iic x ×ˢ Set.Iic y
  let T : Set (ℝ × ℝ) := {z : ℝ × ℝ | cdf π.fst z.1 ≤ cdf π.fst x ∧ cdf π.snd z.2 ≤ cdf π.snd y}
  refine measureReal_eq_measureReal_of_null_sdiff
    (s := S) (t := T) (fun z hz ↦ ⟨monotone_cdf π.fst hz.1, monotone_cdf π.snd hz.2⟩) ?_
  rw [measureReal_eq_zero_iff]
  let P₁ : Set ℝ := {a : ℝ | x < a ∧ cdf π.fst x = cdf π.fst a}
  let P₂ : Set ℝ := {b : ℝ | y < b ∧ cdf π.snd y = cdf π.snd b}
  have hdiff_sub : T \ S ⊆ (P₁ ×ˢ Set.univ) ∪ (Set.univ ×ˢ P₂) := by
    rintro ⟨a, b⟩ ⟨⟨ha, hb⟩, hnot⟩
    rw [mem_prod, mem_Iic, mem_Iic, not_and_or, not_le, not_le] at hnot
    rcases hnot with hxa | hyb
    · exact Or.inl ⟨⟨hxa, le_antisymm (monotone_cdf π.fst hxa.le) ha⟩, trivial⟩
    · exact Or.inr ⟨trivial, ⟨hyb, le_antisymm (monotone_cdf π.snd hyb.le) hb⟩⟩
  have hP₁ : MeasurableSet P₁ :=
    measurableSet_Ioi.inter (measurableSet_eq_fun measurable_const (monotone_cdf π.fst).measurable)
  have hP₂ : MeasurableSet P₂ :=
    measurableSet_Ioi.inter (measurableSet_eq_fun measurable_const (monotone_cdf π.snd).measurable)
  have hnull₁ : π (P₁ ×ˢ Set.univ) = 0 := by
    rw [Set.prod_univ, ← Measure.fst_apply hP₁]; exact Measure.measure_plateau_eq_zero
  have hnull₂ : π (Set.univ ×ˢ P₂) = 0 := by
    rw [Set.univ_prod, ← Measure.snd_apply hP₂]; exact Measure.measure_plateau_eq_zero
  exact measure_mono_null hdiff_sub (measure_union_null hnull₁ hnull₂)

/-- **Uniqueness of Sklar's copula**: any copula `C` representing `jointCdf π` at the marginal CDFs
of an atomless-marginal probability measure `π` equals `sklarCopula π`. -/
theorem eq_sklarCopula_of_jointCdf_eq (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] {C : Copula}
    (hC : ∀ x y : ℝ, jointCdf π x y = C (cdfUnit π.fst x) (cdfUnit π.snd y)) :
    C = sklarCopula π := by
  have hd_prod : Dense (Set.range (Prod.map (cdfUnit π.fst) (cdfUnit π.snd))) := by
    rw [Set.range_prodMap]
    exact (dense_range_cdfUnit π.fst).prod (dense_range_cdfUnit π.snd)
  have hfun : Function.uncurry C = Function.uncurry (sklarCopula π) := by
    refine Continuous.ext_on hd_prod C.continuous_uncurry (sklarCopula π).continuous_uncurry ?_
    rintro _ ⟨⟨x, y⟩, rfl⟩
    simp only [Function.uncurry_apply_pair, Prod.map_apply]
    rw [← hC x y, jointCdf_eq_sklarCopula]
  ext u v; exact congrFun hfun (u, v)

/-- **Sklar's representation and uniqueness theorem**: for every probability measure `π` on `ℝ × ℝ`
with atomless marginals `π.fst` and `π.snd`, there exists a unique bivariate copula `C` such that
`jointCdf π x y = C (cdfUnit π.fst x) (cdfUnit π.snd y)` for all `x, y : ℝ`. -/
theorem existsUnique_copula_jointCdf (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    ∃! C : Copula, ∀ x y : ℝ, jointCdf π x y = C (cdfUnit π.fst x) (cdfUnit π.snd y) :=
  ⟨sklarCopula π, jointCdf_eq_sklarCopula π, fun _ hC ↦ eq_sklarCopula_of_jointCdf_eq π hC⟩

/-- Sklar's copula of `μ.prod ν` (with atomless marginals) is `Copula.indep`. -/
@[simp] theorem sklarCopula_prod (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] :
    sklarCopula (μ.prod ν) = Copula.indep :=
  (eq_sklarCopula_of_jointCdf_eq (μ.prod ν) fun x y ↦ by
    rw [jointCdf_prod, Copula.indep_apply, coe_cdfUnit, coe_cdfUnit, Measure.fst_prod,
      Measure.snd_prod]).symm

/-- Sklar's copula of `μ.quantileCoupling ν` (with atomless marginals) is `Copula.frechetUpper`. -/
@[simp] theorem sklarCopula_quantileCoupling (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [NullSingletonClass μ] [NullSingletonClass ν] :
    sklarCopula (μ.quantileCoupling ν) = Copula.frechetUpper :=
  (eq_sklarCopula_of_jointCdf_eq (μ.quantileCoupling ν) fun x y ↦ by
    rw [jointCdf_quantileCoupling, Copula.frechetUpper_apply, coe_cdfUnit, coe_cdfUnit,
      (μ.isCoupling_quantileCoupling ν).fst_eq, (μ.isCoupling_quantileCoupling ν).snd_eq]).symm

/-- Sklar's copula of `μ.antitheticCoupling ν` (with atomless marginals) is
`Copula.frechetLower`. -/
@[simp] theorem sklarCopula_antitheticCoupling (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [NullSingletonClass μ] [NullSingletonClass ν] :
    sklarCopula (μ.antitheticCoupling ν) = Copula.frechetLower :=
  (eq_sklarCopula_of_jointCdf_eq (μ.antitheticCoupling ν) fun x y ↦ by
    rw [jointCdf_antitheticCoupling, Copula.frechetLower_apply, coe_cdfUnit, coe_cdfUnit,
      (μ.isCoupling_antitheticCoupling ν).fst_eq, (μ.isCoupling_antitheticCoupling ν).snd_eq]).symm

private lemma fst_map_prodMap (π : Measure (ℝ × ℝ)) {φ ψ : ℝ → ℝ}
    (hφ : Measurable φ) (hψ : Measurable ψ) :
    (π.map (Prod.map φ ψ)).fst = π.fst.map φ := by
  rw [Measure.fst, Measure.fst, Measure.map_map measurable_fst (hφ.prodMap hψ),
    Measure.map_map hφ measurable_fst]; rfl

private lemma snd_map_prodMap (π : Measure (ℝ × ℝ)) {φ ψ : ℝ → ℝ}
    (hφ : Measurable φ) (hψ : Measurable ψ) :
    (π.map (Prod.map φ ψ)).snd = π.snd.map ψ := by
  rw [Measure.snd, Measure.snd, Measure.map_map measurable_snd (hφ.prodMap hψ),
    Measure.map_map hψ measurable_snd]; rfl

private lemma cdf_map_strictMono_apply (μ : Measure ℝ) [IsProbabilityMeasure μ] {φ : ℝ → ℝ}
    (hφ : StrictMono φ) (x : ℝ) : cdf (μ.map φ) (φ x) = cdf μ x := by
  rw [μ.cdf_map φ hφ.monotone.measurable.aemeasurable, cdf_eq_real]
  congr 1; ext z; simp [hφ.le_iff_le]

/-- First marginal of `π.map (Prod.map φ ψ)` has null singletons when `π.fst` has null singletons
and `φ` is injective and measurable. -/
theorem nullSingletonClass_fst_map_prodMap (π : Measure (ℝ × ℝ)) [NullSingletonClass π.fst]
    {φ ψ : ℝ → ℝ} (hφ : Measurable φ) (hφ_inj : Function.Injective φ) (hψ : Measurable ψ) :
    NullSingletonClass (π.map (Prod.map φ ψ)).fst := by
  rw [fst_map_prodMap π hφ hψ]
  exact Measure.nullSingletonClass_map_of_injective hφ.aemeasurable hφ_inj

/-- Second marginal of `π.map (Prod.map φ ψ)` has null singletons when `π.snd` has null singletons
and `ψ` is injective and measurable. -/
theorem nullSingletonClass_snd_map_prodMap (π : Measure (ℝ × ℝ)) [NullSingletonClass π.snd]
    {φ ψ : ℝ → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ) (hψ_inj : Function.Injective ψ) :
    NullSingletonClass (π.map (Prod.map φ ψ)).snd := by
  rw [snd_map_prodMap π hφ hψ]
  exact Measure.nullSingletonClass_map_of_injective hψ.aemeasurable hψ_inj

/-- **Strict monotone invariance of Sklar's copula**: pushing a bivariate probability measure `π`
with atomless marginals forward along `Prod.map φ ψ` for strictly monotone maps `φ, ψ : ℝ → ℝ`
leaves `sklarCopula` invariant. -/
theorem sklarCopula_map_prodMap (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] {φ ψ : ℝ → ℝ}
    (hφ : StrictMono φ) (hψ : StrictMono ψ) :
    @sklarCopula (π.map (Prod.map φ ψ)) inferInstance
      (nullSingletonClass_fst_map_prodMap π hφ.monotone.measurable hφ.injective
        hψ.monotone.measurable)
      (nullSingletonClass_snd_map_prodMap π hφ.monotone.measurable hψ.monotone.measurable
        hψ.injective) = sklarCopula π := by
  have hφm : Measurable φ := hφ.monotone.measurable
  have hψm : Measurable ψ := hψ.monotone.measurable
  let _ : NullSingletonClass (π.map (Prod.map φ ψ)).fst :=
    nullSingletonClass_fst_map_prodMap π hφm hφ.injective hψm
  let _ : NullSingletonClass (π.map (Prod.map φ ψ)).snd :=
    nullSingletonClass_snd_map_prodMap π hφm hψm hψ.injective
  ext u v
  have hset_meas :
      MeasurableSet {z : ℝ × ℝ |
        cdf (π.map (Prod.map φ ψ)).fst z.1 ≤ (u : ℝ) ∧
        cdf (π.map (Prod.map φ ψ)).snd z.2 ≤ (v : ℝ)} :=
    (measurableSet_le ((monotone_cdf _).measurable.comp measurable_fst) measurable_const).inter
      (measurableSet_le ((monotone_cdf _).measurable.comp measurable_snd) measurable_const)
  rw [sklarCopula_apply, sklarCopula_apply, map_measureReal_apply (hφm.prodMap hψm) hset_meas]
  congr 1; ext ⟨x, y⟩
  simp only [mem_preimage, Set.mem_ofPred_eq, Prod.map_apply]
  rw [fst_map_prodMap π hφm hψm, snd_map_prodMap π hφm hψm,
    cdf_map_strictMono_apply π.fst hφ x, cdf_map_strictMono_apply π.snd hψ y]

/-- Atomic non-uniqueness witness (`rem:sklar_atoms_subcopula`): for `Measure.dirac (a, b)`,
*every* bivariate copula `C` satisfies Sklar's equation simultaneously. -/
theorem jointCdf_dirac_eq_copula_cdfUnit (a b : ℝ) (C : Copula) (x y : ℝ) :
    jointCdf (Measure.dirac (a, b)) x y =
      C (cdfUnit (Measure.dirac (a, b)).fst x) (cdfUnit (Measure.dirac (a, b)).snd y) := by
  have hcdf (c z : ℝ) : cdfUnit (Measure.dirac c) z = if c ≤ z then 1 else 0 := by
    ext; rw [coe_cdfUnit, cdf_eq_real, measureReal_def, Measure.dirac_apply' c measurableSet_Iic]
    split_ifs with hcz <;> simp [hcz]
  rw [(show (Measure.dirac (a, b)).fst = Measure.dirac a by
      rw [Measure.fst, Measure.map_dirac' measurable_fst]),
    (show (Measure.dirac (a, b)).snd = Measure.dirac b by
      rw [Measure.snd, Measure.map_dirac' measurable_snd]),
    hcdf, hcdf, jointCdf_def, measureReal_def,
    Measure.dirac_apply' (a, b) (measurableSet_Iic.prod measurableSet_Iic)]
  by_cases hax : a ≤ x <;> by_cases hby : b ≤ y <;> simp [hax, hby]

end ProbabilityTheory

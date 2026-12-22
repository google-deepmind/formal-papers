module

public import PaperLib.Probability.JumpDirichletHeatKernel.IsotropicStableKernel
public import PaperLib.Probability.JumpDirichletHeatKernel.StableSubordinatorPath
public import PaperLib.Probability.MarkovProcess.PathLawFamily

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Canonical Subordinated Brownian Path Process for Isotropic $\alpha$-Stable Laws

This module constructs the canonical probability space, path law family, and right-continuous
(càdlàg) subordinated Brownian motion realizing the isotropic $\alpha$-stable transition density
`ProbabilityTheory.isotropicStableKernel` for all $d \in \mathbb{N}$ and $\alpha \in (0, 2]$.

## Main declarations

* `ProbabilityTheory.StablePathSpace`, `ProbabilityTheory.wienerMeasureD`,
  `ProbabilityTheory.brownianEval`, `ProbabilityTheory.gluePathD`.
* `ProbabilityTheory.map_gluePathD_wienerMeasureD`,
  `ProbabilityTheory.map_brownianEval_wienerMeasureD`,
  `ProbabilityTheory.wienerMeasureD_real_add_brownianEval`.
* `ProbabilityTheory.stablePathMeasure`, `ProbabilityTheory.stablePathEval`.
* `ProbabilityTheory.stablePathEval_of_neg`, `ProbabilityTheory.stablePathEval_zero_ae`,
  `ProbabilityTheory.continuousWithinAt_stablePathEval`,
  `ProbabilityTheory.exists_leftLimit_stablePathEval`,
  `ProbabilityTheory.measurable_stablePathEval`,
  `ProbabilityTheory.measurable_uncurry_stablePathEval`.
* `ProbabilityTheory.stablePathMeasure_cylinder_markov`,
  `ProbabilityTheory.stablePathMeasure_eval_law`.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

section WienerD

/-- Canonical product path space carrying an initial state in $\mathbb{R}^d$, a $d$-dimensional
continuous Brownian trajectory, and a rational-time subordinator path. -/
abbrev StablePathSpace (d : ℕ) : Type :=
  EuclideanSpace ℝ (Fin d) × (Fin d → C(ℝ≥0, ℝ)) × (ℚ → ℝ)

/-- Standard $d$-dimensional Wiener probability measure on `Fin d → C(ℝ≥0, ℝ)`. -/
noncomputable def wienerMeasureD (d : ℕ) : Measure (Fin d → C(ℝ≥0, ℝ)) :=
  Measure.pi fun _ : Fin d ↦ canonicalWienerMeasure

/-- Definitional unfolding of `wienerMeasureD`. -/
lemma wienerMeasureD_def (d : ℕ) :
    wienerMeasureD d = Measure.pi fun _ : Fin d ↦ canonicalWienerMeasure := rfl

instance instIsProbabilityMeasureWienerMeasureD (d : ℕ) :
    IsProbabilityMeasure (wienerMeasureD d) := by
  rw [wienerMeasureD_def]; infer_instance

/-- Coordinate evaluation of a $d$-dimensional continuous path `w : Fin d → C(ℝ≥0, ℝ)` at time
`t : ℝ≥0`, valued in `EuclideanSpace ℝ (Fin d)`. -/
def brownianEval (d : ℕ) (t : ℝ≥0) (w : Fin d → C(ℝ≥0, ℝ)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ w i t

/-- Coordinate evaluation formula for `brownianEval`. -/
@[simp]
lemma brownianEval_apply (d : ℕ) (t : ℝ≥0) (w : Fin d → C(ℝ≥0, ℝ)) (i : Fin d) :
    brownianEval d t w i = w i t := rfl

/-- Coordinatewise gluing of two $d$-dimensional continuous paths at horizon `s : ℝ≥0`. -/
def gluePathD {d : ℕ} (s : ℝ≥0) (w₁ w₂ : Fin d → C(ℝ≥0, ℝ)) : Fin d → C(ℝ≥0, ℝ) :=
  fun i ↦ gluePath s (w₁ i) (w₂ i)

/-- Coordinate evaluation of `gluePathD`. -/
@[simp]
lemma gluePathD_apply {d : ℕ} (s : ℝ≥0) (w₁ w₂ : Fin d → C(ℝ≥0, ℝ)) (i : Fin d) :
    gluePathD s w₁ w₂ i = gluePath s (w₁ i) (w₂ i) := rfl

lemma continuous_uncurry_brownianEval (d : ℕ) :
    Continuous (fun q : ℝ≥0 × (Fin d → C(ℝ≥0, ℝ)) ↦ brownianEval d q.1 q.2) := by
  have hpi : Continuous (fun q : ℝ≥0 × (Fin d → C(ℝ≥0, ℝ)) ↦ fun i : Fin d ↦ q.2 i q.1) :=
    continuous_pi fun i ↦
      continuous_eval.comp (((continuous_apply i).comp continuous_snd).prodMk continuous_fst)
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp hpi

lemma continuous_brownianEval_time (d : ℕ) (w : Fin d → C(ℝ≥0, ℝ)) :
    Continuous (fun t : ℝ≥0 ↦ brownianEval d t w) :=
  (continuous_uncurry_brownianEval d).comp (continuous_id.prodMk continuous_const)

private lemma measurable_uncurry_eval_contMap :
    Measurable (fun q : ℝ≥0 × C(ℝ≥0, ℝ) ↦ q.2 q.1) := by
  let step : ℕ → ℝ≥0 × C(ℝ≥0, ℝ) → ℝ := fun n q ↦
    q.2 (Real.toNNReal (dyadicAbove n q.1 : ℝ))
  have hstep_meas : ∀ n : ℕ, Measurable (step n) := by
    intro n S hS
    have hpre : step n ⁻¹' S =
        ⋃ k : ℕ, {t : ℝ≥0 | (k : ℝ) ≤ (2 : ℝ) ^ n * (t : ℝ) ∧
          (2 : ℝ) ^ n * (t : ℝ) < (k + 1 : ℝ)} ×ˢ
          ((fun f : C(ℝ≥0, ℝ) ↦ f (Real.toNNReal (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n))) ⁻¹' S) := by
      ext ⟨t, f⟩
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, step]
      constructor
      · intro h
        refine ⟨⌊(2 : ℝ) ^ n * (t : ℝ)⌋₊,
          ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩, ?_⟩
        have hdy : (dyadicAbove n t : ℝ) = ((⌊(2 : ℝ) ^ n * (t : ℝ)⌋₊ + 1 : ℕ) : ℝ) /
            (2 : ℝ) ^ n := by
          rw [dyadicAbove_def]; push_cast; rfl
        simpa [hdy] using h
      · rintro ⟨k, ⟨hlo, hhi⟩, hmem⟩
        have hfl : ⌊(2 : ℝ) ^ n * (t : ℝ)⌋₊ = k :=
          (Nat.floor_eq_iff (by positivity)).mpr ⟨hlo, hhi⟩
        have hdy : (dyadicAbove n t : ℝ) = ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
          rw [dyadicAbove_def, hfl]; push_cast; rfl
        simpa [hdy] using hmem
    rw [hpre]
    refine MeasurableSet.iUnion fun k ↦
      MeasurableSet.prod ?_ (ContinuousMap.measurable_eval _ hS)
    have hm : Measurable (fun t : ℝ≥0 ↦ (2 : ℝ) ^ n * (t : ℝ)) :=
      measurable_const.mul NNReal.continuous_coe.measurable
    exact (measurableSet_le measurable_const hm).inter (measurableSet_lt hm measurable_const)
  refine measurable_of_tendsto_metrizable hstep_meas (tendsto_pi_nhds.mpr fun ⟨t, f⟩ ↦ ?_)
  have ht_lim : Tendsto (fun n : ℕ ↦ Real.toNNReal (dyadicAbove n t : ℝ)) atTop (𝓝 t) := by
    have h := (continuous_real_toNNReal.tendsto (t : ℝ)).comp (tendsto_dyadicAbove t)
    simpa [Function.comp_def, Real.toNNReal_coe] using h
  exact (f.continuous.tendsto t).comp ht_lim

lemma measurable_uncurry_brownianEval (d : ℕ) :
    Measurable (fun q : ℝ≥0 × (Fin d → C(ℝ≥0, ℝ)) ↦ brownianEval d q.1 q.2) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
    (Measurable.of_eval fun i ↦
      measurable_uncurry_eval_contMap.comp
        (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))

lemma measurable_brownianEval (d : ℕ) (t : ℝ≥0) : Measurable (brownianEval d t) :=
  (measurable_uncurry_brownianEval d).comp (measurable_const.prodMk measurable_id)

lemma measurable_uncurry_gluePathD {d : ℕ} (s : ℝ≥0) :
    Measurable (fun p : (Fin d → C(ℝ≥0, ℝ)) × (Fin d → C(ℝ≥0, ℝ)) ↦ gluePathD s p.1 p.2) :=
  Measurable.of_eval fun i ↦ by
    have hpair : Measurable (fun p : (Fin d → C(ℝ≥0, ℝ)) × (Fin d → C(ℝ≥0, ℝ)) ↦
        (p.1 i, p.2 i)) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
    exact (measurable_uncurry_gluePath s).comp hpair

lemma brownianEval_gluePathD_of_le {d : ℕ} {s r : ℝ≥0} (hr : r ≤ s)
    (w₁ w₂ : Fin d → C(ℝ≥0, ℝ)) :
    brownianEval d r (gluePathD s w₁ w₂) = brownianEval d r w₁ := by
  ext i
  simp [gluePath_apply_of_le hr]

lemma brownianEval_gluePathD_of_ge {d : ℕ} {s r : ℝ≥0} (hr : s ≤ r)
    (w₁ : Fin d → C(ℝ≥0, ℝ)) {w₂ : Fin d → C(ℝ≥0, ℝ)} (hw₂ : ∀ i, w₂ i 0 = 0) :
    brownianEval d r (gluePathD s w₁ w₂) = brownianEval d s w₁ + brownianEval d (r - s) w₂ := by
  ext i
  simp [gluePath_apply_of_ge hr, hw₂ i]

lemma brownianEval_zero_ae (d : ℕ) :
    ∀ᵐ w ∂(wienerMeasureD d), ∀ i : Fin d, w i 0 = 0 := by
  rw [ae_all_iff]
  intro i
  have hmeas : MeasurableSet {ω : C(ℝ≥0, ℝ) | ω 0 = 0} :=
    measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const
  have heval : (wienerMeasureD d).map (fun w : Fin d → C(ℝ≥0, ℝ) ↦ w i) =
      canonicalWienerMeasure := by
    rw [wienerMeasureD_def]
    exact (measurePreserving_eval (fun _ : Fin d ↦ canonicalWienerMeasure) i).map_eq
  have hzero : ∀ᵐ ω ∂((wienerMeasureD d).map (fun w : Fin d → C(ℝ≥0, ℝ) ↦ w i)), ω 0 = 0 := by
    rw [heval]
    exact isPreBrownianReal_eval_canonicalWienerMeasure.eval_zero_ae_eq_zero
  exact (ae_map_iff (measurable_pi_apply i).aemeasurable hmeas).mp hzero

/-- Pushing `(wienerMeasureD d).prod (wienerMeasureD d)` forward along `gluePathD s` recovers
`wienerMeasureD d`. -/
theorem map_gluePathD_wienerMeasureD (d : ℕ) (s : ℝ≥0) :
    ((wienerMeasureD d).prod (wienerMeasureD d)).map (fun p ↦ gluePathD s p.1 p.2) =
      wienerMeasureD d := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow C(ℝ≥0, ℝ) C(ℝ≥0, ℝ) (Fin d)
  have hmp := measurePreserving_arrowProdEquivProdArrow C(ℝ≥0, ℝ) C(ℝ≥0, ℝ) (Fin d)
    (fun _ ↦ canonicalWienerMeasure) (fun _ ↦ canonicalWienerMeasure)
  rw [wienerMeasureD_def, ← hmp.map_eq,
    Measure.map_map (measurable_uncurry_gluePathD s) e.measurable]
  have hcomp : (fun p : (Fin d → C(ℝ≥0, ℝ)) × (Fin d → C(ℝ≥0, ℝ)) ↦ gluePathD s p.1 p.2) ∘ e =
      fun q i ↦ gluePath s (q i).1 (q i).2 := by
    ext q i r; rfl
  rw [hcomp, Measure.pi_map_pi fun _ ↦ (measurable_uncurry_gluePath s).aemeasurable]
  simp only [map_gluePath_canonicalWienerMeasure]

theorem integral_wienerMeasureD_gluePathD {d : ℕ} (s : ℝ≥0)
    {F : (Fin d → C(ℝ≥0, ℝ)) → ℝ} (hF_meas : Measurable F)
    (hF_int : Integrable F (wienerMeasureD d)) :
    ∫ w, F w ∂(wienerMeasureD d) =
      ∫ w₁, (∫ w₂, F (gluePathD s w₁ w₂) ∂(wienerMeasureD d)) ∂(wienerMeasureD d) := by
  let g : (Fin d → C(ℝ≥0, ℝ)) × (Fin d → C(ℝ≥0, ℝ)) → (Fin d → C(ℝ≥0, ℝ)) :=
    fun p ↦ gluePathD s p.1 p.2
  have hg : Measurable g := measurable_uncurry_gluePathD s
  have hmap := map_gluePathD_wienerMeasureD d s
  have hFg_int : Integrable (F ∘ g) ((wienerMeasureD d).prod (wienerMeasureD d)) := by
    rw [← integrable_map_measure hF_meas.aestronglyMeasurable hg.aemeasurable, hmap]
    exact hF_int
  calc ∫ w, F w ∂(wienerMeasureD d)
      = ∫ w, F w ∂(((wienerMeasureD d).prod (wienerMeasureD d)).map g) := by rw [hmap]
    _ = ∫ p, F (g p) ∂((wienerMeasureD d).prod (wienerMeasureD d)) :=
        integral_map hg.aemeasurable hF_meas.aestronglyMeasurable
    _ = ∫ w₁, (∫ w₂, F (gluePathD s w₁ w₂) ∂(wienerMeasureD d)) ∂(wienerMeasureD d) :=
        integral_prod (F ∘ g) hFg_int

private lemma prod_gaussianPDFReal_eq_gaussianWholeSpaceKernel {d : ℕ} {t : ℝ≥0} (ht : 0 < t)
    (v : Fin d → ℝ) :
    ∏ i : Fin d, gaussianPDFReal 0 t (v i) =
      gaussianWholeSpaceKernel (t : ℝ) 0 (WithLp.toLp 2 v) := by
  have htR : (0 : ℝ) < (t : ℝ) := ht
  have h2pit : 0 < 2 * Real.pi * (t : ℝ) := by positivity
  rw [gaussianWholeSpaceKernel_of_pos htR, TauCeti.heatKernel_apply]
  simp only [gaussianPDFReal_def, sub_zero, zero_sub, norm_neg,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  have hpref : ((Real.sqrt (2 * Real.pi * (t : ℝ)))⁻¹) ^ d =
      (4 * Real.pi * ((t : ℝ) / 2)) ^
        (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2) := by
    have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
    have h4 : 4 * Real.pi * ((t : ℝ) / 2) = 2 * Real.pi * (t : ℝ) := by ring
    rw [hfr, h4, inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul h2pit.le, ← Real.rpow_neg h2pit.le]
    congr 1
    ring
  have hexp : ∑ i : Fin d, -(v i) ^ 2 / (2 * (t : ℝ)) =
      -‖WithLp.toLp 2 v‖ ^ 2 / (4 * ((t : ℝ) / 2)) := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_div, ← Finset.sum_neg_distrib]
    have h4 : 4 * ((t : ℝ) / 2) = 2 * (t : ℝ) := by ring
    rw [h4]
    congr 1
    simp [Real.norm_eq_abs, sq_abs]
  rw [hpref, hexp]

private lemma pi_gaussianReal_eq_withDensity {d : ℕ} {t : ℝ≥0} (ht : 0 < t) :
    Measure.pi (fun _ : Fin d ↦ gaussianReal 0 t) =
      (volume : Measure (Fin d → ℝ)).withDensity
        (fun v ↦ ENNReal.ofReal (gaussianWholeSpaceKernel (t : ℝ) 0 (WithLp.toLp 2 v))) := by
  have htR : (0 : ℝ) < (t : ℝ) := ht
  have ht0 : t ≠ 0 := ht.ne'
  have hdens_meas : Measurable (fun v : Fin d → ℝ ↦
      gaussianWholeSpaceKernel (t : ℝ) 0 (WithLp.toLp 2 v)) := by
    have h1 : Measurable (fun v : Fin d → ℝ ↦ ∏ i : Fin d, gaussianPDFReal 0 t (v i)) :=
      Finset.measurable_prod Finset.univ fun i _ ↦
        (measurable_gaussianPDFReal 0 t).comp (measurable_pi_apply i)
    simpa only [prod_gaussianPDFReal_eq_gaussianWholeSpaceKernel ht] using h1
  have hdens_int : Integrable (fun v : Fin d → ℝ ↦
      gaussianWholeSpaceKernel (t : ℝ) 0 (WithLp.toLp 2 v)) volume := by
    have hg_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
        gaussianWholeSpaceKernel (t : ℝ) 0 y) volume := by
      have h1 := integrable_isotropicStableKernel (d := d) (α := 2) zero_lt_two le_rfl htR 0
      simpa only [isotropicStableKernel_two] using h1
    exact (PiLp.volume_preserving_toLp (Fin d)).integrable_comp_of_integrable hg_int
  refine Measure.pi_eq fun A hA ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hA)]
  have hind_eq : (Set.univ.pi A).indicator
      (fun v : Fin d → ℝ ↦ ENNReal.ofReal (gaussianWholeSpaceKernel (t : ℝ) 0 (WithLp.toLp 2 v))) =
      fun v ↦ ENNReal.ofReal (∏ i : Fin d, (A i).indicator (gaussianPDFReal 0 t) (v i)) := by
    ext v
    by_cases hv : v ∈ Set.univ.pi A
    · rw [Set.indicator_of_mem hv, ← prod_gaussianPDFReal_eq_gaussianWholeSpaceKernel ht v]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Set.indicator_of_mem (hv i trivial)]
    · rw [Set.indicator_of_notMem hv]
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hv
      obtain ⟨i₀, hi₀⟩ := hv
      have hzero : ∏ i : Fin d, (A i).indicator (gaussianPDFReal 0 t) (v i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)
      rw [hzero, ENNReal.ofReal_zero]
  have hprod_meas : Measurable (fun v : Fin d → ℝ ↦
      ∏ i : Fin d, (A i).indicator (gaussianPDFReal 0 t) (v i)) :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      ((measurable_gaussianPDFReal 0 t).indicator (hA i)).comp (measurable_pi_apply i)
  have hprod_nn : ∀ v : Fin d → ℝ,
      0 ≤ ∏ i : Fin d, (A i).indicator (gaussianPDFReal 0 t) (v i) := fun v ↦
    Finset.prod_nonneg fun i _ ↦
      Set.indicator_nonneg (fun _ _ ↦ gaussianPDFReal_nonneg 0 t _) _
  have hprod_int : Integrable (fun v : Fin d → ℝ ↦
      ∏ i : Fin d, (A i).indicator (gaussianPDFReal 0 t) (v i)) volume := by
    refine hdens_int.mono' hprod_meas.aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
    rw [Real.norm_of_nonneg (hprod_nn v), ← prod_gaussianPDFReal_eq_gaussianWholeSpaceKernel ht v]
    refine Finset.prod_le_prod₀ (fun i _ ↦
      Set.indicator_nonneg (fun _ _ ↦ gaussianPDFReal_nonneg 0 t _) _) fun i _ ↦ ?_
    exact Set.indicator_le_self' (fun _ _ ↦ gaussianPDFReal_nonneg 0 t _) _
  rw [← lintegral_indicator (MeasurableSet.univ_pi hA), hind_eq,
    ← ofReal_integral_eq_lintegral_ofReal hprod_int (ae_of_all _ hprod_nn),
    integral_fintype_prod_volume_eq_prod (E := fun _ : Fin d ↦ ℝ)
      (fun i x ↦ (A i).indicator (gaussianPDFReal 0 t) x),
    ENNReal.ofReal_prod_of_nonneg (fun i _ ↦
      integral_nonneg fun x ↦ Set.indicator_nonneg (fun _ _ ↦ gaussianPDFReal_nonneg 0 t _) _)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [integral_indicator (hA i), gaussianReal_apply_eq_integral 0 ht0 (A i)]

/-- Pushforward of `wienerMeasureD d` by `brownianEval d t` ($t > 0$) has Lebesgue density
`gaussianWholeSpaceKernel (t : ℝ) 0`. -/
theorem map_brownianEval_wienerMeasureD {d : ℕ} {t : ℝ≥0} (ht : 0 < t) :
    (wienerMeasureD d).map (brownianEval d t) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (gaussianWholeSpaceKernel (t : ℝ) 0 y)) := by
  have heval_map : (wienerMeasureD d).map (fun w : Fin d → C(ℝ≥0, ℝ) ↦ fun i : Fin d ↦ w i t) =
      Measure.pi (fun _ : Fin d ↦ gaussianReal 0 t) := by
    rw [wienerMeasureD_def,
      Measure.pi_map_pi fun _ ↦ (ContinuousMap.measurable_eval t).aemeasurable]
    congr 1
    funext i
    exact (isPreBrownianReal_eval_canonicalWienerMeasure.hasLaw_eval t).map_eq
  have hcomp : brownianEval d t =
      (@WithLp.toLp 2 (Fin d → ℝ)) ∘ fun w : Fin d → C(ℝ≥0, ℝ) ↦ fun i : Fin d ↦ w i t := rfl
  have htoLp_meas : Measurable (@WithLp.toLp 2 (Fin d → ℝ)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable
  have hcoord_meas : Measurable (fun w : Fin d → C(ℝ≥0, ℝ) ↦ fun i : Fin d ↦ w i t) :=
    Measurable.of_eval fun i ↦ (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i)
  rw [hcomp, ← Measure.map_map htoLp_meas hcoord_meas, heval_map,
    pi_gaussianReal_eq_withDensity ht]
  ext B hB
  rw [Measure.map_apply htoLp_meas hB, withDensity_apply _ (htoLp_meas hB), withDensity_apply _ hB]
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  rw [← hmp.setLIntegral_comp_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
    (fun y ↦ ENNReal.ofReal (gaussianWholeSpaceKernel (t : ℝ) 0 y)) B]
  rfl

/-- Exact Gaussian transition probability of `x + brownianEval d t w` under `wienerMeasureD d`
for every $t > 0$. -/
theorem wienerMeasureD_real_add_brownianEval {d : ℕ} {t : ℝ≥0} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    (wienerMeasureD d).real {w | x + brownianEval d t w ∈ B} =
      ∫ y in B, gaussianWholeSpaceKernel (t : ℝ) x y := by
  have htR : (0 : ℝ) < (t : ℝ) := ht
  have hpre : {w | x + brownianEval d t w ∈ B} = (brownianEval d t) ⁻¹' ((x + ·) ⁻¹' B) := rfl
  have hB' : MeasurableSet ((x + ·) ⁻¹' B) := (measurable_const_add x) hB
  have hmeas_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      gaussianWholeSpaceKernel (t : ℝ) 0 y) volume := by
    have h1 := integrable_isotropicStableKernel (d := d) (α := 2) zero_lt_two le_rfl htR 0
    simpa only [isotropicStableKernel_two] using h1
  have hmu : (wienerMeasureD d) {w | x + brownianEval d t w ∈ B} =
      ENNReal.ofReal (∫ y in B, gaussianWholeSpaceKernel (t : ℝ) x y) := by
    rw [hpre, ← Measure.map_apply (measurable_brownianEval d t) hB',
      map_brownianEval_wienerMeasureD ht, withDensity_apply _ hB',
      ← ofReal_integral_eq_lintegral_ofReal hmeas_int.integrableOn
        (ae_of_all _ fun y ↦ gaussianWholeSpaceKernel_nonneg _ _ _)]
    congr 1
    rw [← integral_indicator hB', ← integral_indicator hB]
    have hshift := integral_add_left_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (fun y : EuclideanSpace ℝ (Fin d) ↦ B.indicator (gaussianWholeSpaceKernel (t : ℝ) x) y) x
    rw [← hshift]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    by_cases hz : x + z ∈ B
    · have hmem : z ∈ (x + ·) ⁻¹' B := hz
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hz]
      have htr := gaussianWholeSpaceKernel_translate (t : ℝ) 0 z x
      simpa [zero_add, add_comm] using htr.symm
    · have hmem : z ∉ (x + ·) ⁻¹' B := hz
      rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hz]
  rw [Measure.real, hmu, ENNReal.toReal_ofReal
    (integral_nonneg fun y ↦ gaussianWholeSpaceKernel_nonneg _ _ _)]

end WienerD

section StableProcess

/-- Canonical path probability measure starting from `x : EuclideanSpace ℝ (Fin d)`. -/
noncomputable def stablePathMeasure (d : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Measure (StablePathSpace d) :=
  (Measure.dirac x).prod
    ((wienerMeasureD d).prod (if α < 2 then stableSubPathLaw α else Measure.dirac 0))

/-- Definitional unfolding of `stablePathMeasure`. -/
lemma stablePathMeasure_def (d : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    stablePathMeasure d α x =
      (Measure.dirac x).prod
        ((wienerMeasureD d).prod (if α < 2 then stableSubPathLaw α else Measure.dirac 0)) := rfl

instance instIsProbabilityMeasureStablePathMeasure (d : ℕ) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : IsProbabilityMeasure (stablePathMeasure d α x) := by
  rw [stablePathMeasure_def]
  split_ifs <;> infer_instance

/-- Canonical sample path $X_t(\omega)$ on `StablePathSpace d`: vanishes for $t < 0$, equals
$x + B_t$ for $\alpha = 2$, and equals subordinated Brownian motion $x + B_{2 S_t}$ for
$\alpha \ne 2$. -/
noncomputable def stablePathEval (d : ℕ) (α : ℝ) (t : ℝ) (ω : StablePathSpace d) :
    EuclideanSpace ℝ (Fin d) :=
  if h : 0 ≤ t then
    if α = 2 then ω.1 + brownianEval d ⟨t, h⟩ ω.2.1
    else ω.1 + brownianEval d (2 * subordinatorEval ⟨t, h⟩ ω.2.2) ω.2.1
  else 0

/-- Definitional unfolding of `stablePathEval`. -/
lemma stablePathEval_def (d : ℕ) (α : ℝ) (t : ℝ) (ω : StablePathSpace d) :
    stablePathEval d α t ω =
      if h : 0 ≤ t then
        if α = 2 then ω.1 + brownianEval d ⟨t, h⟩ ω.2.1
        else ω.1 + brownianEval d (2 * subordinatorEval ⟨t, h⟩ ω.2.2) ω.2.1
      else 0 := rfl

@[simp]
lemma stablePathEval_of_neg (d : ℕ) (α : ℝ) {t : ℝ} (ht : t < 0) (ω : StablePathSpace d) :
    stablePathEval d α t ω = 0 := by
  simp only [stablePathEval_def, not_le.mpr ht, ↓reduceDIte]

lemma stablePathEval_two_of_nonneg (d : ℕ) {t : ℝ} (ht : 0 ≤ t) (ω : StablePathSpace d) :
    stablePathEval d 2 t ω = ω.1 + brownianEval d ⟨t, ht⟩ ω.2.1 := by
  simp only [stablePathEval_def, ht, ↓reduceDIte, ↓reduceIte]

lemma stablePathEval_of_ne_two_of_nonneg (d : ℕ) {α t : ℝ} (hα : α ≠ 2) (ht : 0 ≤ t)
    (ω : StablePathSpace d) :
    stablePathEval d α t ω = ω.1 + brownianEval d (2 * subordinatorEval ⟨t, ht⟩ ω.2.2) ω.2.1 := by
  simp only [stablePathEval_def, ht, ↓reduceDIte, hα, ↓reduceIte]

/-- For every initial state `x` and $\alpha \in (0, 2]$, `stablePathEval d α 0 ω = x` a.s. under
`stablePathMeasure d α x`. -/
theorem stablePathEval_zero_ae {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂(stablePathMeasure d α x), stablePathEval d α 0 ω = x := by
  rw [stablePathMeasure_def]
  have h1 : ∀ᵐ a ∂(Measure.dirac x), a = x := by
    rw [ae_iff]
    have hcompl : {a : EuclideanSpace ℝ (Fin d) | ¬ a = x} = {x}ᶜ := by ext; simp
    rw [hcompl, Measure.dirac_apply' _ (measurableSet_singleton x).compl]; simp
  have h2 : ∀ᵐ w ∂(wienerMeasureD d), ∀ i : Fin d, w i 0 = 0 := brownianEval_zero_ae d
  rcases hα2.eq_or_lt with rfl | hαlt
  · simp only [lt_irrefl, ↓reduceIte]
    have hprod : ∀ᵐ q ∂((wienerMeasureD d).prod (Measure.dirac (0 : ℚ → ℝ))),
        ∀ i : Fin d, q.1 i 0 = 0 :=
      measurePreserving_fst.quasiMeasurePreserving.ae h2
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae h1,
      measurePreserving_snd.quasiMeasurePreserving.ae hprod] with ω hx hw
    rw [stablePathEval_two_of_nonneg d le_rfl ω, hx]
    have hbw : brownianEval d 0 ω.2.1 = 0 := by ext i; exact hw i
    change x + brownianEval d 0 ω.2.1 = x
    rw [hbw, add_zero]
  · simp only [hαlt, ↓reduceIte]
    have h3 : ∀ᵐ η ∂(stableSubPathLaw α), subordinatorEval 0 η = 0 :=
      subordinatorEval_zero_ae hα0 hαlt
    have hprod : ∀ᵐ q ∂((wienerMeasureD d).prod (stableSubPathLaw α)),
        (∀ i : Fin d, q.1 i 0 = 0) ∧ subordinatorEval 0 q.2 = 0 :=
      (measurePreserving_fst.quasiMeasurePreserving.ae h2).and
        (measurePreserving_snd.quasiMeasurePreserving.ae h3)
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae h1,
      measurePreserving_snd.quasiMeasurePreserving.ae hprod] with ω hx ⟨hw, hη⟩
    rw [stablePathEval_of_ne_two_of_nonneg d hαlt.ne le_rfl ω, hx]
    have hbw : brownianEval d 0 ω.2.1 = 0 := by ext i; exact hw i
    change x + brownianEval d (2 * subordinatorEval 0 ω.2.2) ω.2.1 = x
    rw [hη, mul_zero, hbw, add_zero]

/-- Everywhere right-continuity on $[0, \infty)$ of every sample path `t ↦ stablePathEval d α t ω`.
-/
theorem continuousWithinAt_stablePathEval (d : ℕ) (α : ℝ) (ω : StablePathSpace d)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    ContinuousWithinAt (fun t : ℝ ↦ stablePathEval d α t ω) (Ici t₀) t₀ := by
  by_cases hα : α = 2
  · subst hα
    have hcont : Continuous (fun t : ℝ ↦ ω.1 + brownianEval d (Real.toNNReal t) ω.2.1) :=
      continuous_const.add
        ((continuous_brownianEval_time d ω.2.1).comp continuous_real_toNNReal)
    refine hcont.continuousWithinAt.congr (fun t ht ↦ ?_) ?_
    · have ht0 : 0 ≤ t := ht₀.trans ht
      have hnn : (⟨t, ht0⟩ : ℝ≥0) = Real.toNNReal t :=
        NNReal.eq (Real.coe_toNNReal t ht0).symm
      rw [stablePathEval_two_of_nonneg d ht0 ω, hnn]
    · have hnn : (⟨t₀, ht₀⟩ : ℝ≥0) = Real.toNNReal t₀ :=
        NNReal.eq (Real.coe_toNNReal t₀ ht₀).symm
      rw [stablePathEval_two_of_nonneg d ht₀ ω, hnn]
  · let t₀_nn : ℝ≥0 := ⟨t₀, ht₀⟩
    have htoNN : ContinuousWithinAt Real.toNNReal (Ici t₀) t₀ :=
      continuous_real_toNNReal.continuousWithinAt
    have hmaps : MapsTo Real.toNNReal (Ici t₀) (Ici t₀_nn) := fun t ht ↦ by
      change t₀_nn ≤ Real.toNNReal t
      exact (Real.le_toNNReal_iff_coe_le (ht₀.trans ht)).mpr ht
    have hsub : ContinuousWithinAt (fun t : ℝ ↦ subordinatorEval (Real.toNNReal t) ω.2.2)
        (Ici t₀) t₀ := by
      have hc := continuousWithinAt_subordinatorEval ω.2.2 t₀_nn
      have heq : Real.toNNReal t₀ = t₀_nn := NNReal.eq (Real.coe_toNNReal t₀ ht₀)
      rw [← heq] at hc
      exact hc.comp htoNN (by simpa [heq] using hmaps)
    have hcomp : ContinuousWithinAt
        (fun t : ℝ ↦ ω.1 + brownianEval d (2 * subordinatorEval (Real.toNNReal t) ω.2.2) ω.2.1)
        (Ici t₀) t₀ :=
      continuousWithinAt_const.add
        (((continuous_brownianEval_time d ω.2.1).comp
          (continuous_const.mul continuous_id)).continuousAt.comp_continuousWithinAt hsub)
    refine hcomp.congr (fun t ht ↦ ?_) ?_
    · have ht0 : 0 ≤ t := ht₀.trans ht
      have hnn : (⟨t, ht0⟩ : ℝ≥0) = Real.toNNReal t :=
        NNReal.eq (Real.coe_toNNReal t ht0).symm
      rw [stablePathEval_of_ne_two_of_nonneg d hα ht0 ω, hnn]
    · have hnn : (⟨t₀, ht₀⟩ : ℝ≥0) = Real.toNNReal t₀ :=
        NNReal.eq (Real.coe_toNNReal t₀ ht₀).symm
      rw [stablePathEval_of_ne_two_of_nonneg d hα ht₀ ω, hnn]

/-- Everywhere existence of finite left limits on $(0, \infty)$ for every sample path
`t ↦ stablePathEval d α t ω`. -/
theorem exists_leftLimit_stablePathEval (d : ℕ) (α : ℝ) (ω : StablePathSpace d)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ L : EuclideanSpace ℝ (Fin d),
      Tendsto (fun t : ℝ ↦ stablePathEval d α t ω) (𝓝[<] t₀) (𝓝 L) := by
  by_cases hα : α = 2
  · subst hα
    refine ⟨stablePathEval d 2 t₀ ω, ?_⟩
    have hcont : Continuous (fun t : ℝ ↦ ω.1 + brownianEval d (Real.toNNReal t) ω.2.1) :=
      continuous_const.add
        ((continuous_brownianEval_time d ω.2.1).comp continuous_real_toNNReal)
    have htend : Tendsto (fun t : ℝ ↦ ω.1 + brownianEval d (Real.toNNReal t) ω.2.1)
        (𝓝[<] t₀) (𝓝 (stablePathEval d 2 t₀ ω)) := by
      have hnn : Real.toNNReal t₀ = ⟨t₀, ht₀.le⟩ := NNReal.eq (Real.coe_toNNReal t₀ ht₀.le)
      have heq : ω.1 + brownianEval d (Real.toNNReal t₀) ω.2.1 = stablePathEval d 2 t₀ ω := by
        rw [stablePathEval_two_of_nonneg d ht₀.le ω, hnn]
      rw [← heq]
      exact (hcont.tendsto t₀).mono_left nhdsWithin_le_nhds
    refine htend.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht₀)] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    have hnn : Real.toNNReal t = ⟨t, ht0⟩ := NNReal.eq (Real.coe_toNNReal t ht0)
    rw [stablePathEval_two_of_nonneg d ht0 ω, hnn]
  · let t₀_nn : ℝ≥0 := ⟨t₀, ht₀.le⟩
    let img : Set ℝ≥0 := (fun s : ℝ≥0 ↦ subordinatorEval s ω.2.2) '' Iio t₀_nn
    have himg_ne : img.Nonempty := ⟨subordinatorEval 0 ω.2.2, 0, ht₀, rfl⟩
    have himg_bdd : BddAbove img :=
      ⟨subordinatorEval t₀_nn ω.2.2, by
        rintro _ ⟨s, hs, rfl⟩; exact subordinatorEval_monotone ω.2.2 (le_of_lt hs)⟩
    let S_left : ℝ≥0 := sSup img
    have hS_tend : Tendsto (fun t : ℝ ↦ subordinatorEval (Real.toNNReal t) ω.2.2)
        (𝓝[<] t₀) (𝓝 S_left) := by
      rw [tendsto_order]
      refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
      · obtain ⟨y, ⟨s₁, hs₁, rfl⟩, hay⟩ := exists_lt_of_lt_csSup himg_ne ha
        have hs₁_lt : (s₁ : ℝ) < t₀ := hs₁
        filter_upwards [Ioo_mem_nhdsLT hs₁_lt] with t ht
        have hs₁_le : s₁ ≤ Real.toNNReal t :=
          (Real.le_toNNReal_iff_coe_le (s₁.coe_nonneg.trans ht.1.le)).mpr ht.1.le
        exact hay.trans_le (subordinatorEval_monotone ω.2.2 hs₁_le)
      · filter_upwards [Ioo_mem_nhdsLT ht₀] with t ht
        have ht_mem : Real.toNNReal t ∈ Iio t₀_nn := by
          change Real.toNNReal t < t₀_nn
          exact (Real.toNNReal_lt_iff_lt_coe ht.1.le).mpr ht.2
        exact (le_csSup himg_bdd ⟨Real.toNNReal t, ht_mem, rfl⟩).trans_lt hb
    refine ⟨ω.1 + brownianEval d (2 * S_left) ω.2.1, ?_⟩
    have hcont : Continuous (fun s : ℝ≥0 ↦ ω.1 + brownianEval d (2 * s) ω.2.1) :=
      continuous_const.add
        ((continuous_brownianEval_time d ω.2.1).comp (continuous_const.mul continuous_id))
    have htend := (hcont.tendsto S_left).comp hS_tend
    refine htend.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht₀)] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    have hnn : Real.toNNReal t = ⟨t, ht0⟩ := NNReal.eq (Real.coe_toNNReal t ht0)
    dsimp only [Function.comp_def]
    rw [stablePathEval_of_ne_two_of_nonneg d hα ht0 ω, hnn]

private lemma measurable_uncurry_subordinatorEval :
    Measurable (fun q : ℝ≥0 × (ℚ → ℝ) ↦ subordinatorEval q.1 q.2) := by
  let step : ℕ → ℝ≥0 × (ℚ → ℝ) → ℝ≥0 := fun n q ↦
    subordinatorEval (Real.toNNReal (dyadicAbove n q.1 : ℝ)) q.2
  have hstep_meas : ∀ n : ℕ, Measurable (step n) := by
    intro n S hS
    have hpre : step n ⁻¹' S =
        ⋃ k : ℕ, {t : ℝ≥0 | (k : ℝ) ≤ (2 : ℝ) ^ n * (t : ℝ) ∧
          (2 : ℝ) ^ n * (t : ℝ) < (k + 1 : ℝ)} ×ˢ
          (subordinatorEval (Real.toNNReal (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) ⁻¹' S) := by
      ext ⟨t, η⟩
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, step]
      constructor
      · intro h
        refine ⟨⌊(2 : ℝ) ^ n * (t : ℝ)⌋₊,
          ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩, ?_⟩
        have hdy : (dyadicAbove n t : ℝ) = ((⌊(2 : ℝ) ^ n * (t : ℝ)⌋₊ + 1 : ℕ) : ℝ) /
            (2 : ℝ) ^ n := by
          rw [dyadicAbove_def]; push_cast; rfl
        simpa [hdy] using h
      · rintro ⟨k, ⟨hlo, hhi⟩, hmem⟩
        have hfl : ⌊(2 : ℝ) ^ n * (t : ℝ)⌋₊ = k :=
          (Nat.floor_eq_iff (by positivity)).mpr ⟨hlo, hhi⟩
        have hdy : (dyadicAbove n t : ℝ) = ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
          rw [dyadicAbove_def, hfl]; push_cast; rfl
        simpa [hdy] using hmem
    rw [hpre]
    refine MeasurableSet.iUnion fun k ↦ MeasurableSet.prod ?_ (measurable_subordinatorEval _ hS)
    have hm : Measurable (fun t : ℝ≥0 ↦ (2 : ℝ) ^ n * (t : ℝ)) :=
      measurable_const.mul NNReal.continuous_coe.measurable
    exact (measurableSet_le measurable_const hm).inter (measurableSet_lt hm measurable_const)
  refine measurable_of_tendsto_metrizable hstep_meas (tendsto_pi_nhds.mpr fun ⟨t, η⟩ ↦ ?_)
  have ht_ge : ∀ n : ℕ, t ≤ Real.toNNReal (dyadicAbove n t : ℝ) := fun n ↦
    (Real.le_toNNReal_iff_coe_le (Rat.cast_nonneg.mpr (dyadicAbove_nonneg n t))).mpr
      (lt_dyadicAbove n t).le
  have ht_lim : Tendsto (fun n : ℕ ↦ Real.toNNReal (dyadicAbove n t : ℝ)) atTop (𝓝[≥] t) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall ht_ge)
    have h := (continuous_real_toNNReal.tendsto (t : ℝ)).comp (tendsto_dyadicAbove t)
    simpa [Function.comp_def, Real.toNNReal_coe] using h
  exact (continuousWithinAt_subordinatorEval η t).tendsto.comp ht_lim

/-- Joint Borel measurability of `(t, ω) ↦ stablePathEval d α t ω` on `ℝ × StablePathSpace d`. -/
theorem measurable_uncurry_stablePathEval (d : ℕ) (α : ℝ) :
    Measurable (fun p : ℝ × StablePathSpace d ↦ stablePathEval d α p.1 p.2) := by
  have heq : (fun p : ℝ × StablePathSpace d ↦ stablePathEval d α p.1 p.2) =
      Set.indicator {p : ℝ × StablePathSpace d | 0 ≤ p.1} (fun p ↦
        if α = 2 then p.2.1 + brownianEval d (Real.toNNReal p.1) p.2.2.1
        else p.2.1 + brownianEval d (2 * subordinatorEval (Real.toNNReal p.1) p.2.2.2)
          p.2.2.1) := by
    ext ⟨t, ω⟩
    by_cases ht : 0 ≤ t
    · rw [Set.indicator_of_mem ht]
      have hnn : (⟨t, ht⟩ : ℝ≥0) = Real.toNNReal t := NNReal.eq (Real.coe_toNNReal t ht).symm
      by_cases hα : α = 2
      · subst hα
        simp only [stablePathEval_two_of_nonneg d ht ω, ↓reduceIte, hnn]
      · simp only [stablePathEval_of_ne_two_of_nonneg d hα ht ω, hα, ↓reduceIte, hnn]
    · rw [Set.indicator_of_notMem ht, stablePathEval_of_neg d α (not_le.mp ht)]
  rw [heq]
  have hset : MeasurableSet {p : ℝ × StablePathSpace d | 0 ≤ p.1} :=
    measurableSet_le measurable_const measurable_fst
  refine Measurable.indicator ?_ hset
  by_cases hα : α = 2
  · simp only [hα, ↓reduceIte]
    exact (measurable_fst.comp measurable_snd).add
      ((measurable_uncurry_brownianEval d).comp
        ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk
          (measurable_fst.comp (measurable_snd.comp measurable_snd))))
  · simp only [hα, ↓reduceIte]
    have hsub : Measurable (fun p : ℝ × StablePathSpace d ↦
        2 * subordinatorEval (Real.toNNReal p.1) p.2.2.2) :=
      (measurable_uncurry_subordinatorEval.comp
        ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_snd)))).const_mul (2 : ℝ≥0)
    exact (measurable_fst.comp measurable_snd).add
      ((measurable_uncurry_brownianEval d).comp
        (hsub.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd))))

/-- For every fixed `t : ℝ`, `ω ↦ stablePathEval d α t ω` is measurable. -/
theorem measurable_stablePathEval (d : ℕ) (α : ℝ) (t : ℝ) :
    Measurable (stablePathEval d α t) :=
  (measurable_uncurry_stablePathEval d α).comp (measurable_const.prodMk measurable_id)

private lemma setIntegral_subordinator_gaussian {d : ℕ} {α t : ℝ} (hα0 : 0 < α) (hαlt : α < 2)
    (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d)) {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : MeasurableSet B) :
    ∫ δ, (∫ y in B, gaussianWholeSpaceKernel (2 * δ) z y) ∂(stableSubLaw α t) =
      ∫ y in B, isotropicStableKernel d α t z y := by
  rw [stableSubLaw_of_mem hα0 hαlt]
  have hmeas_y : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      gaussianWholeSpaceKernel (2 * q.1) z q.2) := by
    have h1 := (measurable_isotropicStableKernel (d := d) (α := 2) zero_lt_two le_rfl).comp
      ((measurable_fst.const_mul (2 : ℝ)).prodMk
        ((measurable_const (a := z)).prodMk measurable_snd))
    simpa only [isotropicStableKernel_two, Function.comp_def] using h1
  have hmeas_inner : Measurable (fun δ : ℝ ↦
      ∫ y in B, gaussianWholeSpaceKernel (2 * δ) z y) :=
    hmeas_y.stronglyMeasurable.integral_prod_right'.measurable
  have hinner_nn : ∀ δ : ℝ, 0 ≤ ∫ y in B, gaussianWholeSpaceKernel (2 * δ) z y := fun δ ↦
    integral_nonneg fun y ↦ gaussianWholeSpaceKernel_nonneg _ _ _
  have hinner_le : ∀ δ : ℝ, ∫ y in B, gaussianWholeSpaceKernel (2 * δ) z y ≤ 1 := by
    intro δ
    by_cases hδ : 0 < δ
    · have h2δ : 0 < 2 * δ := by positivity
      have hint : Integrable (fun y ↦ gaussianWholeSpaceKernel (2 * δ) z y) volume := by
        have h1 := integrable_isotropicStableKernel (d := d) (α := 2) zero_lt_two le_rfl h2δ z
        simpa only [isotropicStableKernel_two] using h1
      exact (setIntegral_le_integral hint
        (ae_of_all _ fun y ↦ gaussianWholeSpaceKernel_nonneg _ _ _)).trans_eq
        (integral_gaussianWholeSpaceKernel_eq_one h2δ z)
    · have h2δ : 2 * δ ≤ 0 := by linarith
      simp [gaussianWholeSpaceKernel_of_nonpos h2δ]
  rw [integral_stableSubMeasure_eq_setIntegral hα0 hαlt ht
    (fun δ ↦ ∫ y in B, gaussianWholeSpaceKernel (2 * δ) z y)]
  have hLHS_int : IntegrableOn (fun δ ↦ (∫ y in B, gaussianWholeSpaceKernel (2 * δ) z y) *
      stableSubDensity α t δ) (Ioi 0) volume := by
    refine (integrableOn_stableSubDensity α t).mono'
      (hmeas_inner.mul (measurable_stableSubDensity α t)).aestronglyMeasurable
      (ae_of_all _ fun δ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hinner_nn δ) (stableSubDensity_nonneg α t δ))]
    exact mul_le_of_le_one_left (stableSubDensity_nonneg α t δ) (hinner_le δ)
  have hRHS_int : IntegrableOn (fun y ↦ isotropicStableKernel d α t z y) B volume :=
    (integrable_isotropicStableKernel hα0 hαlt.le ht z).integrableOn
  refine (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun δ ↦ mul_nonneg (hinner_nn δ) (stableSubDensity_nonneg α t δ))
    (integral_nonneg fun y ↦ isotropicStableKernel_nonneg α t z y)).mp ?_
  rw [ofReal_integral_eq_lintegral_ofReal hLHS_int
      (ae_of_all _ fun δ ↦ mul_nonneg (hinner_nn δ) (stableSubDensity_nonneg α t δ)),
    ofReal_integral_eq_lintegral_ofReal hRHS_int
      (ae_of_all _ fun y ↦ isotropicStableKernel_nonneg α t z y)]
  have hstep1 : (∫⁻ δ in Ioi (0 : ℝ), ENNReal.ofReal
        ((∫ y in B, gaussianWholeSpaceKernel (2 * δ) z y) * stableSubDensity α t δ)) =
      ∫⁻ δ in Ioi (0 : ℝ), ∫⁻ y in B, ENNReal.ofReal
        (gaussianWholeSpaceKernel (2 * δ) z y * stableSubDensity α t δ) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun δ hδ ↦ ?_
    have hδ' : 0 < δ := hδ
    have h2δ : 0 < 2 * δ := by positivity
    have hint_g : Integrable (fun y ↦ gaussianWholeSpaceKernel (2 * δ) z y) volume := by
      have h1 := integrable_isotropicStableKernel (d := d) (α := 2) zero_lt_two le_rfl h2δ z
      simpa only [isotropicStableKernel_two] using h1
    have hm_g : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (gaussianWholeSpaceKernel (2 * δ) z y)) :=
      (hmeas_y.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
    rw [ENNReal.ofReal_mul (hinner_nn δ),
      ofReal_integral_eq_lintegral_ofReal hint_g.integrableOn
        (ae_of_all _ fun y ↦ gaussianWholeSpaceKernel_nonneg _ _ _),
      ← lintegral_mul_const _ hm_g]
    refine lintegral_congr fun y ↦ ?_
    rw [← ENNReal.ofReal_mul (gaussianWholeSpaceKernel_nonneg _ _ _)]
  have hm_prod : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (gaussianWholeSpaceKernel (2 * q.1) z q.2 * stableSubDensity α t q.1)) :=
    (hmeas_y.mul ((measurable_stableSubDensity α t).comp measurable_fst)).ennreal_ofReal
  rw [hstep1, lintegral_lintegral_swap hm_prod.aemeasurable]
  refine setLIntegral_congr_fun hB fun y _ ↦ ?_
  have hint_sub_g : IntegrableOn
      (fun δ ↦ gaussianWholeSpaceKernel (2 * δ) z y * stableSubDensity α t δ) (Ioi 0) volume :=
    Integrable.of_integral_ne_zero (by
      rw [← isotropicStableKernel_of_lt_two hαlt ht]
      exact (isotropicStableKernel_pos hα0 hαlt.le ht z y).ne')
  rw [isotropicStableKernel_of_lt_two hαlt ht,
    ofReal_integral_eq_lintegral_ofReal hint_sub_g
      (ae_of_all _ fun δ ↦ mul_nonneg (gaussianWholeSpaceKernel_nonneg _ _ _)
        (stableSubDensity_nonneg α t δ))]

private lemma sum_subIncVec_eq_subordinatorEval {k : ℕ} {u : Fin (k + 1) → ℝ≥0} (hu : Monotone u)
    (η : ℚ → ℝ) (j : Fin k) :
    (∑ l ∈ Finset.univ.filter (· ≤ j), Real.toNNReal (subIncVec u η l.castSucc)) =
      subordinatorEval (u j.castSucc) η := by
  have hnn : ∀ l : Fin k, 0 ≤ subIncVec u η l.castSucc := by
    intro l
    rw [subIncVec_def]
    split_ifs with hl
    · exact sub_nonneg.mpr (NNReal.coe_le_coe.mpr
        (subordinatorEval_monotone η (hu (by change l.val - 1 ≤ l.val; omega))))
    · exact NNReal.coe_nonneg _
  ext
  push_cast
  have hcoe : ∑ l ∈ Finset.univ.filter (· ≤ j), (Real.toNNReal (subIncVec u η l.castSucc) : ℝ) =
      ∑ l ∈ Finset.univ.filter (· ≤ j), subIncVec u η l.castSucc :=
    Finset.sum_congr rfl fun l _ ↦ Real.coe_toNNReal _ (hnn l)
  rw [hcoe]
  clear hcoe
  cases k with
  | zero => exact j.elim0
  | succ k' =>
    induction j using Fin.induction with
    | zero =>
      have hflt : Finset.univ.filter (· ≤ (0 : Fin (k' + 1))) = {0} := by
        ext l; simp
      rw [hflt, Finset.sum_singleton]
      simp [subIncVec_def]
    | succ j ih =>
      have hflt : Finset.univ.filter (· ≤ j.succ) =
          insert j.succ (Finset.univ.filter (· ≤ j.castSucc)) := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact Fin.le_iff_val_le_val.trans (by
          simp only [Fin.val_succ, Nat.le_succ_iff, Fin.ext_iff]
          exact or_comm)
      have hnot : j.succ ∉ Finset.univ.filter (· ≤ j.castSucc) := by
        simp [Fin.le_iff_val_le_val]
      rw [hflt, Finset.sum_insert hnot, ih]
      have hpos : 0 < j.succ.castSucc.val := Nat.succ_pos j.val
      have hprev : (⟨j.succ.castSucc.val - 1, by omega⟩ : Fin (k' + 2)) = j.castSucc.castSucc := by
        ext; simp
      simp only [subIncVec_def, hpos, ↓reduceDIte, hprev]
      ring

private lemma stablePathMeasure_cylinder_markov_two {d : ℕ}
    (m : ℕ) (r : Fin m → ℝ) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 < t)
    (hr0 : ∀ i, 0 ≤ r i) (hrs : ∀ i, r i ≤ s)
    (A : Fin m → Set (EuclideanSpace ℝ (Fin d))) (hA : ∀ i, MeasurableSet (A i))
    (B : Set (EuclideanSpace ℝ (Fin d))) (hB : MeasurableSet B)
    (x : EuclideanSpace ℝ (Fin d)) :
    (stablePathMeasure d 2 x).real
        {ω | (∀ i, stablePathEval d 2 (r i) ω ∈ A i) ∧ stablePathEval d 2 (s + t) ω ∈ B} =
      ∫ ω in {ω | ∀ i, stablePathEval d 2 (r i) ω ∈ A i},
        (∫ y in B, isotropicStableKernel d 2 t (stablePathEval d 2 s ω) y)
          ∂(stablePathMeasure d 2 x) := by
  let r_nn : Fin m → ℝ≥0 := fun i ↦ ⟨r i, hr0 i⟩
  let s_nn : ℝ≥0 := ⟨s, hs⟩
  let t_nn : ℝ≥0 := ⟨t, ht.le⟩
  have ht_nn : 0 < t_nn := ht
  have hrs_nn : ∀ i, r_nn i ≤ s_nn := hrs
  let E : Set (Fin d → C(ℝ≥0, ℝ)) := {w | ∀ i : Fin m, x + brownianEval d (r_nn i) w ∈ A i}
  have hE : MeasurableSet E := by
    have hEq : E = ⋂ i : Fin m, (fun w ↦ x + brownianEval d (r_nn i) w) ⁻¹' A i := by
      ext w; simp [E]
    rw [hEq]
    exact MeasurableSet.iInter fun i ↦
      ((measurable_const_add x).comp (measurable_brownianEval d (r_nn i))) (hA i)
  let F : (Fin d → C(ℝ≥0, ℝ)) → ℝ :=
    E.indicator fun w ↦ B.indicator (fun _ ↦ (1 : ℝ)) (x + brownianEval d (s_nn + t_nn) w)
  have hF_meas : Measurable F :=
    (measurable_const.indicator
      ((measurable_const_add x |>.comp (measurable_brownianEval d (s_nn + t_nn))) hB)).indicator hE
  have hF_int : Integrable F (wienerMeasureD d) := by
    refine (integrable_const (1 : ℝ)).mono' hF_meas.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
    by_cases hw : w ∈ E
    · rw [show F w = B.indicator (fun _ ↦ (1 : ℝ)) (x + brownianEval d (s_nn + t_nn) w) by
        simp [F, hw]]
      by_cases hB' : x + brownianEval d (s_nn + t_nn) w ∈ B <;> simp [hB']
    · simp [F, hw]
  have hLHS_red : (stablePathMeasure d 2 x).real
        {ω | (∀ i, stablePathEval d 2 (r i) ω ∈ A i) ∧ stablePathEval d 2 (s + t) ω ∈ B} =
      ∫ w, F w ∂(wienerMeasureD d) := by
    let S : Set (StablePathSpace d) :=
      {ω | (∀ i, stablePathEval d 2 (r i) ω ∈ A i) ∧ stablePathEval d 2 (s + t) ω ∈ B}
    have hS : MeasurableSet S := by
      have hEq : S = (⋂ i : Fin m, stablePathEval d 2 (r i) ⁻¹' A i) ∩
          stablePathEval d 2 (s + t) ⁻¹' B := by
        ext ω; simp [S]
      rw [hEq]
      exact (MeasurableSet.iInter fun i ↦ (measurable_stablePathEval d 2 (r i)) (hA i)).inter
        ((measurable_stablePathEval d 2 (s + t)) hB)
    rw [← integral_indicator_one hS, stablePathMeasure_def]
    simp only [lt_irrefl, ↓reduceIte]
    have hS_int : Integrable (S.indicator (1 : StablePathSpace d → ℝ))
        ((Measure.dirac x).prod ((wienerMeasureD d).prod (Measure.dirac (0 : ℚ → ℝ)))) :=
      (integrable_const (1 : ℝ)).indicator hS
    rw [integral_prod _ hS_int, integral_dirac]
    have hS_int2 : Integrable
        (fun q : (Fin d → C(ℝ≥0, ℝ)) × (ℚ → ℝ) ↦
          S.indicator (1 : StablePathSpace d → ℝ) (x, q))
        ((wienerMeasureD d).prod (Measure.dirac (0 : ℚ → ℝ))) :=
      (integrable_const (1 : ℝ)).indicator (hS.preimage measurable_prodMk_left)
    rw [integral_prod _ hS_int2]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only
    rw [integral_dirac]
    by_cases hw : w ∈ E
    · by_cases hBw : x + brownianEval d (s_nn + t_nn) w ∈ B
      · have hmem : (x, (w, (0 : ℚ → ℝ))) ∈ S := by
          refine ⟨fun i ↦ ?_, ?_⟩
          · rw [stablePathEval_two_of_nonneg d (hr0 i)]; exact hw i
          · rw [stablePathEval_two_of_nonneg d (by linarith)]; exact hBw
        simp [F, hw, hBw, hmem]
      · have hmem : (x, (w, (0 : ℚ → ℝ))) ∉ S := by
          intro h
          have h2 := h.2
          rw [stablePathEval_two_of_nonneg d (by linarith)] at h2
          exact hBw h2
        simp [F, hw, hBw, hmem]
    · have hmem : (x, (w, (0 : ℚ → ℝ))) ∉ S := by
        intro h
        exact hw fun i ↦ by
          have hi := h.1 i
          rw [stablePathEval_two_of_nonneg d (hr0 i)] at hi
          exact hi
      simp [F, hw, hmem]
  have hRHS_red : ∫ ω in {ω | ∀ i, stablePathEval d 2 (r i) ω ∈ A i},
        (∫ y in B, isotropicStableKernel d 2 t (stablePathEval d 2 s ω) y)
          ∂(stablePathMeasure d 2 x) =
      ∫ w, E.indicator (fun w ↦
        ∫ y in B, gaussianWholeSpaceKernel t (x + brownianEval d s_nn w) y) w
        ∂(wienerMeasureD d) := by
    let P : Set (StablePathSpace d) := {ω | ∀ i, stablePathEval d 2 (r i) ω ∈ A i}
    have hP : MeasurableSet P := by
      have hEq : P = ⋂ i : Fin m, stablePathEval d 2 (r i) ⁻¹' A i := by ext ω; simp [P]
      rw [hEq]
      exact MeasurableSet.iInter fun i ↦ (measurable_stablePathEval d 2 (r i)) (hA i)
    rw [← integral_indicator hP, stablePathMeasure_def]
    simp only [lt_irrefl, ↓reduceIte]
    have hmeas_g : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦
        ∫ y in B, isotropicStableKernel d 2 t z y) :=
      ((measurable_isotropicStableKernel (d := d) (α := 2) zero_lt_two le_rfl).comp
        (measurable_const.prodMk measurable_id)).stronglyMeasurable.integral_prod_right'.measurable
    have hbd_g : ∀ z : EuclideanSpace ℝ (Fin d),
        ‖∫ y in B, isotropicStableKernel d 2 t z y‖ ≤ 1 := by
      intro z
      rw [Real.norm_of_nonneg (integral_nonneg fun y ↦ isotropicStableKernel_nonneg 2 t z y)]
      exact (setIntegral_le_integral (integrable_isotropicStableKernel zero_lt_two le_rfl ht z)
        (ae_of_all _ fun y ↦ isotropicStableKernel_nonneg 2 t z y)).trans_eq
        (integral_isotropicStableKernel_eq_one zero_lt_two le_rfl ht z)
    have hint1 : Integrable (P.indicator fun ω ↦
        ∫ y in B, isotropicStableKernel d 2 t (stablePathEval d 2 s ω) y)
        ((Measure.dirac x).prod ((wienerMeasureD d).prod (Measure.dirac (0 : ℚ → ℝ)))) :=
      ((integrable_const (1 : ℝ)).mono'
        (hmeas_g.comp (measurable_stablePathEval d 2 s)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ hbd_g _)).indicator hP
    rw [integral_prod _ hint1, integral_dirac]
    have hint2 : Integrable (fun q : (Fin d → C(ℝ≥0, ℝ)) × (ℚ → ℝ) ↦
        P.indicator (fun ω ↦ ∫ y in B, isotropicStableKernel d 2 t (stablePathEval d 2 s ω) y)
          (x, q))
        ((wienerMeasureD d).prod (Measure.dirac (0 : ℚ → ℝ))) :=
      ((integrable_const (1 : ℝ)).mono'
        ((hmeas_g.comp (measurable_stablePathEval d 2 s)).comp
          measurable_prodMk_left).aestronglyMeasurable
        (ae_of_all _ fun q ↦ hbd_g _)).indicator (hP.preimage measurable_prodMk_left)
    rw [integral_prod _ hint2]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only
    rw [integral_dirac]
    by_cases hw : w ∈ E
    · have hmem : (x, (w, (0 : ℚ → ℝ))) ∈ P := fun i ↦ by
        rw [stablePathEval_two_of_nonneg d (hr0 i)]; exact hw i
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hw,
        stablePathEval_two_of_nonneg d hs]
      simp [isotropicStableKernel_two, s_nn]
    · have hmem : (x, (w, (0 : ℚ → ℝ))) ∉ P := fun h ↦ hw fun i ↦ by
        have hi := h i; rw [stablePathEval_two_of_nonneg d (hr0 i)] at hi; exact hi
      rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hw]
  rw [hLHS_red, hRHS_red, integral_wienerMeasureD_gluePathD s_nn hF_meas hF_int]
  refine integral_congr_ae (ae_of_all _ fun w₁ ↦ ?_)
  dsimp only
  have hglue_E : ∀ w₂, gluePathD s_nn w₁ w₂ ∈ E ↔ w₁ ∈ E := fun w₂ ↦ by
    change (∀ i : Fin m, x + brownianEval d (r_nn i) (gluePathD s_nn w₁ w₂) ∈ A i) ↔
      (∀ i : Fin m, x + brownianEval d (r_nn i) w₁ ∈ A i)
    refine forall_congr' fun i ↦ ?_
    rw [brownianEval_gluePathD_of_le (hrs_nn i)]
  by_cases hw₁ : w₁ ∈ E
  · rw [Set.indicator_of_mem hw₁]
    have hae : (fun w₂ ↦ F (gluePathD s_nn w₁ w₂)) =ᵐ[wienerMeasureD d]
        {w₂ | (x + brownianEval d s_nn w₁) + brownianEval d t_nn w₂ ∈ B}.indicator
          (1 : (Fin d → C(ℝ≥0, ℝ)) → ℝ) := by
      filter_upwards [brownianEval_zero_ae d] with w₂ hw₂
      rw [show F (gluePathD s_nn w₁ w₂) =
            B.indicator (fun _ ↦ (1 : ℝ))
              (x + brownianEval d (s_nn + t_nn) (gluePathD s_nn w₁ w₂)) by
        simp [F, (hglue_E w₂).mpr hw₁]]
      rw [brownianEval_gluePathD_of_ge le_self_add w₁ hw₂, add_tsub_cancel_left, ← add_assoc]
      by_cases hmem : (x + brownianEval d s_nn w₁) + brownianEval d t_nn w₂ ∈ B <;>
        simp [hmem]
    have hB_w₂ : MeasurableSet
        {w₂ | (x + brownianEval d s_nn w₁) + brownianEval d t_nn w₂ ∈ B} :=
      ((measurable_const_add _).comp (measurable_brownianEval d t_nn)) hB
    rw [integral_congr_ae hae, integral_indicator_one hB_w₂,
      wienerMeasureD_real_add_brownianEval ht_nn (x + brownianEval d s_nn w₁) hB]
    rfl
  · rw [Set.indicator_of_notMem hw₁]
    have hzero : ∀ w₂, F (gluePathD s_nn w₁ w₂) = 0 := fun w₂ ↦ by
      simp [F, mt (hglue_E w₂).mp hw₁]
    simp [hzero]

private lemma stablePathMeasure_cylinder_markov_lt_two {d : ℕ} {α : ℝ} (hα0 : 0 < α)
    (hαlt : α < 2) (m : ℕ) (r : Fin m → ℝ) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 < t)
    (hr0 : ∀ i, 0 ≤ r i) (hrs : ∀ i, r i ≤ s)
    (A : Fin m → Set (EuclideanSpace ℝ (Fin d))) (hA : ∀ i, MeasurableSet (A i))
    (B : Set (EuclideanSpace ℝ (Fin d))) (hB : MeasurableSet B)
    (x : EuclideanSpace ℝ (Fin d)) :
    (stablePathMeasure d α x).real
        {ω | (∀ i, stablePathEval d α (r i) ω ∈ A i) ∧ stablePathEval d α (s + t) ω ∈ B} =
      ∫ ω in {ω | ∀ i, stablePathEval d α (r i) ω ∈ A i},
        (∫ y in B, isotropicStableKernel d α t (stablePathEval d α s ω) y)
          ∂(stablePathMeasure d α x) := by
  let r_nn : Fin m → ℝ≥0 := fun i ↦ ⟨r i, hr0 i⟩
  let s_nn : ℝ≥0 := ⟨s, hs⟩
  let t_nn : ℝ≥0 := ⟨t, ht.le⟩
  let Tset : Finset ℝ≥0 := Finset.univ.image r_nn ∪ {s_nn}
  have hs_mem : s_nn ∈ Tset := Finset.mem_union_right _ (Finset.mem_singleton_self _)
  let k : ℕ := Tset.card
  have hk_pos : 0 < k := Finset.card_pos.mpr ⟨s_nn, hs_mem⟩
  let u₀ : Fin k ↪o ℝ≥0 := Tset.orderEmbOfFin rfl
  let lastK : Fin k := ⟨k - 1, Nat.sub_lt hk_pos one_pos⟩
  have hu₀_last : u₀ lastK = s_nn := by
    have hmem_range : s_nn ∈ Set.range u₀ := by
      rw [Finset.range_orderEmbOfFin]; exact hs_mem
    obtain ⟨j, hj⟩ := hmem_range
    have hle1 : s_nn ≤ u₀ lastK := by
      rw [← hj]
      exact u₀.monotone (by change j.val ≤ k - 1; omega)
    have hmem_T : u₀ lastK ∈ Tset := by
      have h1 : u₀ lastK ∈ Set.range u₀ := ⟨lastK, rfl⟩
      rw [Finset.range_orderEmbOfFin] at h1
      exact Finset.mem_coe.mp h1
    have hle2 : u₀ lastK ≤ s_nn := by
      rcases Finset.mem_union.mp hmem_T with hr_mem | hs_eq
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hr_mem
        rw [← hi]; exact hrs i
      · rw [Finset.mem_singleton.mp hs_eq]
    exact le_antisymm hle2 hle1
  have hidx_ex : ∀ i : Fin m, ∃ j : Fin k, u₀ j = r_nn i := fun i ↦ by
    have hmem : r_nn i ∈ Set.range u₀ := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    exact hmem
  let idx : Fin m → Fin k := fun i ↦ (hidx_ex i).choose
  have hidx_eq : ∀ i : Fin m, u₀ (idx i) = r_nn i := fun i ↦ (hidx_ex i).choose_spec
  let u : Fin (k + 1) → ℝ≥0 := Fin.snoc u₀ (s_nn + t_nn)
  have hu_cast : ∀ j : Fin k, u j.castSucc = u₀ j := fun j ↦ Fin.snoc_castSucc _ _ j
  have hu_last : u (Fin.last k) = s_nn + t_nn := Fin.snoc_last _ _
  have hu_mono : Monotone u := by
    intro a b
    refine Fin.lastCases (fun hab ↦ ?_) (fun a' hab ↦ ?_) a
    · have hb : b = Fin.last k := le_antisymm (Fin.le_last b) hab
      rw [hb]
    · refine Fin.lastCases (fun _ ↦ ?_) (fun b' hab' ↦ ?_) b hab
      · rw [hu_cast, hu_last]
        have hle : u₀ a' ≤ u₀ lastK := u₀.monotone (by change a'.val ≤ k - 1; omega)
        rw [hu₀_last] at hle
        exact hle.trans le_self_add
      · rw [hu_cast, hu_cast]
        exact u₀.monotone (Fin.castSucc_le_castSucc_iff.mp hab')
  have hstep_last : subTimeStep u (Fin.last k) = t := by
    have hpos : 0 < (Fin.last k).val := hk_pos
    have hprev : (⟨(Fin.last k).val - 1, by omega⟩ : Fin (k + 1)) = lastK.castSucc := by
      ext; simp [lastK]
    simp only [subTimeStep_def, hpos, ↓reduceDIte, hprev, hu_last, hu_cast, hu₀_last]
    change ((s_nn + t_nn : ℝ≥0) : ℝ) - (s_nn : ℝ) = t
    push_cast; simp [s_nn, t_nn]; rfl
  let eSplit := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)
  let φ : (ℚ → ℝ) → ℝ × (Fin k → ℝ) := eSplit ∘ subIncVec u
  have hφ_meas : Measurable φ := eSplit.measurable.comp (measurable_subIncVec u)
  let ν_past : Measure (Fin k → ℝ) :=
    Measure.pi fun j : Fin k ↦ stableSubLaw α (subTimeStep u j.castSucc)
  have hφ_law : (stableSubPathLaw α).map φ = (stableSubLaw α t).prod ν_past := by
    rw [show φ = eSplit ∘ subIncVec u from rfl,
      ← Measure.map_map eSplit.measurable (measurable_subIncVec u),
      map_subIncVec_stableSubPathLaw hα0 hαlt hu_mono]
    have hpi : (fun j : Fin (k + 1) ↦ stableSubMeasure α (subTimeStep u j)) =
        fun j : Fin (k + 1) ↦ stableSubLaw α (subTimeStep u j) := by
      ext j; rw [stableSubLaw_of_mem hα0 hαlt]
    rw [hpi, (measurePreserving_piFinSuccAbove (fun j : Fin (k + 1) ↦
        stableSubLaw α (subTimeStep u j)) (Fin.last k)).map_eq, hstep_last]
    congr 1
    simp only [Fin.succAbove_last, ν_past]
  have hφ_snd_law : (stableSubPathLaw α).map (Prod.snd ∘ φ) = ν_past := by
    rw [← Measure.map_map measurable_snd hφ_meas, hφ_law, Measure.map_snd_prod]
    simp
  let cumNN : Fin k → (Fin k → ℝ) → ℝ≥0 := fun j v ↦
    ∑ l ∈ Finset.univ.filter (· ≤ j), Real.toNNReal (v l)
  let cumS : (Fin k → ℝ) → ℝ≥0 := cumNN lastK
  have hcumNN_meas : ∀ j : Fin k, Measurable (cumNN j) := fun j ↦
    Finset.measurable_sum _ fun l _ ↦
      continuous_real_toNNReal.measurable.comp (measurable_pi_apply l)
  have hcumNN_le : ∀ (j : Fin k) (v : Fin k → ℝ), cumNN j v ≤ cumS v := by
    intro j v
    refine Finset.sum_le_sum_of_subset fun l hl ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    exact hl.trans (by change j.val ≤ k - 1; omega)
  have hcumNN_φ : ∀ (j : Fin k) (η : ℚ → ℝ),
      cumNN j (φ η).2 = subordinatorEval (u₀ j) η := by
    intro j η
    have hsnd : (φ η).2 = fun l : Fin k ↦ subIncVec u η l.castSucc := by
      ext l
      simp [φ, eSplit, MeasurableEquiv.piFinSuccAbove, Fin.init_def]
    rw [hsnd, ← hu_cast j]
    exact sum_subIncVec_eq_subordinatorEval hu_mono η j
  have hcumS_φ : ∀ η : ℚ → ℝ, cumS (φ η).2 = subordinatorEval s_nn η := fun η ↦ by
    simpa [cumS, hu₀_last] using hcumNN_φ lastK η
  have hcumST_φ : ∀ η : ℚ → ℝ,
      cumS (φ η).2 + Real.toNNReal (φ η).1 = subordinatorEval (s_nn + t_nn) η := by
    intro η
    rw [hcumS_φ η]
    have hfst : (φ η).1 = (subordinatorEval (s_nn + t_nn) η : ℝ) -
        (subordinatorEval s_nn η : ℝ) := by
      have h1 : (φ η).1 = subIncVec u η (Fin.last k) := rfl
      have hprev : (⟨k - 1, by omega⟩ : Fin (k + 1)) = lastK.castSucc := rfl
      rw [h1, subIncVec_def]
      simp only [Fin.val_last, hk_pos, ↓reduceDIte, hu_last, hprev, hu_cast, hu₀_last]
    have hdiff_nn : 0 ≤ (subordinatorEval (s_nn + t_nn) η : ℝ) -
        (subordinatorEval s_nn η : ℝ) :=
      sub_nonneg.mpr (NNReal.coe_le_coe.mpr (subordinatorEval_monotone η le_self_add))
    ext
    push_cast
    rw [hfst, Real.coe_toNNReal _ hdiff_nn]
    ring
  let E_pv : Set ((Fin d → C(ℝ≥0, ℝ)) × (Fin k → ℝ)) :=
    {p | ∀ i : Fin m, x + brownianEval d (2 * cumNN (idx i) p.2) p.1 ∈ A i}
  have hE_pv : MeasurableSet E_pv := by
    have hEq : E_pv = ⋂ i : Fin m,
        (fun p : (Fin d → C(ℝ≥0, ℝ)) × (Fin k → ℝ) ↦
          x + brownianEval d (2 * cumNN (idx i) p.2) p.1) ⁻¹' A i := by
      ext p; simp [E_pv]
    rw [hEq]
    exact MeasurableSet.iInter fun i ↦
      ((measurable_const_add x).comp
        ((measurable_uncurry_brownianEval d).comp
          ((measurable_const.mul ((hcumNN_meas (idx i)).comp measurable_snd)).prodMk
            measurable_fst))) (hA i)
  let G : (Fin d → C(ℝ≥0, ℝ)) × (ℝ × (Fin k → ℝ)) → ℝ := fun q ↦
    E_pv.indicator (fun _ ↦ B.indicator (fun _ ↦ (1 : ℝ))
      (x + brownianEval d (2 * (cumS q.2.2 + Real.toNNReal q.2.1)) q.1)) (q.1, q.2.2)
  have hG_meas : Measurable G := by
    let B_set : Set ((Fin d → C(ℝ≥0, ℝ)) × (ℝ × (Fin k → ℝ))) :=
      {q | x + brownianEval d (2 * (cumS q.2.2 + Real.toNNReal q.2.1)) q.1 ∈ B}
    let E_set : Set ((Fin d → C(ℝ≥0, ℝ)) × (ℝ × (Fin k → ℝ))) :=
      {q | (q.1, q.2.2) ∈ E_pv}
    have hB_set : MeasurableSet B_set :=
      ((measurable_const_add x).comp
        ((measurable_uncurry_brownianEval d).comp
          ((measurable_const.mul
            (((hcumNN_meas lastK).comp (measurable_snd.comp measurable_snd)).add
              (continuous_real_toNNReal.measurable.comp
                (measurable_fst.comp measurable_snd)))).prodMk measurable_fst))) hB
    have hE_set : MeasurableSet E_set :=
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)) hE_pv
    have heq : G = (E_set ∩ B_set).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ⟨w, δ, v⟩
      by_cases h1 : (w, v) ∈ E_pv
      · by_cases h2 : x + brownianEval d (2 * (cumS v + Real.toNNReal δ)) w ∈ B <;>
          simp [G, E_set, B_set, h1, h2]
      · simp [G, E_set, B_set, h1]
    rw [heq]
    exact measurable_const.indicator (hE_set.inter hB_set)
  have hG_bdd : ∀ q, ‖G q‖ ≤ 1 := fun ⟨w, δ, v⟩ ↦ by
    by_cases h1 : (w, v) ∈ E_pv
    · by_cases h2 : x + brownianEval d (2 * (cumS v + Real.toNNReal δ)) w ∈ B <;>
        simp [G, h1, h2]
    · simp [G, h1]
  have hLHS_eq : (stablePathMeasure d α x).real
        {ω | (∀ i, stablePathEval d α (r i) ω ∈ A i) ∧ stablePathEval d α (s + t) ω ∈ B} =
      ∫ q, G q ∂((wienerMeasureD d).prod ((stableSubLaw α t).prod ν_past)) := by
    let S : Set (StablePathSpace d) :=
      {ω | (∀ i, stablePathEval d α (r i) ω ∈ A i) ∧ stablePathEval d α (s + t) ω ∈ B}
    have hS : MeasurableSet S := by
      have hEq : S = (⋂ i : Fin m, stablePathEval d α (r i) ⁻¹' A i) ∩
          stablePathEval d α (s + t) ⁻¹' B := by
        ext ω; simp [S]
      rw [hEq]
      exact (MeasurableSet.iInter fun i ↦ (measurable_stablePathEval d α (r i)) (hA i)).inter
        ((measurable_stablePathEval d α (s + t)) hB)
    rw [← integral_indicator_one hS, stablePathMeasure_def]
    simp only [hαlt, ↓reduceIte]
    have hS_int : Integrable (S.indicator (1 : StablePathSpace d → ℝ))
        ((Measure.dirac x).prod ((wienerMeasureD d).prod (stableSubPathLaw α))) :=
      (integrable_const (1 : ℝ)).indicator hS
    rw [integral_prod _ hS_int, integral_dirac]
    have hmap_prod : ((wienerMeasureD d).prod (stableSubPathLaw α)).map (Prod.map id φ) =
        (wienerMeasureD d).prod ((stableSubLaw α t).prod ν_past) := by
      rw [← Measure.map_prod_map _ _ measurable_id hφ_meas, Measure.map_id, hφ_law]
    rw [← hmap_prod, integral_map (measurable_id.prodMap hφ_meas).aemeasurable
      hG_meas.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun ⟨w, η⟩ ↦ ?_)
    have hE_iff : (w, (φ η).2) ∈ E_pv ↔
        ∀ i : Fin m, stablePathEval d α (r i) (x, (w, η)) ∈ A i := by
      change (∀ i : Fin m, x + brownianEval d (2 * cumNN (idx i) (φ η).2) w ∈ A i) ↔ _
      refine forall_congr' fun i ↦ ?_
      rw [hcumNN_φ (idx i) η, hidx_eq i, stablePathEval_of_ne_two_of_nonneg d hαlt.ne (hr0 i)]
    have hB_iff : x + brownianEval d (2 * (cumS (φ η).2 + Real.toNNReal (φ η).1)) w ∈ B ↔
        stablePathEval d α (s + t) (x, (w, η)) ∈ B := by
      rw [hcumST_φ η, stablePathEval_of_ne_two_of_nonneg d hαlt.ne (by linarith)]
      rfl
    dsimp only [Prod.map, id_eq, G]
    by_cases h1 : (w, (φ η).2) ∈ E_pv
    · by_cases h2 : x + brownianEval d (2 * (cumS (φ η).2 + Real.toNNReal (φ η).1)) w ∈ B
      · have hmem : (x, (w, η)) ∈ S := ⟨hE_iff.mp h1, hB_iff.mp h2⟩
        simp [h1, h2, hmem]
      · have hmem : (x, (w, η)) ∉ S := fun h ↦ h2 (hB_iff.mpr h.2)
        simp [h1, h2, hmem]
    · have hmem : (x, (w, η)) ∉ S := fun h ↦ h1 (hE_iff.mpr h.1)
      simp [h1, hmem]
  let H : (Fin d → C(ℝ≥0, ℝ)) × (Fin k → ℝ) → ℝ :=
    E_pv.indicator fun p ↦
      ∫ y in B, isotropicStableKernel d α t (x + brownianEval d (2 * cumS p.2) p.1) y
  have hmeas_pB : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦
      ∫ y in B, isotropicStableKernel d α t z y) :=
    ((measurable_isotropicStableKernel (d := d) hα0 hαlt.le).comp
      (measurable_const.prodMk measurable_id)).stronglyMeasurable.integral_prod_right'.measurable
  have hH_meas : Measurable H :=
    (hmeas_pB.comp ((measurable_const_add x).comp
      ((measurable_uncurry_brownianEval d).comp
        ((measurable_const.mul ((hcumNN_meas lastK).comp measurable_snd)).prodMk
          measurable_fst)))).indicator hE_pv
  have hbd_pB : ∀ z : EuclideanSpace ℝ (Fin d),
      ‖∫ y in B, isotropicStableKernel d α t z y‖ ≤ 1 := fun z ↦ by
    rw [Real.norm_of_nonneg (integral_nonneg fun y ↦ isotropicStableKernel_nonneg α t z y)]
    exact (setIntegral_le_integral (integrable_isotropicStableKernel hα0 hαlt.le ht z)
      (ae_of_all _ fun y ↦ isotropicStableKernel_nonneg α t z y)).trans_eq
      (integral_isotropicStableKernel_eq_one hα0 hαlt.le ht z)
  have hRHS_eq : ∫ ω in {ω | ∀ i, stablePathEval d α (r i) ω ∈ A i},
        (∫ y in B, isotropicStableKernel d α t (stablePathEval d α s ω) y)
          ∂(stablePathMeasure d α x) =
      ∫ p, H p ∂((wienerMeasureD d).prod ν_past) := by
    let P : Set (StablePathSpace d) := {ω | ∀ i, stablePathEval d α (r i) ω ∈ A i}
    have hP : MeasurableSet P := by
      have hEq : P = ⋂ i : Fin m, stablePathEval d α (r i) ⁻¹' A i := by ext ω; simp [P]
      rw [hEq]
      exact MeasurableSet.iInter fun i ↦ (measurable_stablePathEval d α (r i)) (hA i)
    rw [← integral_indicator hP, stablePathMeasure_def]
    simp only [hαlt, ↓reduceIte]
    have hint1 : Integrable (P.indicator fun ω ↦
        ∫ y in B, isotropicStableKernel d α t (stablePathEval d α s ω) y)
        ((Measure.dirac x).prod ((wienerMeasureD d).prod (stableSubPathLaw α))) :=
      ((integrable_const (1 : ℝ)).mono'
        (hmeas_pB.comp (measurable_stablePathEval d α s)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ hbd_pB _)).indicator hP
    rw [integral_prod _ hint1, integral_dirac]
    have hmap_prod2 : ((wienerMeasureD d).prod (stableSubPathLaw α)).map
        (Prod.map id (Prod.snd ∘ φ)) = (wienerMeasureD d).prod ν_past := by
      rw [← Measure.map_prod_map _ _ measurable_id (measurable_snd.comp hφ_meas),
        Measure.map_id, hφ_snd_law]
    rw [← hmap_prod2,
      integral_map (measurable_id.prodMap (measurable_snd.comp hφ_meas)).aemeasurable
        hH_meas.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun ⟨w, η⟩ ↦ ?_)
    have hE_iff : (w, (φ η).2) ∈ E_pv ↔ (x, (w, η)) ∈ P := by
      change (∀ i : Fin m, x + brownianEval d (2 * cumNN (idx i) (φ η).2) w ∈ A i) ↔
        (∀ i : Fin m, stablePathEval d α (r i) (x, (w, η)) ∈ A i)
      refine forall_congr' fun i ↦ ?_
      rw [hcumNN_φ (idx i) η, hidx_eq i, stablePathEval_of_ne_two_of_nonneg d hαlt.ne (hr0 i)]
    dsimp only [Prod.map, Function.comp_def, id_eq, H]
    by_cases h1 : (w, (φ η).2) ∈ E_pv
    · rw [Set.indicator_of_mem (hE_iff.mp h1), Set.indicator_of_mem h1,
        hcumS_φ η, stablePathEval_of_ne_two_of_nonneg d hαlt.ne hs]
    · rw [Set.indicator_of_notMem (mt hE_iff.mpr h1), Set.indicator_of_notMem h1]
  rw [hLHS_eq, hRHS_eq]
  have hG_int : Integrable G ((wienerMeasureD d).prod ((stableSubLaw α t).prod ν_past)) :=
    (integrable_const (1 : ℝ)).mono' hG_meas.aestronglyMeasurable (ae_of_all _ hG_bdd)
  have hH_int : Integrable H ((wienerMeasureD d).prod ν_past) :=
    (integrable_const (1 : ℝ)).mono' hH_meas.aestronglyMeasurable (ae_of_all _ fun p ↦ by
      by_cases hp : p ∈ E_pv
      · rw [show H p = ∫ y in B, isotropicStableKernel d α t
            (x + brownianEval d (2 * cumS p.2) p.1) y by simp [H, hp]]
        exact hbd_pB _
      · simp [H, hp])
  rw [integral_prod_symm G hG_int, integral_prod_symm H hH_int]
  have houter_int : Integrable (fun q : ℝ × (Fin k → ℝ) ↦
      ∫ w, G (w, q) ∂(wienerMeasureD d)) ((stableSubLaw α t).prod ν_past) :=
    hG_int.swap.integral_prod_left
  rw [integral_prod_symm _ houter_int]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  dsimp only
  have hδ_pos : ∀ᵐ δ ∂(stableSubLaw α t), 0 < δ := by
    rw [stableSubLaw_of_mem hα0 hαlt, ae_iff]
    have hpre : {δ : ℝ | ¬ 0 < δ} = Iic 0 := by ext δ; simp
    rw [hpre, stableSubMeasure_eq_withDensity hα0 hαlt ht, withDensity_apply _ measurableSet_Iic]
    refine setLIntegral_eq_zero measurableSet_Iic fun δ hδ ↦ ?_
    simp [stableSubDensity_of_nonpos_right hα0 hαlt t hδ]
  have hinner_eq : (fun δ : ℝ ↦ ∫ w, G (w, (δ, v)) ∂(wienerMeasureD d)) =ᵐ[stableSubLaw α t]
      fun δ : ℝ ↦ ∫ w₁, E_pv.indicator (fun p ↦
        ∫ y in B, gaussianWholeSpaceKernel (2 * δ)
          (x + brownianEval d (2 * cumS p.2) p.1) y) (w₁, v) ∂(wienerMeasureD d) := by
    filter_upwards [hδ_pos] with δ hδ
    have hGv_meas : Measurable (fun w ↦ G (w, (δ, v))) :=
      hG_meas.comp (measurable_id.prodMk measurable_const)
    have hGv_int : Integrable (fun w ↦ G (w, (δ, v))) (wienerMeasureD d) :=
      (integrable_const (1 : ℝ)).mono' hGv_meas.aestronglyMeasurable
        (ae_of_all _ fun w ↦ hG_bdd _)
    rw [integral_wienerMeasureD_gluePathD (2 * cumS v) hGv_meas hGv_int]
    refine integral_congr_ae (ae_of_all _ fun w₁ ↦ ?_)
    dsimp only
    have hglue_E : ∀ w₂, (gluePathD (2 * cumS v) w₁ w₂, v) ∈ E_pv ↔ (w₁, v) ∈ E_pv := fun w₂ ↦ by
      change (∀ i : Fin m, x + brownianEval d (2 * cumNN (idx i) v)
          (gluePathD (2 * cumS v) w₁ w₂) ∈ A i) ↔
        (∀ i : Fin m, x + brownianEval d (2 * cumNN (idx i) v) w₁ ∈ A i)
      refine forall_congr' fun i ↦ ?_
      rw [brownianEval_gluePathD_of_le (mul_le_mul_of_nonneg_left (hcumNN_le (idx i) v) zero_le)]
    by_cases hw₁ : (w₁, v) ∈ E_pv
    · rw [Set.indicator_of_mem hw₁]
      have h2δ_nn : 0 < 2 * Real.toNNReal δ :=
        mul_pos two_pos (Real.toNNReal_pos.mpr hδ)
      have hae_w₂ : (fun w₂ ↦ G (gluePathD (2 * cumS v) w₁ w₂, (δ, v))) =ᵐ[wienerMeasureD d]
          {w₂ | (x + brownianEval d (2 * cumS v) w₁) +
              brownianEval d (2 * Real.toNNReal δ) w₂ ∈ B}.indicator
                (1 : (Fin d → C(ℝ≥0, ℝ)) → ℝ) := by
        filter_upwards [brownianEval_zero_ae d] with w₂ hw₂
        have hmem_E := (hglue_E w₂).mpr hw₁
        have hmul : 2 * (cumS v + Real.toNNReal δ) = 2 * cumS v + 2 * Real.toNNReal δ := by ring
        rw [show G (gluePathD (2 * cumS v) w₁ w₂, (δ, v)) =
              B.indicator (fun _ ↦ (1 : ℝ))
                (x + brownianEval d (2 * (cumS v + Real.toNNReal δ))
                  (gluePathD (2 * cumS v) w₁ w₂)) by simp [G, hmem_E],
          hmul, brownianEval_gluePathD_of_ge le_self_add w₁ hw₂, add_tsub_cancel_left, ← add_assoc]
        by_cases hB' : (x + brownianEval d (2 * cumS v) w₁) +
            brownianEval d (2 * Real.toNNReal δ) w₂ ∈ B <;> simp [hB']
      have hB_w₂ : MeasurableSet {w₂ | (x + brownianEval d (2 * cumS v) w₁) +
          brownianEval d (2 * Real.toNNReal δ) w₂ ∈ B} :=
        ((measurable_const_add _).comp (measurable_brownianEval d (2 * Real.toNNReal δ))) hB
      rw [integral_congr_ae hae_w₂, integral_indicator_one hB_w₂,
        wienerMeasureD_real_add_brownianEval h2δ_nn (x + brownianEval d (2 * cumS v) w₁) hB]
      have hcoe_2δ : ((2 * Real.toNNReal δ : ℝ≥0) : ℝ) = 2 * δ := by
        push_cast; rw [Real.coe_toNNReal δ hδ.le]
      rw [hcoe_2δ]
    · rw [Set.indicator_of_notMem hw₁]
      have hzero : ∀ w₂, G (gluePathD (2 * cumS v) w₁ w₂, (δ, v)) = 0 := fun w₂ ↦ by
        simp [G, mt (hglue_E w₂).mp hw₁]
      simp [hzero]
  rw [integral_congr_ae hinner_eq]
  let K : ℝ × (Fin d → C(ℝ≥0, ℝ)) → ℝ := fun p ↦
    E_pv.indicator (fun q ↦
      ∫ y in B, gaussianWholeSpaceKernel (2 * p.1) (x + brownianEval d (2 * cumS q.2) q.1) y)
      (p.2, v)
  have hK_meas : Measurable K := by
    have hg : Measurable (fun q : (ℝ × (Fin d → C(ℝ≥0, ℝ))) × EuclideanSpace ℝ (Fin d) ↦
        gaussianWholeSpaceKernel (2 * q.1.1)
          (x + brownianEval d (2 * cumS v) q.1.2) q.2) := by
      have h1 := (measurable_isotropicStableKernel (d := d) (α := 2) zero_lt_two le_rfl).comp
        (((measurable_fst.comp measurable_fst).const_mul (2 : ℝ)).prodMk
          (((measurable_const_add x).comp
            ((measurable_brownianEval d (2 * cumS v)).comp
              (measurable_snd.comp measurable_fst))).prodMk measurable_snd))
      simpa only [isotropicStableKernel_two, Function.comp_def] using h1
    have hint_m : Measurable (fun p : ℝ × (Fin d → C(ℝ≥0, ℝ)) ↦
        ∫ y in B, gaussianWholeSpaceKernel (2 * p.1)
          (x + brownianEval d (2 * cumS v) p.2) y) :=
      hg.stronglyMeasurable.integral_prod_right'.measurable
    let E_p : Set (ℝ × (Fin d → C(ℝ≥0, ℝ))) := {p | (p.2, v) ∈ E_pv}
    have hE_p : MeasurableSet E_p :=
      (measurable_snd.prodMk measurable_const) hE_pv
    have heq : K = E_p.indicator (fun p ↦
        ∫ y in B, gaussianWholeSpaceKernel (2 * p.1)
          (x + brownianEval d (2 * cumS v) p.2) y) := by
      ext ⟨δ, w₁⟩
      by_cases hw₁ : (w₁, v) ∈ E_pv <;> simp [K, E_p, hw₁]
    rw [heq]
    exact hint_m.indicator hE_p
  have hK_int : Integrable K ((stableSubLaw α t).prod (wienerMeasureD d)) := by
    refine (integrable_const (1 : ℝ)).mono' hK_meas.aestronglyMeasurable
      (ae_of_all _ fun ⟨δ, w₁⟩ ↦ ?_)
    by_cases hw₁ : (w₁, v) ∈ E_pv
    · rw [show K (δ, w₁) = ∫ y in B, gaussianWholeSpaceKernel (2 * δ)
            (x + brownianEval d (2 * cumS v) w₁) y by simp [K, hw₁],
        Real.norm_of_nonneg (integral_nonneg fun y ↦ gaussianWholeSpaceKernel_nonneg _ _ _)]
      by_cases hδ : 0 < δ
      · have h2δ : 0 < 2 * δ := by positivity
        have hint : Integrable (fun y ↦ gaussianWholeSpaceKernel (2 * δ)
            (x + brownianEval d (2 * cumS v) w₁) y) volume := by
          have h1 := integrable_isotropicStableKernel (d := d) (α := 2) zero_lt_two le_rfl h2δ
            (x + brownianEval d (2 * cumS v) w₁)
          simpa only [isotropicStableKernel_two] using h1
        exact (setIntegral_le_integral hint
          (ae_of_all _ fun y ↦ gaussianWholeSpaceKernel_nonneg _ _ _)).trans_eq
          (integral_gaussianWholeSpaceKernel_eq_one h2δ _)
      · have h2δ : 2 * δ ≤ 0 := by linarith
        simp [gaussianWholeSpaceKernel_of_nonpos h2δ]
    · simp [K, hw₁]
  rw [show (∫ δ, (∫ w₁, E_pv.indicator (fun p ↦
        ∫ y in B, gaussianWholeSpaceKernel (2 * δ)
          (x + brownianEval d (2 * cumS p.2) p.1) y) (w₁, v) ∂(wienerMeasureD d))
        ∂(stableSubLaw α t)) =
      ∫ δ, (∫ w₁, K (δ, w₁) ∂(wienerMeasureD d)) ∂(stableSubLaw α t) from rfl,
    integral_integral_swap hK_int]
  refine integral_congr_ae (ae_of_all _ fun w₁ ↦ ?_)
  dsimp only
  by_cases hw₁ : (w₁, v) ∈ E_pv
  · simp only [K, H, Set.indicator_of_mem hw₁]
    exact setIntegral_subordinator_gaussian hα0 hαlt ht (x + brownianEval d (2 * cumS v) w₁) hB
  · simp [K, H, Set.indicator_of_notMem hw₁]

/-- Finite-cylinder Markov transition law for `stablePathMeasure` and `stablePathEval` with
transition density `isotropicStableKernel`. -/
theorem stablePathMeasure_cylinder_markov {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (m : ℕ) (r : Fin m → ℝ) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 < t)
    (hr0 : ∀ i, 0 ≤ r i) (hrs : ∀ i, r i ≤ s)
    (A : Fin m → Set (EuclideanSpace ℝ (Fin d))) (hA : ∀ i, MeasurableSet (A i))
    (B : Set (EuclideanSpace ℝ (Fin d))) (hB : MeasurableSet B)
    (x : EuclideanSpace ℝ (Fin d)) :
    (stablePathMeasure d α x).real
        {ω | (∀ i, stablePathEval d α (r i) ω ∈ A i) ∧ stablePathEval d α (s + t) ω ∈ B} =
      ∫ ω in {ω | ∀ i, stablePathEval d α (r i) ω ∈ A i},
        (∫ y in B, isotropicStableKernel d α t (stablePathEval d α s ω) y)
          ∂(stablePathMeasure d α x) := by
  rcases hα2.eq_or_lt with rfl | hαlt
  · exact stablePathMeasure_cylinder_markov_two m r s t hs ht hr0 hrs A hA B hB x
  · exact stablePathMeasure_cylinder_markov_lt_two hα0 hαlt m r s t hs ht hr0 hrs A hA B hB x

/-- One-time marginal transition law: $\mathbb{P}_x(X_t \in B) = \int_B p(t, x, y)\,dy$ for all
$t > 0$ and Borel $B \subseteq \mathbb{R}^d$. -/
theorem stablePathMeasure_eval_law {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    {t : ℝ} (ht : 0 < t) {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B)
    (x : EuclideanSpace ℝ (Fin d)) :
    (stablePathMeasure d α x).real {ω | stablePathEval d α t ω ∈ B} =
      ∫ y in B, isotropicStableKernel d α t x y := by
  have hcyl := stablePathMeasure_cylinder_markov (d := d) hα0 hα2 0 Fin.elim0 0 t le_rfl ht
    (fun i ↦ i.elim0) (fun i ↦ i.elim0) Fin.elim0 (fun i ↦ i.elim0) B hB x
  simp only [IsEmpty.forall_iff, true_and, zero_add, Set.ofPred_true, Measure.restrict_univ] at hcyl
  rw [hcyl]
  have hae : (fun ω ↦ ∫ y in B, isotropicStableKernel d α t (stablePathEval d α 0 ω) y)
      =ᵐ[stablePathMeasure d α x] fun _ ↦ ∫ y in B, isotropicStableKernel d α t x y := by
    filter_upwards [stablePathEval_zero_ae hα0 hα2 x] with ω hω
    rw [hω]
  rw [integral_congr_ae hae, integral_const]
  simp

end StableProcess

end ProbabilityTheory

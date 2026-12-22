module

public import PaperLib.NumericalAnalysis.SphericalDesign.SphereSobolevWce
public import TauCeti.Geometry.Euclidean.Circle

import PaperLib.NumericalAnalysis.Quadrature.SphericalDesign.SobolevKernelFormula
import PaperLib.NumericalAnalysis.Quadrature.SphericalDesign.ZonalHarmonicBounds
import PaperLib.NumericalAnalysis.SphericalDesign.KuijlaarsSaff
import Mathlib.Analysis.PSeries
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Asymptotics.Sum.Rpow
import TauCeti.Analysis.PSeries.Tail
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Jittered QMC Error Bounds in Spherical Sobolev Spaces

Establishes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) base-case,
hypothesis-sharpness, and optimal two-sided Brauchart–Saff–Sloan–Womersley jittered quasi-Monte
Carlo error bounds on $S^d$ over the worst-case squared Sobolev quadrature error
(`Quadrature.sphereSobolevWceSq`) and root-mean-square error (`Quadrature.qmcJitteredRmse`)
imported from `PaperLib.NumericalAnalysis.SphericalDesign.SphereSobolevWce`:

1. **Base case and hypothesis-sharpness witnesses**:
   single-cell lower bound `Quadrature.qmcJitteredRmse_base_one` ($N = 1$, $d \ge 1$, $s > d/2$),
   nonexistence of $3$-cell area-regular partitions on $S^0$
   (`Quadrature.not_exists_areaRegularPartition_zero_three`), and circle Sobolev-$H^2$ lower bound
   and upper-rate refutation (`Quadrature.qmcJitteredRmse_equalArcPartition_sobolev_two_lower`,
   `Quadrature.not_qmcJitteredRmse_upper_bound_circle_sobolev_two`) showing sharpness of
   $s < d/2 + 1$.
2. **Brauchart–Saff–Sloan–Womersley jittered QMC error bounds**:
   two-sided optimal rate $N^{-s/d}$ for $d \ge 1$ and $d/2 < s < d/2 + 1$
   (`Quadrature.brauchart_qmc_jittered_error_bounds`) proved unconditionally via the reproducing-
   kernel mode decomposition (`SobolevKernelFormula`) and zonal-harmonic oscillation / flat-top
   kernel bounds (`ZonalHarmonicBounds`), together with explicit existence via Kuijlaars–Saff
   partitions (`Quadrature.exists_jittered_qmc_error_bounds`).

## Main results

* `Quadrature.qmcJitteredRmse_base_one`, `Quadrature.not_exists_areaRegularPartition_zero_three`,
  `Quadrature.equalArcPartition`, `Quadrature.isAreaRegularPartition_equalArcPartition`,
  `Quadrature.partitionNorm_equalArcPartition_le`,
  `Quadrature.qmcJitteredRmse_equalArcPartition_sobolev_two_lower`,
  `Quadrature.not_qmcJitteredRmse_upper_bound_circle_sobolev_two`.
* `Quadrature.brauchart_qmc_jittered_error_bounds`, `Quadrature.exists_jittered_qmc_error_bounds`.

## References

* J. S. Brauchart, E. B. Saff, I. H. Sloan, and R. S. Womersley,
  *QMC designs: optimal order Quasi Monte Carlo integration schemes on the sphere*,
  Math. Comp. **83** (2014), no. 290, 2821–2851, doi:10.1090/S0025-5718-2014-02839-1.
* Weibo Fu, Guanyang Wang, Jun Yan, *On the Minimax Spherical Designs*, arXiv:2102.04599 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory Metric PaperLib.Quadrature ProbabilityTheory Set
open TauCeti TauCeti.Probability
open scoped ENNReal MvPolynomial RealInnerProductSpace Topology

namespace Quadrature

/-! ### 1. Base Case (`N = 1`) and Hypothesis-Sharpness Counterexamples Under Standard Axioms -/

section BaseAndSharpness

private noncomputable def coordZeroC (d : ℕ) (c : ℝ) : C(UnitSphere d, ℝ) :=
  c • MvPolynomial.sphereEval (MvPolynomial.X 0)

private lemma coordZeroC_apply (d : ℕ) (c : ℝ) (x : UnitSphere d) :
    coordZeroC d c x = c * (x : EuclideanSpace ℝ (Fin (d + 1))) 0 := by
  simp [coordZeroC, MvPolynomial.sphereEval_apply]

private lemma integral_coordZeroC {d : ℕ} (c : ℝ) :
    ∫ y, coordZeroC d c y ∂(sphereProbMeasure d) = 0 := by
  have hmean : ∫ y : UnitSphere d, (y : EuclideanSpace ℝ (Fin (d + 1))) 0 ∂(sphereProbMeasure d) =
      0 := by
    rw [sphereProbMeasure_def]
    have hcoe := integral_coe_uniformSphereMeasure (E := EuclideanSpace ℝ (Fin (d + 1)))
    have hint_vec : Integrable (fun y : UnitSphere d ↦ (y : EuclideanSpace ℝ (Fin (d + 1))))
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
      continuous_subtypeVal.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hclm := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (d + 1))).integral_comp_comm hint_vec
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v 0) hcoe
    simp only [PiLp.zero_apply] at h0
    exact hclm.trans h0
  have hfun : (fun y : UnitSphere d ↦ coordZeroC d c y) =
      fun y : UnitSphere d ↦ c * (y : EuclideanSpace ℝ (Fin (d + 1))) 0 :=
    funext (coordZeroC_apply d c)
  rw [hfun, integral_const_mul, hmean, mul_zero]

private lemma coordZeroC_mem_harmonic (d : ℕ) (c : ℝ) :
    ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ
        (coordZeroC d c) ∈
      MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) 1 := by
  have hX : (MvPolynomial.X (0 : Fin (d + 1)) : MvPolynomial (Fin (d + 1)) ℝ) ∈
      MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ 1 := by
    rw [MvPolynomial.harmonicSubmodule_eq_of_le_one le_rfl, MvPolynomial.mem_homogeneousSubmodule]
    exact MvPolynomial.isHomogeneous_X ℝ 0
  have hY : MvPolynomial.sphereEval (MvPolynomial.X (0 : Fin (d + 1))) ∈
      MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) 1 :=
    MvPolynomial.sphereEval_mem_sphericalHarmonicSubmodule hX
  rw [MvPolynomial.mem_sphericalHarmonicLpSubmodule_iff]
  refine ⟨c • MvPolynomial.sphereEval (MvPolynomial.X (0 : Fin (d + 1))),
    Submodule.smul_mem _ c hY, ?_⟩
  rfl

private lemma norm_sq_toLp_coordZeroC (d : ℕ) (c : ℝ) :
    ‖ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ
        (coordZeroC d c)‖ ^ 2 = c ^ 2 / ((d : ℝ) + 1) := by
  let μ := uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))
  let e₀ : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single 0 1
  have hin (y : UnitSphere d) : (y : EuclideanSpace ℝ (Fin (d + 1))) 0 = ⟪e₀, y.val⟫ := by
    simp [e₀, EuclideanSpace.inner_single_left]
  have hsq : ‖ContinuousMap.toLp 2 μ ℝ (coordZeroC d c)‖ ^ 2 =
      ∫ y, coordZeroC d c y * coordZeroC d c y ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(coordZeroC d c).coeFn_toAEEqFun μ] with y hy
    change ⟪((coordZeroC d c).toAEEqFun μ) y, ((coordZeroC d c).toAEEqFun μ) y⟫ = _
    rw [hy, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, sq]
  rw [hsq]
  have hfun : (fun y : UnitSphere d ↦ coordZeroC d c y * coordZeroC d c y) =
      fun y ↦ c ^ 2 * (⟪e₀, y.val⟫ * ⟪e₀, y.val⟫) := by
    funext y
    rw [coordZeroC_apply, hin]
    ring
  rw [hfun, integral_const_mul, TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure,
    finrank_euclideanSpace_fin]
  have he₀ : ⟪e₀, e₀⟫ = 1 := by simp [e₀]
  rw [he₀, Nat.cast_add, Nat.cast_one]
  ring

private lemma sphereSobolevNorm_coordZeroC_normed (d : ℕ) (s : ℝ) :
    let c := Real.sqrt (((d : ℝ) + 1) / 2)
    MvPolynomial.HasSphereSobolev (Fin (d + 1)) s
      (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ
        (coordZeroC d c)) ∧
    MvPolynomial.sphereSobolevNorm (Fin (d + 1)) s
      (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ
        (coordZeroC d c)) = 1 := by
  intro c
  have hmem := coordZeroC_mem_harmonic d c
  refine ⟨MvPolynomial.mem_sphereSobolevLpSubmodule_of_mem_harmonic hmem, ?_⟩
  rw [MvPolynomial.sphereSobolevNorm_def, MvPolynomial.sphereSobolevNormSq_of_mem_harmonic hmem,
    norm_sq_toLp_coordZeroC]
  have hc_sq : c ^ 2 = ((d : ℝ) + 1) / 2 := Real.sq_sqrt (by positivity)
  have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  simp only [Nat.cast_one, Real.one_rpow]
  rw [hc_sq]
  have hprod : ((1 : ℝ) + 1) * (((d : ℝ) + 1) / 2 / ((d : ℝ) + 1)) = 1 := by
    field_simp [hd_pos.ne']
    norm_num
  rw [hprod, Real.sqrt_one]

/-- **Base Case (`N = 1`)** under standard Lean axioms: for every sphere dimension $d \ge 1$,
every Sobolev order $s > d / 2$, and every $1$-cell area-regular partition `R` of $S^d$,
`qmcJitteredRmse d 1 s R ≥ 1 / √2`. -/
theorem qmcJitteredRmse_base_one {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (R : Fin 1 → Set (UnitSphere d)) (hR : IsAreaRegularPartition d 1 R) :
    1 / Real.sqrt 2 ≤ qmcJitteredRmse d 1 s R := by
  have hR0 : R 0 = Set.univ := by
    have hu := hR.iUnion_eq_univ
    ext x
    simp only [Set.mem_univ, iff_true]
    have hx : x ∈ ⋃ i : Fin 1, R i := hu.symm ▸ Set.mem_univ x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    fin_cases i
    exact hi
  have hmeas : jitteredSampleMeasure d 1 R =
      (sphereProbMeasure d).map (MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ UnitSphere d)).symm := by
    let e := MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ UnitSphere d)
    have hmp : MeasurePreserving e (jitteredSampleMeasure d 1 R) (sphereProbMeasure d) := by
      have h0 : ProbabilityTheory.cond (sphereProbMeasure d) (R 0) = sphereProbMeasure d := by
        rw [hR0, ProbabilityTheory.cond_univ]
      have hpi : jitteredSampleMeasure d 1 R =
          Measure.pi (fun _ : Fin 1 ↦ sphereProbMeasure d) := by
        rw [jitteredSampleMeasure_def]
        congr 1
        funext i
        fin_cases i
        exact h0
      rw [hpi]
      exact measurePreserving_piUnique (fun _ : Fin 1 ↦ sphereProbMeasure d)
    exact (MeasurePreserving.symm e hmp).map_eq.symm
  let c : ℝ := Real.sqrt (((d : ℝ) + 1) / 2)
  let g : C(UnitSphere d, ℝ) := coordZeroC d c
  obtain ⟨hg_sob, hg_norm⟩ := sphereSobolevNorm_coordZeroC_normed d s
  have hpt (u : Fin 1 → UnitSphere d) : g (u 0) ^ 2 ≤ sphereSobolevWceSq d 1 s u := by
    have hle := le_sphereSobolevWceSq_of_mem hd hs (u := u) hg_sob hg_norm.le
    simpa [g, c, Fin.sum_univ_one, integral_coordZeroC] using hle
  have hint_g : Integrable (fun u : Fin 1 → UnitSphere d ↦ g (u 0) ^ 2)
      (jitteredSampleMeasure d 1 R) :=
    ((g.continuous.comp (continuous_apply 0)).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_wce : Integrable (sphereSobolevWceSq d 1 s) (jitteredSampleMeasure d 1 R) :=
    integrable_sphereSobolevWceSq hd hs le_rfl R
  have hint_le : ∫ u, g (u 0) ^ 2 ∂(jitteredSampleMeasure d 1 R) ≤
      ∫ u, sphereSobolevWceSq d 1 s u ∂(jitteredSampleMeasure d 1 R) :=
    integral_mono hint_g hint_wce hpt
  have hint_eval : ∫ u, g (u 0) ^ 2 ∂(jitteredSampleMeasure d 1 R) = 1 / 2 := by
    let e := (MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ UnitSphere d)).symm
    have hcomp (x : UnitSphere d) : g ((e x) 0) ^ 2 = g x * g x := by simp [e, sq]
    have hcont : Continuous (fun u : Fin 1 → UnitSphere d ↦ g (u 0) ^ 2) := by fun_prop
    rw [hmeas, integral_map e.measurable.aemeasurable hcont.aestronglyMeasurable]
    simp_rw [hcomp]
    have hinner : ∫ x, g x * g x ∂(sphereProbMeasure d) =
        ‖ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g‖ ^ 2 := by
      rw [sphereProbMeasure_def, ← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [g.coeFn_toAEEqFun (uniformSphereMeasure _)] with y hy
      change _ = ⟪(g.toAEEqFun (uniformSphereMeasure _)) y,
        (g.toAEEqFun (uniformSphereMeasure _)) y⟫
      rw [hy, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, sq]
    rw [hinner, norm_sq_toLp_coordZeroC]
    have hc_sq : c ^ 2 = ((d : ℝ) + 1) / 2 := Real.sq_sqrt (by positivity)
    have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    rw [hc_sq]
    field_simp [hd_pos.ne']
  have hsqrt : Real.sqrt (1 / 2) ≤ qmcJitteredRmse d 1 s R := by
    rw [qmcJitteredRmse_def]
    exact Real.sqrt_le_sqrt (hint_eval ▸ hint_le)
  have h12 : 1 / Real.sqrt 2 = Real.sqrt (1 / 2) := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  exact h12.symm ▸ hsqrt

/-- **Dimension Sharpness (`1 ≤ d`)** under standard Lean axioms: on the $0$-sphere
$S^0 = \{\pm 1\}$, no $3$-cell area-regular partition exists. -/
theorem not_exists_areaRegularPartition_zero_three :
    ¬ ∃ R : Fin 3 → Set (UnitSphere 0), IsAreaRegularPartition 0 3 R := by
  rintro ⟨R, hR⟩
  let e₀ : UnitSphere 0 := ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  let e₀_neg : UnitSphere 0 :=
    ⟨-e₀.val, mem_sphere_zero_iff_norm.mpr (by simp [mem_sphere_zero_iff_norm.mp e₀.property])⟩
  have hne : e₀ ≠ e₀_neg := by
    intro heq
    have h0 := congrArg (fun z : UnitSphere 0 ↦ (z : EuclideanSpace ℝ (Fin 1)) 0) heq
    simp [e₀, e₀_neg] at h0
    linarith
  have hall (x : UnitSphere 0) : x = e₀ ∨ x = e₀_neg := by
    have hn : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one] at hn
    simp only [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs] at hn
    rcases abs_eq zero_le_one |>.mp hn with h1 | h1
    · left; ext i; fin_cases i; simp [e₀, h1]
    · right; ext i; fin_cases i; simp [e₀, e₀_neg, h1]
  let negS : UnitSphere 0 → UnitSphere 0 := fun y ↦
    ⟨-y.val, mem_sphere_zero_iff_norm.mpr (by simp [mem_sphere_zero_iff_norm.mp y.property])⟩
  have hantip : (sphereProbMeasure 0).map negS = sphereProbMeasure 0 := by
    rw [sphereProbMeasure_def]
    exact (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 1))).map_uniformSphereMeasure
  have hmeas_eq : sphereProbMeasure 0 {e₀_neg} = sphereProbMeasure 0 {e₀} := by
    have hpre : negS ⁻¹' {e₀_neg} = {e₀} := by
      ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, negS, e₀_neg, e₀]
      exact ⟨fun h ↦ neg_inj.mp h, fun h ↦ by rw [h]⟩
    calc sphereProbMeasure 0 {e₀_neg}
        = ((sphereProbMeasure 0).map negS) {e₀_neg} := by rw [hantip]
      _ = sphereProbMeasure 0 (negS ⁻¹' {e₀_neg}) :=
          Measure.map_apply (continuous_subtypeVal.neg.subtype_mk _).measurable
            (measurableSet_singleton _)
      _ = sphereProbMeasure 0 {e₀} := by rw [hpre]
  have huniv : ({e₀} : Set (UnitSphere 0)) ∪ {e₀_neg} = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact hall x
  have hsum : (sphereProbMeasure 0).real {e₀} + (sphereProbMeasure 0).real {e₀_neg} = 1 := by
    have hdisj : Disjoint ({e₀} : Set (UnitSphere 0)) {e₀_neg} :=
      Set.disjoint_singleton.mpr hne
    rw [← measureReal_union hdisj (measurableSet_singleton _), huniv, probReal_univ]
  have hhalf1 : (sphereProbMeasure 0).real {e₀} = 1 / 2 := by
    have hreal_eq : (sphereProbMeasure 0).real {e₀_neg} = (sphereProbMeasure 0).real {e₀} := by
      simp [Measure.real, hmeas_eq]
    linarith
  have hhalf2 : (sphereProbMeasure 0).real {e₀_neg} = 1 / 2 := by
    have hreal_eq : (sphereProbMeasure 0).real {e₀_neg} = (sphereProbMeasure 0).real {e₀} := by
      simp [Measure.real, hmeas_eq]
    linarith
  have hm0 := hR.measureReal_eq 0
  by_cases h1 : e₀ ∈ R 0 <;> by_cases h2 : e₀_neg ∈ R 0
  · have hR_univ : R 0 = Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true]
      rcases hall x with rfl | rfl <;> assumption
    rw [hR_univ, probReal_univ] at hm0
    norm_num at hm0
  · have hR_e0 : R 0 = {e₀} := by
      ext x
      simp only [Set.mem_singleton_iff]
      constructor
      · intro hx; rcases hall x with rfl | rfl
        · rfl
        · exact absurd hx h2
      · rintro rfl; exact h1
    rw [hR_e0, hhalf1] at hm0
    norm_num at hm0
  · have hR_neg : R 0 = {e₀_neg} := by
      ext x
      simp only [Set.mem_singleton_iff]
      constructor
      · intro hx; rcases hall x with rfl | rfl
        · exact absurd hx h1
        · rfl
      · rintro rfl; exact h2
    rw [hR_neg, hhalf2] at hm0
    norm_num at hm0
  · have hR_empty : R 0 = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      rcases hall x with rfl | rfl <;> contradiction
    rw [hR_empty, measureReal_empty] at hm0
    norm_num at hm0

/-- Canonical $N$-cell equal-arc partition of the unit circle $S^1$. -/
def equalArcPartition (N : ℕ) (i : Fin N) : Set (UnitSphere 1) :=
  TauCeti.circleSphereHomeomorph ''
    (((↑) : ℝ → AddCircle (2 * Real.pi)) ''
      Set.Icc (2 * Real.pi * (i : ℝ) / (N : ℝ))
        (2 * Real.pi * ((i : ℝ) + 1) / (N : ℝ)))

/-- Definitional unfolding of `Quadrature.equalArcPartition`. -/
theorem equalArcPartition_def (N : ℕ) (i : Fin N) :
    equalArcPartition N i =
      TauCeti.circleSphereHomeomorph ''
        (((↑) : ℝ → AddCircle (2 * Real.pi)) ''
          Set.Icc (2 * Real.pi * (i : ℝ) / (N : ℝ))
            (2 * Real.pi * ((i : ℝ) + 1) / (N : ℝ))) := by
  rfl

private lemma equalArcPartition_endpoints {N : ℕ} (hN : 1 ≤ N) (i : Fin N) :
    0 ≤ 2 * Real.pi * (i : ℝ) / (N : ℝ) ∧
      2 * Real.pi * (i : ℝ) / (N : ℝ) < 2 * Real.pi * ((i : ℝ) + 1) / (N : ℝ) ∧
      2 * Real.pi * ((i : ℝ) + 1) / (N : ℝ) ≤ 2 * Real.pi := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine ⟨by positivity, ?_, ?_⟩
  · refine div_lt_div_of_pos_right ?_ hN_pos
    nlinarith [Real.pi_pos]
  · rw [div_le_iff₀ hN_pos]
    have hi1 : (i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast i.isLt
    nlinarith [Real.pi_pos]

private lemma equalArcPartition_setIntegral_eq {N : ℕ} (hN : 1 ≤ N) (i : Fin N)
    {f : UnitSphere 1 → ℝ} (hf : Continuous f) :
    ∫ x in equalArcPartition N i, f x ∂(sphereProbMeasure 1) =
      (2 * Real.pi)⁻¹ *
        ∫ θ in (2 * Real.pi * (i : ℝ) / (N : ℝ))..(2 * Real.pi * ((i : ℝ) + 1) / (N : ℝ)),
          f (TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * Real.pi))) := by
  let a : ℝ := 2 * Real.pi * (i : ℝ) / (N : ℝ)
  let b : ℝ := 2 * Real.pi * ((i : ℝ) + 1) / (N : ℝ)
  obtain ⟨ha0, hab, hb2pi⟩ := equalArcPartition_endpoints hN i
  change ∫ x in equalArcPartition N i, f x ∂(sphereProbMeasure 1) =
    (2 * Real.pi)⁻¹ * ∫ θ in a..b, f (TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * Real.pi)))
  let ψ : ℝ → UnitSphere 1 := fun θ ↦ TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * Real.pi))
  have hIcc_eq : Set.Icc a b = insert a (Set.Ioc a b) := by
    ext θ
    simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hlt, h2⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨le_rfl, hab.le⟩
      · exact ⟨h1.le, h2⟩
  have heq_ins : equalArcPartition N i = insert (ψ a) (ψ '' Set.Ioc a b) := by
    rw [equalArcPartition_def]
    have himg : TauCeti.circleSphereHomeomorph ''
        (((↑) : ℝ → AddCircle (2 * Real.pi)) '' Set.Icc a b) = ψ '' Set.Icc a b := by
      ext x; simp [ψ]
    change TauCeti.circleSphereHomeomorph ''
        (((↑) : ℝ → AddCircle (2 * Real.pi)) '' Set.Icc a b) = insert (ψ a) (ψ '' Set.Ioc a b)
    rw [himg, hIcc_eq, Set.image_insert_eq]
  have hsing0 : sphereProbMeasure 1 {ψ a} = 0 := sphereProbMeasure_singleton_eq_zero le_rfl (ψ a)
  have hae_set : (ψ '' Set.Ioc a b) =ᵐ[sphereProbMeasure 1] equalArcPartition N i := by
    rw [heq_ins, MeasureTheory.ae_eq_set]
    refine ⟨?_, ?_⟩
    · rw [Set.sdiff_eq_empty.mpr (Set.subset_insert _ _), measure_empty]
    · refine measure_mono_null (fun x hx ↦ ?_) hsing0
      simp only [Set.mem_sdiff, Set.mem_insert_iff] at hx
      exact hx.1.resolve_right hx.2
  rw [← Measure.restrict_congr_set hae_set]
  let instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let e : Set.Ioc (0 : ℝ) (0 + 2 * Real.pi) ≃ᵐ UnitSphere 1 :=
    (AddCircle.measurableEquivIoc (2 * Real.pi) 0).symm.trans
      TauCeti.circleSphereHomeomorph.toMeasurableEquiv
  have he_mp : MeasurePreserving e (Measure.comap Subtype.val (volume : Measure ℝ))
      (ENNReal.ofReal (2 * Real.pi) • sphereProbMeasure 1) := by
    have hmp1 : MeasurePreserving (AddCircle.measurableEquivIoc (2 * Real.pi) 0).symm
        (Measure.comap Subtype.val (volume : Measure ℝ))
        (volume : Measure (AddCircle (2 * Real.pi))) :=
      MeasurePreserving.symm (AddCircle.measurableEquivIoc (2 * Real.pi) 0)
        (AddCircle.measurePreserving_equivIoc (2 * Real.pi) (a := 0))
    have hvol : (volume : Measure (AddCircle (2 * Real.pi))) =
        ENNReal.ofReal (2 * Real.pi) • AddCircle.haarAddCircle :=
      AddCircle.volume_eq_smul_haarAddCircle
    have hmp2 : MeasurePreserving TauCeti.circleSphereHomeomorph
        (volume : Measure (AddCircle (2 * Real.pi)))
        (ENNReal.ofReal (2 * Real.pi) • sphereProbMeasure 1) := by
      refine ⟨TauCeti.circleSphereHomeomorph.continuous.measurable, ?_⟩
      rw [hvol, Measure.map_smul, TauCeti.Probability.map_circleSphereHomeomorph_haarAddCircle,
        sphereProbMeasure_def]
      exact TauCeti.circleSphereHomeomorph.continuous.measurable.aemeasurable
    exact hmp2.comp hmp1
  have he_apply (θ : Set.Ioc (0 : ℝ) (0 + 2 * Real.pi)) : e θ = ψ θ.val := by
    have hco := AddCircle.coe_equivIoc (a := 0) (y := (AddCircle.equivIoc (2 * Real.pi) 0).symm θ)
    rw [Equiv.apply_symm_apply] at hco
    change TauCeti.circleSphereHomeomorph ((AddCircle.equivIoc (2 * Real.pi) 0).symm θ) =
      TauCeti.circleSphereHomeomorph (θ.val : AddCircle (2 * Real.pi))
    rw [← hco]
  let J : Set (Set.Ioc (0 : ℝ) (0 + 2 * Real.pi)) := Subtype.val ⁻¹' Set.Ioc a b
  have hJ_meas : MeasurableSet J := measurable_subtypeVal measurableSet_Ioc
  have hJ_img : e '' J = ψ '' Set.Ioc a b := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, J]
    constructor
    · rintro ⟨θ, hθ_ab, rfl⟩
      exact ⟨θ.val, hθ_ab, (he_apply θ).symm⟩
    · rintro ⟨θ, hθ_ab, rfl⟩
      have hθ0 : θ ∈ Set.Ioc (0 : ℝ) (0 + 2 * Real.pi) := by
        rw [zero_add]
        exact ⟨ha0.trans_lt hθ_ab.1, hθ_ab.2.trans hb2pi⟩
      exact ⟨⟨θ, hθ0⟩, hθ_ab, he_apply ⟨θ, hθ0⟩⟩
  have h_smul_int : ∫ x in e '' J, f x ∂(sphereProbMeasure 1) =
      (2 * Real.pi)⁻¹ *
        ∫ x in e '' J, f x ∂(ENNReal.ofReal (2 * Real.pi) • sphereProbMeasure 1) := by
    rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal Real.two_pi_pos.le,
      smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]
  have h_e_int : ∫ x in e '' J, f x ∂(ENNReal.ofReal (2 * Real.pi) • sphereProbMeasure 1) =
      ∫ y in J, f (e y) ∂(Measure.comap Subtype.val (volume : Measure ℝ)) := by
    have hm1 : (e '' J) = e.symm ⁻¹' J := e.image_eq_preimage_symm J
    rw [← he_mp.map_eq, hm1,
      MeasureTheory.setIntegral_map (e.symm.measurable hJ_meas)
        hf.aestronglyMeasurable e.measurable.aemeasurable]
    have hpre : e ⁻¹' (e.symm ⁻¹' J) = J := by
      ext y
      rw [Set.mem_preimage, Set.mem_preimage, MeasurableEquiv.symm_apply_apply]
    rw [hpre]
  have h_sub_int : ∫ y in J, f (e y) ∂(Measure.comap Subtype.val (volume : Measure ℝ)) =
      ∫ θ in a..b, f (ψ θ) := by
    have hmp_sub : MeasurePreserving ((↑) : Set.Ioc (0 : ℝ) (0 + 2 * Real.pi) → ℝ)
        (Measure.comap Subtype.val (volume : Measure ℝ))
        (volume.restrict (Set.Ioc (0 : ℝ) (0 + 2 * Real.pi))) :=
      measurePreserving_subtypeVal measurableSet_Ioc
    have hemb : MeasurableEmbedding ((↑) : Set.Ioc (0 : ℝ) (0 + 2 * Real.pi) → ℝ) :=
      MeasurableEmbedding.subtypeVal measurableSet_Ioc
    have hint_sub : ∫ y in J, f (e y) ∂(Measure.comap Subtype.val (volume : Measure ℝ)) =
        ∫ θ in Set.Ioc a b, f (ψ θ) := by
      simp_rw [he_apply]
      have hemb_map := hemb.setIntegral_map
        (μ := Measure.comap Subtype.val (volume : Measure ℝ)) (fun θ ↦ f (ψ θ)) (Set.Ioc a b)
      rw [hmp_sub.map_eq, Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr (fun θ hθ ↦ by
          rw [zero_add]
          exact ⟨ha0.trans_lt hθ.1, hθ.2.trans hb2pi⟩)] at hemb_map
      exact hemb_map.symm
    rw [hint_sub, intervalIntegral.integral_of_le hab.le]
  rw [← hJ_img, h_smul_int, h_e_int, h_sub_int]

/-- For every $N \ge 1$, `equalArcPartition N` is an area-regular partition of $S^1$. -/
theorem isAreaRegularPartition_equalArcPartition {N : ℕ} (hN : 1 ≤ N) :
    IsAreaRegularPartition 1 N (equalArcPartition N) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine isAreaRegularPartition_of_closed_cover_measureReal hN ?_ ?_ ?_
  · intro i
    rw [equalArcPartition_def]
    exact (((isCompact_Icc.image (AddCircle.continuous_mk' _)).image
      TauCeti.circleSphereHomeomorph.continuous).isClosed)
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    let instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    let θ : ℝ := (AddCircle.equivIco (2 * Real.pi) 0 (TauCeti.circleSphereHomeomorph.symm x) : ℝ)
    have hprop := Subtype.coe_prop
      (AddCircle.equivIco (2 * Real.pi) 0 (TauCeti.circleSphereHomeomorph.symm x))
    have hθ_mem : θ ∈ Set.Ico 0 (2 * Real.pi) := ⟨hprop.1, hprop.2.trans_eq (zero_add _)⟩
    have hx_eq : TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * Real.pi)) = x := by
      dsimp only [θ]
      rw [AddCircle.coe_equivIco, Homeomorph.apply_symm_apply]
    have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
    let k : ℕ := ⌊θ * (N : ℝ) / (2 * Real.pi)⌋₊
    have hk_lt : k < N := by
      rw [Nat.floor_lt (div_nonneg (mul_nonneg hθ_mem.1 hN_pos.le) h2pi_pos.le),
        div_lt_iff₀ h2pi_pos]
      nlinarith [hθ_mem.2]
    refine ⟨⟨k, hk_lt⟩, ?_⟩
    rw [equalArcPartition_def]
    refine ⟨(θ : AddCircle (2 * Real.pi)), ⟨θ, ⟨?_, ?_⟩, rfl⟩, hx_eq⟩
    · have hfl := Nat.floor_le (div_nonneg (mul_nonneg hθ_mem.1 hN_pos.le) h2pi_pos.le)
      rw [le_div_iff₀ h2pi_pos] at hfl
      rw [div_le_iff₀ hN_pos]
      linarith
    · have hfl := (Nat.lt_floor_add_one (θ * (N : ℝ) / (2 * Real.pi))).le
      rw [div_le_iff₀ h2pi_pos] at hfl
      rw [le_div_iff₀ hN_pos]
      linarith
  · intro i
    have hint := equalArcPartition_setIntegral_eq hN i (f := fun _ ↦ (1 : ℝ)) continuous_const
    simp only [setIntegral_const, smul_eq_mul, mul_one, intervalIntegral.integral_const] at hint
    have hlen : 2 * Real.pi * ((i : ℝ) + 1) / (N : ℝ) - 2 * Real.pi * (i : ℝ) / (N : ℝ) =
        2 * Real.pi * (N : ℝ)⁻¹ := by
      ring
    rw [hlen] at hint
    rw [hint, ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]

/-- The equal-arc partition of $S^1$ has mesh norm at most $2\pi N^{-1}$. -/
theorem partitionNorm_equalArcPartition_le {N : ℕ} (hN : 1 ≤ N) :
    partitionNorm (equalArcPartition N) ≤ (2 * Real.pi) * (N : ℝ) ^ (-(1 : ℝ) / (1 : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [partitionNorm_le_iff hN, div_one, Real.rpow_neg_one]
  intro i
  refine cellGeodesicDiam_le_of_forall_le (by positivity) ?_
  rintro _ ⟨_, ⟨θ₁, hθ₁, rfl⟩, rfl⟩ _ ⟨_, ⟨θ₂, hθ₂, rfl⟩, rfl⟩
  by_cases hN1 : N = 1
  · subst hN1
    simp only [Nat.cast_one, inv_one, mul_one]
    exact (sphericalDist_le_pi _ _).trans (by linarith [Real.pi_pos])
  · have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
    have hdiff_abs : |θ₂ - θ₁| ≤ 2 * Real.pi * (N : ℝ)⁻¹ := by
      rw [abs_le]
      have hlen : 2 * Real.pi * ((i : ℝ) + 1) / (N : ℝ) - 2 * Real.pi * (i : ℝ) / (N : ℝ) =
          2 * Real.pi * (N : ℝ)⁻¹ := by ring
      constructor <;> linarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2]
    have hdiff_pi : |θ₂ - θ₁| ≤ Real.pi := by
      refine hdiff_abs.trans ?_
      rw [← div_eq_mul_inv, div_le_iff₀ hN_pos]
      nlinarith [Real.pi_pos]
    rw [sphericalDist_eq_angle, InnerProductGeometry.angle,
      mem_sphere_zero_iff_norm.mp (TauCeti.circleSphereHomeomorph _).property,
      mem_sphere_zero_iff_norm.mp (TauCeti.circleSphereHomeomorph _).property,
      mul_one, div_one, TauCeti.inner_circleSphereHomeomorph, ← AddCircle.coe_sub,
      Function.Periodic.lift_coe, ← Real.cos_abs, Real.arccos_cos (abs_nonneg _) hdiff_pi]
    exact hdiff_abs

private lemma cond_equalArcPartition_integral {N : ℕ} (hN : 1 ≤ N) (i : Fin N)
    {f : UnitSphere 1 → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂(ProbabilityTheory.cond (sphereProbMeasure 1) (equalArcPartition N i)) =
      (2 * Real.pi / (N : ℝ))⁻¹ *
        ∫ θ in (2 * Real.pi * (i : ℝ) / (N : ℝ))..(2 * Real.pi * ((i : ℝ) + 1) / (N : ℝ)),
          f (TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * Real.pi))) := by
  have hpart := isAreaRegularPartition_equalArcPartition hN
  have hmeas_real := hpart.measureReal_eq i
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hmeas_enn : sphereProbMeasure 1 (equalArcPartition N i) = ENNReal.ofReal (N : ℝ)⁻¹ := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact congrArg ENNReal.ofReal hmeas_real
  rw [ProbabilityTheory.cond, integral_smul_measure, hmeas_enn,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity), inv_inv, smul_eq_mul]
  change (N : ℝ) * ∫ x in equalArcPartition N i, f x ∂(sphereProbMeasure 1) = _
  rw [equalArcPartition_setIntegral_eq hN i hf]
  field_simp [Real.two_pi_pos.ne', hN_pos.ne']

private lemma cos_variance_lower_of_subinterval {a b c d m δ : ℝ} (hac : a ≤ c) (hcd : c < d)
    (hdb : d ≤ b) (hδ : 0 ≤ δ) (hsin : ∀ θ ∈ Set.Icc c d, δ ≤ Real.sin θ) :
    (9 / 128 : ℝ) * δ ^ 2 * (d - c) ^ 3 ≤ ∫ θ in a..b, (Real.cos θ - m) ^ 2 := by
  have hcont : Continuous (fun θ : ℝ ↦ (Real.cos θ - m) ^ 2) := by fun_prop
  have hab : a ≤ b := hac.trans (hcd.le.trans hdb)
  have hmono_out : ∫ θ in c..d, (Real.cos θ - m) ^ 2 ≤ ∫ θ in a..b, (Real.cos θ - m) ^ 2 :=
    intervalIntegral.integral_mono_interval hac hcd.le hdb
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) (hcont.intervalIntegrable _ _)
  let q : ℝ := (d - c) / 4
  have hq_pos : 0 < q := by dsimp only [q]; linarith
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) c (c + q))
    (hcont.intervalIntegrable (μ := volume) (c + q) d)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (c + q) (d - q))
    (hcont.intervalIntegrable (μ := volume) (d - q) d)
  have hmid_nn : 0 ≤ ∫ θ in (c + q)..(d - q), (Real.cos θ - m) ^ 2 :=
    intervalIntegral.integral_nonneg (by dsimp only [q]; linarith) fun _ _ ↦ sq_nonneg _
  have hsplit_le : (∫ θ in c..(c + q), (Real.cos θ - m) ^ 2) +
      ∫ θ in (d - q)..d, (Real.cos θ - m) ^ 2 ≤ ∫ θ in c..d, (Real.cos θ - m) ^ 2 := by
    rw [← hsplit1, ← hsplit2]
    exact add_le_add le_rfl (le_add_of_nonneg_left hmid_nn)
  have hdq_eq : d - q = c + 3 * q := by dsimp only [q]; ring
  have hd_eq : d = c + q + 3 * q := by dsimp only [q]; ring
  have hcont_shift : Continuous (fun θ : ℝ ↦ (Real.cos (θ + 3 * q) - m) ^ 2) := by fun_prop
  have hshift := intervalIntegral.integral_comp_add_right
    (a := c) (b := c + q) (fun θ : ℝ ↦ (Real.cos θ - m) ^ 2) (3 * q)
  rw [← hdq_eq, ← hd_eq] at hshift
  have hadd_int :
      ∫ θ in c..(c + q), ((Real.cos θ - m) ^ 2 + (Real.cos (θ + 3 * q) - m) ^ 2) =
        (∫ θ in c..(c + q), (Real.cos θ - m) ^ 2) +
          ∫ θ in c..(c + q), (Real.cos (θ + 3 * q) - m) ^ 2 :=
    intervalIntegral.integral_add (hcont.intervalIntegrable (μ := volume) c (c + q))
      (hcont_shift.intervalIntegrable (μ := volume) c (c + q))
  rw [← hshift, ← hadd_int] at hsplit_le
  have hpt : ∀ θ ∈ Set.Icc c (c + q),
      (9 / 2 : ℝ) * δ ^ 2 * q ^ 2 ≤ (Real.cos θ - m) ^ 2 + (Real.cos (θ + 3 * q) - m) ^ 2 := by
    intro θ hθ
    have hlt3 : θ < θ + 3 * q := by linarith
    have hmvt := exists_hasDerivAt_eq_slope Real.cos (fun x ↦ -Real.sin x) hlt3
      Real.continuous_cos.continuousOn (fun x _ ↦ Real.hasDerivAt_cos x)
    obtain ⟨ξ, hξ, hslope⟩ := hmvt
    have hξ_mem : ξ ∈ Set.Icc c d := ⟨hθ.1.trans hξ.1.le, hξ.2.le.trans (by linarith [hθ.2])⟩
    have hsin_ξ : δ ≤ Real.sin ξ := hsin ξ hξ_mem
    have hdiff_eq : Real.cos θ - Real.cos (θ + 3 * q) = (3 * q) * Real.sin ξ := by
      have h3q_ne : θ + 3 * q - θ ≠ 0 := by linarith
      rw [eq_div_iff h3q_ne] at hslope
      linarith
    have hdiff_lb : 3 * δ * q ≤ Real.cos θ - Real.cos (θ + 3 * q) := by
      rw [hdiff_eq]
      nlinarith
    have hsq_lb : (3 * δ * q) ^ 2 ≤ (Real.cos θ - Real.cos (θ + 3 * q)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdiff_lb 2
    have hid : (Real.cos θ - m) ^ 2 + (Real.cos (θ + 3 * q) - m) ^ 2 =
        (1 / 2 : ℝ) * (Real.cos θ - Real.cos (θ + 3 * q)) ^ 2 +
          (1 / 2 : ℝ) * (Real.cos θ + Real.cos (θ + 3 * q) - 2 * m) ^ 2 := by ring
    rw [hid]
    nlinarith [sq_nonneg (Real.cos θ + Real.cos (θ + 3 * q) - 2 * m)]
  have hint_lb : ∫ _ in c..(c + q), (9 / 2 : ℝ) * δ ^ 2 * q ^ 2 ≤
      ∫ θ in c..(c + q), ((Real.cos θ - m) ^ 2 + (Real.cos (θ + 3 * q) - m) ^ 2) :=
    intervalIntegral.integral_mono_on (le_add_of_nonneg_right hq_pos.le) intervalIntegrable_const
      ((hcont.add hcont_shift).intervalIntegrable _ _) hpt
  simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hint_lb
  have hval : q * ((9 / 2 : ℝ) * δ ^ 2 * q ^ 2) = (9 / 128 : ℝ) * δ ^ 2 * (d - c) ^ 3 := by
    dsimp only [q]; ring
  calc (9 / 128 : ℝ) * δ ^ 2 * (d - c) ^ 3
      = q * ((9 / 2 : ℝ) * δ ^ 2 * q ^ 2) := hval.symm
    _ ≤ ∫ θ in c..(c + q), ((Real.cos θ - m) ^ 2 + (Real.cos (θ + 3 * q) - m) ^ 2) := hint_lb
    _ ≤ ∫ θ in c..d, (Real.cos θ - m) ^ 2 := hsplit_le
    _ ≤ ∫ θ in a..b, (Real.cos θ - m) ^ 2 := hmono_out

/-- Sharpness Sobolev-$H^2$ lower bound on $S^1$: for equal-arc partitions of $S^1$, the
jittered QMC root-mean-square error in $H^2(S^1)$ decays no faster than $N^{-3/2}$
(rather than $N^{-2}$), witnessing the sharpness of $s < d / 2 + 1$. -/
theorem qmcJitteredRmse_equalArcPartition_sobolev_two_lower :
    ∃ c > 0, ∀ {N : ℕ}, 1 ≤ N →
      c * (N : ℝ) ^ (-(3 : ℝ) / 2) ≤ qmcJitteredRmse 1 N 2 (equalArcPartition N) := by
  let c₀ : ℝ := Real.sqrt (min ((9 / 128 : ℝ) * (1 / 6) ^ 2 * (Real.pi / 12) ^ 3 / (2 * Real.pi))
    ((9 / 128 : ℝ) * (1 / 2) ^ 2 * (2 * Real.pi) ^ 2 / 12))
  have hc₀_pos : 0 < c₀ := by
    dsimp only [c₀]
    refine Real.sqrt_pos.mpr (lt_min ?_ ?_) <;> positivity
  refine ⟨c₀, hc₀_pos, fun {N} hN ↦ ?_⟩
  let g : C(UnitSphere 1, ℝ) := coordZeroC 1 1
  obtain ⟨hg_sob, hg_norm⟩ := sphereSobolevNorm_coordZeroC_normed 1 2
  have hc1 : Real.sqrt ((((1 : ℕ) : ℝ) + 1) / 2) = 1 := by norm_num
  rw [hc1] at hg_sob hg_norm
  have hg_sob' : MvPolynomial.HasSphereSobolev (Fin (1 + 1)) 2
      (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (1 + 1)))) ℝ g) :=
    hg_sob
  have hg_norm' : MvPolynomial.sphereSobolevNorm (Fin (1 + 1)) 2
      (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (1 + 1)))) ℝ g) ≤ 1 :=
    hg_norm.le
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let μJ : Measure (Fin N → UnitSphere 1) := jitteredSampleMeasure 1 N (equalArcPartition N)
  have hprob : IsProbabilityMeasure μJ :=
    isProbabilityMeasure_jitteredSampleMeasure (isAreaRegularPartition_equalArcPartition hN)
  have hcoord_prob : ∀ i : Fin N, IsProbabilityMeasure
      (ProbabilityTheory.cond (sphereProbMeasure 1) (equalArcPartition N i)) := by
    intro i
    refine ProbabilityTheory.cond_isProbabilityMeasure ?_
    intro h0
    have hreal := (isAreaRegularPartition_equalArcPartition hN).measureReal_eq i
    rw [Measure.real, h0, ENNReal.toReal_zero] at hreal
    have hpos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr hN_pos
    linarith
  let Z : (Fin N → UnitSphere 1) → ℝ := fun u ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, g (u i)
  have hZ_le_wce (u : Fin N → UnitSphere 1) : Z u ^ 2 ≤ sphereSobolevWceSq 1 N 2 u := by
    have hle := le_sphereSobolevWceSq_of_mem le_rfl (by norm_num : ((1 : ℕ) : ℝ) / 2 < 2)
      (u := u) hg_sob' hg_norm'
    have hint0 : ∫ y, g y ∂(sphereProbMeasure 1) = 0 := integral_coordZeroC 1
    simpa [Z, hint0] using hle
  have hZ_cont : Continuous Z := by fun_prop
  have hZ_memLp : MemLp Z 2 μJ :=
    (hZ_cont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hvar_le_int : Var[Z; μJ] ≤ ∫ u, Z u ^ 2 ∂μJ :=
    ProbabilityTheory.variance_le_expectation_sq hZ_memLp.aestronglyMeasurable
  have hg_memLp (i : Fin N) : MemLp (g : UnitSphere 1 → ℝ) 2
      (ProbabilityTheory.cond (sphereProbMeasure 1) (equalArcPartition N i)) :=
    g.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hvar_pi : Var[Z; μJ] = (N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N,
      Var[(g : UnitSphere 1 → ℝ); ProbabilityTheory.cond (sphereProbMeasure 1)
        (equalArcPartition N i)] := by
    have hZ_eq : Z =
        fun u ↦ (N : ℝ)⁻¹ * (∑ i : Fin N, fun v : Fin N → UnitSphere 1 ↦ g (v i)) u := by
      ext u; simp [Z]
    rw [hZ_eq, ProbabilityTheory.variance_const_mul]
    congr 1
    dsimp only [μJ]
    rw [jitteredSampleMeasure_def]
    exact ProbabilityTheory.variance_sum_pi (fun i ↦ hg_memLp i)
  have hvar_eq_int (i : Fin N) :
      Var[(g : UnitSphere 1 → ℝ); ProbabilityTheory.cond (sphereProbMeasure 1)
          (equalArcPartition N i)] =
        (2 * Real.pi / (N : ℝ))⁻¹ *
          ∫ θ in (2 * Real.pi * (i : ℝ) / (N : ℝ))..(2 * Real.pi * ((i : ℝ) + 1) / (N : ℝ)),
            (Real.cos θ - ∫ x, g x ∂(ProbabilityTheory.cond (sphereProbMeasure 1)
              (equalArcPartition N i))) ^ 2 := by
    let μ_i := ProbabilityTheory.cond (sphereProbMeasure 1) (equalArcPartition N i)
    let m_i : ℝ := ∫ x, g x ∂μ_i
    rw [ProbabilityTheory.variance_eq_integral g.continuous.measurable.aemeasurable]
    have hsq_cont : Continuous fun x : UnitSphere 1 ↦ (g x - m_i) ^ 2 := by fun_prop
    rw [cond_equalArcPartition_integral hN i hsq_cont]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hg_cos : g (TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * Real.pi))) =
        Real.cos θ := by
      simp [g, coordZeroC_apply, TauCeti.circleSphereHomeomorph_coe]
    rw [hg_cos]
  have hvar_sum_lb :
      c₀ ^ 2 * (N : ℝ) ^ (-(1 : ℝ)) ≤ ∑ i : Fin N,
        Var[(g : UnitSphere 1 → ℝ); ProbabilityTheory.cond (sphereProbMeasure 1)
          (equalArcPartition N i)] := by
    have hvar_nn (i : Fin N) : 0 ≤ Var[(g : UnitSphere 1 → ℝ);
        ProbabilityTheory.cond (sphereProbMeasure 1) (equalArcPartition N i)] :=
      ProbabilityTheory.variance_nonneg _ _
    by_cases hN12 : N < 12
    · let i₀ : Fin N := ⟨0, hN⟩
      have hsingle := Finset.single_le_sum (fun i _ ↦ hvar_nn i) (Finset.mem_univ i₀)
      rw [hvar_eq_int i₀] at hsingle
      have ha0 : 2 * Real.pi * ((i₀ : ℕ) : ℝ) / (N : ℝ) = 0 := by simp [i₀]
      have hb0 : Real.pi / 6 ≤ 2 * Real.pi * (((i₀ : ℕ) : ℝ) + 1) / (N : ℝ) := by
        simp only [i₀, Nat.cast_zero, zero_add, mul_one]
        rw [div_le_div_iff₀ (by norm_num) hN_pos]
        have hN_le12 : (N : ℝ) ≤ 12 := by exact_mod_cast hN12.le
        nlinarith [Real.pi_pos]
      have hsin_small : ∀ θ ∈ Set.Icc (Real.pi / 12) (Real.pi / 6), (1 / 6 : ℝ) ≤ Real.sin θ := by
        intro θ hθ
        have hmul := Real.mul_le_sin (x := θ) (by linarith [Real.pi_pos, hθ.1])
          (by linarith [Real.pi_pos, hθ.2])
        have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
        have h16 : (1 / 6 : ℝ) ≤ 2 / Real.pi * θ := by
          calc (1 / 6 : ℝ) = 2 / Real.pi * (Real.pi / 12) := by field_simp [hpi_ne]; ring
            _ ≤ 2 / Real.pi * θ := mul_le_mul_of_nonneg_left hθ.1 (by positivity)
        exact h16.trans hmul
      have hlow0 := cos_variance_lower_of_subinterval (a := 0)
        (b := 2 * Real.pi * (((i₀ : ℕ) : ℝ) + 1) / (N : ℝ))
        (c := Real.pi / 12) (d := Real.pi / 6)
        (m := ∫ x, g x ∂(ProbabilityTheory.cond (sphereProbMeasure 1) (equalArcPartition N i₀)))
        (by positivity) (by linarith [Real.pi_pos]) hb0 (by norm_num) hsin_small
      have hlen_pi : Real.pi / 6 - Real.pi / 12 = Real.pi / 12 := by ring
      rw [hlen_pi] at hlow0
      have hvar0 : ((9 / 128 : ℝ) * (1 / 6) ^ 2 * (Real.pi / 12) ^ 3 / (2 * Real.pi)) * (N : ℝ) ≤
          (2 * Real.pi / (N : ℝ))⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi * (((i₀ : ℕ) : ℝ) + 1) /
            (N : ℝ)), (Real.cos θ - ∫ x, g x ∂(ProbabilityTheory.cond (sphereProbMeasure 1)
              (equalArcPartition N i₀))) ^ 2 := by
        have hinv : (2 * Real.pi / (N : ℝ))⁻¹ = (N : ℝ) / (2 * Real.pi) := by
          rw [inv_div]
        rw [hinv]
        calc ((9 / 128 : ℝ) * (1 / 6) ^ 2 * (Real.pi / 12) ^ 3 / (2 * Real.pi)) * (N : ℝ)
            = ((N : ℝ) / (2 * Real.pi)) * ((9 / 128 : ℝ) * (1 / 6) ^ 2 * (Real.pi / 12) ^ 3) := by
              ring
          _ ≤ ((N : ℝ) / (2 * Real.pi)) * _ :=
              mul_le_mul_of_nonneg_left (by simpa [ha0] using hlow0) (by positivity)
      have hc0_le : c₀ ^ 2 ≤ (9 / 128 : ℝ) * (1 / 6) ^ 2 * (Real.pi / 12) ^ 3 / (2 * Real.pi) := by
        dsimp only [c₀]
        rw [Real.sq_sqrt (le_min (by positivity) (by positivity))]
        exact min_le_left _ _
      have hN_inv_le_N : (N : ℝ) ^ (-(1 : ℝ)) ≤ (N : ℝ) := by
        rw [Real.rpow_neg_one]
        have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        exact (inv_le_one_of_one_le₀ h1).trans h1
      calc c₀ ^ 2 * (N : ℝ) ^ (-(1 : ℝ))
          ≤ ((9 / 128 : ℝ) * (1 / 6) ^ 2 * (Real.pi / 12) ^ 3 / (2 * Real.pi)) * (N : ℝ) :=
            mul_le_mul hc0_le hN_inv_le_N (by positivity) (by positivity)
        _ ≤ _ := hvar0.trans (by simpa [ha0] using hsingle)
    · have hN12_ge : 12 ≤ N := not_lt.mp hN12
      let lo : ℕ := (N + 11) / 12
      let hi : ℕ := 5 * N / 12
      have h_cnt : N ≤ 12 * (hi - lo) := by omega
      have h_hi_le : hi ≤ N := by omega
      let goodIdx : Finset (Fin N) := Finset.univ.filter fun i ↦ lo ≤ i.val ∧ i.val < hi
      have hgood_card : N ≤ 12 * goodIdx.card := by
        have hcard_eq : goodIdx.card = hi - lo := by
          rw [← Nat.card_Ico lo hi]
          refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
          · intro i hi_mem
            rw [Finset.mem_filter] at hi_mem
            exact Finset.mem_Ico.mpr hi_mem.2
          · intro a _ b _ hab
            exact Fin.ext hab
          · intro j hj
            rw [Finset.mem_Ico] at hj
            exact ⟨⟨j, hj.2.trans_le h_hi_le⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
        rw [hcard_eq]
        exact h_cnt
      have hsin_mid : ∀ θ ∈ Set.Icc (Real.pi / 6) (5 * Real.pi / 6), (1 / 2 : ℝ) ≤ Real.sin θ := by
        intro θ hθ
        by_cases hpi2 : θ ≤ Real.pi / 2
        · have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two
            (by linarith [Real.pi_pos, hθ.1]) hpi2 hθ.1
          rwa [Real.sin_pi_div_six] at h1
        · have hpi_sub : Real.pi / 6 ≤ Real.pi - θ ∧ Real.pi - θ ≤ Real.pi / 2 := by
            constructor <;> linarith [hθ.2]
          have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two
            (by linarith [Real.pi_pos, hpi_sub.1]) hpi_sub.2 hpi_sub.1
          rwa [Real.sin_pi_sub, Real.sin_pi_div_six] at h1
      have hgood_lb : ∀ i ∈ goodIdx,
          (9 / 128 : ℝ) * (1 / 2) ^ 2 * (2 * Real.pi) ^ 2 * (N : ℝ) ^ (-2 : ℤ) ≤
            Var[(g : UnitSphere 1 → ℝ); ProbabilityTheory.cond (sphereProbMeasure 1)
              (equalArcPartition N i)] := by
        intro i hi_mem
        rw [Finset.mem_filter] at hi_mem
        obtain ⟨hlo_i, hi_hi⟩ := hi_mem.2
        have h12_lo : N ≤ 12 * i.val := by omega
        have h12_hi : 12 * (i.val + 1) ≤ 5 * N := by omega
        have ha_ge : Real.pi / 6 ≤ 2 * Real.pi * (i : ℝ) / (N : ℝ) := by
          rw [div_le_div_iff₀ (by norm_num) hN_pos]
          have h1 : (N : ℝ) ≤ 12 * (i : ℝ) := by exact_mod_cast h12_lo
          nlinarith [Real.pi_pos]
        have hb_le : 2 * Real.pi * ((i : ℝ) + 1) / (N : ℝ) ≤ 5 * Real.pi / 6 := by
          rw [div_le_div_iff₀ hN_pos (by norm_num)]
          have h1 : 12 * ((i : ℝ) + 1) ≤ 5 * (N : ℝ) := by exact_mod_cast h12_hi
          nlinarith [Real.pi_pos]
        have hsin_arc : ∀ θ ∈ Set.Icc (2 * Real.pi * (i : ℝ) / (N : ℝ))
            (2 * Real.pi * ((i : ℝ) + 1) / (N : ℝ)), (1 / 2 : ℝ) ≤ Real.sin θ :=
          fun θ hθ ↦ hsin_mid θ ⟨ha_ge.trans hθ.1, hθ.2.trans hb_le⟩
        have hab_i := (equalArcPartition_endpoints hN i).2.1
        have hlow := cos_variance_lower_of_subinterval
          (m := ∫ x, g x ∂(ProbabilityTheory.cond (sphereProbMeasure 1)
            (equalArcPartition N i)))
          le_rfl hab_i le_rfl (by norm_num) hsin_arc
        have hlen_arc : 2 * Real.pi * ((i : ℝ) + 1) / (N : ℝ) - 2 * Real.pi * (i : ℝ) / (N : ℝ) =
            2 * Real.pi / (N : ℝ) := by ring
        rw [hlen_arc] at hlow
        rw [hvar_eq_int i]
        have hinv : (2 * Real.pi / (N : ℝ))⁻¹ * ((9 / 128 : ℝ) * (1 / 2) ^ 2 *
            (2 * Real.pi / (N : ℝ)) ^ 3) =
            (9 / 128 : ℝ) * (1 / 2) ^ 2 * (2 * Real.pi) ^ 2 * (N : ℝ) ^ (-2 : ℤ) := by
          rw [zpow_neg, zpow_two, div_pow]
          field_simp [Real.two_pi_pos.ne', hN_pos.ne']
        calc (9 / 128 : ℝ) * (1 / 2) ^ 2 * (2 * Real.pi) ^ 2 * (N : ℝ) ^ (-2 : ℤ)
            = (2 * Real.pi / (N : ℝ))⁻¹ * ((9 / 128 : ℝ) * (1 / 2) ^ 2 *
                (2 * Real.pi / (N : ℝ)) ^ 3) := hinv.symm
          _ ≤ (2 * Real.pi / (N : ℝ))⁻¹ * _ := mul_le_mul_of_nonneg_left hlow (by positivity)
      have hsum_good : (goodIdx.card : ℝ) * ((9 / 128 : ℝ) * (1 / 2) ^ 2 * (2 * Real.pi) ^ 2 *
            (N : ℝ) ^ (-2 : ℤ)) ≤
          ∑ i ∈ goodIdx, Var[(g : UnitSphere 1 → ℝ); ProbabilityTheory.cond (sphereProbMeasure 1)
            (equalArcPartition N i)] := by
        simpa [nsmul_eq_mul] using Finset.sum_le_sum hgood_lb
      have hsum_sub : ∑ i ∈ goodIdx, Var[(g : UnitSphere 1 → ℝ);
            ProbabilityTheory.cond (sphereProbMeasure 1) (equalArcPartition N i)] ≤
          ∑ i : Fin N, Var[(g : UnitSphere 1 → ℝ); ProbabilityTheory.cond (sphereProbMeasure 1)
            (equalArcPartition N i)] :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ goodIdx) fun _ _ _ ↦ hvar_nn _
      have hcard_real : (N : ℝ) / 12 ≤ (goodIdx.card : ℝ) := by
        rw [div_le_iff₀ (by norm_num)]
        exact_mod_cast (by nlinarith [hgood_card] : N ≤ goodIdx.card * 12)
      have hc0_le : c₀ ^ 2 ≤ (9 / 128 : ℝ) * (1 / 2) ^ 2 * (2 * Real.pi) ^ 2 / 12 := by
        dsimp only [c₀]
        rw [Real.sq_sqrt (le_min (by positivity) (by positivity))]
        exact min_le_right _ _
      have halg : c₀ ^ 2 * (N : ℝ) ^ (-(1 : ℝ)) ≤
          (goodIdx.card : ℝ) * ((9 / 128 : ℝ) * (1 / 2) ^ 2 * (2 * Real.pi) ^ 2 *
            (N : ℝ) ^ (-2 : ℤ)) := by
        calc c₀ ^ 2 * (N : ℝ) ^ (-(1 : ℝ))
            ≤ ((9 / 128 : ℝ) * (1 / 2) ^ 2 * (2 * Real.pi) ^ 2 / 12) * (N : ℝ) ^ (-(1 : ℝ)) :=
              mul_le_mul_of_nonneg_right hc0_le (by positivity)
          _ = ((N : ℝ) / 12) * ((9 / 128 : ℝ) * (1 / 2) ^ 2 * (2 * Real.pi) ^ 2 *
                (N : ℝ) ^ (-2 : ℤ)) := by
              rw [Real.rpow_neg_one, zpow_neg, zpow_two]
              field_simp [hN_pos.ne']
          _ ≤ (goodIdx.card : ℝ) * ((9 / 128 : ℝ) * (1 / 2) ^ 2 * (2 * Real.pi) ^ 2 *
                (N : ℝ) ^ (-2 : ℤ)) :=
              mul_le_mul_of_nonneg_right hcard_real (by positivity)
      exact halg.trans (hsum_good.trans hsum_sub)
  have hint_Z_le_wce : ∫ u, Z u ^ 2 ∂μJ ≤ ∫ u, sphereSobolevWceSq 1 N 2 u ∂μJ :=
    integral_mono (hZ_memLp.integrable_sq)
      (integrable_sphereSobolevWceSq le_rfl (by norm_num) hN (equalArcPartition N)) hZ_le_wce
  have hrmse_sq : (c₀ * (N : ℝ) ^ (-(3 : ℝ) / 2)) ^ 2 ≤
      ∫ u, sphereSobolevWceSq 1 N 2 u ∂μJ := by
    have hpow_eq : ((N : ℝ)⁻¹) ^ 2 * (N : ℝ) ^ (-(1 : ℝ)) = (N : ℝ) ^ (-(3 : ℝ)) := by
      rw [Real.rpow_neg_one, ← Real.rpow_neg_one, ← Real.rpow_natCast ((N : ℝ) ^ (-1 : ℝ)) 2,
        ← Real.rpow_mul hN_pos.le, ← Real.rpow_add hN_pos]
      norm_num
    have hrhs_eq : (c₀ * (N : ℝ) ^ (-(3 : ℝ) / 2)) ^ 2 = c₀ ^ 2 * (N : ℝ) ^ (-(3 : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (-(3 : ℝ) / 2)) 2, ← Real.rpow_mul hN_pos.le]
      norm_num
    rw [hrhs_eq, ← hpow_eq]
    calc c₀ ^ 2 * ((N : ℝ)⁻¹ ^ 2 * (N : ℝ) ^ (-(1 : ℝ)))
        = (N : ℝ)⁻¹ ^ 2 * (c₀ ^ 2 * (N : ℝ) ^ (-(1 : ℝ))) := by ring
      _ ≤ (N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, Var[(g : UnitSphere 1 → ℝ);
            ProbabilityTheory.cond (sphereProbMeasure 1) (equalArcPartition N i)] :=
          mul_le_mul_of_nonneg_left hvar_sum_lb (sq_nonneg _)
      _ = Var[Z; μJ] := hvar_pi.symm
      _ ≤ ∫ u, Z u ^ 2 ∂μJ := hvar_le_int
      _ ≤ ∫ u, sphereSobolevWceSq 1 N 2 u ∂μJ := hint_Z_le_wce
  rw [qmcJitteredRmse_def]
  exact (Real.le_sqrt_of_sq_le hrmse_sq)

/-- **Sobolev-Range Sharpness (`s < d / 2 + 1`)** under standard Lean axioms: for $d = 1$ and
$s = 2 > 3/2$, the jittered QMC error rate $O(N^{-s/d}) = O(N^{-2})$ fails over equal-arc
partitions (of norm $\le 2\pi N^{-1}$) on $S^1$. -/
theorem not_qmcJitteredRmse_upper_bound_circle_sobolev_two :
    ¬ ∃ β > 0, ∀ {N : ℕ}, 1 ≤ N →
      ∀ R : Fin N → Set (UnitSphere 1),
        IsAreaRegularPartition 1 N R →
        partitionNorm R ≤ (2 * Real.pi) * (N : ℝ) ^ (-(1 : ℝ) / (1 : ℝ)) →
        qmcJitteredRmse 1 N 2 R ≤ β * (N : ℝ) ^ (-(2 : ℝ) / (1 : ℝ)) := by
  rintro ⟨β, hβ_pos, hβ⟩
  obtain ⟨c, hc_pos, hc⟩ := qmcJitteredRmse_equalArcPartition_sobolev_two_lower
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((β / c) ^ 2)
  let N : ℕ := max 1 N0
  have hN1 : 1 ≤ N := le_max_left 1 N0
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hlow := hc hN1
  have hhigh := hβ hN1 (equalArcPartition N) (isAreaRegularPartition_equalArcPartition hN1)
    (partitionNorm_equalArcPartition_le hN1)
  have hboth : c * (N : ℝ) ^ (-(3 : ℝ) / 2) ≤ β * (N : ℝ) ^ (-(2 : ℝ) / (1 : ℝ)) :=
    hlow.trans hhigh
  have hmul := mul_le_mul_of_nonneg_right hboth (Real.rpow_nonneg hN_pos.le (2 : ℝ))
  have hpowL : (N : ℝ) ^ (-(3 : ℝ) / 2) * (N : ℝ) ^ (2 : ℝ) = Real.sqrt (N : ℝ) := by
    rw [← Real.rpow_add hN_pos, Real.sqrt_eq_rpow]
    norm_num
  have hpowR : (N : ℝ) ^ (-(2 : ℝ) / (1 : ℝ)) * (N : ℝ) ^ (2 : ℝ) = 1 := by
    rw [← Real.rpow_add hN_pos]
    norm_num
  rw [mul_assoc, hpowL, mul_assoc, hpowR, mul_one] at hmul
  have hgt : (β / c) ^ 2 < (N : ℝ) := hN0.trans_le (by exact_mod_cast le_max_right 1 N0)
  have hsqrt_gt : β / c < Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_sq (div_pos hβ_pos hc_pos).le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hgt
  have hcontra : β < c * Real.sqrt (N : ℝ) := by
    calc β = c * (β / c) := by field_simp [hc_pos.ne']
      _ < c * Real.sqrt (N : ℝ) := mul_lt_mul_of_pos_left hsqrt_gt hc_pos
  linarith

end BaseAndSharpness

/-! ### 2. Brauchart–Saff–Sloan–Womersley Jittered QMC Error Bounds -/

section BrauchartBounds

private lemma continuous_zonalHarmonic_prod (d m : ℕ) :
    Continuous fun p : UnitSphere d × UnitSphere d ↦
      (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m p.1 : C(UnitSphere d, ℝ)) p.2 := by
  let b := stdOrthonormalBasis ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) m)
  have hrep : (fun p : UnitSphere d × UnitSphere d ↦
      (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m p.1 : C(UnitSphere d, ℝ)) p.2) =
      fun p ↦ ∑ j, ((MvPolynomial.sphericalHarmonicEquivLp m).symm (b j) :
          C(UnitSphere d, ℝ)) p.2 *
        ((MvPolynomial.sphericalHarmonicEquivLp m).symm (b j) : C(UnitSphere d, ℝ)) p.1 :=
    funext fun p ↦ MvPolynomial.zonalHarmonic_apply_eq_sum_orthonormalBasis m b p.1 p.2
  exact hrep ▸ by fun_prop

private lemma finrank_harmonic_le_pow {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) : ℝ) ≤
      (2 : ℝ) ^ d * ((d : ℝ) + 1) ^ (d - 1) * (m : ℝ) ^ (d - 1) := by
  have hnat : (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) : ℝ) ≤
      2 * ((d : ℝ) + 1) ^ (d - 1) * ((m + 1 : ℕ) : ℝ) ^ (d - 1) := by
    exact_mod_cast harmonics_finrank_le hd m
  have hm1 : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
    push_cast; have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hpow : ((m + 1 : ℕ) : ℝ) ^ (d - 1) ≤ (2 : ℝ) ^ (d - 1) * (m : ℝ) ^ (d - 1) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hm1 (d - 1)
  have h2d : 2 * (2 : ℝ) ^ (d - 1) = (2 : ℝ) ^ d := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hd]
  calc (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) : ℝ)
      ≤ 2 * ((d : ℝ) + 1) ^ (d - 1) * ((m + 1 : ℕ) : ℝ) ^ (d - 1) := hnat
    _ ≤ 2 * ((d : ℝ) + 1) ^ (d - 1) * ((2 : ℝ) ^ (d - 1) * (m : ℝ) ^ (d - 1)) := by gcongr
    _ = (2 * (2 : ℝ) ^ (d - 1)) * ((d : ℝ) + 1) ^ (d - 1) * (m : ℝ) ^ (d - 1) := by ring
    _ = (2 : ℝ) ^ d * ((d : ℝ) + 1) ^ (d - 1) * (m : ℝ) ^ (d - 1) := by rw [h2d]

private lemma sphereSobolevModeRmseSq_le_of_partitionNorm {d N m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    {R : Fin N → Set (UnitSphere d)} (hR : IsAreaRegularPartition d N R) :
    sphereSobolevModeRmseSq d N m R ≤
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) : ℝ) *
        (m : ℝ) ^ 2 * partitionNorm R ^ 2 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hR.one_le
  let D : ℝ := (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) : ℝ)
  let K : ℝ := D * (m : ℝ) ^ 2 * partitionNorm R ^ 2
  rw [sphereSobolevModeRmseSq_def]
  have hcell (i : Fin N) :
      ∫ x in R i, (∫ y in R i,
          (D - (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m x : C(UnitSphere d, ℝ)) y)
          ∂(sphereProbMeasure d)) ∂(sphereProbMeasure d) ≤
        K * ((N : ℝ)⁻¹ * (N : ℝ)⁻¹) := by
    have hcont_xy : Continuous fun p : UnitSphere d × UnitSphere d ↦
        D - (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m p.1 : C(UnitSphere d, ℝ)) p.2 :=
      continuous_const.sub (continuous_zonalHarmonic_prod d m)
    have hinner_le (x : UnitSphere d) (hx : x ∈ R i) :
        ∫ y in R i,
            (D - (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m x : C(UnitSphere d, ℝ)) y)
            ∂(sphereProbMeasure d) ≤ K * (N : ℝ)⁻¹ := by
      have hcont_y : Continuous fun y : UnitSphere d ↦
          D - (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m x : C(UnitSphere d, ℝ)) y := by
        fun_prop
      have hpt : ∀ y ∈ R i,
          D - (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m x : C(UnitSphere d, ℝ)) y ≤ K :=
        fun y hy ↦ (finrank_sub_zonalHarmonic_le hd hm x y).trans
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (sphericalDist_nonneg x y) (sphericalDist_le_partitionNorm R hx hy) 2)
            (by positivity))
      calc ∫ y in R i,
            (D - (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m x : C(UnitSphere d, ℝ)) y)
            ∂(sphereProbMeasure d)
          ≤ ∫ _y in R i, K ∂(sphereProbMeasure d) :=
            setIntegral_mono_on
              ((hcont_y.integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)).integrableOn)
              (integrableOn_const (hs := measure_ne_top _ _))
              (hR.isClosed_cell i).measurableSet hpt
        _ = K * (N : ℝ)⁻¹ := by rw [setIntegral_const, smul_eq_mul, hR.measureReal_eq i, mul_comm]
    have hint_outer : IntegrableOn (fun x : UnitSphere d ↦
        ∫ y in R i,
          (D - (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m x : C(UnitSphere d, ℝ)) y)
          ∂(sphereProbMeasure d)) (R i) (sphereProbMeasure d) :=
      (hcont_xy.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integral_prod_left
    calc ∫ x in R i, (∫ y in R i,
            (D - (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m x : C(UnitSphere d, ℝ)) y)
            ∂(sphereProbMeasure d)) ∂(sphereProbMeasure d)
        ≤ ∫ _x in R i, (K * (N : ℝ)⁻¹) ∂(sphereProbMeasure d) :=
          setIntegral_mono_on hint_outer (integrableOn_const (hs := measure_ne_top _ _))
            (hR.isClosed_cell i).measurableSet hinner_le
      _ = K * ((N : ℝ)⁻¹ * (N : ℝ)⁻¹) := by
          rw [setIntegral_const, smul_eq_mul, hR.measureReal_eq i]; ring
  calc ∑ i : Fin N, ∫ x in R i, (∫ y in R i,
          (D - (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m x : C(UnitSphere d, ℝ)) y)
          ∂(sphereProbMeasure d)) ∂(sphereProbMeasure d)
      ≤ ∑ _i : Fin N, K * ((N : ℝ)⁻¹ * (N : ℝ)⁻¹) := Finset.sum_le_sum fun i _ ↦ hcell i
    _ = K / (N : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hN_pos.ne']

private lemma qmcJitteredRmse_upper_bound
    {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs_lo : (d : ℝ) / 2 < s)
    (hs_hi : s < (d : ℝ) / 2 + 1) {B : ℝ} (hB : 0 < B) :
    ∃ β > 0, ∀ {N : ℕ}, 1 ≤ N →
      ∀ (R : Fin N → Set (UnitSphere d)),
      IsAreaRegularPartition d N R →
      partitionNorm R ≤ B * (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) →
      qmcJitteredRmse d N s R ≤ β * (N : ℝ) ^ (-s / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let A : ℝ := (2 : ℝ) ^ d * ((d : ℝ) + 1) ^ (d - 1)
  have hA_pos : 0 < A := by positivity
  let γ : ℝ := (d : ℝ) + 1 - 2 * s
  have hγ : -1 < γ := by dsimp only [γ]; linarith
  have hγ1_pos : 0 < γ + 1 := by linarith
  let α : ℝ := 2 * s - (d : ℝ) + 1
  have hα : 1 < α := by dsimp only [α]; linarith
  have hα1_pos : 0 < α - 1 := by linarith
  let C_lo : ℝ := A * B ^ 2 * (1 + (γ + 1)⁻¹) * (2 : ℝ) ^ (γ + 1)
  let C_hi : ℝ := 2 * A * (α - 1)⁻¹
  have hClo_pos : 0 < C_lo := by positivity
  have hChi_pos : 0 < C_hi := by positivity
  refine ⟨Real.sqrt (C_lo + C_hi), Real.sqrt_pos.mpr (by positivity), fun {N} hN R hR hnorm ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let xN : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hxN_ge1 : 1 ≤ xN := Real.one_le_rpow (by exact_mod_cast hN) (by positivity)
  have hxN_pos : 0 < xN := by linarith
  let M : ℕ := ⌈xN⌉₊
  have hM_ge_xN : xN ≤ (M : ℝ) := Nat.le_ceil xN
  have hM1 : 1 ≤ M := by exact_mod_cast (hxN_ge1.trans hM_ge_xN : (1 : ℝ) ≤ (M : ℝ))
  have hM_le_2xN : (M : ℝ) ≤ 2 * xN := by linarith [Nat.ceil_lt_add_one hxN_pos.le]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  let f : ℕ → ℝ := fun m ↦
    if m = 0 then 0 else ((m : ℝ) ^ (2 * s) + 1)⁻¹ * sphereSobolevModeRmseSq d N m R
  have hf_sum : Summable f := summable_sphereSobolevModeRmseSq hd hs_lo hR
  have hsplit : qmcJitteredRmse d N s R ^ 2 =
      (∑ m ∈ Finset.range (M + 1), f m) + ∑' k : ℕ, f (k + (M + 1)) := by
    rw [qmcJitteredRmse_sq_eq_tsum hd hs_lo hR]
    exact (hf_sum.sum_add_tsum_nat_add (M + 1)).symm
  have hlow_sum : ∑ m ∈ Finset.range (M + 1), f m ≤ C_lo * (N : ℝ) ^ (-2 * s / (d : ℝ)) := by
    have hrange_eq : ∑ m ∈ Finset.range (M + 1), f m = ∑ m ∈ Finset.Icc 1 M, f m := by
      rw [Finset.range_eq_Ico, ← Finset.insert_Ico_add_one_left_eq_Ico (Nat.zero_lt_succ M),
        Finset.sum_insert (by simp)]
      simp only [f, ↓reduceIte, zero_add]; rfl
    rw [hrange_eq]
    have hterm : ∀ m ∈ Finset.Icc 1 M,
        f m ≤ A * B ^ 2 * (N : ℝ) ^ (-(1 : ℝ) - 2 / (d : ℝ)) * (m : ℝ) ^ γ := by
      intro m hm_mem
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm_mem).1
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hw_le : ((m : ℝ) ^ (2 * s) + 1)⁻¹ ≤ (m : ℝ) ^ (-(2 * s)) := by
        rw [Real.rpow_neg hm_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hm_pos _) (by linarith)
      have hnorm_sq : partitionNorm R ^ 2 ≤ B ^ 2 * (N : ℝ) ^ (-(2 : ℝ) / (d : ℝ)) := by
        refine (pow_le_pow_left₀ (partitionNorm_nonneg R) hnorm 2).trans_eq ?_
        rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (-(1 : ℝ) / (d : ℝ))) 2,
          ← Real.rpow_mul hN_pos.le]
        congr 2; ring
      have hN_pow : (N : ℝ) ^ (-(2 : ℝ) / (d : ℝ)) / (N : ℝ) =
          (N : ℝ) ^ (-(1 : ℝ) - 2 / (d : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hN_pos]; congr 1; ring
      have hmode2 : sphereSobolevModeRmseSq d N m R ≤
          A * B ^ 2 * (N : ℝ) ^ (-(1 : ℝ) - 2 / (d : ℝ)) * ((m : ℝ) ^ (d - 1) * (m : ℝ) ^ 2) := by
        have hmode1 := sphereSobolevModeRmseSq_le_of_partitionNorm hd hm1 hR
        have hfin := finrank_harmonic_le_pow hd hm1
        calc sphereSobolevModeRmseSq d N m R
            ≤ _ := hmode1
          _ ≤ (A * (m : ℝ) ^ (d - 1)) * (m : ℝ) ^ 2 *
                (B ^ 2 * (N : ℝ) ^ (-(2 : ℝ) / (d : ℝ))) / (N : ℝ) := by gcongr
          _ = A * B ^ 2 * ((N : ℝ) ^ (-(2 : ℝ) / (d : ℝ)) / (N : ℝ)) *
                ((m : ℝ) ^ (d - 1) * (m : ℝ) ^ 2) := by ring
          _ = _ := by rw [hN_pow]
      have hmpow : (m : ℝ) ^ (-(2 * s)) * ((m : ℝ) ^ (d - 1) * (m : ℝ) ^ 2) = (m : ℝ) ^ γ := by
        rw [← Real.rpow_natCast (m : ℝ) (d - 1), ← Real.rpow_natCast (m : ℝ) 2,
          ← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]
        congr 1; dsimp only [γ]; rw [Nat.cast_sub hd, Nat.cast_one, Nat.cast_ofNat]; ring
      dsimp only [f]
      rw [ite_eq_right (by omega)]
      calc ((m : ℝ) ^ (2 * s) + 1)⁻¹ * sphereSobolevModeRmseSq d N m R
          ≤ (m : ℝ) ^ (-(2 * s)) * (A * B ^ 2 * (N : ℝ) ^ (-(1 : ℝ) - 2 / (d : ℝ)) *
              ((m : ℝ) ^ (d - 1) * (m : ℝ) ^ 2)) :=
            mul_le_mul hw_le hmode2 (sphereSobolevModeRmseSq_nonneg d N m R) (by positivity)
        _ = A * B ^ 2 * (N : ℝ) ^ (-(1 : ℝ) - 2 / (d : ℝ)) *
              ((m : ℝ) ^ (-(2 * s)) * ((m : ℝ) ^ (d - 1) * (m : ℝ) ^ 2)) := by ring
        _ = _ := by rw [hmpow]
    have hM_rpow : (M : ℝ) ^ (γ + 1) ≤ (2 : ℝ) ^ (γ + 1) * xN ^ (γ + 1) := by
      rw [← Real.mul_rpow (by positivity) hxN_pos.le]
      exact Real.rpow_le_rpow hM_pos.le hM_le_2xN hγ1_pos.le
    have hN_combine : (N : ℝ) ^ (-(1 : ℝ) - 2 / (d : ℝ)) * xN ^ (γ + 1) =
        (N : ℝ) ^ (-2 * s / (d : ℝ)) := by
      dsimp only [xN]
      rw [← Real.rpow_mul hN_pos.le, ← Real.rpow_add hN_pos]
      congr 1; dsimp only [γ]; field_simp [hd_pos.ne']; ring
    have hsum_Icc : ∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ γ ≤ (1 + (γ + 1)⁻¹) * (M : ℝ) ^ (γ + 1) := by
      rw [show Finset.Icc 1 M = Finset.Ico 1 (M + 1) by ext; simp,
        Finset.sum_Ico_succ_top hM1]
      have hIco := TauCeti.sum_Ico_rpow_le hγ M
      have htop : (M : ℝ) ^ γ ≤ (M : ℝ) ^ (γ + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM1) (by linarith)
      linarith [show (M : ℝ) ^ (γ + 1) / (γ + 1) = (γ + 1)⁻¹ * (M : ℝ) ^ (γ + 1) by ring]
    calc ∑ m ∈ Finset.Icc 1 M, f m
        ≤ ∑ m ∈ Finset.Icc 1 M, (A * B ^ 2 * (N : ℝ) ^ (-(1 : ℝ) - 2 / (d : ℝ)) * (m : ℝ) ^ γ) :=
          Finset.sum_le_sum hterm
      _ = A * B ^ 2 * (N : ℝ) ^ (-(1 : ℝ) - 2 / (d : ℝ)) * ∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ γ := by
          rw [← Finset.mul_sum]
      _ ≤ A * B ^ 2 * (N : ℝ) ^ (-(1 : ℝ) - 2 / (d : ℝ)) *
            ((1 + (γ + 1)⁻¹) * (M : ℝ) ^ (γ + 1)) :=
          mul_le_mul_of_nonneg_left hsum_Icc (by positivity)
      _ ≤ A * B ^ 2 * (N : ℝ) ^ (-(1 : ℝ) - 2 / (d : ℝ)) *
            ((1 + (γ + 1)⁻¹) * ((2 : ℝ) ^ (γ + 1) * xN ^ (γ + 1))) := by gcongr
      _ = C_lo * ((N : ℝ) ^ (-(1 : ℝ) - 2 / (d : ℝ)) * xN ^ (γ + 1)) := by dsimp only [C_lo]; ring
      _ = C_lo * (N : ℝ) ^ (-2 * s / (d : ℝ)) := by rw [hN_combine]
  have hhigh_sum : ∑' k : ℕ, f (k + (M + 1)) ≤ C_hi * (N : ℝ) ^ (-2 * s / (d : ℝ)) := by
    let g : ℕ → ℝ := fun k ↦ 2 * A * (N : ℝ)⁻¹ * ((M + 1 + k : ℕ) : ℝ) ^ (-α)
    have hg_sum : Summable g := by
      have hp_shift : Summable fun k : ℕ ↦ (((M + 1 + k : ℕ) : ℝ) ^ α)⁻¹ := by
        simpa [Nat.add_comm] using
          (summable_nat_add_iff (M + 1)).mpr (Real.summable_nat_rpow_inv.mpr hα)
      refine (hp_shift.mul_left (2 * A * (N : ℝ)⁻¹)).congr fun k ↦ ?_
      dsimp only [g]; rw [Real.rpow_neg (Nat.cast_nonneg _)]
    have hpt : ∀ k : ℕ, f (k + (M + 1)) ≤ g k := by
      intro k
      set m : ℕ := M + 1 + k
      have hm1 : 1 ≤ m := by dsimp only [m]; omega
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      rw [show k + (M + 1) = m by dsimp only [m]; omega]
      dsimp only [f, g]; rw [ite_eq_right (by omega)]
      have hw_le : ((m : ℝ) ^ (2 * s) + 1)⁻¹ ≤ (m : ℝ) ^ (-(2 * s)) := by
        rw [Real.rpow_neg hm_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hm_pos _) (by linarith)
      have hmpow : (m : ℝ) ^ (-(2 * s)) * (m : ℝ) ^ (d - 1) = (m : ℝ) ^ (-α) := by
        rw [← Real.rpow_natCast (m : ℝ) (d - 1), ← Real.rpow_add hm_pos]
        congr 1; dsimp only [α]; rw [Nat.cast_sub hd, Nat.cast_one]; ring
      have hmode := sphereSobolevModeRmseSq_le_two_mul_finrank_div m hR
      have hfin := finrank_harmonic_le_pow hd hm1
      calc ((m : ℝ) ^ (2 * s) + 1)⁻¹ * sphereSobolevModeRmseSq d N m R
          ≤ (m : ℝ) ^ (-(2 * s)) * (2 * (A * (m : ℝ) ^ (d - 1)) / (N : ℝ)) :=
            mul_le_mul hw_le (hmode.trans (by gcongr))
              (sphereSobolevModeRmseSq_nonneg d N m R) (by positivity)
        _ = 2 * A * (N : ℝ)⁻¹ * ((m : ℝ) ^ (-(2 * s)) * (m : ℝ) ^ (d - 1)) := by ring
        _ = 2 * A * (N : ℝ)⁻¹ * (m : ℝ) ^ (-α) := by rw [hmpow]
    have hM_neg : (M : ℝ) ^ (1 - α) ≤ xN ^ (1 - α) := by
      rw [show (1 - α) = -(α - 1) by ring, Real.rpow_neg hM_pos.le, Real.rpow_neg hxN_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hxN_pos _)
        (Real.rpow_le_rpow hxN_pos.le hM_ge_xN hα1_pos.le)
    have hN_combine : (N : ℝ)⁻¹ * xN ^ (1 - α) = (N : ℝ) ^ (-2 * s / (d : ℝ)) := by
      dsimp only [xN]
      rw [← Real.rpow_neg_one, ← Real.rpow_mul hN_pos.le, ← Real.rpow_add hN_pos]
      congr 1; dsimp only [α]; field_simp [hd_pos.ne']; ring
    have htail : ∑' k : ℕ, ((M + 1 + k : ℕ) : ℝ) ^ (-α) ≤ (α - 1)⁻¹ * (M : ℝ) ^ (1 - α) := by
      have h := TauCeti.tsum_natCast_add_rpow_neg_le hα.le hM1
      simpa only [show ∀ k : ℕ, k + M + 1 = M + 1 + k by omega, div_eq_inv_mul] using h
    calc ∑' k : ℕ, f (k + (M + 1))
        ≤ ∑' k : ℕ, g k := ((summable_nat_add_iff (M + 1)).mpr hf_sum).tsum_le_tsum hpt hg_sum
      _ = 2 * A * (N : ℝ)⁻¹ * ∑' k : ℕ, ((M + 1 + k : ℕ) : ℝ) ^ (-α) := by
          dsimp only [g]; rw [tsum_mul_left]
      _ ≤ 2 * A * (N : ℝ)⁻¹ * ((α - 1)⁻¹ * (M : ℝ) ^ (1 - α)) :=
          mul_le_mul_of_nonneg_left htail (by positivity)
      _ ≤ 2 * A * (N : ℝ)⁻¹ * ((α - 1)⁻¹ * xN ^ (1 - α)) := by gcongr
      _ = C_hi * ((N : ℝ)⁻¹ * xN ^ (1 - α)) := by dsimp only [C_hi]; ring
      _ = C_hi * (N : ℝ) ^ (-2 * s / (d : ℝ)) := by rw [hN_combine]
  have hsq : qmcJitteredRmse d N s R ^ 2 ≤
      (Real.sqrt (C_lo + C_hi) * (N : ℝ) ^ (-s / (d : ℝ))) ^ 2 := by
    have hrhs : (Real.sqrt (C_lo + C_hi) * (N : ℝ) ^ (-s / (d : ℝ))) ^ 2 =
        (C_lo + C_hi) * (N : ℝ) ^ (-2 * s / (d : ℝ)) := by
      rw [mul_pow, Real.sq_sqrt (by positivity),
        ← Real.rpow_natCast ((N : ℝ) ^ (-s / (d : ℝ))) 2, ← Real.rpow_mul hN_pos.le]
      congr 2; ring
    rw [hrhs, hsplit, add_mul]
    exact add_le_add hlow_sum hhigh_sum
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (qmcJitteredRmse_nonneg d N s R), Real.sqrt_sq (by positivity)] at hsqrt

private lemma qmcJitteredRmse_lower_bound
    {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs_lo : (d : ℝ) / 2 < s) :
    ∃ β' > 0, ∀ {N : ℕ}, 1 ≤ N →
      ∀ (R : Fin N → Set (UnitSphere d)),
      IsAreaRegularPartition d N R →
      β' * (N : ℝ) ^ (-s / (d : ℝ)) ≤ qmcJitteredRmse d N s R := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hs_pos : 0 < 2 * s := by linarith
  obtain ⟨C₀, _, c, hc⟩ := exists_flatTop_zonalKernel_l1_bound hd
  let C₁ : ℝ := max C₀ 1
  have hC₁_ge1 : 1 ≤ C₁ := le_max_right C₀ 1
  have hC₁_ge0 : C₀ ≤ C₁ := le_max_left C₀ 1
  have hC₁_pos : 0 < C₁ := by linarith
  let K : ℝ := (2 * C₁ * (Nat.factorial d : ℝ)) ^ ((1 : ℝ) / (d : ℝ))
  have hfac_ge1 : (1 : ℝ) ≤ (Nat.factorial d : ℝ) := by exact_mod_cast Nat.factorial_pos d
  have hK_ge1 : 1 ≤ K := Real.one_le_rpow (by nlinarith) (by positivity)
  have hK_pos : 0 < K := by linarith
  let Dconst : ℝ := 2 * (2 * (K + 1)) ^ (2 * s)
  have hD_pos : 0 < Dconst := by positivity
  let β' : ℝ := (Real.sqrt Dconst)⁻¹
  refine ⟨β', by positivity, fun {N} hN R hR ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let xN : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hxN_ge1 : 1 ≤ xN := Real.one_le_rpow (by exact_mod_cast hN) (by positivity)
  have hxN_pos : 0 < xN := by linarith
  let L : ℕ := ⌈K * xN⌉₊
  have hL_ge_KxN : K * xN ≤ (L : ℝ) := Nat.le_ceil (K * xN)
  have hL1 : 1 ≤ L := by exact_mod_cast ((by nlinarith : (1 : ℝ) ≤ K * xN).trans hL_ge_KxN)
  have hL_le : (L : ℝ) ≤ (K + 1) * xN := by
    nlinarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ K * xN)]
  obtain ⟨hc01, hc_lo, _, hL1_int⟩ := hc hL1
  let f : ℕ → ℝ := fun m ↦
    if m = 0 then 0 else ((m : ℝ) ^ (2 * s) + 1)⁻¹ * sphereSobolevModeRmseSq d N m R
  have hsum_le_rmse : ∑ m ∈ Finset.Icc 1 (2 * L), f m ≤ qmcJitteredRmse d N s R ^ 2 := by
    rw [qmcJitteredRmse_sq_eq_tsum hd hs_lo hR]
    refine (summable_sphereSobolevModeRmseSq hd hs_lo hR).sum_le_tsum (Finset.Icc 1 (2 * L))
      fun m _ ↦ ?_
    dsimp only [f]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (by positivity) (sphereSobolevModeRmseSq_nonneg d N m R)
  have hweighted_le :
      (((2 * L : ℕ) : ℝ) ^ (2 * s) + 1)⁻¹ *
          ∑ m ∈ Finset.Icc 1 (2 * L), c L m * sphereSobolevModeRmseSq d N m R ≤
        ∑ m ∈ Finset.Icc 1 (2 * L), f m := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm_mem ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm_mem).1
    have hm2L : m ≤ 2 * L := (Finset.mem_Icc.mp hm_mem).2
    dsimp only [f]; rw [ite_eq_right (by omega)]
    have hw_le : (((2 * L : ℕ) : ℝ) ^ (2 * s) + 1)⁻¹ ≤ ((m : ℝ) ^ (2 * s) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (add_le_add
        (Real.rpow_le_rpow (Nat.cast_nonneg m)
          (by exact_mod_cast hm2L : (m : ℝ) ≤ ((2 * L : ℕ) : ℝ)) hs_pos.le) le_rfl)
    exact mul_le_mul hw_le
      (mul_le_of_le_one_left (sphereSobolevModeRmseSq_nonneg d N m R) (hc01 m).2)
      (mul_nonneg (hc01 m).1 (sphereSobolevModeRmseSq_nonneg d N m R)) (by positivity)
  have hint_fsum : ∀ {μ : Measure (UnitSphere d)} (S : Finset ℕ) (F : ℕ → UnitSphere d → ℝ),
      (∀ m ∈ S, Integrable (F m) μ) →
      Integrable (fun a ↦ ∑ m ∈ S, F m a) μ ∧
        ∫ a, (∑ m ∈ S, F m a) ∂μ = ∑ m ∈ S, ∫ a, F m a ∂μ := by
    intro μ S F
    classical
    refine Finset.induction_on S (by simp) fun a s ha ih hF ↦ ?_
    obtain ⟨hs_int, hs_eq⟩ := ih fun m hm ↦ hF m (Finset.mem_insert_of_mem hm)
    have ha_int := hF a (Finset.mem_insert_self a s)
    simp_rw [Finset.sum_insert ha]
    exact ⟨ha_int.add hs_int, (integral_add ha_int hs_int).trans (by rw [hs_eq])⟩
  have hexpand :
      ∑ m ∈ Finset.Icc 1 (2 * L), c L m * sphereSobolevModeRmseSq d N m R =
        (∑ m ∈ Finset.Icc 1 (2 * L), c L m *
          (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) : ℝ)) / (N : ℝ) -
        ∑ i : Fin N, ∫ x in R i, (∫ y in R i,
          (∑ m ∈ Finset.Icc 1 (2 * L),
            c L m * (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m x : C(UnitSphere d, ℝ)) y)
          ∂(sphereProbMeasure d)) ∂(sphereProbMeasure d) := by
    have hsub : ∑ m ∈ Finset.Icc 1 (2 * L), c L m * sphereSobolevModeRmseSq d N m R =
        (∑ m ∈ Finset.Icc 1 (2 * L), c L m *
          (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) : ℝ)) / (N : ℝ) -
        ∑ m ∈ Finset.Icc 1 (2 * L), c L m * ∑ i : Fin N, ∫ x in R i, (∫ y in R i,
          (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m x : C(UnitSphere d, ℝ)) y
          ∂(sphereProbMeasure d)) ∂(sphereProbMeasure d) := by
      simp_rw [fun m ↦ sphereSobolevModeRmseSq_eq_sub m hR, mul_sub, Finset.sum_sub_distrib,
        ← mul_div_assoc, ← Finset.sum_div]
    rw [hsub]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hint_outer (m : ℕ) : IntegrableOn (fun x : UnitSphere d ↦
        c L m * ∫ y in R i,
          (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m x : C(UnitSphere d, ℝ)) y
          ∂(sphereProbMeasure d)) (R i) (sphereProbMeasure d) :=
      (((continuous_zonalHarmonic_prod d m).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integral_prod_left).const_mul (c L m)
    have hpull : ∑ m ∈ Finset.Icc 1 (2 * L), c L m * ∫ x in R i,
          (∫ y in R i, (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m x : C(UnitSphere d, ℝ)) y
            ∂(sphereProbMeasure d)) ∂(sphereProbMeasure d) =
        ∫ x in R i, (∑ m ∈ Finset.Icc 1 (2 * L), c L m * ∫ y in R i,
          (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m x : C(UnitSphere d, ℝ)) y
          ∂(sphereProbMeasure d)) ∂(sphereProbMeasure d) := by
      have hmul (m : ℕ) : c L m * ∫ x in R i,
            (∫ y in R i, (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m x : C(UnitSphere d, ℝ)) y
              ∂(sphereProbMeasure d)) ∂(sphereProbMeasure d) =
          ∫ x in R i, (c L m * ∫ y in R i,
            (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m x : C(UnitSphere d, ℝ)) y
            ∂(sphereProbMeasure d)) ∂(sphereProbMeasure d) :=
        (integral_const_mul (c L m) _).symm
      simp_rw [hmul]
      exact (hint_fsum _ _ fun m _ ↦ hint_outer m).2.symm
    rw [hpull]
    refine setIntegral_congr_fun (hR.isClosed_cell i).measurableSet fun x _ ↦ ?_
    simp_rw [← integral_const_mul]
    refine (hint_fsum _ _ fun m _ ↦ ?_).2.symm
    have hc_y : Continuous fun y : UnitSphere d ↦
        c L m * (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m x : C(UnitSphere d, ℝ)) y := by
      fun_prop
    exact (hc_y.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
  have hfirst_lb : 2 * C₁ ≤
      (∑ m ∈ Finset.Icc 1 (2 * L), c L m *
        (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) : ℝ)) / (N : ℝ) := by
    have hsub_sum : ∑ m ∈ Finset.Icc 1 L,
          (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) : ℝ) ≤
        ∑ m ∈ Finset.Icc 1 (2 * L), c L m *
          (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) : ℝ) := by
      have h1 : ∑ m ∈ Finset.Icc 1 L,
            (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) : ℝ) =
          ∑ m ∈ Finset.Icc 1 L, c L m *
            (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) : ℝ) :=
        Finset.sum_congr rfl fun m hm ↦ by rw [hc_lo m (Finset.mem_Icc.mp hm).2, one_mul]
      rw [h1]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
        fun m _ _ ↦ mul_nonneg (hc01 m).1 (Nat.cast_nonneg _)
    have hLd_ge : 2 * C₁ * (Nat.factorial d : ℝ) * (N : ℝ) ≤ (L : ℝ) ^ d := by
      have hKxN_pow : (K * xN) ^ d = 2 * C₁ * (Nat.factorial d : ℝ) * (N : ℝ) := by
        rw [mul_pow]; dsimp only [K, xN]
        rw [← Real.rpow_natCast _ d, ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast _ d, ← Real.rpow_mul hN_pos.le,
          one_div_mul_cancel hd_pos.ne', Real.rpow_one, Real.rpow_one]
      exact hKxN_pow.symm.le.trans (pow_le_pow_left₀ (by positivity) hL_ge_KxN d)
    have hdiv_lb : 2 * C₁ ≤ ((L : ℝ) ^ d / (Nat.factorial d : ℝ)) / (N : ℝ) := by
      rw [le_div_iff₀ hN_pos, le_div_iff₀ (by positivity)]; linarith
    exact hdiv_lb.trans (div_le_div_of_nonneg_right
      ((sum_finrank_harmonicSubmodule_ge hd hL1).trans hsub_sum) hN_pos.le)
  have hsecond_ub :
      ∑ i : Fin N, ∫ x in R i, (∫ y in R i,
        (∑ m ∈ Finset.Icc 1 (2 * L),
          c L m * (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m x : C(UnitSphere d, ℝ)) y)
        ∂(sphereProbMeasure d)) ∂(sphereProbMeasure d) ≤ C₁ := by
    have hcont_xy : Continuous fun p : UnitSphere d × UnitSphere d ↦
        ∑ m ∈ Finset.Icc 1 (2 * L),
          c L m * (MvPolynomial.zonalHarmonic (σ :=
            Fin (d + 1)) m p.1 : C(UnitSphere d, ℝ)) p.2 := by
      have := continuous_zonalHarmonic_prod d
      fun_prop
    have hcell_ub (i : Fin N) :
        ∫ x in R i, (∫ y in R i,
          (∑ m ∈ Finset.Icc 1 (2 * L),
            c L m * (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m x : C(UnitSphere d, ℝ)) y)
          ∂(sphereProbMeasure d)) ∂(sphereProbMeasure d) ≤ C₁ * (N : ℝ)⁻¹ := by
      have hint_outer : IntegrableOn (fun x : UnitSphere d ↦
          ∫ y in R i, (∑ m ∈ Finset.Icc 1 (2 * L),
            c L m * (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m x : C(UnitSphere d, ℝ)) y)
          ∂(sphereProbMeasure d)) (R i) (sphereProbMeasure d) :=
        (hcont_xy.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).integral_prod_left
      have hinner_ub (x : UnitSphere d) (_hx : x ∈ R i) :
          ∫ y in R i, (∑ m ∈ Finset.Icc 1 (2 * L),
              c L m * (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m x : C(UnitSphere d, ℝ)) y)
            ∂(sphereProbMeasure d) ≤ C₁ := by
        have hcont_y : Continuous fun y : UnitSphere d ↦
            ∑ m ∈ Finset.Icc 1 (2 * L),
              c L m * (MvPolynomial.zonalHarmonic (σ :=
                Fin (d + 1)) m x : C(UnitSphere d, ℝ)) y := by
          fun_prop
        have hint_abs : Integrable (fun y : UnitSphere d ↦
            |∑ m ∈ Finset.Icc 1 (2 * L),
              c L m * (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m x : C(UnitSphere d, ℝ)) y|)
            (sphereProbMeasure d) :=
          hcont_y.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hint_y := hcont_y.integrable_of_hasCompactSupport (μ := sphereProbMeasure d)
          (HasCompactSupport.of_compactSpace _)
        refine (setIntegral_mono_on hint_y.integrableOn
          hint_abs.integrableOn (hR.isClosed_cell i).measurableSet fun _ _ ↦ le_abs_self _).trans ?_
        exact (setIntegral_le_integral hint_abs (ae_of_all _ fun _ ↦ abs_nonneg _)).trans
          ((hL1_int x).trans hC₁_ge0)
      calc ∫ x in R i, (∫ y in R i, (∑ m ∈ Finset.Icc 1 (2 * L),
              c L m * (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m x : C(UnitSphere d, ℝ)) y)
            ∂(sphereProbMeasure d)) ∂(sphereProbMeasure d)
          ≤ ∫ _x in R i, C₁ ∂(sphereProbMeasure d) :=
            setIntegral_mono_on hint_outer (integrableOn_const (hs := measure_ne_top _ _))
              (hR.isClosed_cell i).measurableSet hinner_ub
        _ = C₁ * (N : ℝ)⁻¹ := by rw [setIntegral_const, smul_eq_mul, hR.measureReal_eq i, mul_comm]
    calc ∑ i : Fin N, ∫ x in R i, (∫ y in R i, (∑ m ∈ Finset.Icc 1 (2 * L),
            c L m * (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m x : C(UnitSphere d, ℝ)) y)
          ∂(sphereProbMeasure d)) ∂(sphereProbMeasure d)
        ≤ ∑ _i : Fin N, C₁ * (N : ℝ)⁻¹ := Finset.sum_le_sum fun i _ ↦ hcell_ub i
      _ = C₁ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hN_pos.ne']
  have hdiff_ge1 : (1 : ℝ) ≤
    ∑ m ∈ Finset.Icc 1 (2 * L), c L m * sphereSobolevModeRmseSq d N m R := by
    rw [hexpand]; linarith
  have hdenom_ub : (((2 * L : ℕ) : ℝ) ^ (2 * s) + 1) ≤ Dconst * (N : ℝ) ^ (2 * s / (d : ℝ)) := by
    have h2L_pow_ge1 : (1 : ℝ) ≤ ((2 * L : ℕ) : ℝ) ^ (2 * s) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ 2 * L)) hs_pos.le
    have h2L_rpow : ((2 * L : ℕ) : ℝ) ^ (2 * s) ≤ (2 * (K + 1)) ^ (2 * s) * xN ^ (2 * s) := by
      rw [← Real.mul_rpow (by positivity) hxN_pos.le]
      exact Real.rpow_le_rpow (by positivity) (by push_cast; linarith) hs_pos.le
    have hxN_pow : xN ^ (2 * s) = (N : ℝ) ^ (2 * s / (d : ℝ)) := by
      dsimp only [xN]; rw [← Real.rpow_mul hN_pos.le]; congr 1; ring
    dsimp only [Dconst]; rw [hxN_pow] at h2L_rpow; linarith
  have hsq : (β' * (N : ℝ) ^ (-s / (d : ℝ))) ^ 2 ≤ qmcJitteredRmse d N s R ^ 2 := by
    have hlhs : (β' * (N : ℝ) ^ (-s / (d : ℝ))) ^ 2 =
        (Dconst * (N : ℝ) ^ (2 * s / (d : ℝ)))⁻¹ := by
      rw [show β' = (Real.sqrt Dconst)⁻¹ from rfl, mul_pow, inv_pow, Real.sq_sqrt hD_pos.le,
        ← Real.rpow_natCast ((N : ℝ) ^ (-s / (d : ℝ))) 2, ← Real.rpow_mul hN_pos.le,
        show (-s / (d : ℝ)) * ((2 : ℕ) : ℝ) = -(2 * s / (d : ℝ)) by push_cast; ring,
        Real.rpow_neg hN_pos.le, mul_inv]
      dsimp only [Dconst]; rw [mul_inv]; ring
    rw [hlhs]
    calc (Dconst * (N : ℝ) ^ (2 * s / (d : ℝ)))⁻¹
        ≤ (((2 * L : ℕ) : ℝ) ^ (2 * s) + 1)⁻¹ := inv_anti₀ (by positivity) hdenom_ub
      _ = (((2 * L : ℕ) : ℝ) ^ (2 * s) + 1)⁻¹ * 1 := (mul_one _).symm
      _ ≤ (((2 * L : ℕ) : ℝ) ^ (2 * s) + 1)⁻¹ *
            ∑ m ∈ Finset.Icc 1 (2 * L), c L m * sphereSobolevModeRmseSq d N m R :=
          mul_le_mul_of_nonneg_left hdiff_ge1 (by positivity)
      _ ≤ ∑ m ∈ Finset.Icc 1 (2 * L), f m := hweighted_le
      _ ≤ qmcJitteredRmse d N s R ^ 2 := hsum_le_rmse
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (qmcJitteredRmse_nonneg d N s R)] at hsqrt

/-- **Brauchart–Saff–Sloan–Womersley Jittered QMC Error Bounds**
(J. S. Brauchart, E. B. Saff, I. H. Sloan, and R. S. Womersley, 2014,
*QMC designs: optimal order Quasi Monte Carlo integration schemes on the sphere*,
*Mathematics of Computation* (*Math. Comp.*) 83(290), 2821–2851, Theorem 24): for every sphere
dimension `d ≥ 1`, Sobolev smoothness `d / 2 < s < d / 2 + 1`, and partition-norm constant
`B > 0`, there exist constants `β' > 0` and `β > 0` such that for every `N ≥ 1` and every `N`-cell
area-regular partition `R` of $S^d$ satisfying `partitionNorm R ≤ B * N ^ (-1 / d)`, the
root-mean-square worst-case Sobolev error under jittered sampling satisfies
`β' * N ^ (-s / d) ≤ qmcJitteredRmse d N s R ≤ β * N ^ (-s / d)`. -/
theorem brauchart_qmc_jittered_error_bounds
    {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs_lo : (d : ℝ) / 2 < s)
    (hs_hi : s < (d : ℝ) / 2 + 1) {B : ℝ} (hB : 0 < B) :
    ∃ β' > 0, ∃ β > 0, ∀ {N : ℕ}, 1 ≤ N →
      ∀ (R : Fin N → Set (UnitSphere d)),
      IsAreaRegularPartition d N R →
      partitionNorm R ≤ B * (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) →
      β' * (N : ℝ) ^ (-s / (d : ℝ)) ≤ qmcJitteredRmse d N s R ∧
        qmcJitteredRmse d N s R ≤ β * (N : ℝ) ^ (-s / (d : ℝ)) := by
  obtain ⟨β', hβ', hlo⟩ := qmcJitteredRmse_lower_bound hd hs_lo
  obtain ⟨β, hβ, hhi⟩ := qmcJitteredRmse_upper_bound hd hs_lo hs_hi hB
  exact ⟨β', hβ', β, hβ, fun hN R hR hnorm ↦ ⟨hlo hN R hR, hhi hN R hR hnorm⟩⟩

/-- Existence of area-regular partitions on $S^d$ ($d \ge 1$) achieving the optimal two-sided
jittered QMC Sobolev error rate $N^{-s/d}$ in the range $d / 2 < s < d / 2 + 1$. -/
theorem exists_jittered_qmc_error_bounds {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs_lo : (d : ℝ) / 2 < s) (hs_hi : s < (d : ℝ) / 2 + 1) :
    ∃ β' > 0, ∃ β > 0, ∀ {N : ℕ}, 1 ≤ N →
      ∃ R : Fin N → Set (UnitSphere d),
        IsAreaRegularPartition d N R ∧
          β' * (N : ℝ) ^ (-s / (d : ℝ)) ≤ qmcJitteredRmse d N s R ∧
          qmcJitteredRmse d N s R ≤ β * (N : ℝ) ^ (-s / (d : ℝ)) := by
  obtain ⟨B, hB, hpart⟩ := exists_areaRegularPartition_norm_le hd
  obtain ⟨β', hβ', β, hβ, hbounds⟩ := brauchart_qmc_jittered_error_bounds hd hs_lo hs_hi hB
  refine ⟨β', hβ', β, hβ, fun {N} hN ↦ ?_⟩
  obtain ⟨R, hR_part, hR_norm⟩ := hpart N hN
  exact ⟨R, hR_part, hbounds hN R hR_part hR_norm⟩

end BrauchartBounds

end Quadrature

end

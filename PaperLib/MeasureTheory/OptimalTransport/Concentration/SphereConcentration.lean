module

public import PaperLib.MeasureTheory.OptimalTransport.BoxDistance
public import PaperLib.MeasureTheory.OptimalTransport.Concentration.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments
import TauCeti.Topology.MetricSpace.Lipschitz.Extension

/-!
# Sphere Concentration, Non-Compactness, and Gaussian Projections

Constructs the canonical high-dimensional spheres $S^n(\sqrt{n})$ and standard Gaussian spaces
$\gamma^k$ (`MetricMeasure.sphereMM` and `MetricMeasure.stdGaussianMM`), proves that
$\{S^n(\sqrt{n})\}_{n \ge 1}$ has no Cauchy subsequence in `MeasureTheory.obsEDist`, and
establishes the Gaussian projection limit and radial Lipschitz cube approximation lemmas under
standard Lean axioms.

## References

* Shigeaki Yokota, *Metrization of the Fell Topology and the Wijsman Topology for the Box Metric
  on Closed Downward Families*, arXiv:2610.27795 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace unitInterval

namespace MetricMeasure

/-! ### Part 1: Canonical Spheres and Standard Gaussians -/

private def scaleSphereMap (n : ℕ) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) (√(n : ℝ)) :=
  ⟨√(n : ℝ) • x.val, by rw [mem_sphere_zero_iff_norm, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mem_sphere_zero_iff_norm.mp x.property, mul_one]⟩

private lemma scaleSphereMap_apply (n : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (scaleSphereMap n x : EuclideanSpace ℝ (Fin (n + 1))) = √(n : ℝ) • x.val := rfl

private lemma continuous_scaleSphereMap (n : ℕ) : Continuous (scaleSphereMap n) :=
  continuous_induced_rng.2 (by fun_prop : Continuous fun
    x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ √(n : ℝ) • x.val)

/-- Normalized uniform probability measure on the `n`-dimensional Euclidean sphere of radius
$\sqrt{n}$ in $\mathbb{R}^{n+1}$. -/
def sphereMeasure (n : ℕ) :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) (√(n : ℝ))) :=
  (TauCeti.Probability.uniformSphereMeasure _).map (scaleSphereMap n)

instance instIsProbabilityMeasureSphereMeasure (n : ℕ) :
    IsProbabilityMeasure (sphereMeasure n) :=
  ⟨by rw [sphereMeasure, Measure.map_apply (continuous_scaleSphereMap n).measurable .univ]; simp⟩

/-- The finite metric measure space of `sphereMeasure n` carries a probability measure. -/
theorem isProbabilityMeasure_sphereSpace (n : ℕ) :
    IsProbabilityMeasure (TauCeti.MetricMeasureSpace.ofFinite (sphereMeasure n)).reference := by
  rw [TauCeti.MetricMeasureSpace.reference_ofFinite]; infer_instance

/-- For $1 \le n$, `sphereMeasure n` has full topological support on $S^n(\sqrt{n})$. -/
theorem support_sphereSpace (n : ℕ) (hn : 1 ≤ n) :
    (TauCeti.MetricMeasureSpace.ofFinite (sphereMeasure n)).support = Set.univ := by
  have hp : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by positivity)
  let e : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) (√(n : ℝ)) :=
    { toFun := scaleSphereMap n
      invFun := fun y ↦ ⟨(√(n : ℝ))⁻¹ • y.val, by rw [mem_sphere_zero_iff_norm, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
        mem_sphere_zero_iff_norm.mp y.property, inv_mul_cancel₀ hp.ne']⟩
      left_inv := fun x ↦ Subtype.ext <| by simp [scaleSphereMap_apply, smul_smul, hp.ne']
      right_inv := fun y ↦ Subtype.ext <| by simp [scaleSphereMap_apply, smul_smul, hp.ne']
      continuous_toFun := continuous_scaleSphereMap n
      continuous_invFun := continuous_induced_rng.2 (by fun_prop : Continuous fun
        y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) (√(n : ℝ)) ↦
          (√(n : ℝ))⁻¹ • y.val) }
  rw [TauCeti.MetricMeasureSpace.support_def, TauCeti.MetricMeasureSpace.reference_ofFinite,
    sphereMeasure, show (scaleSphereMap n : _ → _) = e from rfl, Measure.support_map_homeomorph,
    TauCeti.Probability.support_uniformSphereMeasure, Set.image_univ, EquivLike.range_eq_univ]

/-- Canonical `n`-dimensional Euclidean sphere of radius $\sqrt{n}$ ($n \ge 1$) with its
normalized surface probability measure, bundled as a `FullProbMMSpace`. -/
@[expose] def sphereMM (n : ℕ) (hn : 1 ≤ n) : FullProbMMSpace :=
  ⟨Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) (√(n : ℝ)), inferInstance, inferInstance,
    Metric.isClosed_sphere.isComplete.completeSpace_coe, inferInstance, inferInstance,
    TauCeti.MetricMeasureSpace.ofFinite (sphereMeasure n),
    isProbabilityMeasure_sphereSpace n, support_sphereSpace n hn⟩

/-- Reference measure of `sphereMM n hn` is `sphereMeasure n`. -/
@[simp] theorem sphereMM_reference (n : ℕ) (hn : 1 ≤ n) :
    (sphereMM n hn).space.reference = sphereMeasure n :=
  TauCeti.MetricMeasureSpace.reference_ofFinite (sphereMeasure n)

private def baseSpherePt (n : ℕ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  ⟨EuclideanSpace.single 0 1, by rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩

private def stdGaussianToSphere (n : ℕ) (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (sphereMM n hn).carrier := scaleSphereMap n (TauCeti.sphereDirection (baseSpherePt n) x)

private lemma measurable_stdGaussianToSphere (n : ℕ) (hn : 1 ≤ n) :
    Measurable (stdGaussianToSphere n hn) :=
  (continuous_scaleSphereMap n).measurable.comp (TauCeti.measurable_sphereDirection _)

private lemma map_stdGaussianToSphere (n : ℕ) (hn : 1 ≤ n) :
    (stdGaussian (EuclideanSpace ℝ (Fin (n + 1)))).map (stdGaussianToSphere n hn) =
      (sphereMM n hn).space.reference := by
  rw [sphereMM_reference, sphereMeasure, ← TauCeti.Probability.stdGaussian_map_sphereDirection
    (baseSpherePt n), Measure.map_map (continuous_scaleSphereMap n).measurable
    (TauCeti.measurable_sphereDirection _)]; rfl

/-- The finite metric measure space of `stdGaussian` on $\mathbb{R}^k$ is a probability space. -/
theorem isProbabilityMeasure_stdGaussianSpace (k : ℕ) : IsProbabilityMeasure
    (TauCeti.MetricMeasureSpace.ofFinite (stdGaussian (EuclideanSpace ℝ (Fin k)))).reference := by
  rw [TauCeti.MetricMeasureSpace.reference_ofFinite]; infer_instance

/-- `stdGaussian` on $\mathbb{R}^k$ has full topological support. -/
theorem support_stdGaussianSpace (k : ℕ) : (TauCeti.MetricMeasureSpace.ofFinite
    (stdGaussian (EuclideanSpace ℝ (Fin k)))).support = Set.univ := by
  rw [TauCeti.MetricMeasureSpace.support_def, TauCeti.MetricMeasureSpace.reference_ofFinite]
  exact TauCeti.Probability.support_stdGaussian (EuclideanSpace ℝ (Fin k))

/-- Canonical $k$-dimensional Euclidean space equipped with the standard Gaussian measure,
bundled as a `FullProbMMSpace`. -/
@[expose] def stdGaussianMM (k : ℕ) : FullProbMMSpace :=
  ⟨EuclideanSpace ℝ (Fin k), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, TauCeti.MetricMeasureSpace.ofFinite (stdGaussian (EuclideanSpace ℝ (Fin k))),
    isProbabilityMeasure_stdGaussianSpace k, support_stdGaussianSpace k⟩

/-- Reference measure of `stdGaussianMM k` is `stdGaussian (EuclideanSpace ℝ (Fin k))`. -/
@[simp] theorem stdGaussianMM_reference (k : ℕ) :
    (stdGaussianMM k).space.reference = stdGaussian (EuclideanSpace ℝ (Fin k)) :=
  TauCeti.MetricMeasureSpace.reference_ofFinite (stdGaussian (EuclideanSpace ℝ (Fin k)))

/-! ### Part 2: Non-Cauchyness of `sphereMM` in Observable Distance -/

private lemma integral_inner_sphereMeasure (n : ℕ) (u : EuclideanSpace ℝ (Fin (n + 1))) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) (√(n : ℝ)),
      ⟪u, (x : EuclideanSpace ℝ (Fin (n + 1)))⟫ ∂sphereMeasure n = 0 := by
  rw [sphereMeasure, integral_map (continuous_scaleSphereMap n).measurable.aemeasurable
    (by fun_prop)]
  simp only [scaleSphereMap_apply, real_inner_smul_right, integral_const_mul,
    integral_inner ((TauCeti.Probability.memLp_coe_uniformSphereMeasure 1).integrable le_rfl),
    TauCeti.Probability.integral_coe_uniformSphereMeasure, inner_zero_right, mul_zero]

private lemma integral_inner_sq_sphereMeasure (n : ℕ) (u : EuclideanSpace ℝ (Fin (n + 1))) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) (√(n : ℝ)),
      ⟪u, (x : EuclideanSpace ℝ (Fin (n + 1)))⟫ ^ 2 ∂sphereMeasure n =
      (n : ℝ) * ‖u‖ ^ 2 / (n + 1 : ℝ) := by
  rw [sphereMeasure, integral_map (continuous_scaleSphereMap n).measurable.aemeasurable
    (by fun_prop)]
  simp_rw [scaleSphereMap_apply, real_inner_smul_right, mul_pow, Real.sq_sqrt n.cast_nonneg, sq]
  rw [integral_const_mul, TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure,
    real_inner_self_eq_norm_sq, finrank_euclideanSpace_fin, Nat.cast_add, Nat.cast_one]; ring

private lemma integral_inner_pow_four_sphereMeasure_le (n : ℕ)
    (u : EuclideanSpace ℝ (Fin (n + 1))) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) (√(n : ℝ)),
      ⟪u, (x : EuclideanSpace ℝ (Fin (n + 1)))⟫ ^ 4 ∂sphereMeasure n ≤ 3 * ‖u‖ ^ 4 := by
  let E := EuclideanSpace ℝ (Fin (n + 1)); let S := Metric.sphere (0 : E) 1
  let χ := TauCeti.Probability.chiMeasure ((n + 1 : ℕ) : ℝ) 1
  have : IsProbabilityMeasure χ :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure (by positivity) one_pos
  have hG4 : ∫ g : E, ⟪u, g⟫ ^ 4 ∂stdGaussian E = 3 * ‖u‖ ^ 4 := by
    have hL := (isGaussian_stdGaussian (E := E)).map_eq_gaussianReal (innerSL ℝ u)
    rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm] at hL
    have hg := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 (Real.toNNReal (‖u‖ ^ 2))
    simp only [sub_zero, Real.coe_toNNReal _ (sq_nonneg _),
      show (‖u‖ ^ 2) ^ 2 = ‖u‖ ^ 4 by ring] at hg
    simpa [innerSL_apply_apply] using ((integral_map (by fun_prop) (by fun_prop)).symm.trans
      (congrArg (fun ν : Measure ℝ ↦ ∫ t, t ^ 4 ∂ν) hL)).trans hg
  have hprod : ∫ g : E, ⟪u, g⟫ ^ 4 ∂stdGaussian E = (∫ y : S, ⟪u, (y : E)⟫ ^ 4
      ∂TauCeti.Probability.uniformSphereMeasure E) * ∫ r : ℝ, r ^ 4 ∂χ := by
    have hm := integral_map (μ := stdGaussian E) ((TauCeti.measurable_sphereDirection
      (baseSpherePt n)).prodMk measurable_norm).aemeasurable
      (f := fun p : S × ℝ ↦ ⟪u, (p.1 : E)⟫ ^ 4 * p.2 ^ 4) (by fun_prop)
    rw [TauCeti.Probability.stdGaussian_map_sphereDirection_prod_norm (baseSpherePt n),
      finrank_euclideanSpace_fin, integral_prod_mul (fun y : S ↦ ⟪u, (y : E)⟫ ^ 4) (· ^ 4)] at hm
    refine Eq.trans (congrArg (∫ g, · g ∂stdGaussian E) <| funext fun g ↦ ?_) hm.symm
    by_cases hg : g = 0; · simp [hg]
    conv_lhs => rw [← show ‖g‖ • (TauCeti.sphereDirection (baseSpherePt n) g : E) = g by
      rw [TauCeti.coe_sphereDirection_of_ne_zero _ hg, NormedSpace.normalize,
        smul_inv_smul₀ (norm_ne_zero_iff.mpr hg)], real_inner_smul_right, mul_pow, mul_comm]
  have hchi4 : ∫ r : ℝ, r ^ 4 ∂χ = ((n : ℝ) + 1) * ((n : ℝ) + 3) := by
    rw [TauCeti.Probability.integral_pow_chiMeasure (by positivity) one_pos 4, one_pow, one_mul,
      show ((4 : ℕ) : ℝ) / 2 = 2 by norm_num, show (((n + 1 : ℕ) : ℝ) + (4 : ℕ)) / 2 =
        (((n : ℝ) + 1) / 2 + 1) + 1 by push_cast; ring, Real.Gamma_add_one (by positivity),
      Real.Gamma_add_one (by positivity)]
    have hg0 := (Real.Gamma_pos_of_pos (by positivity : 0 < ((n + 1 : ℕ) : ℝ) / 2)).ne'
    push_cast; field_simp [hg0]; ring
  rw [sphereMeasure, integral_map (continuous_scaleSphereMap n).measurable.aemeasurable
    (by fun_prop)]
  simp_rw [scaleSphereMap_apply, real_inner_smul_right, mul_pow,
    show (√(n : ℝ)) ^ 4 = ((√(n : ℝ)) ^ 2) ^ 2 by ring, Real.sq_sqrt n.cast_nonneg]
  rw [integral_const_mul, show ∫ y : S, ⟪u, (y : E)⟫ ^ 4
      ∂TauCeti.Probability.uniformSphereMeasure E = 3 * ‖u‖ ^ 4 / (((n : ℝ) + 1) *
        ((n : ℝ) + 3)) by rw [hchi4, hG4] at hprod; field_simp; linarith,
    mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [pow_nonneg (norm_nonneg u) 4]

private lemma not_small_concentration_of_moments {W : I → ℝ} (hW_int : Integrable W volume)
    (hW_int2 : Integrable (fun s ↦ W s ^ 2) volume)
    (hW_int4 : Integrable (fun s ↦ W s ^ 4) volume) (hW_mean : ∫ s, W s ∂volume = 0)
    (hW_sq_ge : 1 ≤ ∫ s, W s ^ 2 ∂volume) (hW_four : ∫ s, W s ^ 4 ∂volume ≤ 12)
    {c : ℝ} {A : Set I} (hA : MeasurableSet A) (hAc : volume Aᶜ ≤ ENNReal.ofReal (10⁻¹ ^ 4))
    (hW_bd : ∀ s ∈ A, |W s - c| ≤ 10⁻¹ ^ 4) : False := by
  let δ : ℝ := 10⁻¹ ^ 4
  have hAc_r : volume.real Aᶜ ≤ δ := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hAc).trans_eq
    (ENNReal.toReal_ofReal (by positivity))
  have h_eq : (fun s ↦ (W s - c) ^ 2) = fun s ↦ (W s ^ 2 - 2 * c * W s) + c ^ 2 := by ext s; ring
  have hsq_diff : Integrable (fun s ↦ (W s - c) ^ 2) volume :=
    h_eq ▸ (hW_int2.sub (hW_int.const_mul _)).add (integrable_const _)
  have hlow : 1 + c ^ 2 ≤ ∫ s, (W s - c) ^ 2 ∂volume := by
    rw [h_eq, integral_add (show Integrable (fun s ↦ W s ^ 2 - 2 * c * W s) volume from
      hW_int2.sub (hW_int.const_mul _)) (integrable_const _), integral_sub hW_int2
      (hW_int.const_mul _), integral_const_mul, hW_mean]; simp; linarith
  have hA_int : ∫ s in A, (W s - c) ^ 2 ∂volume ≤ δ ^ 2 :=
    (setIntegral_mono_on hsq_diff.integrableOn (integrableOn_const (C := δ ^ 2) (by simp)) hA
      fun s hs ↦ by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hW_bd s hs) 2).trans
      (((setIntegral_const _).trans (smul_eq_mul _ _)).trans_le <| mul_le_of_le_one_left
        (by positivity) ((measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ))
  have hAc_int : ∫ s in Aᶜ, (W s - c) ^ 2 ∂volume ≤ δ * (100 + 2 * c ^ 2) + 12 / 100 := by
    have hm := setIntegral_mono_on hsq_diff.integrableOn
      (show IntegrableOn (fun s ↦ (100 + 2 * c ^ 2) + W s ^ 4 / 100) Aᶜ volume from
        (integrableOn_const (by simp)).add (hW_int4.integrableOn.div_const 100)) hA.compl
      fun s _ ↦ by nlinarith [sq_nonneg (W s + c), sq_nonneg (W s ^ 2 - 100)]
    rw [integral_add (integrableOn_const (by simp)) (hW_int4.integrableOn.div_const 100),
      setIntegral_const, smul_eq_mul, integral_div] at hm
    exact hm.trans <| add_le_add (mul_le_mul_of_nonneg_right hAc_r (by positivity))
      (div_le_div_of_nonneg_right ((setIntegral_le_integral hW_int4
        (ae_of_all _ fun _ ↦ by positivity)).trans hW_four) (by norm_num))
  have hsum := add_le_add hA_int hAc_int; rw [integral_add_compl hA hsq_diff] at hsum
  dsimp [δ] at hsum; nlinarith [sq_nonneg c]

/-- No subsequence of the canonical spheres $\{S^n(\sqrt{n})\}_{n \ge 1}$ is Cauchy
with respect to Gromov's observable distance `MeasureTheory.obsEDist`. -/
theorem not_exists_cauchy_subseq_obsEDist_sphereMM :
    ¬ ∃ (φ : ℕ → ℕ) (hφ1 : ∀ k, 1 ≤ φ k), StrictMono φ ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
        MeasureTheory.obsEDist (sphereMM (φ i) (hφ1 i)).space.reference
          (sphereMM (φ j) (hφ1 j)).space.reference < ε := by
  rintro ⟨φ, hφ1, hmono, hCauchy⟩
  let εobs : ℝ≥0∞ := ENNReal.ofReal (10⁻¹ ^ 5)
  obtain ⟨N₀, hN₀⟩ := hCauchy εobs (ENNReal.ofReal_pos.mpr (by positivity))
  let m := φ N₀; let C := (sphereMM m (hφ1 N₀)).carrier
  have : CompactSpace C := isCompact_iff_compactSpace.mp (isCompact_sphere 0 (√(m : ℝ)))
  let y₀ : C := Classical.arbitrary C; let R : ℝ := 2 * √(m : ℝ)
  let K : Set (C →ᵇ ℝ) := {g | LipschitzWith 1 g ∧ g y₀ = 0}
  have hK_cl : IsClosed K := ((show {g : C →ᵇ ℝ | LipschitzWith 1 g} = ⋂ y₁ : C, ⋂ y₂ : C,
      {g : C →ᵇ ℝ | dist (g y₁) (g y₂) ≤ dist y₁ y₂} from by
        ext g; simp [lipschitzWith_iff_dist_le_mul]) ▸ isClosed_iInter fun y₁ ↦
      isClosed_iInter fun y₂ ↦ isClosed_le (continuous_dist.comp
        ((continuous_eval_const y₁).prodMk (continuous_eval_const y₂))) continuous_const).inter
    (isClosed_eq (continuous_eval_const y₀) continuous_const)
  have hK_in (g : C →ᵇ ℝ) (y : C) (hg : g ∈ K) : g y ∈ Set.Icc (-R) R := abs_le.mp <| by
    have hdy : dist y y₀ ≤ R := (dist_triangle y.val 0 y₀.val).trans_eq <| by
      rw [dist_comm 0 y₀.val, y.property, y₀.property]; dsimp [R]; ring
    simpa [hg.2, Real.dist_eq] using
      (by simpa using hg.1.dist_le_mul y y₀ : dist (g y) (g y₀) ≤ dist y y₀).trans hdy
  obtain ⟨t, ht_fin, ht_cov⟩ := (Metric.totallyBounded_iff.mp
    (BoundedContinuousFunction.arzela_ascoli₂ (Set.Icc (-R) R) isCompact_Icc K hK_cl hK_in
      (Metric.equicontinuous_of_continuity_modulus id tendsto_id _ fun x y ⟨g, hg⟩ ↦ by
        simpa using hg.1.dist_le_mul x y)).totallyBounded) (10⁻¹ ^ 5) (by positivity)
  let T := ht_fin.toFinset; let i₁ := max N₀ T.card; let n := φ i₁; have hn := hφ1 i₁
  have hcard : T.card < n + 1 := Nat.lt_succ_of_le ((le_max_right N₀ T.card).trans (hmono.id_le _))
  have hobs := hN₀ i₁ (le_max_left _ _) N₀ le_rfl; rw [obsEDist_def] at hobs
  obtain ⟨ψ₁, ψ₂, hψ₁, hψ₂, hH⟩ := by simpa only [iInf_lt_iff] using hobs
  let f : Fin (n + 1) → (sphereMM n hn).carrier → ℝ := fun j x ↦ x.val j
  have hf_lip (j : Fin (n + 1)) : LipschitzWith 1 (f j) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq]
      exact (PiLp.norm_apply_le (x.val - y.val) j).trans_eq (dist_eq_norm x.val y.val).symm
  choose g hg_lip hkf using fun j : Fin (n + 1) ↦ show ∃ g : C → ℝ, LipschitzWith 1 g ∧
      kyFanEDist volume (f j ∘ ψ₁) (g ∘ ψ₂) < εobs from by
    have hlt := (le_iSup₂ (f := fun u _ ↦ ⨅ v ∈ (· ∘ ψ₂) '' {g : C → ℝ | LipschitzWith 1 g},
      kyFanEDist volume u v) (f j ∘ ψ₁) ⟨f j, hf_lip j, rfl⟩).trans_lt
      ((le_max_left _ _).trans_lt hH)
    obtain ⟨_, ⟨g, hg_lip, rfl⟩, hkf⟩ := by simpa only [iInf_lt_iff, exists_prop] using hlt
    exact ⟨g, hg_lip, hkf⟩
  let g' : Fin (n + 1) → C →ᵇ ℝ := fun j ↦ BoundedContinuousFunction.mkOfCompact
    ⟨fun y ↦ g j y - g j y₀, (hg_lip j).continuous.sub continuous_const⟩
  choose h hT hh_dist using fun j : Fin (n + 1) ↦ show ∃ h ∈ T, dist (g' j) h < 10⁻¹ ^ 5 from by
    obtain ⟨h, hht, hd⟩ := mem_iUnion₂.mp (ht_cov (show g' j ∈ K from
      ⟨LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
        simpa [g', Real.dist_eq] using (hg_lip j).dist_le_mul y₁ y₂, sub_self _⟩))
    exact ⟨h, ht_fin.mem_toFinset.mpr hht, by simpa [Metric.mem_ball, dist_comm] using hd⟩
  obtain ⟨j, -, k, -, hjk, heq_h⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.univ) (by simpa using hcard) (fun j _ ↦ hT j)
  let c : ℝ := g j y₀ - g k y₀
  have hc_bd (y : C) : |(g j y - g k y) - c| ≤ 2 * (10⁻¹ ^ 5 : ℝ) := by
    have h1 := heq_h ▸ (BoundedContinuousFunction.dist_coe_le_dist y).trans (hh_dist j).le
    rw [show (g j y - g k y) - c = (g' j y - h k y) - (g' k y - h k y) by dsimp [g', c]; ring]
    exact (abs_sub _ _).trans ((add_le_add h1
      ((BoundedContinuousFunction.dist_coe_le_dist y).trans (hh_dist k).le)).trans_eq (by ring))
  let u : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single j 1 - EuclideanSpace.single k 1
  let Z : (sphereMM n hn).carrier → ℝ := fun x ↦ ⟪u, x.val⟫
  let B : Fin (n + 1) → Set I := fun l ↦ {s | εobs < edist ((f l ∘ ψ₁) s) ((g l ∘ ψ₂) s)}
  have hB_meas (l) : MeasurableSet (B l) := measurableSet_lt measurable_const <|
    ((hf_lip l).continuous.measurable.comp hψ₁.measurable).edist
      ((hg_lip l).continuous.measurable.comp hψ₂.measurable)
  have hAc_vol : volume (B j ∪ B k)ᶜᶜ ≤ ENNReal.ofReal (10⁻¹ ^ 4) := by
    have hB (l) : volume (B l) ≤ εobs := (measure_mono fun s hs ↦ (hkf l).trans hs).trans
      ((measure_edist_gt_le_kyFanEDist volume _ _).trans (hkf l).le)
    rw [compl_compl]; refine (measure_union_le _ _).trans ((add_le_add (hB j) (hB k)).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hW_bd (s) (hs : s ∈ (B j ∪ B k)ᶜ) : |(Z ∘ ψ₁) s - c| ≤ 10⁻¹ ^ 4 := by
    have hfg {l} (hl : s ∉ B l) : |f l (ψ₁ s) - g l (ψ₂ s)| ≤ 10⁻¹ ^ 5 :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp <| by
        rw [← Real.dist_eq, ← edist_dist]; exact le_of_not_gt hl
    have htri : |(Z ∘ ψ₁) s - c| ≤ |f j (ψ₁ s) - g j (ψ₂ s)| + |f k (ψ₁ s) - g k (ψ₂ s)| +
        |(g j (ψ₂ s) - g k (ψ₂ s)) - c| := by
      rw [show (Z ∘ ψ₁) s - c = (f j (ψ₁ s) - g j (ψ₂ s)) - (f k (ψ₁ s) - g k (ψ₂ s)) +
        ((g j (ψ₂ s) - g k (ψ₂ s)) - c) by
        simp [Z, u, f, inner_sub_left, EuclideanSpace.inner_single_left]; ring]
      exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    linarith [hfg (hs ∘ .inl), hfg (hs ∘ .inr), hc_bd (ψ₂ s)]
  have hZ_cont : Continuous Z := by fun_prop
  have hZ_int (p : ℕ) : Integrable (fun x ↦ Z x ^ p) (sphereMM n hn).space.reference :=
    Integrable.of_bound (hZ_cont.pow p).aestronglyMeasurable ((‖u‖ * √(n : ℝ)) ^ p) <|
      ae_of_all _ fun x ↦ by simpa [abs_pow] using pow_le_pow_left₀ (abs_nonneg _) (by
        simpa [Z, mem_sphere_zero_iff_norm.mp x.property] using
          abs_real_inner_le_norm u x.val) p
  have hu_sq : ‖u‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, PiLp.norm_single, PiLp.norm_single, norm_one,
      EuclideanSpace.inner_single_left, PiLp.single_apply]; simp [hjk]; norm_num
  have hmap (F : (sphereMM n hn).carrier → ℝ) (hF : Continuous F) :
      ∫ s, F (ψ₁ s) ∂volume = ∫ x, F x ∂sphereMeasure n :=
    (integral_map (μ := volume) hψ₁.measurable.aemeasurable hF.aestronglyMeasurable).symm.trans
      (by rw [hψ₁.map_eq, sphereMM_reference]; rfl)
  exact not_small_concentration_of_moments (W := Z ∘ ψ₁)
    (hψ₁.integrable_comp_of_integrable (by simpa using hZ_int 1))
    (hψ₁.integrable_comp_of_integrable (hZ_int 2)) (hψ₁.integrable_comp_of_integrable (hZ_int 4))
    ((hmap Z hZ_cont).trans (integral_inner_sphereMeasure n u))
    (by dsimp only [Function.comp_def]
        rw [(hmap (fun x ↦ Z x ^ 2) (by fun_prop)).trans
          ((integral_inner_sq_sphereMeasure n u).trans (by rw [hu_sq])),
          le_div_iff₀ (by positivity)]
        linarith [show (1 : ℝ) ≤ n from Nat.one_le_cast.mpr hn])
    ((hmap (fun x ↦ Z x ^ 4) (by fun_prop)).trans_le <| (integral_inner_pow_four_sphereMeasure_le
      n u).trans <| by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hu_sq]; norm_num)
    ((hB_meas j).union (hB_meas k)).compl hAc_vol hW_bd

/-! ### Part 3: Gaussian Projection Limit and Cube Lipschitz Approximation -/

/-- Coordinate projection from the `n`-dimensional sphere of radius $\sqrt{n}$ onto
$\mathbb{R}^k$ (keeping the first `k` coordinates and padding by zero if `n + 1 < k`). -/
@[expose] def projSphereToEuclidean (n k : ℕ) {hn : 1 ≤ n} (x : (sphereMM n hn).carrier) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun i : Fin k ↦
    if h : i.val < n + 1 then (x.val : EuclideanSpace ℝ (Fin (n + 1))) ⟨i.val, h⟩ else 0)

/-- Coordinate formula for `projSphereToEuclidean`. -/
@[simp] theorem projSphereToEuclidean_apply (n k : ℕ) {hn : 1 ≤ n}
    (x : (sphereMM n hn).carrier) (i : Fin k) :
    projSphereToEuclidean n k x i =
      if h : i.val < n + 1 then (x.val : EuclideanSpace ℝ (Fin (n + 1))) ⟨i.val, h⟩ else 0 := rfl

/-- Coordinate projection `projSphereToEuclidean n k` is $1$-Lipschitz. -/
theorem lipschitzWith_projSphereToEuclidean (n k : ℕ) {hn : 1 ≤ n} :
    LipschitzWith 1 (projSphereToEuclidean n k (hn := hn)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, show dist x y = ‖x.val - y.val‖ from dist_eq_norm x.val y.val,
    dist_eq_norm]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [PiLp.sub_apply, Real.norm_eq_abs]
  have hz : ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ ¬i.val < n + 1),
      |projSphereToEuclidean n k x i - projSphereToEuclidean n k y i| ^ 2 = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      simp [projSphereToEuclidean_apply, (Finset.mem_filter.mp hi).2]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k ↦ i.val < n + 1), hz,
    add_zero]
  exact (Finset.sum_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
    (fun _ _ _ _ h ↦ by simpa [Fin.ext_iff] using h) (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp
      hj).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
    fun i hi ↦ by simp [projSphereToEuclidean_apply, (Finset.mem_filter.mp hi).2]).trans_le
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _)

private lemma map_coordProj_stdGaussian (d k : ℕ) (hkd : k ≤ d) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun x : EuclideanSpace ℝ (Fin d) ↦
      WithLp.toLp 2 (fun i : Fin k ↦ x ⟨i.val, lt_of_lt_of_le i.isLt hkd⟩)) =
      stdGaussian (EuclideanSpace ℝ (Fin k)) := by
  let P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) :=
    fun x ↦ WithLp.toLp 2 (fun i : Fin k ↦ x ⟨i.val, lt_of_lt_of_le i.isLt hkd⟩)
  have hP : Continuous P := (PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ)).comp
    (continuous_pi fun _ ↦ PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) _)
  have : IsProbabilityMeasure ((stdGaussian (EuclideanSpace ℝ (Fin d))).map P) :=
    ⟨by rw [Measure.map_apply hP.measurable .univ, preimage_univ, measure_univ]⟩
  refine Measure.ext_of_charFun ?_; ext t
  rw [charFun_stdGaussian, charFun_apply, integral_map hP.measurable.aemeasurable (by fun_prop)]
  let t' : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun j : Fin d ↦ if h : j.val < k then t ⟨j.val, h⟩ else 0)
  have hsum (f : Fin d → ℝ) (hf : ∀ j, ¬j.val < k → f j = 0) :
      ∑ j : Fin d, f j = ∑ i : Fin k, f (Fin.castLE hkd i) :=
    (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ hf j fun hjk ↦
      hj (Finset.mem_map.mpr ⟨⟨j.val, hjk⟩, Finset.mem_univ _, rfl⟩)).symm.trans
      (Finset.sum_map _ ⟨Fin.castLE hkd, Fin.castLE_injective hkd⟩ f)
  have hinner (x : EuclideanSpace ℝ (Fin d)) : ⟪P x, t⟫ = ⟪x, t'⟫ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial, P, t']
    rw [hsum _ fun j hj ↦ by simp [hj]]
    exact (Finset.sum_congr rfl fun i _ ↦ by
      simp only [Fin.val_castLE, i.isLt, ↓reduceDIte]; rfl).symm
  have hnorm : ‖t'‖ = ‖t‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [hsum (fun j ↦ t' j ^ 2) fun j hj ↦ by simp [t', hj]]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [t']
  simp_rw [hinner]; rw [← charFun_apply, charFun_stdGaussian, hnorm]

private lemma levyProkhorovEDist_map_le_of_measure_dist_gt_le {Ω X : Type*}
    [MeasurableSpace Ω] [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (P : Measure Ω) [IsProbabilityMeasure P] {f g : Ω → X} (hf : Measurable f) (hg : Measurable g)
    {r : ℝ} (hr : 0 < r) (hprob : P {ω | r ≤ dist (f ω) (g ω)} ≤ ENNReal.ofReal r) :
    MeasureTheory.levyProkhorovEDist (P.map f) (P.map g) ≤ ENNReal.ofReal r := by
  have : IsProbabilityMeasure (P.map f) := ⟨by rw [Measure.map_apply hf .univ]; simp⟩
  have : IsProbabilityMeasure (P.map g) := ⟨by rw [Measure.map_apply hg .univ]; simp⟩
  refine levyProkhorovEDist_le_of_forall_le _ _ _ fun ε B hε hεtop hB ↦ ?_
  have hεr : r < ε.toReal := (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos
    ((ENNReal.ofReal_pos.mpr hr).trans hε).ne' hεtop.ne)).mp (by simpa [hεtop.ne] using hε)
  rw [Measure.map_apply hf hB, Measure.map_apply hg Metric.isOpen_thickening.measurableSet]
  refine (measure_mono (fun ω hω ↦ by_cases (fun hd : r ≤ dist (f ω) (g ω) ↦ Or.inr hd)
    fun hd ↦ Or.inl <| Metric.mem_thickening_iff.mpr ⟨f ω, hω, by
      rw [dist_comm]; exact (lt_of_not_ge hd).trans hεr⟩ : f ⁻¹' B ⊆ _)).trans
    ((measure_union_le _ _).trans (add_le_add le_rfl (hprob.trans hε.le)))

private lemma integrable_pow_chiSquaredMeasure (k p : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ p) (TauCeti.Probability.chiSquaredMeasure (k : ℝ)) := by
  rw [← (by simpa using TauCeti.Probability.chiMeasure_map_sq (k := (k : ℝ)) zero_lt_one :
    (TauCeti.Probability.chiMeasure (k : ℝ) 1).map (fun x ↦ x ^ 2) =
      TauCeti.Probability.chiSquaredMeasure (k : ℝ)),
    integrable_map_measure (by fun_prop) (by fun_prop)]
  convert TauCeti.Probability.integrable_pow_chiMeasure (k : ℝ) 1 (2 * p) using 2
  simp [pow_mul]

private lemma stdGaussian_norm_sq_sub_ge_le (d : ℕ) (m c : ℝ) (hc : 0 < c) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).real {g | c ≤ |‖g‖ ^ 2 - m|} ≤
      (2 * (d : ℝ) + ((d : ℝ) - m) ^ 2) / c ^ 2 := by
  let E := EuclideanSpace ℝ (Fin d); let P := stdGaussian E
  let ν := TauCeti.Probability.chiSquaredMeasure (d : ℝ)
  have : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (by positivity)
  have hlaw : P.map (fun g : E ↦ ‖g‖ ^ 2) = ν := by
    rw [TauCeti.Probability.stdGaussian_map_norm_sq, finrank_euclideanSpace_fin]
  have hid : Integrable (fun x : ℝ ↦ x) ν := by simpa using integrable_pow_chiSquaredMeasure d 1
  have hint_sq (r : ℝ) : Integrable (fun x : ℝ ↦ (x - r) ^ 2) ν := by
    rw [show (fun x : ℝ ↦ (x - r) ^ 2) = fun x ↦ (x ^ 2 - 2 * r * x) + r ^ 2 by ext x; ring]
    exact ((integrable_pow_chiSquaredMeasure d 2).sub (hid.const_mul _)).add (integrable_const _)
  have hZ_int : Integrable (fun g : E ↦ (‖g‖ ^ 2 - m) ^ 2) P :=
    (integrable_map_measure (by fun_prop) (by fun_prop)).mp (hlaw.symm ▸ hint_sq m)
  have hmean : ∫ x : ℝ, x ∂ν = d :=
    TauCeti.Probability.integral_id_chiSquaredMeasure (Nat.cast_nonneg d)
  have hZ_mean : ∫ g : E, (‖g‖ ^ 2 - m) ^ 2 ∂P = 2 * (d : ℝ) + ((d : ℝ) - m) ^ 2 := by
    have hv := variance_eq_integral (μ := ν) aestronglyMeasurable_id.aemeasurable
    rw [TauCeti.Probability.variance_id_chiSquaredMeasure (Nat.cast_nonneg d)] at hv
    have hv' : ∫ x : ℝ, (x - (d : ℝ)) ^ 2 ∂ν = 2 * (d : ℝ) := by simpa [id, hmean] using hv.symm
    have hxd : Integrable (fun x : ℝ ↦ x - (d : ℝ)) ν := hid.sub (integrable_const _)
    rw [← integral_map (f := fun x : ℝ ↦ (x - m) ^ 2) (by fun_prop) (by fun_prop), hlaw,
      show (fun x : ℝ ↦ (x - m) ^ 2) = fun x ↦
        ((x - (d : ℝ)) ^ 2 + 2 * ((d : ℝ) - m) * (x - d)) + ((d : ℝ) - m) ^ 2 by ext x; ring,
      integral_add (show Integrable (fun x : ℝ ↦ (x - (d : ℝ)) ^ 2 + 2 * ((d : ℝ) - m) * (x - d))
        ν from (hint_sq d).add (hxd.const_mul _)) (integrable_const _), integral_add (hint_sq d)
      (show Integrable (fun x : ℝ ↦ 2 * ((d : ℝ) - m) * (x - d)) ν from hxd.const_mul _),
      integral_const_mul, integral_sub hid (integrable_const _), hmean]; simp [hv']
  exact (measureReal_mono fun g hg ↦ by
    rw [Set.mem_ofPred_eq, ← sq_abs (‖g‖ ^ 2 - m)]; exact pow_le_pow_left₀ hc.le hg 2).trans
    ((le_div_iff₀' (sq_pos_of_pos hc)).mpr ((mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun _ ↦ sq_nonneg _) hZ_int (c ^ 2)).trans_eq hZ_mean))

/-- The $1$-Lipschitz coordinate projections from $S^{n+1}(\sqrt{n+1})$ to $\mathbb{R}^k$
converge in Lévy–Prokhorov distance to the standard Gaussian measure $\gamma^k$. -/
theorem tendsto_levyProkhorovEDist_proj_sphereMM_stdGaussian (k : ℕ) :
    Tendsto (fun n ↦ MeasureTheory.levyProkhorovEDist
      ((sphereMM (n + 1) (Nat.succ_pos n)).space.reference.map (projSphereToEuclidean (n + 1) k))
      (stdGaussian (EuclideanSpace ℝ (Fin k)))) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]; intro ε hε
  obtain ⟨r, hr0, hrε⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ε := by
    rcases eq_or_ne ε ∞ with rfl | ht; · exact ⟨1 / 2, by norm_num, le_top⟩
    exact ⟨min (ε.toReal / 2) (1 / 2), lt_min (half_pos (ENNReal.toReal_pos hε.ne' ht))
      (by norm_num), (ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans
        (half_le_self ENNReal.toReal_nonneg))).trans_eq (ENNReal.ofReal_toReal ht)⟩
  let M : ℝ := 2 * (k : ℝ) / r + 1; let η : ℝ := min (1 / 2) (r / (2 * √M + 1))
  have hM : 0 < M := by positivity
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (10 / (η ^ 2 * r))
  refine eventually_atTop.mpr ⟨max k N₀, fun n hn ↦ ?_⟩
  have hkn : k ≤ n + 2 := by omega
  let E := EuclideanSpace ℝ (Fin (n + 2)); let P := stdGaussian E
  let X : E → EuclideanSpace ℝ (Fin k) :=
    projSphereToEuclidean (n + 1) k ∘ stdGaussianToSphere (n + 1) (Nat.succ_pos n)
  let Y : E → EuclideanSpace ℝ (Fin k) := fun g ↦
    WithLp.toLp 2 (fun i : Fin k ↦ g ⟨i.val, lt_of_lt_of_le i.isLt hkn⟩)
  have hY_cont : Continuous Y := (PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ)).comp
    (continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin (n + 2) ↦ ℝ) _)
  have hX_map : P.map X = (sphereMM (n + 1) (Nat.succ_pos n)).space.reference.map
      (projSphereToEuclidean (n + 1) k) := by
    rw [← map_stdGaussianToSphere (n + 1) (Nat.succ_pos n), Measure.map_map
      (lipschitzWith_projSphereToEuclidean (n + 1) k).continuous.measurable
      (measurable_stdGaussianToSphere _ _)]
  have hY_map := map_coordProj_stdGaussian (n + 2) k hkn
  rw [← hX_map, ← hY_map]
  refine (levyProkhorovEDist_map_le_of_measure_dist_gt_le P
    ((lipschitzWith_projSphereToEuclidean (n + 1) k).continuous.measurable.comp
      (measurable_stdGaussianToSphere _ _)) hY_cont.measurable hr0 ?_).trans hrε
  let E1 : Set E := {g | M ≤ ‖Y g‖ ^ 2}
  let E2 : Set E := {g | η * ((n : ℝ) + 1) ≤ |‖g‖ ^ 2 - ((n : ℝ) + 1)|}
  have hprob1 : P E1 ≤ ENNReal.ofReal (r / 2) := by
    have hnsq : Measurable (fun z : EuclideanSpace ℝ (Fin k) ↦ ‖z‖ ^ 2) := by fun_prop
    have hnsq_law : (stdGaussian (EuclideanSpace ℝ (Fin k))).map (fun z ↦ ‖z‖ ^ 2) =
        TauCeti.Probability.chiSquaredMeasure (k : ℝ) := by
      simp [TauCeti.Probability.stdGaussian_map_norm_sq]
    have hY2_int : Integrable (fun g : E ↦ ‖Y g‖ ^ 2) P :=
      (integrable_map_measure hnsq.aestronglyMeasurable hY_cont.measurable.aemeasurable).mp <|
        hY_map ▸ (integrable_map_measure (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x) _)
          hnsq.aemeasurable).mp (hnsq_law ▸ by simpa using integrable_pow_chiSquaredMeasure k 1)
    have hY2_mean : ∫ g : E, ‖Y g‖ ^ 2 ∂P = k := by
      rw [← integral_map hY_cont.measurable.aemeasurable hnsq.aestronglyMeasurable, hY_map,
        ← integral_map (f := fun x : ℝ ↦ x) hnsq.aemeasurable aestronglyMeasurable_id, hnsq_law,
        TauCeti.Probability.integral_id_chiSquaredMeasure (by positivity)]
    have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hY2_int M
    rw [hY2_mean] at hm; rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (((le_div_iff₀' hM).mpr hm).trans
      ((div_lt_iff₀ hM).mpr (by dsimp [M]; field_simp [hr0.ne']; linarith)).le)
  have hprob2 : P E2 ≤ ENNReal.ofReal (r / 2) := by
    have h10 : 10 < ((n : ℝ) + 1) * (η ^ 2 * r) := (div_lt_iff₀ (by positivity)).mp <|
      lt_trans hN₀ (by exact_mod_cast Nat.lt_succ_of_le ((le_max_right k N₀).trans hn))
    rw [← ofReal_measureReal]; refine ENNReal.ofReal_le_ofReal <|
      (stdGaussian_norm_sq_sub_ge_le (n + 2) ((n : ℝ) + 1) _ (by positivity)).trans ?_
    rw [div_le_iff₀ (by positivity)]; push_cast
    nlinarith [mul_lt_mul_of_pos_right h10 (by positivity : (0 : ℝ) < (n : ℝ) + 1),
      (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hsub_dist : {g : E | r ≤ dist (X g) (Y g)} ⊆ E1 ∪ E2 := fun g hg ↦ by
    by_contra hnot
    have hg1 : ‖Y g‖ ^ 2 < M := lt_of_not_ge (hnot ∘ .inl)
    have hg2 : |‖g‖ ^ 2 - ((n : ℝ) + 1)| < η * ((n : ℝ) + 1) := lt_of_not_ge (hnot ∘ .inr)
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hnorm_sq : ((n : ℝ) + 1) / 2 ≤ ‖g‖ ^ 2 := by
      nlinarith [(abs_lt.mp hg2).1, min_le_left (1 / 2) (r / (2 * √M + 1))]
    have hg_ne : g ≠ 0 := fun hz ↦ by simp [hz] at hnorm_sq; linarith
    have hX_eq : X g = (√((n : ℝ) + 1) / ‖g‖) • Y g := by
      ext i; dsimp only [X, Y, Function.comp_apply]
      rw [projSphereToEuclidean_apply]; split_ifs with hi
      · simp only [stdGaussianToSphere, scaleSphereMap_apply,
          TauCeti.coe_sphereDirection_of_ne_zero _ hg_ne, NormedSpace.normalize, smul_smul,
          PiLp.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
      · exact (hi (lt_of_lt_of_le i.isLt hkn)).elim
    have hratio : |√((n : ℝ) + 1) / ‖g‖ - 1| ≤ 2 * η := by
      have hden : 0 < ‖g‖ * (√((n : ℝ) + 1) + ‖g‖) := by positivity
      have hid : |√((n : ℝ) + 1) / ‖g‖ - 1| * (‖g‖ * (√((n : ℝ) + 1) + ‖g‖)) =
          |‖g‖ ^ 2 - ((n : ℝ) + 1)| := by
        rw [← abs_of_pos hden, ← abs_mul, abs_sub_comm (‖g‖ ^ 2)]; congr 1
        have := (norm_pos_iff.mpr hg_ne).ne'; field_simp; nlinarith [Real.sq_sqrt hn1_pos.le]
      refine le_of_mul_le_mul_right ?_ hden
      nlinarith [hid, hg2.le, hnorm_sq, hη0.le,
        mul_nonneg (norm_nonneg g) (Real.sqrt_nonneg ((n : ℝ) + 1))]
    have h1 : dist (X g) (Y g) < r := by
      rw [dist_eq_norm, hX_eq, show (√((n : ℝ) + 1) / ‖g‖) • Y g - Y g =
        (√((n : ℝ) + 1) / ‖g‖ - 1) • Y g by rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs]
      refine ((mul_le_mul hratio (Real.le_sqrt_of_sq_le hg1.le) (norm_nonneg _)
        (by positivity)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (min_le_right _ _) (by norm_num)) (Real.sqrt_nonneg M))).trans_lt ?_
      rw [show 2 * (r / (2 * √M + 1)) * √M = (2 * r * √M) / (2 * √M + 1) by ring,
        div_lt_iff₀ (by positivity)]; nlinarith [Real.sqrt_nonneg M]
    exact not_le.mpr h1 hg
  exact (measure_mono hsub_dist).trans ((measure_union_le _ _).trans <| (add_le_add hprob1
    hprob2).trans_eq <| by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves])

private def radialProj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (R : ℝ) (x : E) : E :=
  if ‖x‖ ≤ R then x else (R / ‖x‖) • x

private lemma lipschitzWith_radialProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : ℝ} (hR : 0 < R) : LipschitzWith 1 (radialProj (E := E) R) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  wlog hxy : ‖x‖ ≤ ‖y‖
  · rw [norm_sub_rev (radialProj R x), norm_sub_rev x]; exact this hR y x (le_of_not_ge hxy)
  have hsq := norm_sub_sq_real (F := E)
  by_cases hy : ‖y‖ ≤ R; · simp [radialProj, hy, hxy.trans hy]
  have hyR : R < ‖y‖ := not_le.mp hy; let b : ℝ := R / ‖y‖
  have hb0 : 0 < b := div_pos hR (hR.trans hyR)
  have hb1 : b < 1 := (div_lt_one (hR.trans hyR)).mpr hyR
  have hby : b * ‖y‖ = R := div_mul_cancel₀ R (hR.trans hyR).ne'
  simp only [radialProj, hy, ↓reduceIte]
  by_cases hx : ‖x‖ ≤ R
  · simp only [hx, ↓reduceIte]
    have hinner := (real_inner_le_norm x y).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
    rw [hsq x (b • y), hsq x y, norm_smul, Real.norm_of_nonneg hb0.le, hby,
      real_inner_smul_right]; nlinarith [sq_nonneg (‖y‖ - R), hinner, hby]
  · simp only [hx, ↓reduceIte]; have hxR : R < ‖x‖ := not_le.mp hx; let a : ℝ := R / ‖x‖
    have ha0 : 0 < a := div_pos hR (hR.trans hxR)
    have ha1 : a < 1 := (div_lt_one (hR.trans hxR)).mpr hxR
    have hax : a * ‖x‖ = R := div_mul_cancel₀ R (hR.trans hxR).ne'
    rw [hsq (a • x) (b • y), hsq x y, norm_smul, Real.norm_of_nonneg ha0.le, hax, norm_smul,
      Real.norm_of_nonneg hb0.le, hby, real_inner_smul_left, real_inner_smul_right]
    nlinarith [sq_nonneg (‖x‖ - ‖y‖), mul_le_mul_of_nonneg_left (real_inner_le_norm x y)
      (sub_nonneg.mpr <| (mul_le_mul ha1.le hb1.le hb0.le zero_le_one).trans_eq (one_mul 1)),
      show a * b * (‖x‖ * ‖y‖) = R ^ 2 by rw [mul_mul_mul_comm, hax, hby, sq]]

/-- Every $1$-Lipschitz map from $S^n(\sqrt{n})$ into the cube $[0, D]^m$ can be approximated
in Lévy–Prokhorov distance, uniformly in $u$ as $n \to \infty$, by the pushforward of a
$1$-Lipschitz map from Gaussian $\mathbb{R}^{n+1}$ into $[0, D]^m$. -/
theorem exists_lipschitz_cube_map_stdGaussian_of_sphereMM (m : ℕ) {D : ℝ} (hD : 0 ≤ D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ (n : ℕ) (hn : 1 ≤ n), N ≤ n →
      ∀ u : (sphereMM n hn).carrier → (Fin m → Set.Icc (0 : ℝ) D), LipschitzWith 1 u →
        ∃ v : EuclideanSpace ℝ (Fin (n + 1)) → (Fin m → Set.Icc (0 : ℝ) D), LipschitzWith 1 v ∧
          MeasureTheory.levyProkhorovEDist ((stdGaussian (EuclideanSpace ℝ (Fin (n + 1)))).map v)
            ((sphereMM n hn).space.reference.map u) ≤ ENNReal.ofReal ε := by
  let δ : ℝ := min (1 / 2) (ε / (2 * (D + 1)))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδD : δ * D < ε := (mul_le_mul_of_nonneg_right (min_le_right _ _) hD).trans_lt
    (by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 / (δ ^ 2 * ε))
  refine ⟨max 1 N₀, le_max_left 1 N₀, fun n hn hnN u hu ↦ ?_⟩
  let E := EuclideanSpace ℝ (Fin (n + 1)); let P := stdGaussian E
  let φ := stdGaussianToSphere n hn; let R : ℝ := (1 - δ) * √(n : ℝ)
  have h1δ : 0 < 1 - δ := by linarith [min_le_left (1 / 2) (ε / (2 * (D + 1)))]
  have hR : 0 < R := mul_pos h1δ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
  let B : Set E := {x | R ≤ ‖x‖}; let w : Fin m → E → ℝ := fun i x ↦ (1 - δ) * (u (φ x) i : ℝ)
  have hproj_eq (x) (hx : x ∈ B) : radialProj R x = (1 - δ) • (φ x).val := by
    have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (hR.trans_le hx).ne'
    have hrad : radialProj R x = (R / ‖x‖) • x := by
      by_cases h : ‖x‖ ≤ R
      · simp [radialProj, le_antisymm h hx, hR.ne']
      · simp [radialProj, h]
    rw [hrad,
      show (φ x).val = √(n : ℝ) • (TauCeti.sphereDirection (baseSpherePt n) x : E) from rfl,
      TauCeti.coe_sphereDirection_of_ne_zero _ hx_ne, NormedSpace.normalize, smul_smul, smul_smul]
    congr 1
  have hw_lip (i : Fin m) : LipschitzOnWith 1 (w i) B :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, show w i x - w i y =
        (1 - δ) * ((u (φ x) i : ℝ) - u (φ y) i) by dsimp [w]; ring, abs_mul, abs_of_pos h1δ]
      refine (mul_le_mul_of_nonneg_left ((dist_le_pi_dist _ _ i).trans
        (by simpa [Subtype.dist_eq, Real.dist_eq] using hu.dist_le_mul (φ x) (φ y)))
        h1δ.le).trans ?_
      rw [show dist (φ x) (φ y) = ‖(φ x).val - (φ y).val‖ from
          (Subtype.dist_eq (φ x) (φ y)).trans (dist_eq_norm _ _), ← Real.norm_of_nonneg h1δ.le,
        ← norm_smul, smul_sub, ← hproj_eq x hx, ← hproj_eq y hy, ← dist_eq_norm]
      simpa using (lipschitzWith_radialProj hR).dist_le_mul x y
  choose v₀ hv₀_lip hv₀_eq hv₀_mem using fun i ↦ (hw_lip i).extend_real_mem_Icc hD fun x _ ↦
    ⟨mul_nonneg h1δ.le (u (φ x) i).property.1,
      (mul_le_mul (by linarith) (u (φ x) i).property.2
        (u (φ x) i).property.1 zero_le_one).trans_eq (one_mul D)⟩
  let v : E → (Fin m → Set.Icc (0 : ℝ) D) := fun x i ↦ ⟨v₀ i x, hv₀_mem i x⟩
  have hv_lip : LipschitzWith 1 v := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
    exact fun i ↦ by simpa [v, Subtype.dist_eq] using (hv₀_lip i).dist_le_mul x y
  refine ⟨v, hv_lip, ?_⟩
  rw [← map_stdGaussianToSphere n hn, Measure.map_map hu.continuous.measurable
    (measurable_stdGaussianToSphere n hn)]
  refine levyProkhorovEDist_map_le_of_measure_dist_gt_le P hv_lip.continuous.measurable
    (hu.continuous.measurable.comp (measurable_stdGaussianToSphere n hn)) hε ?_
  have hsub : {x : E | ε ≤ dist (v x) ((u ∘ φ) x)} ⊆ Bᶜ := fun x hx hB ↦ by
    refine not_le.mpr (((dist_pi_le_iff (mul_nonneg hδ0.le hD)).2 fun i ↦ ?_).trans_lt hδD) hx
    rw [Subtype.dist_eq, Real.dist_eq]; dsimp [v]; rw [← hv₀_eq i hB]; dsimp [w]
    rw [show (1 - δ) * (u (φ x) i : ℝ) - (u (φ x) i : ℝ) = -(δ * (u (φ x) i : ℝ)) by ring,
      abs_neg, abs_of_nonneg (mul_nonneg hδ0.le (u (φ x) i).property.1)]
    exact mul_le_mul_of_nonneg_left (u (φ x) i).property.2 hδ0.le
  have hsub_Z : Bᶜ ⊆ {g : E | δ * (n : ℝ) ≤ |‖g‖ ^ 2 - ((n : ℝ) + 1)|} := fun g hg ↦ by
    have h1 : ‖g‖ ^ 2 ≤ (1 - δ) ^ 2 * (n : ℝ) := (pow_le_pow_left₀ (norm_nonneg _)
      (lt_of_not_ge hg).le 2).trans_eq (by dsimp [R]; rw [mul_pow, Real.sq_sqrt n.cast_nonneg])
    exact (by nlinarith [show (0 : ℝ) < n from Nat.cast_pos.mpr hn] :
      δ * (n : ℝ) ≤ ((n : ℝ) + 1) - ‖g‖ ^ 2).trans (by rw [abs_sub_comm]; exact le_abs_self _)
  have hreal : P.real Bᶜ ≤ ε := by
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hn_gt := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr ((le_max_right 1 N₀).trans hnN))
    rw [div_lt_iff₀ (by positivity)] at hn_gt
    refine (measureReal_mono hsub_Z).trans ((stdGaussian_norm_sq_sub_ge_le (n + 1) ((n : ℝ) + 1)
      (δ * (n : ℝ)) (by positivity)).trans ?_)
    push_cast; rw [sub_self, zero_pow two_ne_zero, add_zero, div_le_iff₀ (by positivity)]
    nlinarith
  exact (measure_mono hsub).trans
    ((ofReal_measureReal (μ := P) (s := Bᶜ)).symm.trans_le (ENNReal.ofReal_le_ofReal hreal))

end MetricMeasure

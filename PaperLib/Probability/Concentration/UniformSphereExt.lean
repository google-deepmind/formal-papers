module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Geometry.Sphere.CapVolume
import PaperLib.Probability.LogSobolev.Gaussian
import Mathlib.Analysis.Convex.Integral
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Uniform.Sphere.Norm
import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional

/-!
# Sub-Gaussian Concentration on the Unit Sphere

On a finite-dimensional real inner product space `E` of dimension `d = Module.finrank ℝ E ≥ 2`,
this module establishes sharp sub-Gaussian moment-generating function bounds and exponential
deviation tails under `TauCeti.Probability.uniformSphereMeasure E` with optimal variance proxy
`K ^ 2 / (d - 1)` for `K`-Lipschitz positively `1`-homogeneous observables `f : E → ℝ`:

1. **Gautschi lower bound for the chi radius mean**: for every real degree parameter `k > 1`, the
   first moment of `chiMeasure k 1` satisfies `√(k - 1) ≤ ∫ r, r ∂chiMeasure k 1`, hence
   `k - 1 ≤ (∫ r, r ∂chiMeasure k 1) ^ 2`.
2. **Polar Jensen MGF comparison**: on any nontrivial finite-dimensional real inner product space
   `E`, polar factorization `(sphereDirection e x, ‖x‖) ∼ uniformSphereMeasure E × chiMeasure d 1`
   under `stdGaussian E` and conditional Jensen's inequality in the radial coordinate bound the
   centered spherical MGF of `f` at tilt `s` by the centered Gaussian MGF of `f` at tilt `s / c`,
   where `c = ∫ r, r ∂chiMeasure d 1`.
3. **Sharp `(d - 1)` sub-Gaussian concentration on the unit sphere**: combining polar Jensen
   comparison with Gross's dimension-free Gaussian logarithmic Sobolev concentration yields
   `HasSubgaussianMGF (fun u ↦ f u - ∫ v, f v ∂uniformSphereMeasure E) (K ^ 2 / (d - 1))`
   for every `d ≥ 2`, together with sharp one-sided, two-sided, and mean-threshold tail bounds
   (handling `K = 0` cleanly without nonzero hypotheses).
4. **Seminorm and linear inner-product specializations**: direct sub-Gaussian MGF and tail bounds
   for real seminorms `p : Seminorm ℝ E` satisfying `p x ≤ K * ‖x‖` and for centered linear
   observables `u ↦ ⟪v, (u : E)⟫` (including unit-vector projections `‖v‖ = 1`).
5. **Non-vacuity and dimension-sharpness witnesses**: active two-sided cap probability bounds
   `0 < P(u₀ ≥ 1 / 2) ≤ exp (-1 / 4) < 1` on `EuclideanSpace ℝ (Fin 3)` and refutation of the
   `0`-sub-Gaussian collapse at `d = 1` on `EuclideanSpace ℝ (Fin 1)`.

## Main declarations

* `ProbabilityTheory.sqrt_sub_one_le_integral_id_chiMeasure`,
  `ProbabilityTheory.sub_one_le_sq_integral_id_chiMeasure`: sharp Gautschi lower bounds for the
  first moment of `chiMeasure k 1` (`1 < k`).
* `ProbabilityTheory.integral_exp_mul_sub_integral_uniformSphereMeasure_le_stdGaussian`: polar
  Jensen MGF comparison between `uniformSphereMeasure E` and `stdGaussian E`.
* `ProbabilityTheory.hasSubgaussianMGF_uniformSphereMeasure_of_posHomog`,
  `ProbabilityTheory.measureReal_uniformSphereMeasure_sub_integral_ge_le_of_posHomog`,
  `ProbabilityTheory.measureReal_uniformSphereMeasure_abs_sub_integral_ge_le_of_posHomog`,
  `ProbabilityTheory.measureReal_uniformSphereMeasure_ge_le_of_integral_le_of_posHomog`,
  `ProbabilityTheory.measureReal_uniformSphereMeasure_le_le_of_le_integral_of_posHomog`: sharp
  `(d - 1)` sub-Gaussian MGF and tail inequalities for positively `1`-homogeneous Lipschitz maps.
* `ProbabilityTheory.hasSubgaussianMGF_seminorm_uniformSphereMeasure`,
  `ProbabilityTheory.measureReal_uniformSphereMeasure_seminorm_sub_integral_ge_le`,
  `ProbabilityTheory.measureReal_uniformSphereMeasure_abs_seminorm_sub_integral_ge_le`:
  concentration of bounded seminorms on the unit sphere.
* `ProbabilityTheory.integral_inner_uniformSphereMeasure`,
  `ProbabilityTheory.hasSubgaussianMGF_inner_uniformSphereMeasure`,
  `ProbabilityTheory.measureReal_uniformSphereMeasure_inner_ge_le`,
  `ProbabilityTheory.measureReal_uniformSphereMeasure_abs_inner_ge_le`,
  `ProbabilityTheory.hasSubgaussianMGF_inner_uniformSphereMeasure_of_norm_eq_one`,
  `ProbabilityTheory.measureReal_uniformSphereMeasure_inner_ge_le_of_norm_eq_one`,
  `ProbabilityTheory.measureReal_uniformSphereMeasure_abs_inner_ge_le_of_norm_eq_one`:
  concentration of linear inner-product observables on the unit sphere.
* `ProbabilityTheory.measureReal_uniformSphereMeasure_eval_fin_three_witness`,
  `ProbabilityTheory.not_hasSubgaussianMGF_eval_uniformSphereMeasure_fin_one`,
  `ProbabilityTheory.not_hasSubgaussianMGF_sub_integral_eval_fin_one`: three-dimensional
  non-vacuity witness and one-dimensional sharpness counterexample.

## References

* Alexander Barvinok, Mark Rudelson, *When a system of real quadratic equations has a solution*,
  arXiv:2106.08119 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Sharp Gautschi Lower Bound for the Chi First Moment -/

section ChiMeanLowerBound

/-- **Sharp Gautschi lower bound for the chi radius mean**: for every real degree parameter
`1 < k`, the first moment of `chiMeasure k 1` is at least `√(k - 1)`. -/
theorem sqrt_sub_one_le_integral_id_chiMeasure {k : ℝ} (hk : 1 < k) :
    √(k - 1) ≤ ∫ r, r ∂chiMeasure k 1 := by
  have hk0 : 0 ≤ k := by linarith
  have hg := Metric.sqrt_sub_half_le_Gamma_add_half_div_Gamma (x := k / 2) (by linarith)
  rw [integral_id_chiMeasure hk0 one_pos, one_mul]
  calc √(k - 1)
      = √2 * √(k / 2 - 1 / 2) := by
        rw [← Real.sqrt_mul zero_le_two]
        congr 1
        ring
    _ ≤ √2 * (Real.Gamma (k / 2 + 1 / 2) / Real.Gamma (k / 2)) :=
        mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg 2)
    _ = √2 * Real.Gamma ((k + 1) / 2) / Real.Gamma (k / 2) := by
        rw [show k / 2 + 1 / 2 = (k + 1) / 2 by ring, mul_div_assoc]

/-- For every real degree parameter `1 < k`, the squared first moment of `chiMeasure k 1` is at
least `k - 1`. -/
theorem sub_one_le_sq_integral_id_chiMeasure {k : ℝ} (hk : 1 < k) :
    k - 1 ≤ (∫ r, r ∂chiMeasure k 1) ^ 2 := by
  calc k - 1
      = √(k - 1) ^ 2 := (Real.sq_sqrt (by linarith)).symm
    _ ≤ (∫ r, r ∂chiMeasure k 1) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) (sqrt_sub_one_le_integral_id_chiMeasure hk) 2

end ChiMeanLowerBound

/-! ### 2. Polar Jensen MGF Comparison Between Sphere and Gaussian Laws -/

section PolarComparison

private lemma map_zero_of_posHomog {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf_homog : ∀ {r : ℝ}, 0 < r → ∀ x : E, f (r • x) = r * f x) : f 0 = 0 := by
  have h := hf_homog two_pos (0 : E)
  rw [smul_zero] at h
  linarith

private lemma abs_le_mul_norm_of_lipschitz_posHomog {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : ℝ≥0} {f : E → ℝ} (hf_lip : LipschitzWith K f)
    (hf_homog : ∀ {r : ℝ}, 0 < r → ∀ x : E, f (r • x) = r * f x) (x : E) :
    |f x| ≤ (K : ℝ) * ‖x‖ := by
  have h := hf_lip.dist_le_mul x 0
  simpa [Real.dist_eq, map_zero_of_posHomog hf_homog] using h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_exp_mul_sub_integral_uniformSphereMeasure {K : ℝ≥0} {f : E → ℝ}
    (hf_lip : LipschitzWith K f)
    (hf_homog : ∀ {r : ℝ}, 0 < r → ∀ x : E, f (r • x) = r * f x) (s : ℝ) :
    Integrable
      (fun u : sphere (0 : E) 1 ↦ Real.exp (s * (f u - ∫ v, f v ∂uniformSphereMeasure E)))
      (uniformSphereMeasure E) := by
  set μf := ∫ v : sphere (0 : E) 1, f v ∂uniformSphereMeasure E
  refine Integrable.of_bound
    ((Real.continuous_exp.comp
      (continuous_const.mul ((hf_lip.continuous.comp continuous_subtypeVal).sub
        continuous_const))).aestronglyMeasurable)
    (Real.exp (|s| * ((K : ℝ) + |μf|))) (.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  have hfu : |f u| ≤ (K : ℝ) := by
    simpa [norm_eq_of_mem_sphere u] using
      abs_le_mul_norm_of_lipschitz_posHomog hf_lip hf_homog (u : E)
  calc s * (f u - μf)
      ≤ |s * (f u - μf)| := le_abs_self _
    _ = |s| * |f u - μf| := abs_mul _ _
    _ ≤ |s| * (|f u| + |μf|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg s)
    _ ≤ |s| * ((K : ℝ) + |μf|) := by gcongr

/-- **Polar Jensen MGF comparison**: on any nontrivial finite-dimensional real inner product space
`E`, if `f : E → ℝ` is `K`-Lipschitz and positively `1`-homogeneous, then for every real tilt `s`
its centered moment-generating function on `uniformSphereMeasure E` is bounded above by the
centered moment-generating function of `f` under `stdGaussian E` at rescaled tilt
`s / ∫ r, r ∂chiMeasure (Module.finrank ℝ E) 1`. -/
theorem integral_exp_mul_sub_integral_uniformSphereMeasure_le_stdGaussian [Nontrivial E]
    {K : ℝ≥0} {f : E → ℝ} (hf_lip : LipschitzWith K f)
    (hf_homog : ∀ {r : ℝ}, 0 < r → ∀ x : E, f (r • x) = r * f x) (s : ℝ) :
    ∫ u : sphere (0 : E) 1,
        Real.exp (s * (f u - ∫ v, f v ∂uniformSphereMeasure E)) ∂uniformSphereMeasure E ≤
      ∫ x, Real.exp ((s / ∫ r, r ∂chiMeasure (Module.finrank ℝ E) 1) *
        (f x - ∫ y, f y ∂stdGaussian E)) ∂stdGaussian E := by
  set d := Module.finrank ℝ E
  set σ := uniformSphereMeasure E
  set χ := chiMeasure d 1
  set c := ∫ r, r ∂χ
  set μf := ∫ v : sphere (0 : E) 1, f v ∂σ
  have hd : 0 < (d : ℝ) := Nat.cast_pos.2 Module.finrank_pos
  have hc : 0 < c := integral_id_chiMeasure_pos hd one_pos
  have : IsProbabilityMeasure χ := isProbabilityMeasure_chiMeasure (Nat.cast_nonneg d) one_pos
  have hf0 : f 0 = 0 := map_zero_of_posHomog hf_homog
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let e : sphere (0 : E) 1 :=
    ⟨NormedSpace.normalize v₀, mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hv₀)⟩
  have hdecomp (x : E) : f x = ‖x‖ * f (sphereDirection e x) := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp [hf0]
    · conv_lhs => rw [← norm_smul_sphereDirection e x]
      exact hf_homog (norm_pos_iff.2 hx) _
  have hmean : ∫ y, f y ∂stdGaussian E = c * μf := by
    simpa only [smul_eq_mul] using
      integral_stdGaussian_of_posHomog
        (hf_lip.continuous.comp continuous_subtypeVal).aestronglyMeasurable
        (fun hr x ↦ by simpa only [smul_eq_mul] using hf_homog hr x)
  let Φ : E → sphere (0 : E) 1 × ℝ := fun x ↦ (sphereDirection e x, ‖x‖)
  have hΦ : Measurable Φ := (measurable_sphereDirection e).prodMk measurable_norm
  let G : sphere (0 : E) 1 × ℝ → ℝ := fun z ↦ Real.exp ((s / c) * (z.2 * f z.1 - c * μf))
  have hG_cont : Continuous G :=
    Real.continuous_exp.comp (continuous_const.mul
      ((continuous_snd.mul ((hf_lip.continuous.comp continuous_subtypeVal).comp
        continuous_fst)).sub continuous_const))
  have hG_comp : (fun x : E ↦
      Real.exp ((s / c) * (f x - ∫ y, f y ∂stdGaussian E))) = G ∘ Φ := by
    ext x
    simp only [Function.comp_apply, Φ, G, hmean, ← hdecomp x]
  have hgauss_int : Integrable (G ∘ Φ) (stdGaussian E) := by
    rw [← hG_comp]
    exact (hasSubgaussianMGF_stdGaussian_sub_integral_of_lipschitzWith hf_lip).integrable_exp_mul
      (s / c)
  have hG_int : Integrable G (σ.prod χ) := by
    rw [← stdGaussian_map_sphereDirection_prod_norm e]
    exact (integrable_map_measure hG_cont.aestronglyMeasurable hΦ.aemeasurable).2 hgauss_int
  have hprod_eq : ∫ x, Real.exp ((s / c) * (f x - ∫ y, f y ∂stdGaussian E)) ∂stdGaussian E =
      ∫ u, (∫ r, G (u, r) ∂χ) ∂σ := by
    calc ∫ x, Real.exp ((s / c) * (f x - ∫ y, f y ∂stdGaussian E)) ∂stdGaussian E
        = ∫ x, G (Φ x) ∂stdGaussian E := by rw [hG_comp]; rfl
      _ = ∫ z, G z ∂(stdGaussian E).map Φ :=
          (integral_map hΦ.aemeasurable (by
            rw [stdGaussian_map_sphereDirection_prod_norm e]
            exact hG_cont.aestronglyMeasurable)).symm
      _ = ∫ z, G z ∂(σ.prod χ) := by rw [stdGaussian_map_sphereDirection_prod_norm e]
      _ = ∫ u, (∫ r, G (u, r) ∂χ) ∂σ := MeasureTheory.integral_prod G hG_int
  rw [hprod_eq]
  refine integral_mono (integrable_exp_mul_sub_integral_uniformSphereMeasure hf_lip hf_homog s)
    hG_int.integral_prod_left fun u ↦ ?_
  let φ : ℝ → ℝ := fun r ↦ ((s / c) * f u) * r - s * μf
  have hφ_eq (r : ℝ) : (s / c) * (r * f u - c * μf) = φ r := by
    dsimp [φ]
    field_simp [hc.ne']
  have hφ_int : Integrable φ χ := by
    have hr1 : Integrable (fun r : ℝ ↦ r) χ := by
      simpa only [pow_one] using integrable_pow_chiMeasure (d : ℝ) 1 1
    exact (hr1.const_mul ((s / c) * f u)).sub (integrable_const (s * μf))
  have hexpφ_int : Integrable (Real.exp ∘ φ) χ := by
    have hexp_eq : Real.exp ∘ φ =
        fun r : ℝ ↦ Real.exp (-(s * μf)) * Real.exp (((s / c) * f u) * r) := by
      ext r
      simp only [Function.comp_apply, φ, ← Real.exp_add]
      ring_nf
    rw [hexp_eq]
    exact (integrable_exp_mul_id_chiMeasure (d : ℝ) 1 ((s / c) * f u)).const_mul _
  have hφ_mean : ∫ r, φ r ∂χ = s * (f u - μf) := by
    dsimp [φ]
    rw [integral_sub ((by simpa only [pow_one] using integrable_pow_chiMeasure (d : ℝ) 1 1
      : Integrable (fun r : ℝ ↦ r) χ).const_mul _) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    change (s / c) * f u * c - s * μf = s * (f u - μf)
    field_simp [hc.ne']
  have hjensen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (.of_forall fun _ ↦ mem_univ _) hφ_int hexpφ_int
  rw [hφ_mean] at hjensen
  refine hjensen.trans_eq ?_
  refine integral_congr_ae (.of_forall fun r ↦ ?_)
  simp only [G, hφ_eq]

end PolarComparison

/-! ### 3. Sharp `(d - 1)` Sub-Gaussian Concentration on the Unit Sphere -/

section PosHomogConcentration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma coe_div_finrank_sub_one_nnreal {d : ℕ} (hd : 2 ≤ d) (K : ℝ≥0) :
    ((K ^ 2 / ((d - 1 : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) = (K : ℝ) ^ 2 / ((d : ℝ) - 1) := by
  rw [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast, Nat.cast_sub (by omega : 1 ≤ d),
    Nat.cast_one]

private lemma measureReal_ge_le_of_hasSubgaussianMGF_div {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {d : ℕ} (hd : 2 ≤ d) {K : ℝ≥0}
    (h : HasSubgaussianMGF X (K ^ 2 / ((d - 1 : ℕ) : ℝ≥0)) μ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {u | ε ≤ X u} ≤ Real.exp (-ε ^ 2 * ((d : ℝ) - 1) / (2 * (K : ℝ) ^ 2)) := by
  refine (h.measure_ge_le hε).trans_eq ?_
  rw [coe_div_finrank_sub_one_nnreal hd K, mul_div_assoc', div_div_eq_mul_div]

private lemma measureReal_abs_ge_le_of_hasSubgaussianMGF_div {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {d : ℕ} (hd : 2 ≤ d) {K : ℝ≥0}
    (h : HasSubgaussianMGF X (K ^ 2 / ((d - 1 : ℕ) : ℝ≥0)) μ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {u | ε ≤ |X u|} ≤ 2 * Real.exp (-ε ^ 2 * ((d : ℝ) - 1) / (2 * (K : ℝ) ^ 2)) := by
  have hset : {u | ε ≤ |X u|} ⊆ {u | ε ≤ X u} ∪ {u | ε ≤ (-X) u} := fun u hu ↦ by
    rw [mem_ofPred_eq, le_abs'] at hu
    exact hu.elim (fun h1 ↦ Or.inr (by simp only [mem_ofPred_eq, Pi.neg_apply]; linarith)) Or.inl
  calc μ.real {u | ε ≤ |X u|}
      ≤ μ.real {u | ε ≤ X u} + μ.real {u | ε ≤ (-X) u} :=
        (measureReal_mono hset).trans (measureReal_union_le _ _)
    _ ≤ Real.exp (-ε ^ 2 * ((d : ℝ) - 1) / (2 * (K : ℝ) ^ 2)) +
          Real.exp (-ε ^ 2 * ((d : ℝ) - 1) / (2 * (K : ℝ) ^ 2)) :=
        add_le_add (measureReal_ge_le_of_hasSubgaussianMGF_div hd h hε)
          (measureReal_ge_le_of_hasSubgaussianMGF_div hd h.neg hε)
    _ = 2 * Real.exp (-ε ^ 2 * ((d : ℝ) - 1) / (2 * (K : ℝ) ^ 2)) := by ring

/-- **Sharp sub-Gaussian MGF concentration on the unit sphere**: in dimension
`2 ≤ Module.finrank ℝ E`, every `K`-Lipschitz positively `1`-homogeneous function `f : E → ℝ` has
centered sub-Gaussian MGF under `uniformSphereMeasure E` with variance proxy
`K ^ 2 / (Module.finrank ℝ E - 1)`. -/
theorem hasSubgaussianMGF_uniformSphereMeasure_of_posHomog (hd : 2 ≤ Module.finrank ℝ E)
    {K : ℝ≥0} {f : E → ℝ} (hf_lip : LipschitzWith K f)
    (hf_homog : ∀ {r : ℝ}, 0 < r → ∀ x : E, f (r • x) = r * f x) :
    HasSubgaussianMGF (fun u : sphere (0 : E) 1 ↦ f u - ∫ v, f v ∂uniformSphereMeasure E)
      (K ^ 2 / ((Module.finrank ℝ E - 1 : ℕ) : ℝ≥0)) (uniformSphereMeasure E) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set d := Module.finrank ℝ E
  set c := ∫ r, r ∂chiMeasure d 1
  have hd_gt : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
  have hc_sq : (d : ℝ) - 1 ≤ c ^ 2 := sub_one_le_sq_integral_id_chiMeasure hd_gt
  have hd_sub_pos : 0 < (d : ℝ) - 1 := by linarith
  have hgauss := hasSubgaussianMGF_stdGaussian_sub_integral_of_lipschitzWith hf_lip
  refine ⟨integrable_exp_mul_sub_integral_uniformSphereMeasure hf_lip hf_homog, fun t ↦ ?_⟩
  rw [mgf]
  calc ∫ u : sphere (0 : E) 1,
        Real.exp (t * (f u - ∫ v, f v ∂uniformSphereMeasure E)) ∂uniformSphereMeasure E
      ≤ ∫ x, Real.exp ((t / c) * (f x - ∫ y, f y ∂stdGaussian E)) ∂stdGaussian E :=
        integral_exp_mul_sub_integral_uniformSphereMeasure_le_stdGaussian hf_lip hf_homog t
    _ ≤ Real.exp (((K ^ 2 : ℝ≥0) : ℝ) * (t / c) ^ 2 / 2) := hgauss.mgf_le (t / c)
    _ = Real.exp ((K : ℝ) ^ 2 * t ^ 2 / (2 * c ^ 2)) := by
        apply congrArg Real.exp
        rw [NNReal.coe_pow, div_pow, mul_div_assoc', div_div]
        ring
    _ ≤ Real.exp ((K : ℝ) ^ 2 * t ^ 2 / (2 * ((d : ℝ) - 1))) :=
        Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
    _ = Real.exp (((K ^ 2 / ((d - 1 : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) * t ^ 2 / 2) := by
        rw [coe_div_finrank_sub_one_nnreal hd K]
        apply congrArg Real.exp
        rw [div_mul_eq_mul_div, div_div]
        ring

/-- **Sharp one-sided sub-Gaussian tail bound on the unit sphere**: in dimension
`2 ≤ Module.finrank ℝ E`, every `K`-Lipschitz positively `1`-homogeneous function `f : E → ℝ` and
`0 ≤ ε` satisfy
`(uniformSphereMeasure E).real {u | ε ≤ f u - ∫ v, f v ∂uniformSphereMeasure E} ≤`
`exp (-ε ^ 2 * (Module.finrank ℝ E - 1) / (2 * K ^ 2))`. -/
theorem measureReal_uniformSphereMeasure_sub_integral_ge_le_of_posHomog
    (hd : 2 ≤ Module.finrank ℝ E) {K : ℝ≥0} {f : E → ℝ} (hf_lip : LipschitzWith K f)
    (hf_homog : ∀ {r : ℝ}, 0 < r → ∀ x : E, f (r • x) = r * f x) {ε : ℝ} (hε : 0 ≤ ε) :
    (uniformSphereMeasure E).real
        {u : sphere (0 : E) 1 | ε ≤ f u - ∫ v, f v ∂uniformSphereMeasure E} ≤
      Real.exp (-ε ^ 2 * ((Module.finrank ℝ E : ℝ) - 1) / (2 * (K : ℝ) ^ 2)) :=
  measureReal_ge_le_of_hasSubgaussianMGF_div hd
    (hasSubgaussianMGF_uniformSphereMeasure_of_posHomog hd hf_lip hf_homog) hε

/-- **Sharp two-sided sub-Gaussian tail bound on the unit sphere**: in dimension
`2 ≤ Module.finrank ℝ E`, every `K`-Lipschitz positively `1`-homogeneous function `f : E → ℝ` and
`0 ≤ ε` satisfy
`(uniformSphereMeasure E).real {u | ε ≤ |f u - ∫ v, f v ∂uniformSphereMeasure E|} ≤`
`2 * exp (-ε ^ 2 * (Module.finrank ℝ E - 1) / (2 * K ^ 2))`. -/
theorem measureReal_uniformSphereMeasure_abs_sub_integral_ge_le_of_posHomog
    (hd : 2 ≤ Module.finrank ℝ E) {K : ℝ≥0} {f : E → ℝ} (hf_lip : LipschitzWith K f)
    (hf_homog : ∀ {r : ℝ}, 0 < r → ∀ x : E, f (r • x) = r * f x) {ε : ℝ} (hε : 0 ≤ ε) :
    (uniformSphereMeasure E).real
        {u : sphere (0 : E) 1 | ε ≤ |f u - ∫ v, f v ∂uniformSphereMeasure E|} ≤
      2 * Real.exp (-ε ^ 2 * ((Module.finrank ℝ E : ℝ) - 1) / (2 * (K : ℝ) ^ 2)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  exact measureReal_abs_ge_le_of_hasSubgaussianMGF_div hd
    (hasSubgaussianMGF_uniformSphereMeasure_of_posHomog hd hf_lip hf_homog) hε

/-- **Upper threshold tail bound from an expectation upper bound on the unit sphere**: in
dimension `2 ≤ Module.finrank ℝ E`, if `f : E → ℝ` is `K`-Lipschitz and positively
`1`-homogeneous with `(∫ v, f v ∂uniformSphereMeasure E) ≤ m`, then for every `0 ≤ δ`,
`(uniformSphereMeasure E).real {u | m + δ ≤ f u} ≤`
`exp (-δ ^ 2 * (Module.finrank ℝ E - 1) / (2 * K ^ 2))`. -/
theorem measureReal_uniformSphereMeasure_ge_le_of_integral_le_of_posHomog
    (hd : 2 ≤ Module.finrank ℝ E) {K : ℝ≥0} {f : E → ℝ} (hf_lip : LipschitzWith K f)
    (hf_homog : ∀ {r : ℝ}, 0 < r → ∀ x : E, f (r • x) = r * f x) {m δ : ℝ}
    (hm : (∫ v : sphere (0 : E) 1, f v ∂uniformSphereMeasure E) ≤ m) (hδ : 0 ≤ δ) :
    (uniformSphereMeasure E).real {u : sphere (0 : E) 1 | m + δ ≤ f u} ≤
      Real.exp (-δ ^ 2 * ((Module.finrank ℝ E : ℝ) - 1) / (2 * (K : ℝ) ^ 2)) := by
  have hsub : {u : sphere (0 : E) 1 | m + δ ≤ f u} ⊆
      {u : sphere (0 : E) 1 | δ ≤ f u - ∫ v, f v ∂uniformSphereMeasure E} := fun u hu ↦ by
    simp only [mem_ofPred_eq] at hu ⊢
    linarith
  exact (measureReal_mono hsub).trans
    (measureReal_uniformSphereMeasure_sub_integral_ge_le_of_posHomog hd hf_lip hf_homog hδ)

/-- **Lower threshold tail bound from an expectation lower bound on the unit sphere**: in
dimension `2 ≤ Module.finrank ℝ E`, if `f : E → ℝ` is `K`-Lipschitz and positively
`1`-homogeneous with `m ≤ ∫ v, f v ∂uniformSphereMeasure E`, then for every `0 ≤ δ`,
`(uniformSphereMeasure E).real {u | f u ≤ m - δ} ≤`
`exp (-δ ^ 2 * (Module.finrank ℝ E - 1) / (2 * K ^ 2))`. -/
theorem measureReal_uniformSphereMeasure_le_le_of_le_integral_of_posHomog
    (hd : 2 ≤ Module.finrank ℝ E) {K : ℝ≥0} {f : E → ℝ} (hf_lip : LipschitzWith K f)
    (hf_homog : ∀ {r : ℝ}, 0 < r → ∀ x : E, f (r • x) = r * f x) {m δ : ℝ}
    (hm : m ≤ ∫ v : sphere (0 : E) 1, f v ∂uniformSphereMeasure E) (hδ : 0 ≤ δ) :
    (uniformSphereMeasure E).real {u : sphere (0 : E) 1 | f u ≤ m - δ} ≤
      Real.exp (-δ ^ 2 * ((Module.finrank ℝ E : ℝ) - 1) / (2 * (K : ℝ) ^ 2)) := by
  have hneg_homog : ∀ {r : ℝ}, 0 < r → ∀ x : E, (-f) (r • x) = r * (-f) x := fun hr x ↦ by
    simp only [Pi.neg_apply, hf_homog hr x, mul_neg]
  have hneg_mean : (∫ v : sphere (0 : E) 1, (-f) v ∂uniformSphereMeasure E) ≤ -m := by
    simp only [Pi.neg_apply]
    rw [integral_neg]
    linarith
  have hsub : {u : sphere (0 : E) 1 | f u ≤ m - δ} ⊆
      {u : sphere (0 : E) 1 | -m + δ ≤ (-f) u} := fun u hu ↦ by
    simp only [mem_ofPred_eq, Pi.neg_apply] at hu ⊢
    linarith
  exact (measureReal_mono hsub).trans
    (measureReal_uniformSphereMeasure_ge_le_of_integral_le_of_posHomog hd hf_lip.neg hneg_homog
      hneg_mean hδ)

end PosHomogConcentration

/-! ### 4. Specializations for Seminorms and Linear Inner-Product Observables -/

section SeminormsAndLinearForms

private lemma lipschitzWith_of_seminorm_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Seminorm ℝ E) {K : ℝ≥0} (hp : ∀ x, p x ≤ (K : ℝ) * ‖x‖) : LipschitzWith K p := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  refine (abs_le.mpr ⟨?_, ?_⟩).trans (hp (x - y))
  · have h := map_add_le_add p (y - x) x
    rw [sub_add_cancel, ← neg_sub x y, map_neg_eq_map] at h
    linarith
  · have h := map_add_le_add p (x - y) y
    rw [sub_add_cancel] at h
    linarith

private lemma lipschitzWith_inner_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) : LipschitzWith ‖v‖₊ (fun x : E ↦ ⟪v, x⟫) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, ← inner_sub_right, coe_nnNorm, dist_eq_norm]
  exact abs_real_inner_le_norm v (x - y)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Sub-Gaussian MGF concentration for seminorms on the unit sphere**: in dimension
`2 ≤ Module.finrank ℝ E`, every real seminorm `p : Seminorm ℝ E` bounded by `p x ≤ K * ‖x‖` has
centered sub-Gaussian MGF on `uniformSphereMeasure E` with variance proxy
`K ^ 2 / (Module.finrank ℝ E - 1)`. -/
theorem hasSubgaussianMGF_seminorm_uniformSphereMeasure (hd : 2 ≤ Module.finrank ℝ E)
    (p : Seminorm ℝ E) {K : ℝ≥0} (hp : ∀ x, p x ≤ (K : ℝ) * ‖x‖) :
    HasSubgaussianMGF (fun u : sphere (0 : E) 1 ↦ p u - ∫ v, p v ∂uniformSphereMeasure E)
      (K ^ 2 / ((Module.finrank ℝ E - 1 : ℕ) : ℝ≥0)) (uniformSphereMeasure E) :=
  hasSubgaussianMGF_uniformSphereMeasure_of_posHomog hd (lipschitzWith_of_seminorm_le p hp)
    fun hr x ↦ by rw [map_smul_eq_mul, Real.norm_of_nonneg hr.le]

/-- **One-sided sub-Gaussian tail bound for seminorms on the unit sphere**: in dimension
`2 ≤ Module.finrank ℝ E`, if `p : Seminorm ℝ E` satisfies `p x ≤ K * ‖x‖`, then for all `0 ≤ ε`,
`(uniformSphereMeasure E).real {u | ε ≤ p u - ∫ v, p v ∂uniformSphereMeasure E} ≤`
`exp (-ε ^ 2 * (Module.finrank ℝ E - 1) / (2 * K ^ 2))`. -/
theorem measureReal_uniformSphereMeasure_seminorm_sub_integral_ge_le
    (hd : 2 ≤ Module.finrank ℝ E) (p : Seminorm ℝ E) {K : ℝ≥0}
    (hp : ∀ x, p x ≤ (K : ℝ) * ‖x‖) {ε : ℝ} (hε : 0 ≤ ε) :
    (uniformSphereMeasure E).real
        {u : sphere (0 : E) 1 | ε ≤ p u - ∫ v, p v ∂uniformSphereMeasure E} ≤
      Real.exp (-ε ^ 2 * ((Module.finrank ℝ E : ℝ) - 1) / (2 * (K : ℝ) ^ 2)) :=
  measureReal_uniformSphereMeasure_sub_integral_ge_le_of_posHomog hd
    (lipschitzWith_of_seminorm_le p hp)
    (fun hr x ↦ by rw [map_smul_eq_mul, Real.norm_of_nonneg hr.le]) hε

/-- **Two-sided sub-Gaussian tail bound for seminorms on the unit sphere**: in dimension
`2 ≤ Module.finrank ℝ E`, if `p : Seminorm ℝ E` satisfies `p x ≤ K * ‖x‖`, then for all `0 ≤ ε`,
`(uniformSphereMeasure E).real {u | ε ≤ |p u - ∫ v, p v ∂uniformSphereMeasure E|} ≤`
`2 * exp (-ε ^ 2 * (Module.finrank ℝ E - 1) / (2 * K ^ 2))`. -/
theorem measureReal_uniformSphereMeasure_abs_seminorm_sub_integral_ge_le
    (hd : 2 ≤ Module.finrank ℝ E) (p : Seminorm ℝ E) {K : ℝ≥0}
    (hp : ∀ x, p x ≤ (K : ℝ) * ‖x‖) {ε : ℝ} (hε : 0 ≤ ε) :
    (uniformSphereMeasure E).real
        {u : sphere (0 : E) 1 | ε ≤ |p u - ∫ v, p v ∂uniformSphereMeasure E|} ≤
      2 * Real.exp (-ε ^ 2 * ((Module.finrank ℝ E : ℝ) - 1) / (2 * (K : ℝ) ^ 2)) :=
  measureReal_uniformSphereMeasure_abs_sub_integral_ge_le_of_posHomog hd
    (lipschitzWith_of_seminorm_le p hp)
    (fun hr x ↦ by rw [map_smul_eq_mul, Real.norm_of_nonneg hr.le]) hε

/-- Every real linear inner-product observable `u ↦ ⟪v, (u : E)⟫` has mean zero under
`uniformSphereMeasure E`. -/
private theorem integral_inner_uniformSphereMeasure (v : E) :
    ∫ u : sphere (0 : E) 1, ⟪v, (u : E)⟫ ∂uniformSphereMeasure E = 0 := by
  have hcoe : Integrable ((↑) : sphere (0 : E) 1 → E) (uniformSphereMeasure E) :=
    Integrable.of_bound continuous_subtypeVal.aestronglyMeasurable 1
      (.of_forall fun u ↦ (norm_eq_of_mem_sphere u).le)
  have h := (innerSL ℝ v).integral_comp_comm hcoe
  simpa only [innerSL_apply_apply, integral_coe_uniformSphereMeasure, inner_zero_right] using h

/-- **Sub-Gaussian MGF concentration for linear inner products on the unit sphere**: in dimension
`2 ≤ Module.finrank ℝ E`, for every `v : E` the linear observable `u ↦ ⟪v, (u : E)⟫` has
sub-Gaussian MGF under `uniformSphereMeasure E` with variance proxy
`‖v‖₊ ^ 2 / (Module.finrank ℝ E - 1)`. -/
private theorem hasSubgaussianMGF_inner_uniformSphereMeasure (hd : 2 ≤ Module.finrank ℝ E) (v : E) :
    HasSubgaussianMGF (fun u : sphere (0 : E) 1 ↦ ⟪v, (u : E)⟫)
      (‖v‖₊ ^ 2 / ((Module.finrank ℝ E - 1 : ℕ) : ℝ≥0)) (uniformSphereMeasure E) := by
  simpa only [integral_inner_uniformSphereMeasure, sub_zero] using
    hasSubgaussianMGF_uniformSphereMeasure_of_posHomog hd (lipschitzWith_inner_left v)
      (fun _ x ↦ real_inner_smul_right v x _)

/-- **One-sided sub-Gaussian tail bound for linear inner products on the unit sphere**: in
dimension `2 ≤ Module.finrank ℝ E`, for every `v : E` and `0 ≤ ε`,
`(uniformSphereMeasure E).real {u | ε ≤ ⟪v, (u : E)⟫} ≤`
`exp (-ε ^ 2 * (Module.finrank ℝ E - 1) / (2 * ‖v‖ ^ 2))`. -/
theorem measureReal_uniformSphereMeasure_inner_ge_le (hd : 2 ≤ Module.finrank ℝ E) (v : E)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (uniformSphereMeasure E).real {u : sphere (0 : E) 1 | ε ≤ ⟪v, (u : E)⟫} ≤
      Real.exp (-ε ^ 2 * ((Module.finrank ℝ E : ℝ) - 1) / (2 * ‖v‖ ^ 2)) := by
  simpa only [coe_nnNorm] using
    measureReal_ge_le_of_hasSubgaussianMGF_div hd
      (hasSubgaussianMGF_inner_uniformSphereMeasure hd v) hε

/-- **Two-sided sub-Gaussian tail bound for linear inner products on the unit sphere**: in
dimension `2 ≤ Module.finrank ℝ E`, for every `v : E` and `0 ≤ ε`,
`(uniformSphereMeasure E).real {u | ε ≤ |⟪v, (u : E)⟫|} ≤`
`2 * exp (-ε ^ 2 * (Module.finrank ℝ E - 1) / (2 * ‖v‖ ^ 2))`. -/
theorem measureReal_uniformSphereMeasure_abs_inner_ge_le (hd : 2 ≤ Module.finrank ℝ E) (v : E)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (uniformSphereMeasure E).real {u : sphere (0 : E) 1 | ε ≤ |⟪v, (u : E)⟫|} ≤
      2 * Real.exp (-ε ^ 2 * ((Module.finrank ℝ E : ℝ) - 1) / (2 * ‖v‖ ^ 2)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  simpa only [coe_nnNorm] using
    measureReal_abs_ge_le_of_hasSubgaussianMGF_div hd
      (hasSubgaussianMGF_inner_uniformSphereMeasure hd v) hε

/-- **Unit-vector sub-Gaussian MGF bound on the unit sphere**: in dimension
`2 ≤ Module.finrank ℝ E`, for every unit vector `‖v‖ = 1` the coordinate projection
`u ↦ ⟪v, (u : E)⟫` has sub-Gaussian MGF with variance proxy `(Module.finrank ℝ E - 1)⁻¹`. -/
theorem hasSubgaussianMGF_inner_uniformSphereMeasure_of_norm_eq_one
    (hd : 2 ≤ Module.finrank ℝ E) {v : E} (hv : ‖v‖ = 1) :
    HasSubgaussianMGF (fun u : sphere (0 : E) 1 ↦ ⟪v, (u : E)⟫)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ≥0)⁻¹) (uniformSphereMeasure E) := by
  have hvn : ‖v‖₊ = 1 := NNReal.eq hv
  simpa only [hvn, one_pow, one_div] using hasSubgaussianMGF_inner_uniformSphereMeasure hd v

/-- **Unit-vector one-sided sub-Gaussian cap bound on the unit sphere**: in dimension
`2 ≤ Module.finrank ℝ E`, for every unit vector `‖v‖ = 1` and `0 ≤ ε`,
`(uniformSphereMeasure E).real {u | ε ≤ ⟪v, (u : E)⟫} ≤`
`exp (-ε ^ 2 * (Module.finrank ℝ E - 1) / 2)`. -/
theorem measureReal_uniformSphereMeasure_inner_ge_le_of_norm_eq_one
    (hd : 2 ≤ Module.finrank ℝ E) {v : E} (hv : ‖v‖ = 1) {ε : ℝ} (hε : 0 ≤ ε) :
    (uniformSphereMeasure E).real {u : sphere (0 : E) 1 | ε ≤ ⟪v, (u : E)⟫} ≤
      Real.exp (-ε ^ 2 * ((Module.finrank ℝ E : ℝ) - 1) / 2) := by
  simpa only [hv, one_pow, mul_one] using measureReal_uniformSphereMeasure_inner_ge_le hd v hε

/-- **Unit-vector two-sided sub-Gaussian cap bound on the unit sphere**: in dimension
`2 ≤ Module.finrank ℝ E`, for every unit vector `‖v‖ = 1` and `0 ≤ ε`,
`(uniformSphereMeasure E).real {u | ε ≤ |⟪v, (u : E)⟫|} ≤`
`2 * exp (-ε ^ 2 * (Module.finrank ℝ E - 1) / 2)`. -/
theorem measureReal_uniformSphereMeasure_abs_inner_ge_le_of_norm_eq_one
    (hd : 2 ≤ Module.finrank ℝ E) {v : E} (hv : ‖v‖ = 1) {ε : ℝ} (hε : 0 ≤ ε) :
    (uniformSphereMeasure E).real {u : sphere (0 : E) 1 | ε ≤ |⟪v, (u : E)⟫|} ≤
      2 * Real.exp (-ε ^ 2 * ((Module.finrank ℝ E : ℝ) - 1) / 2) := by
  simpa only [hv, one_pow, mul_one] using measureReal_uniformSphereMeasure_abs_inner_ge_le hd v hε

end SeminormsAndLinearForms

/-! ### 5. Three-Dimensional Non-Vacuity Witness and One-Dimensional Sharpness -/

section Witnesses

/-- **Active non-vacuity and non-triviality witness on `EuclideanSpace ℝ (Fin 3)`**: the spherical
cap `{u | 1 / 2 ≤ u.val 0}` under `uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))` has strictly
positive probability and is bounded above by `exp (-1 / 4) < 1`. -/
theorem measureReal_uniformSphereMeasure_eval_fin_three_witness :
    0 < (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).real
          {u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | (1 / 2 : ℝ) ≤ u.val 0} ∧
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).real
          {u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | (1 / 2 : ℝ) ≤ u.val 0} ≤
        Real.exp (-1 / 4) ∧
      Real.exp (-1 / 4) < 1 := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let e₀ : E3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by
    dsimp [e₀]
    rw [PiLp.norm_single]
    norm_num
  have hd3 : 2 ≤ Module.finrank ℝ E3 := by simp [E3]
  refine ⟨?_, ?_, Real.exp_lt_one_iff.mpr (by norm_num)⟩
  · let u₀ : sphere (0 : E3) 1 := ⟨e₀, mem_sphere_zero_iff_norm.2 he₀⟩
    let U : Set (sphere (0 : E3) 1) := {u | (1 / 2 : ℝ) < u.val 0}
    have hU_open : IsOpen U := isOpen_lt continuous_const
      ((EuclideanSpace.proj 0).continuous.comp continuous_subtypeVal)
    have hu₀ : u₀ ∈ U := by
      have he₀0 : e₀.ofLp 0 = 1 := by simp [e₀]
      change (1 / 2 : ℝ) < e₀.ofLp 0
      rw [he₀0]
      norm_num
    have hpos_enn : 0 < uniformSphereMeasure E3 U :=
      (Measure.mem_support_iff_forall u₀).mp (by simp) U (hU_open.mem_nhds hu₀)
    have hpos_real : 0 < (uniformSphereMeasure E3).real U :=
      ENNReal.toReal_pos hpos_enn.ne' (measure_ne_top _ _)
    exact hpos_real.trans_le
      (measureReal_mono (fun _ (hu : (1 / 2 : ℝ) < _) ↦ hu.le))
  · have h := measureReal_uniformSphereMeasure_inner_ge_le_of_norm_eq_one hd3 he₀
      (ε := (1 / 2 : ℝ)) (by norm_num)
    have hinner (u : sphere (0 : E3) 1) : ⟪e₀, (u : E3)⟫ = u.val 0 := by
      dsimp [e₀]
      rw [real_inner_comm, EuclideanSpace.inner_single_right]
      simp
    simp only [hinner, E3, finrank_euclideanSpace_fin] at h
    exact h.trans_eq (by congr 1; norm_num)

/-- **Dimension-sharpness counterexample on `EuclideanSpace ℝ (Fin 1)`**: at `d = 1`, the
coordinate functional `u ↦ u.val 0 - 0` does not have a `0`-sub-Gaussian MGF under
`uniformSphereMeasure (EuclideanSpace ℝ (Fin 1))`, showing that `2 ≤ Module.finrank ℝ E` is
essential for the `K ^ 2 / (d - 1)` variance-proxy formula. -/
theorem not_hasSubgaussianMGF_eval_uniformSphereMeasure_fin_one :
    ¬ HasSubgaussianMGF
      (fun u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦ u.val 0 - 0) 0
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin 1))) := by
  intro h
  let E1 := EuclideanSpace ℝ (Fin 1)
  let e₀ : sphere (0 : E1) 1 :=
    ⟨EuclideanSpace.single (0 : Fin 1) (1 : ℝ), by
      rw [mem_sphere_zero_iff_norm, PiLp.norm_single]
      norm_num⟩
  have hae : (fun u : sphere (0 : E1) 1 ↦ u.val 0 - 0) =ᵐ[uniformSphereMeasure E1] 0 :=
    h.ae_eq_zero_of_hasSubgaussianMGF_zero
  have hnull : uniformSphereMeasure E1 {u : sphere (0 : E1) 1 | u.val 0 - 0 ≠ 0} = 0 :=
    ae_iff.mp hae
  have hsub : ({e₀} : Set (sphere (0 : E1) 1)) ⊆ {u | u.val 0 - 0 ≠ 0} := by
    intro u hu
    rw [mem_singleton_iff] at hu
    subst hu
    simp [e₀]
  have he₀_zero : uniformSphereMeasure E1 {e₀} = 0 := measure_mono_null hsub hnull
  have he₀_half : uniformSphereMeasure E1 {e₀} = (1 / 2 : ℝ≥0∞) :=
    uniformSphereMeasure_singleton_of_finrank_eq_one (by simp [E1]) e₀
  rw [he₀_half] at he₀_zero
  norm_num at he₀_zero

/-- Centered-integral formulation of `not_hasSubgaussianMGF_eval_uniformSphereMeasure_fin_one`: at
`d = 1`, substituting `K = 1` and `d = 1` into `K ^ 2 / (d - 1)` (`= 0 : ℝ≥0`) for the `1`-Lipschitz
linear functional `x ↦ x 0` fails under `uniformSphereMeasure (EuclideanSpace ℝ (Fin 1))`. -/
theorem not_hasSubgaussianMGF_sub_integral_eval_fin_one :
    ¬ HasSubgaussianMGF
      (fun u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦
        u.val 0 - ∫ v, v.val 0 ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)))
      ((1 : ℝ≥0) ^ 2 / ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) - 1 : ℕ) : ℝ≥0))
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin 1))) := by
  have hmean : ∫ v : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, v.val 0
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) = 0 := by
    have h := integral_inner_uniformSphereMeasure (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    have hinner (v : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
        ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ), (v : EuclideanSpace ℝ (Fin 1))⟫ = v.val 0 := by
      rw [real_inner_comm, EuclideanSpace.inner_single_right]
      simp
    simpa only [hinner] using h
  simpa only [hmean, finrank_euclideanSpace_fin, Nat.sub_self, Nat.cast_zero, div_zero] using
    not_hasSubgaussianMGF_eval_uniformSphereMeasure_fin_one

end Witnesses

end ProbabilityTheory

end

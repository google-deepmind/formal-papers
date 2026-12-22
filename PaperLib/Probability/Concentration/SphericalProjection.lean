module

public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Analysis.Complex.Euclidean.Space
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import TauCeti.Probability.Concentration.SubgaussianTail
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.Beta.Symmetric
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet
import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Sub-Gaussian Concentration of Linear Projections on Real and Complex Unit Spheres

On a finite-dimensional real inner product space `E` of dimension `d = finrank ℝ E ≥ 1` equipped
with the uniform probability measure `TauCeti.Probability.uniformSphereMeasure E` on the unit
sphere `sphere (0 : E) 1`, every real linear functional `u ↦ ⟪v, (u : E)⟫_ℝ` has a sub-Gaussian
moment-generating function with variance proxy `‖v‖₊ ^ 2 / d` and consequently satisfies the
two-sided Chernoff tail bound
`(uniformSphereMeasure E).real {u | t / √d ≤ |⟪v, (u : E)⟫_ℝ|} ≤ 2 * exp (-t ^ 2 / 2)` whenever
`‖v‖ ≤ 1` and `t ≥ 0`.

On a complex Euclidean space `EuclideanSpace ℂ ι` of dimension `N = Fintype.card ι ≥ 1`, unitary
rotation to a coordinate basis vector and real-imaginary coordinate splitting identify the
squared modulus `‖⟪v, u⟫_ℂ‖ ^ 2` for a unit vector `v` with a `Beta(1, N - 1)` variable (when
`N ≥ 2`), yielding the Hermitian inner-product tail bound
`(uniformSphereMeasure (EuclideanSpace ℂ ι)).real {u | t / √N ≤ ‖⟪v, (u : _)⟫_ℂ‖} ≤`
`2 * exp (-t ^ 2 / 2)`
and its radial-direction corollary for any random vector whose spherical direction is uniformly
distributed.

## Main declarations

* `ProbabilityTheory.hasSubgaussianMGF_inner_uniformSphereMeasure`: sub-Gaussian MGF property with
  variance proxy `‖v‖₊ ^ 2 / Module.finrank ℝ E` for real linear observables on `sphere (0 : E) 1`.
* `ProbabilityTheory.measureReal_abs_inner_ge_uniformSphereMeasure_le`: two-sided tail inequality
  for real inner products on `sphere (0 : E) 1`.
* `ProbabilityTheory.measureReal_norm_inner_ge_uniformSphereMeasure_complex_le`: Hermitian
  inner-product tail inequality on the unit sphere of `EuclideanSpace ℂ ι`.
* `ProbabilityTheory.measureReal_norm_inner_ge_of_hasLaw_sphereDirection_le`: scale-free Hermitian
  projection tail inequality for random vectors with uniform spherical direction.
* `ProbabilityTheory.uniformSphere_subgaussian_fin_two_witness`: concrete `Fin 2` non-vacuity
  witness on real and complex Euclidean spheres.

## References

* Hai Le, Alexei Novikov, *Thresholding Greedy Pursuit for Sparse Recovery Problems*,
  arXiv:2103.11893 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Metric Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Real Inner-Product Sub-Gaussian MGF and Tail Bound -/

section RealSphere

private lemma beta_half_add_div_beta_half_le (d : ℕ) (hd : 2 ≤ d) (k : ℕ) :
    beta ((k : ℝ) + 1 / 2) (((d : ℝ) - 1) / 2) / beta (1 / 2) (((d : ℝ) - 1) / 2) ≤
      ((2 * k).factorial : ℝ) / (2 ^ k * (k.factorial : ℝ) * (d : ℝ) ^ k) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have ha_pos : 0 < ((d : ℝ) - 1) / 2 := by have : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd; linarith
  have hbeta0_pos : 0 < beta (1 / 2) (((d : ℝ) - 1) / 2) := beta_pos (by norm_num) ha_pos
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_add, Nat.mul_zero, Nat.factorial_zero, Nat.cast_one, pow_zero,
      mul_one, div_one]; exact (div_self hbeta0_pos.ne').le
  | succ k ih =>
    have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hnum_pos : (0 : ℝ) < (k : ℝ) + 1 / 2 := by linarith
    have hden_eq : (k : ℝ) + 1 / 2 + ((d : ℝ) - 1) / 2 = (2 * (k : ℝ) + (d : ℝ)) / 2 := by ring
    have hstep : beta ((k + 1 : ℕ) + 1 / 2) (((d : ℝ) - 1) / 2) =
        ((k : ℝ) + 1 / 2) / ((k : ℝ) + 1 / 2 + ((d : ℝ) - 1) / 2) *
          beta ((k : ℝ) + 1 / 2) (((d : ℝ) - 1) / 2) := by
      have hcast : ((k + 1 : ℕ) : ℝ) + 1 / 2 = ((k : ℝ) + 1 / 2) + 1 := by push_cast; ring
      rw [hcast]; exact beta_add_one_left hnum_pos.ne' (by linarith)
    have hfrac : ((k : ℝ) + 1 / 2) / ((k : ℝ) + 1 / 2 + ((d : ℝ) - 1) / 2) ≤
        (2 * (k : ℝ) + 1) / (d : ℝ) := by
      rw [hden_eq]
      have hsimpl : ((k : ℝ) + 1 / 2) / ((2 * (k : ℝ) + (d : ℝ)) / 2) =
          (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + (d : ℝ)) := by field_simp
      rw [hsimpl]; exact div_le_div_of_nonneg_left (by linarith) hd_pos (by linarith)
    have hprod : beta ((k + 1 : ℕ) + 1 / 2) (((d : ℝ) - 1) / 2) /
        beta (1 / 2) (((d : ℝ) - 1) / 2) ≤ ((2 * (k : ℝ) + 1) / (d : ℝ)) *
          (((2 * k).factorial : ℝ) / (2 ^ k * (k.factorial : ℝ) * (d : ℝ) ^ k)) := by
      rw [hstep, mul_div_assoc]
      exact mul_le_mul hfrac ih (div_nonneg (beta_pos hnum_pos ha_pos).le hbeta0_pos.le)
        (by positivity)
    refine hprod.trans_eq ?_
    have hfac2 : ((2 * (k + 1)).factorial : ℝ) =
        (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ) := by
      have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h2k, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have hfack : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by linarith
    have hfack_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [hfac2, hfack, pow_succ, pow_succ]; field_simp [hd_pos.ne', hk1_ne, hfack_ne]

private lemma hasSubgaussianMGF_id_centered_betaMeasure (d : ℕ) (hd : 2 ≤ d) :
    HasSubgaussianMGF id (1 / (d : ℝ≥0))
      ((betaMeasure (((d : ℝ) - 1) / 2) (((d : ℝ) - 1) / 2)).map (fun x ↦ -1 + 2 * x)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have ha : 0 < ((d : ℝ) - 1) / 2 := by have : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd; linarith
  let a : ℝ := ((d : ℝ) - 1) / 2
  have ha' : 0 < a := ha
  let μ : Measure ℝ := (betaMeasure a a).map (fun x ↦ -1 + 2 * x)
  have hprob_beta : IsProbabilityMeasure (betaMeasure a a) := isProbabilityMeasureBeta ha' ha'
  have hprob_μ : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp⟩
  have hae_abs : ∀ᵐ z ∂μ, |z| ≤ 1 := by
    refine (ae_map_iff (by fun_prop) (by measurability)).2 ?_
    filter_upwards [ae_mem_Ioo_betaMeasure a a] with x hx
    rw [mem_Ioo] at hx; rw [abs_le]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨fun t ↦ Integrable.of_bound (by fun_prop) (Real.exp |t|) ?_, fun t ↦ ?_⟩
  · filter_upwards [hae_abs] with z hz
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    exact (le_abs_self (t * z)).trans
      (by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hz (abs_nonneg t)).trans_eq (mul_one _))
  rw [mgf]; dsimp only [id]
  let F : ℕ → ℝ → ℝ := fun n z ↦ (t * z) ^ n / (n.factorial : ℝ)
  have hF_bound : ∀ n : ℕ, ∀ᵐ z ∂μ, ‖F n z‖ ≤ |t| ^ n / (n.factorial : ℝ) := by
    intro n; filter_upwards [hae_abs] with z hz
    dsimp [F]; rw [abs_div, abs_pow, abs_mul, Nat.abs_cast, mul_pow]
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg z) hz n) (pow_nonneg (abs_nonneg t) n)).trans_eq (by simp))
      (Nat.cast_nonneg _)
  have hF_int : ∀ n : ℕ, Integrable (F n) μ := fun n ↦
    Integrable.of_bound (by fun_prop) (|t| ^ n / (n.factorial : ℝ)) (hF_bound n)
  have hsum_norm : Summable (fun n : ℕ ↦ ∫ z, ‖F n z‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ (integral_mono_ae (hF_int n).norm (integrable_const _) (hF_bound n)).trans_eq
        (by simp)) (Real.summable_pow_div_factorial |t|)
  have hexp_eq : (fun z : ℝ ↦ Real.exp (t * z)) = fun z ↦ ∑' n : ℕ, F n z := by
    ext z; rw [Real.exp_eq_exp_ℝ]; exact congr_fun NormedSpace.exp_eq_tsum_div (t * z)
  rw [hexp_eq, ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hsum_norm]
  let g : ℕ → ℝ := fun n ↦ (t ^ n / (n.factorial : ℝ)) *
    if Even n then beta (((n : ℝ) + 1) / 2) a / beta (1 / 2) a else 0
  have hterm : ∀ n : ℕ, ∫ z, F n z ∂μ = g n := fun n ↦ by
    have hpoly : F n = fun z ↦ (t ^ n / (n.factorial : ℝ)) * (z ^ n * (1 - z ^ 2) ^ (0 : ℝ)) := by
      ext z; dsimp [F]; rw [mul_pow, Real.rpow_zero, mul_one]; ring
    rw [hpoly, integral_const_mul,
      integral_pow_mul_one_sub_sq_rpow_map_centered_betaMeasure ha' (by linarith : 0 < a + 0) n]
    simp [g]
  simp_rw [hterm]
  have htsum_even : ∑' n : ℕ, g n = ∑' k : ℕ, g (2 * k) := by
    refine tsum_eq_tsum_of_ne_zero_bij (fun k : Function.support (fun k ↦ g (2 * k)) ↦ 2 * k.val)
      (fun _ _ h ↦ Subtype.ext (mul_left_cancel₀ two_ne_zero h)) ?_ (fun _ ↦ rfl)
    intro n hn; have hev : Even n := by by_contra hodd; simp [g, hodd] at hn
    rcases hev with ⟨k, rfl⟩; exact ⟨⟨k, by simpa [two_mul] using hn⟩, by simp [two_mul]⟩
  rw [htsum_even]
  let u : ℕ → ℝ := fun k ↦ (((1 / (d : ℝ≥0) : ℝ≥0) : ℝ) * t ^ 2 / 2) ^ k / (k.factorial : ℝ)
  have hg_le : ∀ k : ℕ, g (2 * k) ≤ u k := fun k ↦ by
    dsimp [g, u]; simp only [even_two_mul, ↓reduceIte]
    have harg : (((2 * k : ℕ) : ℝ) + 1) / 2 = (k : ℝ) + 1 / 2 := by push_cast; ring
    have hpow_nn : 0 ≤ t ^ (2 * k) / ((2 * k).factorial : ℝ) := by rw [pow_mul]; positivity
    rw [harg]
    calc (t ^ (2 * k) / ((2 * k).factorial : ℝ)) * (beta ((k : ℝ) + 1 / 2) a / beta (1 / 2) a)
        ≤ (t ^ (2 * k) / ((2 * k).factorial : ℝ)) *
            (((2 * k).factorial : ℝ) / (2 ^ k * (k.factorial : ℝ) * (d : ℝ) ^ k)) :=
          mul_le_mul_of_nonneg_left (beta_half_add_div_beta_half_le d hd k) hpow_nn
      _ = (((1 / (d : ℝ≥0) : ℝ≥0) : ℝ) * t ^ 2 / 2) ^ k / (k.factorial : ℝ) := by
          have hfac_ne : ((2 * k).factorial : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k))
          simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast]
          rw [pow_mul, div_pow, mul_pow, div_pow, one_pow]; field_simp [hfac_ne, hd_pos.ne']
  have hg_sum : Summable (fun k : ℕ ↦ g (2 * k)) := by
    refine Summable.of_nonneg_of_le (fun k ↦ ?_) hg_le (Real.summable_pow_div_factorial _)
    dsimp [g]; simp only [even_two_mul, ↓reduceIte]; rw [pow_mul]
    have hbeta_nn : 0 ≤ beta ((((2 * k : ℕ) : ℝ) + 1) / 2) a / beta (1 / 2) a :=
      div_nonneg (beta_pos (by positivity) ha').le (beta_pos (by norm_num) ha').le
    positivity
  calc ∑' k : ℕ, g (2 * k)
      ≤ ∑' k : ℕ, u k := Summable.tsum_le_tsum hg_le hg_sum (Real.summable_pow_div_factorial _)
    _ = Real.exp (((1 / (d : ℝ≥0) : ℝ≥0) : ℝ) * t ^ 2 / 2) := by
        rw [Real.exp_eq_exp_ℝ]; exact (congr_fun NormedSpace.exp_eq_tsum_div _).symm

/-- Every real linear functional `u ↦ ⟪v, (u : E)⟫_ℝ` on the unit sphere of a finite-dimensional
real inner product space `E` of dimension `d = Module.finrank ℝ E ≥ 1` has a sub-Gaussian
moment-generating function under `uniformSphereMeasure E` with variance proxy `‖v‖₊ ^ 2 / d`. -/
private theorem hasSubgaussianMGF_inner_uniformSphereMeasure
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hd : 1 ≤ Module.finrank ℝ E) (v : E) :
    HasSubgaussianMGF (fun u : sphere (0 : E) 1 ↦ ⟪v, (u : E)⟫_ℝ)
      (‖v‖₊ ^ 2 / Module.finrank ℝ E) (uniformSphereMeasure E) := by
  have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  rcases eq_or_lt_of_le hd with hd1 | hd2
  · obtain ⟨x, hx⟩ := exists_ne (0 : E)
    let e : sphere (0 : E) 1 :=
      ⟨NormedSpace.normalize x, mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hx)⟩
    have hX_mem : ∀ᵐ u : sphere (0 : E) 1 ∂uniformSphereMeasure E,
        ⟪v, (u : E)⟫_ℝ ∈ Set.Icc (-‖v‖) ‖v‖ := Filter.Eventually.of_forall fun u ↦
      abs_le.mp <| by simpa [norm_eq_of_mem_sphere u] using abs_real_inner_le_norm v (u : E)
    have hX_int : (uniformSphereMeasure E)[fun u : sphere (0 : E) 1 ↦ ⟪v, (u : E)⟫_ℝ] = 0 := by
      rw [uniformSphereMeasure_eq_of_finrank_eq_one hd1.symm e,
        integral_add_measure (Integrable.smul_measure (integrable_dirac (by simp)) (by simp))
          (Integrable.smul_measure (integrable_dirac (by simp)) (by simp)),
        integral_smul_measure, integral_smul_measure]; simp [integral_dirac, inner_neg_right]
    have hsub := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (by fun_prop) hX_mem hX_int
    have hproxy : (‖‖v‖ - (-‖v‖)‖₊ / 2) ^ 2 = ‖v‖₊ ^ 2 / (Module.finrank ℝ E : ℝ≥0) := by
      ext; simp only [hd1.symm, Nat.cast_one, div_one, NNReal.coe_pow, NNReal.coe_div,
        NNReal.coe_ofNat, coe_nnNorm, sub_neg_eq_add, ← two_mul,
        Real.norm_of_nonneg (mul_nonneg zero_le_two (norm_nonneg v))]; ring
    rwa [hproxy] at hsub
  · have hd2' : 2 ≤ Module.finrank ℝ E := by omega
    let a : ℝ := ((Module.finrank ℝ E : ℝ) - 1) / 2
    let μ_beta : Measure ℝ := (betaMeasure a a).map (fun x ↦ -1 + 2 * x)
    let c : ℝ≥0 := ⟨‖v‖ ^ 2, sq_nonneg ‖v‖⟩
    have hscaled : HasSubgaussianMGF (fun z : ℝ ↦ ‖v‖ * z)
        (c * (1 / (Module.finrank ℝ E : ℝ≥0))) μ_beta :=
      (hasSubgaussianMGF_id_centered_betaMeasure (Module.finrank ℝ E) hd2').const_mul ‖v‖
    have hproxy : c * (1 / (Module.finrank ℝ E : ℝ≥0)) = ‖v‖₊ ^ 2 / (Module.finrank ℝ E : ℝ≥0) := by
      rw [show c = ‖v‖₊ ^ 2 from Nonneg.ext (NNReal.coe_pow ‖v‖₊ 2).symm]; exact mul_one_div _ _
    rw [hproxy] at hscaled
    have hmap_id : HasSubgaussianMGF id (‖v‖₊ ^ 2 / (Module.finrank ℝ E : ℝ≥0))
        (μ_beta.map (fun z : ℝ ↦ ‖v‖ * z)) :=
      (HasSubgaussianMGF.id_map_iff (by fun_prop)).mpr hscaled
    have hlaw : (uniformSphereMeasure E).map (fun u : sphere (0 : E) 1 ↦ ⟪v, (u : E)⟫_ℝ) =
        μ_beta.map (fun z : ℝ ↦ ‖v‖ * z) := by
      rw [map_inner_uniformSphereMeasure hd2' v]
      dsimp [μ_beta, a]; rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
    rw [← hlaw] at hmap_id; exact (HasSubgaussianMGF.id_map_iff (by fun_prop)).mp hmap_id

/-- Two-sided non-asymptotic tail bound for real inner products on the unit sphere of a
finite-dimensional real inner product space of dimension `d = Module.finrank ℝ E ≥ 1`: for every
`v` with `‖v‖ ≤ 1` and every `t ≥ 0`,
`(uniformSphereMeasure E).real {u | t / √d ≤ |⟪v, (u : E)⟫_ℝ|} ≤ 2 * exp (-t ^ 2 / 2)`. -/
theorem measureReal_abs_inner_ge_uniformSphereMeasure_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hd : 1 ≤ Module.finrank ℝ E)
    {v : E} (hv : ‖v‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    (uniformSphereMeasure E).real
        {u : sphere (0 : E) 1 | t / Real.sqrt (Module.finrank ℝ E) ≤ |⟪v, (u : E)⟫_ℝ|} ≤
      2 * Real.exp (-t ^ 2 / 2) := by
  let d : ℕ := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hv_nn1 : ‖v‖₊ ≤ 1 := hv
  have hv_sq : ‖v‖₊ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ zero_le hv_nn1 2
  have hv_nn : ‖v‖₊ ^ 2 / (d : ℝ≥0) ≤ 1 / (d : ℝ≥0) := by gcongr
  have hsub' := (hasSubgaussianMGF_inner_uniformSphereMeasure hd v).mono hv_nn
  calc (uniformSphereMeasure E).real {u : sphere (0 : E) 1 | t / Real.sqrt d ≤ |⟪v, (u : E)⟫_ℝ|}
      ≤ 2 * Real.exp (-(t / Real.sqrt d) ^ 2 / (2 * ((1 / (d : ℝ≥0) : ℝ≥0) : ℝ))) :=
        hsub'.measureReal_abs_ge_le (div_nonneg ht (Real.sqrt_nonneg _))
    _ = 2 * Real.exp (-t ^ 2 / 2) := by
        congr 2; simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast]
        rw [div_pow, Real.sq_sqrt hd_pos.le]; field_simp [hd_pos.ne']

end RealSphere

/-! ### 2. Complex Hermitian Inner-Product Concentration on Unit Spheres -/

section ComplexSphere

private lemma measureReal_le_one {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 := by
  simpa [Measure.real] using
    ENNReal.toReal_mono ENNReal.one_ne_top ((measure_mono (subset_univ s)).trans_eq measure_univ)

private lemma finrank_real_euclideanSpace_complex (ι : Type*) [Fintype ι] :
    Module.finrank ℝ (EuclideanSpace ℂ ι) = Fintype.card ι * 2 := by
  rw [LinearEquiv.finrank_eq (WithLp.linearEquiv 2 ℝ (ι → ℂ)), Module.finrank_pi_fintype]; simp

private lemma measurableSet_norm_inner_ge {ι : Type*} [Fintype ι]
    (c : ℝ) (v : EuclideanSpace ℂ ι) :
    MeasurableSet {u : sphere (0 : EuclideanSpace ℂ ι) 1 |
      c ≤ ‖⟪v, (u : EuclideanSpace ℂ ι)⟫_ℂ‖} :=
  (isClosed_le continuous_const (continuous_const.inner continuous_subtypeVal).norm).measurableSet

private def complexToRealEuclideanIsometry (ι : Type*) [Fintype ι] :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ι ⊕ ι) where
  toFun z := TauCeti.complexToRealEuclidean ι z.ofLp
  invFun x := WithLp.toLp 2 ((TauCeti.complexToRealEuclidean ι).symm x)
  left_inv z := by
    change WithLp.toLp 2 ((TauCeti.complexToRealEuclidean ι).symm
      (TauCeti.complexToRealEuclidean ι z.ofLp)) = z; simp
  right_inv x := (TauCeti.complexToRealEuclidean ι).apply_symm_apply x
  map_add' z w := map_add (TauCeti.complexToRealEuclidean ι) z.ofLp w.ofLp
  map_smul' r z := map_smul (TauCeti.complexToRealEuclidean ι) r z.ofLp
  norm_map' z := by
    have hsq : ‖TauCeti.complexToRealEuclidean ι z.ofLp‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, TauCeti.inner_complexToRealEuclidean, dotProduct_comm,
        ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K]; norm_cast
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma exists_complexLinearIsometryEquiv_apply_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {w e : H} (hw : ‖w‖ = 1) (he : ‖e‖ = 1) : ∃ U : H ≃ₗᵢ[ℂ] H, U w = e := by
  let z : ℂ := ⟪w, e⟫_ℂ
  let c : ℂ := if z = 0 then 1 else z / (‖z‖ : ℂ)
  have hc_norm : ‖c‖ = 1 := by
    dsimp [c]; split_ifs with hz
    · simp
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
        div_self (norm_ne_zero_iff.mpr hz)]
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc_norm]; exact one_ne_zero)
  have hcw_norm : ‖c • w‖ = 1 := by rw [norm_smul, hc_norm, hw, one_mul]
  have him : (⟪c • w, e⟫_ℂ).im = 0 := by
    rw [inner_smul_left]; dsimp [c, z]; split_ifs with hz
    · simp [hz]
    · have hconj : starRingEnd ℂ (⟪w, e⟫_ℂ / (‖⟪w, e⟫_ℂ‖ : ℂ)) * ⟪w, e⟫_ℂ =
          (‖⟪w, e⟫_ℂ‖ : ℂ) := by
        rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul',
          ← Complex.ofReal_pow, sq, Complex.ofReal_mul,
          mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]
      rw [hconj, Complex.ofReal_im]
  let R : H ≃ₗᵢ[ℂ] H := Submodule.reflection (ℂ ∙ (c • w - e))ᗮ
  have hR_sub : R (c • w) = e := by
    have h1 : R (c • w - e) = -(c • w - e) :=
      Submodule.reflection_orthogonalComplement_singleton_eq_neg (c • w - e)
    have h2 : R (c • w + e) = c • w + e := by
      refine Submodule.reflection_mem_subspace_eq_self ?_
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_add_left, inner_sub_right,
        inner_sub_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hcw_norm, he,
        show ⟪e, c • w⟫_ℂ = ⟪c • w, e⟫_ℂ by rw [← inner_conj_symm, Complex.conj_eq_iff_im.mpr him]]
      ring
    have hsum : (2 : ℂ) • R (c • w) = (2 : ℂ) • e := by
      have hlin : R (c • w + e) + R (c • w - e) = (2 : ℂ) • R (c • w) := by
        rw [map_add, map_sub, two_smul]; abel
      rw [← hlin, h2, h1, two_smul]; abel
    exact smul_right_injective H two_ne_zero hsum
  refine ⟨{
    toFun := fun x ↦ R (c • x), invFun := fun y ↦ c⁻¹ • R y,
    left_inv := fun x ↦ by
      dsimp; rw [Submodule.reflection_reflection, smul_smul, inv_mul_cancel₀ hc_ne, one_smul],
    right_inv := fun y ↦ by
      dsimp; rw [smul_smul, mul_inv_cancel₀ hc_ne, one_smul, Submodule.reflection_reflection],
    map_add' := fun x y ↦ by rw [smul_add, map_add],
    map_smul' := fun a x ↦ by
      simp only [RingHom.id_apply]; rw [smul_smul, mul_comm c a, ← smul_smul, map_smul],
    norm_map' := fun x ↦ by dsimp; rw [R.norm_map, norm_smul, hc_norm, one_mul]
  }, hR_sub⟩

private lemma measureReal_sum_sq_pair_uniformSphereMeasure_le
    {ι : Type*} [Fintype ι] (hι : 1 ≤ Fintype.card ι) (i₀ : ι) {t : ℝ} (ht : 0 ≤ t) :
    (uniformSphereMeasure (EuclideanSpace ℝ (ι ⊕ ι))).real
        {y : sphere (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1 |
          t / Real.sqrt (Fintype.card ι) ≤
            Real.sqrt (((y : EuclideanSpace ℝ (ι ⊕ ι)) (Sum.inl i₀)) ^ 2 +
              ((y : EuclideanSpace ℝ (ι ⊕ ι)) (Sum.inr i₀)) ^ 2)} ≤
      2 * Real.exp (-t ^ 2 / 2) := by
  classical
  let N : ℕ := Fintype.card ι
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hι
  have hntR : Nontrivial (EuclideanSpace ℝ (ι ⊕ ι)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace, Fintype.card_sum]; omega)
  rcases eq_or_lt_of_le hι with hN1 | hN2
  · have hsubsing : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have huniq : Unique ι := ⟨⟨i₀⟩, fun i ↦ Subsingleton.elim i i₀⟩
    have hsum1 : ∀ y : sphere (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1,
        ((y : EuclideanSpace ℝ (ι ⊕ ι)) (Sum.inl i₀)) ^ 2 +
          ((y : EuclideanSpace ℝ (ι ⊕ ι)) (Sum.inr i₀)) ^ 2 = 1 := fun y ↦ by
      have hnormy : ‖(y : EuclideanSpace ℝ (ι ⊕ ι))‖ ^ 2 = 1 := by
        rw [norm_eq_of_mem_sphere y, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type] at hnormy
      simpa [Fintype.sum_unique, show huniq.default = i₀ from Subsingleton.elim _ _] using hnormy
    by_cases ht1 : t ≤ 1
    · have ht_sq : -1 / 2 ≤ -t ^ 2 / 2 := by nlinarith
      calc (uniformSphereMeasure (EuclideanSpace ℝ (ι ⊕ ι))).real _
          ≤ 1 := measureReal_le_one _ _
        _ ≤ 2 * Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2)]
        _ ≤ 2 * Real.exp (-t ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht_sq) zero_le_two
    · push Not at ht1
      have hempty1 : {y : sphere (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1 |
          t / Real.sqrt N ≤ Real.sqrt (((y : EuclideanSpace ℝ (ι ⊕ ι)) (Sum.inl i₀)) ^ 2 +
            ((y : EuclideanSpace ℝ (ι ⊕ ι)) (Sum.inr i₀)) ^ 2)} = ∅ := by
        ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le, hsum1 y,
          Real.sqrt_one]
        have hN_eq1 : (N : ℝ) = 1 := by exact_mod_cast hN1.symm
        rw [hN_eq1, Real.sqrt_one, div_one]; exact ht1
      rw [hempty1, measureReal_empty]; positivity
  · have hN2' : 2 ≤ N := hN2
    let s : Finset (ι ⊕ ι) := {Sum.inl i₀, Sum.inr i₀}
    have hs_card : s.card = 2 := Finset.card_pair (by simp)
    have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
    have hsc_card : sᶜ.card = 2 * (N - 1) := by
      rw [Finset.card_compl, Fintype.card_sum, hs_card]; omega
    have hsc_ne : sᶜ.Nonempty := Finset.card_pos.mp (by omega)
    have hbeta_law := map_sum_sq_uniformSphereMeasure (ι := ι ⊕ ι) hs_ne hsc_ne
    have hcard_s : (s.card : ℝ) / 2 = 1 := by rw [hs_card]; norm_num
    have hcard_sc : (sᶜ.card : ℝ) / 2 = (N : ℝ) - 1 := by
      rw [hsc_card, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N)]; push_cast; ring
    rw [hcard_s, hcard_sc] at hbeta_law
    let r : ℝ := t ^ 2 / (N : ℝ)
    have hr_nn : 0 ≤ r := by positivity
    have hset_sq : {y : sphere (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1 |
        t / Real.sqrt N ≤ Real.sqrt (((y : EuclideanSpace ℝ (ι ⊕ ι)) (Sum.inl i₀)) ^ 2 +
          ((y : EuclideanSpace ℝ (ι ⊕ ι)) (Sum.inr i₀)) ^ 2)} =
        (fun y : sphere (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1 ↦
          ∑ k ∈ s, ((y : EuclideanSpace ℝ (ι ⊕ ι)) k) ^ 2) ⁻¹' Set.Ici r := by
      ext y
      have hsum_s : ∑ k ∈ s, ((y : EuclideanSpace ℝ (ι ⊕ ι)) k) ^ 2 =
          ((y : EuclideanSpace ℝ (ι ⊕ ι)) (Sum.inl i₀)) ^ 2 +
            ((y : EuclideanSpace ℝ (ι ⊕ ι)) (Sum.inr i₀)) ^ 2 := Finset.sum_pair (by simp)
      simp only [mem_ofPred_eq, mem_preimage, mem_Ici, hsum_s, r]
      have hnonneg : 0 ≤ ((y : EuclideanSpace ℝ (ι ⊕ ι)) (Sum.inl i₀)) ^ 2 +
          ((y : EuclideanSpace ℝ (ι ⊕ ι)) (Sum.inr i₀)) ^ 2 := by positivity
      rw [Real.le_sqrt (div_nonneg ht (Real.sqrt_nonneg _)) hnonneg, div_pow,
        Real.sq_sqrt hN_pos.le]
    by_cases hr1 : r ≤ 1
    · have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
        have : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN2'; linarith
      have hprob1 := isProbabilityMeasureBeta one_pos hN1_pos
      have hprob2 := isProbabilityMeasureBeta hN1_pos one_pos
      have hpre_Ici : Set.Ici r = (fun x : ℝ ↦ 1 - x) ⁻¹' Set.Iic (1 - r) := by ext x; simp
      rw [hset_sq]; dsimp only [Measure.real]
      rw [← Measure.map_apply (by fun_prop) measurableSet_Ici, hbeta_law, hpre_Ici,
        ← Measure.map_apply (by fun_prop) measurableSet_Iic,
        betaMeasure_map_one_sub 1 ((N : ℝ) - 1)]
      change (betaMeasure ((N : ℝ) - 1) 1).real (Set.Iic (1 - r)) ≤ _
      rw [measureReal_Iic_betaMeasure hN1_pos one_pos,
        regularizedIncompleteBeta_one_right hN1_pos (by linarith) (by linarith)]
      have h1r_nn : 0 ≤ 1 - r := by linarith
      have hexp1 : 1 - r ≤ Real.exp (-r) := by linarith [Real.add_one_le_exp (-r)]
      have hrpow : (1 - r) ^ ((N : ℝ) - 1) ≤ Real.exp (-t ^ 2 / 2) := by
        calc (1 - r) ^ ((N : ℝ) - 1)
            ≤ (Real.exp (-r)) ^ ((N : ℝ) - 1) := Real.rpow_le_rpow h1r_nn hexp1 hN1_pos.le
          _ = Real.exp (-r * ((N : ℝ) - 1)) := by rw [← Real.exp_mul]
          _ ≤ Real.exp (-t ^ 2 / 2) := by
              rw [Real.exp_le_exp]; dsimp [r]
              have hN2_real : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN2'
              rw [neg_mul, div_mul_eq_mul_div, neg_div, neg_le_neg_iff,
                div_le_div_iff₀ two_pos hN_pos]; nlinarith
      linarith [Real.exp_pos (-t ^ 2 / 2)]
    · push Not at hr1
      have hempty2 : (fun y : sphere (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1 ↦
          ∑ k ∈ s, ((y : EuclideanSpace ℝ (ι ⊕ ι)) k) ^ 2) ⁻¹' Set.Ici r = ∅ := by
        ext y; simp only [mem_preimage, mem_Ici, mem_empty_iff_false, iff_false, not_le]
        have hle_norm : ∑ k ∈ s, ((y : EuclideanSpace ℝ (ι ⊕ ι)) k) ^ 2 ≤
            ‖(y : EuclideanSpace ℝ (ι ⊕ ι))‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
          exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
        rw [norm_eq_of_mem_sphere y, one_pow] at hle_norm; exact hle_norm.trans_lt hr1
      rw [hset_sq, hempty2, measureReal_empty]; positivity

/-- Non-asymptotic Hermitian inner-product tail bound on the complex Euclidean unit sphere:
for any finite index type `ι` with `N = Fintype.card ι ≥ 1`, any `v : EuclideanSpace ℂ ι` with
`‖v‖ ≤ 1`, and any `t ≥ 0`,
`(uniformSphereMeasure (EuclideanSpace ℂ ι)).real {u | t / √N ≤ ‖⟪v, (u : _)⟫_ℂ‖} ≤`
`2 * exp (-t ^ 2 / 2)`. -/
theorem measureReal_norm_inner_ge_uniformSphereMeasure_complex_le
    {ι : Type*} [Fintype ι] (hι : 1 ≤ Fintype.card ι)
    {v : EuclideanSpace ℂ ι} (hv : ‖v‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    (uniformSphereMeasure (EuclideanSpace ℂ ι)).real
        {u : sphere (0 : EuclideanSpace ℂ ι) 1 |
          t / Real.sqrt (Fintype.card ι) ≤ ‖⟪v, (u : EuclideanSpace ℂ ι)⟫_ℂ‖} ≤
      2 * Real.exp (-t ^ 2 / 2) := by
  classical
  let N : ℕ := Fintype.card ι
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hι
  have hntC : Nontrivial (EuclideanSpace ℂ ι) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_real_euclideanSpace_complex]; omega)
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact (measureReal_le_one _ _).trans (by norm_num)
  by_cases hv0 : v = 0
  · have hempty : {u : sphere (0 : EuclideanSpace ℂ ι) 1 |
        t / Real.sqrt N ≤ ‖⟪v, (u : EuclideanSpace ℂ ι)⟫_ℂ‖} = ∅ := by
      ext u; simp only [hv0, inner_zero_left, norm_zero, mem_ofPred_eq, mem_empty_iff_false,
        iff_false, not_le]; exact div_pos ht_pos (Real.sqrt_pos.mpr hN_pos)
    rw [hempty, measureReal_empty]; positivity
  let w : EuclideanSpace ℂ ι := ‖v‖⁻¹ • v
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  have hsub_w : {u : sphere (0 : EuclideanSpace ℂ ι) 1 |
      t / Real.sqrt N ≤ ‖⟪v, (u : EuclideanSpace ℂ ι)⟫_ℂ‖} ⊆
      {u : sphere (0 : EuclideanSpace ℂ ι) 1 |
        t / Real.sqrt N ≤ ‖⟪w, (u : EuclideanSpace ℂ ι)⟫_ℂ‖} := by
    intro u hu; simp only [mem_ofPred_eq] at hu ⊢
    have hv_eq : v = (‖v‖ : ℂ) • w :=
      (by dsimp [w]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv0), one_smul] :
        v = ‖v‖ • w).trans (algebraMap_smul ℂ ‖v‖ w).symm
    have hinner : ‖⟪v, (u : EuclideanSpace ℂ ι)⟫_ℂ‖ =
        ‖v‖ * ‖⟪w, (u : EuclideanSpace ℂ ι)⟫_ℂ‖ := by
      conv_lhs => rw [hv_eq]
      rw [inner_smul_left, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v)]
    rw [hinner] at hu; exact hu.trans (mul_le_of_le_one_left (norm_nonneg _) hv)
  have hne_ι : Nonempty ι := Fintype.card_pos_iff.mp hι
  let i₀ : ι := Classical.arbitrary ι
  let e : EuclideanSpace ℂ ι := EuclideanSpace.single i₀ 1
  have he_norm : ‖e‖ = 1 := by simp [e]
  obtain ⟨U, hUw⟩ := exists_complexLinearIsometryEquiv_apply_eq hw_norm he_norm
  let UR : EuclideanSpace ℂ ι ≃ₗᵢ[ℝ] EuclideanSpace ℂ ι :=
    { toFun := U, invFun := U.symm, left_inv := U.left_inv, right_inv := U.right_inv,
      map_add' := U.map_add, norm_map' := U.norm_map,
      map_smul' := fun r x ↦ by
        calc U (r • x) = U ((r : ℂ) • x) := by rw [← algebraMap_smul ℂ r x]; rfl
          _ = (r : ℂ) • U x := U.map_smul (r : ℂ) x
          _ = r • U x := algebraMap_smul ℂ r (U x) }
  let gU : sphere (0 : EuclideanSpace ℂ ι) 1 → sphere (0 : EuclideanSpace ℂ ι) 1 :=
    Subtype.map UR fun x hx ↦ by simpa using hx
  have hsetU : {u : sphere (0 : EuclideanSpace ℂ ι) 1 |
      t / Real.sqrt N ≤ ‖⟪w, (u : EuclideanSpace ℂ ι)⟫_ℂ‖} =
      gU ⁻¹' {u : sphere (0 : EuclideanSpace ℂ ι) 1 |
        t / Real.sqrt N ≤ ‖⟪e, (u : EuclideanSpace ℂ ι)⟫_ℂ‖} := by
    ext u; simp only [mem_ofPred_eq, mem_preimage, gU, Subtype.map_coe]
    have hinnerU : ⟪e, (UR (u : EuclideanSpace ℂ ι))⟫_ℂ = ⟪w, (u : EuclideanSpace ℂ ι)⟫_ℂ := by
      change ⟪e, U (u : EuclideanSpace ℂ ι)⟫_ℂ = ⟪w, (u : EuclideanSpace ℂ ι)⟫_ℂ
      rw [← hUw, U.inner_map_map]
    rw [hinnerU]
  let φ : EuclideanSpace ℂ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ι ⊕ ι) := complexToRealEuclideanIsometry ι
  let gφ : sphere (0 : EuclideanSpace ℂ ι) 1 → sphere (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1 :=
    Subtype.map φ fun x hx ↦ by simpa using hx
  have hsetφ : {u : sphere (0 : EuclideanSpace ℂ ι) 1 |
      t / Real.sqrt N ≤ ‖⟪e, (u : EuclideanSpace ℂ ι)⟫_ℂ‖} =
      gφ ⁻¹' {y : sphere (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1 |
        t / Real.sqrt N ≤ Real.sqrt (((y : EuclideanSpace ℝ (ι ⊕ ι)) (Sum.inl i₀)) ^ 2 +
          ((y : EuclideanSpace ℝ (ι ⊕ ι)) (Sum.inr i₀)) ^ 2)} := by
    ext u; simp only [mem_ofPred_eq, mem_preimage, gφ, Subtype.map_coe]
    have hinner_e : ⟪e, (u : EuclideanSpace ℂ ι)⟫_ℂ = (u : EuclideanSpace ℂ ι) i₀ := by
      simp [e, EuclideanSpace.inner_single_left]
    have hre : (φ (u : EuclideanSpace ℂ ι)) (Sum.inl i₀) = ((u : EuclideanSpace ℂ ι) i₀).re := by
      change (TauCeti.complexToRealEuclidean ι (u : EuclideanSpace ℂ ι).ofLp) (Sum.inl i₀) = _; simp
    have him : (φ (u : EuclideanSpace ℂ ι)) (Sum.inr i₀) = ((u : EuclideanSpace ℂ ι) i₀).im := by
      change (TauCeti.complexToRealEuclidean ι (u : EuclideanSpace ℂ ι).ofLp) (Sum.inr i₀) = _; simp
    rw [hinner_e, Complex.norm_def, Complex.normSq_apply, hre, him, sq, sq]
  have hmeas_y : MeasurableSet {y : sphere (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1 |
      t / Real.sqrt N ≤ Real.sqrt (((y : EuclideanSpace ℝ (ι ⊕ ι)) (Sum.inl i₀)) ^ 2 +
        ((y : EuclideanSpace ℝ (ι ⊕ ι)) (Sum.inr i₀)) ^ 2)} :=
    (isClosed_le continuous_const (by fun_prop)).measurableSet
  calc (uniformSphereMeasure (EuclideanSpace ℂ ι)).real
          {u : sphere (0 : EuclideanSpace ℂ ι) 1 |
            t / Real.sqrt N ≤ ‖⟪v, (u : EuclideanSpace ℂ ι)⟫_ℂ‖}
      ≤ (uniformSphereMeasure (EuclideanSpace ℂ ι)).real
          {u : sphere (0 : EuclideanSpace ℂ ι) 1 |
            t / Real.sqrt N ≤ ‖⟪w, (u : EuclideanSpace ℂ ι)⟫_ℂ‖} := measureReal_mono hsub_w
    _ = (uniformSphereMeasure (EuclideanSpace ℂ ι)).real
          {u : sphere (0 : EuclideanSpace ℂ ι) 1 |
            t / Real.sqrt N ≤ ‖⟪e, (u : EuclideanSpace ℂ ι)⟫_ℂ‖} := by
          rw [hsetU]; dsimp only [Measure.real]
          rw [← Measure.map_apply (UR.continuous.measurable.subtype_map _)
            (measurableSet_norm_inner_ge _ _), UR.map_uniformSphereMeasure]
    _ = (uniformSphereMeasure (EuclideanSpace ℝ (ι ⊕ ι))).real
          {y : sphere (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1 |
            t / Real.sqrt N ≤ Real.sqrt (((y : EuclideanSpace ℝ (ι ⊕ ι)) (Sum.inl i₀)) ^ 2 +
              ((y : EuclideanSpace ℝ (ι ⊕ ι)) (Sum.inr i₀)) ^ 2)} := by
          rw [hsetφ]; dsimp only [Measure.real]
          rw [← Measure.map_apply (φ.continuous.measurable.subtype_map _) hmeas_y,
            φ.map_uniformSphereMeasure]
    _ ≤ 2 * Real.exp (-t ^ 2 / 2) := measureReal_sum_sq_pair_uniformSphereMeasure_le hι i₀ ht

private lemma uniformSphereMeasure_complex_singleton_eq_zero
    {ι : Type*} [Fintype ι] (hι : 1 ≤ Fintype.card ι)
    (e₀ : sphere (0 : EuclideanSpace ℂ ι) 1) :
    uniformSphereMeasure (EuclideanSpace ℂ ι) {e₀} = 0 := by
  have hfin2 : 2 ≤ Module.finrank ℝ (EuclideanSpace ℂ ι) := by
    rw [finrank_real_euclideanSpace_complex]; omega
  have ha : 0 < ((Module.finrank ℝ (EuclideanSpace ℂ ι) : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ Module.finrank ℝ (EuclideanSpace ℂ ι) := Nat.cast_le.mpr hfin2; linarith
  have hprob_beta := isProbabilityMeasureBeta ha ha
  have hmap := map_inner_uniformSphereMeasure hfin2 (e₀ : EuclideanSpace ℂ ι)
  have hsub : ({e₀} : Set (sphere (0 : EuclideanSpace ℂ ι) 1)) ⊆
      (fun u : sphere (0 : EuclideanSpace ℂ ι) 1 ↦ ⟪(e₀ : EuclideanSpace ℂ ι), (u : _)⟫_ℝ) ⁻¹'
        {1} := by
    intro u hu; rw [mem_singleton_iff] at hu; subst hu; simp [norm_eq_of_mem_sphere]
  refine measure_mono_null hsub ?_
  rw [← Measure.map_apply (by fun_prop) (measurableSet_singleton 1), hmap,
    Measure.map_apply (by fun_prop) (measurableSet_singleton 1)]
  refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp (ae_mem_Ioo_betaMeasure
    (((Module.finrank ℝ (EuclideanSpace ℂ ι) : ℝ) - 1) / 2)
    (((Module.finrank ℝ (EuclideanSpace ℂ ι) : ℝ) - 1) / 2)))
  simp only [mem_preimage, mem_singleton_iff, norm_eq_of_mem_sphere e₀, one_mul] at hx
  simp only [mem_ofPred_eq, mem_Ioo]; rintro ⟨h1, h2⟩; linarith

/-- Scale-free Hermitian inner-product tail bound for any complex random vector whose normalized
direction `TauCeti.sphereDirection e₀ (e ω)` is uniformly distributed on the unit sphere of
`EuclideanSpace ℂ ι`: for every `v` with `‖v‖ ≤ 1` and every `t ≥ 0`,
`P.real {ω | (t / √N) * ‖e ω‖ ≤ ‖⟪v, e ω⟫_ℂ‖} ≤ 2 * exp (-t ^ 2 / 2)`. -/
theorem measureReal_norm_inner_ge_of_hasLaw_sphereDirection_le
    {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {e : Ω → EuclideanSpace ℂ ι} {e₀ : sphere (0 : EuclideanSpace ℂ ι) 1}
    (hι : 1 ≤ Fintype.card ι)
    (he : HasLaw (fun ω ↦ TauCeti.sphereDirection e₀ (e ω))
      (uniformSphereMeasure (EuclideanSpace ℂ ι)) P)
    {v : EuclideanSpace ℂ ι} (hv : ‖v‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (t / Real.sqrt (Fintype.card ι)) * ‖e ω‖ ≤ ‖⟪v, e ω⟫_ℂ‖} ≤
      2 * Real.exp (-t ^ 2 / 2) := by
  let N : ℕ := Fintype.card ι
  have hntC : Nontrivial (EuclideanSpace ℂ ι) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_real_euclideanSpace_complex]; omega)
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact (measureReal_le_one _ _).trans (by norm_num)
  have hzero_null : P {ω | e ω = 0} = 0 := by
    have hsub0 : {ω | e ω = 0} ⊆ (fun ω ↦ TauCeti.sphereDirection e₀ (e ω)) ⁻¹' {e₀} := by
      intro ω hω; rw [mem_ofPred_eq] at hω; simp [hω, TauCeti.sphereDirection_zero]
    refine measure_mono_null hsub0 ?_
    rw [← Measure.map_apply_of_aemeasurable he.aemeasurable (measurableSet_singleton e₀),
      he.map_eq]
    exact uniformSphereMeasure_complex_singleton_eq_zero hι e₀
  have hsub_ev : {ω | (t / Real.sqrt N) * ‖e ω‖ ≤ ‖⟪v, e ω⟫_ℂ‖} ⊆ {ω | e ω = 0} ∪
      {ω | t / Real.sqrt N ≤
        ‖⟪v, (TauCeti.sphereDirection e₀ (e ω) : EuclideanSpace ℂ ι)⟫_ℂ‖} := by
    intro ω hω; by_cases heω : e ω = 0
    · exact Or.inl heω
    · right; simp only [mem_ofPred_eq] at hω ⊢
      have hdecomp : e ω = (‖e ω‖ : ℂ) •
          (TauCeti.sphereDirection e₀ (e ω) : EuclideanSpace ℂ ι) :=
        ((algebraMap_smul ℂ ‖e ω‖ _).trans (TauCeti.norm_smul_sphereDirection e₀ (e ω))).symm
      conv_rhs at hω => rw [hdecomp]
      rw [inner_smul_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), mul_comm ‖e ω‖] at hω
      exact le_of_mul_le_mul_right hω (norm_pos_iff.mpr heω)
  calc P.real {ω | (t / Real.sqrt N) * ‖e ω‖ ≤ ‖⟪v, e ω⟫_ℂ‖}
      ≤ P.real ({ω | e ω = 0} ∪ {ω | t / Real.sqrt N ≤
          ‖⟪v, (TauCeti.sphereDirection e₀ (e ω) : EuclideanSpace ℂ ι)⟫_ℂ‖}) :=
        measureReal_mono hsub_ev
    _ ≤ P.real {ω | e ω = 0} + P.real {ω | t / Real.sqrt N ≤
          ‖⟪v, (TauCeti.sphereDirection e₀ (e ω) : EuclideanSpace ℂ ι)⟫_ℂ‖} :=
        measureReal_union_le _ _
    _ = (uniformSphereMeasure (EuclideanSpace ℂ ι)).real
          {u : sphere (0 : EuclideanSpace ℂ ι) 1 |
            t / Real.sqrt N ≤ ‖⟪v, (u : EuclideanSpace ℂ ι)⟫_ℂ‖} := by
        rw [Measure.real, hzero_null, ENNReal.toReal_zero, zero_add,
          he.measureReal_eq (measurableSet_norm_inner_ge _ _)]
    _ ≤ 2 * Real.exp (-t ^ 2 / 2) :=
        measureReal_norm_inner_ge_uniformSphereMeasure_complex_le hι hv ht

end ComplexSphere

/-! ### 3. Constructive `Fin 2` Non-Vacuity Witness -/

section Witness

/-- Concrete `Fin 2` non-vacuity witness instantiating the real sub-Gaussian MGF bound, the
real two-sided projection tail bound, and the complex Hermitian projection tail bound on unit
spheres along the first standard basis vector at threshold `t = 1`. -/
theorem uniformSphere_subgaussian_fin_two_witness :
    let vR : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let vC : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    HasSubgaussianMGF (fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        ⟪vR, (u : EuclideanSpace ℝ (Fin 2))⟫_ℝ)
      (1 / 2) (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) ∧
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).real
        {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
          1 / Real.sqrt 2 ≤ |⟪vR, (u : EuclideanSpace ℝ (Fin 2))⟫_ℝ|} ≤
      2 * Real.exp (-1 / 2) ∧
    (uniformSphereMeasure (EuclideanSpace ℂ (Fin 2))).real
        {u : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
          1 / Real.sqrt 2 ≤ ‖⟪vC, (u : EuclideanSpace ℂ (Fin 2))⟫_ℂ‖} ≤
      2 * Real.exp (-1 / 2) := by
  intro vR vC
  have hvR_norm : ‖vR‖ = 1 := by simp [vR]
  have hvC_norm : ‖vC‖ = 1 := by simp [vC]
  have hfinR : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  refine ⟨?_, ?_, ?_⟩
  · have hsub := hasSubgaussianMGF_inner_uniformSphereMeasure
      (E := EuclideanSpace ℝ (Fin 2)) (by omega) vR
    have hproxy : ‖vR‖₊ ^ 2 / (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ≥0) = 1 / 2 := by
      ext; simp [hfinR, hvR_norm]
    rwa [hproxy] at hsub
  · simpa [hfinR] using measureReal_abs_inner_ge_uniformSphereMeasure_le
      (E := EuclideanSpace ℝ (Fin 2)) (by omega) (by rw [hvR_norm]) zero_le_one
  · simpa using measureReal_norm_inner_ge_uniformSphereMeasure_complex_le
      (ι := Fin 2) (by simp) (by rw [hvC_norm]) zero_le_one

end Witness

end ProbabilityTheory
